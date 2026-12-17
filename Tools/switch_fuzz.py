#!/usr/bin/env python3
"""Generate acyclic LLVM switch programs and check Clang against a Python oracle.

Examples:
  python3 Tools/switch_fuzz.py --seed 1 --emit /tmp/switch.ll
  python3 Tools/switch_fuzz.py --clang ~/llvm-project/for-alive/bin/clang --iterations 1000
  python3 Tools/switch_fuzz.py --compile-only --clang-arg=--target=riscv64-linux-gnu

The tested function and its self-checking driver are compiled separately, so
the optimizer cannot replace the tested calls with their expected results.
All generated IR, including the driver, is loop-free and uses integer widths
of at most 64 bits. No third-party packages.
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass
import json
import multiprocessing
import os
from pathlib import Path
import random
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile
import time


MASK64 = (1 << 64) - 1
FACTOR = 0x100000001B3
WIDTHS = (1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64)
DENSITIES = ("dense", "sparse", "clustered", "strided")


def literal(value: int, width: int) -> str:
    """Use signed spelling, including negative i1 and i64 case constants."""
    value &= (1 << width) - 1
    return str(value if value < 1 << (width - 1) else value - (1 << width))


def case_values(rng: random.Random, width: int, limit: int, density: str) -> list[int]:
    size = 1 << width
    limit = min(limit, size)
    count = rng.choice((0, 1, limit, rng.randint(0, limit)))
    if limit == 0:
        count = 0
    boundary = rng.choice((0, 1, size // 2, size - 1, rng.getrandbits(width)))
    base = (boundary - rng.randrange(max(1, count))) % size
    values: set[int] = set()
    if density == "dense":
        values.update((base + i) % size for i in range(count))
    elif density == "strided":
        stride = rng.choice((3, 5, 17, 1 << rng.randrange(width),
                             (1 << rng.randrange(width)) + 1))
        # A power-of-two stride may run out of distinct values. Fall back to
        # an odd stride, which is coprime to 2**width.
        if stride & (stride - 1) == 0 and count > size // stride:
            stride = 3
        values.update((base + i * stride) % size for i in range(count))
    else:
        centers = [base, rng.getrandbits(width), size // 2, size - 1]
        attempts = 0
        while len(values) < count:
            attempts += 1
            if density == "clustered" and attempts < 4 * count:
                value = rng.choice(centers) + rng.randrange(max(2, count // 2))
            else:
                value = rng.getrandbits(width)
            values.add(value % size)
    result = sorted(values)
    rng.shuffle(result)
    return result


@dataclass
class Block:
    kind: str
    width: int
    salt: int
    default: int = -1
    cases: tuple[tuple[int, int], ...] = ()
    density: str = ""

    def successors(self) -> list[int]:
        if self.kind == "return":
            return []
        return [self.default, *(target for _, target in self.cases)]

    def edge(self, value: int) -> tuple[int, int]:
        value &= (1 << self.width) - 1
        for index, (case, target) in enumerate(self.cases, 1):
            if value == case:
                return index, target
        return 0, self.default

    def probes(self) -> list[int]:
        if self.kind in ("return", "goto"):
            return [0]
        mask = (1 << self.width) - 1
        values = {0, 1, mask, mask >> 1, (mask >> 1) + 1}
        for value, _ in self.cases:
            values.update(((value - 1) & mask, value, (value + 1) & mask))
        # Include a default witness whenever the cases do not exhaust the type.
        cases = {value for value, _ in self.cases}
        missing = 0
        while missing in cases:
            missing += 1
        if missing <= mask:
            values.add(missing)
        return sorted(value & mask for value in values)


@dataclass
class Program:
    seed: int
    blocks: list[Block]
    layout: list[int]

    def evaluate(self, inputs: list[int], initial: int) -> tuple[int, set[tuple[int, int]]]:
        block_id, state = 0, initial
        edges: set[tuple[int, int]] = set()
        while True:
            block = self.blocks[block_id]
            state = ((state ^ block.salt) * FACTOR) & MASK64
            if block.kind == "return":
                return state, edges
            edge, target = block.edge(inputs[block_id])
            edges.add((block_id, edge))
            assert target > block_id, "generator created a cycle"
            block_id = target

    def function_ir(self) -> str:
        predecessors: list[list[int]] = [[] for _ in self.blocks]
        for source, block in enumerate(self.blocks):
            for target in block.successors():
                assert source < target < len(self.blocks)
                # LLVM requires one PHI operand per edge, including repeated
                # switch edges, with identical values for the same predecessor.
                predecessors[target].append(source)
        lines = [f"; switch_fuzz seed: {self.seed}",
                 "define i64 @switch_fuzz(ptr %inputs, i64 %initial) noinline {"]
        for index in self.layout:
            block = self.blocks[index]
            lines.append(f"b{index}:")
            state = "%initial"
            if predecessors[index]:
                incoming = ", ".join(f"[ %s{pred}, %b{pred} ]" for pred in predecessors[index])
                state = f"%p{index}"
                lines.append(f"  {state} = phi i64 {incoming}")
            lines += [f"  %h{index} = xor i64 {state}, {literal(block.salt, 64)}",
                      f"  %s{index} = mul i64 %h{index}, {FACTOR}"]
            if block.kind == "return":
                lines.append(f"  ret i64 %s{index}")
            elif block.kind == "goto":
                lines.append(f"  br label %b{block.default}")
            else:
                lines += [f"  %ptr{index} = getelementptr i64, ptr %inputs, i64 {index}",
                          f"  %raw{index} = load i64, ptr %ptr{index}, align 8"]
                value = f"%raw{index}"
                if block.width != 64:
                    value = f"%v{index}"
                    lines.append(f"  {value} = trunc i64 %raw{index} to i{block.width}")
                if block.kind == "branch":
                    lines.append(f"  br i1 {value}, label %b{block.cases[0][1]}, label %b{block.default}")
                else:
                    lines.append(f"  ; {block.density} cases")
                    lines.append(f"  switch i{block.width} {value}, label %b{block.default} [")
                    lines.extend(f"    i{block.width} {literal(case, block.width)}, label %b{target}"
                                 for case, target in block.cases)
                    lines.append("  ]")
        return "\n".join([*lines, "}", ""])

    def tests(self, random_tests: int) -> list[tuple[list[int], int, int]]:
        """Reach each feasible edge, then probe case neighbors and random paths.

        Independent selectors let us construct a path to each reachable block
        without a solver, even for a sparse i64 switch behind other switches.
        """
        rng = random.Random(self.seed ^ 0xBADC0FFEE)
        routes: dict[int, dict[int, int]] = {0: {}}
        tests: list[tuple[list[int], int, int]] = []
        probes = [block.probes() for block in self.blocks]

        def add(route: dict[int, int]) -> None:
            inputs = []
            for index, block in enumerate(self.blocks):
                low = route[index] if index in route else rng.choice(probes[index])
                # Nonzero discarded high bits also exercise odd-width truncation.
                inputs.append(low | (rng.getrandbits(64 - block.width) << block.width))
            initial = rng.getrandbits(64)
            tests.append((inputs, initial, self.evaluate(inputs, initial)[0]))

        for index, block in enumerate(self.blocks):
            if index not in routes:
                continue
            for value in probes[index]:
                route = {**routes[index], index: value}
                add(route)
                if block.kind != "return":
                    _, target = block.edge(value)
                    routes.setdefault(target, route)
        for _ in range(random_tests):
            add({i: rng.getrandbits(block.width) for i, block in enumerate(self.blocks)})
        return tests


def generate(seed: int, max_blocks: int, max_cases: int,
             widths: tuple[int, ...] | None, density: str) -> Program:
    if widths and any(width < 1 or width > 64 for width in widths):
        raise ValueError("switch widths must be in 1..64")
    rng = random.Random(seed)
    count = rng.randint(3, max_blocks)
    shared = rng.sample(range(2, count), min(4, count - 2))
    blocks = []
    for index in range(count):
        kind = ("return" if index == count - 1 else "switch" if index < 2 else
                rng.choices(("switch", "branch", "goto", "return"), (55, 20, 15, 10))[0])
        width = (rng.choice(widths) if widths else
                 rng.choice(WIDTHS) if rng.random() < 0.8 else rng.randint(1, 64))
        if kind != "switch":
            width = 1
        block = Block(kind, width, rng.getrandbits(64))
        if kind != "return":
            forward = list(range(index + 1, count))
            hot = [target for target in shared if target > index]
            pool = [index + 1, *hot, *rng.sample(forward, rng.randint(1, min(6, len(forward))))]
            block.default = index + 1 if kind == "switch" else rng.choice(pool)
            if kind == "switch":
                block.density = rng.choice(DENSITIES) if density == "mixed" else density
                values = case_values(rng, width, max_cases, block.density)
                block.cases = tuple((value, rng.choice(pool)) for value in values)
            elif kind == "branch":
                block.cases = ((1, rng.choice(pool)),)
        blocks.append(block)
    layout = list(range(1, count))
    rng.shuffle(layout)
    return Program(seed, blocks, [0, *layout])


def harness_ir(tests: list[tuple[list[int], int, int]], declare: bool = True,
               freestanding: bool = False) -> str:
    lines = ["declare i64 @switch_fuzz(ptr, i64)"] if declare else []
    for index, (inputs, _, _) in enumerate(tests):
        values = ", ".join(f"i64 {literal(value, 64)}" for value in inputs)
        lines.append(f"@input{index} = private constant [{len(inputs)} x i64] [{values}], align 8")
    # Report the exact failing vector, rather than folding it into an exit code.
    if not freestanding:
        lines += ['@format = private constant [16 x i8] c"failed test %d\\0A\\00"',
                  "declare i32 @printf(ptr, ...)"]
    lines += ["define i32 @main() {", "entry:", "  br label %test0"]
    for index, (_, initial, expected) in enumerate(tests):
        next_label = f"test{index + 1}" if index + 1 < len(tests) else "success"
        lines += [f"test{index}:",
                  f"  %got{index} = call i64 @switch_fuzz(ptr @input{index}, i64 {literal(initial, 64)})",
                  f"  %ok{index} = icmp eq i64 %got{index}, {literal(expected, 64)}",
                  f"  br i1 %ok{index}, label %{next_label}, label %failure"]
    incoming = ", ".join(f"[ {i}, %test{i} ]" for i in range(len(tests)))
    lines += ["success:", "  ret i32 0", "failure:"]
    if not freestanding:
        lines += [f"  %test = phi i32 {incoming}",
                  "  %ignored = call i32 (ptr, ...) @printf(ptr @format, i32 %test)"]
    lines += ["  ret i32 1", "}", ""]
    return "\n".join(lines)


def check_veir(directory: Path, args: argparse.Namespace, run, result: dict) -> bool:
    """Reuse the repository's MIR pipeline and freestanding QEMU transport."""
    import riscv_target
    from mir_llc import emit_asm_cmd, regalloc_cmd

    bin_dir = args.veir_bin_dir
    stages = [
        # Avoid custom llvm.switch syntax: its parser only accepts int64 case
        # values even though the importer/printer support wider integers.
        (["mlir-translate", "--import-llvm", "--mlir-print-op-generic",
          "--mlir-print-local-scope", "program.ll"], "import", "program.mlir"),
        ([str(bin_dir / "veir-opt"), "--allow-unregistered-dialect", f"-p={args.veir_passes}", "program.mlir"], "veir", "riscv.mlir"),
        ([str(bin_dir / "veir2mir"), "riscv.mlir"], "mir", "program.mir"),
    ]
    for command, stage, output in stages:
        if not run(command, stage, output=output):
            return False
    mir = directory / "program.mir"
    text = mir.read_text()
    if "UNHANDLED" in text:
        result["failure"] = "mir: unsupported operations (see program.mir)"
        return False
    mir.write_text(riscv_target.retarget_mir(text))
    if not run([*regalloc_cmd("llc", "program.mir", "lowered.mir"), "-verify-machineinstrs"], "regalloc"):
        return False
    if not run(emit_asm_cmd("llc", "lowered.mir", "program.s"), "assembly"):
        return False
    compiler = [args.clang, *riscv_target.CLANG_TARGET_FLAGS]
    if not run([*compiler, "-c", "program.s", "-o", "program.o"], "assemble"):
        return False
    if args.compile_only:
        return True
    (directory / "start.s").write_text(".text\n.globl _start\n_start:\n"
                                      "  call main\n  li a7, 94\n  ecall\n")
    if not run([*compiler, "-Wno-override-module", "-O0", "-c", "harness.ll", "-o", "harness.o"], "harness"):
        return False
    if not run([*compiler, "-fuse-ld=lld", "-nostdlib", "-static", "start.s", "program.o",
                "harness.o", "-o", "program.elf"], "link"):
        return False
    prefix = riscv_target.qemu_runner_prefix()
    assert prefix is not None
    return run([*prefix, "sh", "-c", riscv_target.QEMU_RUNNER, "sh",
                riscv_target.QEMU_CPU, str(max(1, int(args.timeout)))], "qemu", input_file="program.elf")


def run_case(seed: int, args: argparse.Namespace, root: Path) -> dict:
    directory = root / f"seed-{seed}"
    directory.mkdir()
    program = generate(seed, args.max_blocks, args.max_cases, args.widths, args.density)
    tests = program.tests(args.random_tests)
    function = program.function_ir()
    (directory / "program.ll").write_text(function)
    (directory / "harness.ll").write_text(harness_ir(tests, freestanding=args.veir_rv64))
    (directory / "repro.ll").write_text(function + harness_ir(tests, declare=False,
                                                             freestanding=args.veir_rv64))
    (directory / "tests.json").write_text(json.dumps(tests))
    result = {"seed": seed, "tests": len(tests), "failure": "", "directory": str(directory)}
    def run(command: list[str], stage: str, output: str | None = None,
            input_file: str | None = None) -> bool:
        with (directory / "commands.txt").open("a") as log:
            log.write(shlex.join(command) + "\n")
        try:
            proc = subprocess.run(command, cwd=directory, capture_output=True,
                                  input=(directory / input_file).read_bytes() if input_file else None,
                                  env={**os.environ, "LEAN_ABORT_ON_NONLINEAR": "1"}, timeout=args.timeout)
            (directory / f"{stage}.log").write_bytes(proc.stdout + proc.stderr)
            if output:
                (directory / output).write_bytes(proc.stdout)
            if proc.returncode:
                result["failure"] = f"{stage}: exit {proc.returncode}"
                return False
        except subprocess.TimeoutExpired as error:
            output = (error.stdout or b"") + (error.stderr or b"")
            (directory / f"{stage}.log").write_bytes(output)
            result["failure"] = f"{stage}: timeout after {args.timeout}s"
            return False
        except OSError as error:
            (directory / f"{stage}.log").write_text(str(error))
            result["failure"] = f"{stage}: {error}"
            return False
        return True

    if args.veir_rv64:
        if check_veir(directory, args, run, result) and not args.keep:
            shutil.rmtree(directory)
        return result
    compiler = [args.clang, "-Wno-override-module", *args.clang_arg]
    # -O0 and separate compilation keep the oracle driver out of the tested
    # optimizer pipeline. No LTO is used.
    if not args.compile_only and not run(
            [*compiler, "-O0", "-c", "harness.ll", "-o", "harness.o"], "harness"):
        return result
    for level in args.opt_levels:
        if not run([*compiler, f"-O{level}", "-c", "program.ll", "-o", f"O{level}.o"], f"compile-O{level}"):
            return result
        if args.compile_only:
            continue
        if not run([*compiler, f"O{level}.o", "harness.o", "-o", f"O{level}"], f"link-O{level}"):
            return result
        if not run([str(directory / f"O{level}")], f"run-O{level}"):
            return result
    if not args.keep:
        shutil.rmtree(directory)
    return result


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--seed", type=int, help="first seed (default: random); later seeds increment")
    parser.add_argument("--emit", type=Path, help="write one self-checking LLVM module; '-' means stdout")
    parser.add_argument("--clang", default="clang", help="compiler to test")
    parser.add_argument("--iterations", type=int, default=100)
    parser.add_argument("--jobs", type=int, default=1, help="parallel worker processes")
    parser.add_argument("--max-blocks", type=int, default=18)
    parser.add_argument("--max-cases", type=int, default=32)
    parser.add_argument("--widths", help="comma-separated switch widths in 1..64; default mixes all widths")
    parser.add_argument("--density", choices=("mixed", *DENSITIES), default="mixed")
    parser.add_argument("--random-tests", type=int, default=16, help="extra tests beyond targeted edge/neighbor probes")
    parser.add_argument("--opt-levels", default="0,1,2,3,s,z")
    parser.add_argument("--timeout", type=float, default=30, help="seconds per compiler/executable invocation")
    parser.add_argument("--clang-arg", action="append", default=[], help="extra argument (use --clang-arg=VALUE)")
    parser.add_argument("--compile-only", action="store_true", help="check code generation only; supports cross targets")
    parser.add_argument("--veir-rv64", action="store_true", help="test VeIR's RV64 backend under QEMU (default widths: 1..64)")
    parser.add_argument("--veir-passes", default="riscv", help="VeIR pipeline for --veir-rv64")
    parser.add_argument("--veir-bin-dir", type=Path,
                        default=Path(__file__).resolve().parents[1] / ".lake/build/bin")
    parser.add_argument("--work-dir", type=Path, help="parent for a fresh campaign directory (default: system temp)")
    parser.add_argument("--keep", action="store_true", help="also keep successful cases")
    args = parser.parse_args()
    if args.max_blocks < 3 or args.max_cases < 0 or args.random_tests < 0:
        parser.error("need max-blocks >= 3, max-cases >= 0, random-tests >= 0")
    if args.iterations < 1 or args.jobs < 1 or args.timeout <= 0:
        parser.error("iterations, jobs and timeout must be positive")
    if args.widths:
        try:
            args.widths = tuple(int(width) for width in args.widths.split(","))
        except ValueError:
            parser.error("widths must be comma-separated integers")
        if any(width < 1 or width > 64 for width in args.widths):
            parser.error("switch widths must be in 1..64")
    args.opt_levels = args.opt_levels.split(",")
    if any(level not in ("0", "1", "2", "3", "s", "z") for level in args.opt_levels):
        parser.error("opt-levels must be a comma-separated subset of 0,1,2,3,s,z")
    if args.seed is None:
        args.seed = secrets.randbits(64)
    if args.veir_rv64 and not args.widths:
        args.widths = tuple(range(1, 65))
    return args


def main() -> int:
    args = parse_args()
    if args.emit:
        program = generate(args.seed, args.max_blocks, args.max_cases, args.widths, args.density)
        output = program.function_ir() + harness_ir(program.tests(args.random_tests), declare=False,
                                                    freestanding=args.veir_rv64)
        if str(args.emit) == "-":
            sys.stdout.write(output)
        else:
            args.emit.write_text(output)
        return 0
    compiler = shutil.which(str(Path(args.clang).expanduser()))
    if compiler is None:
        raise SystemExit(f"compiler not found: {args.clang}")
    args.clang = str(Path(compiler).absolute())
    args.veir_bin_dir = args.veir_bin_dir.resolve()
    if args.veir_rv64:
        import riscv_target
        if not args.compile_only and riscv_target.qemu_runner_prefix() is None:
            raise SystemExit("VeIR execution needs qemu-riscv64 or the rv64 Lima VM")
    root = Path(tempfile.mkdtemp(prefix="switch-fuzz-", dir=args.work_dir)).resolve()
    shutil.copyfile(__file__, root / "switch_fuzz.py")
    if args.veir_rv64:
        for helper in ("riscv_target.py", "mir_llc.py"):
            shutil.copyfile(Path(__file__).with_name(helper), root / helper)
    (root / "config.json").write_text(json.dumps(vars(args), default=str, indent=2))
    version = subprocess.run([args.clang, "--version"], capture_output=True, text=True, timeout=args.timeout)
    (root / "compiler.txt").write_text(version.stdout + version.stderr)
    print(f"seed={args.seed}, iterations={args.iterations}, jobs={args.jobs}, artifacts={root}", flush=True)
    start, completed, tests, failures = time.monotonic(), 0, 0, []
    # Generation, oracle evaluation and IR formatting are CPU-bound Python.
    # Processes let these stages use multiple cores on GIL-enabled Python.
    workers = min(args.jobs, args.iterations)
    with ProcessPoolExecutor(max_workers=workers,
                             mp_context=multiprocessing.get_context("spawn")) as executor:
        seeds = iter(range(args.seed, args.seed + args.iterations))
        # Bound the queue so large campaigns do not allocate every future up
        # front. Refill as cases finish, without waiting for a whole batch.
        pending = {executor.submit(run_case, next(seeds), args, root)
                   for _ in range(min(args.iterations, 2 * workers))}
        while pending:
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                result = future.result()
                seed = next(seeds, None)
                if seed is not None:
                    pending.add(executor.submit(run_case, seed, args, root))
                completed += 1
                tests += result["tests"]
                with (root / "results.jsonl").open("a") as log:
                    log.write(json.dumps(result) + "\n")
                if result["failure"]:
                    failures.append(result)
                    print(f"FAIL seed={result['seed']} {result['failure']} ({result['directory']})", flush=True)
                if completed % 10 == 0 or completed == args.iterations:
                    print(f"{completed}/{args.iterations}, {tests} input vectors, {len(failures)} failures, "
                          f"{time.monotonic() - start:.1f}s", flush=True)
    (root / "summary.json").write_text(json.dumps({"programs": completed, "input_vectors": tests,
                                                  "failures": failures}, indent=2))
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
