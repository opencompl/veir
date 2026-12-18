#!/usr/bin/env python3
"""Generate acyclic LLVM switch programs and check Clang against a Python oracle.

Examples:
  python3 Tools/switch_fuzz.py --seed 1 --emit /tmp/switch.ll
  python3 Tools/switch_fuzz.py --clang ~/llvm-project/for-alive/bin/clang --iterations 1000
  python3 Tools/switch_fuzz.py --compile-only --clang-arg=--target=riscv64-linux-gnu
  python3 Tools/switch_fuzz.py --backend-tv ~/alive2-regehr/build/backend-tv \
      --opt ~/llvm-project/for-alive/bin/opt --opt-levels 0,2,s --jobs 16

With --backend-tv, no executable is run: for both riscv64 and aarch64, each
program is optimized by `opt -O<level>` and its function is checked by
Alive2's backend-tv, which compiles it to assembly, lifts that back to IR and
proves refinement. A failure on one architecture does not skip the other. An incorrect transformation, a crash or any other error
without a summary counts as a failure. Alive2 errors, failed-to-prove results
and timeouts are recorded as inconclusive, and their directories are kept.
backend-tv runs with no SMT query timeout; --timeout kills it instead.
In this mode each block's input is an i64 argument (a !range fact becomes a
range attribute) rather than a load from %inputs: reasoning about memory made
most programs too slow to verify.

The tested function and its self-checking driver are compiled separately, so
the optimizer cannot replace the tested calls with their expected results.
All generated IR, including the driver, is loop-free and uses integer widths
of at most 64 bits. No third-party packages.

Each feature below is applied at random, so every shape stays legal by
LangRef and checkable by the oracle:
  - case values: dense, sparse, clustered, strided, powers of two, or
    within one machine word; counts near the jump-table minimum
  - case targets: random, runs of consecutive values, at most three
    destinations, or redundant cases that go to the default
  - empty forwarding blocks, and planned switch -> arms -> join shapes whose
    join PHI takes one constant per arm (lookup tables, switch-to-select)
  - uses of a dominating switch's selector after the switch
  - selector expressions on the loaded value: invertible steps (add, xor,
    odd mul, sub-from-constant, rotate, bitreverse) around at most one lossy
    step (and, or, zext/sext from narrower, umin/umax/smin, shifts, urem,
    udiv, select, ucmp/scmp, cttz, ctpop), which can make cases dead
  - facts: !range (+ !noundef) on the load or llvm.assume; when the cases
    cover every value the selector can take, an unreachable default
  - !prof branch weights (zero, maximal, dominant), !unpredictable,
    "no-jump-tables", optsize and minsize; --veir-rv64 omits these
"""

from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ProcessPoolExecutor, wait
from dataclasses import dataclass, field
import json
import multiprocessing
import os
from pathlib import Path
import random
import re
import secrets
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
import traceback


MASK64 = (1 << 64) - 1
# Each hashing block sets state = state + salt + terms, using only addition,
# which is cheap for an SMT solver (Alive2's backend-tv). Blocks run in index
# order, so a path is determined by its set of blocks, and random 64-bit
# salts keep the sums of distinct sets apart.
WIDTHS = (1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64)
DENSITIES = ("dense", "sparse", "clustered", "strided", "pow2", "window")
TARGETING = ("random", "runs", "few", "default")


def literal(value: int, width: int) -> str:
    """Use signed spelling, including negative i1 and i64 case constants."""
    value &= (1 << width) - 1
    return str(value if value < 1 << (width - 1) else value - (1 << width))


def case_values(rng: random.Random, width: int, limit: int, density: str,
                minimum: int = 0) -> list[int]:
    size = 1 << width
    limit = min(limit, size)
    count = rng.choice((0, 1, limit, rng.randint(0, limit)))
    if rng.random() < 0.15:
        # Straddle the jump-table minimum (4 entries by default).
        count = rng.randint(2, 6)
    count = min(limit, max(count, minimum))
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
    elif density == "pow2":
        # All cases powers of two: SimplifyCFG may switch on cttz instead.
        values.update(rng.sample([1 << k for k in range(width)], min(count, width)))
    elif density == "window":
        # Cases within one machine word of each other, possibly wrapping:
        # candidates for bit tests when they have at most three targets.
        span = min(size, rng.choice((8, 16, 32, 64)))
        values.update((boundary + offset) % size
                      for offset in rng.sample(range(span), min(count, span)))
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


def assign_targets(rng: random.Random, values: list[int], targets: list[int],
                   default: int) -> tuple[str, tuple[tuple[int, int], ...]]:
    """Choose a target per case value, favoring shapes that lowering special-cases."""
    # Mostly random, so plenty of switches survive to become jump tables.
    mode = rng.choices(TARGETING, (50, 20, 15, 15))[0]
    if mode != "default" and rng.random() < 0.8:
        # Pools are small, so cases would often all go where the default
        # goes, leaving a switch that SimplifyCFG simply deletes.
        targets = [target for target in targets if target != default] or targets
    if mode == "few":
        # At most three destinations, as bit-test lowering requires.
        targets = rng.sample(targets, min(len(targets), rng.randint(1, 3)))
    if mode == "runs":
        # Consecutive values to one target: range clusters, range-to-icmp.
        chosen: dict[int, int] = {}
        ordered = sorted(values)
        start = 0
        while start < len(ordered):
            length = rng.randint(1, max(1, len(ordered) // 2))
            target = rng.choice(targets)
            chosen.update((value, target) for value in ordered[start:start + length])
            start += length
        return mode, tuple((value, chosen[value]) for value in values)
    if mode == "default":
        # Redundant cases that go where the default goes anyway.
        return mode, tuple((value, default if rng.random() < 0.5 else rng.choice(targets))
                           for value in values)
    return mode, tuple((value, rng.choice(targets)) for value in values)


def extend(value: int, width: int, signed: bool) -> int:
    """zext or sext an iN value to i64."""
    value &= (1 << width) - 1
    if signed and value >> (width - 1):
        value -= 1 << width
    return value & MASK64


@dataclass(frozen=True)
class Op:
    """One step of a switch selector expression on iW values.

    An expression is at most one lossy step with invertible steps around it,
    so a route can still solve for an input that reaches any wanted selector
    value. "restrict" is a lossy identity: a fact (!range or llvm.assume) that
    limits the values the loaded selector may take.
    """
    name: str
    a: int = 0
    b: int = 0
    c: int = 0


INVERTIBLE = ("add", "xor", "mul", "sub", "rotl", "bitreverse")
LOSSY = ("and", "or", "zext", "sext", "umin", "umax", "smin", "lshr", "ashr", "shl",
         "urem", "udiv", "select", "ucmp", "scmp", "cttz", "ctpop")
# Images up to this size are enumerated exactly; larger ones are sampled.
SMALL_IMAGE = 4096


def signed(value: int, width: int) -> int:
    return value - (1 << width) if value >> (width - 1) else value


def deposit(bits: int, mask: int) -> int:
    """Scatter the low bits of `bits` into the set positions of `mask` (pdep)."""
    result, position = 0, 0
    while mask:
        low = mask & -mask
        if bits >> position & 1:
            result |= low
        mask ^= low
        position += 1
    return result


def apply_op(op: Op, x: int, width: int) -> int:
    """The oracle's semantics, written independently of the inverse functions."""
    mask = (1 << width) - 1
    name = op.name
    if name in ("restrict", "nop"):
        return x
    if name == "add":
        return (x + op.a) & mask
    if name == "xor":
        return x ^ op.a
    if name == "mul":
        return (x * op.a) & mask
    if name == "sub":
        return (op.a - x) & mask
    if name == "rotl":
        return ((x << op.a) | (x >> (width - op.a))) & mask
    if name == "bitreverse":
        return int(format(x, f"0{width}b")[::-1], 2)
    if name == "and":
        return x & op.a
    if name == "or":
        return x | op.a
    if name == "zext":
        return x & ((1 << op.a) - 1)
    if name == "sext":
        return extend(x, op.a, True) & mask
    if name == "umin":
        return min(x, op.a)
    if name == "umax":
        return max(x, op.a)
    if name == "smin":
        return x if signed(x, width) <= signed(op.a, width) else op.a
    if name == "lshr":
        return x >> op.a
    if name == "ashr":
        return (signed(x, width) >> op.a) & mask
    if name == "shl":
        return (x << op.a) & mask
    if name == "urem":
        return x % op.a
    if name == "udiv":
        return x // op.a
    if name == "select":
        return op.b if x < op.a else op.c
    if name in ("ucmp", "scmp"):
        left, right = (x, op.a) if name == "ucmp" else (signed(x, width), signed(op.a, width))
        return mask if left < right else int(left > right)
    if name == "cttz":
        return width if x == 0 else (x & -x).bit_length() - 1
    assert name == "ctpop"
    return bin(x).count("1")


def invert_op(op: Op, y: int, width: int) -> int:
    mask = (1 << width) - 1
    if op.name == "add":
        return (y - op.a) & mask
    if op.name == "xor":
        return y ^ op.a
    if op.name == "mul":
        return (y * pow(op.a, -1, 1 << width)) & mask
    if op.name == "sub":
        return (op.a - y) & mask
    if op.name == "rotl":
        return ((y >> op.a) | (y << (width - op.a))) & mask
    assert op.name == "bitreverse"
    return int(format(y, f"0{width}b")[::-1], 2)


def lossy_values(op: Op, width: int) -> list[int] | None:
    """The image as an explicit list, for the steps whose image is tiny."""
    mask = (1 << width) - 1
    if op.name == "select":
        return sorted({op.b, op.c})
    if op.name in ("ucmp", "scmp"):
        low, high = (0, mask) if op.name == "ucmp" else (1 << (width - 1), (1 << (width - 1)) - 1)
        return sorted({*([mask] if op.a != low else []), 0, *([1] if op.a != high else [])})
    return None


def lossy_size(op: Op, width: int) -> int:
    mask = (1 << width) - 1
    name = op.name
    values = lossy_values(op, width)
    if values is not None:
        return len(values)
    if name == "restrict":
        return op.b
    if name == "and":
        return 1 << bin(op.a).count("1")
    if name == "or":
        return 1 << (width - bin(op.a).count("1"))
    if name in ("zext", "sext"):
        return 1 << op.a
    if name == "umin":
        return op.a + 1
    if name == "umax":
        return mask - op.a + 1
    if name == "smin":
        return signed(op.a, width) + (1 << (width - 1)) + 1
    if name in ("lshr", "ashr", "shl"):
        return 1 << (width - op.a)
    if name == "urem":
        return op.a
    if name == "udiv":
        return mask // op.a + 1
    assert name in ("cttz", "ctpop")
    return width + 1


def lossy_nth(op: Op, index: int, width: int) -> int:
    """A bijection from range(lossy_size) onto the image."""
    mask = (1 << width) - 1
    name = op.name
    values = lossy_values(op, width)
    if values is not None:
        return values[index]
    if name == "restrict":
        return (op.a + index) & mask
    if name == "and":
        return deposit(index, op.a)
    if name == "or":
        return deposit(index, mask & ~op.a) | op.a
    if name == "sext":
        return extend(index, op.a, True) & mask
    if name == "umax":
        return op.a + index
    if name == "smin":
        return ((1 << (width - 1)) + index) & mask
    if name == "ashr":
        return extend(index, width - op.a, True) & mask
    if name == "shl":
        return (index << op.a) & mask
    return index  # zext, umin, lshr, urem, udiv, cttz, ctpop


def lossy_contains(op: Op, y: int, width: int) -> bool:
    mask = (1 << width) - 1
    name = op.name
    values = lossy_values(op, width)
    if values is not None:
        return y in values
    if name == "restrict":
        return (y - op.a) & mask < op.b
    if name == "and":
        return y & ~op.a == 0
    if name == "or":
        return y & op.a == op.a
    if name == "zext":
        return y < 1 << op.a
    if name == "sext":
        return extend(y, op.a, True) & mask == y
    if name == "umin":
        return y <= op.a
    if name == "umax":
        return y >= op.a
    if name == "smin":
        return signed(y, width) <= signed(op.a, width)
    if name == "lshr":
        return y < 1 << (width - op.a)
    if name == "ashr":
        return extend(y, width - op.a, True) & mask == y
    if name == "shl":
        return y & ((1 << op.a) - 1) == 0
    if name == "urem":
        return y < op.a
    if name == "udiv":
        return y <= mask // op.a
    return y <= width  # cttz, ctpop


def lossy_preimage(op: Op, y: int, width: int, rng: random.Random) -> int:
    """Some x with apply_op(op, x) == y, for y in the image; random where free."""
    mask = (1 << width) - 1
    name = op.name
    free = rng.getrandbits(width)
    if name == "restrict":
        return y
    if name == "and":
        return y | (free & ~op.a & mask)
    if name == "or":
        return (y & ~op.a) | (free & op.a)
    if name in ("zext", "sext"):
        return (y & ((1 << op.a) - 1)) | (free << op.a & mask)
    if name == "umin":
        return y if y < op.a else rng.randint(op.a, mask)
    if name == "umax":
        return y if y > op.a else rng.randint(0, op.a)
    if name == "smin":
        if signed(y, width) < signed(op.a, width):
            return y
        return rng.randint(signed(op.a, width), mask >> 1) & mask
    if name in ("lshr", "ashr"):
        return ((y << op.a) | (free & ((1 << op.a) - 1))) & mask
    if name == "shl":
        return (y >> op.a) | (free << (width - op.a) & mask)
    if name == "urem":
        return y + op.a * rng.randint(0, (mask - y) // op.a)
    if name == "udiv":
        return y * op.a + rng.randint(0, min(op.a - 1, mask - y * op.a))
    if name == "select":
        below, above = (0, op.a - 1), (op.a, mask)
        if op.b == op.c:
            return free
        return rng.randint(*(below if y == op.b else above))
    if name in ("ucmp", "scmp"):
        base = signed(op.a, width) if name == "scmp" else op.a
        low, high = (0, mask) if name == "ucmp" else (-(1 << (width - 1)), mask >> 1)
        if y == 0:
            return op.a
        return (rng.randint(low, base - 1) if y == mask else rng.randint(base + 1, high)) & mask
    if name == "cttz":
        return 0 if y == width else ((free << (y + 1)) | (1 << y)) & mask
    assert name == "ctpop"
    return sum(1 << bit for bit in rng.sample(range(width), y))


def choose_selector(rng: random.Random, width: int, cases: list[int]) -> tuple[Op, ...]:
    """Mostly a plain selector; otherwise invertible and lossy steps or a fact."""
    mask = (1 << width) - 1

    def constant() -> int:
        if cases and rng.random() < 0.5:
            return rng.choice(cases)
        return rng.choice((0, 1, mask, mask >> 1, rng.getrandbits(width)))

    def invertible() -> Op:
        names = [name for name in INVERTIBLE if width > 1 or name not in ("rotl",)]
        name = rng.choice(names)
        if name == "mul":
            return Op(name, rng.getrandbits(width) | 1)
        if name == "rotl":
            return Op(name, rng.randint(1, width - 1))
        return Op(name, constant())

    def lossy() -> Op:
        names = [name for name in LOSSY if width > 1 or name not in
                 ("zext", "sext", "lshr", "ashr", "shl", "ucmp", "scmp")]
        name = rng.choice(names)
        if name in ("and", "or"):
            choices = [rng.getrandbits(width), rng.getrandbits(width) & rng.getrandbits(width),
                       (1 << rng.randint(0, width)) - 1]
            if cases:
                choices.append(rng.choice(cases) | rng.choice(cases))
            return Op(name, rng.choice(choices) & mask)
        if name in ("zext", "sext"):
            return Op(name, rng.choice([bits for bits in (1, 2, 3, 8, 16, 32) if bits < width]
                                       or [width - 1]))
        if name in ("lshr", "ashr", "shl"):
            return Op(name, rng.randint(1, width - 1))
        if name in ("urem", "udiv"):
            limit = rng.choice((2, 3, 4, 8, 64, mask))
            divisor = (max(cases) + 1) if cases and rng.random() < 0.3 else rng.randint(1, max(1, limit))
            return Op(name, min(max(divisor, 1), mask))
        if name == "select":
            return Op(name, rng.randint(1, mask), constant(), constant())
        if name in ("cttz", "ctpop"):
            return Op(name)
        return Op(name, constant())  # umin, umax, smin, ucmp, scmp

    def mostly_live() -> Op:
        # A step that kills most cases leaves a switch SimplifyCFG just
        # deletes, so retry a few times for one that keeps half of them.
        for _ in range(4):
            step = lossy()
            live = sum(lossy_contains(step, value, width) for value in cases)
            if 2 * live >= len(cases):
                break
        return step

    roll = rng.random()
    if roll < 0.55:
        return ()
    if roll < 0.7:
        return (invertible(),)
    if roll < 0.88:
        # Liveness is judged on the lossy step alone, so an invertible step
        # after it makes this only a heuristic.
        step = mostly_live()
        if rng.random() < 0.3:
            return (invertible(), step)
        if rng.random() < 0.3:
            return (step, invertible())
        return (step,)
    # A fact: the loaded selector lies in [low, low + length) modulo 2**width.
    if cases and rng.random() < 0.5:
        low, high = min(cases), max(cases)
        if rng.random() < 0.5:
            low = high = rng.choice(cases)
            low, high = (low - rng.randrange(4)) & mask, min(high + rng.randrange(4), mask)
        low, length = low, (high - low) % (1 << width) + 1
    else:
        low = rng.getrandbits(width)
        length = rng.choice((1, 2, 3, 4, 8, rng.randint(1, mask)))
    length = min(length, mask)
    if length < 1:
        return ()
    fact = Op("restrict", low, length)
    return (fact, invertible()) if rng.random() < 0.3 else (fact,)


@dataclass
class Block:
    kind: str
    width: int
    salt: int
    default: int = -1
    cases: tuple[tuple[int, int], ...] = ()
    density: str = ""
    targeting: str = ""
    # An iN PHI with one constant per predecessor block, mixed into the state.
    # Constant per-edge PHI values are what switch-to-lookup-table and
    # switch-to-select look for.
    tag_width: int = 0
    tag_signed: bool = False
    tags: dict[int, int] = field(default_factory=dict)
    # Selectors of strictly dominating switch/branch blocks, mixed into the
    # state, to exercise equality propagation along switch edges.
    uses: tuple[tuple[int, bool], ...] = ()
    # !prof branch_weights, in successors() order; empty means none.
    weights: tuple[int, ...] = ()
    unpredictable: bool = False
    # The switch condition is ops applied to the truncated load.
    ops: tuple[Op, ...] = ()
    # How a leading "restrict" is stated: "range" metadata on the load
    # (inputs then avoid garbage high bits) or "assume".
    fact: str = ""
    range_base: int = 0
    noundef: bool = False
    # Legal only when the cases cover every value the selector can take.
    default_unreachable: bool = False

    def hashes(self) -> bool:
        """Forwarding blocks carry no code, so SimplifyCFG may fold them away."""
        return self.kind != "forward"

    def successors(self) -> list[int]:
        if self.kind == "return":
            return []
        default = [] if self.default_unreachable else [self.default]
        return [*default, *(target for _, target in self.cases)]

    def split(self) -> tuple[tuple[Op, ...], Op | None, tuple[Op, ...]]:
        """Invertible steps before the lossy step, the lossy step, and after."""
        for index, op in enumerate(self.ops):
            if op.name not in INVERTIBLE:
                return self.ops[:index], op, self.ops[index + 1:]
        return self.ops, None, ()

    def select(self, x: int) -> int:
        for op in self.ops:
            x = apply_op(op, x, self.width)
        return x

    def contains(self, value: int) -> bool:
        """Whether the selector can take this value."""
        _, lossy, after = self.split()
        for op in reversed(after):
            value = invert_op(op, value, self.width)
        return lossy is None or lossy_contains(lossy, value, self.width)

    def preimage(self, value: int, rng: random.Random) -> int:
        before, lossy, after = self.split()
        for op in reversed(after):
            value = invert_op(op, value, self.width)
        if lossy is not None:
            value = lossy_preimage(lossy, value, self.width, rng)
        for op in reversed(before):
            value = invert_op(op, value, self.width)
        return value

    def image_size(self) -> int:
        _, lossy, _ = self.split()
        return 1 << self.width if lossy is None else lossy_size(lossy, self.width)

    def nth(self, index: int) -> int:
        """A bijection from range(image_size()) onto the selector's values."""
        _, lossy, after = self.split()
        value = index if lossy is None else lossy_nth(lossy, index, self.width)
        for op in after:
            value = apply_op(op, value, self.width)
        return value

    def live_cases(self) -> set[int]:
        return {value for value, _ in self.cases if self.contains(value)}

    def exhaustive(self) -> bool:
        return len(self.live_cases()) == self.image_size()

    def raw_input(self, value: int, rng: random.Random) -> int:
        """A 64-bit input whose selector is `value`, which must be possible."""
        mask = (1 << self.width) - 1
        x = self.preimage(value, rng)
        if self.fact == "range":
            return (self.range_base + ((x - self.ops[0].a) & mask)) & MASK64
        # Nonzero discarded high bits also exercise odd-width truncation.
        return x | (rng.getrandbits(64 - self.width) << self.width)

    def edge(self, value: int) -> tuple[int, int]:
        value &= (1 << self.width) - 1
        for index, (case, target) in enumerate(self.cases, 1):
            if value == case:
                return index, target
        return 0, self.default

    def probes(self, rng: random.Random) -> list[int]:
        """Selector values to try: boundaries, case neighbors, a few random
        values and a default witness, keeping only values the selector can take."""
        if self.kind not in ("switch", "branch"):
            return [0]
        mask = (1 << self.width) - 1
        size = self.image_size()
        values = {0, 1, mask, mask >> 1, (mask >> 1) + 1,
                  *(self.nth(rng.randrange(size)) for _ in range(3))}
        for value, _ in self.cases:
            values.update(((value - 1) & mask, value, (value + 1) & mask))
        cases = {value for value, _ in self.cases}
        if not self.exhaustive():
            if size <= SMALL_IMAGE:
                values.add(next(value for value in map(self.nth, range(size))
                                if value not in cases))
            else:
                values.add(next(value for value in iter(lambda: self.nth(rng.randrange(size)), None)
                                if value not in cases))
        return sorted(value for value in values if self.contains(value))


@dataclass
class Program:
    seed: int
    blocks: list[Block]
    layout: list[int]
    attributes: tuple[str, ...] = ()

    def evaluate(self, inputs: list[int], initial: int) -> tuple[int, set[tuple[int, int]]]:
        block_id, state, previous = 0, initial, -1
        edges: set[tuple[int, int]] = set()
        selectors: dict[int, int] = {}
        while True:
            block = self.blocks[block_id]
            if block.hashes():
                state += block.salt
                if block.tag_width:
                    state += extend(block.tags[previous], block.tag_width, block.tag_signed)
                for source, signed in block.uses:
                    state += extend(selectors[source], self.blocks[source].width, signed)
                state &= MASK64
            if block.kind == "return":
                return state, edges
            selector = block.select(inputs[block_id] & ((1 << block.width) - 1))
            selectors[block_id] = selector
            edge, target = block.edge(selector)
            edges.add((block_id, edge))
            assert target > block_id, "generator created a cycle"
            previous, block_id = block_id, target

    def function_ir(self, annotate: bool = True, arguments: bool = False) -> str:
        """annotate=False leaves out metadata and attributes that only steer LLVM.
        arguments=True takes each block's input as an i64 argument instead of
        loading it from %inputs: memory makes Alive2's queries much slower."""
        predecessors: list[list[int]] = [[] for _ in self.blocks]
        for source, block in enumerate(self.blocks):
            for target in block.successors():
                assert source < target < len(self.blocks)
                # LLVM requires one PHI operand per edge, including repeated
                # switch edges, with identical values for the same predecessor.
                predecessors[target].append(source)

        def state_in(index: int) -> str:
            return f"%p{index}" if predecessors[index] else "%initial"

        def state_out(index: int) -> str:
            return f"%s{index}" if self.blocks[index].hashes() else state_in(index)

        def loaded(index: int) -> str:
            return f"%raw{index}" if self.blocks[index].width == 64 else f"%v{index}"

        def selector(index: int) -> str:
            """The switch condition: the last step that computes a value."""
            steps = [step for step, op in enumerate(self.blocks[index].ops) if op.name != "restrict"]
            return f"%o{index}_{steps[-1]}" if steps else loaded(index)

        metadata: list[str] = []
        declarations: dict[str, None] = {}

        def call(name: str, width: int, arguments: str, suffix: str = "", args: str = "") -> str:
            """A call to an iW intrinsic, declaring it once."""
            ty = f"i{width}"
            symbol = f"@llvm.{name}.{ty}{suffix}"
            declarations[f"declare {ty} {symbol}({args or ty})"] = None
            return f"call {ty} {symbol}({arguments})"

        def selector_steps(index: int) -> list[str]:
            block = self.blocks[index]
            width, ty, value, out = block.width, f"i{block.width}", loaded(index), []
            for step, op in enumerate(block.ops):
                name, result = op.name, f"%o{index}_{step}"
                const = literal(op.a, width)
                if name == "restrict":
                    if block.fact == "assume":
                        checked = value
                        if op.a:
                            out.append(f"  %d{index} = sub {ty} {value}, {const}")
                            checked = f"%d{index}"
                        out.append(f"  %f{index} = icmp ult {ty} {checked}, {literal(op.b, width)}")
                        declarations["declare void @llvm.assume(i1)"] = None
                        out.append(f"  call void @llvm.assume(i1 %f{index})")
                    continue
                if name in ("add", "xor", "mul", "and", "or", "lshr", "ashr", "shl", "urem", "udiv"):
                    out.append(f"  {result} = {name} {ty} {value}, {const}")
                elif name == "sub":
                    out.append(f"  {result} = sub {ty} {const}, {value}")
                elif name == "rotl":
                    out.append(f"  {result} = " + call("fshl", width, f"{ty} {value}, {ty} {value}, {ty} {const}",
                                                       args=f"{ty}, {ty}, {ty}"))
                elif name in ("bitreverse", "ctpop"):
                    out.append(f"  {result} = " + call(name, width, f"{ty} {value}"))
                elif name == "cttz":
                    out.append(f"  {result} = " + call(name, width, f"{ty} {value}, i1 false",
                                                       args=f"{ty}, i1"))
                elif name in ("umin", "umax", "smin"):
                    out.append(f"  {result} = " + call(name, width, f"{ty} {value}, {ty} {const}",
                                                       args=f"{ty}, {ty}"))
                elif name in ("ucmp", "scmp"):
                    out.append(f"  {result} = " + call(name, width, f"{ty} {value}, {ty} {const}",
                                                       suffix=f".{ty}", args=f"{ty}, {ty}"))
                elif name in ("zext", "sext"):
                    out.append(f"  {result}_t = trunc {ty} {value} to i{op.a}")
                    out.append(f"  {result} = {name} i{op.a} {result}_t to {ty}")
                else:
                    assert name == "select"
                    out.append(f"  {result}_c = icmp ult {ty} {value}, {const}")
                    out.append(f"  {result} = select i1 {result}_c, {ty} {literal(op.b, width)}, "
                               f"{ty} {literal(op.c, width)}")
                value = result
            return out

        def node(text: str) -> str:
            metadata.append(f"!{len(metadata)} = {text}")
            return f"!{len(metadata) - 1}"

        def range_fact(block: Block) -> tuple[str, str]:
            low, length = block.range_base, block.ops[0].b
            return literal(low, 64), literal(low + length, 64)

        params = ["ptr %inputs", "i64 %initial"]
        if arguments:
            params = ["i64 %initial"]
            for index, block in enumerate(self.blocks):
                if block.kind not in ("switch", "branch"):
                    continue
                facts = ""
                if annotate and block.fact == "range":
                    facts = "range(i64 {}, {}) ".format(*range_fact(block))
                    if block.noundef:
                        facts = "noundef " + facts
                params.append(f"i64 {facts}%raw{index}")
        attributes = " ".join(["noinline", *(self.attributes if annotate else ())])
        lines = [f"; switch_fuzz seed: {self.seed}",
                 f"define i64 @switch_fuzz({', '.join(params)}) {attributes} {{"]
        for index in self.layout:
            block = self.blocks[index]
            lines.append(f"b{index}:")
            if predecessors[index]:
                incoming = ", ".join(f"[ {state_out(pred)}, %b{pred} ]" for pred in predecessors[index])
                lines.append(f"  %p{index} = phi i64 {incoming}")
            if block.tag_width:
                incoming = ", ".join(f"[ {literal(block.tags[pred], block.tag_width)}, %b{pred} ]"
                                     for pred in predecessors[index])
                lines.append(f"  %t{index} = phi i{block.tag_width} {incoming}")
            if block.hashes():
                terms = [(f"%t{index}", block.tag_width, block.tag_signed)] if block.tag_width else []
                terms += [(selector(source), self.blocks[source].width, signed)
                          for source, signed in block.uses]
                # The last add in the chain is %s{index}, the block's new state.
                current = state_in(index)
                addends = [literal(block.salt, 64)]
                for term, (value, width, signed) in enumerate(terms):
                    if width < 64:
                        lines.append(f"  %e{index}_{term} = {'sext' if signed else 'zext'} "
                                     f"i{width} {value} to i64")
                        value = f"%e{index}_{term}"
                    addends.append(value)
                for step, addend in enumerate(addends):
                    result = f"%s{index}" if step == len(addends) - 1 else f"%x{index}_{step}"
                    lines.append(f"  {result} = add i64 {current}, {addend}")
                    current = result
            if block.kind == "return":
                lines.append(f"  ret i64 %s{index}")
                continue
            if block.kind in ("goto", "forward"):
                lines.append(f"  br label %b{block.default}")
                continue
            facts = ""
            if annotate and block.fact == "range" and not arguments:
                facts = ", !range " + node("!{{i64 {}, i64 {}}}".format(*range_fact(block)))
                if block.noundef:
                    facts += ", !noundef " + node("!{}")
            if not arguments:
                lines += [f"  %ptr{index} = getelementptr i64, ptr %inputs, i64 {index}",
                          f"  %raw{index} = load i64, ptr %ptr{index}, align 8{facts}"]
            if block.width != 64:
                lines.append(f"  %v{index} = trunc i64 %raw{index} to i{block.width}")
            lines += selector_steps(index)
            suffix = ""
            if annotate and block.weights:
                # A br lists its true successor first; weights follow successors().
                weights = block.weights[::-1] if block.kind == "branch" else block.weights
                suffix += ", !prof " + node("!{!\"branch_weights\", "
                                            + ", ".join(f"i32 {w}" for w in weights) + "}")
            if annotate and block.unpredictable:
                suffix += ", !unpredictable " + node("!{}")
            if block.kind == "branch":
                lines.append(f"  br i1 %v{index}, label %b{block.cases[0][1]}, "
                             f"label %b{block.default}{suffix}")
            else:
                steps = ", ".join(f"{op.name} {op.a}" for op in block.ops) or "none"
                lines.append(f"  ; {block.density} cases, {block.targeting} targets, "
                             f"selector steps: {steps}")
                default = f"%u{index}" if block.default_unreachable else f"%b{block.default}"
                lines.append(f"  switch i{block.width} {selector(index)}, label {default} [")
                lines.extend(f"    i{block.width} {literal(case, block.width)}, label %b{target}"
                             for case, target in block.cases)
                lines.append(f"  ]{suffix}")
                if block.default_unreachable:
                    lines += [f"u{index}:", "  unreachable"]
        return "\n".join([*lines, "}", *declarations, *metadata, ""])

    def tests(self, random_tests: int) -> list[tuple[list[int], int, int]]:
        """Reach each feasible edge, then probe case neighbors and random paths.

        Independent selectors let us construct a path to each reachable block
        without a solver, even for a sparse i64 switch behind other switches.
        Routes name selector values; each input is solved backwards from one,
        so every input also satisfies the block's facts.
        """
        rng = random.Random(self.seed ^ 0xBADC0FFEE)
        routes: dict[int, dict[int, int]] = {0: {}}
        tests: list[tuple[list[int], int, int]] = []
        probes = [block.probes(rng) for block in self.blocks]

        def add(route: dict[int, int]) -> None:
            inputs = []
            for index, block in enumerate(self.blocks):
                value = route[index] if index in route else rng.choice(probes[index])
                inputs.append(block.raw_input(value, rng))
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
            add({i: block.nth(rng.randrange(block.image_size()))
                 for i, block in enumerate(self.blocks)})
        return tests


def tag_constants(rng: random.Random, blocks: list[Block], predecessors: list[list[int]],
                  join: int, width: int) -> dict[int, int]:
    """One constant per predecessor of `join`, often a function of the case value
    that leads there, so SimplifyCFG can build linear or bitmap lookup tables."""
    def key(pred: int) -> int:
        block = blocks[pred]
        values = [value for value, target in block.cases if target == join and block.kind == "switch"]
        if not values and block.kind == "forward" and len(predecessors[pred]) == 1:
            switch = blocks[predecessors[pred][0]]
            if switch.kind == "switch":
                values = [value for value, target in switch.cases if target == pred]
        return min(values) if values else rng.getrandbits(64)

    mask = (1 << width) - 1
    pattern = rng.choice(("linear", "identity", "random", "single", "two", "small"))
    scale = rng.choice((1, 2, 3, MASK64, rng.getrandbits(64)))
    offset, other = rng.getrandbits(64), rng.getrandbits(64)
    tags = {}
    for pred in predecessors[join]:
        if pattern == "linear":
            value = scale * key(pred) + offset
        elif pattern == "identity":
            # A PHI value equal to the case value: forwardSwitchConditionToPHI.
            value = key(pred)
        elif pattern == "random":
            value = rng.getrandbits(64)
        elif pattern == "single":
            value = offset
        elif pattern == "two":
            value = rng.choice((offset, other))
        else:
            value = rng.randrange(4)
        tags[pred] = value & mask
    return tags


def branch_weights(rng: random.Random, count: int) -> tuple[int, ...]:
    """Legal but often misleading profiles; a dominant case may get peeled."""
    mode = rng.choice(("random", "zero", "max", "dominant", "skewed"))
    if mode == "random":
        return tuple(rng.getrandbits(32) for _ in range(count))
    if mode == "zero":
        return (0,) * count
    if mode == "max":
        return (0xFFFFFFFF,) * count
    if mode == "dominant":
        hot = rng.randrange(count)
        return tuple(0xFFFFFFFF if i == hot else rng.choice((0, 1)) for i in range(count))
    return tuple(rng.choice((0, 1, 1 << 31, 0xFFFFFFFF)) for _ in range(count))


def annotate(rng: random.Random, blocks: list[Block], joins: set[int]) -> None:
    """Add tag PHIs, selector uses and profile metadata once the CFG is fixed."""
    predecessors: list[list[int]] = [[] for _ in blocks]
    for source, block in enumerate(blocks):
        for target in dict.fromkeys(block.successors()):
            predecessors[target].append(source)
    # Blocks are in topological order. Intersecting over every predecessor,
    # even unreachable ones, can only under-approximate dominance: safe.
    dominators: list[set[int]] = []
    for index in range(len(blocks)):
        if predecessors[index]:
            common = set.intersection(*(dominators[pred] for pred in predecessors[index]))
        else:
            common = set()
        dominators.append(common | {index})
    for index, block in enumerate(blocks):
        if block.hashes() and predecessors[index] and (index in joins or rng.random() < 0.3):
            block.tag_width = rng.choice((1, 2, 3, 8, 16, 32, 64))
            block.tag_signed = rng.random() < 0.5
            block.tags = tag_constants(rng, blocks, predecessors, index, block.tag_width)
        candidates = sorted((source for source in dominators[index] - {index}
                             if blocks[source].kind in ("switch", "branch")), reverse=True)
        if block.hashes() and candidates and rng.random() < 0.4:
            # Prefer the nearest dominators, whose edges constrain the value most.
            chosen = candidates[:rng.randint(1, 2)]
            block.uses = tuple((source, rng.random() < 0.5) for source in chosen)
        if block.kind in ("switch", "branch"):
            if rng.random() < 0.3:
                # One weight per listed successor, the default included.
                block.weights = branch_weights(rng, len(block.cases) + 1)
            block.unpredictable = rng.random() < 0.1


def add_selector(rng: random.Random, block: Block, values: list[int],
                 targets: list[int], max_cases: int) -> None:
    """Choose the selector expression and facts, then maybe cover every value
    the selector can take, which makes an unreachable default legal."""
    block.ops = choose_selector(rng, block.width, values)
    if block.ops and block.ops[0].name == "restrict":
        block.fact = rng.choice(("range", "assume"))
        mask = (1 << block.width) - 1
        block.range_base = (rng.getrandbits(64) & ~mask) | block.ops[0].a
        block.noundef = rng.random() < 0.5
    size = block.image_size()
    if size <= min(SMALL_IMAGE, max_cases - len(block.cases) + len(block.live_cases())) \
            and rng.random() < 0.3:
        present = {value for value, _ in block.cases}
        missing = [value for value in map(block.nth, range(size)) if value not in present]
        if len(block.cases) + len(missing) <= max_cases:
            block.cases += tuple((value, rng.choice(targets)) for value in missing)
    if block.exhaustive() and rng.random() < 0.5:
        block.default_unreachable = True


def generate(seed: int, max_blocks: int, max_cases: int,
             widths: tuple[int, ...] | None, density: str) -> Program:
    rng = random.Random(seed)
    count = rng.randint(3, max_blocks)
    shared = rng.sample(range(2, count), min(4, count - 2))
    blocks: list[Block] = []
    # Planned lookup-table shapes: a switch, empty arms, then a join whose PHI
    # takes one constant per arm. SimplifyCFG only builds a table when every
    # PHI in the join is constant per case, so other blocks mostly keep out.
    plans: dict[int, int] = {}
    arms: dict[int, int] = {}
    index = 0
    while index <= count - 4:
        if rng.random() < 0.1:
            join = index + 2 + rng.randrange(min(6, count - 2 - index))
            plans[index] = join
            arms.update((arm, join) for arm in range(index + 1, join))
            index = join
        else:
            index += 1
    joins = set(plans.values())
    reserved = set(arms) | joins
    for index in range(count):
        if index in arms:
            blocks.append(Block("forward", 1, rng.getrandbits(64), arms[index]))
            continue
        kind = ("return" if index == count - 1 else "switch" if index < 2 or index in plans else
                rng.choices(("switch", "branch", "goto", "forward", "return"),
                            (55, 20, 10, 5, 10))[0])
        if kind == "branch" and max_cases == 0:
            kind = "goto"
        width = (rng.choice(widths) if widths else
                 rng.choice(WIDTHS) if rng.random() < 0.8 else rng.randint(1, 64))
        if kind != "switch":
            width = 1
        block = Block(kind, width, rng.getrandbits(64))
        if kind != "return":
            forward = list(range(index + 1, count))
            hot = [target for target in shared if target > index]
            pool = [index + 1, *hot, *rng.sample(forward, rng.randint(1, min(6, len(forward))))]
            if rng.random() < 0.8:
                pool = [target for target in pool if target not in reserved] or pool
            # A switch defaulting to the next block survives -O2 more often
            # and is lowered to a jump table more often; mix both.
            block.default = (index + 1 if kind == "switch" and rng.random() < 0.5
                             else rng.choice(pool))
            minimum = 0
            if kind == "switch":
                targets = pool
                block.density = rng.choice(DENSITIES) if density == "mixed" else density
                if index in plans:
                    targets = list(range(index + 1, plans[index] + 1))
                    block.default = rng.choice([*targets, *pool])
                    # Tables need three cases and, mostly, a dense range.
                    minimum = 3
                    if density == "mixed" and rng.random() < 0.8:
                        block.density = rng.choice(("dense", "window", "strided"))
                values = case_values(rng, width, max_cases, block.density, minimum)
                block.targeting, block.cases = assign_targets(rng, values, targets, block.default)
                add_selector(rng, block, values, targets, max_cases)
            elif kind == "branch":
                block.cases = ((1, rng.choice(pool)),)
        blocks.append(block)
    annotate(rng, blocks, joins)
    attributes = []
    if rng.random() < 0.15:
        attributes.append('"no-jump-tables"="true"')
    if rng.random() < 0.15:
        attributes.append("optsize")
        if rng.random() < 0.5:
            attributes.append("minsize")
    layout = list(range(1, count))
    rng.shuffle(layout)
    return Program(seed, blocks, [0, *layout], tuple(attributes))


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
    return run([*riscv_target.qemu_runner_prefix(), "sh", "-c", riscv_target.QEMU_RUNNER, "sh",
                riscv_target.QEMU_CPU, str(max(1, int(args.timeout)))], "qemu", input_file="program.elf")


# Triple and default -mattr per backend-tv architecture, as in backend-tv-sweep.py.
BACKEND_TV_ARCHES = {
    "riscv64": ("riscv64-unknown-linux-gnu", "+rva23u64"),
    "aarch64": ("aarch64-unknown-linux-gnu", ""),
}
BACKEND_TV_SUMMARY = {
    "correct": "correct transformations",
    "incorrect": "incorrect transformations",
    "failed-to-prove": "failed-to-prove transformations",
    "alive-error": "Alive2 errors",
}
# As in backend_tv/scripts/backend-tv-sweep.py: the first line that says why.
BACKEND_TV_DETAIL = re.compile(r"(LLVM ERROR:.*|ERROR:.*|^.*Assertion .* failed.*|"
                               r"^.*cannot be lifted|Fatal error, exiting)$", re.M)


def classify_backend_tv(returncode: int, output: str) -> str:
    """Classify a backend-tv run by its summary, like backend-tv-sweep.py does."""
    counts = {}
    for status, label in BACKEND_TV_SUMMARY.items():
        match = re.search(rf"^\s*(\d+) {label}$", output, re.M)
        counts[status] = int(match.group(1)) if match else 0
    if counts["incorrect"]:
        return "incorrect"
    if returncode < 0:
        return f"signal-{-returncode}"
    for status in ("alive-error", "failed-to-prove", "correct"):
        if counts[status]:
            return status
    return "error" if returncode else "no-summary"


def check_backend_tv(directory: Path, args: argparse.Namespace, run, result: dict,
                     arch: str) -> None:
    """For each level, optimize for the target with opt, then run backend-tv."""
    triple, mattr = BACKEND_TV_ARCHES[arch]
    mattr = args.backend_tv_mattr.get(arch, mattr)
    target = [f"-mtriple={triple}", *([f"-mattr={mattr}"] if mattr else [])]
    for level in args.opt_levels:
        check = f"{arch}-O{level}"
        source = f"{check}.ll"
        if not run([args.opt, *target, f"-O{level}", "-S", "program.ll", "-o", source],
                   f"opt-{check}"):
            return
        stage = f"backend-tv-{check}"
        # No SMT query timeout (UINT_MAX is Z3's "none"): --timeout kills the
        # whole process instead, unless --backend-tv-arg sets --smt-to.
        smt_to = [] if any(re.match(r"--?smt-to\b", arg) for arg in args.backend_tv_arg) \
            else ["--smt-to=4294967295"]
        command = [args.backend_tv, *target, "--always-verify", "--terse",
                   "--fn=switch_fuzz", *smt_to, *args.backend_tv_arg, source]
        with (directory / "commands.txt").open("a") as log:
            log.write(shlex.join(command) + "\n")
        began = time.monotonic()
        try:
            proc = subprocess.run(command, cwd=directory, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  timeout=args.timeout)
            output = proc.stdout.decode(errors="replace")
            status = classify_backend_tv(proc.returncode, output)
        except subprocess.TimeoutExpired as error:
            output = (error.stdout or b"").decode(errors="replace")
            status = "timeout"
        except OSError as error:
            output, status = str(error), "error"
        if status == "failed-to-prove" and re.search(r"^ERROR: Timeout$", output, re.M):
            # An SMT query hit --smt-to, as opposed to an approximation.
            status = "smt-timeout"
        (directory / f"{stage}.log").write_text(output)
        result["statuses"][check] = status
        result["seconds"][check] = round(time.monotonic() - began, 1)
        if status == "correct":
            continue
        match = BACKEND_TV_DETAIL.search(output)
        detail = f" ({match.group(1).strip()[:200]})" if match else ""
        if status in ("alive-error", "failed-to-prove", "smt-timeout", "timeout"):
            result["inconclusive"].append(f"{stage}: {status}{detail}")
            continue
        result["failure"] = f"{stage}: {status}{detail}"
        return


def run_case(seed: int, args: argparse.Namespace, root: Path) -> dict:
    directory = root / f"seed-{seed}"
    directory.mkdir()
    program = generate(seed, args.max_blocks, args.max_cases, args.widths, args.density)
    function = program.function_ir(annotate=not args.veir_rv64, arguments=bool(args.backend_tv))
    (directory / "program.ll").write_text(function)
    # "tests" counts input vectors in executions that passed, not generated ones.
    result = {"seed": seed, "tests": 0, "failure": "", "directory": str(directory)}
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

    if args.backend_tv:
        result.update(inconclusive=[], statuses={}, seconds={})
        failures = []
        for arch in BACKEND_TV_ARCHES:
            # A failure ends only its own architecture's remaining levels.
            result["failure"] = ""
            check_backend_tv(directory, args, run, result, arch)
            if result["failure"]:
                failures.append(result["failure"])
        result["failure"] = "; ".join(failures)
        if not result["failure"] and not result["inconclusive"] and not args.keep:
            shutil.rmtree(directory)
        return result
    tests = program.tests(args.random_tests)
    (directory / "harness.ll").write_text(harness_ir(tests, freestanding=args.veir_rv64))
    (directory / "repro.ll").write_text(function + harness_ir(tests, declare=False,
                                                             freestanding=args.veir_rv64))
    (directory / "tests.json").write_text(json.dumps(tests))
    if args.veir_rv64:
        if check_veir(directory, args, run, result):
            if not args.compile_only:
                result["tests"] = len(tests)
            if not args.keep:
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
        result["tests"] += len(tests)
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
    parser.add_argument("--timeout", type=float, default=30, help="seconds per compiler/executable/backend-tv invocation, after which it is "
                             "killed; backend-tv itself runs with no SMT timeout (default: 30)")
    parser.add_argument("--clang-arg", action="append", default=[], help="extra argument (use --clang-arg=VALUE)")
    parser.add_argument("--compile-only", action="store_true", help="check code generation only; supports cross targets")
    parser.add_argument("--veir-rv64", action="store_true", help="test VeIR's RV64 backend under QEMU (default widths: 1..64)")
    parser.add_argument("--veir-passes", default="riscv", help="VeIR pipeline for --veir-rv64")
    parser.add_argument("--veir-bin-dir", type=Path,
                        default=Path(__file__).resolve().parents[1] / ".lake/build/bin")
    parser.add_argument("--backend-tv", type=Path,
                        help="check riscv64 and aarch64 code generation with this Alive2 "
                             "backend-tv instead of running code")
    parser.add_argument("--opt", default="opt",
                        help="opt for --backend-tv; ideally from the LLVM that backend-tv links")
    parser.add_argument("--backend-tv-mattr", action="append", default=[], metavar="ARCH=FEATURES",
                        help="target features for opt and backend-tv on one architecture; repeatable "
                             "(default: riscv64=+rva23u64, none for aarch64)")
    parser.add_argument("--backend-tv-arg", action="append", default=[],
                        help="extra backend-tv argument (use --backend-tv-arg=VALUE)")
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
    mattrs = [value.partition("=") for value in args.backend_tv_mattr]
    if any(arch not in BACKEND_TV_ARCHES or not equals for arch, equals, _ in mattrs):
        parser.error("--backend-tv-mattr must be riscv64=FEATURES or aarch64=FEATURES")
    args.backend_tv_mattr = {arch: features for arch, _, features in mattrs}
    if args.backend_tv and (args.veir_rv64 or args.compile_only):
        parser.error("--backend-tv cannot be combined with --veir-rv64 or --compile-only")
    if args.veir_rv64 and not args.widths:
        args.widths = tuple(range(1, 65))
    return args


def main() -> int:
    args = parse_args()
    if args.emit:
        program = generate(args.seed, args.max_blocks, args.max_cases, args.widths, args.density)
        if args.backend_tv:
            # Just the function backend-tv checks; the driver needs %inputs.
            output = program.function_ir(arguments=True)
        else:
            output = (program.function_ir(annotate=not args.veir_rv64)
                      + harness_ir(program.tests(args.random_tests), declare=False,
                                   freestanding=args.veir_rv64))
        if str(args.emit) == "-":
            sys.stdout.write(output)
        else:
            args.emit.write_text(output)
        return 0
    tools = {"backend_tv", "opt"} if args.backend_tv else {"clang"}
    for name in tools:
        found = shutil.which(str(Path(getattr(args, name)).expanduser()))
        if found is None:
            raise SystemExit(f"{name.replace('_', '-')} not found: {getattr(args, name)}")
        setattr(args, name, str(Path(found).absolute()))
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
    versions = []
    for tool in sorted(getattr(args, name) for name in tools):
        version = subprocess.run([tool, "--version"], capture_output=True, text=True,
                                 stdin=subprocess.DEVNULL, timeout=args.timeout)
        versions.append(f"{tool}:\n{version.stdout}{version.stderr}")
    (root / "compiler.txt").write_text("\n".join(versions))
    print(f"seed={args.seed}, iterations={args.iterations}, jobs={args.jobs}, artifacts={root}", flush=True)
    start, completed, tests, failures = time.monotonic(), 0, 0, []
    # backend-tv: one status per (program, architecture, opt level) check.
    checks: dict[str, int] = {}
    inconclusive = []
    # Generation, oracle evaluation and IR formatting are CPU-bound Python.
    # Processes let these stages use multiple cores on GIL-enabled Python.
    workers = min(args.jobs, args.iterations)
    with ProcessPoolExecutor(max_workers=workers,
                             mp_context=multiprocessing.get_context("spawn")) as executor:
        seeds = iter(range(args.seed, args.seed + args.iterations))
        # Bound the queue so large campaigns do not allocate every future up
        # front. Refill as cases finish, without waiting for a whole batch.
        pending: dict = {}

        def submit(seed: int) -> None:
            pending[executor.submit(run_case, seed, args, root)] = seed

        for _ in range(min(args.iterations, 2 * workers)):
            submit(next(seeds))
        while pending:
            done, _ = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                seed = pending.pop(future)
                try:
                    result = future.result()
                except Exception as error:
                    # The worker's traceback is chained onto the re-raised error.
                    trace = root / f"seed-{seed}-exception.txt"
                    trace.write_text("".join(traceback.format_exception(
                        type(error), error, error.__traceback__)))
                    result = {"seed": seed, "tests": 0, "directory": str(trace),
                              "failure": f"exception: {type(error).__name__}: {error}"}
                next_seed = next(seeds, None)
                if next_seed is not None:
                    submit(next_seed)
                completed += 1
                tests += result["tests"]
                for status in result.get("statuses", {}).values():
                    checks[status] = checks.get(status, 0) + 1
                if result.get("inconclusive"):
                    inconclusive.append(result)
                with (root / "results.jsonl").open("a") as log:
                    log.write(json.dumps(result) + "\n")
                if result["failure"]:
                    failures.append(result)
                    print(f"FAIL seed={result['seed']} {result['failure']} ({result['directory']})", flush=True)
                if completed % 10 == 0 or completed == args.iterations:
                    if args.backend_tv:
                        tally = ", ".join(f"{count} {status}" for status, count in sorted(checks.items()))
                        passed = f"{sum(checks.values())} checks ({tally or 'none'})"
                    else:
                        passed = f"{tests} input vectors passed"
                    print(f"{completed}/{args.iterations} programs, {passed}, "
                          f"{len(failures)} failing programs, {time.monotonic() - start:.1f}s", flush=True)
    summary = {"programs": completed, "input_vectors_passed": tests, "failures": failures}
    if args.backend_tv:
        summary = {"programs": completed, "checks": checks,
                   "failures": failures, "inconclusive": inconclusive}
    (root / "summary.json").write_text(json.dumps(summary, indent=2))
    return int(bool(failures))


if __name__ == "__main__":
    sys.exit(main())
