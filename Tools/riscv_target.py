"""RISC-V Linux target shared by the compiler drivers and QEMU.

Keep the triple, ABI and features in sync with Veir/MIRPrinter.lean, which
emits them directly into standalone MIR along with the lp64d call masks.
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess

TRIPLE = "riscv64-unknown-linux-gnu"
ABI = "lp64d"
VEIR_EXTENSIONS = ("zba", "zbb", "zbs", "zbc", "zbkb", "zicond")
MARCH = "rv64g_" + "_".join(VEIR_EXTENSIONS)
# Expand G for llc, which accepts individual features rather than -march.
# Keep compression off in both the driver and per-function MIR features:
# mixed 16/32-bit instructions incur extra fetches on gem5's TimingSimpleCPU.
FEATURES = ",".join(f"+{ext}" for ext in
                    ("m", "a", "f", "d", "zicsr", "zifencei", *VEIR_EXTENSIONS)) + ",-c"
CLANG_TARGET_FLAGS = (f"--target={TRIPLE}", f"-march={MARCH}", f"-mabi={ABI}")
# On Linux clang finds the riscv64 cross sysroot by itself; elsewhere (macOS)
# RISCV_SYSROOT names a copy of it.
CLANG_SYSROOT_FLAGS = ((f"--sysroot={os.environ['RISCV_SYSROOT']}",)
                       if "RISCV_SYSROOT" in os.environ else ())
# clang links a PIE by default on Linux, so llc must use the PIC relocation model too:
# otherwise it puts constants holding addresses (e.g. LLVM's switch lookup tables of
# string pointers) in .rodata, where lld rejects their absolute relocations.
LLC_TARGET_FLAGS = (f"-mtriple={TRIPLE}", f"-mattr={FEATURES}", f"-target-abi={ABI}",
                    "-relocation-model=pic")
# QEMU's rv64 CPU enables C by default; disable it so compressed instructions trap.
QEMU_CPU = "rv64,c=false," + ",".join(f"{ext}=true" for ext in VEIR_EXTENSIONS)

# Programs linked against system libraries must allow whatever those libraries were
# built for: Ubuntu 24.04's riscv64 glibc is rv64gc, so C must stay on. Ubuntu 26.04's
# is built for RVA23, and its libc and libm also use V, Zcb, Zfa and Zvkb. Name the
# extensions one by one rather than use QEMU's rva23u64 CPU, which older QEMUs (such
# as the one in the Lima VM) lack. Beyond those, allow only the extensions VeIR
# targets, so that anything else VeIR's code uses traps. Compressed instructions
# can't come from VeIR: its assembly is assembled with MARCH, which leaves C out.
LIBC_EXTENSIONS = ("v", "zcb", "zfa", "zvkb")
QEMU_LIBC_CPU = "rv64," + ",".join(f"{ext}=true"
                                   for ext in (*LIBC_EXTENSIONS, *VEIR_EXTENSIONS))
# The Lima VM that runs QEMU on macOS, where qemu-riscv64 doesn't exist.
RISCV_VM = "rv64"
# Runs the ELF read from stdin, so that the VM needn't see the file; $1 is the -cpu
# spec, $2 the timeout in seconds.
QEMU_RUNNER = ('f=$(mktemp) && cat >"$f" && chmod +x "$f" && '
               'timeout "$2" qemu-riscv64 -cpu "$1" "$f"; rc=$?; rm -f "$f"; exit $rc')


def qemu_runner_prefix() -> list[str] | None:
    """Run commands locally if QEMU is in PATH, else in Lima; None if neither is available."""
    if shutil.which("qemu-riscv64"):
        return []
    limactl = shutil.which("limactl")
    if limactl:
        return [limactl, "shell", RISCV_VM]
    return None


def sysroot_found() -> bool:
    """Whether clang can find a riscv64 Linux sysroot to link against."""
    # clang prints the bare file name when it can't locate the file in the
    # target's sysroot.
    result = subprocess.run(["clang", *CLANG_TARGET_FLAGS, *CLANG_SYSROOT_FLAGS,
                             "-print-file-name=crt1.o"],
                            capture_output=True, stdin=subprocess.DEVNULL)
    return result.returncode == 0 and os.path.isabs(result.stdout.decode().strip())


def retarget_mir(mir: str) -> str:
    """Normalize per-function features, which override llc's -mattr, to our target."""
    return re.sub(r'"target-features"="[^"]*"', f'"target-features"="{FEATURES}"', mir)
