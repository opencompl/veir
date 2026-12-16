# VeIR Mono-Repo

This is the VeIR mono-repo, which besides the Verified Intermediate Representation
project described below, also contains the following subprojects:

* [lean-ctrees](./lean-ctrees/README.md), a Lean implementation of the Choice Trees data structure, and
* [QPFTypes](./QPFTypes/README.md), a Lean library for defining coinductive types.

See the relevant subproject's README for more details.

## Verified Intermediate Representation

VeIR is a compiler infrastructure written in Lean that offers both an
[MLIR](https://mlir.llvm.org/)-style imperative design and
(optional) ITP-level verification.
VeIR connects with MLIR via the MLIR textual format, making it
easy to combine MLIR and VeIR tools.

| VeIR Features                                         | Complete   | Verified |
|-------------------------------------------------------|------------| ---------|
| MLIR core data structures (block, operation, region)  | ✅         | 🔒        |
| define dialects                                       | ✅ (basic) |           |
| pass infrastructure                                   | ✅         |           |
| peephole rewriter                                     | ✅         |           |
| peephole rewriter (declarative)                       |            |           |
| interpreter framework                                 | ✅         |           |

## Building and testing

Building VeIR requires [Lean 4 and its build tool Lake](https://lean-lang.org/install/).

Common tasks are wrapped in the [`Makefile`](Makefile): `make build` to build and
`make tests` to run the tests. Run `make` to list every target.

Lake builds ExArray's native C code with Lean's bundled LLVM toolchain.
Non-Nix builds need GMP development headers and `pkg-config` (or `pkgconf`).

With Nix, `nix develop` enters a development shell containing Lean's toolchain
manager and all native and Python dependencies needed by those Make targets.
Executable targets like `veir-opt` and `veir-interpret` can be run with `nix run
.#veir-opt`, `nix run .#veir-interpret`, etc. For convenience, makefile targets
are also exposed as flake apps with `nix run .#build` and `nix run .#tests`;
`nix run .` displays the Makefile help.
If both [`direnv`](https://direnv.net) and Nix are installed, run `direnv allow`
to automatically activate the development shell whenever you enter the project
directory.

Our testing framework is split into two parts: unit tests written in Lean and
[FileCheck](https://llvm.org/docs/CommandGuide/FileCheck.html) tests for the
command line tool `veir-opt`. The FileCheck tests require
[uv](https://docs.astral.sh/uv/) to be installed.

Run a single benchmark with `lake exe run-benchmarks <name>` (see
[`Veir/Benchmarks.lean`](Veir/Benchmarks.lean) for the available names).

## From C to VeIR

`Tools/vcc` is a C compiler driver built around VeIR. Clang translates the C
to LLVM IR at `-O0`, which is imported into MLIR, optimized by VeIR (with `-O`),
and lowered to 64-bit RISC-V Linux code by VeIR's own backend. `vcc`, `veir2mir`,
and `vsmith` use the Linux hard-float ABI (`lp64d`) on `rv64gc` plus the `zba`,
`zbb`, `zbs`, `zbc`, `zbkb`, and `zicond` extensions. VeIR selects instructions,
and `llc` allocates registers and prints the assembly, which `clang` then
assembles and links.

Prerequisites: LLVM and MLIR, as described below in
[Installing LLVM and MLIR](#installing-llvm-and-mlir), and the environment
described in
[Setting up a RISC-V user-mode environment](#setting-up-a-risc-v-user-mode-environment).

For example, compile the sudoku solver in [`Test/Vcc/sud/sud.c`](Test/Vcc/sud/sud.c) and
run it on the puzzle in [`Test/Vcc/sud/sud3.txt`](Test/Vcc/sud/sud3.txt):
```bash
Tools/vcc -O Test/Vcc/sud/sud.c -o sud
Tools/rv64-run sud Test/Vcc/sud/sud3.txt
```
It prints the puzzle, then its solution. `Tools/rv64-run` runs the program under
`qemu-riscv64`, or on macOS inside the Lima VM, where the program and its input
file must be under your home directory.

`Tools/v++` is a symlink to `vcc` that selects Clang's C++ driver defaults:
it treats C sources as C++ and links the target's default C++ runtime. For
example, compile the same C-compatible program as C++:
```bash
cp Test/Vcc/run_primes.c /tmp/primes.cpp
Tools/v++ /tmp/primes.cpp -o primes-cxx
Tools/rv64-run primes-cxx
```
The RISC-V sysroot must include the C++ libraries (provided by
`g++-riscv64-linux-gnu` in the setup below). On macOS, recopy the sysroot after
installing that package in the VM. Both drivers recognize C++ source suffixes
such as `.cpp`, `.cc`, `.cxx`, and `.C`, and preprocessed `.ii` files, and send
them through VeIR. C++ support is initially tested on C-compatible programs;
this does not yet establish support for exceptions or the full C++ library.

Other options show the intermediate stages or swap parts of the pipeline:
- `--emit-mlir` writes the MLIR that VeIR produced, `--emit-llvm` that MLIR
  translated back to LLVM IR, and `-S` the RISC-V assembly.
- `--llvm-O2` runs LLVM's `opt -O2` (minus vectorization) before VeIR sees the code.
- `--llvm-backend` translates VeIR's output back to LLVM IR and lets `clang`
  generate the code. This is useful for programs that use constructs VeIR's
  backend can't handle yet, such as `switch` statements and some stack
  allocations.
- `--parallel` compiles several sources at once, up to one per CPU, when
  building an executable from them.
- `--debug` keeps the temporary files and prints each command it runs.

## Installing LLVM and MLIR

LLVM and MLIR are optional: VeIR builds without them, and the tests that need
them are skipped when they aren't in `PATH`. But they are useful for getting
real code into and out of VeIR. The
[C to VeIR](#from-c-to-veir) workflow, `Tools/vcc`, and `Tools/vsmith --riscv`
all use `clang`, `opt`, `llc`, `ld.lld`, `mlir-translate`, and `mlir-opt`.

VeIR works with either LLVM/MLIR 23 or a recent nightly snapshot of LLVM 24, with
the RISC-V target enabled. Our tests assume LLVM/MLIR 23.1.3, the version CI uses
(see [`.github/docker/namespace-base-image.Dockerfile`](.github/docker/namespace-base-image.Dockerfile)).
On Debian or Ubuntu, [apt.llvm.org](https://apt.llvm.org) packages both. Its
`llvm.sh` script adds the repository and installs clang and lld; `llc`, `opt`,
and the MLIR tools are separate packages. For LLVM/MLIR 23:
```bash
wget https://apt.llvm.org/llvm.sh
sudo bash llvm.sh 23
sudo apt-get install -y llvm-23 mlir-23-tools
export PATH=/usr/lib/llvm-23/bin:$PATH
```

For the LLVM 24 snapshot, use `24` in place of `23` throughout. apt.llvm.org
installs the latest LLVM 23 point release, which may be newer than 23.1.3; to
match CI exactly, build the `llvmorg-23.1.3` tag from source.

Elsewhere, including macOS, build LLVM from source with the `mlir` and `lld`
projects enabled, and put the build's `bin` directory first in `PATH`.

## Setting up a RISC-V user-mode environment

VeIR's RISC-V backend is tested by running 64-bit RISC-V Linux executables
under QEMU's user-mode emulator, `qemu-riscv64`. The setup below also gives
you a riscv64 cross toolchain for compiling and debugging your own programs.

### Linux

On Debian or Ubuntu, install the cross toolchain and user-mode QEMU:
```bash
sudo apt-get install -y \
  gcc-riscv64-linux-gnu g++-riscv64-linux-gnu libc6-dev-riscv64-cross \
  qemu-user qemu-user-binfmt gdb-multiarch
```

`qemu-user-binfmt` registers QEMU with the kernel so that riscv64 executables
can be run directly. Dynamically linked executables also need to find the
riscv64 C library:
```bash
export QEMU_LD_PREFIX=/usr/riscv64-linux-gnu
```

`Tools/vcc` and `Tools/vsmith` also need LLVM; see
[Installing LLVM and MLIR](#installing-llvm-and-mlir).

### macOS

`qemu-riscv64` only runs on Linux hosts, so on macOS the emulator runs inside a
small Linux VM managed by [Lima](https://lima-vm.io). Create a VM named `rv64`
(this is the name `vsmith` looks for). Your home directory is mounted in the VM
at the same path:
```bash
brew install lima
limactl start --name=rv64 --vm-type=vz --mount-writable template:ubuntu-24.04
```

Then install the packages from the Linux section inside the VM. Set
`QEMU_LD_PREFIX` in the VM's `/etc/environment` rather than a shell profile, so
that commands run with `limactl shell rv64 <command>` see it too. Lima reuses its
SSH connection, so `--reconnect` is needed once for the setting to take effect:
```bash
limactl shell rv64 sudo apt-get update
limactl shell rv64 sudo apt-get install -y \
  gcc-riscv64-linux-gnu g++-riscv64-linux-gnu libc6-dev-riscv64-cross \
  qemu-user qemu-user-binfmt gdb-multiarch clang lld
limactl shell rv64 sh -c \
  "echo QEMU_LD_PREFIX=/usr/riscv64-linux-gnu | sudo tee -a /etc/environment"
limactl shell --reconnect rv64 true
```

Use `limactl shell rv64` to open a shell in the VM, or `limactl shell rv64
<command>` to run a single command. `limactl stop rv64` and `limactl start
rv64` stop and restart it. Inside the VM, your macOS home directory is at the
same path (for example `/Users/<you>`), but the VM's own `~` is a different
directory.

To compile for riscv64 Linux on the Mac itself, as `Tools/vcc` does, you need
LLVM (see [Installing LLVM and MLIR](#installing-llvm-and-mlir)). Clang also
needs a copy of the VM's riscv64 headers and libraries. Copy them out of the VM
and point `RISCV_SYSROOT` at the copy (add the `export` to your shell profile):
```bash
mkdir -p ~/.local/riscv64-linux-gnu-sysroot
limactl shell rv64 tar -C / -cf - usr/riscv64-linux-gnu usr/lib/gcc-cross/riscv64-linux-gnu \
  | tar -C ~/.local/riscv64-linux-gnu-sysroot -xf -
export RISCV_SYSROOT=~/.local/riscv64-linux-gnu-sysroot
```

Then link with `lld`, and run the result in the VM:
```bash
clang --target=riscv64-linux-gnu --sysroot=$RISCV_SYSROOT -fuse-ld=lld -O2 Test/Vcc/primes.c -o primes-rv
limactl shell rv64 $PWD/primes-rv
```

The program must be under your home directory for the VM to see it.

### Checking the setup

On Linux, or in a shell inside the VM on macOS, from the root of this repository
(each program should exit with status 29):
```bash
riscv64-linux-gnu-gcc -O2 Test/Vcc/primes.c -o primes-rv; ./primes-rv; echo $?
riscv64-linux-gnu-gcc -O2 -static Test/Vcc/primes.c -o primes-rv-static; ./primes-rv-static; echo $?
clang --target=riscv64-linux-gnu -O2 Test/Vcc/primes.c -o primes-clang; ./primes-clang; echo $?
```

Once `qemu-riscv64` works (directly, or in the `rv64` VM) and clang can link
against a riscv64 sysroot (on macOS, through `RISCV_SYSROOT`), lit runs the
tests marked `REQUIRES: rv64-exec`, which execute riscv64 programs through
`%rv64-run` (`Tools/rv64-run`); otherwise it skips them. QEMU runs them on an
`rv64` CPU with the extensions VeIR targets added, plus those the riscv64 C
library needs (see `QEMU_LIBC_CPU` in `Tools/riscv_target.py`). VeIR's own code
is assembled for `rv64g` and VeIR's extensions only, so it can't use any others.

To debug a program, start it under QEMU's GDB stub and attach `gdb-multiarch`:
```bash
qemu-riscv64 -g 1234 ./primes-rv-static &
gdb-multiarch -ex 'set architecture riscv:rv64' -ex 'target remote :1234' ./primes-rv-static
```

## Running vsmith in RISC-V mode

[`Tools/vsmith`](Tools/vsmith) is a differential fuzzer: it generates random
programs and checks that `veir-interpret` gives the same result before and after
optimization. With `--riscv` it runs the RISC-V pipeline instead, and it also
lowers each optimized program to LLVM MIR, compiles it into a static riscv64
Linux executable, runs it under `qemu-riscv64`, and checks that the value it
returns matches the interpreter's:
```bash
lake build
Tools/vsmith --riscv --iterations 1000
```

This needs, in your PATH:

- `llc`, `clang`, and `ld.lld` from LLVM 23 or a recent LLVM 24 snapshot,
  with the RISC-V target enabled (see [Installing LLVM and MLIR](#installing-llvm-and-mlir)).
- Either `qemu-riscv64` (Linux), or `limactl` with a running Lima VM named `rv64`
  (macOS). When `qemu-riscv64` is not in PATH, vsmith runs each executable in
  the VM with `limactl shell rv64`.

Pass `--no-mir-exec` to skip compiling and running, and only compare interpreter
results. Other useful options are `--seed` to reproduce a run, `--workers` to
limit parallelism, and `--keep` to keep the work directory after a successful
run. It is always kept when a mismatch is found. The executable for a failing
case is left there as `<case>.elf`, so you can rerun it with `qemu-riscv64` and
debug it as described above.
