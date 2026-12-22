# Custom base image for the `veir-spec` Namespace runner profile, which
# `nightly-spec-compile.yml` runs on to compile SPEC CPU 2026 with `Tools/vcc`.
#
# SPEC CPU is licensed, not free to redistribute, so this file does not fetch
# it: anything fetched here would come from a URL that anyone reading this
# public repository can see. The suite lives in a private image in the
# workspace's Namespace registry instead, which only the workspace's builders
# and runners can pull, and is copied out of it below. Never `nsc registry
# share` that image, and never run a job that can see `/opt/spec` on a
# `pull_request` trigger: a pull request from a fork could copy it out.
#
# The SPEC image holds an install trimmed to what compiling needs (no `data/`
# directories, no `Docs/`), at `/opt/spec`, built `FROM scratch`. It was made
# outside this repository; see the steps in `nightly-spec-compile.yml`.
#
# Like `namespace-base-image.Dockerfile`, this file is not applied by CI. Apply
# it to the profile with
#
#   nsc github profile update --profile_id <id> \
#     --dockerfile .github/docker/namespace-spec-image.Dockerfile
#
# and check the build with
#
#   nsc github profile test-build-base-image --profile_id <id> \
#     --platform linux/amd64 --os-label ubuntu-24.04
#
# Without the last two flags it builds for arm64 too, where SPEC's amd64 tools
# cannot run, and on Ubuntu 22.04 rather than the profile's 24.04. A
# profile build has no build context, but `COPY --from=<image>` pulls an image
# rather than reading the context, so it works here as it does for `uv`.
#
# It carries only what `Tools/vcc` needs, not the interpreter cross-check
# tools of the sibling images: this profile compiles SPEC and runs no lit
# tests. Its LLVM comes from the same LLVM 23 apt suite as
# `namespace-base-image.Dockerfile`'s, so that both follow the same release.

ARG NAMESPACE_BASE_IMAGE_REF=""

# Your image must build FROM NAMESPACE_BASE_IMAGE_REF
FROM ${NAMESPACE_BASE_IMAGE_REF} AS base

# Installing needs root; the image switches back to `runner` below, which the
# GitHub runner software requires.
USER root

# `vcc` drives `clang`, `opt`, `mlir-translate`, `mlir-opt` and `llc`, and links
# riscv64 executables with `lld` against the cross glibc. The cross `g++` brings
# the riscv64 libstdc++ the C++ benchmarks link against. `git` is for `vcc
# --version`, which SPEC records, and which names the VeIR commit it ran.
#
# The LLVM apt suite has to be the base image's Ubuntu release: one built for
# another release does not install alongside its packages. It is read from the
# image rather than written down, since the profile chooses the base image.
RUN apt-get update \
 && apt-get install -y --no-install-recommends ca-certificates curl \
 && curl -fsSL https://apt.llvm.org/llvm-snapshot.gpg.key \
      -o /etc/apt/trusted.gpg.d/llvm-snapshot.asc \
 && . /etc/os-release \
 && echo "Ubuntu ${VERSION_ID} (${VERSION_CODENAME})" \
 && echo "deb http://apt.llvm.org/${VERSION_CODENAME}/ llvm-toolchain-${VERSION_CODENAME}-23 main" \
      > /etc/apt/sources.list.d/llvm.list \
 && apt-get update \
 && apt-get install -y --no-install-recommends \
      clang-23 llvm-23 lld-23 mlir-23-tools \
      g++-riscv64-linux-gnu libc6-dev-riscv64-cross \
      # leanc links through the system toolchain.
      build-essential \
      git python3 \
 && rm -rf /var/lib/apt/lists/*

# The unversioned names `vcc` calls are all in LLVM's own `bin` directory.
ENV PATH=/usr/lib/llvm-23/bin:$PATH

# The SPEC install, from the workspace's registry (`nsc workspace describe`
# prints its address). Naming it here gives nothing away: only the workspace
# can pull from it. Bump the tag with each new upload rather than pushing over
# it, so that a rebuild of this image cannot change SPEC by itself.
#
# `runner` owns it because `runcpu` writes into the install: the config file is
# copied into `config/`, and the tools keep their own scratch state there.
COPY --from=nscr.io/2411cf8f8l302/spec-cpu2026:v1 --chown=runner:runner /opt/spec /opt/spec
ENV SPEC=/opt/spec

USER runner

# Everything below installs into `runner`'s home at its default location; see
# `namespace-base-image.Dockerfile` for why it is not done as root.
ENV HOME=/home/runner
ENV PATH=/home/runner/.elan/bin:$PATH

# `elan` manages the Lean toolchain; the toolchain itself is not baked in, since
# `lean-toolchain` pins it and it belongs on the cache volume.
RUN curl -fsSL https://elan.lean-lang.org/elan-init.sh \
      | sh -s -- -y --default-toolchain none

# Fail the image build rather than a CI run if a tool is missing, is not
# reachable as `runner`, or the riscv64 C and C++ links do not work: without
# them every benchmark would fail to build, and the job would look like VeIR's
# fault. `runcpu` is tried through `shrc`, as the workflow runs it.
RUN status=0; \
    for tool in clang opt llc mlir-opt mlir-translate ld.lld python3 git elan; do \
      if out=$("${tool}" --version 2>&1); then \
        echo "ok   ${tool}: $(printf '%s' "${out}" | head -1)"; \
      else \
        echo "FAIL ${tool}: $(printf '%s' "${out}" | head -1)"; \
        status=1; \
      fi; \
    done; \
    printf 'int main(void) { return 0; }\n' > /tmp/rv64-check.c; \
    if clang --target=riscv64-unknown-linux-gnu -fuse-ld=lld /tmp/rv64-check.c \
         -o /tmp/rv64-check 2>&1; then \
      echo "ok   riscv64 C executables link"; \
    else \
      echo "FAIL riscv64 C executables do not link"; \
      status=1; \
    fi; \
    if clang --driver-mode=g++ --target=riscv64-unknown-linux-gnu -fuse-ld=lld \
         -x c++ /tmp/rv64-check.c -o /tmp/rv64-check 2>&1; then \
      echo "ok   riscv64 C++ executables link"; \
    else \
      echo "FAIL riscv64 C++ executables do not link"; \
      status=1; \
    fi; \
    rm -f /tmp/rv64-check.c /tmp/rv64-check; \
    if out=$(cd "${SPEC}" && . ./shrc && runcpu --version 2>&1); then \
      echo "ok   runcpu: $(printf '%s' "${out}" | grep -m1 -i version)"; \
    else \
      echo "FAIL runcpu: $(printf '%s' "${out}" | tail -1)"; \
      status=1; \
    fi; \
    exit "${status}"
