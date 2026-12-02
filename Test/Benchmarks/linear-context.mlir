// Exercise native generators and every rewrite driver with LEAN_ABORT_ON_NONLINEAR=1.
// No input IR is needed: the benchmarks construct their own certified programs.
// RUN: run-benchmarks add-fold-worklist 100 70
// RUN: run-benchmarks add-fold-worklist-local 100 70
// RUN: run-benchmarks add-zero-worklist 100 70
// RUN: run-benchmarks add-zero-reuse-worklist 100 70
// RUN: run-benchmarks mul-two-worklist 100 70
// RUN: run-benchmarks add-fold-forwards 100 70
// RUN: run-benchmarks add-zero-forwards 100 70
// RUN: run-benchmarks add-zero-reuse-forwards 100 70
// RUN: run-benchmarks mul-two-forwards 100 70
// RUN: run-benchmarks add-fold-worklist-sparse 100 70
// RUN: run-benchmarks add-zero-worklist-sparse 100 70
// RUN: run-benchmarks mul-two-worklist-sparse 100 70
// RUN: run-benchmarks add-fold-forwards-sparse 100 70
// RUN: run-benchmarks add-zero-forwards-sparse 100 70
// RUN: run-benchmarks mul-two-forwards-sparse 100 70
// RUN: run-benchmarks add-zero-reuse-first 100 70
// RUN: run-benchmarks add-zero-lots-of-reuse-first 100 70
