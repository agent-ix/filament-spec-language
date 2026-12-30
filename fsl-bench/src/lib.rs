// SPDX-License-Identifier: AGPL-3.0-or-later
//! Input generators shared by this crate's criterion benchmarks
//! (`benches/*.rs`) and its one-shot probe (`src/bin/fsl-bench-probe.rs`).
//!
//! Each module builds one axis's input at a caller-chosen size `N` through
//! the layer's public API only, so the benchmarks keep compiling when a
//! layer is rewritten behind that API:
//!
//! - [`parse`]: complete-V1 source text for the S1 parser (`fsl_cst::parse`)
//!   -- N nested parentheses, or N one-line functions.
//! - [`check`]: `PackageDeclarations` for the S3 checker -- an N-function
//!   call chain, or N independent functions.
//! - [`kernel`]: checked evaluator kernels for the `evaluator/kernel` axis.
//! - [`deep_input`]: complete-V1 units nested 1 to 100,000 levels deep,
//!   built from fuzzer bytes and compiled through S1 to S4, for the
//!   `fuzz/` deep-input target (FR-356-AC-7).
//! - [`model`]: Semantic IR 2.0.0 documents carried through model intake and
//!   normalization, including the package-typed widening-redefinition shape
//!   used by the model assembly and normalization benchmark.
//! - [`recursion`]: N self-recursive functions, N recursive components.
//! - [`rss`]: the process's peak resident set size, for the probe.
//! - [`world`]: a parametrised one-type domain package, native unit and
//!   initial snapshot, checked and linked.
//! - [`mc`]: the model-check, state-graph, protocol-reach, key-encoding and
//!   statistical-sampling axes built on [`world`].
//! - [`counters`] (feature `counters`): the workload counters those axes
//!   assert.
//! - [`text_cluster`]: N mutually referencing, Text-reachable records and
//!   one structural equality, for FR-093's text-leaf walk.
//!
//! Benchmark generators report refusals as measured results. The
//! [`parse_bytes`] and [`format_idempotent`] fuzz oracles assert located
//! refusals and formatting invariants; an oracle failure fails the fuzz run.

#![forbid(unsafe_code)]

#[cfg(test)]
mod criterion_filter;

/// `count` as the `u64` criterion's throughput and the probe's counts take.
///
/// # Panics
///
/// Panics on a count above `u64::MAX`, which no benchmark input reaches.
pub fn widen(count: usize) -> u64 {
    u64::try_from(count).expect("a benchmark count fits in u64")
}

pub mod certificate_check;
pub mod check;
#[cfg(feature = "counters")]
pub mod counters;
pub mod deep_input;
pub mod eval_checked;
pub mod example_edit_replay;
pub mod example_inventory;
pub mod example_phases;
pub mod external_examples;
pub mod field_fixture;
pub mod format_idempotent;
pub mod guided_suites;
// Fuzz-only parity oracle for QSL-1958; never a production execution route.
#[cfg(any(feature = "test-support", test))]
pub mod grammar_generator;
#[cfg(any(feature = "test-support", test))]
pub mod jit_differential;
pub mod kernel;
pub mod mc;
pub mod model;
pub mod package;
pub mod package_read;
pub mod parse;
pub mod parse_bytes;
#[cfg(feature = "property-generators")]
pub mod prop;
// Fuzz-only harness: the `protocol_source` fuzz target and `fsl-replay`'s
// protocol round-trip tests enable it through `test-support`.
pub mod product_runner;
#[cfg(any(feature = "test-support", test))]
pub mod protocol_source;
pub mod prove;
pub mod qsl5114;
pub mod recursion;
pub mod request_intake;
pub mod route;
pub mod rss;
pub mod run_record;
// Fuzz-only harness: the `snapshot_json` fuzz target enables it through
// `test-support`.
#[cfg(any(feature = "test-support", test))]
pub mod snapshot_json;
pub mod temporal_trace;
pub mod text_cluster;
pub mod timed_idle;
pub mod typed_expression;
pub mod world;
