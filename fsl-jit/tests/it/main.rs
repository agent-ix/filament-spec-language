// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-jit` tests: the JIT against the interpreter over source compiled
//! through S1 to S4, tagged with the TC and AC ids they back.

mod aot_projection;
mod backend_conformance;
mod clause;
mod common;
mod coverage;
mod differential;
mod lifecycle;
mod named_object_sum;
mod parallel_sum;
mod parity;
mod public_execution;
mod recursion;
mod result_type;
mod unsupported_calls;
mod wide_integer_argument;

const TEST_PACKAGE_NAME: &str = "population_columns";
