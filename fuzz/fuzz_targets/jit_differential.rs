// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1958: generated JIT/interpreter parity under cargo-fuzz.

#![no_main]

use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("FR-560-AC-5")]
fn differential(data: &[u8]) {
    fsl_bench::jit_differential::fuzz(data);
}

fuzz_target!(|data: &[u8]| differential(data));
