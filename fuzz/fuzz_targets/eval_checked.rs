// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2116: execute generated checked programs through the replay spine.

#![no_main]

use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("FR-100-AC-24")]
fn eval_checked(data: &[u8]) {
    let program = fsl_bench::eval_checked::from_bytes(data)
        .unwrap_or_else(|stop| panic!("the bounded generator stopped: {stop:?}"));
    if let Err(refusal) = fsl_bench::eval_checked::run(program) {
        assert_ne!(
            refusal.code(),
            fsl_foundation::Code::RuntimeInvariant,
            "the checked run failed with runtime_invariant"
        );
    }
}

fuzz_target!(|data: &[u8]| eval_checked(data));
