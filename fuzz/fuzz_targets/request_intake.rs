// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fuzz the real command request-file intake with a fixed source/model context.

#![no_main]

use fsl_bench::request_intake::RequestIntake;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    // A per-input guard removes the scratch files on normal completion.
    RequestIntake::prepare()
        .expect("scratch fixtures")
        .exercise(data);
});
