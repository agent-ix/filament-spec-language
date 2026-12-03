// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol source generation, typed refusals and checked-package round trips.

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    fsl_bench::protocol_source::fuzz_protocol_source(data);
});
