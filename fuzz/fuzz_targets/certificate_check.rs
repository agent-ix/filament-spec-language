// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded certificate mutations through independent qualified-core checkers.

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    fsl_bench::certificate_check::fuzz(data);
});
