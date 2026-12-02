// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-002-AC-6: bounded bytes and keyword splices through the S1 parser.
//! spec-fuzz: obligation=FR-002-AC-6 harness=cargo-fuzz entry=fsl_cst::parse origin=advised

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    fsl_bench::parse_bytes::fuzz_fr_002_ac_6(data);
});
