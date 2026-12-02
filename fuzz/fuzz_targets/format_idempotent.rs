// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-003-AC-14: admitted complete-V1 source keeps its tokens and tree.
//! spec-fuzz: obligation=FR-003-AC-14 harness=cargo-fuzz entry=fsl_cst::format::format origin=advised

#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    fsl_bench::format_idempotent::fuzz_fr_003_ac_14(data);
});
