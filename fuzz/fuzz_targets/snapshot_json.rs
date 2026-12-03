// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2113: mutated snapshot JSON through the current-state clause spine.

#![no_main]

use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("TC-465", "FR-106-AC-3")]
fn snapshot_json(data: &[u8]) {
    let report = fsl_bench::snapshot_json::run(data)
        .unwrap_or_else(|error| panic!("snapshot runner failed before admission: {error}"));
    let exit_code = report.disposition.exit_code();
    assert_ne!(
        exit_code, 30,
        "an admitted snapshot reached runtime_invariant"
    );
}

fuzz_target!(|data: &[u8]| snapshot_json(data));
