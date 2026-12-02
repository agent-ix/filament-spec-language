// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2113: mutated snapshot JSON through the current-state clause spine.

#![no_main]

use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("TC-465", "FR-106-AC-2", "FR-109-AC-1")]
fn snapshot_json(data: &[u8]) {
    let exit_code = fsl_bench::snapshot_json::run(data)
        .unwrap_or_else(|error| panic!("snapshot runner failed before admission: {error}"));
    assert_ne!(
        exit_code, 30,
        "an admitted snapshot reached runtime_invariant"
    );
}

fuzz_target!(|data: &[u8]| snapshot_json(data));
