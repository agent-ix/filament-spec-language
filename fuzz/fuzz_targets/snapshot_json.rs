// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2113: arbitrary snapshot JSON through FR-106 snapshot admission and,
//! when a snapshot is admitted, every invariant, pre and post clause and the
//! frame of the fixed shop unit. The bytes steer the generated snapshots and
//! up to three mutations of them; every report must be a typed refusal or an
//! evaluated result, never an internal fault such as exit 30
//! (`fsl_bench::snapshot_json::oracle`).

#![no_main]

use fsl_bench::snapshot_json::{case, oracle, run_case};
use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("TC-465", "FR-106-AC-3")]
fn snapshot_json(data: &[u8]) {
    let case = case(data);
    // A harness error is a defect of the fixed unit or package, not of the
    // snapshot, so it panics too.
    let reports = run_case(&case).unwrap_or_else(|error| panic!("harness: {error}"));
    for report in &reports {
        if let Err(violation) = oracle(report) {
            panic!("{violation:?}\nmutations: {:?}", case.mutations);
        }
    }
}

fuzz_target!(|data: &[u8]| snapshot_json(data));
