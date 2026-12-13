// SPDX-License-Identifier: AGPL-3.0-or-later
use super::loop_proof_projection_requires_fallback;
use fsl_package::{BareSelectionFailure, SlotSelectionFailure};
use ix_trace_rs::trace;

#[trace("FR-940-AC-65")]
#[test]
fn slot_selection_fault_does_not_request_source_fallback() {
    let failure = BareSelectionFailure::Slot(SlotSelectionFailure::Fault(
        filament_semantic_value::catalog::InternalFault::new(
            "test",
            "loop-proof-selection-invariant",
        ),
    ));

    assert!(matches!(
        loop_proof_projection_requires_fallback(failure),
        Err(BareSelectionFailure::Slot(SlotSelectionFailure::Fault(_)))
    ));
}
