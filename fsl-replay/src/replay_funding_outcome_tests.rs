// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native value funding failures through the facade's outcome document.

use crate::{Code, ReplayRefusal};
use filament_semantic_value::catalog::Category;
use fsl_replay_certificate_check::execute::refusal::ReplayAllocation as _;
use ix_trace_rs::trace;
/// A checked value copy retains its own funding failure without borrowing a
/// proof-basis or codec-specific refusal label.
#[trace("FR-531-AC-69", "FR-286-AC-21", "FR-286-AC-43")]
#[test]
fn value_materialization_preserves_funding_failure_kind() {
    use filament_exact::{Needed, PhysicalStop, Stop};

    let allocation =
        ReplayRefusal::ValueMaterialization(Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 47,
        }));
    assert_eq!(allocation.code(), Code::ResourceExhausted);
    assert_eq!(allocation.cause(), Some("allocation-failed"));
    assert_eq!(allocation.output_admission_failure(), None);
    assert_eq!(allocation.native_allocation_requested(), Some(47));
    let allocation_document = crate::OutcomeDocument::from_replay_refusal(&allocation);
    assert_eq!(
        allocation_document.last_stage(),
        Some(crate::OutcomeStage::S8)
    );
    assert_eq!(allocation_document.category(), Category::Incomplete);
    let [allocation_diagnostic] = allocation_document.diagnostics() else {
        panic!("one allocation diagnostic");
    };
    assert_eq!(allocation_diagnostic.cause(), Some("allocation-failed"));
    assert_eq!(
        allocation_diagnostic.details(),
        serde_json::json!({
            "requested": "47",
        })
        .as_object()
    );

    let capacity = ReplayRefusal::ValueMaterialization(Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Exact(53),
    }));
    assert_eq!(capacity.code(), Code::ResourceExhausted);
    assert_eq!(capacity.cause(), Some("reservation-size-overflow"));
    assert_eq!(capacity.output_admission_failure(), None);
    assert_eq!(capacity.native_allocation_requested(), None);
    let capacity_document = crate::OutcomeDocument::from_replay_refusal(&capacity);
    assert_eq!(
        capacity_document.last_stage(),
        Some(crate::OutcomeStage::S8)
    );
    assert_eq!(capacity_document.category(), Category::Incomplete);
    let [capacity_diagnostic] = capacity_document.diagnostics() else {
        panic!("one capacity diagnostic");
    };
    assert_eq!(
        capacity_diagnostic.cause(),
        Some("reservation-size-overflow")
    );
    assert_eq!(capacity_diagnostic.details(), None);
}
