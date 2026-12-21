// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1274 (FR-491-AC-6): a consumer reaches `evaluate_clause` and every type
//! of its request and result through the `fsl_replay` root alone. This file
//! reaches the operation through `fsl_replay` root items and obtains finite
//! value limits from the shared fixture helper.

use std::collections::BTreeMap;

use fsl_replay::{
    evaluate_clause, AnchorKind, Cancel, ClauseEvaluation, ClauseEvaluationRequest,
    ClauseIncomplete, ClauseObservation, ClauseRefusal, ClauseRunStage, DependencyInput,
    ModelPackageInput, ObservationLimits, SelectedAnchor, SourceIdentity, SpineLimits,
};
use ix_trace_rs::trace;

fn request(bytes: &[u8]) -> ClauseEvaluationRequest {
    ClauseEvaluationRequest {
        source: SourceIdentity::new("a", "u"),
        package_name: "fixture".to_owned(),
        path: "unit.native".to_owned(),
        bytes: bytes.to_vec(),
        packages: ModelPackageInput::new(),
        dependencies: DependencyInput::default(),
        clause: "C".to_owned(),
        observation: ClauseObservation::PreCall {
            snapshot: b"{}".to_vec(),
            self_object: None,
            parameters: BTreeMap::new(),
        },
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: fsl_replay_base::test_support::scalar_limits(),
        cancel: Cancel::new(),
    }
}

#[trace("TC-1274", "FR-491-AC-6")]
#[test]
fn the_entry_and_its_types_are_reachable_from_the_root_alone() {
    // An empty unit and an unreadable snapshot are refused with root types.
    assert!(matches!(
        evaluate_clause(request(b"")),
        ClauseEvaluation::Refused(ClauseRefusal::EmptySource)
    ));
    assert!(matches!(
        evaluate_clause(request(b"not a unit")),
        ClauseEvaluation::Refused(ClauseRefusal::UnreadableObservation)
    ));
    // The remaining result and observation types are nameable.
    let _: Option<ClauseIncomplete> = None;
    let _ = ClauseRunStage::Compile;
    let _ = ClauseObservation::Current {
        snapshot: Vec::new(),
        anchor: SelectedAnchor {
            kind: AnchorKind::Handler,
            name: String::new(),
        },
        self_object: None,
    };
}
