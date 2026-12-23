// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native Initial interruptions remain interruptions at the checker boundary.

use super::*;
use filament_checked::key::DeclarationKey;
use filament_exact::{Cancel, CancelCause, Stop};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay_base::model_check::counterexample::{MappingRowRef, ObjectKey};
use fsl_replay_base::proof_result::refinement_values::{EvalFailure, MappingUndetermined};
use ix_trace_rs::trace;

fn mapping(outcome: ClauseOutcome) -> Box<MappingUndetermined> {
    Box::new(MappingUndetermined {
        row: MappingRowRef::Object {
            concrete_type: DeclarationKey {
                package: "native".into(),
                node: "Counter".into(),
            },
        },
        object: Some(ObjectKey {
            population: DeclarationKey {
                package: "native".into(),
                node: "counters".into(),
            },
            key: "c".into(),
        }),
        cause: EvalFailure::Evaluation(Box::new(outcome)),
    })
}

#[trace("FR-1051-AC-44", "FR-259-AC-7", "FR-1040-AC-13")]
#[test]
fn initial_native_allocation_keeps_its_original_mapping_and_cause() {
    let original = mapping(ClauseOutcome::Allocation {
        requested: 7331,
        location: None,
    });
    let original_mapping = std::ptr::from_ref(original.as_ref());
    let EvalFailure::Evaluation(cause) = &original.cause else {
        unreachable!()
    };
    let original_cause = std::ptr::from_ref(cause.as_ref());
    let root = crate::exec_fixture::Root::new();
    let ctx = root.ctx();
    let refusal = initial_verdict(
        StepVerdict::Undetermined(Undetermined::Mapping(original)),
        0,
        &ctx,
    )
    .expect_err("a native allocator failure cannot become semantic parity");
    assert_eq!(
        refusal.code().as_str(),
        fsl_foundation::diagnostic::ALLOCATION_FAILED.code()
    );
    assert_eq!(
        refusal.cause(),
        Some(fsl_foundation::diagnostic::ALLOCATION_FAILED.cause())
    );
    let ReplayRefusal::InitialMapping(retained) = &refusal else {
        panic!("the original native mapping must remain inspectable");
    };
    assert_eq!(std::ptr::from_ref(retained.as_ref()), original_mapping);
    let EvalFailure::Evaluation(cause) = &retained.cause else {
        unreachable!()
    };
    assert_eq!(std::ptr::from_ref(cause.as_ref()), original_cause);
    assert!(matches!(
        cause.as_ref(),
        ClauseOutcome::Allocation {
            requested: 7331,
            location: None
        }
    ));
    assert_eq!(retained.object.as_ref().unwrap().key, "c");
}

#[trace("FR-1051-AC-44", "FR-145-AC-6")]
#[test]
fn initial_native_stop_is_a_stop_never_a_verdict() {
    let cancel = Cancel::new();
    let root = crate::exec_fixture::Root::with_cancel(&cancel);
    cancel.cancel(CancelCause::Deadline);
    let original = mapping(ClauseOutcome::KernelStopped(
        fsl_foundation::stop_record::StopRecord::interruption(CancelCause::Deadline),
    ));
    let ctx = root.ctx();
    let refusal = initial_verdict(
        StepVerdict::Undetermined(Undetermined::Mapping(original)),
        0,
        &ctx,
    )
    .expect_err("a stop settles nothing about the initial state");
    assert!(matches!(
        refusal,
        ReplayRefusal::Stopped(record) if record.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
}
