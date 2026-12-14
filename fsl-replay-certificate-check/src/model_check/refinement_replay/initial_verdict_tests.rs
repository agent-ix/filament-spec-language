// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native Initial interruptions remain interruptions at the checker boundary.

use super::*;
use filament_checked::key::DeclarationKey;
use filament_exact::{Charge, ChargePoint, LimitKind, Meter, ScalarLimits};
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_replay_base::model_check::counterexample::{MappingRowRef, ObjectKey};
use fsl_replay_base::proof_result::refinement_values::{EvalFailure, MappingUndetermined};
use ix_trace_rs::trace;

fn limits(work_units: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: 64,
        decimal_digits: 64,
        scale_expansion: 64,
        text_input_bytes: 64,
        text_scalars: 64,
        normalized_scalars: 64,
        unit_edges: 64,
        value_occurrences: 64,
        work_units,
        result_units: 64,
        projection_bytes: 64,
    }
}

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
    let refusal = initial_verdict(
        StepVerdict::Undetermined(Undetermined::Mapping(original)),
        0,
        limits(64),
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
fn initial_native_meter_denial_keeps_the_original_counter_and_bound() {
    let selected = limits(0);
    let denied = Meter::new(selected)
        .charge(Charge::new(ChargePoint::FunctionCall))
        .unwrap_err();
    assert_eq!((denied.limit_kind, denied.limit), (LimitKind::WorkUnits, 0));
    let original = mapping(ClauseOutcome::Incomplete(denied));
    let result = initial_verdict(
        StepVerdict::Undetermined(Undetermined::Mapping(original)),
        0,
        selected,
    )
    .unwrap();
    assert!(matches!(
        result,
        RefinementTraceSettlement::Stopped(ReachedLimit {
            limit: ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::WorkUnits
            },
            value: 0,
        })
    ));
}
