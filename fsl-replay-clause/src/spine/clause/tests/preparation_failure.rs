// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::*;
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use ix_trace_rs::trace;

#[test]
#[trace("FR-940-AC-67")]
fn value_invariant_input_uses_caller_context_for_cancellation() {
    for cancelled in [false, true] {
        let cancel = Cancel::new();
        if cancelled {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let fixture = FixtureContext::new().with_cancel(cancel.clone());
        let original = filament_contract_model::NativeJoinBudget::new(3, 100)
            .with_execution(fixture.bounds(), fixture.storage());
        let mut preparation = InputPreparation::of(
            &original,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "value-invariant-input",
            },
        );
        let result = preparation.work(4);
        if cancelled {
            let stop = result.unwrap_err();
            let refusal = ValueInvariantsBatchFailure::from_model_input(
                fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(
                    stop.into(),
                )),
            );
            let ValueInvariantsBatchFailure::Preparation(InputPreparationFailure::Stop(retained)) =
                refusal
            else {
                panic!("native preparation must not become a pending form");
            };
            assert_eq!(retained, stop);
        } else {
            result.expect("work accounting no longer denies preparation");
        }
        assert_eq!(original.visits(), 0);
        assert!(original.visit_denial().is_none());
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn value_invariant_input_keeps_the_original_timed_reader_failure() {
    let original = fsl_package::TimedModelError::ClockPlaceReferenceHasWrongForm;
    let refusal = ValueInvariantsBatchFailure::from_model_input(
        fsl_eval::simulation::model::PendingPackageForm::TimedProjection(original),
    );
    assert!(
        matches!(refusal, ValueInvariantsBatchFailure::TimedProjection(retained) if retained == original)
    );
}
