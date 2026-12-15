// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::*;
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use ix_trace_rs::trace;

#[test]
#[trace("FR-940-AC-67")]
fn value_invariant_input_keeps_native_denial_and_cancellation_out_of_pending_forms() {
    for cancelled in [false, true] {
        let mut original = filament_contract_model::NativeJoinBudget::new(3, 100);
        let cancel = Cancel::new();
        if cancelled {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let stop = InputPreparation::new(
            Some(&mut original),
            &cancel,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "value-invariant-input",
            },
        )
        .work(4)
        .unwrap_err();
        let refusal = ValueInvariantsBatchFailure::from_model_input(
            fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(stop.into())),
        );
        let ValueInvariantsBatchFailure::Preparation(InputPreparationFailure::Stop(retained)) =
            refusal
        else {
            panic!("native preparation must not become a pending form");
        };
        assert_eq!(retained, stop);
        assert_eq!(original.consumed().work, 0);
        assert_eq!(original.first_unpaid().is_some(), !cancelled);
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
