// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::*;
use fsl_package::input_preparation::InputPreparation;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

#[test]
#[trace("FR-940-AC-67")]
fn value_invariant_input_keeps_storage_denial_and_cancellation_out_of_pending_forms() {
    for cancelled in [false, true] {
        let cancel = Cancel::new();
        if cancelled {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let fixture = FixtureContext::new().with_cancel(cancel);
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            if cancelled { 100 } else { 0 },
        );
        let mut preparation = InputPreparation::new(
            fixture.bounds(),
            &storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "value-invariant-input",
            },
        );
        let stop = if cancelled {
            preparation.poll()
        } else {
            preparation.reserve_bytes(1)
        }
        .unwrap_err();
        let expected = fsl_foundation::stop_record::StopRecord::from_kernel(
            stop.clone(),
            "storage.builder_bytes",
        )
        .expect("a denial or a cancellation is a stop");
        let refusal = ValueInvariantsBatchFailure::from_model_input(
            fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(stop.into())),
        );
        let ValueInvariantsBatchFailure::Stopped(retained) = refusal else {
            panic!("native preparation must not become a pending form");
        };
        assert_eq!(
            retained.cause,
            if cancelled {
                fsl_foundation::stop_record::StopCause::Deadline
            } else {
                fsl_foundation::stop_record::StopCause::StorageLimit
            }
        );
        assert_eq!(retained, expected);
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
