// SPDX-License-Identifier: AGPL-3.0-or-later
//! A policy query's native stop cannot restart the request over source.

use super::input_refusal::admitted_forms_do_not_cover;
use super::*;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use ix_trace_rs::trace;

#[trace("FR-940-AC-67")]
#[test]
fn an_original_policy_preparation_stop_never_requests_source_completion() {
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    for cancelled in [false, true] {
        let original = NativeJoinBudget::new(1, 0);
        let mut preparation = InputPreparation::of(
            &original,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        preparation.work(1).unwrap();
        // The caller's cancellation, or the owner's storage bound, stops the
        // next step.
        let stop = if cancelled {
            original.bounds().cancel().cancel(CancelCause::Deadline);
            preparation.work(1)
        } else {
            preparation.storage(0, 1)
        }
        .unwrap_err();
        if cancelled {
            assert_eq!(
                stop,
                Stop::Cancelled {
                    cause: CancelCause::Deadline
                }
            );
        } else {
            assert!(
                matches!(
                    stop,
                    Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. })
                ),
                "{stop:?}"
            );
        }
        let failure = PackageRunError::Input(
            fsl_eval::simulation::model::PendingPackageForm::Preparation(Box::new(
                InputPreparationFailure::from(stop),
            )),
        );
        assert!(!admitted_forms_do_not_cover(&failure));
        let PackageRunError::Input(fsl_eval::simulation::model::PendingPackageForm::Preparation(
            retained,
        )) = failure
        else {
            panic!("the original preparation owner")
        };
        match (cancelled, retained.stop()) {
            (
                true,
                Some(Stop::Cancelled {
                    cause: CancelCause::Deadline,
                }),
            ) => {}
            (false, Some(Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. }))) => {}
            (_, actual) => panic!("the original Stop is retained: {actual:?}"),
        }
    }
}
