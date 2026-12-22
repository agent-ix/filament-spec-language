// SPDX-License-Identifier: AGPL-3.0-or-later
//! A policy query's native stop cannot restart the request over source.

use super::input_refusal::admitted_forms_do_not_cover;
use super::*;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_package::input_preparation::{InputPreparation, InputPreparationFailure};
use ix_trace_rs::trace;

#[trace("FR-940-AC-67")]
#[test]
fn an_original_policy_preparation_stop_never_requests_source_completion() {
    use filament_exact::{CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_replay_base::test_support::FixtureContext;
    for cancelled in [false, true] {
        let fixture = FixtureContext::new();
        let storage = StorageBudget::new(StorageClass::Workspace, 0);
        let mut preparation = InputPreparation::new(
            fixture.bounds(),
            &storage,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        preparation.reserve_bytes(0).unwrap();
        // The caller's cancellation, or the owner's storage bound, stops the
        // next step.
        if cancelled {
            fixture.bounds().cancel().cancel(CancelCause::Deadline);
        }
        let stop = preparation.reserve_bytes(1).unwrap_err();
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
