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
    for cancelled in [false, true] {
        let cancel = filament_exact::Cancel::new();
        let mut original = NativeJoinBudget::new(1, 0);
        let mut preparation = InputPreparation::new(
            Some(&mut original),
            &cancel,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        preparation.work(1).unwrap();
        if cancelled {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let stop = preparation.work(1).unwrap_err();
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
        assert_eq!(retained.stop(), Some(stop));
        assert_eq!(original.consumed().work, 1);
        if cancelled {
            assert_eq!(original.first_unpaid(), None);
        } else {
            assert!(original.first_unpaid().is_some());
        }
    }
}
