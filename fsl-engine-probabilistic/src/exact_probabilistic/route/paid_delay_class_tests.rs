// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing declaration classifier on its original item and storage prefix.

use super::*;
use crate::exact_probabilistic::item::fixture::item_with;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::ProductStop;
use filament_exact::CancelCause;
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::trace;

#[trace("FR-204-AC-45")]
fn paid_delay_class_preserves_the_existing_owner<'model, S: Scenario<'model>>(scenario: &mut S) {
    for (index, expected) in [
        (0, DelayClass::Free),
        (1, DelayClass::Mixed),
        (2, DelayClass::Given),
    ] {
        let (request, claim, _) = scenario.fixture(index);
        let system = ModelSystem::new(request).expect("the system admits");
        assert_eq!(delay_class(&system, claim), Some(expected));
        let item = item_with(Cancel::new(), u64::MAX);
        let mut storage = 13;
        let mut admission = scenario.operations().admission(&item, &mut storage, 1 << 20);
        assert_eq!(
            delay_class_with_admission(&system, claim, &mut admission).unwrap(),
            Some(expected)
        );
    }
}

#[trace("FR-204-AC-45", "FR-203-AC-41")]
fn paid_delay_class_cannot_reset_spent_work_storage_or_cancellation<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let (request, claim, _) = scenario.fixture(case);
        let system = ModelSystem::new(request).expect("the system admits");
        let cancel = Cancel::new();
        match case {
            0 => cancel.cancel(CancelCause::Requested),
            2 => cancel.cancel(CancelCause::Deadline),
            _ => {}
        }
        let item = item_with(cancel, u64::MAX);
        let mut storage = 19;
        let bound = if case == 1 { 19 } else { 1 << 20 };
        let mut admission = scenario.operations().admission(&item, &mut storage, bound);
        let result = delay_class_with_admission(&system, claim, &mut admission);
        match (case, result) {
            (
                0,
                Err(super::super::ProductRefusal::Stopped(ProductStop::Record(record))),
            ) if record.cause == StopCause::Cancelled => {}
            (
                1,
                Err(super::super::ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 19,
                })),
            ) => {}
            (
                2,
                Err(super::super::ProductRefusal::Stopped(ProductStop::Record(record))),
            ) if record.cause == StopCause::Deadline => {}
            _ => panic!("the declaration classifier must retain the original interrupted phase"),
        }
        drop(admission);
        assert_eq!(storage, 19);
    }
}

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "paid_delay_class_preserves_the_existing_owner" => {
            paid_delay_class_preserves_the_existing_owner(scenario);
        }
        "paid_delay_class_cannot_reset_spent_work_storage_or_cancellation" => {
            paid_delay_class_cannot_reset_spent_work_storage_or_cancellation(scenario);
        }
        _ => return false,
    }
    true
}
