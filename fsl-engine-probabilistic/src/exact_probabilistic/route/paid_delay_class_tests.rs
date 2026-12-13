// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing declaration classifier on its original caller prefix.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::ProductStop;
use filament_exact::CancelCause;
use filament_exact::{Charge, ChargePoint, Integer, LimitKind, WorkScope};
use fsl_eval::simulation::model::ModelSystem;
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
        let work = WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 13;
        let cancel = Cancel::new();
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, 1 << 20, &cancel);
        assert_eq!(
            delay_class_with_admission(&system, claim, &mut admission).unwrap(),
            Some(expected)
        );
    }
}

#[trace("FR-204-AC-45")]
fn paid_delay_class_cannot_reset_spent_work_storage_or_cancellation<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let (request, claim, _) = scenario.fixture(case);
        let system = ModelSystem::new(request).expect("the system admits");
        let mut scalar = system.meter_limits();
        if case == 0 {
            scalar.work_units = 5;
        }
        let work = WorkScope::new(scalar);
        if case == 0 {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
                .unwrap();
        }
        let cancel = Cancel::new();
        if case == 2 {
            cancel.cancel(CancelCause::Deadline);
        }
        let mut meter = work.meter();
        let mut storage = 19;
        let bound = if case == 1 { 19 } else { 1 << 20 };
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, bound, &cancel);
        let result = delay_class_with_admission(&system, claim, &mut admission);
        match (case, result) {
            (0, Err(super::super::ProductRefusal::PredicateRefused(outcome))) => {
                let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) = *outcome else {
                    panic!("the original work limit outcome is retained")
                };
                assert_eq!(error.limit_kind, LimitKind::WorkUnits)
            }
            (
                1,
                Err(super::super::ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 19,
                })),
            ) => {}
            (
                2,
                Err(super::super::ProductRefusal::Stopped(ProductStop::Cancelled(
                    CancelCause::Deadline,
                ))),
            ) => {}
            _ => panic!("the declaration classifier must retain the original interrupted phase"),
        }
        drop(admission);
        assert_eq!(storage, 19);
        if case == 0 {
            assert_eq!(work.consumed_work(), 5);
        }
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
