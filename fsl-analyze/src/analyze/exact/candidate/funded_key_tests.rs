// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native caller operations retain their original accounting and codec owners.

use super::{NativeProbabilityAdmission, NativeProbabilityOperations};
use crate::exact_probabilistic::route::{FundedProbability, ProbabilityOperations};
use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, WorkScope,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_replay::{ProbabilityDocumentError, ProbabilityDocumentLimit};
use ix_trace_rs::trace;

fn world(laws: &str) -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(
            &["x"],
            &[("pulse", &["x"]), ("other", &["x"])],
        ),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\
            pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
            post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
            pre Other using v on M::Call::other {{ self.x >= 1 ms }}\n\
            post Othered using v on M::Call::other {{ self.x = 0 ms }}\n\
            {laws}\n\
            probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{ \
            quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}",
            crate::timed_world::DENSE,
        ),
    )
}

const PULSE: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };";
const BOTH: &str = "delay M::Call::pulse ~ discrete { 1 ms: 1 };\n\
    delay M::Call::other ~ discrete { 2 ms: 1 };";

#[trace("FR-204-AC-45")]
#[test]
fn native_operation_copies_preserve_the_existing_owner() {
    for laws in ["", PULSE, BOTH] {
        let world = world(laws);
        let system = world.system();
        let work = WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 13;
        let cancel = Cancel::new();
        let mut admission =
            NativeProbabilityOperations.admission(&mut meter, &mut storage, 1 << 20, &cancel);
        let canonical = system
            .operations_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap();
        assert_eq!(canonical, system.operations());
        for (declaring, name, expected_text) in canonical {
            assert_eq!(
                system
                    .operation_text_with_budget(
                        &declaring,
                        name,
                        IdentityLimits::default(),
                        &mut admission,
                        &cancel,
                    )
                    .unwrap(),
                Some(expected_text),
            );
        }
        drop(admission);
        assert!(storage > 13);
        assert!(work.consumed_work() > 0);
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn native_admission_keeps_spent_work_storage_and_deadline() {
    for case in 0..3 {
        let world = world(BOTH);
        let system = world.system();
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
        let mut admission = NativeProbabilityAdmission::new(
            fsl_replay::ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel),
        );
        assert!(std::ptr::eq(admission.cancel(), &cancel));
        let error = system
            .operations_with_budget(IdentityLimits::default(), &mut admission, &cancel)
            .unwrap_err();
        match (case, admission.refusal(error)) {
            (0, ProbabilityDocumentError::Accounting(error)) => {
                assert_eq!(error.limit_kind, LimitKind::WorkUnits);
            }
            (
                1,
                ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: 19,
                    ..
                },
            ) => {}
            (2, ProbabilityDocumentError::Cancelled(CancelCause::Deadline)) => {}
            _ => panic!("native copying retains the original interrupted phase"),
        }
        drop(admission);
        assert_eq!(storage, 19);
        if case == 0 {
            assert_eq!(work.consumed_work(), 5);
        }
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn native_admission_retains_the_first_denial_until_consumed() {
    let cancel = Cancel::new();
    let work = WorkScope::new(fsl_replay::AccountingLimits::default().0);
    let mut meter = work.meter();
    let mut storage = 19;
    let mut admission =
        NativeProbabilityOperations.admission(&mut meter, &mut storage, 19, &cancel);
    assert!(admission.reserve_storage(1).is_err());
    cancel.cancel(CancelCause::Deadline);
    assert!(admission.work(1).is_err());
    assert!(matches!(
        admission.refusal(ModelKeyError::Denied),
        ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes,
            bound: 19,
            actual: 20,
        }
    ));
    assert!(matches!(
        admission.refusal(ModelKeyError::Denied),
        ProbabilityDocumentError::KeyDenied
    ));
    drop(admission);
    assert_eq!(storage, 19);
}
