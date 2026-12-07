// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing declaration classifier on its original caller prefix.

use super::*;
use filament_exact::{Charge, ChargePoint, Integer, LimitKind, WorkScope};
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
fn paid_delay_class_and_canonical_operation_copies_preserve_the_existing_owner() {
    for (laws, expected) in [
        ("", DelayClass::Free),
        (PULSE, DelayClass::Mixed),
        (BOTH, DelayClass::Given),
    ] {
        let world = world(laws);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
        assert_eq!(delay_class(&system, claim), Some(expected));
        let work = WorkScope::new(system.meter_limits());
        let mut meter = work.meter();
        let mut storage = 13;
        let cancel = Cancel::new();
        let mut admission =
            ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
        assert_eq!(
            delay_class_with_admission(&system, claim, &mut admission).unwrap(),
            Some(expected)
        );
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
                        &cancel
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
fn paid_delay_class_cannot_reset_spent_work_storage_or_cancellation() {
    for case in 0..3 {
        let world = world(BOTH);
        let system = world.system();
        let claim = world
            .package
            .graph()
            .probabilistic_model()
            .claim("Q")
            .unwrap();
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
        let mut admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        let result = delay_class_with_admission(&system, claim, &mut admission);
        match (case, result) {
            (
                0,
                Err(super::super::ProductRefusal::PredicateRefused(outcome)),
            ) => {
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
