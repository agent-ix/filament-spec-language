// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete native guarded-step copies under the original caller prefix.

use super::*;
use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, LimitKind, Meter, ReservationDenied, WorkScope,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{GuardedStep, ModelKeyBudget, ModelKeyError};

struct Budget {
    meter: Meter,
    storage: usize,
    bound: usize,
    integer_bound: u64,
    reservations: usize,
    integers: usize,
    integer_denials: usize,
    cancel_integer: Option<Cancel>,
    cancel_reservation: Option<Cancel>,
}
impl Budget {
    fn new(scope: &WorkScope) -> Self {
        Self {
            meter: scope.meter(),
            storage: 17,
            bound: usize::MAX,
            integer_bound: u64::MAX,
            reservations: 0,
            integers: 0,
            integer_denials: 0,
            cancel_integer: None,
            cancel_reservation: None,
        }
    }
}
impl filament_exact::Reservation for Budget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.reservations += 1;
        if let Some(cancel) = self.cancel_reservation.take() {
            cancel.cancel(CancelCause::Deadline);
        }
        self.storage = self
            .storage
            .checked_add(bytes)
            .filter(|next| *next <= self.bound)
            .ok_or(ReservationDenied)?;
        Ok(())
    }
}
impl filament_exact::IntegerDecimalBudget for Budget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
            .map_err(|_| ReservationDenied)
    }
}
impl ModelKeyBudget for Budget {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        assert_eq!(
            self.integer_denials, 0,
            "no scalar request after the first refusal"
        );
        self.integers += 1;
        if let Some(cancel) = self.cancel_integer.take() {
            cancel.cancel(CancelCause::Deadline);
        }
        if value.magnitude_bits() > self.integer_bound {
            self.integer_denials += 1;
            return Err(ReservationDenied);
        }
        self.meter
            .charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|_| ReservationDenied)
    }
}

fn with_rich_step(
    check: impl FnOnce(&ModelSystem<'_>, &TimedSystem<'_, '_>, &GuardedStep, &WorkScope, &Cancel),
) {
    let world = world(&rpc_unit(
        4,
        "pre ClockSend using v on M::Call::send { self.x >= 0 ms }\n\
         taskset Pair { task a periodic 4 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
         release Pair.a on M::Call::send;",
    ));
    let [release] = world.package.graph().task_sets().releases() else {
        panic!("one checked release");
    };
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .expect("one original worker scope");
    let timed = TimedSystem::new(&held, "M")
        .unwrap()
        .with_task_releases(vec![TaskReleaseBinding::new(
            release.task_set().to_owned(),
            release.task().to_owned(),
            release.operation().key().clone(),
        )]);
    let initial = timed.initial().remove(0);
    let step = timed
        .guarded_steps(initial.discrete())
        .unwrap()
        .into_iter()
        .find(|step| step.operation().contains("Call/send"))
        .expect("the original send step");
    assert!(step.parts().iter().any(|part| !part.is_empty()));
    assert!(!step.guards().is_empty() && !step.resets().is_empty());
    assert_eq!(step.task_releases().len(), 1);
    check(&held, &timed, &step, &scope, &cancel);
}

fn assert_same_step(system: &ModelSystem<'_>, original: &GuardedStep, copy: &GuardedStep) {
    assert_eq!(copy.transition(), original.transition());
    assert_eq!(copy.receiver(), original.receiver());
    assert_eq!(copy.operation(), original.operation());
    assert_eq!(copy.parts(), original.parts());
    assert_eq!(copy.resets(), original.resets());
    assert_eq!(copy.carries(), original.carries());
    assert_eq!(copy.guards(), original.guards());
    assert_eq!(copy.task_releases(), original.task_releases());
    assert_eq!(copy.post().anchor(), original.post().anchor());
    assert_eq!(copy.post().reached_by(), original.post().reached_by());
    assert_eq!(
        system
            .state_key(copy.post(), IdentityLimits::default())
            .unwrap(),
        system
            .state_key(original.post(), IdentityLimits::default())
            .unwrap(),
        "the complete post-state is preserved"
    );
}

fn rich_transition(step: &GuardedStep) -> ModelTransition {
    let arguments = vec![
        json!({"opaque": ["x".repeat(8192), {"nested": [true, null, "clock"]}]}).to_string(),
        "{\"integer\":\"123456789012345678901234567890\"}".to_owned(),
    ];
    ModelTransition::new(
        step.transition().operation().to_owned(),
        step.transition().receiver().map(str::to_owned),
        arguments,
        quire_canonical::Limits::new(1 << 20),
    )
    .expect("complete native transition with opaque canonical arguments")
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_transition_copy_preserves_complete_native_identity_and_opaque_arguments() {
    with_rich_step(|system, _, step, scope, cancel| {
        let original = rich_transition(step);
        assert!(original.receiver().is_some());
        assert!(original.arguments()[0].len() > 8192);
        let mut budget = Budget::new(scope);
        budget.integer_bound = 0;
        let copy = system
            .clone_transition_with_budget(&original, IdentityLimits::default(), &mut budget, cancel)
            .unwrap();
        assert_eq!(copy, original);
        assert_eq!(copy.operation(), original.operation());
        assert_eq!(copy.receiver(), original.receiver());
        assert_eq!(copy.arguments(), original.arguments());
        assert_eq!(
            copy.canonical_bytes(quire_canonical::Limits::new(1 << 20))
                .unwrap(),
            original
                .canonical_bytes(quire_canonical::Limits::new(1 << 20))
                .unwrap(),
        );
        assert!(budget.storage > 17 + original.arguments()[0].len());
        assert_eq!(
            budget.integers, 0,
            "opaque argument text is not reinterpreted"
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_transition_copy_retains_spent_storage_and_original_work_denials() {
    with_rich_step(|system, _, step, scope, cancel| {
        let original = rich_transition(step);
        let mut permitted = Budget::new(scope);
        let first = system
            .clone_transition_with_budget(
                &original,
                IdentityLimits::default(),
                &mut permitted,
                cancel,
            )
            .unwrap();
        let paid = permitted.storage;
        for bound in [17, paid - 1] {
            let mut denied = Budget::new(scope);
            denied.bound = bound;
            assert_eq!(
                system
                    .clone_transition_with_budget(
                        &original,
                        IdentityLimits::default(),
                        &mut denied,
                        cancel,
                    )
                    .unwrap_err(),
                ModelKeyError::Denied
            );
            assert!(denied.storage >= 17 && denied.storage <= bound);
            if bound == 17 {
                assert_eq!(denied.reservations, 1);
            } else {
                assert!(denied.reservations > 1, "reach a late argument request");
            }
            assert_eq!(original, first, "denial preserves the complete source");
        }
        permitted.bound = paid;
        assert_eq!(
            system
                .clone_transition_with_budget(
                    &first,
                    IdentityLimits::default(),
                    &mut permitted,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Denied,
            "a second retained transition shares the spent prefix"
        );
        assert_eq!(permitted.storage, paid, "no copied storage is refunded");
        assert_eq!(first, original);

        let remaining = METER.work_units - scope.consumed_work();
        scope
            .meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
            .unwrap();
        let mut denied = Budget::new(scope);
        assert_eq!(
            system
                .clone_transition_with_budget(
                    &original,
                    IdentityLimits::default(),
                    &mut denied,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Denied
        );
        assert_eq!((denied.storage, denied.reservations), (17, 0));
        assert_eq!(scope.consumed_work(), METER.work_units);
        assert_eq!(original, first);
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_transition_copy_preserves_first_refusal_and_pre_or_late_cancellation() {
    for refuse in [false, true] {
        with_rich_step(|system, _, step, scope, cancel| {
            let original = rich_transition(step);
            let before = original
                .canonical_bytes(quire_canonical::Limits::new(1 << 20))
                .unwrap();
            let mut budget = Budget::new(scope);
            if refuse {
                budget.bound = 17;
            }
            budget.cancel_reservation = Some(cancel.clone());
            assert_eq!(
                system
                    .clone_transition_with_budget(
                        &original,
                        IdentityLimits::default(),
                        &mut budget,
                        cancel,
                    )
                    .unwrap_err(),
                if refuse {
                    ModelKeyError::Denied
                } else {
                    ModelKeyError::Cancelled(CancelCause::Deadline)
                },
                "the first refused request survives concurrent cancellation"
            );
            assert_eq!(budget.reservations, 1, "stop before the next owned field");
            assert_eq!(budget.storage == 17, refuse);
            let mut pre_cancelled = Budget::new(scope);
            assert_eq!(
                system
                    .clone_transition_with_budget(
                        &original,
                        IdentityLimits::default(),
                        &mut pre_cancelled,
                        cancel,
                    )
                    .unwrap_err(),
                ModelKeyError::Cancelled(CancelCause::Deadline)
            );
            assert_eq!((pre_cancelled.storage, pre_cancelled.reservations), (17, 0));
            assert_eq!(
                original
                    .canonical_bytes(quire_canonical::Limits::new(1 << 20))
                    .unwrap(),
                before,
                "all source fields survive failed copies"
            );
        });
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_reference_and_guarded_step_copy_preserve_all_original_fields() {
    with_rich_step(|system, timed, step, scope, cancel| {
        let before = scope.consumed_work();
        let mut budget = Budget::new(scope);
        let reference = system
            .clone_reference_with_budget(
                step.receiver(),
                IdentityLimits::default(),
                &mut budget,
                cancel,
            )
            .unwrap();
        assert_eq!(&reference, step.receiver());
        assert!(budget.storage > 17, "the reference owns copied metadata");
        let copy = timed
            .clone_guarded_step_with_budget(step, IdentityLimits::default(), &mut budget, cancel)
            .unwrap();
        assert_same_step(system, step, &copy);
        assert!(
            budget.integers > 0,
            "real guard/reset scalar representations"
        );
        assert!(scope.consumed_work() > before);
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_step_copy_retains_spent_storage_and_original_work_denials() {
    with_rich_step(|system, timed, step, scope, cancel| {
        let mut permitted = Budget::new(scope);
        timed
            .clone_guarded_step_with_budget(step, IdentityLimits::default(), &mut permitted, cancel)
            .unwrap();
        assert!(permitted.storage > 17);
        for bound in [17, permitted.storage - 1] {
            let mut denied = Budget::new(scope);
            denied.bound = bound;
            assert_eq!(
                timed
                    .clone_guarded_step_with_budget(
                        step,
                        IdentityLimits::default(),
                        &mut denied,
                        cancel,
                    )
                    .unwrap_err(),
                ModelKeyError::Denied
            );
            assert!(denied.storage >= 17 && denied.storage <= bound);
            if bound == 17 {
                assert_eq!(denied.reservations, 1, "stop at the first denied request");
            } else {
                assert!(denied.reservations > 1, "reach a late owned-field request");
            }
        }
        let mut reference = Budget::new(scope);
        reference.bound = 17;
        assert_eq!(
            system
                .clone_reference_with_budget(
                    step.receiver(),
                    IdentityLimits::default(),
                    &mut reference,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Denied
        );
        assert_eq!((reference.storage, reference.reservations), (17, 1));
        let remaining = METER.work_units - scope.consumed_work();
        scope
            .meter()
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
            .unwrap();
        assert_eq!(scope.consumed_work(), METER.work_units);
        let mut denied = Budget::new(scope);
        assert_eq!(
            timed
                .clone_guarded_step_with_budget(
                    step,
                    IdentityLimits::default(),
                    &mut denied,
                    cancel
                )
                .unwrap_err(),
            ModelKeyError::Denied
        );
        assert_eq!((denied.storage, denied.reservations), (17, 0));
        assert_eq!(
            system
                .clone_reference_with_budget(
                    step.receiver(),
                    IdentityLimits::default(),
                    &mut denied,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Denied
        );
        assert_eq!((denied.storage, denied.reservations), (17, 0));
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_step_copy_preserves_representation_first_refusal_and_pre_or_late_cancel() {
    with_rich_step(|system, timed, step, scope, cancel| {
        let mut denied = Budget::new(scope);
        denied.integer_bound = 0;
        assert_eq!(
            timed
                .clone_guarded_step_with_budget(
                    step,
                    IdentityLimits::default(),
                    &mut denied,
                    cancel
                )
                .unwrap_err(),
            ModelKeyError::Denied
        );
        assert!(denied.storage > 17, "reach the actual guard/reset scalar");
        assert!(
            denied.integers > 0,
            "the stricter original representation policy was consulted"
        );
        assert_eq!(denied.integer_denials, 1);

        let mut cancelled = Budget::new(scope);
        cancelled.cancel_integer = Some(cancel.clone());
        assert_eq!(
            timed
                .clone_guarded_step_with_budget(
                    step,
                    IdentityLimits::default(),
                    &mut cancelled,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Cancelled(CancelCause::Deadline)
        );
        assert!(cancelled.storage > 17 && cancelled.integers == 1);
        let mut pre_cancelled = Budget::new(scope);
        assert_eq!(
            system
                .clone_reference_with_budget(
                    step.receiver(),
                    IdentityLimits::default(),
                    &mut pre_cancelled,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Cancelled(CancelCause::Deadline)
        );
        assert_eq!((pre_cancelled.storage, pre_cancelled.reservations), (17, 0));
        assert_eq!(
            timed
                .clone_guarded_step_with_budget(
                    step,
                    IdentityLimits::default(),
                    &mut pre_cancelled,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Cancelled(CancelCause::Deadline)
        );
        assert_eq!((pre_cancelled.storage, pre_cancelled.reservations), (17, 0));
    });
    with_rich_step(|system, _, step, scope, cancel| {
        let mut cancelled = Budget::new(scope);
        cancelled.cancel_reservation = Some(cancel.clone());
        assert_eq!(
            system
                .clone_reference_with_budget(
                    step.receiver(),
                    IdentityLimits::default(),
                    &mut cancelled,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Cancelled(CancelCause::Deadline)
        );
        assert!(cancelled.storage > 17);
        assert_eq!(cancelled.reservations, 1, "stop before a second request");
    });
    with_rich_step(|system, _, step, scope, cancel| {
        let mut denied = Budget::new(scope);
        denied.bound = 17;
        denied.cancel_reservation = Some(cancel.clone());
        assert_eq!(
            system
                .clone_reference_with_budget(
                    step.receiver(),
                    IdentityLimits::default(),
                    &mut denied,
                    cancel,
                )
                .unwrap_err(),
            ModelKeyError::Denied,
            "the first reserve refusal remains first even if it also trips cancellation"
        );
        assert_eq!((denied.storage, denied.reservations), (17, 1));
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_step_copy_keeps_opaque_transition_arguments_and_collection_carries() {
    let world = world_of(
        clock_parameter_document(&["x"]),
        "",
        &only(
            &["work"],
            "post Work using v on M::Call::work { c = 0 ms }\n",
        ),
        json!([{ "key": "c", "type": ident("Call"), "fields": initial_fields(json!({})) }]),
    );
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .unwrap();
    let timed = TimedSystem::new(&held, "M").unwrap();
    let initial = timed.initial().remove(0);
    let step = timed.guarded_steps(initial.discrete()).unwrap().remove(0);
    assert!(
        !step.transition().arguments().is_empty(),
        "actual opaque clock argument"
    );
    let mut budget = Budget::new(&scope);
    let copy = timed
        .clone_guarded_step_with_budget(&step, IdentityLimits::default(), &mut budget, &cancel)
        .unwrap();
    assert_same_step(&held, &step, &copy);

    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_written_by_reply(),
        "",
        &only(
            &["reply"],
            "post Reply using v on M::Call::reply { self.ts = filter(e in pre(self.ts): e.n > 1) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
    );
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .unwrap();
    let timed = TimedSystem::new(&held, "M").unwrap();
    let initial = timed.initial().remove(0);
    let step = timed.guarded_steps(initial.discrete()).unwrap().remove(0);
    assert!(
        !step.carries().is_empty(),
        "actual surviving collection element"
    );
    let mut budget = Budget::new(&scope);
    let copy = timed
        .clone_guarded_step_with_budget(&step, IdentityLimits::default(), &mut budget, &cancel)
        .unwrap();
    assert_same_step(&held, &step, &copy);
}
