// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original caller admission at the existing source arithmetic owner.

use super::*;
use filament_exact::{Charge, ChargePoint, LimitKind, WorkScope};
use ix_trace_rs::trace;

fn world() -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&["x"], &[("pulse", &["x"])]),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &format!(
            "{}\
            pre Pulse using v on M::Call::pulse {{ self.x >= 1 ms }}\n\
            post Pulsed using v on M::Call::pulse {{ self.x = 0 ms }}\n\
            time invariant Bounded when {{ true }} {{ self.x <= 1 ms }}\n\
            probabilistic Q using ev on M over (c: M::Call) under every scheduler on origin {{ \
            quantile rational(1,2) of (elapsed from holds(c.inflight) until holds(c.late) within 4 ms) >= 1 ms }}",
            crate::timed_world::DENSE,
        ),
    )
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_valuation_denies_original_storage_scalar_work_and_cancel_prefixes() {
    for case in 0..4 {
        let world = world();
        let system = world.system();
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
        let limits = ExactProbLimits::default();
        let cancel = Cancel::new();
        let mut builder = configured(
            &system,
            timed,
            claim,
            &limits,
            &cancel,
            Some(true),
            &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        )
        .unwrap();
        let mut scalar = system.meter_limits();
        if case == 1 {
            scalar.integer_bits = 3;
        }
        if case == 2 {
            scalar.work_units = 5;
        }
        let work = WorkScope::new(scalar);
        if case == 2 {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(5_u64)))
                .unwrap();
        }
        if case == 3 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let mut meter = work.meter();
        let mut storage = 17;
        let bound = if case == 0 { 17 } else { 1 << 20 };
        let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, bound, &cancel);
        builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
        builder.working_bytes = None;
        let refusal = builder
            .valuation(&[8])
            .expect_err("the original prefix refuses before producing a valuation");
        match (case, refusal) {
            (
                0,
                Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 17,
                })),
            ) => {}
            (1, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) = *outcome else {
                    panic!("the integer-bit limit outcome is retained")
                };
                assert_eq!(error.limit_kind, LimitKind::IntegerBits)
            }
            (2, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                let fsl_eval::simulation::model::ClauseOutcome::Incomplete(error) = *outcome else {
                    panic!("the work limit outcome is retained")
                };
                assert_eq!(error.limit_kind, LimitKind::WorkUnits)
            }
            (
                3,
                Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                    filament_exact::CancelCause::Deadline,
                ))),
            ) => {}
            (_, _) => panic!("the original caller cause must survive"),
        }
        drop(builder);
        if case != 1 {
            assert_eq!(storage, 17);
        }
        if case == 2 {
            assert_eq!(work.consumed_work(), 5);
        }
    }
}

#[trace("FR-204-AC-45", "FR-877-AC-12")]
#[test]
fn admitted_source_valuation_and_grid_conversion_keep_legacy_exact_values() {
    let world = world();
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let limits = ExactProbLimits::default();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    builder.scale = 2;
    builder.caps = vec![100, 100, u64::MAX];
    let clocks = [0, 3, u64::MAX];
    let expected = builder
        .valuation(&clocks)
        .unwrap_or_else(|_| panic!("legacy valuation"));
    let legacy_grid = builder
        .digital(&expected)
        .unwrap_or_else(|_| panic!("legacy grid"));
    let work = WorkScope::new(system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 23;
    let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    let actual = builder
        .valuation(&clocks)
        .unwrap_or_else(|_| panic!("admitted valuation"));
    assert_eq!(actual, expected);
    assert_eq!(
        builder
            .digital(&actual)
            .unwrap_or_else(|_| panic!("admitted grid")),
        legacy_grid
    );
    drop(builder);
    assert!(storage > 23);
    assert!(work.consumed_work() > 0);
}

#[trace("FR-196-AC-28", "FR-204-AC-45")]
#[test]
fn source_scheduled_identity_copy_denies_the_original_retained_prefix() {
    let world = world();
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs");
    let actions = timed
        .actions_with_cancel(initial[0].discrete(), &Cancel::new())
        .expect("defined original actions")
        .expect("decided actions");
    let identity = &actions[0].identity;
    assert!(!identity.operation.is_empty());
    let limits = ExactProbLimits::default();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let work = WorkScope::new(system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 19;
    let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 19, &cancel);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    let result = builder.copy_schedule(identity);
    assert!(matches!(
        result,
        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 19,
        })))
    ));
    drop(builder);
    assert_eq!(storage, 19);
    assert!(work.consumed_work() > 0);
}

#[trace("FR-204-AC-45", "FR-877-AC-10")]
#[test]
fn source_clock_comparison_preserves_the_original_intermediate_integer_ceiling() {
    let world = world();
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs");
    let constraints = timed
        .invariants(initial[0].discrete())
        .expect("actual invariant bounds");
    assert!(!constraints.is_empty());
    let clocks = ClockValuation::new(vec![Rational::from_integer(Integer::from(7_u64))]);
    assert!(!constraints.iter().all(|bound| bound.holds(&clocks)));
    let limits = ExactProbLimits::default();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let mut scalar = system.meter_limits();
    scalar.integer_bits = 3;
    let work = WorkScope::new(scalar);
    let mut meter = work.meter();
    let mut storage = 0;
    let admission = ProbabilityKeyAdmission::new(&mut meter, &mut storage, 1 << 20, &cancel);
    builder.caller_admission = Some(Rc::new(RefCell::new(admission)));
    builder.working_bytes = None;
    // Each original operand fits three bits. Ordering's cross-product
    // request is four, so it must stop rather than return the false guard.
    let result = builder.constraints_hold(&constraints, &clocks);
    assert!(
        matches!(result, Err(Halt::Refusal(ProductRefusal::PredicateRefused(outcome)))
            if matches!(outcome.as_ref(), fsl_eval::simulation::model::ClauseOutcome::Incomplete(error)
                if error.limit_kind == LimitKind::IntegerBits))
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_capacity_growth_uses_original_prefix_before_changing_the_buffer() {
    for case in 0..3 {
        let world = world();
        let original = world.system();
        let work = WorkScope::new(original.meter_limits());
        let cancel = Cancel::new();
        let _worker = original
            .scoped_probability_worker(work.clone(), &cancel)
            .unwrap();
        let mut meter = work.meter();
        let mut storage = 17;
        if case == 1 {
            let remaining = original.meter_limits().work_units - work.consumed_work();
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .unwrap();
        }
        if case == 2 {
            cancel.cancel(filament_exact::CancelCause::Deadline);
        }
        let bound = if case == 0 { 17 } else { 1 << 20 };
        let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            bound,
            &cancel,
        )));
        let mut values: Vec<u64> = Vec::new();
        let refusal = reserve_source_capacity(Some(&admission), &mut values, 1)
            .expect_err("original consumed storage/work/cancel refuses the actual growth request");
        assert!(values.is_empty());
        assert_eq!(
            values.capacity(),
            0,
            "denial precedes even the first requested allocation"
        );
        match (case, refusal) {
            (
                0,
                Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: 17,
                })),
            ) => (),
            (1, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                let fsl_eval::simulation::model::ClauseOutcome::Incomplete(record) = *outcome
                else {
                    panic!("the original work limit outcome is retained")
                };
                assert_eq!(record.limit_kind, LimitKind::WorkUnits)
            }
            (
                2,
                Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                    filament_exact::CancelCause::Deadline,
                ))),
            ) => (),
            _ => panic!("the original caller cause survives the capacity owner"),
        }
        drop(admission);
        assert_eq!(storage, 17, "no copied or re-funded storage prefix");
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn source_capacity_growth_remains_geometric_and_preserves_legacy_none() {
    let world = world();
    let original = world.system();
    let work = WorkScope::new(original.meter_limits());
    let cancel = Cancel::new();
    let _worker = original
        .scoped_probability_worker(work.clone(), &cancel)
        .unwrap();
    let mut meter = work.meter();
    let mut storage = 11;
    let admission = Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
        &mut meter,
        &mut storage,
        4096,
        &cancel,
    )));
    let mut values = Vec::new();
    for value in 0_u64..64 {
        reserve_source_capacity(Some(&admission), &mut values, 1).unwrap_or_else(|_| {
            panic!("geometric requested layouts fit the original cumulative bound")
        });
        values.push(value);
    }
    assert_eq!(values, (0_u64..64).collect::<Vec<_>>());
    drop(admission);
    assert!(storage > 11 && storage <= 4096);
    let mut legacy: Vec<u64> = Vec::new();
    assert!(reserve_source_capacity(
        None::<&Rc<RefCell<ProbabilityKeyAdmission<'_>>>>,
        &mut legacy,
        64
    )
    .is_ok());
    assert_eq!(
        legacy.capacity(),
        0,
        "the legacy push still owns its original allocation path"
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn source_intern_denies_node_capacity_before_mutating_the_index_or_queue() {
    let world = world();
    let original = world.system();
    let work = WorkScope::new(original.meter_limits());
    let cancel = Cancel::new();
    let system = original
        .scoped_probability_worker(work.clone(), &cancel)
        .unwrap();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let limits = ExactProbLimits::default();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &limits,
        &cancel,
        Some(true),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let initial = builder
        .timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    let (model, clocks) = initial.into_parts();
    let state = DState {
        model,
        activation: None,
        clocks: builder
            .digital(&clocks)
            .unwrap_or_else(|_| panic!("the source clocks are representable")),
        corner: None,
        deadline: Some(0),
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let key = builder
        .key_of(&state, 0, None, None)
        .unwrap_or_else(|_| panic!("the source state has a canonical key"));
    let target = Target {
        key,
        state,
        truths: Vec::new(),
        resolution: None,
        trace_step: None,
    };
    let mut meter = work.meter();
    let mut storage = 23;
    builder.caller_admission = Some(Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
        &mut meter,
        &mut storage,
        23,
        &cancel,
    ))));
    builder.working_bytes = None;
    assert!(matches!(
        builder.intern(target, None, None, 0),
        Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 23,
        })))
    ));
    assert!(builder.nodes.is_empty() && builder.index.is_empty() && builder.queue.is_empty());
    assert_eq!(
        builder.nodes.capacity(),
        0,
        "real intern refuses before its first node allocation"
    );
    drop(builder);
    assert_eq!(storage, 23);
}
