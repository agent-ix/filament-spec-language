// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-187 (TC-622): `actions`, `weighted_steps`, `NotMarkov`, the negative
//! reward refusal and the support graph, over the fixtures of
//! [`crate::simulation::sampled::world`].

use std::collections::{BTreeSet, VecDeque};

use filament_exact::{Integer, Rational, Value};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;

use super::{NotMarkov, TransitionId, Unsteppable, WeightedStep};
use crate::simulation::model::ModelSimState;
use crate::simulation::sampled::world::{self, field, initial, World};
use crate::simulation::TransitionSystem;

/// The probability ports exercise contracts, predicates and rewards. Terminal
/// declarations belong to the separate terminal-classification API.
fn probability_link_fixture() -> world::Model {
    let mut model = world::link();
    model.body = model.body.replace(
        "terminal Stop using v on M when { self.delivered or self.attempts = 2 };\n",
        "",
    );
    model
}

/// Probability postconditions read equality decisions as well as identities.
/// Both supplies are materialized and admitted by their existing package owner.
fn through_probability_wire<T>(
    world: &World,
    use_input: impl FnOnce(crate::simulation::model::ModelCheckInput<'_>) -> T,
) -> T {
    with_bare_witnesses(world, EqualitySupply::Emitted, |bare| {
        let input = crate::simulation::model::PackageModelInput::of(
            bare,
            world.packages(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .unwrap_or_else(|pending| panic!("the equality-supplied package input admits: {pending}"));
        use_input(input.input())
    })
}

#[trace("FR-120-AC-35", "FR-120-AC-36")]
#[test]
fn probability_work_scope_accumulates_real_expansions_on_source_and_package_routes() {
    let world = World::new(&probability_link_fixture());
    let exercise = |route: &str, mut system: super::ModelSystem<'_>| {
        let ample = filament_exact::WorkScope::new(system.meter_limits());
        system.probability_work = Some(ample.clone());
        let start = initial(&system);
        let first = match system.actions(&start) {
            Ok(decided) => decided,
            Err(stop) => panic!(
                "{route}: initial ample expansion stopped: {stop:?}; work={}/{}",
                ample.consumed_work(),
                system.meter_limits().work_units
            ),
        }
        .unwrap_or_else(|undecided| {
            panic!(
                "{route}: initial ample expansion undecided: {undecided:?}; work={}",
                ample.consumed_work()
            )
        });
        assert_eq!(first.len(), 2);
        let work = ample.consumed_work();
        assert!(work > 1);
        let mut limits = system.meter_limits();
        limits.work_units = work * 2 - 1;
        let scope = filament_exact::WorkScope::new(limits);
        system.probability_work = Some(scope.clone());
        let paid = match system.actions(&start) {
            Ok(decided) => decided,
            Err(stop) => panic!(
                "{route}: first bounded expansion stopped: {stop:?}; work={}/{}, ample_expansion={work}",
                scope.consumed_work(),
                limits.work_units
            ),
        }
        .unwrap_or_else(|undecided| panic!("{route}: first bounded expansion undecided: {undecided:?}; work={}", scope.consumed_work()));
        assert_eq!(paid.len(), 2);
        let stopped = system.actions(&start).expect_err(&format!(
            "{route}: second expansion must stop; work={}/{}, ample_expansion={work}",
            scope.consumed_work(),
            limits.work_units
        ));
        assert_eq!(
            stopped.limit,
            Some(crate::simulation::ExpansionLimit::EvaluationMeter(
                filament_exact::LimitKind::WorkUnits
            )),
            "{route}: actual stop={stopped:?}; work={}/{}, ample_expansion={work}",
            scope.consumed_work(),
            limits.work_units
        );
        assert!(scope.consumed_work() >= work);
        assert!(scope.consumed_work() <= limits.work_units);
        assert!(
            !system.shares_evaluation_meter(),
            "probability preserves narrowing"
        );
        system.probability_work = Some(filament_exact::WorkScope::new(limits));
        assert_eq!(
            system.actions(&start).unwrap().unwrap().len(),
            2,
            "a new item starts fresh"
        );
    };
    exercise("source", world.system());
    through_probability_wire(&world, |input| {
        exercise("package", world.admit_input(input, 1_000_000).unwrap())
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn diagnostic_grants_own_real_native_evaluation_on_both_routes() {
    use crate::simulation::model::ExpansionLimits;
    use crate::simulation::ExpansionLimit;
    use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, LimitKind};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticStop};

    let world = World::new(&probability_link_fixture());
    let exercise = |route: &str, system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let identities = |actions: Vec<super::Action>| {
            actions
                .into_iter()
                .flat_map(|action| action.draws.into_iter().map(|draw| draw.transition))
                .collect::<Vec<_>>()
        };
        let admitted = system.actions(&start).unwrap().unwrap();
        assert_eq!(
            admitted.len(),
            2,
            "{route}: native admitted operation control"
        );
        let expected = identities(admitted);
        let request = Cancel::new();
        let _counting = request.count_charges();
        let mut limits = system.meter_limits();
        limits.work_units = 0;
        let denied = DiagnosticBudget::new(0, limits, &request);
        let expansion = ExpansionLimits {
            max_candidates: 1_000_000,
        };
        let system = system.for_diagnostics(&denied, expansion);
        let stop = system
            .actions(&start)
            .expect_err("the first owed work charge is denied");
        assert_eq!(
            stop.limit,
            Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
        );
        assert_eq!(denied.usage().work_units, 0);
        let Some(DiagnosticStop::Budget(BudgetStop::Accounting(native))) =
            system.take_diagnostic_stop()
        else {
            panic!("the diagnostic preserves the original native work denial");
        };
        assert_eq!(native.limit_kind, LimitKind::WorkUnits);
        assert_eq!(native.limit, 0);
        assert_eq!(native.consumed, 0);
        assert!(native.next_charge > Integer::from(0_u64));

        limits.work_units = 1_000_000;
        let granted = DiagnosticBudget::new(0, limits, &request);
        let system = system.for_diagnostics(&granted, expansion);
        assert_eq!(
            identities(system.actions(&start).unwrap().unwrap()),
            expected,
            "{route}"
        );
        let first = granted.usage().work_units;
        assert!(
            first > 0,
            "{route}: native work was charged to the diagnostic owner"
        );
        assert_eq!(
            identities(system.actions(&start).unwrap().unwrap()),
            expected,
            "{route}"
        );
        assert!(
            granted.usage().work_units > first,
            "{route}: invocation does not reset work"
        );
        let before_shared = granted.usage().work_units;
        system.share_evaluation_meter(limits);
        let mut visitor = super::super::walk::CandidateCount::visiting(Some(&request), &system);
        visitor
            .charge()
            .expect("a diagnostic visitor retains the request's work owner");
        assert_eq!(granted.usage().work_units, before_shared + 1);
        assert_eq!(
            identities(
                system
                    .actions_with_cancel(&start, &request)
                    .unwrap()
                    .unwrap()
            ),
            expected,
            "{route}: an ordinary caller token cannot replace diagnostic ownership"
        );
        assert_eq!(request.charges(), 0);
        assert_eq!(request.tripped(), None);
        granted.cancel(CancelCause::Deadline);
        let _stop = system
            .actions(&start)
            .expect_err("native candidate work polls diagnostic cancel");
        assert_eq!(granted.cancellation_cause(), Some(CancelCause::Deadline));
        assert!(matches!(
            system.take_diagnostic_stop(),
            Some(fsl_foundation::budget::DiagnosticStop::Budget(
                BudgetStop::Cancelled(CancelCause::Deadline)
            ))
        ));
        assert_eq!(request.cause(), None);
        assert_eq!(request.tripped(), None);
        assert_eq!(request.charges(), 0);
        request.cancel(CancelCause::Requested);
        let mut meter = system.evaluation_meter().with_cancel(request.clone());
        assert!(meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .is_err());
        assert_eq!(
            request.tripped(),
            None,
            "an expression meter retains diagnostic cancellation"
        );
        let mut visitor = super::super::walk::CandidateCount::visiting(Some(&request), &system);
        visitor
            .charge()
            .expect_err("a native visitor uses diagnostic cancellation authority");
        assert!(
            matches!(
                system.take_diagnostic_stop(),
                Some(fsl_foundation::budget::DiagnosticStop::Budget(
                    BudgetStop::Cancelled(CancelCause::Deadline)
                ))
            ),
            "the diagnostic owner's first cancellation remains authoritative"
        );
        assert_eq!(
            request.tripped(),
            None,
            "the visitor never polls the verdict token"
        );
        assert_eq!(request.charges(), 0);
    };
    exercise("source", world.system());
    through_probability_wire(&world, |input| {
        exercise("package", world.admit_input(input, 1_000_000).unwrap());
    });
}

#[trace("FR-226-AC-13", "FR-101-AC-1")]
#[test]
fn diagnostic_conversion_discards_optional_verdict_key_storage_on_both_routes() {
    use crate::simulation::model::ExpansionLimits;
    use filament_exact::Cancel;
    use fsl_foundation::budget::DiagnosticBudget;

    let world = World::new(&probability_link_fixture());
    let exercise = |route: &str, system: super::ModelSystem<'_>| {
        let state = initial(&system);
        let generated = system.successors(&state).expect("native expansion");
        let (transition, _) = generated.successors.first().expect("a real transition");
        let key = system
            .shared_transition_key(transition)
            .expect("native key");
        let repeated = system.shared_transition_key(transition).expect("memo hit");
        assert!(std::sync::Arc::ptr_eq(&key, &repeated), "{route}");
        assert!(system.optional_source_key(&state).is_some(), "{route}");
        {
            let keys = system.transition_keys.lock().expect("cache lock");
            assert!(!keys.entries.is_empty(), "{route}: warmed native cache");
            assert!(keys.retained.is_some(), "{route}: original local meter");
        }
        let mut limits = system.meter_limits();
        limits.result_units = 0;
        let grant = DiagnosticBudget::new(0, limits, &Cancel::new());
        let system = system.for_diagnostics(&grant, ExpansionLimits { max_candidates: 0 });
        {
            let keys = system.transition_keys.lock().expect("cache lock");
            assert!(
                keys.entries.is_empty(),
                "{route}: old entries were released"
            );
            assert!(keys.retained.is_none(), "{route}: old meter was released");
        }
        assert!(
            system.optional_source_key(&state).is_none(),
            "{route}: an old state memo cannot bypass diagnostic ownership"
        );
        let before = grant.usage();
        let first = system
            .shared_transition_key(transition)
            .expect("uncached key");
        let again = system
            .shared_transition_key(transition)
            .expect("recomputed key");
        assert_eq!(first, key, "{route}: exact native identity is unchanged");
        assert_eq!(again, key, "{route}: repeat recomputes the same identity");
        assert!(!std::sync::Arc::ptr_eq(&first, &again), "{route}");
        assert!(!std::sync::Arc::ptr_eq(&first, &key), "{route}");
        let keys = system.transition_keys.lock().expect("cache lock");
        assert!(
            keys.entries.is_empty(),
            "{route}: no unfunded memo retention"
        );
        assert!(keys.retained.is_none(), "{route}: no replica local meter");
        assert_eq!(
            grant.usage(),
            before,
            "{route}: optional caching owes no charge"
        );
        assert!(system.take_diagnostic_stop().is_none(), "{route}");
    };
    exercise("source", world.system());
    through_probability_wire(&world, |input| {
        exercise("package", world.admit_input(input, 1_000_000).unwrap());
    });
}

#[trace("FR-226-AC-13")]
#[test]
fn diagnostic_candidate_boundary_counts_actual_native_values_without_resetting_shared_work() {
    use crate::simulation::model::ExpansionLimits;
    use crate::simulation::ExpansionLimit;
    use filament_exact::{Cancel, ValueType};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;

    let world = World::new(&probability_link_fixture());
    let exercise = |route: &str, system: super::ModelSystem<'_>, candidates| {
        let start = initial(&system);
        let grant = DiagnosticBudget::new(0, system.meter_limits(), &Cancel::new());
        let system = system.for_diagnostics(
            &grant,
            ExpansionLimits {
                max_candidates: candidates,
            },
        );
        let mut expansion = system.budget();
        let result = system.values_of(&ValueType::Boolean, &start, &mut expansion);
        // The native Boolean domain is exactly false/true: two charged values,
        // independent of the budget's completion flag or implementation counts.
        if candidates < 2 {
            assert_eq!(
                result.unwrap_err().limit,
                Some(ExpansionLimit::MaxCandidates),
                "{route}"
            );
            assert_eq!(
                grant.usage().work_units,
                candidates,
                "{route}: a denied candidate charges no work"
            );
            let Some(fsl_foundation::budget::DiagnosticStop::Budget(BudgetStop::Limit(limit))) =
                system.take_diagnostic_stop()
            else {
                panic!("the candidate owner records its exact limit refusal");
            };
            assert_eq!(
                limit,
                LimitExceeded::new(
                    Setting::ExpansionMaxCandidates,
                    candidates,
                    u128::from(candidates) + 1,
                )
            );
        } else {
            assert!(super::same_values(
                &result.unwrap().unwrap(),
                &[Value::Boolean(false), Value::Boolean(true)]
            ));
            assert_eq!(expansion.used(), 2);
            assert_eq!(grant.usage().work_units, 2);
            assert!(system.take_diagnostic_stop().is_none());
            assert_eq!(
                system
                    .values_of(&ValueType::Boolean, &start, &mut expansion)
                    .unwrap_err()
                    .limit,
                Some(ExpansionLimit::MaxCandidates),
                "{route}: another dependency does not get a fresh expansion counter"
            );
            let Some(fsl_foundation::budget::DiagnosticStop::Budget(BudgetStop::Limit(limit))) =
                system.take_diagnostic_stop()
            else {
                panic!("the candidate owner records its exact limit refusal");
            };
            assert_eq!(
                limit,
                LimitExceeded::new(
                    Setting::ExpansionMaxCandidates,
                    candidates,
                    u128::from(candidates) + 1,
                )
            );
            let admitted_before = grant.usage().work_units;
            let mut next_expansion = system.budget();
            let values = system
                .values_of(&ValueType::Boolean, &start, &mut next_expansion)
                .unwrap()
                .unwrap();
            assert!(super::same_values(
                &values,
                &[Value::Boolean(false), Value::Boolean(true)]
            ));
            assert_eq!(
                grant.usage().work_units,
                admitted_before + 2,
                "{route}: a new expansion shares cumulative work"
            );
            let mut bulk = system.budget();
            bulk.charge().unwrap();
            assert_eq!(
                bulk.charge_many(5).unwrap_err().limit,
                Some(ExpansionLimit::MaxCandidates)
            );
            let Some(fsl_foundation::budget::DiagnosticStop::Budget(BudgetStop::Limit(limit))) =
                system.take_diagnostic_stop()
            else {
                panic!("{route}: the native bulk charge records its exact refusal");
            };
            assert_eq!(
                limit,
                LimitExceeded::new(Setting::ExpansionMaxCandidates, candidates, 6)
            );
        }
    };
    for candidates in [0, 1, 2, 3] {
        exercise("source", world.system(), candidates);
        through_probability_wire(&world, |input| {
            exercise(
                "package",
                world.admit_input(input, 1_000_000).unwrap(),
                candidates,
            );
        });
    }
}

#[trace("FR-120-AC-35")]
#[test]
fn probability_clause_factory_shares_work_but_keeps_other_counters_fresh() {
    use super::super::{contracts, walk, ClauseOutcome};
    use crate::value::ClauseSetOutcome;
    use filament_eval::FamilyOutcome;
    use filament_exact::{LimitKind, Outcome, WorkScope};
    let mut model = probability_link_fixture();
    model.body.push_str("invariant A using v on M::Msg at current { self.attempts >= 0 }\ninvariant B using v on M::Msg at current { self.attempts >= 0 }\n");
    let world = World::new(&model);
    let exercise = |system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let walk = walk::walk_of(&system, &start, None).unwrap();
        let clauses = &system.clauses.invariants;
        assert_eq!(clauses.len(), 2);
        let observations: Vec<_> = clauses
            .iter()
            .map(|clause| contracts::invariant_observations(&walk, clause, 0))
            .collect();
        let set: Vec<_> = clauses
            .iter()
            .zip(&observations)
            .map(|(clause, observation)| (clause.qualified.clone(), observation))
            .collect();
        let probe = WorkScope::new(system.meter_limits());
        let mut first_meter = probe.meter();
        let one = system
            .evaluator()
            .evaluate_clause(&set[0].0, set[0].1, system.types, &mut first_meter)
            .unwrap();
        assert!(matches!(
            one.evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ));
        let work = probe.consumed_work();
        assert!(work > 0);
        let mut limits = system.meter_limits();
        limits.work_units = work * 2 - 1;
        let scope = WorkScope::new(limits);
        let evaluated = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || scope.meter())
            .unwrap();
        assert_eq!(evaluated.outcome, ClauseSetOutcome::Incomplete);
        assert_eq!(evaluated.results.len(), 2);
        let contracts::ClauseEvaluationVerdict::Undecided(ClauseOutcome::Incomplete(denied)) =
            contracts::verdict(
                evaluated
                    .results
                    .into_iter()
                    .nth(1)
                    .unwrap()
                    .evaluation
                    .evaluation
                    .outcome,
                None,
            )
        else {
            panic!("the second clause is unpaid")
        };
        assert_eq!(denied.limit_kind, LimitKind::WorkUnits);
        assert_eq!(denied.limit, limits.work_units);
        assert_eq!(denied.consumed, scope.consumed_work());
        // Set each additive non-work counter to one clause's actual prefix.
        // Both clauses still fit because each factory invocation is fresh.
        for kind in [LimitKind::ValueOccurrences, LimitKind::ResultUnits] {
            match kind {
                LimitKind::ValueOccurrences => {
                    limits.value_occurrences = first_meter.consumed(kind)
                }
                LimitKind::ResultUnits => limits.result_units = first_meter.consumed(kind),
                _ => unreachable!(),
            }
        }
        limits.work_units = work * 2;
        let fresh = WorkScope::new(limits);
        let complete = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || fresh.meter())
            .unwrap();
        assert_eq!(complete.outcome, ClauseSetOutcome::True);
        assert_eq!(fresh.consumed_work(), work * 2);
        let cancel = filament_exact::Cancel::new();
        let prefix = WorkScope::new(limits);
        let mut calls = 0;
        let cancelled = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || {
                calls += 1;
                if calls == 2 {
                    cancel.cancel(filament_exact::CancelCause::Requested);
                }
                prefix.meter().with_cancel(cancel.clone())
            })
            .unwrap();
        assert_eq!(cancelled.outcome, ClauseSetOutcome::Incomplete);
        assert_eq!(
            prefix.consumed_work(),
            work,
            "cancellation preserves the admitted first clause"
        );
    };
    exercise(world.system());
    through_the_wire(&world, |input| {
        exercise(world.admit_input(input, 1_000_000).unwrap())
    });
}

#[trace("FR-120-AC-36")]
#[test]
fn probability_candidate_local_denial_precedes_shared_work_and_commits_only_admissions() {
    use crate::simulation::ExpansionLimit;
    use filament_exact::{LimitKind, WorkScope};
    let world = World::new(&world::link());
    let mut system = world.system_within(1);
    let mut limits = system.meter_limits();
    limits.work_units = 1;
    let scope = WorkScope::new(limits);
    system.probability_work = Some(scope.clone());
    let mut budget = system.budget();
    budget.charge().unwrap();
    assert_eq!(scope.consumed_work(), 1);
    assert_eq!(
        budget.charge().unwrap_err().limit,
        Some(ExpansionLimit::MaxCandidates)
    );
    assert_eq!(scope.consumed_work(), 1);
    assert_eq!(budget.used(), 1);
    let mut another = system.budget();
    assert_eq!(
        another.charge().unwrap_err().limit,
        Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
    );
    assert_eq!(another.used(), 0);
}

#[trace("FR-120-AC-36")]
#[test]
fn an_all_rejected_argument_domain_still_exhausts_the_candidate_limit() {
    use filament_exact::WorkScope;

    let mut model = world::link();
    model.operations = vec![world::Operation {
        name: "noop",
        parameters: vec![
            ("left", world::BOOLEAN.to_owned()),
            ("right", world::BOOLEAN.to_owned()),
        ],
        modifies: Vec::new(),
    }];
    model.body = "pre Reject using v on M::Msg::noop { false }\n".to_owned();
    let world = World::new(&model);
    for cap in [3, 4] {
        let mut system = world.system_within(cap);
        let scope = WorkScope::new(system.meter_limits());
        system.probability_work = Some(scope.clone());
        let start = initial(&system);
        let expanded = system.successors(&start);
        if cap == 3 {
            assert_eq!(
                expanded.expect_err("the fourth argument is unfunded").limit,
                Some(crate::simulation::ExpansionLimit::MaxCandidates)
            );
        } else {
            let expanded = expanded.expect("four argument vectors fit");
            assert!(expanded.successors.is_empty());
            assert!(expanded.findings.is_empty());
        }
        assert!(scope.consumed_work() >= cap);
    }
}

#[trace("FR-120-AC-36")]
#[test]
fn the_unfunded_trial_is_not_materialized_under_successor_accounting() {
    use crate::simulation::ExpansionLimit;

    let mut calls = 0;
    let mut budget = super::super::walk::CandidateCount::new(1);
    let value = budget
        .materialize(|| {
            calls += 1;
            Ok(10)
        })
        .expect("the first trial is funded");
    assert_eq!(value, 10);
    let next = budget.materialize(|| {
        calls += 1;
        Ok(20)
    });
    assert_eq!(
        next.expect_err("the second trial is unfunded").limit,
        Some(ExpansionLimit::MaxCandidates)
    );
    assert_eq!(budget.used(), 1);
    assert_eq!(calls, 1);
}

// Evaluate the clause-free fixture's actual Boolean result-order preparation
// separately from its argument, candidate and evaluated-pair charges.
fn measured_boolean_result_baseline(
    system: &mut super::ModelSystem<'_>,
    start: &ModelSimState,
) -> u64 {
    let scope = filament_exact::WorkScope::new(system.meter_limits());
    system.probability_work = Some(scope.clone());
    let ordered = super::super::frames::boolean_result_order(system, start)
        .expect("the Boolean result domain orders");
    assert!(matches!(
        ordered.as_slice(),
        [Value::Boolean(false), Value::Boolean(true)]
    ));
    assert!(scope.consumed_work() > 0);
    scope.consumed_work()
}

#[trace("FR-120-AC-36")]
#[test]
fn probability_candidate_work_counts_argument_candidate_and_only_real_result_pairs() {
    use filament_exact::{LimitKind, WorkScope};
    let mut model = world::link();
    model.body.clear();
    model.operations = vec![world::Operation {
        name: "noop",
        parameters: Vec::new(),
        modifies: Vec::new(),
    }];
    for result in [false, true] {
        let world = if result {
            World::with_queries(&model, &[("noop", world::BOOLEAN)])
        } else {
            World::new(&model)
        };
        let exercise = |mut system: super::ModelSystem<'_>| {
            let start = initial(&system);
            let baseline = if result {
                measured_boolean_result_baseline(&mut system, &start)
            } else {
                0
            };
            let scope = WorkScope::new(system.meter_limits());
            system.probability_work = Some(scope.clone());
            let actions = system.actions(&start).unwrap().unwrap();
            assert_eq!(actions.len(), 1);
            assert_eq!(actions[0].draws.len(), 1);
            assert_eq!(actions[0].draws[0].successors.len(), 1);
            if result {
                assert_eq!(
                    scope.consumed_work(),
                    baseline + 3,
                    "argument, candidate and result pair"
                );
                let mut limits = system.meter_limits();
                limits.work_units = baseline + 2;
                let scope = WorkScope::new(limits);
                system.probability_work = Some(scope.clone());
                let stopped = system
                    .actions(&start)
                    .expect_err("first result pair is unfunded");
                assert_eq!(
                    stopped.limit,
                    Some(crate::simulation::ExpansionLimit::EvaluationMeter(
                        LimitKind::WorkUnits,
                    ))
                );
                assert_eq!(scope.consumed_work(), baseline + 2);
            } else {
                assert_eq!(
                    scope.consumed_work(),
                    2,
                    "argument and unchanged candidate only"
                );
            }
        };
        exercise(world.system());
        through_the_wire(&world, |input| {
            exercise(world.admit_input(input, 1_000_000).unwrap())
        });
    }
}

#[trace("FR-120-AC-35", "FR-120-AC-36")]
#[test]
fn admits_result_order_and_denies_the_first_unfunded_pair_before_materialization() {
    use super::super::frames::MATERIALIZED_RESULT_PAIRS;
    use crate::simulation::ExpansionLimit;
    use filament_exact::{LimitKind, WorkScope};

    let mut model = world::link();
    model.body.clear();
    model.operations = vec![world::Operation {
        name: "noop",
        parameters: Vec::new(),
        modifies: Vec::new(),
    }];
    let world = World::with_queries(&model, &[("noop", world::BOOLEAN)]);
    let mut system = world.system();
    let regular = system.meter_limits();
    let start = initial(&system);
    let baseline = measured_boolean_result_baseline(&mut system, &start);
    let ample = WorkScope::new(regular);
    system.probability_work = Some(ample.clone());
    MATERIALIZED_RESULT_PAIRS.with(|count| count.set(0));
    let complete = system.actions(&start).unwrap().unwrap();
    assert_eq!(complete[0].draws[0].successors.len(), 1);
    assert_eq!(MATERIALIZED_RESULT_PAIRS.with(std::cell::Cell::get), 1);
    assert_eq!(
        ample.consumed_work(),
        baseline + 3,
        "one argument, candidate and result pair"
    );

    let scope = WorkScope::new(filament_exact::ScalarLimits {
        work_units: baseline + 2,
        ..regular
    });
    system.probability_work = Some(scope.clone());
    MATERIALIZED_RESULT_PAIRS.with(|count| count.set(0));
    let denied = system
        .actions(&start)
        .expect_err("the first pair is unfunded");
    assert_eq!(
        denied.limit,
        Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
    );
    assert_eq!(scope.consumed_work(), baseline + 2);
    assert_eq!(MATERIALIZED_RESULT_PAIRS.with(std::cell::Cell::get), 0);

    // A second result-order preparation cannot replenish the item's work.
    // Enough remains to form its argument and candidate, but not to order
    // the entire domain. Result-unit capacity is deliberately plentiful.
    let bound = baseline + 3 + 2 + baseline - 1;
    let scope = WorkScope::new(filament_exact::ScalarLimits {
        work_units: bound,
        ..regular
    });
    system.probability_work = Some(scope.clone());
    MATERIALIZED_RESULT_PAIRS.with(|count| count.set(0));
    assert_eq!(
        system.actions(&start).unwrap().unwrap()[0].draws[0]
            .successors
            .len(),
        1
    );
    assert_eq!(scope.consumed_work(), baseline + 3);
    let denied = system
        .actions(&start)
        .expect_err("the second result ordering is unfunded");
    assert_eq!(
        denied.limit,
        Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
    );
    assert_eq!(scope.consumed_work(), bound);
    assert_eq!(MATERIALIZED_RESULT_PAIRS.with(std::cell::Cell::get), 1);
}

#[trace("FR-120-AC-35")]
#[test]
fn probability_candidate_then_claim_predicate_and_reward_use_the_same_allowance() {
    use super::super::PredicateReading;
    use filament_checked::model::probabilistic::{ProbForm, ReachTarget};
    use filament_exact::{LimitKind, WorkScope};
    let mut model = probability_link_fixture();
    model.body.push_str("reward cost on Msg::send_a = 1 + 0;\nprobabilistic Check using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.5 [ eventually holds(m.delivered) ] }\n");
    let world = World::with_profiles(&model, &[("inf", "filament.temporal.infinite-trace/v1")]);
    let ProbForm::Reach {
        target: ReachTarget::Eventually(predicate),
        ..
    } = &world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Check")
        .unwrap()
        .form()
    else {
        panic!("eventually")
    };
    let exercise = |route: &str, mut system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let scope = WorkScope::new(system.meter_limits());
        system.probability_work = Some(scope.clone());
        let _ = match system.actions(&start) {
            Ok(decided) => decided,
            Err(stop) => panic!(
                "{route}: initial ample expansion stopped: {stop:?}; work={}/{}",
                scope.consumed_work(),
                system.meter_limits().work_units
            ),
        }
        .unwrap_or_else(|undecided| {
            panic!(
                "{route}: initial ample expansion undecided: {undecided:?}; work={}",
                scope.consumed_work()
            )
        });
        let expansion = scope.consumed_work();
        let walk = super::super::walk::walk_of(&system, &start, None).unwrap();
        let binding = walk.rows[0].reference.clone();
        drop(walk);
        assert!(matches!(
            system
                .state_predicates(&start, &[(predicate, Some(&binding))])
                .unwrap()
                .as_slice(),
            [PredicateReading::False]
        ));
        assert!(scope.consumed_work() > expansion);
        let mut limits = system.meter_limits();
        limits.work_units = expansion;
        let stopped = WorkScope::new(limits);
        system.probability_work = Some(stopped.clone());
        let _ = match system.actions(&start) {
            Ok(decided) => decided,
            Err(stop) => panic!(
                "{route}: repeated bounded expansion stopped: {stop:?}; work={}/{expansion}",
                stopped.consumed_work()
            ),
        }
        .unwrap_or_else(|undecided| {
            panic!(
                "{route}: repeated bounded expansion undecided: {undecided:?}; work={}",
                stopped.consumed_work()
            )
        });
        assert_eq!(stopped.consumed_work(), expansion);
        assert_eq!(
            system
                .state_predicates(&start, &[(predicate, Some(&binding))])
                .unwrap_err()
                .limit,
            Some(crate::simulation::ExpansionLimit::EvaluationMeter(
                LimitKind::WorkUnits
            ))
        );
        let reward = system.declared_rewards().next().unwrap();
        assert!(
            system
                .reward_value_with_cancel(reward, vec![Value::Boolean(false)], None)
                .is_err(),
            "the reward cannot obtain a fresh allowance after candidates"
        );
        assert_eq!(stopped.consumed_work(), expansion);
    };
    exercise("source", world.system());
}

/// Both model ports support current clauses; source-body probability claims
/// additionally run through the source-only predicate port tested above.
#[trace("FR-120-AC-35")]
#[test]
fn probability_candidate_then_current_clause_and_reward_share_scope_on_both_routes() {
    use super::super::{contracts, walk, ClauseOutcome};
    use crate::value::ClauseSetOutcome;
    use filament_exact::{LimitKind, WorkScope};
    let mut model = probability_link_fixture();
    model.body.push_str("invariant Valid using v on M::Msg at current { self.attempts >= 0 }\nreward cost on Msg::send_a = 1 + 0;\n");
    let world = World::new(&model);
    let exercise = |route: &str, mut system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let ample = WorkScope::new(system.meter_limits());
        system.probability_work = Some(ample.clone());
        let actions = match system.actions(&start) {
            Ok(decided) => decided,
            Err(stop) => panic!(
                "{route}: paid candidate expansion stopped: {stop:?}; work={}",
                ample.consumed_work()
            ),
        }
        .expect("the actual clauses decide");
        assert_eq!(actions.len(), 2);
        let expansion = ample.consumed_work();
        let (name, observation) = {
            let walk = walk::walk_of(&system, &start, None).unwrap();
            let [clause] = system.clauses.invariants.as_slice() else {
                panic!("one actual current clause")
            };
            (
                clause.qualified.clone(),
                contracts::invariant_observations(&walk, clause, 0),
            )
        };
        let set = [(name, &observation)];
        let control = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || system.fresh_meter())
            .expect("the real clause port evaluates");
        assert_eq!(control.outcome, ClauseSetOutcome::True);
        assert!(
            ample.consumed_work() > expansion,
            "{route}: the current clause performs real work after candidates"
        );
        let mut limits = system.meter_limits();
        limits.work_units = expansion;
        let scope = WorkScope::new(limits);
        system.probability_work = Some(scope.clone());
        let actions = system
            .actions(&start)
            .expect("one expansion fits B")
            .expect("all clauses decide");
        assert_eq!(actions.len(), 2);
        assert_eq!(scope.consumed_work(), expansion);
        let unpaid = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || system.fresh_meter())
            .expect("the unpaid clause retains its typed evaluation");
        assert_eq!(unpaid.outcome, ClauseSetOutcome::Incomplete);
        let mut results = unpaid.results;
        let Some(entry) = results.pop() else {
            panic!("one unpaid clause")
        };
        assert!(results.is_empty(), "only one unpaid clause");
        let contracts::ClauseEvaluationVerdict::Undecided(ClauseOutcome::Incomplete(denied)) =
            contracts::verdict(entry.evaluation.evaluation.outcome, None)
        else {
            panic!("{route}: expected the original scalar stop")
        };
        assert_eq!(denied.limit_kind, LimitKind::WorkUnits);
        assert_eq!(denied.limit, expansion);
        assert_eq!(denied.consumed, expansion);
        assert!(denied.next_charge > Integer::from(0_u64));
        let reward = system.declared_rewards().next().unwrap();
        let stopped = system
            .reward_value_with_cancel(reward, vec![Value::Boolean(false)], None)
            .expect_err("the reward shares the same spent allowance");
        assert_eq!(
            stopped.limit,
            Some(crate::simulation::ExpansionLimit::EvaluationMeter(
                LimitKind::WorkUnits
            ))
        );
        assert_eq!(
            scope.consumed_work(),
            expansion,
            "{route}: denied clause and reward add no work"
        );
    };
    exercise("source", world.system());
    through_probability_wire(&world, |input| {
        exercise("package", world.admit_input(input, 1_000_000).unwrap())
    });
}

#[trace("FR-120-AC-35")]
#[test]
fn probability_clause_factory_preserves_precondition_short_circuit_and_whole_set_refusal() {
    use super::super::{contracts, walk};
    use crate::value::ClauseSetOutcome;
    let mut model = world::link();
    model.body = "pre A using v on M::Msg::send_a { false }\npre B using v on M::Msg::send_a { self.attempts >= 0 }\n".to_owned();
    let world = World::new(&model);
    let exercise = |system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let walk = walk::walk_of(&system, &start, None).unwrap();
        let clauses = &system.clauses.preconditions;
        assert_eq!(clauses.len(), 2);
        let observations: Vec<_> = clauses
            .iter()
            .map(|clause| {
                let mut observations = contracts::invariant_observations(&walk, clause, 0);
                observations.pre = observations.current.take();
                observations.parameters = vec![("lost".to_owned(), Value::Boolean(false))];
                observations
            })
            .collect();
        let set: Vec<_> = clauses
            .iter()
            .zip(&observations)
            .rev()
            .map(|(clause, observations)| (clause.qualified.clone(), observations))
            .collect();
        let scope = filament_exact::WorkScope::new(system.meter_limits());
        let mut calls = 0;
        let evaluated = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut || {
                calls += 1;
                scope.meter()
            })
            .unwrap();
        assert_eq!(evaluated.outcome, ClauseSetOutcome::False);
        assert_eq!(
            calls, 1,
            "canonical A stops the reversed input set before B gets a meter"
        );
        assert_eq!(evaluated.results.len(), 1);
        assert_eq!(evaluated.results[0].name, clauses[0].qualified);
        let prefix = scope.consumed_work();
        calls = 0;
        let duplicates = vec![set[0].clone(), set[0].clone()];
        assert!(system
            .evaluator()
            .evaluate_clause_set(&duplicates, system.types, &mut || {
                calls += 1;
                scope.meter()
            })
            .is_err());
        assert_eq!(calls, 0);
        assert_eq!(
            scope.consumed_work(),
            prefix,
            "a malformed set is refused whole"
        );
    };
    exercise(world.system());
    through_the_wire(&world, |input| {
        exercise(world.admit_input(input, 1_000_000).unwrap())
    });
}

#[trace("FR-120-AC-35", "FR-120-AC-36")]
#[test]
fn probability_reward_admission_preserves_owner_incomplete_and_cancellation() {
    use super::super::{ModelCheckInput, ModelSystem, ProbabilityAdmissionFailure};
    use filament_exact::{Cancel, CancelCause, LimitKind, WorkScope};
    use std::sync::{Arc, OnceLock};
    let mut model = world::link();
    model.operations.truncate(1);
    model.operations[0].parameters.clear();
    model.body = "reward alpha on Msg::send_a = 1 + 0;\n".to_owned();
    let one = World::new(&model);
    let limits = one.system().meter_limits();
    let scope = WorkScope::new(limits);
    ModelSystem::new_with_work_scope(
        one.request_input(ModelCheckInput::source(&one.package), 1_000_000),
        scope.clone(),
        &Cancel::new(),
    )
    .expect("one valid arithmetic reward admits");
    let prefix = scope.consumed_work();
    assert!(prefix > 0);
    model.body.push_str("reward beta on Msg::send_a = 1 + 0;\n");
    let two = World::new(&model);
    let exercise = |input: ModelCheckInput<'_>| {
        let mut first_denial = None;
        for bound in [0, prefix] {
            let mut request = two.request_input(input.clone(), 1_000_000);
            request.limits.meter.work_units = bound;
            let scope = WorkScope::new(request.limits.meter);
            let failed = ModelSystem::new_with_work_scope(request, scope.clone(), &Cancel::new());
            let ProbabilityAdmissionFailure::Evaluation(denied) =
                failed.err().expect("reward admission stops")
            else {
                panic!("the scalar stop must retain its typed owner record")
            };
            assert_eq!(denied.limit_kind, LimitKind::WorkUnits);
            assert_eq!(denied.limit, bound);
            assert_eq!(denied.consumed, bound);
            assert_eq!(scope.consumed_work(), bound);
            assert!(denied.next_charge > Integer::from(0_u64));
            if let Some((point, amount)) = &first_denial {
                assert_eq!(
                    denied.charge_point, *point,
                    "the next reward reaches the same real charge point"
                );
                assert_eq!(&denied.next_charge, amount);
            } else {
                first_denial = Some((denied.charge_point, denied.next_charge));
            }
        }
        let request = two.request_input(input.clone(), 1_000_000);
        let scope = WorkScope::new(request.limits.meter);
        let observed = scope.clone();
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let cancel = Cancel::observing(move || {
            if observed.consumed_work() >= prefix {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(CancelCause::Requested);
            }
        });
        slot.set(cancel.clone()).unwrap();
        let failed = ModelSystem::new_with_work_scope(request, scope.clone(), &cancel);
        let ProbabilityAdmissionFailure::Evaluation(denied) =
            failed.err().expect("cancelled reward admission stops")
        else {
            panic!("typed cancellation prefix")
        };
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
        assert_eq!(denied.limit_kind, LimitKind::WorkUnits);
        assert_eq!(denied.consumed, prefix);
        assert_eq!(
            denied.limit, prefix,
            "owner cancellation records the admitted prefix"
        );
        assert_eq!(scope.consumed_work(), prefix);
        let mut ordinary = two.request_input(input, 1_000_000);
        ordinary.limits.meter.work_units = 0;
        assert!(
            matches!(
                ModelSystem::new(ordinary),
                Err(AdmissionFailure::Incomplete(_))
            ),
            "ordinary unscoped admission retains its original failure type"
        );
    };
    exercise(ModelCheckInput::source(&two.package));
    through_the_wire(&two, exercise);
}

#[trace("TC-636", "FR-201-AC-22", "FR-202-AC-22", "FR-282-AC-17")]
#[test]
fn caller_cancellation_enters_qualified_contract_and_state_predicate_meters() {
    use super::super::PredicateReading;
    use filament_checked::model::probabilistic::{ProbForm, ReachTarget};
    use filament_exact::{Cancel, CancelCause};
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};
    let mut model = world::link();
    model.body.push_str("invariant Valid using v on M::Msg at current { self.attempts >= 0 }\nprobabilistic Check using inf on M over (m: M::Msg) under every scheduler on origin { probability >= 0.5 [ eventually holds(m.delivered) ] }\n");
    let world = World::with_profiles(&model, &[("inf", "filament.temporal.infinite-trace/v1")]);
    let system = world.system();
    let start = initial(&system);
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Check")
        .unwrap();
    let ProbForm::Reach {
        target: ReachTarget::Eventually(predicate),
        ..
    } = claim.form()
    else {
        panic!("a checked eventually state predicate");
    };
    let walk = super::super::walk::walk_of(&system, &start, None).unwrap();
    let binding = &walk.rows.first().unwrap().reference;
    assert!(matches!(
        system
            .state_predicates(&start, &[(predicate, Some(binding))])
            .unwrap()
            .as_slice(),
        [PredicateReading::False]
    ));
    assert_eq!(system.actions(&start).unwrap().unwrap().len(), 2);
    assert_eq!(
        system
            .weighted_steps(&start, world.workload("Even"))
            .unwrap()
            .unwrap()
            .len(),
        4
    );
    // Invariants run before candidate generation: the observer is entered
    // by a qualified invariant/predicate meter, with no poll offset oracle.
    for (mode, cause) in [
        ("actions", CancelCause::Requested),
        ("workload", CancelCause::Deadline),
        ("predicate", CancelCause::Requested),
    ] {
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let calls = Arc::new(AtomicU32::new(0));
        let seen = Arc::clone(&calls);
        let cancel = Cancel::observing(move || {
            seen.fetch_add(1, Ordering::Relaxed);
            weak.upgrade().unwrap().get().unwrap().cancel(cause);
        });
        slot.set(cancel.clone()).unwrap();
        let stopped = match mode {
            "actions" => system.actions_with_cancel(&start, &cancel).is_err(),
            "workload" => system
                .weighted_steps_with_cancel(&start, world.workload("Even"), &cancel)
                .is_err(),
            "predicate" => system
                .state_predicates_with_cancel(&start, &[(predicate, Some(binding))], &cancel)
                .is_err(),
            _ => unreachable!(),
        };
        assert!(stopped, "{mode} must stop inside qualified evaluation");
        assert_eq!(cancel.tripped(), Some(cause));
        assert!(calls.load(Ordering::Relaxed) > 0);
    }
    assert_eq!(system.actions(&start).unwrap().unwrap().len(), 2);
}

/// The identity text of `system`'s operation `name`.
fn operation_text(system: &super::ModelSystem<'_>, name: &str) -> String {
    system
        .operations()
        .into_iter()
        .find(|(_, operation, _)| *operation == name)
        .map(|(_, _, text)| text.to_owned())
        .unwrap_or_else(|| panic!("no operation {name}"))
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
}

fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

fn integer_of(value: &Value) -> i64 {
    match value {
        Value::Integer(integer) => integer.to_string().parse().expect("small"),
        other => panic!("not an integer: {other:?}"),
    }
}

fn boolean_of(value: &Value) -> bool {
    match value {
        Value::Boolean(flag) => *flag,
        other => panic!("not a Boolean: {other:?}"),
    }
}

fn steps(
    system: &super::ModelSystem<'_>,
    state: &ModelSimState,
    world: &World,
    workload: &str,
) -> Vec<WeightedStep> {
    system
        .weighted_steps(state, world.workload(workload))
        .expect("the state expands")
        .expect("the state is Markov")
}

fn sum(steps: &[WeightedStep]) -> Rational {
    steps
        .iter()
        .fold(Rational::from_integer(Integer::zero()), |total, step| {
            total.add(&step.probability)
        })
}

/// The one reward value of a step.
fn duration(step: &WeightedStep) -> i64 {
    let [(name, value)] = &step.rewards[..] else {
        panic!("one reward: {:?}", step.rewards);
    };
    assert_eq!(name.as_str(), "duration");
    integer_of(value)
}

/// The transition's argument texts.
fn arguments(step: &WeightedStep) -> Vec<String> {
    match &step.transition {
        TransitionId::Operation(transition) => transition.arguments().to_vec(),
        TransitionId::Stutter => panic!("a stutter step"),
    }
}

/// FR-187-AC-1 (TC-622 step 1): `Service` (`Phase` as `Int[0, 2]`,
/// `outcome` a `Boolean`, `d` typed `Millis`) at `phase = 1, attempts = 0`
/// under `Steady` has six `attempt` steps whose probabilities are the
/// products of `d`'s and `outcome`'s, summing to 1, with `duration = d`; at
/// `phase = 0` the only step is `request`, probability 1, `duration` 0.
#[trace("TC-622", "FR-187-AC-1")]
#[test]
fn service_steps_carry_the_products_of_their_draws() {
    let world = World::new(&world::service(""));
    let system = world.system();
    let idle = initial(&system);
    let [request] = <[_; 1]>::try_from(steps(&system, &idle, &world, "Steady")).expect("one step");
    assert_eq!(request.probability, ratio(1, 1));
    assert_eq!(duration(&request), 0);
    assert_eq!(integer_of(&field(&request.post, "phase")), 1);
    assert_eq!(integer_of(&field(&request.post, "attempts")), 0);

    let busy = steps(&system, &request.post, &world, "Steady");
    assert_eq!(busy.len(), 6);
    assert_eq!(sum(&busy), ratio(1, 1));
    let expected = [
        (1, true, ratio(441, 500)),
        (1, false, ratio(9, 500)),
        (3, true, ratio(343, 5000)),
        (3, false, ratio(7, 5000)),
        (12, true, ratio(147, 5000)),
        (12, false, ratio(3, 5000)),
    ];
    for (d, ok, probability) in expected {
        let texts = [
            crate::simulation::model::frames::text_of(&int(d), system.typing()).expect("text"),
            crate::simulation::model::frames::text_of(&Value::Boolean(ok), system.typing())
                .expect("text"),
        ];
        let step = busy
            .iter()
            .find(|step| arguments(step) == texts)
            .unwrap_or_else(|| panic!("a step with d = {d}, ok = {ok}"));
        assert_eq!(step.probability, probability, "d = {d}, ok = {ok}");
        assert_eq!(duration(step), d);
        let phase = integer_of(&field(&step.post, "phase"));
        assert_eq!(phase, if ok { 2 } else { 1 });
    }
}

/// FR-187-AC-2 (TC-622 step 2): `Link` under `Even` at its initial state
/// gives `send_a` delivered `9/20`, lost `1/20`, `send_b` delivered `2/5`,
/// lost `1/10`; `actions` gives two actions in canonical order whose draws
/// each sum to 1; at a delivered state the only step is the stutter step.
#[trace("TC-622", "FR-187-AC-2")]
#[test]
fn link_steps_weigh_operations_then_draws() {
    let world = World::new(&world::link());
    let system = world.system();
    let start = initial(&system);
    let weighted = steps(&system, &start, &world, "Even");
    assert_eq!(weighted.len(), 4);
    assert_eq!(sum(&weighted), ratio(1, 1));
    for step in &weighted {
        let TransitionId::Operation(transition) = &step.transition else {
            panic!("an operation step");
        };
        let identity = step
            .identity
            .as_ref()
            .expect("the step's scheduled identity");
        assert_eq!(identity.operation, transition.operation());
        assert!(identity.arguments.is_empty());
        let [lost] = &step.random[..] else {
            panic!("one drawn value: {:?}", step.random);
        };
        assert_eq!(
            boolean_of(lost),
            !boolean_of(&field(&step.post, "delivered"))
        );
    }
    let probability = |operation: &str, lost: bool| {
        weighted
            .iter()
            .find(|step| {
                let TransitionId::Operation(transition) = &step.transition else {
                    return false;
                };
                transition.operation() == operation_text(&system, operation).as_str()
                    && boolean_of(&field(&step.post, "delivered")) != lost
            })
            .map(|step| step.probability.clone())
            .unwrap_or_else(|| panic!("{operation} lost = {lost}"))
    };
    assert_eq!(probability("send_a", false), ratio(9, 20));
    assert_eq!(probability("send_a", true), ratio(1, 20));
    assert_eq!(probability("send_b", false), ratio(2, 5));
    assert_eq!(probability("send_b", true), ratio(1, 10));

    let actions = system
        .actions(&start)
        .expect("the state expands")
        .expect("decided");
    assert_eq!(actions.len(), 2);
    let operations: Vec<String> = actions
        .iter()
        .map(|action| action.identity.operation.clone())
        .collect();
    let mut ordered = vec![
        operation_text(&system, "send_a"),
        operation_text(&system, "send_b"),
    ];
    ordered.sort_by_key(|text| {
        super::identity_bytes(text, &actions[0].identity.receiver, &[], system.typing())
            .expect("bytes")
    });
    assert_eq!(operations, ordered);
    for action in &actions {
        assert!(action.identity.arguments.is_empty());
        assert_eq!(action.draws.len(), 2);
        let total = action
            .draws
            .iter()
            .fold(Rational::from_integer(Integer::zero()), |total, draw| {
                total.add(&draw.probability)
            });
        assert_eq!(total, ratio(1, 1));
        // Canonical order of the drawn vectors: `false` before `true`.
        let drawn: Vec<bool> = action
            .draws
            .iter()
            .map(|draw| boolean_of(&draw.random[0]))
            .collect();
        assert_eq!(drawn, [false, true]);
    }

    let delivered = weighted
        .iter()
        .find(|step| boolean_of(&field(&step.post, "delivered")))
        .expect("a delivering step");
    let [stutter] =
        <[_; 1]>::try_from(steps(&system, &delivered.post, &world, "Even")).expect("one step");
    assert_eq!(stutter.transition, TransitionId::Stutter);
    assert!(stutter.identity.is_none());
    assert!(stutter.random.is_empty());
    assert_eq!(stutter.probability, ratio(1, 1));
    assert!(stutter.rewards.is_empty());
}

/// FR-187-AC-3 (TC-622 step 3): a `Health` whose `tick` leaves `spare`
/// unconstrained is not Markov under `Steady`: `weighted_steps` names the
/// state key, `tick`, the first drawn `fault` (`false`) and 2 post-states,
/// and `actions` gives one action whose draws each carry two successors. A
/// `Health` with no post-state for `fault = true` gives `NotMarkov` with 0
/// post-states, and its action's `true` draw carries none.
#[trace("TC-622", "FR-187-AC-3")]
#[test]
fn health_variants_are_not_markov() {
    let world = World::new(&world::loose_health());
    let system = world.system();
    let start = initial(&system);
    let state_key = system.canonical_state_key(&start).expect("a key");
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Steady"))
            .expect("the state expands"),
        "two post-states per draw",
    );
    assert_eq!(not_markov.state, state_key);
    assert_eq!(
        not_markov.transition.operation,
        operation_text(&system, "tick")
    );
    assert!(not_markov.transition.arguments.is_empty());
    assert!(super::same_values(
        &not_markov.random,
        &[Value::Boolean(false)]
    ));
    assert_eq!(not_markov.post_states, 2);
    let [action] = <[_; 1]>::try_from(system.actions(&start).expect("expands").expect("decided"))
        .expect("one");
    assert_eq!(action.draws.len(), 2);
    assert!(action.draws.iter().all(|draw| draw.successors.len() == 2));

    let world = World::new(&world::blocked_health());
    let system = world.system();
    let start = initial(&system);
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Steady"))
            .expect("the state expands"),
        "no post-state for fault = true",
    );
    assert!(super::same_values(
        &not_markov.random,
        &[Value::Boolean(true)]
    ));
    assert_eq!(not_markov.post_states, 0);
    let [action] = <[_; 1]>::try_from(system.actions(&start).expect("expands").expect("decided"))
        .expect("one");
    let counts: Vec<(bool, usize)> = action
        .draws
        .iter()
        .map(|draw| (boolean_of(&draw.random[0]), draw.successors.len()))
        .collect();
    assert_eq!(counts, [(false, 1), (true, 0)]);
}

/// Caller admission must succeed before retaining the owned refusal box.
#[trace("TC-622", "FR-187-AC-3")]
#[test]
fn not_markov_box_admission_preserves_payload_and_caller_refusals() {
    use super::super::{ModelKeyBudget, ModelKeyError, ModelKeyExpansionError};
    use filament_exact::{
        Cancel, CancelCause, IntegerDecimalBudget, Reservation, ReservationDenied,
    };

    #[derive(Clone, Debug, Eq, PartialEq)]
    enum Admission {
        Storage(usize),
        Work(u64),
    }
    #[derive(Default)]
    struct Budget<'a> {
        charges: Vec<Admission>,
        deny: Option<usize>,
        cancel_on: Option<(usize, &'a Cancel)>,
    }
    impl Budget<'_> {
        fn charge(&mut self, charge: Admission) -> Result<(), ReservationDenied> {
            let index = self.charges.len();
            self.charges.push(charge);
            if let Some((at, cancel)) = self.cancel_on {
                if at == index {
                    cancel.cancel(CancelCause::Deadline);
                }
            }
            if self.deny == Some(index) {
                Err(ReservationDenied)
            } else {
                Ok(())
            }
        }
    }
    impl Reservation for Budget<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.charge(Admission::Storage(bytes))
        }
    }
    impl IntegerDecimalBudget for Budget<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.charge(Admission::Work(units))
        }
    }
    impl ModelKeyBudget for Budget<'_> {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    for post in ["true", "self.up and not self.up"] {
        let world = World::new(&world::gate("true", post, ""));
        let system = world.system();
        let start = initial(&system);
        let expected = not_markov_of(
            system
                .weighted_steps(&start, world.workload("Unit"))
                .unwrap(),
            "the legacy port retains its complete refusal",
        );
        let mut admitted = Budget::default();
        let result = system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admitted,
            &Cancel::new(),
        );
        assert_eq!(not_markov_of(result.unwrap(), "admitted refusal"), expected);
        let boundary = admitted.charges.len() - 2;
        assert_eq!(
            &admitted.charges[boundary..],
            &[
                Admission::Work(1),
                Admission::Storage(size_of::<NotMarkov>())
            ]
        );
        for denied in [boundary, boundary + 1] {
            let mut budget = Budget {
                deny: Some(denied),
                ..Budget::default()
            };
            let result = system.weighted_steps_with_budget(
                &start,
                world.workload("Unit"),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut budget,
                &Cancel::new(),
            );
            assert!(
                matches!(
                    result,
                    Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
                ),
                "{result:?}"
            );
            assert_eq!(budget.charges, admitted.charges[..=denied]);
        }
        let cancel = Cancel::new();
        let mut budget = Budget {
            cancel_on: Some((boundary + 1, &cancel)),
            ..Budget::default()
        };
        let result = system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut budget,
            &cancel,
        );
        assert!(
            matches!(
                result,
                Err(ModelKeyExpansionError::Key(ModelKeyError::Cancelled(
                    CancelCause::Deadline
                )))
            ),
            "{result:?}"
        );
        assert_eq!(budget.charges, admitted.charges);
    }
}

/// A many-successor `NotMarkov` keeps the first two canonical evidence keys
/// without paying for insertion sorting every successor.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn weighted_steps_reports_not_markov_with_many_successors_within_key_budget() {
    use super::super::ModelKeyBudget;
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};

    struct Budget {
        used: u64,
        limit: u64,
    }
    impl Reservation for Budget {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            let used = self.used.checked_add(units).ok_or(ReservationDenied)?;
            if used > self.limit {
                return Err(ReservationDenied);
            }
            self.used = used;
            Ok(())
        }
    }
    impl ModelKeyBudget for Budget {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }

    let mut model = world::gate("", "true", "");
    model.integers = vec![("Index", 0, 2047)];
    model.fields[0].1 = "ix://test/gate/Index".to_owned();
    model.initial = serde_json::json!({"up": {"integer": "0"}});
    let world = World::new(&model);
    let system = world.system();
    let start = initial(&system);
    let actions = system.actions(&start).expect("expands").expect("decided");
    let canonical_examples: Vec<_> = actions[0].draws[0]
        .successors
        .iter()
        .take(2)
        .map(|(_, post)| system.canonical_state_key(post).expect("canonical key"))
        .collect();
    let mut budget = Budget {
        used: 0,
        limit: 128_000_000,
    };
    let result = match system.weighted_steps_with_budget(
        &start,
        world.workload("Unit"),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &Cancel::new(),
    ) {
        Ok(result) => result,
        Err(error) => panic!(
            "the bounded refusal fits its identity budget: {error:?}; used {} of {}",
            budget.used, budget.limit
        ),
    };
    let refusal = not_markov_of(result, "the large draw is not Markov");

    assert_eq!(refusal.post_states, 2048);
    assert_eq!(refusal.post_state_examples.len(), 2);
    assert_eq!(refusal.post_state_examples, canonical_examples);
    assert!(refusal.post_state_examples[0] < refusal.post_state_examples[1]);
    assert!(budget.used <= budget.limit);
}

/// The complete-key fallback keeps its original
/// funded comparison order when a later successor becomes the new minimum.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn not_markov_complete_key_fallback_keeps_the_later_minimum_work_boundary() {
    use super::super::key_budget::{KeyPolicy, ModelKeyError};
    use crate::simulation::{ExpansionLimit, ExpansionStop, StateKey};
    use std::cell::Cell;

    struct Keys {
        next: Cell<usize>,
        work: Cell<u64>,
        limit: u64,
    }
    impl KeyPolicy for Keys {
        fn row_key(&self, _: &super::ModelSystem<'_>, _: &Value) -> Result<Vec<u8>, ExpansionStop> {
            Ok(Vec::new())
        }

        fn integer(&self, _: &Integer) -> Result<(), ExpansionStop> {
            Ok(())
        }

        fn admit(&self, _: usize) -> Result<(), ExpansionStop> {
            Ok(())
        }

        fn work(&self, units: u64) -> Result<(), ExpansionStop> {
            let used = self.work.get().checked_add(units).ok_or_else(|| {
                super::super::walk::exhausted(ExpansionLimit::EvaluationMeter(
                    filament_exact::LimitKind::WorkUnits,
                ))
            })?;
            if used > self.limit {
                return Err(super::super::walk::exhausted(
                    ExpansionLimit::EvaluationMeter(filament_exact::LimitKind::WorkUnits),
                ));
            }
            self.work.set(used);
            Ok(())
        }

        fn fail(&self, _: ModelKeyError) -> ExpansionStop {
            super::super::walk::exhausted(ExpansionLimit::EvaluationMeter(
                filament_exact::LimitKind::WorkUnits,
            ))
        }

        fn key(
            &self,
            _: &super::ModelSystem<'_>,
            _: &fsl_semantics::model::state::ModelState,
        ) -> Result<StateKey, ExpansionStop> {
            let key = [3, 2, 1].get(self.next.get()).copied().ok_or_else(|| {
                super::super::walk::exhausted(ExpansionLimit::EvaluationMeter(
                    filament_exact::LimitKind::WorkUnits,
                ))
            })?;
            self.next.set(self.next.get() + 1);
            Ok(StateKey::from_canonical_bytes(vec![key]))
        }
    }

    let mut model = world::gate("", "true", "");
    model.integers = vec![("Index", 0, 2)];
    model.fields[0].1 = format!("ix://{}/Index", model.package);
    model.initial = serde_json::json!({"up": {"integer": "0"}});
    let world = World::new(&model);
    let system = world.system();
    let start = initial(&system);
    let actions = system.actions(&start).expect("expands").expect("decided");
    let action = actions.first().expect("one action");
    let draw = action
        .draws
        .iter()
        .find(|draw| draw.successors.len() == 3)
        .expect("an ineligible draw has three distinct index successors");

    let keys = Keys {
        next: Cell::new(0),
        work: Cell::new(0),
        limit: 2,
    };
    let examples = system
        .not_markov_post_keys_impl(draw, None, Some(&keys))
        .expect("the later minimum fits the original two-comparison work budget");
    assert_eq!(keys.work.get(), 2);
    assert_eq!(
        examples,
        [
            StateKey::from_canonical_bytes(vec![1]),
            StateKey::from_canonical_bytes(vec![2]),
        ]
    );
}

/// The full drawn identity preserves parameter order even when a random
/// parameter lies between non-random parameters and no successor exists.
#[trace("TC-622", "FR-187-AC-3")]
#[test]
fn not_markov_retains_the_full_identity_with_interleaved_random_arguments() {
    for (post, spare, count) in [
        ("true", false, 2),
        ("true", true, 4),
        ("self.up and not self.up", false, 0),
    ] {
        let mut model = world::gate("left and not right", post, "");
        model.operations[0].parameters = vec![
            ("left", world::BOOLEAN.to_owned()),
            ("x", world::BOOLEAN.to_owned()),
            ("right", world::BOOLEAN.to_owned()),
        ];
        if spare {
            model.fields.push(("spare", world::BOOLEAN.to_owned()));
            model.operations[0].modifies.push("spare");
            model.initial["spare"] = serde_json::json!({"boolean": false});
        }
        let world = World::new(&model);
        let system = world.system();
        let start = initial(&system);
        let not_markov = not_markov_of(
            system
                .weighted_steps(&start, world.workload("Unit"))
                .expect("the state expands"),
            "the draw has zero or multiple post-states",
        );
        assert_eq!(not_markov.post_states, count);
        assert_eq!(
            not_markov.state,
            system.canonical_state_key(&start).unwrap()
        );
        assert_eq!(
            not_markov.transition.operation,
            operation_text(&system, "step")
        );
        assert!(super::same_values(
            &not_markov.transition.arguments,
            &[Value::Boolean(true), Value::Boolean(false)]
        ));
        assert!(super::same_values(
            &not_markov.random,
            &[Value::Boolean(false)]
        ));
        let drawn = &not_markov.drawn_transition;
        assert_eq!(drawn.operation(), not_markov.transition.operation);
        let receiver = super::super::reference_canonical_text(&not_markov.transition.receiver)
            .expect("the receiver has canonical text");
        assert_eq!(drawn.receiver(), Some(receiver.as_str()));
        assert_eq!(
            drawn.arguments(),
            &[
                r#"{"type":"boolean","value":true}"#,
                r#"{"type":"boolean","value":false}"#,
                r#"{"type":"boolean","value":false}"#,
            ]
        );
        let [action] = <[_; 1]>::try_from(
            system
                .enabled_actions(&start)
                .expect("expands")
                .expect("decided"),
        )
        .expect("one enabled scheduled identity, including the zero-post case");
        let draw = action
            .draws
            .first()
            .expect("a draw even without successors");
        assert_eq!(&draw.transition, drawn);
        assert_eq!(draw.successors.len(), usize::try_from(count).unwrap());
        let expected = draw
            .successors
            .iter()
            .take(2)
            .map(|(_, post)| {
                system
                    .canonical_state_key(post)
                    .expect("an actual post-state")
            })
            .collect::<Vec<_>>();
        assert_eq!(not_markov.post_state_examples, expected);
        assert_eq!(
            not_markov.post_state_examples.len(),
            usize::try_from(count.min(2)).unwrap()
        );
        assert!(not_markov
            .post_state_examples
            .windows(2)
            .all(|pair| pair[0] < pair[1]));
        for (transition, _) in &draw.successors {
            assert_eq!(transition, drawn);
        }
    }
}

/// The bounded evidence capture refuses a repeated state instead of
/// exporting the same state twice as evidence of nondeterminism.
#[trace("TC-622", "FR-187-AC-3")]
#[test]
fn not_markov_post_evidence_requires_distinct_owner_keys() {
    let world = World::new(&world::loose_health());
    let system = world.system();
    let [mut action] = <[_; 1]>::try_from(
        system
            .actions(&initial(&system))
            .expect("expands")
            .expect("decided"),
    )
    .expect("one action");
    let draw = action.draws.first_mut().expect("a draw");
    assert_eq!(draw.successors.len(), 2);
    let first = draw
        .successors
        .first()
        .expect("an actual successor")
        .clone();
    draw.successors[1] = first;
    assert_eq!(
        system
            .not_markov_post_keys(draw)
            .expect_err("duplicate owner keys"),
        super::super::walk::stop(super::super::BROKEN)
    );
}

/// FR-187-AC-4 (TC-622 step 4): `refund = n - 3` over `n: Int[0, 5]`
/// refuses admission `invalid_probabilistic_model`/`negative-reward`,
/// naming the operation, the reward and `n = 0`.
#[trace("FSpec-TC-1561", "FSpec-FR-411-AC-17")]
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn a_negative_reward_refuses_admission() {
    let model = world::refund();
    let world = World::with_s3_reward_signs_unchecked(&model);
    let Err(AdmissionFailure::Refused(record)) = world.admit() else {
        panic!("admission refuses");
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        (Code::InvalidProbabilisticModel.as_str(), "negative-reward")
    );
    assert_eq!(
        record.fields.get("reward").map(String::as_str),
        Some("refund")
    );
    assert_eq!(
        record.fields.get("operation"),
        Some(&model.ident("Account/pay"))
    );
    assert_eq!(
        record.fields.get("arguments").map(String::as_str),
        Some("n = 0")
    );
}

/// FR-187-AC-4 (TC-622 step 4): over every state of `Service`, the
/// transitions `weighted_steps` gives positive probability under `Steady`
/// are exactly FR-120's successors (ADR-024 PM-6). Unlike FR-187-AC-1, this
/// clause does not depend on `Service`'s value types: PM-6 compares
/// transition sets.
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn the_support_graph_is_the_state_graph() {
    let world = World::new(&world::service(""));
    let system = world.system();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([initial(&system)]);
    while let Some(state) = queue.pop_front() {
        let (key, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("a key");
        if !seen.insert(key) {
            continue;
        }
        let successors: BTreeSet<(Vec<u8>, Vec<u8>)> = system
            .successors(&state)
            .expect("expands")
            .successors
            .iter()
            .map(|(transition, post)| {
                (
                    system.transition_key(transition).expect("bytes"),
                    system
                        .state_key(
                            post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .expect("key")
                        .0,
                )
            })
            .collect();
        let weighted = steps(&system, &state, &world, "Steady");
        let positive: BTreeSet<(Vec<u8>, Vec<u8>)> = weighted
            .iter()
            .filter(|step| !step.probability.is_zero())
            .map(|step| {
                let TransitionId::Operation(transition) = &step.transition else {
                    panic!("Service has no terminal state");
                };
                (
                    system.transition_key(transition).expect("bytes"),
                    system
                        .state_key(
                            &step.post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .expect("key")
                        .0,
                )
            })
            .collect();
        assert_eq!(positive, successors);
        assert_eq!(positive.len(), weighted.len());
        queue.extend(weighted.into_iter().map(|step| step.post));
    }
    // Idle at 0, 1 and 2 attempts (`reset` keeps them), Busy at 0 and 1,
    // and Done at 1 and 2.
    assert_eq!(seen.len(), 7);
}

#[trace("FR-101-AC-2")]
#[test]
fn model_state_key_memo_tracks_clones_and_cell_mutation() {
    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let cloned = state.clone();
    assert!(state.shares_key_memo(&cloned));
    let cold_debug = format!("{state:?}");
    let original = system
        .state_key(
            &state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("key")
        .0;
    #[cfg(feature = "test-support")]
    let original_encodes = system.canonical_encode_count();
    assert_eq!(format!("{state:?}"), cold_debug);
    assert_eq!(
        system
            .state_key(
                &cloned,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .expect("cloned key")
            .0,
        original
    );
    #[cfg(feature = "test-support")]
    assert_eq!(
        system.canonical_encode_count(),
        original_encodes,
        "a clone reuses the raw state encoding"
    );

    let (population, objects) = state
        .state()
        .populations
        .iter()
        .next()
        .expect("one population");
    let (key, object) = objects.iter().next().expect("one object");
    let (field, _) = object.fields.iter().next().expect("one field");
    let cell = super::super::Cell {
        population: population.clone(),
        key: key.to_string(),
        field: field.clone(),
        name: "memo-test".to_owned(),
    };
    let mut changed = cloned;
    changed.set_cell(&cell, None);
    assert!(!state.shares_key_memo(&changed));
    let changed_key = system
        .state_key(
            &changed,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("changed key")
        .0;
    assert_ne!(changed_key, original);
    let mut freshly_changed = initial(&system);
    freshly_changed.set_cell(&cell, None);
    let freshly_computed_key = system
        .state_key(
            &freshly_changed,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("freshly computed key for the changed state")
        .0;
    assert_eq!(changed_key, freshly_computed_key);
    assert_eq!(
        system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .expect("original key")
            .0,
        original
    );
}

#[trace("FR-101-AC-1", "FR-101-AC-2")]
#[test]
fn transition_memo_reuses_shared_canonical_results() {
    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let first = system.successors(&state).expect("expands");
    let (transition, _) = first.successors.first().expect("the model has a successor");
    let key = system
        .shared_transition_key(transition)
        .expect("transition key");
    let repeated_key = system
        .shared_transition_key(transition)
        .expect("transition key hit");
    assert!(std::sync::Arc::ptr_eq(&key, &repeated_key));
    assert_eq!(
        &*key,
        filament_canonical::to_vec(
            transition,
            filament_canonical::Limits::new(super::super::identity_limits().input_bytes)
        )
        .expect("reference encoding")
    );
}

#[trace("FR-101-AC-4", "FR-120-AC-35")]
#[test]
fn repeated_walk_reaches_the_first_unfunded_candidate() {
    use crate::simulation::model::{sample_model_walk_keyed, ModelWalkSettings};
    use crate::simulation::{StopReason, BOUND_POSITIONS};
    use filament_exact::WorkScope;
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::selection::DefinitionRef;

    let world = World::new(&world::link());
    let mut system = world.system();
    let sampler = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
        .expect("the pinned sampler");
    let draw = |system: &super::ModelSystem<'_>| {
        sample_model_walk_keyed(
            system,
            0,
            ModelWalkSettings {
                position_limit: BOUND_POSITIONS,
                sampler: &sampler,
                seed: 17,
                trace: 23,
                max_steps: 1,
                cancel: None,
            },
            |_, _| false,
        )
        .expect("the model admits a walk")
    };
    let warm = draw(&system);
    assert_eq!(warm.steps.len(), 1);
    let mut limits = system.meter_limits();
    limits.work_units = 0;
    let scope = WorkScope::new(limits);
    system.probability_work = Some(scope.clone());

    let mut cold_system = world.system();
    let cold_scope = WorkScope::new(limits);
    cold_system.probability_work = Some(cold_scope.clone());
    let cold = draw(&cold_system);
    let repeated = draw(&system);
    assert!(repeated.steps.is_empty());
    assert_eq!(repeated.initial, cold.initial);
    assert_eq!(repeated.provenance, cold.provenance);
    assert_eq!(repeated.findings.len(), cold.findings.len());
    assert_eq!(
        repeated.provenance.expect("provenance").stopped,
        StopReason::Stopped(CatalogCode::new(
            "resource_exhausted",
            "insufficient-next-charge"
        ))
    );
    assert_eq!(scope.consumed_work(), 0);
    assert_eq!(cold_scope.consumed_work(), 0);
}

#[trace("FR-101-AC-3", "FR-101-AC-4")]
#[test]
fn a_zero_work_model_walk_repeats_the_same_no_successor_trace() {
    use crate::simulation::model::sample_model_walk;
    use crate::simulation::{StopReason, BOUND_POSITIONS};
    let model = world::Model {
        package: "test/memo-noop",
        object: "Cell",
        population: "cells",
        key: "c0",
        integers: vec![("Bit", 0, 1)],
        fields: vec![("value", "ix://test/memo-noop/Bit".to_owned())],
        operations: Vec::new(),
        body: String::new(),
        initial: serde_json::json!({"value": {"integer": "0"}}),
    };
    let world = World::new(&model);
    let mut system = world.system();
    system.meter.work_units = 0;
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    let draw = || {
        sample_model_walk(&system, 0, BOUND_POSITIONS, &sampler, 17, 23, 8, |_| false)
            .expect("the no-operation subject admits a walk")
    };
    let ordinary = draw();
    assert!(ordinary.steps.is_empty());
    assert_eq!(
        ordinary.provenance.as_ref().expect("provenance").stopped,
        StopReason::NoSuccessors
    );
    for _ in 0..2 {
        let replayed = draw();
        assert_eq!(replayed.initial, ordinary.initial);
        assert_eq!(replayed.steps, ordinary.steps);
        assert_eq!(replayed.provenance, ordinary.provenance);
        assert_eq!(replayed.findings.len(), ordinary.findings.len());
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1_000_000,
                output_bytes: 1_000_000,
            },
        );
        for (actual, expected) in replayed.findings.iter().zip(&ordinary.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert!(crate::simulation::model::model_findings_equal_with_funding(
                &actual.findings,
                &expected.findings,
                &mut owner
            )
            .expect("the finite finding comparison admits"));
        }
    }
}

#[trace("FR-101-AC-1")]
#[test]
fn a_full_transition_memo_recomputes_the_same_identity_without_refusing() {
    let world = World::new(&world::link());
    let ample = world.system();
    let generated = ample.successors(&initial(&ample)).expect("expands");
    let (transition, _) = generated.successors.first().expect("a real transition");
    let mut system = world.system();
    system.meter.result_units = 0;
    let first = system
        .shared_transition_key(transition)
        .expect("uncached identity");
    let repeated = system
        .shared_transition_key(transition)
        .expect("another uncached identity");
    assert_eq!(first, repeated);
    assert!(
        !std::sync::Arc::ptr_eq(&first, &repeated),
        "a full memo declines retention"
    );
    assert_eq!(
        &*first,
        filament_canonical::to_vec(
            transition,
            filament_canonical::Limits::new(super::super::identity_limits().input_bytes)
        )
        .expect("reference identity")
    );
    assert!(system
        .transition_keys
        .lock()
        .expect("cache lock")
        .entries
        .is_empty());
}

#[cfg(feature = "test-support")]
#[trace("FR-101-AC-2", "FR-259-AC-6", "FR-259-AC-7")]
#[test]
fn each_generated_successor_is_encoded_once_across_key_consumers() {
    let world = World::new(&world::link());
    let system = world.system();
    let start = initial(&system);
    system.canonical_state_key(&start).expect("initial key");
    let before = system.canonical_encode_count();
    let generated = system.successors(&start).expect("expands").successors;
    assert!(!generated.is_empty());
    for (_, state) in &generated {
        let (bytes, key) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("state key");
        assert_eq!(
            key,
            system.canonical_state_key(state).expect("canonical key")
        );
        assert_eq!(
            bytes,
            system
                .state_key(
                    &state.clone(),
                    filament_semantic_value::identity_limits::IdentityLimits::default()
                )
                .expect("clone key")
                .0
        );
        assert_eq!(
            bytes,
            filament_canonical::to_vec(
                &system.key(state),
                filament_canonical::Limits::new(super::super::identity_limits().input_bytes)
            )
            .expect("reference key")
        );
        use filament_semantic_value::identity_limits::IdentityLimits;
        let exact = u64::try_from(bytes.len()).expect("complete key length");
        let shared = system
            .canonical_state_key_ref_with_identity(state, IdentityLimits { input_bytes: exact })
            .expect("exact allowance");
        let pointer = shared.as_bytes().as_ptr();
        let warm_count = system.canonical_encode_count();
        for allowance in [exact, u64::MAX, IdentityLimits::default().input_bytes] {
            let key = system
                .canonical_state_key_ref_with_identity(
                    state,
                    IdentityLimits {
                        input_bytes: allowance,
                    },
                )
                .expect("fitting cached key");
            assert_eq!(key.as_bytes(), bytes);
            assert_eq!(
                key.as_bytes().as_ptr(),
                pointer,
                "fitting memo reads share bytes"
            );
        }
        assert_eq!(system.canonical_encode_count(), warm_count);
        let cold = super::super::ModelSimState::restored(state.state().clone());
        for allowance in [exact - 1, 0] {
            let limit = IdentityLimits {
                input_bytes: allowance,
            };
            let before_refusal = system.canonical_encode_count();
            let warm_refusal = system
                .state_key(state, limit)
                .expect_err("warm allowance enforced");
            let cold_refusal = system
                .state_key(&cold, limit)
                .expect_err("cold allowance enforced");
            assert_eq!(warm_refusal, cold_refusal, "the same first denied write");
            assert_eq!(system.canonical_encode_count(), before_refusal + 2);
        }
        assert_eq!(
            system
                .state_key(&cold, IdentityLimits { input_bytes: exact })
                .expect("denials never poison the memo")
                .0,
            bytes
        );
    }
    let custom_limit_attempts = u64::try_from(generated.len()).unwrap() * 5;
    let encodes = system.canonical_encode_count() - before - custom_limit_attempts;
    println!(
        "generated_successors={} raw_state_encodes={encodes}",
        generated.len()
    );
    assert!(
        encodes > 0 && encodes <= u64::try_from(generated.len()).unwrap(),
        "every successor's default identity is encoded at most once, independent of consumers and clones"
    );
    let system = world.system();
    let start = initial(&system);
    system.canonical_state_key(&start).expect("initial key");
    let before = system.canonical_encode_count();
    let crate::simulation::order::Expanded::Successors { successors, .. } =
        crate::simulation::order::expand(
            &system,
            &start,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .expect("canonical expansion")
    else {
        panic!("the expansion is not stopped");
    };
    assert!(!successors.is_empty());
    let after_ordering = system.canonical_encode_count();
    for successor in &successors {
        assert_eq!(
            successor.key,
            system
                .canonical_state_key(&successor.state)
                .expect("the generic explorer populated the model key memo")
        );
    }
    let encodes = system.canonical_encode_count() - before;
    assert_eq!(
        system.canonical_encode_count(),
        after_ordering,
        "canonical ordering seeds the key memo used by later consumers"
    );
    println!(
        "ordered_generated_successors={} raw_state_encodes={encodes}",
        successors.len()
    );
    assert!(encodes > 0 && encodes <= u64::try_from(successors.len()).unwrap());
}

/// FR-185-AC-7 (TC-620 step 7): `Service`, with `d` typed `Millis = Int[1,
/// 12]`, checks at S3 with its record intact; S4 writes its random
/// parameters, workload and reward, and the strict reader admits them.
#[trace("TC-2062", "FR-185-AC-7")]
#[test]
fn service_checks_and_emits_its_records_and_rebuilds_its_random_parameters() {
    let world = World::new(&world::service(""));
    let model = world.package.checked().probabilistic_model();
    assert_eq!(model.random_parameters().len(), 2);
    assert_eq!(model.rewards().len(), 1);
    assert_eq!(model.workloads().len(), 1);
    with_bare(&world, |bare| {
        let read = bare
            .probabilistic()
            .expect("the admitted records read back");
        assert_eq!(read.random_parameters.len(), 2);
        assert_eq!(read.rewards.len(), 1);
        assert_eq!(read.rewards[0].name, "duration");
        assert_eq!(read.workloads.len(), 1);
        assert_eq!(read.workloads[0].name, "Steady");
        assert_eq!(read.workloads[0].weights.len(), 3);
    });
    let evaluator_model = world.package.checked().probabilistic_model();
    through_the_wire(&world, |input| {
        for expected in evaluator_model.random_parameters() {
            let found = input
                .probabilistic
                .random_parameter(expected.operation().key(), expected.parameter())
                .expect("the checked random parameter is rebuilt");
            assert_eq!(
                found.operation().declaring(),
                expected.operation().declaring()
            );
            assert_eq!(found.position(), expected.position());
            assert_eq!(found.value_type(), expected.value_type());
            assert_eq!(found.support(), expected.support());
        }
    });
}

/// The [`NotMarkov`] of a `weighted_steps` result that is not steppable.
fn not_markov_of(result: Result<Vec<WeightedStep>, Unsteppable>, why: &str) -> NotMarkov {
    match result {
        Err(Unsteppable::NotMarkov(not_markov)) => *not_markov,
        other => panic!("NotMarkov ({why}): {other:?}"),
    }
}

/// FR-187 Behavior: an enabled scheduled identity with no post-state for
/// any draw makes `weighted_steps` return `NotMarkov` with 0 post-states
/// for the first draw (`x = false`), not the stutter step of a terminal
/// state; `actions` leaves the identity out.
#[trace("TC-622")]
#[test]
fn an_identity_with_no_post_state_for_any_draw_is_not_markov() {
    let world = World::new(&world::gate("", "self.up = x and self.up = (not x)", ""));
    let system = world.system();
    let start = initial(&system);
    let state_key = system.canonical_state_key(&start).expect("a key");
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Unit"))
            .expect("the state expands"),
        "no post-state for any draw",
    );
    assert_eq!(not_markov.state, state_key);
    assert_eq!(
        not_markov.transition.operation,
        operation_text(&system, "step")
    );
    assert!(super::same_values(
        &not_markov.random,
        &[Value::Boolean(false)]
    ));
    assert_eq!(not_markov.post_states, 0);
    assert!(system
        .actions(&start)
        .expect("expands")
        .expect("decided")
        .is_empty());
}

/// A zero-successor refusal adds no two-key example reservation.
///
/// The storage ceiling is computed from the refusal's parts rather than
/// pasted: the enabled-action expansion `E` (the zero-successor draw is
/// enumerated but keys no successor), the refused state's key `K`, and the
/// retained `NotMarkov` box. A two-key example reservation would need
/// `2 * size_of::<StateKey>()` bytes beyond `E + K + size_of::<NotMarkov>()`.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn zero_successor_not_markov_does_not_reserve_example_storage() {
    use super::super::{ModelKeyBudget, ModelKeyError, ModelKeyExpansionError};
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};
    use filament_semantic_value::identity_limits::IdentityLimits;

    struct TightBudget {
        storage_used: usize,
        storage_limit: usize,
    }
    impl TightBudget {
        fn unlimited() -> Self {
            Self {
                storage_used: 0,
                storage_limit: usize::MAX,
            }
        }
    }
    impl Reservation for TightBudget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let used = self
                .storage_used
                .checked_add(bytes)
                .ok_or(ReservationDenied)?;
            if used > self.storage_limit {
                return Err(ReservationDenied);
            }
            self.storage_used = used;
            Ok(())
        }
    }
    impl IntegerDecimalBudget for TightBudget {
        fn work(&mut self, _: u64) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl ModelKeyBudget for TightBudget {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }

    let world = World::new(&world::gate("", "self.up = x and self.up = (not x)", ""));
    let system = world.system();
    let start = initial(&system);

    let mut expansion = TightBudget::unlimited();
    let actions = system
        .actions_with_budget(
            &start,
            IdentityLimits::default(),
            &mut expansion,
            &Cancel::new(),
        )
        .expect("the state expands")
        .expect("decided");
    assert!(actions.is_empty(), "the only draw has no post-state");
    let mut key = TightBudget::unlimited();
    system
        .state_key_bytes_with_budget(&start, IdentityLimits::default(), &mut key, &Cancel::new())
        .expect("the refused state's key");
    let ceiling = expansion.storage_used + key.storage_used + size_of::<NotMarkov>();

    let run = |storage_limit| {
        let mut budget = TightBudget {
            storage_used: 0,
            storage_limit,
        };
        let result = system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            IdentityLimits::default(),
            &mut budget,
            &Cancel::new(),
        );
        (result, budget.storage_used)
    };

    let (result, used) = run(ceiling);
    let not_markov = not_markov_of(
        result.expect("the zero-successor refusal fits without example storage"),
        "zero successors",
    );
    assert_eq!(not_markov.post_states, 0);
    assert!(not_markov.post_state_examples.is_empty());
    assert_eq!(used, ceiling, "no storage beyond E + K + NotMarkov");
    assert!(ceiling - used < 2 * size_of::<crate::simulation::StateKey>());

    // Adverse: one byte less denies the refusal's own retained storage.
    let (result, _) = run(ceiling - 1);
    assert!(
        matches!(
            result,
            Err(ModelKeyExpansionError::Key(ModelKeyError::Denied))
        ),
        "{result:?}"
    );
}

/// FR-187 Behavior: the stutter step of a terminal state carries every
/// reward of the model at 0, here `cost` on a state where `step` is not
/// enabled.
#[trace("TC-622")]
#[test]
fn the_stutter_step_carries_every_reward_at_zero() {
    let world = World::new(&world::gate(
        "self.up",
        "self.up = x",
        "reward cost on Gate::step = 1;\n",
    ));
    let system = world.system();
    let start = initial(&system);
    let [stutter] = <[_; 1]>::try_from(steps(&system, &start, &world, "Unit")).expect("one");
    assert_eq!(stutter.transition, TransitionId::Stutter);
    assert_eq!(stutter.probability, ratio(1, 1));
    let [(name, value)] = &stutter.rewards[..] else {
        panic!("one reward: {:?}", stutter.rewards);
    };
    assert_eq!(name.as_str(), "cost");
    assert_eq!(integer_of(value), 0);
}

/// FR-187-AC-5 (TC-2064): zero-weight operations are omitted when positive
/// alternatives are enabled, a zero-weight operation chosen alone has total
/// probability 1, and an all-zero workload behaves like equal weights.
/// Over `Link` under `Lean` (`send_b` at 0), the initial state's steps are
/// `send_a`'s alone, with draw probabilities `9/10` and `1/10`. Over `Service`
/// under `Lean`, `reset` has weight 0 and is enabled only on its own; its
/// steps sum to 1. Under `Zero`, every state gives the steps it gives under
/// `Steady`.
#[trace("TC-2064", "FR-187-AC-5")]
#[trace("FSpec-TC-1561", "FSpec-FR-406-AC-7")]
#[test]
fn zero_weight_workloads_follow_enabled_operation_weights() {
    let mut link = world::link();
    link.body
        .push_str("workload Lean on M { weight Msg::send_a = 1; weight Msg::send_b = 0; }\n");
    let world = World::new(&link);
    let system = world.system();
    let start = initial(&system);
    let lean = steps(&system, &start, &world, "Lean");
    assert_eq!(sum(&lean), ratio(1, 1));
    let send_a = operation_text(&system, "send_a");
    let mut probabilities: Vec<Rational> = lean
        .iter()
        .map(|step| {
            let TransitionId::Operation(transition) = &step.transition else {
                panic!("an operation step");
            };
            assert_eq!(transition.operation(), send_a.as_str(), "only send_a");
            step.probability.clone()
        })
        .collect();
    probabilities.sort();
    assert_eq!(probabilities, [ratio(1, 10), ratio(9, 10)]);

    let world = World::new(&world::service(
        "workload Lean on M { weight Server::request = 1; weight Server::attempt = 1; \
         weight Server::reset = 0; }\n",
    ));
    let system = world.system();
    let reset = operation_text(&system, "reset");
    let mut queue = VecDeque::from([initial(&system)]);
    let mut seen = BTreeSet::new();
    let mut reset_enabled_alone = false;
    while let Some(state) = queue.pop_front() {
        if !seen.insert(format!("{state:?}")) {
            continue;
        }
        let actions = system.actions(&state).expect("expands").expect("decided");
        let reset_enabled = actions
            .iter()
            .any(|action| action.identity.operation == reset);
        let other_enabled = actions
            .iter()
            .any(|action| action.identity.operation != reset);
        let lean = steps(&system, &state, &world, "Lean");
        assert_eq!(sum(&lean), ratio(1, 1), "{state:?}");
        if reset_enabled && other_enabled {
            assert!(
                lean.iter().all(|step| !matches!(
                    &step.transition,
                    TransitionId::Operation(transition)
                        if transition.operation() == reset
                )),
                "zero-weight reset is omitted while another operation is enabled"
            );
        }
        if reset_enabled && !other_enabled {
            reset_enabled_alone = true;
            let reset_steps: Vec<_> = lean
                .iter()
                .filter(|step| {
                    matches!(
                        &step.transition,
                        TransitionId::Operation(transition)
                            if transition.operation() == reset
                    )
                })
                .collect();
            assert!(
                !reset_steps.is_empty(),
                "reset is stepped when enabled alone"
            );
            assert_eq!(
                reset_steps
                    .iter()
                    .fold(ratio(0, 1), |total, step| total.add(&step.probability)),
                ratio(1, 1)
            );
        }
        queue.extend(lean.into_iter().map(|step| step.post));
    }
    assert!(reset_enabled_alone, "Service reaches its reset-only state");

    let world = World::new(&world::service(
        "workload Zero on M { weight Server::request = 0; weight Server::attempt = 0; \
         weight Server::reset = 0; }\n",
    ));
    let system = world.system();
    let mut queue = VecDeque::from([initial(&system)]);
    let mut seen = BTreeSet::new();
    while let Some(state) = queue.pop_front() {
        if !seen.insert(format!("{state:?}")) {
            continue;
        }
        let zero = steps(&system, &state, &world, "Zero");
        let steady = steps(&system, &state, &world, "Steady");
        let view = |steps: &[WeightedStep]| -> Vec<(String, Rational)> {
            steps
                .iter()
                .map(|step| (format!("{:?}", step.post), step.probability.clone()))
                .collect()
        };
        assert_eq!(view(&zero), view(&steady), "{state:?}");
        queue.extend(steady.into_iter().map(|step| step.post));
    }
}

/// FR-740-AC-2 (TC-2062), FSpec FR-640-AC-1 and AC-5 (TC-1563): S4 emits
/// `Service` with two `random_parameter` nodes, one `reward` node and one
/// `workload` node, and the step probabilities FR-187-AC-1 states hold for
/// the model that package carries.
#[trace("TC-2062", "FR-740-AC-2")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-5")]
#[test]
fn service_is_emitted_and_its_steps_hold_for_the_emitted_model() {
    let world = World::new(&world::service(""));
    let emission = fsl_package::emit(&world.package, &fsl_package::EmitRequest::fixture())
        .unwrap_or_else(|refusal| panic!("S4 emits Service: {refusal:?}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("JSON bytes");
    let count = |form: &str| {
        wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .filter(|node| node["node_tag"] == "probabilistic" && node["semantic_form"] == form)
            .count()
    };
    assert_eq!(count("random_parameter"), 2);
    assert_eq!(count("reward"), 1);
    assert_eq!(count("workload"), 1);

    let system = world.system();
    let idle = initial(&system);
    let [request] = <[_; 1]>::try_from(steps(&system, &idle, &world, "Steady")).expect("one step");
    let busy = steps(&system, &request.post, &world, "Steady");
    assert_eq!(busy.len(), 6);
    assert_eq!(sum(&busy), ratio(1, 1));
}

/// `Service` without its reward, and without the Boolean `ok` random
/// parameter when `boolean` is false.
fn service_without_reward(boolean: bool) -> crate::simulation::sampled::world::Model {
    let mut model = world::service("");
    model.body = model
        .body
        .replace("reward duration on Server::attempt = d;\n", "");
    if !boolean {
        model.body = model
            .body
            .replace("random Server::attempt(ok) ~ { true: 98, false: 2 };\n", "");
    }
    model
}

/// FR-740-AC-1 (TC-2062), FSpec FR-640-AC-1: `Service` without its Boolean
/// parameter emits its `duration` reward, typed `Millis = Int[1, 12]`, as a
/// `reward` node beside the `d` random parameter and the `Steady` workload.
#[trace("TC-2062", "FR-740-AC-1")]
#[trace("FSpec-TC-1563", "FSpec-FR-640-AC-1")]
#[test]
fn service_reward_is_emitted_beside_its_random_parameter_and_workload() {
    let mut model = world::service("");
    model.body = model
        .body
        .replace("random Server::attempt(ok) ~ { true: 98, false: 2 };\n", "");
    let world = World::new(&model);
    let emission = fsl_package::emit(&world.package, &fsl_package::EmitRequest::fixture())
        .unwrap_or_else(|refusal| panic!("S4 emits the reward: {refusal:?}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("JSON bytes");
    let rewards: Vec<&serde_json::Value> = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["node_tag"] == "probabilistic" && node["semantic_form"] == "reward")
        .collect();
    let [reward] = &rewards[..] else {
        panic!("one reward node: {rewards:?}");
    };
    let member = |term: &serde_json::Value, name: &str| -> serde_json::Value {
        term["members"]
            .as_array()
            .and_then(|members| members.iter().find(|member| member["name"] == name))
            .map(|member| member["value"].clone())
            .unwrap_or_else(|| panic!("binding `{name}` in {term}"))
    };
    assert_eq!(member(&reward["body"], "name")["value"], "duration");
    let node_of = |id: &serde_json::Value| -> serde_json::Value {
        wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .find(|node| &node["node_id"] == id)
            .cloned()
            .unwrap_or_else(|| panic!("a node with id {id}"))
    };
    let function = node_of(&member(&reward["body"], "expression")["target"]);
    let returned = node_of(&member(&function["body"], "body")["target"]);
    assert_eq!(
        member(&returned["body"], "name")["value"],
        "d",
        "the function returns its parameter `d`"
    );
    fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        world.packages(),
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the reader admits the package with its reward");
}

/// FR-740-AC-1 (TC-2062): `Service` without its reward and its Boolean
/// parameter emits the `Millis`-typed random parameter `d` and the `Steady`
/// workload node.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn service_random_parameter_and_workload_are_emitted() {
    let world = World::new(&service_without_reward(false));
    let emission = fsl_package::emit(&world.package, &fsl_package::EmitRequest::fixture())
        .unwrap_or_else(|refusal| panic!("S4 emits the random parameter: {refusal:?}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("JSON bytes");
    let count = |form: &str| {
        wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("nodes")
            .iter()
            .filter(|node| node["node_tag"] == "probabilistic" && node["semantic_form"] == form)
            .count()
    };
    assert_eq!((count("random_parameter"), count("workload")), (1, 1));
}

/// FR-185-AC-7 (TC-2062): the Boolean random parameter `ok` of `Service`
/// emits and reads back with its Boolean support and exact weights.
#[trace("TC-2062", "FR-185-AC-7")]
#[test]
fn service_emits_and_reads_back_its_boolean_random_parameter() {
    let world = World::new(&service_without_reward(true));
    with_bare(&world, |bare| {
        let read = bare
            .probabilistic()
            .expect("the admitted records read back");
        let random = read
            .random_parameters
            .iter()
            .find(|random| random.parameter == "ok")
            .expect("the Boolean random parameter is retained");
        assert_eq!(random.operation, "attempt");
        assert_eq!(
            random.support,
            [
                fsl_semantics::check::PackageSupport {
                    value: fsl_semantics::check::PackageLiteral::Boolean(true),
                    weight: Rational::from_integer(Integer::from(98_i64)),
                },
                fsl_semantics::check::PackageSupport {
                    value: fsl_semantics::check::PackageLiteral::Boolean(false),
                    weight: Rational::from_integer(Integer::from(2_i64)),
                },
            ]
        );
    });
}

/// FSL FR-740 (TC-2062): the package route's input over the emitted
/// `Service` package carries the random parameters and the workload its nodes
/// hold, rebuilt as S3 recorded them: the same operations, positions, types,
/// support values, weights and probabilities.
#[trace("TC-2062", "FR-740-AC-1")]
#[test]
fn the_package_route_rebuilds_the_probabilistic_model_of_the_emitted_package() {
    // The package route reads no state frame yet, so the unit holds only the
    // probabilistic declarations.
    let mut model = world::service("");
    model.body = "random Server::attempt(d) ~ { 1: 90, 3: 7, 12: 3 };\n\
                  workload Steady on M { weight Server::request = 1; \
                  weight Server::attempt = 1; weight Server::reset = 1; }\n"
        .to_owned();
    let world = World::new(&model);
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        world.packages(),
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the package emits and its bytes are admitted");
    let admitted = read.admitted();
    let mut rows_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let rows = fsl_package::identity_rows(read.emission(), admitted, &mut rows_budget)
        .expect("the identity rows join the package");
    let mut join_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: None,
            },
            &mut join_budget,
        )
        .expect("the bytes view admits its supply");
    let input = crate::simulation::model::PackageModelInput::of(
        &bare,
        world.packages(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    )
    .unwrap_or_else(|pending| panic!("the package route builds its input: {pending}"));
    let rebuilt = input.input().probabilistic;
    let evaluator_model = world.package.checked().probabilistic_model();
    assert_eq!(rebuilt.random_parameters().len(), 1);
    for expected in evaluator_model.random_parameters() {
        let found = rebuilt
            .random_parameter(expected.operation().key(), expected.parameter())
            .expect("the random parameter is rebuilt");
        assert_eq!(
            found.operation().declaring(),
            expected.operation().declaring()
        );
        assert_eq!(found.operation().name(), expected.operation().name());
        assert_eq!(found.position(), expected.position());
        assert_eq!(found.value_type(), expected.value_type());
        assert_eq!(found.support(), expected.support());
    }
    let steady = rebuilt.workload("Steady").expect("the workload is rebuilt");
    let expected = evaluator_model
        .workload("Steady")
        .expect("the evaluator workload");
    let mut package_operations: Vec<_> = steady
        .operations()
        .iter()
        .map(|(operation, weight)| {
            (
                operation.key().clone(),
                operation.declaring(),
                operation.name().to_owned(),
                weight.clone(),
            )
        })
        .collect();
    let mut source_operations: Vec<_> = expected
        .operations()
        .iter()
        .map(|(operation, weight)| {
            (
                operation.key().clone(),
                operation.declaring(),
                operation.name().to_owned(),
                weight.clone(),
            )
        })
        .collect();
    package_operations.sort_by(|left, right| left.0.cmp(&right.0));
    source_operations.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(package_operations, source_operations);
    assert!(steady
        .operations()
        .iter()
        .all(|(operation, _weight)| operation.model() == "test/service"));
    assert!(expected
        .operations()
        .iter()
        .all(|(operation, _weight)| operation.model() == "M"));
}

/// `use_bare` over `world`'s package emitted and read back from the wire
/// bytes.
fn with_bare<T>(world: &World, use_bare: impl FnOnce(&fsl_package::BarePackage<'_>) -> T) -> T {
    with_bare_witnesses(world, EqualitySupply::Absent, use_bare)
}

enum EqualitySupply {
    Absent,
    Emitted,
}

fn with_bare_witnesses<T>(
    world: &World,
    equality_supply: EqualitySupply,
    use_bare: impl FnOnce(&fsl_package::BarePackage<'_>) -> T,
) -> T {
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new("fixture").expect("a library name"),
        world.packages(),
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the package emits and its bytes are admitted");
    let admitted = read.admitted();
    let mut rows_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let rows = fsl_package::identity_rows(read.emission(), admitted, &mut rows_budget)
        .expect("the identity rows join the package");
    let equality = matches!(equality_supply, EqualitySupply::Emitted).then(|| {
        let mut equality_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
        fsl_package::equality_witness(read.emission(), admitted, &mut equality_budget)
            .expect("the emitted equality witness joins the package")
    });
    let mut join_budget = fsl_package::V2ReadLimits::fixture().native_join_budget();
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: equality.as_ref(),
            },
            &mut join_budget,
        )
        .expect("the bytes view admits its supply");
    use_bare(&bare)
}

/// `use_input` over the package route's input for `world`'s package: emitted,
/// read back from the wire bytes, and rebuilt from the nodes.
fn through_the_wire<T>(
    world: &World,
    use_input: impl FnOnce(crate::simulation::model::ModelCheckInput<'_>) -> T,
) -> T {
    with_bare(world, |bare| {
        let input = crate::simulation::model::PackageModelInput::of(
            bare,
            world.packages(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        )
        .unwrap_or_else(|pending| panic!("the package route builds its input: {pending}"));
        use_input(input.input())
    })
}

/// Admission of `world`'s model through the package route.
fn wire_admission(world: &World) -> Result<(), AdmissionFailure> {
    through_the_wire(world, |input| {
        world.admit_input(input, 1_000_000).map(|_| ())
    })
}

/// The refusal record of `result`, which must be a refused admission.
fn refusal(
    result: Result<(), AdmissionFailure>,
) -> ((String, String), std::collections::BTreeMap<String, String>) {
    let Err(AdmissionFailure::Refused(record)) = result else {
        panic!("admission refuses");
    };
    (
        (
            record.catalog.code().to_owned(),
            record.catalog.cause().to_owned(),
        ),
        record
            .fields
            .iter()
            .map(|(name, value)| ((*name).to_owned(), value.clone()))
            .collect(),
    )
}

/// FR-187-AC-4 (TC-622 step 4): the package route reads a negative reward
/// from the wire, so a package whose `reward` node computes `n - 3` over
/// `n: Int[0, 5]` refuses admission
/// `invalid_probabilistic_model`/`negative-reward`, naming the operation, the
/// reward and `n = 0`, as the source route does.
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn a_negative_reward_read_from_the_wire_refuses_admission() {
    let model = world::refund();
    let world = World::with_s3_reward_signs_unchecked(&model);
    let (cause, fields) = refusal(wire_admission(&world));
    assert_eq!(
        cause,
        (
            Code::InvalidProbabilisticModel.as_str().to_owned(),
            "negative-reward".to_owned()
        )
    );
    assert_eq!(fields.get("reward").map(String::as_str), Some("refund"));
    assert_eq!(fields.get("operation"), Some(&model.ident("Account/pay")));
    assert_eq!(fields.get("arguments").map(String::as_str), Some("n = 0"));
}

/// FR-187-AC-5 (TC-2064): a package S3 never checked (`gap = m - n` over
/// `n: Int[0, 5]`, `m: Int[0, 2]`), read from the wire, is refused at
/// admission `invalid_probabilistic_model`/`negative-reward` at the first
/// vector in canonical order (the first parameter most significant) that is
/// negative, past the vectors that are not, naming the operation, the reward
/// and both arguments.
#[trace("TC-2064", "FR-187-AC-5")]
#[test]
fn a_hand_built_wire_package_with_a_negative_reward_is_refused_naming_its_arguments() {
    let mut model = world::scored();
    model.body = "reward gap on Account::pay = m - n;\n\
                  workload Unit on M { weight Account::pay = 1; }\n"
        .to_owned();
    let world = World::with_s3_reward_signs_unchecked(&model);
    let (cause, fields) = refusal(wire_admission(&world));
    assert_eq!(
        cause,
        (
            Code::InvalidProbabilisticModel.as_str().to_owned(),
            "negative-reward".to_owned()
        )
    );
    assert_eq!(fields.get("reward").map(String::as_str), Some("gap"));
    assert_eq!(fields.get("operation"), Some(&model.ident("Account/pay")));
    assert_eq!(
        fields.get("arguments").map(String::as_str),
        Some("n = 1, m = 0")
    );
}

/// FR-187-AC-4: with several negative rewards the package route names the
/// same first reward as the source route, whatever order they are written in:
/// rewards are checked by operation, then name.
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn both_routes_refuse_the_same_first_of_several_negative_rewards() {
    let mut model = world::refund();
    model.body = "reward zeta on Account::pay = n - 3;\n\
                  reward alpha on Account::pay = n - 4;\n\
                  workload Unit on M { weight Account::pay = 1; }\n"
        .to_owned();
    let world = World::with_s3_reward_signs_unchecked(&model);
    let source = refusal(world.admit().map(|_| ()));
    let wire = refusal(wire_admission(&world));
    assert_eq!(source, wire);
    assert_eq!(wire.1.get("reward").map(String::as_str), Some("alpha"));
}

/// FR-187-AC-4: the order across operations is by operation key before
/// reward name, on both routes: the reward on `cash` is named before the one
/// on `pay`, though `pay`'s is written first and sorts first by name.
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn both_routes_order_negative_rewards_by_operation_before_name() {
    let mut model = world::refund();
    let amount = model.ident("Amount");
    model.operations.push(world::Operation {
        name: "cash",
        parameters: vec![("n", amount)],
        modifies: vec![],
    });
    model.body = "reward alpha on Account::pay = n - 3;\n\
                  reward zeta on Account::cash = n - 4;\n\
                  workload Unit on M { weight Account::pay = 1; weight Account::cash = 1; }\n"
        .to_owned();
    let world = World::with_s3_reward_signs_unchecked(&model);
    let source = refusal(world.admit().map(|_| ()));
    let wire = refusal(wire_admission(&world));
    assert_eq!(source, wire);
    assert_eq!(wire.1.get("reward").map(String::as_str), Some("zeta"));
    assert_eq!(wire.1.get("operation"), Some(&model.ident("Account/cash")));
}

/// A reward whose function key points at a type node does not project: the
/// package route returns the typed selection failure for the absent function.
#[test]
fn a_reward_whose_function_is_missing_does_not_project() {
    let world = World::with_s3_reward_signs_unchecked(&world::scored());
    with_bare(&world, |bare| {
        let package_rewards = bare
            .probabilistic()
            .expect("the package reward nodes are readable");
        let package_reward = package_rewards
            .rewards
            .first()
            .expect("the package retains the reward");
        let source_reward = world
            .package
            .checked()
            .probabilistic_model()
            .rewards()
            .first()
            .expect("the source graph retains the reward");
        let reward = filament_checked::construct::checked_read_reward(
            0,
            package_reward.name.clone(),
            source_reward.operation().clone(),
            source_reward.parameters().to_vec(),
            package_reward.value_type.clone(),
            package_reward.value_type.clone(),
        );
        assert!(matches!(
            crate::value::ProjectedReward::of(bare, &reward),
            Err(fsl_package::BareSelectionFailure::Slot(
                fsl_package::SlotSelectionFailure::MissingNode(_)
            ))
        ));
    });
}

/// The steps of the `scored` model's one state under `Unit`, as (non-random
/// arguments, reward) pairs, in ascending order, read through `system`.
fn scored_steps(system: &super::ModelSystem<'_>, world: &World) -> Vec<(Vec<i64>, i64)> {
    let start = initial(system);
    let steps = system
        .weighted_steps(&start, world.workload("Unit"))
        .expect("expands")
        .expect("decided");
    let mut seen: Vec<(Vec<i64>, i64)> = steps
        .iter()
        .map(|step| {
            let identity = step.identity.as_ref().expect("an operation step");
            let [(name, reward)] = &step.rewards[..] else {
                panic!("one reward: {:?}", step.rewards);
            };
            assert_eq!(name.as_str(), "score");
            (
                identity.arguments.iter().map(integer_of).collect(),
                integer_of(reward),
            )
        })
        .collect();
    seen.sort();
    seen
}

/// FR-187: the rewards of the steps the package route gives a positive
/// two-parameter reward are the ones the source route gives, and each is
/// `10 * n + m` of the step's own arguments.
#[trace("TC-622", "FR-187-AC-4")]
#[test]
fn the_package_route_gives_the_rewards_of_a_two_parameter_reward_as_the_source_route_does() {
    let world = World::new(&world::scored());
    let source = scored_steps(&world.system(), &world);
    assert_eq!(source.len(), 18);
    for (arguments, reward) in &source {
        let [n, m] = arguments[..] else {
            panic!("two arguments: {arguments:?}");
        };
        assert_eq!(*reward, 10 * n + m);
    }
    let wire = through_the_wire(&world, |input| {
        scored_steps(
            &world
                .admit_input(input, 1_000_000)
                .expect("the wire system admits"),
            &world,
        )
    });
    assert_eq!(source, wire);
}

/// FSpec FR-406-AC-6 (TC-351): under a workload that gives `send_b` weight
/// 0, every step of positive probability from every reachable state of
/// `Link` is one of FR-120's successors, so every behaviour of positive
/// probability is a behaviour of the model.
#[trace("FSpec-TC-351", "FSpec-FR-406-AC-6")]
#[test]
fn a_weight_zero_workload_keeps_every_step_inside_the_state_graph() {
    let mut link = world::link();
    link.body
        .push_str("workload Lean on M { weight Msg::send_a = 1; weight Msg::send_b = 0; }\n");
    let world = World::new(&link);
    let system = world.system();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([initial(&system)]);
    while let Some(state) = queue.pop_front() {
        let (key, _) = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("a key");
        if !seen.insert(key) {
            continue;
        }
        let successors: BTreeSet<(Vec<u8>, Vec<u8>)> = system
            .successors(&state)
            .expect("expands")
            .successors
            .iter()
            .map(|(transition, post)| {
                (
                    system.transition_key(transition).expect("bytes"),
                    system
                        .state_key(
                            post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .expect("key")
                        .0,
                )
            })
            .collect();
        let weighted = steps(&system, &state, &world, "Lean");
        assert_eq!(sum(&weighted), ratio(1, 1));
        for step in &weighted {
            if let TransitionId::Operation(transition) = &step.transition {
                let edge = (
                    system.transition_key(transition).expect("bytes"),
                    system
                        .state_key(
                            &step.post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .expect("key")
                        .0,
                );
                assert!(successors.contains(&edge), "{state:?}");
            }
        }
        queue.extend(weighted.into_iter().map(|step| step.post));
    }
}

#[trace("TC-3152", "FR-1043-AC-9")]
#[test]
fn restored_model_keys_preserve_successors_and_refuse_initial_provenance() {
    use super::super::{ModelKeyBudget, ModelRestoreBudget, ModelStateProvenance};
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};
    struct Budget {
        meter: filament_exact::Meter,
        used: usize,
    }
    impl Reservation for Budget {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let actual = self.used.checked_add(bytes).ok_or(ReservationDenied)?;
            if actual > 4_000_000 {
                return Err(ReservationDenied);
            }
            self.used = actual;
            Ok(())
        }
    }
    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.meter
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(Integer::from(units)),
                )
                .map_err(|_| ReservationDenied)
        }
    }
    impl ModelKeyBudget for Budget {
        fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
            self.meter
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphResultRetain)
                        .size(
                            filament_exact::LimitKind::IntegerBits,
                            value.magnitude_bits(),
                        ),
                )
                .map_err(|_| ReservationDenied)
        }
    }
    impl ModelRestoreBudget for Budget {
        fn meter(&mut self) -> &mut filament_exact::Meter {
            &mut self.meter
        }
    }
    let model = world::link();
    let world = World::new(&model);
    let system = world.system();
    let actual = initial(&system);
    let bytes = system
        .state_key(
            &actual,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .unwrap()
        .0;
    let mut budget = Budget {
        meter: filament_exact::Meter::new(system.meter_limits()),
        used: 0,
    };
    let restored = system
        .restore_state_key_with_budget(
            &bytes,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut budget,
            &Cancel::new(),
        )
        .unwrap();
    assert_eq!(
        system
            .state_key(
                &restored,
                filament_semantic_value::identity_limits::IdentityLimits::default()
            )
            .unwrap()
            .0,
        bytes
    );
    assert!(matches!(
        restored.provenance(),
        ModelStateProvenance::RestoredFromKey { effect: None }
    ));
    assert!(restored.anchor().is_none() && restored.reached_by().is_none());
    let refused = restored.required_anchor();
    assert!(
        refused.is_err(),
        "key restoration cannot supply an initial anchor: {refused:?}"
    );
    let sampler_id = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .unwrap();
    let sampler = crate::simulation::sampled::ProbabilisticSampler::new(
        &system,
        world.workload("Even"),
        &sampler_id,
    )
    .unwrap();
    let refused = sampler.position(restored.clone());
    assert!(
        matches!(
            refused,
            Err(crate::simulation::sampled::SampleStop::Expansion(_))
        ),
        "restored context is no sampled initial: {refused:?}"
    );
    let original = system.actions(&actual).unwrap().unwrap();
    let rebuilt = system.actions(&restored).unwrap().unwrap();
    assert_eq!(original.len(), rebuilt.len());
    for (original, rebuilt) in original.iter().zip(&rebuilt) {
        assert_eq!(original.identity, rebuilt.identity);
        assert_eq!(original.draws.len(), rebuilt.draws.len());
        for (original, rebuilt) in original.draws.iter().zip(&rebuilt.draws) {
            assert_eq!(original.probability, rebuilt.probability);
            assert_eq!(original.successors.len(), rebuilt.successors.len());
            for ((transition, post), (restored_transition, restored_post)) in
                original.successors.iter().zip(&rebuilt.successors)
            {
                assert_eq!(transition, restored_transition);
                assert_eq!(
                    system
                        .state_key(
                            post,
                            filament_semantic_value::identity_limits::IdentityLimits::default()
                        )
                        .unwrap()
                        .0,
                    system
                        .state_key(
                            restored_post,
                            filament_semantic_value::identity_limits::IdentityLimits::default()
                        )
                        .unwrap()
                        .0
                );
                assert!(restored_post.anchor().is_none());
                assert!(
                    restored_post.reached_by().is_some(),
                    "the new actual effect remains available"
                );
            }
        }
    }
    let noninitial = original
        .iter()
        .flat_map(|action| &action.draws)
        .flat_map(|draw| &draw.successors)
        .map(|(_, post)| post)
        .find(|post| matches!(field(post, "delivered"), Value::Boolean(false)))
        .expect("a genuine failed send reaches attempts1");
    let next_bytes = system
        .state_key(
            noninitial,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .unwrap()
        .0;
    assert_ne!(next_bytes, bytes);
    assert!(noninitial.anchor().is_some() && noninitial.reached_by().is_some());
    let restored_next = system
        .restore_state_key_with_budget(
            &next_bytes,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut budget,
            &Cancel::new(),
        )
        .unwrap();
    assert!(restored_next.anchor().is_none() && restored_next.reached_by().is_none());
    let next_actions = system.actions(noninitial).unwrap().unwrap();
    let restored_actions = system.actions(&restored_next).unwrap().unwrap();
    assert_eq!(next_actions.len(), restored_actions.len());
    for (actual, restored) in next_actions.iter().zip(&restored_actions) {
        assert_eq!(actual.identity, restored.identity);
        for (actual, restored) in actual.draws.iter().zip(&restored.draws) {
            assert_eq!(actual.probability, restored.probability);
            assert_eq!(
                actual
                    .successors
                    .iter()
                    .map(|(step, post)| (
                        step.clone(),
                        system
                            .state_key(
                                post,
                                filament_semantic_value::identity_limits::IdentityLimits::default()
                            )
                            .unwrap()
                            .0
                    ))
                    .collect::<Vec<_>>(),
                restored
                    .successors
                    .iter()
                    .map(|(step, post)| (
                        step.clone(),
                        system
                            .state_key(
                                post,
                                filament_semantic_value::identity_limits::IdentityLimits::default()
                            )
                            .unwrap()
                            .0
                    ))
                    .collect::<Vec<_>>()
            );
        }
    }
    let mut invalid: serde_json::Value = serde_json::from_slice(&next_bytes).unwrap();
    let rows = invalid["semantic"]["entries"][0]["value"]["entries"][0]["value"]["fields"]
        .as_array_mut()
        .unwrap();
    rows.iter_mut()
        .find(|row| row["name"] == "attempts")
        .unwrap()["value"] = serde_json::json!({"type":"integer","value":"99"});
    let invalid = fsl_foundation::canonical_json::encode(&invalid).unwrap();
    let refused = system.restore_state_key_with_budget(
        &invalid,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &Cancel::new(),
    );
    assert!(
        matches!(refused, Err(super::super::ModelRestoreError::Malformed(_))),
        "typed member range must be checked: {refused:?}"
    );
    let mut exhausted = Budget {
        meter: filament_exact::Meter::new(system.meter_limits()),
        used: 4_000_000,
    };
    let stopped = system.restore_state_key_with_budget(
        &next_bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut exhausted,
        &Cancel::new(),
    );
    assert!(
        matches!(
            stopped,
            Err(super::super::ModelRestoreError::Key(
                super::super::ModelKeyError::Denied
            ))
        ),
        "caller storage denial: {stopped:?}"
    );
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let stopped = system.restore_state_key_with_budget(
        &bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &cancel,
    );
    assert!(
        matches!(
            stopped,
            Err(super::super::ModelRestoreError::Key(
                super::super::ModelKeyError::Cancelled(filament_exact::CancelCause::Deadline)
            ))
        ),
        "{stopped:?}"
    );
}

#[trace("TC-3152", "FR-1043-AC-9")]
#[test]
fn restored_large_declared_field_index_retains_the_nonzero_caller_work_stop() {
    use super::super::{ModelKeyBudget, ModelKeyError, ModelRestoreBudget, ModelRestoreError};
    use filament_exact::{Cancel, IntegerDecimalBudget, Reservation, ReservationDenied};
    struct Budget {
        meter: filament_exact::Meter,
        denied: Option<filament_exact::Incomplete>,
        charges: Vec<u64>,
    }
    impl Reservation for Budget {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl IntegerDecimalBudget for Budget {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.charges.push(units);
            self.meter
                .charge(
                    filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                        .work(Integer::from(units)),
                )
                .map_err(|denied| {
                    self.denied = Some(denied);
                    ReservationDenied
                })
        }
    }
    impl ModelKeyBudget for Budget {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl ModelRestoreBudget for Budget {
        fn meter(&mut self) -> &mut filament_exact::Meter {
            &mut self.meter
        }
    }
    let mut model = world::link();
    for name in [
        "field00", "field01", "field02", "field03", "field04", "field05", "field06", "field07",
        "field08", "field09", "field10", "field11", "field12", "field13", "field14", "field15",
        "field16", "field17", "field18", "field19", "field20", "field21", "field22", "field23",
        "field24", "field25", "field26", "field27", "field28", "field29", "field30", "field31",
        "field32", "field33", "field34", "field35", "field36", "field37", "field38", "field39",
        "field40", "field41", "field42", "field43", "field44", "field45", "field46", "field47",
        "field48", "field49", "field50", "field51", "field52", "field53", "field54", "field55",
        "field56", "field57", "field58", "field59", "field60", "field61", "field62", "field63",
    ] {
        model.fields.push((name, world::BOOLEAN.to_owned()));
        model
            .initial
            .as_object_mut()
            .unwrap()
            .insert(name.to_owned(), serde_json::json!({"boolean": false}));
    }
    let world = World::new(&model);
    let system = world.system();
    let bytes = system
        .state_key(
            &initial(&system),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .unwrap()
        .0;
    let field_count = system
        .fields
        .values()
        .map(|fields| fields.len())
        .sum::<usize>();
    assert_eq!(field_count, 66);
    let mut limits = system.meter_limits();
    limits.work_units = u64::try_from(bytes.len() + field_count / 2).unwrap();
    let mut budget = Budget {
        meter: filament_exact::Meter::new(limits),
        denied: None,
        charges: Vec::new(),
    };
    let stopped = system.restore_state_key_with_budget(
        &bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut budget,
        &Cancel::new(),
    );
    assert!(
        matches!(stopped, Err(ModelRestoreError::Key(ModelKeyError::Denied))),
        "{stopped:?}"
    );
    let denied = budget
        .denied
        .expect("actual caller meter retains the typed incomplete");
    assert_eq!(denied.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(denied.consumed, u64::try_from(bytes.len()).unwrap());
    assert_eq!(denied.next_charge, Integer::from(field_count));
    assert_eq!(
        budget.charges,
        [
            u64::try_from(bytes.len()).unwrap(),
            u64::try_from(field_count).unwrap()
        ],
        "canonical input admission succeeds before the declaration index is charged"
    );
}

include!("transition_identity_memo_tests.rs");
