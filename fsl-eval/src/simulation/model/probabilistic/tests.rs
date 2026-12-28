// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-187 (TC-622): `actions`, `weighted_steps`, `NotMarkov`, the negative
//! reward refusal and the support graph, over the fixtures of
//! [`crate::simulation::sampled::world`].

use std::collections::{BTreeSet, VecDeque};

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, CancelCause, Integer, Rational, Stop, Value};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;

use super::{NotMarkov, TransitionId, Unsteppable, WeightedStep};
use crate::context::{EvalContext, StorageSettings};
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
        let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let input = crate::simulation::model::PackageModelInput::of_bounded(
            bare,
            world.packages(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &witness_bounds,
            &witness_storage,
        )
        .unwrap_or_else(|pending| panic!("the equality-supplied package input admits: {pending}"));
        use_input(input.input())
    })
}

const STORAGE_SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.session_bytes",
};

/// Value bounds over `cancel`, generous enough that no fixture reaches them.
fn test_bounds(cancel: Cancel) -> Bounds {
    Bounds::new(crate::test_support::value_limits(), cancel)
}

/// The route-root context of a fixture over `bounds`.
fn test_context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: 1 << 24,
            builder_bytes: 1 << 24,
        },
        STORAGE_SETTINGS,
    )
}

/// Bounds no fixture cancels, shared by every fixture that needs a context
/// only to run.
static LIVE: std::sync::LazyLock<Bounds> = std::sync::LazyLock::new(|| test_bounds(Cancel::new()));

/// A fresh route-root context over [`LIVE`].
fn live_context() -> EvalContext<'static> {
    test_context(&LIVE)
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
        let bounds = test_bounds(Cancel::new());
        let mut ctx = test_context(&bounds);
        let generated = system
            .successors(&state, &mut ctx)
            .expect("native expansion");
        let (transition, _) = generated.successors.first().expect("a real transition");
        let key = system
            .shared_transition_key(transition)
            .expect("native key");
        let repeated = system.shared_transition_key(transition).expect("memo hit");
        assert!(std::sync::Arc::ptr_eq(&key, &repeated), "{route}");
        assert!(
            system
                .optional_source_key(&state, &live_context())
                .expect("no stop")
                .is_some(),
            "{route}"
        );
        {
            let keys = system.transition_keys.lock().expect("cache lock");
            assert!(!keys.entries.is_empty(), "{route}: warmed native cache");
        }
        let grant = DiagnosticBudget::new(0, crate::test_support::value_limits(), &Cancel::new());
        let system = system.for_diagnostics(&grant, ExpansionLimits { max_candidates: 0 });
        {
            let keys = system.transition_keys.lock().expect("cache lock");
            assert!(
                keys.entries.is_empty(),
                "{route}: old entries were released"
            );
        }
        assert!(
            system
                .optional_source_key(&state, &live_context())
                .expect("no stop")
                .is_none(),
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
fn diagnostic_candidate_boundary_counts_actual_native_values() {
    use crate::simulation::model::ExpansionLimits;
    use crate::simulation::ExpansionLimit;
    use filament_exact::{Cancel, ValueType};
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;

    let world = World::new(&probability_link_fixture());
    let exercise = |route: &str, system: super::ModelSystem<'_>, candidates| {
        let start = initial(&system);
        let grant = DiagnosticBudget::new(0, crate::test_support::value_limits(), &Cancel::new());
        let system = system.for_diagnostics(
            &grant,
            ExpansionLimits {
                max_candidates: candidates,
            },
        );
        let mut ctx = test_context(grant.bounds());
        let mut expansion = system.budget();
        let result = system.values_of(&ValueType::Boolean, &start, &mut expansion, &mut ctx);
        // The native Boolean domain is exactly false/true: two charged values,
        // independent of the budget's completion flag or implementation counts.
        if candidates < 2 {
            assert_eq!(
                result.unwrap_err().limit(),
                Some(ExpansionLimit::MaxCandidates),
                "{route}"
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
            assert!(system.take_diagnostic_stop().is_none());
            assert_eq!(
                system
                    .values_of(&ValueType::Boolean, &start, &mut expansion, &mut ctx)
                    .unwrap_err()
                    .limit(),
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
            let mut next_expansion = system.budget();
            let values = system
                .values_of(&ValueType::Boolean, &start, &mut next_expansion, &mut ctx)
                .unwrap()
                .unwrap();
            assert!(super::same_values(
                &values,
                &[Value::Boolean(false), Value::Boolean(true)]
            ));
            let mut bulk = system.budget();
            bulk.charge(&mut ctx).unwrap();
            assert_eq!(
                bulk.charge_many(5, &mut ctx).unwrap_err().limit(),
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
fn probability_clause_set_preserves_precondition_short_circuit_and_whole_set_refusal() {
    use super::super::{contracts, walk};
    use crate::value::ClauseSetOutcome;
    let mut model = world::link();
    model.body = "pre A using v on M::Msg::send_a { false }\npre B using v on M::Msg::send_a { self.attempts >= 0 }\n".to_owned();
    let world = World::new(&model);
    let exercise = |system: super::ModelSystem<'_>| {
        let start = initial(&system);
        let bounds = test_bounds(Cancel::new());
        let mut walk_ctx = test_context(&bounds);
        let mut ctx = test_context(&bounds);
        let walk = walk::walk_of(&system, &start, None, &mut walk_ctx).unwrap();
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
        let evaluated = system
            .evaluator()
            .evaluate_clause_set(&set, system.types, &mut ctx)
            .unwrap();
        assert_eq!(evaluated.outcome, ClauseSetOutcome::False);
        assert_eq!(
            evaluated.results.len(),
            1,
            "canonical A stops the reversed input set before B is evaluated"
        );
        assert_eq!(evaluated.results[0].name, clauses[0].qualified);
        let duplicates = vec![set[0].clone(), set[0].clone()];
        assert!(
            system
                .evaluator()
                .evaluate_clause_set(&duplicates, system.types, &mut ctx)
                .is_err(),
            "a malformed set is refused whole"
        );
    };
    exercise(world.system());
    through_the_wire(&world, |input| {
        exercise(world.admit_input(input, 1_000_000).unwrap())
    });
}

#[trace("TC-636", "FR-201-AC-22", "FR-202-AC-22", "FR-282-AC-17")]
#[test]
fn caller_cancellation_enters_qualified_contract_and_state_predicate_evaluation() {
    use super::super::PredicateReading;
    use filament_checked::model::probabilistic::{ProbForm, ReachTarget};
    use filament_exact::CancelCause;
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
    let live = test_bounds(Cancel::new());
    let mut walk_ctx = test_context(&live);
    let walk = super::super::walk::walk_of(&system, &start, None, &mut walk_ctx).unwrap();
    let binding = &walk.rows.first().unwrap().reference;
    let mut ctx = test_context(&live);
    assert!(matches!(
        system
            .state_predicates(&start, &[(predicate, Some(binding))], &mut ctx)
            .unwrap()
            .as_slice(),
        [PredicateReading::False]
    ));
    assert_eq!(system.actions(&start, &mut ctx).unwrap().unwrap().len(), 2);
    assert_eq!(
        system
            .weighted_steps(&start, world.workload("Even"), &mut ctx)
            .unwrap()
            .unwrap()
            .len(),
        4
    );
    // Each route stops at its first dispatch under an already-cancelled
    // handle, and the handle keeps the cause that stopped it.
    for (mode, cause) in [
        ("actions", CancelCause::Requested),
        ("workload", CancelCause::Deadline),
        ("predicate", CancelCause::Requested),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let bounds = test_bounds(cancel.clone());
        let mut ctx = test_context(&bounds);
        let stopped = match mode {
            "actions" => system.actions(&start, &mut ctx).is_err(),
            "workload" => system
                .weighted_steps(&start, world.workload("Even"), &mut ctx)
                .is_err(),
            "predicate" => system
                .state_predicates(&start, &[(predicate, Some(binding))], &mut ctx)
                .is_err(),
            _ => unreachable!(),
        };
        assert!(stopped, "{mode} must stop inside qualified evaluation");
        assert_eq!(cancel.tripped(), Some(cause));
    }
    assert_eq!(system.actions(&start, &mut ctx).unwrap().unwrap().len(), 2);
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

/// Run `f` over arithmetic under a live context.
fn numbers<T>(f: impl FnOnce(&crate::temporal::Numbers<'_>) -> T) -> T {
    let ctx = live_context();
    f(&crate::temporal::Numbers::of(&ctx))
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    numbers(|numbers| numbers.ratio(&Integer::from(numerator), &Integer::from(denominator)))
        .expect("nonzero")
}

/// A copy of `value` under a live context.
fn copy(value: &Rational) -> Rational {
    numbers(|numbers| numbers.copy(value)).expect("copy")
}

/// The sum of `values`.
fn total<'v>(values: impl IntoIterator<Item = &'v Rational>) -> Rational {
    numbers(|numbers| {
        values
            .into_iter()
            .try_fold(numbers.zero()?, |total, value| numbers.add(&total, value))
    })
    .expect("sum")
}

fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

fn integer_of(value: &Value) -> i64 {
    match value {
        Value::Integer(integer) => numbers(|numbers| numbers.decimal(integer))
            .expect("decimal")
            .parse()
            .expect("small"),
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
        .weighted_steps(state, world.workload(workload), &mut live_context())
        .expect("the state expands")
        .expect("the state is Markov")
}

fn sum(steps: &[WeightedStep]) -> Rational {
    total(steps.iter().map(|step| &step.probability))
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
            .map(|step| copy(&step.probability))
            .unwrap_or_else(|| panic!("{operation} lost = {lost}"))
    };
    assert_eq!(probability("send_a", false), ratio(9, 20));
    assert_eq!(probability("send_a", true), ratio(1, 20));
    assert_eq!(probability("send_b", false), ratio(2, 5));
    assert_eq!(probability("send_b", true), ratio(1, 10));

    let actions = system
        .actions(&start, &mut live_context())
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
        let total = total(action.draws.iter().map(|draw| &draw.probability));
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

fn low_reuse_health() -> world::Model {
    let mut model = world::health("true", "false: 1, true: 1");
    for name in ["bit_a", "bit_b", "bit_c", "bit_d"] {
        model.fields.push((name, world::BOOLEAN.to_owned()));
        model.operations[0].modifies.push(name);
        model
            .initial
            .as_object_mut()
            .expect("the initial state is an object")
            .insert(name.to_owned(), serde_json::json!({"boolean": false}));
    }
    model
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
    let state_key = system
        .canonical_state_key(&start, &live_context())
        .expect("a key");
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Steady"), &mut live_context())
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
    let [action] = <[_; 1]>::try_from(
        system
            .actions(&start, &mut live_context())
            .expect("expands")
            .expect("decided"),
    )
    .expect("one");
    assert_eq!(action.draws.len(), 2);
    assert!(action.draws.iter().all(|draw| draw.successors.len() == 2));

    let world = World::new(&world::blocked_health());
    let system = world.system();
    let start = initial(&system);
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Steady"), &mut live_context())
            .expect("the state expands"),
        "no post-state for fault = true",
    );
    assert!(super::same_values(
        &not_markov.random,
        &[Value::Boolean(true)]
    ));
    assert_eq!(not_markov.post_states, 0);
    let [action] = <[_; 1]>::try_from(
        system
            .actions(&start, &mut live_context())
            .expect("expands")
            .expect("decided"),
    )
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
    use super::super::ModelKeyExpansionError;
    use filament_exact::{CancelCause, Stop};

    for post in ["true", "self.up and not self.up"] {
        let world = World::new(&world::gate("true", post, ""));
        let system = world.system();
        let start = initial(&system);
        let expected = not_markov_of(
            system
                .weighted_steps(&start, world.workload("Unit"), &mut live_context())
                .unwrap(),
            "the legacy port retains its complete refusal",
        );
        let result = system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut live_context(),
        );
        assert_eq!(not_markov_of(result.unwrap(), "admitted refusal"), expected);
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let result = system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut test_context(&test_bounds(cancel)),
        );
        let deadline = |stop: &fsl_foundation::stop_record::StopRecord| {
            stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        };
        assert!(
            match &result {
                Err(ModelKeyExpansionError::Key(super::super::ModelKeyError::Stopped(stop))) => {
                    deadline(stop)
                }
                Err(ModelKeyExpansionError::Expansion(stop)) => {
                    stop.stop_record().is_some_and(deadline)
                }
                _ => false,
            },
            "a cancelled caller keeps its observed cause: {result:?}"
        );
    }
}

/// A many-successor `NotMarkov` keeps the first two canonical evidence keys
/// without paying for insertion sorting every successor.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn weighted_steps_reports_not_markov_with_many_successors_within_key_budget() {
    let mut model = world::gate("", "true", "");
    model.integers = vec![("Index", 0, 2047)];
    model.fields[0].1 = "ix://test/gate/Index".to_owned();
    model.initial = serde_json::json!({"up": {"integer": "0"}});
    let world = World::new(&model);
    let system = world.system();
    let start = initial(&system);
    let actions = system
        .actions(&start, &mut live_context())
        .expect("expands")
        .expect("decided");
    let canonical_examples: Vec<_> = actions[0].draws[0]
        .successors
        .iter()
        .take(2)
        .map(|(_, post)| {
            system
                .canonical_state_key(post, &live_context())
                .expect("canonical key")
        })
        .collect();
    let result = system
        .weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut live_context(),
        )
        .expect("the bounded refusal fits its identity bound");
    let refusal = not_markov_of(result, "the large draw is not Markov");

    assert_eq!(refusal.post_states, 2048);
    assert_eq!(refusal.post_state_examples.len(), 2);
    assert_eq!(refusal.post_state_examples, canonical_examples);
    assert!(refusal.post_state_examples[0] < refusal.post_state_examples[1]);
}

/// The complete-key fallback keeps the first two keys in canonical order
/// when a later successor becomes the new minimum.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn not_markov_complete_key_fallback_keeps_the_later_minimum() {
    use super::super::key_budget::{KeyPolicy, ModelKeyError};
    use crate::simulation::{ExpansionFailure, ExpansionLimit, StateKey};
    use filament_exact::{StorageBudget, StorageClass};
    use std::cell::Cell;

    /// The stop a refused key reports.
    fn denied() -> ExpansionFailure {
        super::super::walk::exhausted(ExpansionLimit::MaxCandidates, 0, 1)
    }

    struct Keys {
        next: Cell<usize>,
        bounds: Bounds,
        storage: StorageBudget,
    }
    impl KeyPolicy for Keys {
        fn row_key(
            &self,
            _: &super::ModelSystem<'_>,
            _: &Value,
        ) -> Result<Vec<u8>, ExpansionFailure> {
            Ok(Vec::new())
        }

        fn admit(&self, _: usize) -> Result<(), ExpansionFailure> {
            Ok(())
        }

        fn poll(&self) -> Result<(), ExpansionFailure> {
            Ok(())
        }

        fn fail(&self, _: ModelKeyError) -> ExpansionFailure {
            denied()
        }

        fn bounds(&self) -> &Bounds {
            &self.bounds
        }

        fn storage(&self) -> &StorageBudget {
            &self.storage
        }

        fn key(
            &self,
            _: &super::ModelSystem<'_>,
            _: &fsl_semantics::model::state::ModelState,
        ) -> Result<StateKey, ExpansionFailure> {
            let key = [3, 2, 1].get(self.next.get()).copied().ok_or_else(denied)?;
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
    let actions = system
        .actions(&start, &mut live_context())
        .expect("expands")
        .expect("decided");
    let action = actions.first().expect("one action");
    let draw = action
        .draws
        .iter()
        .find(|draw| draw.successors.len() == 3)
        .expect("an ineligible draw has three distinct index successors");

    let keys = Keys {
        next: Cell::new(0),
        bounds: test_bounds(Cancel::new()),
        storage: StorageBudget::new(StorageClass::Builder, 1 << 20),
    };
    let examples = system
        .not_markov_post_keys_impl(draw, Some(&keys), &live_context())
        .expect("the later minimum is kept");
    assert_eq!(keys.next.get(), 3, "every successor is keyed once");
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
                .weighted_steps(&start, world.workload("Unit"), &mut live_context())
                .expect("the state expands"),
            "the draw has zero or multiple post-states",
        );
        assert_eq!(not_markov.post_states, count);
        assert_eq!(
            not_markov.state,
            system.canonical_state_key(&start, &live_context()).unwrap()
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
                .enabled_actions(&start, &mut live_context())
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
                    .canonical_state_key(post, &live_context())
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
            .actions(&initial(&system), &mut live_context())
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
            .not_markov_post_keys(draw, &live_context())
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
                &live_context(),
            )
            .expect("a key");
        if !seen.insert(key) {
            continue;
        }
        let successors: BTreeSet<(Vec<u8>, Vec<u8>)> = system
            .successors(&state, &mut live_context())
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
                            &live_context(),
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
                            &live_context(),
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
            &live_context(),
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
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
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
            &live_context(),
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
            &live_context(),
        )
        .expect("freshly computed key for the changed state")
        .0;
    assert_eq!(changed_key, freshly_computed_key);
    assert_eq!(
        system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
            )
            .expect("original key")
            .0,
        original
    );
}

#[trace("FR-101-AC-1", "FR-101-AC-2")]
#[test]
fn walk_and_transition_memos_reuse_shared_canonical_results() {
    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let memo = super::super::WalkMemo::new();
    let mut ctx = live_context();
    let first = memo.successors(&system, &state, &mut ctx).expect("expands");
    let repeated = memo
        .successors(&system, &state.clone(), &mut ctx)
        .expect("memo hit");
    assert!(
        std::sync::Arc::ptr_eq(&first, &repeated),
        "cache hits share the expansion rather than clone its states"
    );
    let (transition, successor) = first.successors.first().expect("the model has a successor");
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
    let anchor = successor
        .required_anchor()
        .expect("an actual handler anchor")
        .clone();
    assert_ne!(state.anchor(), Some(&anchor));
    let other = super::super::ModelSimState::anchored(state.state().clone(), anchor);
    let other_expansion = memo
        .successors(&system, &other, &mut ctx)
        .expect("another anchor expands");
    assert!(
        !std::sync::Arc::ptr_eq(&first, &other_expansion),
        "equal state bytes with another observation anchor are separate cache entries"
    );
}

#[trace("FR-101-AC-2")]
#[test]
fn ordered_walk_cache_keeps_equal_keys_with_distinct_provenance_separate() {
    use crate::simulation::model::{ModelStateProvenance, StepEffect, WalkMemo};

    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let anchor = state
        .anchor()
        .expect("the initial state has an anchor")
        .clone();
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let memo = WalkMemo::new();
    let mut ctx = live_context();
    let first = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the first expansion succeeds");
    let repeated = memo
        .ordered_expansion(&system, &state.clone(), &key, &mut ctx)
        .expect("the repeated expansion succeeds");
    assert!(std::sync::Arc::ptr_eq(&first, &repeated));

    let distinct_payload = state
        .clone()
        .with_provenance(ModelStateProvenance::Anchored {
            anchor,
            effect: Some(StepEffect {
                created: Vec::new(),
                deleted: Vec::new(),
                changed: Vec::new(),
                result: Some("different payload".to_owned()),
                written: Vec::new(),
            }),
        });
    let different = memo
        .ordered_expansion(&system, &distinct_payload, &key, &mut ctx)
        .expect("the distinct payload expands independently");
    assert!(
        !std::sync::Arc::ptr_eq(&first, &different),
        "canonical equality alone must not reuse another provenance payload"
    );
    let stats = memo.ordered_cache_stats();
    assert_eq!(stats.hits, 1);
    assert_eq!(stats.misses, 2);
}

#[trace("FR-634-AC-12")]
#[test]
fn ordered_walk_cache_refuses_oversized_entries_without_changing_expansion() {
    use crate::simulation::model::{ModelStateProvenance, StepEffect, WalkMemo};

    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let anchor = state
        .anchor()
        .expect("the initial state has an anchor")
        .clone();
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let state = state.with_provenance(ModelStateProvenance::Anchored {
        anchor,
        effect: Some(StepEffect {
            created: Vec::new(),
            deleted: Vec::new(),
            changed: Vec::new(),
            result: Some("x".repeat(3_999)),
            written: Vec::new(),
        }),
    });
    let memo = WalkMemo::with_bound(1024);
    let mut ctx = live_context();
    let first = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the expansion succeeds outside the cache");
    let repeated = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("an oversized entry falls back to native expansion");
    assert!(!std::sync::Arc::ptr_eq(&first, &repeated));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
    assert_eq!(memo.ordered_cache_stats().misses, 2);
    let crate::simulation::order::Expanded::Successors {
        successors: first, ..
    } = first.as_ref()
    else {
        panic!("the first expansion is complete");
    };
    let crate::simulation::order::Expanded::Successors {
        successors: repeated,
        ..
    } = repeated.as_ref()
    else {
        panic!("the repeated expansion is complete");
    };
    assert_eq!(first.len(), repeated.len());
    assert!(first
        .iter()
        .zip(repeated)
        .all(|(first, repeated)| first.transition == repeated.transition
            && first.key == repeated.key));
}

#[trace("FR-634-AC-11", "FR-634-AC-12")]
#[test]
fn ordered_walk_cache_is_bound_to_its_model_subject() {
    use crate::simulation::model::WalkMemo;

    let first_model = world::link();
    let mut second_model = world::link();
    second_model.body = second_model
        .body
        .replace("self.delivered = (not lost)", "self.delivered = lost");
    let first_world = World::new(&first_model);
    let second_world = World::new(&second_model);
    let first_system = first_world.system();
    let second_system = second_world.system();
    let first_state = initial(&first_system);
    let second_state = initial(&second_system);
    let first_key = first_system
        .canonical_state_key_ref(&first_state, &live_context())
        .expect("the first subject has a state key");
    let second_key = second_system
        .canonical_state_key_ref(&second_state, &live_context())
        .expect("the second subject has a state key");
    assert_eq!(first_key, second_key);
    assert_eq!(first_state.anchor(), second_state.anchor());
    assert_eq!(first_state.provenance(), second_state.provenance());

    let memo = WalkMemo::new();
    let mut ctx = live_context();
    let first = memo
        .ordered_expansion(&first_system, &first_state, first_key, &mut ctx)
        .expect("the first subject expands");
    let second = memo
        .ordered_expansion(&second_system, &second_state, second_key, &mut ctx)
        .expect("the second subject expands under its own clauses");
    assert!(!std::sync::Arc::ptr_eq(&first, &second));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
    assert_eq!(memo.ordered_cache_stats().misses, 2);
}

#[trace("FR-634-AC-5", "FR-634-AC-11")]
#[test]
fn sampled_run_reuses_ordered_expansions_for_coverage_with_identical_output() {
    use crate::simulation::model::{sample_model_runs_observed_with_memo, SampledRuns, WalkMemo};
    use crate::simulation::BOUND_POSITIONS;

    let mut model = world::link();
    model
        .body
        .push_str("invariant AlwaysFalse using v on M::Msg at current { false }\n");
    let world = World::new(&model);
    let system = world.system();
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    for (samples, max_steps) in [(4, 64), (16, 128), (1, 1), (8, 32)] {
        let runs = SampledRuns {
            seed: 719,
            samples,
            max_steps,
        };
        let memo = if samples == 8 {
            WalkMemo::with_bound(16 * 1024)
        } else {
            WalkMemo::new()
        };
        let cached = sample_model_runs_observed_with_memo(
            &system,
            BOUND_POSITIONS,
            &sampler,
            runs,
            || false,
            (),
            Some(&memo),
            &mut live_context(),
        )
        .expect("cached sample request");
        let uncached = sample_model_runs_observed_with_memo(
            &system,
            BOUND_POSITIONS,
            &sampler,
            runs,
            || false,
            (),
            None,
            &mut live_context(),
        )
        .expect("uncached reference request");

        assert_eq!(cached.coverage.states, uncached.coverage.states);
        assert_eq!(cached.coverage.transitions, uncached.coverage.transitions);
        assert_eq!(cached.coverage.choices, uncached.coverage.choices);
        assert_eq!(cached.stopped, uncached.stopped);
        assert_eq!(cached.stop_limits, uncached.stop_limits);
        assert_eq!(cached.traces.len(), uncached.traces.len());
        for (actual, expected) in cached.traces.iter().zip(&uncached.traces) {
            assert_eq!(actual.initial, expected.initial);
            assert_eq!(actual.steps, expected.steps);
            assert_eq!(actual.provenance, expected.provenance);
            assert_eq!(actual.findings.len(), expected.findings.len());
            for (actual, expected) in actual.findings.iter().zip(&expected.findings) {
                assert_eq!(actual.state, expected.state);
                assert_eq!(actual.depth, expected.depth);
                let (bounds, storage) = crate::test_support::context();
                let mut owner = fsl_foundation::budget::OutputAdmission::new(
                    fsl_foundation::budget::OutputAdmissionLimits {
                        projected_nodes: 1_000_000,
                    },
                );
                assert!(crate::simulation::model::model_findings_equal_admitted(
                    &actual.findings,
                    &expected.findings,
                    &bounds,
                    &storage,
                    &mut owner,
                )
                .expect("finding comparison admits"));
            }
        }
        if samples == 1 && max_steps == 1 {
            assert!(
                memo.ordered_cache_stats().hits > 0,
                "coverage reused a draw expansion"
            );
        }
        if samples == 8 {
            assert!(
                memo.ordered_cache_stats().refused_admissions > 0,
                "the bounded many-walk workload exercises cache refusal"
            );
        }
    }
}

#[trace("FR-634-AC-12")]
#[test]
#[ignore = "manual end-to-end walk memo timing required by QSL-5068"]
fn sampled_walk_memo_performance() {
    use crate::simulation::model::{sample_model_runs_observed_with_memo, SampledRuns, WalkMemo};
    use crate::simulation::BOUND_POSITIONS;
    use std::hint::black_box;
    use std::time::{Duration, Instant};

    fn median(mut values: Vec<Duration>) -> Duration {
        values.sort_unstable();
        values[values.len() / 2]
    }

    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    let cyclic_world = World::new(&world::health("true", "false: 1, true: 1"));
    let low_reuse_world = World::new(&low_reuse_health());
    let cyclic = cyclic_world.system();
    let low_reuse = low_reuse_world.system();
    let workloads = [
        (
            "cyclic-4x64",
            &cyclic,
            SampledRuns {
                seed: 719,
                samples: 4,
                max_steps: 64,
            },
            None,
        ),
        (
            "cyclic-16x128",
            &cyclic,
            SampledRuns {
                seed: 719,
                samples: 16,
                max_steps: 128,
            },
            None,
        ),
        (
            "low-reuse-1x1",
            &low_reuse,
            SampledRuns {
                seed: 719,
                samples: 1,
                max_steps: 1,
            },
            None,
        ),
        (
            "low-reuse-8x32-16k-bound",
            &low_reuse,
            SampledRuns {
                seed: 719,
                samples: 8,
                max_steps: 32,
            },
            Some(16 * 1024),
        ),
    ];

    let mut ratios = Vec::new();
    for (name, system, runs, cache_bound) in workloads {
        let mut cached_times = Vec::new();
        let mut native_times = Vec::new();
        for _ in 0..7 {
            for cached in [true, false] {
                let memo = cache_bound.map_or_else(WalkMemo::new, WalkMemo::with_bound);
                let started = Instant::now();
                let draw = sample_model_runs_observed_with_memo(
                    system,
                    BOUND_POSITIONS,
                    &sampler,
                    runs,
                    || false,
                    (),
                    cached.then_some(&memo),
                    &mut live_context(),
                )
                .expect("the bounded sample workload completes");
                black_box((
                    draw.coverage.states,
                    draw.coverage.transitions,
                    draw.traces.len(),
                ));
                let elapsed = started.elapsed();
                if cached {
                    cached_times.push(elapsed);
                } else {
                    native_times.push(elapsed);
                }
            }
        }
        let cached = median(cached_times);
        let native = median(native_times);
        let speedup = native.as_secs_f64() / cached.as_secs_f64();
        let memo = cache_bound.map_or_else(WalkMemo::new, WalkMemo::with_bound);
        let _ = sample_model_runs_observed_with_memo(
            system,
            BOUND_POSITIONS,
            &sampler,
            runs,
            || false,
            (),
            Some(&memo),
            &mut live_context(),
        )
        .expect("the counters-only sample request completes");
        let stats = memo.ordered_cache_stats();
        let lookup_count = stats.hits.saturating_add(stats.misses);
        let hit_ratio = f64::from(u32::try_from(stats.hits).unwrap_or(u32::MAX))
            / f64::from(u32::try_from(lookup_count.max(1)).unwrap_or(u32::MAX));
        if name == "low-reuse-8x32-16k-bound" {
            assert_eq!(stats.hits, 0, "the low-reuse control stays low-reuse");
            assert!(
                stats.refused_admissions > 0,
                "the finite cache bound rejects later entries"
            );
        }
        eprintln!(
            "QSL-5068 workload={name} seed=719 cached_median_us={} native_median_us={} speedup={speedup:.3}x cache_hits={} cache_misses={} hit_ratio={hit_ratio:.3} refused_admissions={}",
            cached.as_micros(),
            native.as_micros(),
            stats.hits,
            stats.misses,
            stats.refused_admissions,
        );
        ratios.push((name, speedup));
    }
    assert!(
        ratios[0].1 >= 1.5 && ratios[1].1 >= 1.5,
        "both real cyclic workloads must improve by at least 1.5x: {ratios:?}"
    );
    assert!(
        ratios[2].1 >= 0.9 && ratios[3].1 >= 0.9,
        "low-reuse controls must stay within 10% of native: {ratios:?}"
    );
}

#[trace("FR-101-AC-1", "FR-634-AC-11")]
#[test]
fn ordered_walk_cache_preserves_duplicate_successor_ordinals() {
    use crate::simulation::model::WalkMemo;
    use crate::simulation::order::Expanded;

    let model = world::health("true", "false: 1, true: 1");
    let world = World::new(&model);
    let system = world.system();
    let state = initial(&system);
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let memo = WalkMemo::new();
    let mut ctx = live_context();
    let first = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the expansion succeeds");
    let Expanded::Successors { successors, .. } = first.as_ref() else {
        panic!("the finite model expands");
    };
    assert!(
        successors
            .windows(2)
            .any(|pair| { pair[0].transition == pair[1].transition && pair[0].key != pair[1].key }),
        "one transition identity has distinct ordered successors and therefore distinct ordinals"
    );
    let repeated = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the memo hit succeeds");
    assert!(std::sync::Arc::ptr_eq(&first, &repeated));
}

#[trace("FR-634-AC-11")]
#[test]
fn ordered_walk_cache_polls_cancellation_before_a_hit() {
    use crate::simulation::model::WalkMemo;
    use crate::simulation::order::Expanded;

    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let cancel = Cancel::new();
    let bounds = test_bounds(cancel.clone());
    let memo = WalkMemo::new();
    let mut ctx = test_context(&bounds);
    let first = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the first expansion succeeds");
    assert!(matches!(first.as_ref(), Expanded::Successors { .. }));

    cancel.cancel(CancelCause::Requested);
    let stopped = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("a cancellation is an expansion stop, not an encoding error");
    assert!(matches!(stopped.as_ref(), Expanded::Stopped(_)));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
}

#[trace("FR-634-AC-11")]
#[test]
fn ordered_walk_cache_replays_route_dispatch_charges_on_a_hit() {
    use crate::simulation::model::{identity_limits, WalkMemo};
    use crate::simulation::order::expand;

    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let memo = WalkMemo::new();
    let mut ctx = live_context();
    memo.ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the first expansion succeeds");
    let first_dispatches = ctx.dispatch_count();
    assert!(
        first_dispatches > 0,
        "the native expansion charged dispatches"
    );
    memo.ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the cache hit replays the expansion charges");
    let cached_next_dispatch = ctx.begin_dispatch().expect("the dispatch after the hit");

    let mut uncached_ctx = live_context();
    expand(&system, &state, identity_limits(), &mut uncached_ctx)
        .expect("the first reference expansion succeeds");
    expand(&system, &state, identity_limits(), &mut uncached_ctx)
        .expect("the second reference expansion succeeds");
    let uncached_next_dispatch = uncached_ctx
        .begin_dispatch()
        .expect("the dispatch after two reference expansions");
    assert_eq!(cached_next_dispatch, uncached_next_dispatch);
    assert_eq!(memo.ordered_cache_stats().hits, 1);
}

#[trace("FR-634-AC-11")]
#[test]
fn ordered_walk_cache_declines_hits_when_route_dispatch_stops_are_injected() {
    use crate::simulation::model::WalkMemo;
    use crate::simulation::order::Expanded;
    use filament_eval::StopAtStep;
    use filament_exact::CancelCause;
    use std::num::NonZeroU64;

    let world = World::new(&world::link());
    let system = world.system();
    let state = initial(&system);
    let key = system
        .canonical_state_key_ref(&state, &live_context())
        .expect("the admitted state has a key")
        .clone();
    let bounds = test_bounds(Cancel::new());
    let mut ctx = test_context(&bounds);
    let memo = WalkMemo::new();
    let first = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the first expansion succeeds and is retained");
    assert!(matches!(first.as_ref(), Expanded::Successors { .. }));

    let current = ctx.begin_dispatch().expect("the route is still live");
    let next_dispatch = current.checked_add(1).expect("dispatch index fits");
    ctx = ctx.stopping_at(StopAtStep {
        step: NonZeroU64::new(next_dispatch).expect("dispatches start at one"),
        cause: CancelCause::Requested,
    });
    let stopped = memo
        .ordered_expansion(&system, &state, &key, &mut ctx)
        .expect("the injected stop remains an expansion outcome");
    assert!(matches!(stopped.as_ref(), Expanded::Stopped(_)));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
}

#[trace("FR-634-AC-11")]
#[test]
fn ordered_walk_cache_does_not_keep_undefined_findings() {
    use crate::simulation::model::{ClauseOutcome, ModelFinding};

    let undefined = ModelFinding::ProtocolExpressionUndetermined {
        node: "uncertain predicate".to_owned(),
        evaluation: std::sync::Arc::new(ClauseOutcome::NotBoolean),
    };
    assert!(!super::super::ordered_findings_are_cacheable(&[undefined]));
}

#[trace("FR-634-AC-11")]
#[test]
fn sampled_undefined_invariant_finding_matches_the_uncached_route() {
    use crate::simulation::model::{
        sample_model_runs_observed_with_memo, ModelFinding, SampledRuns, WalkMemo,
    };
    use crate::simulation::BOUND_POSITIONS;
    use filament_semantic_value::checking::CheckMode;

    let mut model = world::link();
    model.body = model
        .body
        .replace(
            "not self.delivered and self.attempts < 2",
            "self.attempts < 2",
        )
        .replace(
            "terminal Stop using v on M when { self.delivered or self.attempts = 2 };\n",
            "",
        );
    model.body.push_str(
        "function quotient using v(divisor: Integer): Integer pure { 2 div divisor }\n\
         invariant Uncertain using v on M::Msg at current { quotient(0) > 0 }\n",
    );
    let world = World::with_check_mode(
        &model,
        &[("d", "filament.value.integer-division.truncating/v1")],
        CheckMode::Kernel,
    );
    let system = world.system();
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    let runs = SampledRuns {
        seed: 719,
        samples: 1,
        max_steps: 1,
    };
    let memo = WalkMemo::new();
    let cached = sample_model_runs_observed_with_memo(
        &system,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        (),
        Some(&memo),
        &mut live_context(),
    )
    .expect("the cached route reports the undefined invariant");
    let uncached = sample_model_runs_observed_with_memo(
        &system,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        (),
        None,
        &mut live_context(),
    )
    .expect("the native route reports the undefined invariant");
    assert_eq!(cached.coverage.states, uncached.coverage.states);
    assert_eq!(cached.coverage.transitions, uncached.coverage.transitions);
    assert_eq!(cached.coverage.choices, uncached.coverage.choices);
    assert_eq!(
        cached.coverage.choices, 2,
        "initial and horizon states choose"
    );
    assert_eq!(cached.stopped, uncached.stopped);
    assert_eq!(cached.stop_limits, uncached.stop_limits);
    assert_eq!(cached.traces.len(), uncached.traces.len());
    let (actual, expected) = (&cached.traces[0], &uncached.traces[0]);
    assert_eq!(actual.initial, expected.initial);
    assert_eq!(actual.steps, expected.steps);
    assert_eq!(
        actual.steps.len(),
        1,
        "the sampled walk reaches its horizon"
    );
    assert_eq!(actual.findings.len(), expected.findings.len());
    assert!(actual.findings.iter().any(|entry| {
        entry.depth == 1
            && entry
                .findings
                .iter()
                .any(|finding| matches!(finding, ModelFinding::InvariantUndetermined { .. }))
    }));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
    assert!(memo.ordered_cache_stats().misses > 0);
    for (actual, expected) in actual.findings.iter().zip(&expected.findings) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        let (bounds, storage) = crate::test_support::context();
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000_000,
            },
        );
        assert!(crate::simulation::model::model_findings_equal_admitted(
            &actual.findings,
            &expected.findings,
            &bounds,
            &storage,
            &mut owner,
        )
        .expect("the undefined finding comparison admits"));
    }
}

#[trace("FR-634-AC-8", "FR-634-AC-11")]
#[test]
fn sampled_cache_does_not_retain_an_exhausted_expansion() {
    use crate::simulation::model::{sample_model_runs_observed_with_memo, SampledRuns, WalkMemo};
    use crate::simulation::BOUND_POSITIONS;

    let world = World::new(&world::link());
    let system = world.system_within(1);
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    let runs = SampledRuns {
        seed: 719,
        samples: 4,
        max_steps: 64,
    };
    let memo = WalkMemo::new();
    let cached = sample_model_runs_observed_with_memo(
        &system,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        (),
        Some(&memo),
        &mut live_context(),
    )
    .expect("the request carries its stopped prefixes");
    let uncached = sample_model_runs_observed_with_memo(
        &system,
        BOUND_POSITIONS,
        &sampler,
        runs,
        || false,
        (),
        None,
        &mut live_context(),
    )
    .expect("the uncached request carries its stopped prefixes");
    assert_eq!(cached.coverage.states, uncached.coverage.states);
    assert_eq!(cached.coverage.transitions, uncached.coverage.transitions);
    assert_eq!(cached.coverage.choices, uncached.coverage.choices);
    assert_eq!(cached.stop_limits, uncached.stop_limits);
    assert!(cached.stop_limits.iter().any(Option::is_some));
    assert_eq!(memo.ordered_cache_stats().hits, 0);
}

#[trace("FR-101-AC-3", "FR-101-AC-4")]
#[test]
fn a_model_walk_without_operations_has_the_same_no_successor_trace_with_a_memo() {
    use crate::simulation::model::{sample_model_walk, WalkMemo};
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
    let system = world.system();
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .expect("the pinned sampler");
    let memo = WalkMemo::new();
    let draw = |memo| {
        sample_model_walk(
            &system,
            0,
            BOUND_POSITIONS,
            &sampler,
            17,
            23,
            8,
            memo,
            |_| false,
            &mut live_context(),
        )
        .expect("the no-operation subject admits a walk")
    };
    let ordinary = draw(None);
    assert!(ordinary.steps.is_empty());
    assert_eq!(
        ordinary.provenance.as_ref().expect("provenance").stopped,
        StopReason::NoSuccessors
    );
    for _ in 0..2 {
        let replayed = draw(Some(&memo));
        assert_eq!(replayed.initial, ordinary.initial);
        assert_eq!(replayed.steps, ordinary.steps);
        assert_eq!(replayed.provenance, ordinary.provenance);
        assert_eq!(replayed.findings.len(), ordinary.findings.len());
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: 1_000_000,
            },
        );
        for (actual, expected) in replayed.findings.iter().zip(&ordinary.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            let (bounds, storage) = crate::test_support::context();
            assert!(crate::simulation::model::model_findings_equal_admitted(
                &actual.findings,
                &expected.findings,
                &bounds,
                &storage,
                &mut owner
            )
            .expect("the finite finding comparison admits"));
        }
    }
}

#[cfg(feature = "test-support")]
#[trace("FR-101-AC-2", "FR-259-AC-6", "FR-259-AC-7")]
#[test]
fn each_generated_successor_is_encoded_once_across_key_consumers() {
    let world = World::new(&world::link());
    let system = world.system();
    let start = initial(&system);
    system
        .canonical_state_key(&start, &live_context())
        .expect("initial key");
    let before = system.canonical_encode_count();
    let generated = system
        .successors(&start, &mut live_context())
        .expect("expands")
        .successors;
    assert!(!generated.is_empty());
    for (_, state) in &generated {
        let (bytes, key) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
            )
            .expect("state key");
        assert_eq!(
            key,
            system
                .canonical_state_key(state, &live_context())
                .expect("canonical key")
        );
        assert_eq!(
            bytes,
            system
                .state_key(
                    &state.clone(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &live_context(),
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
            .canonical_state_key_ref_with_identity(
                state,
                IdentityLimits { input_bytes: exact },
                &live_context(),
            )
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
                    &live_context(),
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
                .state_key(state, limit, &live_context())
                .expect_err("warm allowance enforced");
            let cold_refusal = system
                .state_key(&cold, limit, &live_context())
                .expect_err("cold allowance enforced");
            assert_eq!(warm_refusal, cold_refusal, "the same first denied write");
            assert_eq!(system.canonical_encode_count(), before_refusal + 2);
        }
        assert_eq!(
            system
                .state_key(
                    &cold,
                    IdentityLimits { input_bytes: exact },
                    &live_context(),
                )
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
    system
        .canonical_state_key(&start, &live_context())
        .expect("initial key");
    let before = system.canonical_encode_count();
    let crate::simulation::order::Expanded::Successors { successors, .. } =
        crate::simulation::order::expand(
            &system,
            &start,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut live_context(),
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
                .canonical_state_key(&successor.state, &live_context())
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
            .probabilistic(&LIVE, &crate::test_support::context().1)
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
            assert_same_support(found.support(), expected.support());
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
    let state_key = system
        .canonical_state_key(&start, &live_context())
        .expect("a key");
    let not_markov = not_markov_of(
        system
            .weighted_steps(&start, world.workload("Unit"), &mut live_context())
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
        .actions(&start, &mut live_context())
        .expect("expands")
        .expect("decided")
        .is_empty());
}

/// A zero-successor refusal keeps no example key, and its storage is held
/// on the route's builder owner: the smallest admitting builder bound
/// admits, one byte below it is the storage stop.
#[trace("FR-187-AC-3", "FSpec-FR-406-AC-2")]
#[test]
fn zero_successor_not_markov_does_not_reserve_example_storage() {
    use super::super::{ModelKeyError, ModelKeyExpansionError};
    use filament_exact::{PhysicalStop, Stop};
    use filament_semantic_value::identity_limits::IdentityLimits;

    let world = World::new(&world::gate("", "self.up = x and self.up = (not x)", ""));
    let system = world.system();
    let start = initial(&system);
    let bounds = test_bounds(Cancel::new());
    let run = |bytes: u64| {
        let mut ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                pending_bytes: 1 << 24,
                builder_bytes: bytes,
            },
            STORAGE_SETTINGS,
        );
        system.weighted_steps_with_budget(
            &start,
            world.workload("Unit"),
            IdentityLimits::default(),
            &mut ctx,
        )
    };

    let not_markov = not_markov_of(
        run(1 << 24).expect("the zero-successor refusal fits"),
        "zero successors",
    );
    assert_eq!(not_markov.post_states, 0);
    assert!(not_markov.post_state_examples.is_empty());

    let (mut low, mut high) = (0_u64, 1_u64 << 24);
    while low < high {
        let middle = low + (high - low) / 2;
        if run(middle).is_ok() {
            high = middle;
        } else {
            low = middle + 1;
        }
    }
    assert!(low > 0, "the refusal holds builder bytes");
    assert!(run(low).is_ok(), "the held bytes admit");
    let refused = run(low - 1);
    let storage = |stop: &fsl_foundation::stop_record::StopRecord| {
        stop.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    };
    assert!(
        match &refused {
            Err(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))) => storage(stop),
            Err(ModelKeyExpansionError::Expansion(stop)) => {
                stop.stop_record().is_some_and(storage)
            }
            _ => false,
        },
        "one byte below the held bytes is the storage stop: {refused:?}"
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
            copy(&step.probability)
        })
        .collect();
    numbers(|numbers| {
        fsl_eval_kernel::try_sort_by(&mut probabilities, |left, right| numbers.order(left, right))
    })
    .expect("ordered");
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
        // By canonical key: a state's `Debug` names only the kind of a value.
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
            )
            .expect("key")
            .0;
        if !seen.insert(key) {
            continue;
        }
        let actions = system
            .actions(&state, &mut live_context())
            .expect("expands")
            .expect("decided");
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
                total(reset_steps.iter().map(|step| &step.probability)),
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
        // By canonical key: a state's `Debug` names only the kind of a value.
        let key = system
            .state_key(
                &state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
            )
            .expect("key")
            .0;
        if !seen.insert(key) {
            continue;
        }
        let zero = steps(&system, &state, &world, "Zero");
        let steady = steps(&system, &state, &world, "Steady");
        let view = |steps: &[WeightedStep]| -> Vec<(String, Rational)> {
            steps
                .iter()
                .map(|step| (format!("{:?}", step.post), copy(&step.probability)))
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
            .probabilistic(&LIVE, &crate::test_support::context().1)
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
                    weight: ratio(98, 1),
                },
                fsl_semantics::check::PackageSupport {
                    value: fsl_semantics::check::PackageLiteral::Boolean(false),
                    weight: ratio(2, 1),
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
    let (supply_bounds, supply_storage) =
        fsl_package::V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let rows =
        fsl_package::identity_rows(read.emission(), admitted, &supply_bounds, &supply_storage)
            .expect("the identity rows join the package");
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: None,
            },
            &supply_bounds,
            &supply_storage,
        )
        .expect("the bytes view admits its supply");
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let input = crate::simulation::model::PackageModelInput::of_bounded(
        &bare,
        world.packages(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &witness_bounds,
        &witness_storage,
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
        assert_same_support(found.support(), expected.support());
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
                copy(weight),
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
                copy(weight),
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
    let (supply_bounds, supply_storage) =
        fsl_package::V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let rows =
        fsl_package::identity_rows(read.emission(), admitted, &supply_bounds, &supply_storage)
            .expect("the identity rows join the package");
    let equality = matches!(equality_supply, EqualitySupply::Emitted).then(|| {
        fsl_package::equality_witness(read.emission(), admitted, &supply_bounds, &supply_storage)
            .expect("the emitted equality witness joins the package")
    });
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: equality.as_ref(),
            },
            &supply_bounds,
            &supply_storage,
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
        let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let input = crate::simulation::model::PackageModelInput::of_bounded(
            bare,
            world.packages(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &witness_bounds,
            &witness_storage,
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

/// FR-277-AC-4: contract-operation key construction returns the exact raw
/// caller Stop instead of turning it into an internal fault.
#[trace("FR-277-AC-4")]
#[test]
fn contract_operation_preserves_a_raw_cancellation_stop() {
    // The unit check refuses the fixture's negative reward, which this test
    // does not read.
    let mut source = world::refund();
    source.body = source.body.replace("n - 3", "n");
    let world = World::new(&source);
    let system = world.system();
    let (declaring, name, _) = system
        .operations()
        .into_iter()
        .next()
        .expect("the fixture declares an operation");
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let bounds = test_bounds(cancel);
    let context = test_context(&bounds);

    let failure = system
        .input()
        .contract_operation(&declaring, name, &bounds, context.builder())
        .expect_err("a cancelled identifier read is stopped");
    assert!(matches!(
        failure,
        AdmissionFailure::Stopped(Stop::Cancelled { .. })
    ));
}

/// FR-277-AC-4: reward admission keeps the stop as its record.
#[trace("FR-277-AC-4")]
#[test]
fn reward_check_preserves_a_raw_cancellation_stop() {
    let mut source = world::refund();
    source.body = source.body.replace("n - 3", "n");
    let world = World::new(&source);
    let system = world.system();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let bounds = test_bounds(cancel);
    let mut context = test_context(&bounds);

    let failure = system
        .check_rewards(&mut context)
        .expect_err("a cancelled reward evaluation is stopped");
    assert!(matches!(
        failure,
        AdmissionFailure::Recorded(record)
            if record.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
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
            .probabilistic(&LIVE, &crate::test_support::context().1)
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
            source_reward
                .parameters()
                .iter()
                .map(|(name, value_type)| {
                    (name.clone(), crate::test_support::copy_type(value_type))
                })
                .collect(),
            package_reward.value_type.clone(),
            package_reward.value_type.clone(),
        );
        let ctx = live_context();
        assert!(matches!(
            crate::value::ProjectedReward::of(bare, &reward, ctx.bounds(), ctx.builder()),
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
        .weighted_steps(&start, world.workload("Unit"), &mut live_context())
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
                &live_context(),
            )
            .expect("a key");
        if !seen.insert(key) {
            continue;
        }
        let successors: BTreeSet<(Vec<u8>, Vec<u8>)> = system
            .successors(&state, &mut live_context())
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
                            &live_context(),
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
                            &live_context(),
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
    use super::super::ModelStateProvenance;
    let model = world::link();
    let world = World::new(&model);
    let system = world.system();
    let actual = initial(&system);
    let bytes = system
        .state_key(
            &actual,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &live_context(),
        )
        .unwrap()
        .0;
    let restored = system
        .restore_state_key(
            &bytes,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &live_context(),
        )
        .unwrap();
    assert_eq!(
        system
            .state_key(
                &restored,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &live_context(),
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
    let refused = sampler.position(restored.clone(), &live_context());
    assert!(
        matches!(
            refused,
            Err(crate::simulation::sampled::SampleStop::Expansion(_))
        ),
        "restored context is no sampled initial: {refused:?}"
    );
    let original = system
        .actions(&actual, &mut live_context())
        .unwrap()
        .unwrap();
    let rebuilt = system
        .actions(&restored, &mut live_context())
        .unwrap()
        .unwrap();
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
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &live_context(),
                        )
                        .unwrap()
                        .0,
                    system
                        .state_key(
                            restored_post,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &live_context(),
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
            &live_context(),
        )
        .unwrap()
        .0;
    assert_ne!(next_bytes, bytes);
    assert!(noninitial.anchor().is_some() && noninitial.reached_by().is_some());
    let restored_next = system
        .restore_state_key(
            &next_bytes,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &live_context(),
        )
        .unwrap();
    assert!(restored_next.anchor().is_none() && restored_next.reached_by().is_none());
    let next_actions = system
        .actions(noninitial, &mut live_context())
        .unwrap()
        .unwrap();
    let restored_actions = system
        .actions(&restored_next, &mut live_context())
        .unwrap()
        .unwrap();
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
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &live_context(),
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
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &live_context(),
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
    let refused = system.restore_state_key(
        &invalid,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &live_context(),
    );
    assert!(
        matches!(refused, Err(super::super::ModelRestoreError::Malformed(_))),
        "typed member range must be checked: {refused:?}"
    );
    let exhausted_bounds = test_bounds(Cancel::new());
    let stopped = system.restore_state_key(
        &next_bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &EvalContext::route_root(
            &exhausted_bounds,
            StorageLimits {
                pending_bytes: 0,
                builder_bytes: 0,
            },
            STORAGE_SETTINGS,
        ),
    );
    assert!(
        matches!(
            &stopped,
            Err(super::super::ModelRestoreError::Key(
                super::super::ModelKeyError::Stopped(record)
            )) if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                && record.bound == Some(0)
        ),
        "caller storage stop: {stopped:?}"
    );
    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let stopped = system.restore_state_key(
        &bytes,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &test_context(&test_bounds(cancel.clone())),
    );
    assert!(
        matches!(
            &stopped,
            Err(super::super::ModelRestoreError::Key(
                super::super::ModelKeyError::Stopped(record)
            )) if record.cause == fsl_foundation::stop_record::StopCause::Deadline
        ),
        "{stopped:?}"
    );
}

include!("transition_identity_memo_tests.rs");

/// The checked supports agree value by value, weight and probability.
fn assert_same_support(
    found: &[filament_checked::model::probabilistic::SupportValue],
    expected: &[filament_checked::model::probabilistic::SupportValue],
) {
    assert_eq!(found.len(), expected.len());
    for (found, expected) in found.iter().zip(expected) {
        assert!(super::same_values(
            std::slice::from_ref(&found.value().0),
            std::slice::from_ref(&expected.value().0),
        ));
        assert_eq!(found.weight(), expected.weight());
        assert_eq!(found.probability(), expected.probability());
    }
}
