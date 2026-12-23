// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202 native finite-horizon producer and independent replay controls.
use super::state_probabilistic_replay::copy_witness;
use crate::prob_world::{Model, Operation, World, BOOLEAN};
use crate::route::TestRoot;
use crate::statistical_witness_support::{copy_step, copy_witness_with_system};
use filament_exact::{Rational, Value};
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::analyze::{claim_identity, monitor_context};
use fsl_eval::simulation::model::ModelSystem;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    ExactProbLimits, ModelCheckLimits, ProbabilisticCounterexample, ProbabilityProductKey,
    ProbabilityWitnessError, ProbabilityWitnessReplay, TerminalValue,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn bounded_object_reference(
    reference: &filament_exact::ObjectReference,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_exact::ObjectReference {
    let universe = filament_exact::UniverseId::construct(
        reference.universe().root_type().clone(),
        bounds,
        storage,
    )
    .expect("the fixture universe fits route bounds");
    let object_type = reference
        .object_type()
        .checked_copy(bounds, storage)
        .expect("the fixture object type fits route bounds");
    let object = filament_exact::ObjectId::construct(
        reference.object().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("the fixture object identity fits route bounds");
    filament_exact::ObjectReference::construct(universe, object_type, object, bounds, storage)
        .expect("the fixture object reference fits route bounds")
}

const CLAIMS: &str = "
probabilistic Min using ev on M over (m: M::Msg) under every scheduler on origin
{ probability >= 0.8 [ eventually[0,2] holds(m.delivered) ] }
probabilistic Max using ev on M over (m: M::Msg) under every scheduler on origin
{ probability <= 0.9 [ eventually[0,2] holds(m.delivered) ] }
probabilistic WorkMin using ev on M over (m: M::Msg) under Even on origin
{ probability >= 0.875 [ eventually[0,2] holds(m.delivered) ] }
probabilistic WorkMax using ev on M over (m: M::Msg) under Even on origin
{ probability <= 0.8 [ eventually[0,2] holds(m.delivered) ] }
";
fn model(claims: &str) -> Model {
    let operation = |name| Operation {
        name,
        parameters: vec![("lost", BOOLEAN.to_owned())],
        modifies: vec!["delivered"],
        deletes: false,
    };
    Model {
        package: "test/bounded-replay",
        object: "Msg",
        population: "msgs",
        key: "m",
        integers: vec![],
        fields: vec![("delivered", BOOLEAN.to_owned())],
        operations: vec![operation("slow"), operation("fast")],
        body: format!(
            "\
pre Ready_slow using v on M::Msg::slow {{ not self.delivered }}
pre Ready_fast using v on M::Msg::fast {{ not self.delivered }}
post Sent_slow using v on M::Msg::slow {{ self.delivered = (not lost) }}
post Sent_fast using v on M::Msg::fast {{ self.delivered = (not lost) }}
random Msg::slow(lost) ~ {{ true: 1, false: 1 }};
random Msg::fast(lost) ~ {{ true: 1, false: 3 }};
workload Even on M {{ weight Msg::slow = 1; weight Msg::fast = 1; }}
{claims}"
        ),
        initial: serde_json::json!({"delivered": {"boolean": false}}),
    }
}

/// FR-201-AC-57's `Coin`: one coin whose `heads` is its initial value (tails
/// by default); a toss may land either way and is enabled only on tails.
fn coin(claims: &str) -> Model {
    Model {
        package: "test/coin-atom",
        object: "Coin",
        population: "coins",
        key: "c",
        integers: vec![],
        fields: vec![("heads", BOOLEAN.to_owned())],
        operations: vec![Operation {
            name: "toss",
            parameters: vec![("lands", BOOLEAN.to_owned())],
            modifies: vec!["heads"],
            deletes: false,
        }],
        body: format!(
            "\
pre Ready_toss using v on M::Coin::toss {{ not self.heads }}
post Tossed using v on M::Coin::toss {{ self.heads = lands }}
random Coin::toss(lands) ~ {{ true: 1, false: 1 }};
workload Even on M {{ weight Coin::toss = 1; }}
{claims}"
        ),
        initial: serde_json::json!({"heads": {"boolean": false}}),
    }
}

fn health(terminal_fault: bool) -> Model {
    let mut fixture = model(
        "probabilistic Min using ev on M over (m: M::Msg) under Even on origin
         { probability >= 0.9 [ always[0,2] holds(not m.delivered) ] }
         probabilistic Max using ev on M over (m: M::Msg) under Even on origin
         { probability <= 0.8 [ always[0,2] holds(not m.delivered) ] }",
    );
    fixture.body = fixture
        .body
        .replace("true: 1, false: 1", "true: 9, false: 1")
        .replace("true: 1, false: 3", "true: 9, false: 1")
        .replace(
            "pre Ready_fast using v on M::Msg::fast { not self.delivered }",
            "pre Ready_fast using v on M::Msg::fast { false }",
        );
    if terminal_fault {
        fixture
            .body
            .push_str("terminal Stop using v on M when { self.delivered };\n");
    }
    fixture
}

#[trace("TC-637", "FR-202-AC-23", "FR-201-AC-56")]
#[test]
fn bounded_always_health_replays_exact_rejecting_and_accepting_cylinders() {
    for scheduler in ["Even", "every scheduler"] {
        for terminal_fault in [false, true] {
            let mut fixture = health(terminal_fault);
            fixture.body = fixture
                .body
                .replace("under Even", &format!("under {scheduler}"));
            let world = World::new(&fixture);
            let rejecting = evidence(&world, "Min");
            assert_eq!(mass(&world, &rejecting), ratio(19, 100));
            assert_eq!(rejecting.scheduler.is_empty(), scheduler == "Even");
            let mut by_length = std::collections::BTreeMap::new();
            for path in &rejecting.paths {
                *by_length.entry(path.steps.len()).or_insert(0) += 1;
            }
            assert_eq!(by_length, [(1, 1), (2, 1)].into_iter().collect());
            let accepting = evidence(&world, "Max");
            assert_eq!(mass(&world, &accepting), ratio(81, 100));
            assert!(accepting.paths.iter().all(|path| path.steps.len() == 2));
            let mut equal = copy_witness(&world, &rejecting);
            equal.paths.retain(|path| path.steps.len() == 1);
            equal.scheduler.retain(|(key, _)| key == &equal.initial_key);
            assert!(matches!(
                replay(&world, &equal, &ExactProbLimits::default(), &Cancel::new()),
                Ok(ProbabilityWitnessReplay::Parity)
            ));
            let mut model_only = copy_witness(&world, &rejecting);
            let system = ModelSystem::new(
                world.subject().simulation,
                &mut crate::route::TestRoot::new().exec(),
            )
            .unwrap();
            model_only.initial_key = fsl_replay::model_state_product_key(
                model_only.binding.as_ref(),
                &system
                    .state_key(
                        &model_only.initial,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec(),
                    )
                    .unwrap()
                    .0,
            )
            .unwrap();
            no_token(&world, &model_only);
            let mut continued = copy_witness(&world, &rejecting);
            let first = continued
                .paths
                .iter_mut()
                .find(|path| path.steps.len() == 1)
                .unwrap();
            let mut accepting_copy = copy_witness(&world, &accepting);
            first.steps.push(accepting_copy.paths[0].steps.remove(1));
            no_token(&world, &continued);
        }
    }
}

#[trace("TC-637", "FR-202-AC-14", "FR-202-AC-16")]
#[test]
fn bounded_always_zero_and_terminal_closure_replay_without_fabricated_steps() {
    for (horizon, initial, terminal, comparison) in [
        (0, false, false, "<="),
        (0, true, false, ">="),
        (2, false, true, ">="),
    ] {
        let claim = format!("probabilistic Zero using ev on M over (m: M::Msg) under every scheduler on origin {{ probability {comparison} 0.5 [ always[0,{horizon}] holds(not m.delivered) ] }}");
        let mut fixture = model(&claim);
        fixture.initial["delivered"] = serde_json::json!({"boolean":initial});
        if terminal {
            fixture.body = fixture.body.replace("not self.delivered", "false");
            fixture
                .body
                .push_str("terminal Stop using v on M when { true };\n");
        }
        let world = World::new(&fixture);
        let witness = evidence(&world, "Zero");
        assert_eq!(mass(&world, &witness), ratio(1, 1));
        assert_eq!(witness.paths.len(), 1);
        assert!(witness.paths[0].steps.is_empty());
        assert!(witness.scheduler.is_empty());
    }
}
fn ratio(a: i64, b: i64) -> Rational {
    fixture_rational(a, b)
}
fn evidence(world: &World, claim: &str) -> ProbabilisticCounterexample {
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request(claim, ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let record = records.first().unwrap();
    assert!(matches!(
        record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    assert!(record.exact_probabilistic.is_none());
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .expect("accepted replay retains path evidence")
        .evidence();
    copy_witness(world, witness)
}
fn replay(
    world: &World,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let subject = world.checker();
    subject.replay_witness(&witness.item, witness, limits, cancel)
}
fn mass(world: &World, witness: &ProbabilisticCounterexample) -> Rational {
    match replay(world, witness, &ExactProbLimits::default(), &Cancel::new()).unwrap() {
        ProbabilityWitnessReplay::Reproduced(token) => {
            token.mass().expect("replayed path-set mass").fixture_copy()
        }
        ProbabilityWitnessReplay::Parity => panic!("expected reproduced bounded refutation"),
    }
}
fn no_token(world: &World, witness: &ProbabilisticCounterexample) {
    match replay(world, witness, &ExactProbLimits::default(), &Cancel::new()) {
        Ok(ProbabilityWitnessReplay::Parity) | Err(ProbabilityWitnessError::Refused) => {}
        other => panic!("expected parity or a malformed-witness refusal, got {other:?}"),
    }
}
#[trace("TC-637", "FR-202-AC-12", "FR-202-AC-13")]
#[test]
fn cyclic_model_has_finite_debt_products_and_replays_both_bounds_and_workload() {
    let world = World::new(&model(CLAIMS));
    for (claim, expected) in [
        ("Min", ratio(1, 4)),
        ("Max", ratio(15, 16)),
        ("WorkMin", ratio(9, 64)),
    ] {
        let witness = evidence(&world, claim);
        assert_eq!(mass(&world, &witness), expected);
        assert_eq!(mass(&world, &witness), expected);
        if claim == "Min" {
            let path = &witness.paths[0];
            assert_eq!(path.steps.len(), 2);
            let system = ModelSystem::new(
                world.subject().simulation,
                &mut crate::route::TestRoot::new().exec(),
            )
            .unwrap();
            assert_eq!(
                system
                    .state_key(
                        &witness.initial,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec(),
                    )
                    .unwrap()
                    .0,
                system
                    .state_key(
                        &path.steps[0].post,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &TestRoot::new().exec(),
                    )
                    .unwrap()
                    .0
            );
            assert_ne!(witness.initial_key, path.steps[0].post_key);
            assert_eq!(witness.scheduler.len(), 2);
        }
    }
    let witness = evidence(&world, "WorkMax");
    assert!(witness.scheduler.is_empty());
    assert!(fixture_less(&ratio(4, 5), &mass(&world, &witness)));
}
#[trace("FR-202-AC-15", "FR-202-AC-50")]
#[test]
fn qsl4565_bounded_profile_refuses_an_unsupported_resolution_marker() {
    let world = World::new(&model(CLAIMS));
    let witness = evidence(&world, "Min");
    assert_eq!(witness.paths.len(), 1);
    assert_eq!(mass(&world, &witness), ratio(1, 4));
    assert!(witness.paths[0]
        .steps
        .iter()
        .all(|step| step.resolved.is_none()));
    let mut marked = witness;
    let step = &mut marked.paths[0].steps[0];
    step.resolved = Some(step.post_key.clone());
    assert!(matches!(
        replay(&world, &marked, &ExactProbLimits::default(), &Cancel::new()),
        Err(ProbabilityWitnessError::Refused)
    ));
}

#[trace("FR-202-AC-12", "FR-202-AC-15", "FR-202-AC-50")]
#[test]
fn qsl4565_distinct_truthful_draws_to_one_post_keep_their_combined_mass() {
    let mut fixture = model(
        "probabilistic Certain using ev on M over (m: M::Msg) under every scheduler on origin \
         { probability <= 0.9 [ eventually[0,1] holds(m.delivered) ] }\n",
    );
    fixture.body = fixture
        .body
        .replace("self.delivered = (not lost)", "self.delivered = true");
    let world = World::new(&fixture);
    let witness = evidence(&world, "Certain");
    let [first, second] = witness.paths.as_slice() else {
        panic!("the two actual draws each retain their cylinder");
    };
    assert_eq!(first.steps.len(), 1);
    assert_eq!(second.steps.len(), 1);
    assert_eq!(first.steps[0].post_key, second.steps[0].post_key);
    assert!(!fsl_eval::simulation::model::same_values(
        first.steps[0].draw.as_deref().unwrap(),
        second.steps[0].draw.as_deref().unwrap(),
    ));
    assert_eq!(mass(&world, &witness), ratio(1, 1));
}

#[trace("TC-637", "FR-202-AC-13", "FR-202-AC-15")]
#[test]
fn full_key_source_and_semantic_cylinder_mutations_never_reproduce() {
    let world = World::new(&model(CLAIMS));
    let original = evidence(&world, "Min");
    let mut changed = copy_witness(&world, &original);
    changed.paths[0].steps[0].post_key = original.initial_key.clone();
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    changed.initial_key = ProbabilityProductKey::from_canonical_bytes(b"null".to_vec());
    no_token(&world, &changed);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let mut changed = copy_witness(&world, &original);
    changed.initial_key = fsl_replay::model_state_product_key(
        original.binding.as_ref(),
        &system
            .state_key(
                &original.initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .unwrap()
            .0,
    )
    .unwrap();
    no_token(&world, &changed);
    let accepting = evidence(&world, "Max");
    let mut changed = copy_witness(&world, &original);
    changed.paths[0].steps[0].post = accepting.paths[0].steps[0].post.clone();
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    let mut accepting_copy = copy_witness(&world, &accepting);
    changed.paths[0].steps[0].transition = accepting_copy.paths[0].steps[0].transition.take();
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    changed.binding = None;
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    changed.paths[0].steps[0].draw = Some(vec![Value::Boolean(false)]);
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    changed.paths[0].steps[0]
        .action
        .as_mut()
        .unwrap()
        .operation
        .push_str("-disabled");
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    let mut duplicate = copy_witness(&world, &original);
    changed.paths.push(duplicate.paths.remove(0));
    no_token(&world, &changed);
    let mut changed = copy_witness(&world, &original);
    changed.paths[0].steps.pop();
    no_token(&world, &changed);
    for source in [
        CLAIMS.replace(">= 0.8", ">= 0.7"),
        CLAIMS.replace("[0,2]", "[0,3]"),
        CLAIMS.replace("probabilistic Min ", "probabilistic Renamed "),
    ] {
        let other = World::new(&model(&source));
        no_token(&other, &original);
    }
}
#[trace("TC-637", "FR-202-AC-14")]
#[test]
fn zero_horizon_and_terminal_false_extension_need_no_model_steps() {
    for (initial, comparison, threshold) in [(true, "<=", "0.5"), (false, ">=", "0.5")] {
        let opposite = if initial { ">=" } else { "<=" };
        let claim = format!("probabilistic Zero using ev on M over (m: M::Msg) under every scheduler on origin {{ probability {comparison} {threshold} [ eventually[0,0] holds(m.delivered) ] }}\nprobabilistic Opposite using ev on M over (m: M::Msg) under every scheduler on origin {{ probability {opposite} 0.5 [ eventually[0,0] holds(m.delivered) ] }}");
        let mut fixture = model(&claim);
        fixture.initial["delivered"] = serde_json::json!({"boolean":initial});
        let world = World::new(&fixture);
        let witness = evidence(&world, "Zero");
        assert_eq!(witness.paths.len(), 1);
        assert!(witness.paths[0].steps.is_empty());
        assert!(witness.scheduler.is_empty());
        assert_eq!(mass(&world, &witness), ratio(1, 1));
        let mut wrong_verdict = witness;
        wrong_verdict.item = claim_identity(world.claim("Opposite")).unwrap();
        rekey(&world, "Opposite", &mut wrong_verdict);
        assert!(matches!(
            replay(
                &world,
                &wrong_verdict,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Ok(ProbabilityWitnessReplay::Parity)
        ));
    }
    let mut fixture = model("probabilistic Leaf using ev on M over (m: M::Msg) under every scheduler on origin { probability >= 0.5 [ eventually[0,2] holds(m.delivered) ] }");
    fixture
        .body
        .push_str("terminal Stop using v on M when { true };\n");
    fixture.body = fixture.body.replace("not self.delivered", "false");
    let world = World::new(&fixture);
    let witness = evidence(&world, "Leaf");
    assert!(witness.paths[0].steps.is_empty());
    assert_eq!(mass(&world, &witness), ratio(1, 1));
}

#[trace("TC-637", "FR-202-AC-15")]
#[test]
fn insufficient_missing_and_equal_mass_are_parity_not_refutations() {
    let world = World::new(&model(CLAIMS));
    let mut witness = evidence(&world, "Max");
    witness.paths.truncate(1);
    witness
        .scheduler
        .retain(|(key, _)| key == &witness.initial_key);
    assert!(matches!(
        replay(
            &world,
            &witness,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    // Keep a consistent policy while removing every represented cylinder.
    witness.paths.clear();
    witness.scheduler.clear();
    assert!(matches!(
        replay(
            &world,
            &witness,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let min = evidence(&world, "Min");
    let equal_world = World::new(&model(&CLAIMS.replace(">= 0.8", ">= 0.75")));
    let mut equal = min;
    equal.item = claim_identity(equal_world.claim("Min")).unwrap();
    // Keys include package and occurrence identity, so derive fresh keys by
    // replaying the same real semantic actions against the new checked item.
    rekey(&equal_world, "Min", &mut equal);
    assert!(matches!(
        replay(
            &equal_world,
            &equal,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
}

fn rekey(world: &World, name: &str, witness: &mut ProbabilisticCounterexample) {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::automaton::QualifiedBoundedMonitor;
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let claim = world.claim(name);
    let root = TestRoot::new();
    let binding = crate::prob_world::fixture_claim_binding(&system, claim);
    let reference = binding.as_ref().map(|binding| &binding.reference);
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim.form()
    else {
        panic!("formula")
    };
    let context = monitor_context(claim, reference).unwrap();
    let evaluator_formula = formula.formula();
    let mut monitor = QualifiedBoundedMonitor::new(evaluator_formula, &context, 1000).unwrap();
    let predicate = formula.condition(monitor.atom().index()).unwrap();
    let read = |state| {
        matches!(
            system
                .state_predicates(state, &[(predicate, reference)], &mut root.exec())
                .unwrap()
                .first(),
            Some(fsl_eval::simulation::model::PredicateReading::True)
        )
    };
    let key = |state, control, monitor: &QualifiedBoundedMonitor| {
        fsl_replay::formula_product_key_with_budget(
            reference,
            &system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec(),
                )
                .unwrap()
                .0,
            Some(&monitor.key(control).unwrap()),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &root.exec(),
        )
        .unwrap()
    };
    let fixture = FixtureContext::new();
    witness.binding = reference
        .map(|reference| bounded_object_reference(reference, fixture.bounds(), fixture.storage()));
    witness.scheduler.clear();
    let mut scheduler = std::collections::BTreeMap::new();
    for path in &mut witness.paths {
        let mut control = monitor.start(read(&witness.initial)).unwrap();
        let mut previous = key(&witness.initial, control, &monitor);
        witness.initial_key = previous.clone();
        for step in &mut path.steps {
            scheduler.insert(previous, step.choice.clone());
            control = monitor.step(control, read(&step.post)).unwrap();
            step.post_key = key(&step.post, control, &monitor);
            previous = step.post_key.clone();
        }
    }
    witness.scheduler = scheduler
        .into_iter()
        .map(|(key, action)| {
            (
                key,
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
            )
        })
        .collect();
}

#[trace("TC-637", "FR-202-AC-16")]
#[test]
fn cancellation_and_configured_native_limits_never_return_a_token() {
    use filament_exact::{CancelCause, StorageClass};
    use fsl_replay::{ExactProbBuildIssue, ExactProbabilityGraphError, ModelCheckLimit};
    for fixture in [model(CLAIMS), health(false)] {
        let world = World::new(&fixture);
        let witness = evidence(&world, "Min");
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let context = FixtureContext::new().with_cancel(cancel);
        assert!(matches!(
            replay(
                &world,
                &witness,
                &ExactProbLimits::default(),
                context.bounds().cancel()
            ),
            Err(ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::Cancelled(CancelCause::Requested)
            ))
        ));
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_states = 0;
        assert!(matches!(
            replay(&world, &witness, &limits, &Cancel::new()),
            Err(ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::LimitReached
            ))
        ));
        let mut limits = ExactProbLimits::default();
        limits.model.limits.max_transitions = 0;
        assert!(matches!(
            replay(&world, &witness, &limits, &Cancel::new()),
            Err(ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::EdgeLimitReached
            ))
        ));
        let mut limits = ExactProbLimits::default();
        limits.document.storage_bytes = 0;
        let result = replay(&world, &witness, &limits, &Cancel::new());
        assert!(
            matches!(
                &result,
                Err(ProbabilityWitnessError::Build(issue))
                    if matches!(issue.as_ref(), ExactProbBuildIssue::Expansion(stop)
                        if matches!(
                            stop.limit(),
                            Some(fsl_eval::simulation::ExpansionLimit::Storage(StorageClass::Builder))
                        ))
            ),
            "zero-storage replay must preserve the typed builder storage stop: {result:?}"
        );
        let limits = ExactProbLimits {
            max_rational_bits: 1,
            ..ExactProbLimits::default()
        };
        assert!(matches!(
            replay(&world, &witness, &limits, &Cancel::new()),
            Err(ProbabilityWitnessError::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                ..
            })
        ));
    }
}

#[trace("TC-637", "FR-202-AC-16")]
#[test]
fn deadline_cancellation_has_no_truth_or_evidence() {
    use filament_exact::CancelCause;
    for fixture in [model(CLAIMS), health(false)] {
        let world = World::new(&fixture);
        let witness = evidence(&world, "Min");
        assert!(matches!(
            replay(
                &world,
                &witness,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Ok(ProbabilityWitnessReplay::Reproduced(_))
        ));
        let context = FixtureContext::new().with_deadline();
        assert!(matches!(
            replay(
                &world,
                &witness,
                &ExactProbLimits::default(),
                context.bounds().cancel()
            ),
            Err(ProbabilityWitnessError::Graph(
                fsl_replay::ExactProbabilityGraphError::Cancelled(CancelCause::Deadline)
            ))
        ));
    }
}

#[trace("TC-637", "FR-202-AC-12", "FR-202-AC-15")]
#[test]
fn all_workload_first_hit_cylinders_have_exact_mass_fifty_five_over_sixty_four() {
    let world = World::new(&model(CLAIMS));
    let failures = evidence(&world, "WorkMin");
    assert_eq!(mass(&world, &failures), ratio(9, 64));
    assert_eq!(failures.paths.len(), 4);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let mut accepting = copy_witness(&world, &failures);
    accepting.item = claim_identity(world.claim("WorkMax")).unwrap();
    accepting.paths.clear();
    let fixture = FixtureContext::new();
    let identity_limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    for path in &failures.paths {
        for length in 0..path.steps.len() {
            let state = if length == 0 {
                &failures.initial
            } else {
                &path.steps[length - 1].post
            };
            let identity = path.steps[length].action.as_ref().unwrap();
            let action = system
                .actions(state, &mut TestRoot::new().exec())
                .unwrap()
                .unwrap()
                .into_iter()
                .find(|action| &action.identity == identity)
                .unwrap();
            let draw = action
                .draws
                .into_iter()
                .find(|draw| matches!(draw.random.as_slice(), [Value::Boolean(false)]))
                .unwrap();
            let (transition, post) = draw.successors.into_iter().next().unwrap();
            let mut steps = path.steps[..length]
                .iter()
                .map(|step| copy_step(&system, step, &fixture))
                .collect::<Vec<_>>();
            steps.push(fsl_replay::ProbabilityWitnessStep {
                choice: fsl_replay::ProductAction::Identity(
                    fsl_replay::Schedule::of(&system, identity).unwrap(),
                ),
                action: Some(
                    system
                        .clone_scheduled_identity_within(
                            identity,
                            identity_limits,
                            fixture.bounds(),
                            fixture.storage(),
                        )
                        .expect("the scheduled identity is admitted"),
                ),
                transition: Some(transition),
                draw: Some(draw.random),
                post,
                post_key: failures.initial_key.clone(),
                resolved: None,
                elapsed: ratio(0, 1),
            });
            if !accepting.paths.iter().any(|previous| {
                previous.steps.len() == steps.len()
                    && previous.steps.iter().zip(&steps).all(|(a, b)| {
                        a.action == b.action
                            && a.transition == b.transition
                            && a.draw
                                .as_deref()
                                .zip(b.draw.as_deref())
                                .is_some_and(|(a, b)| {
                                    fsl_eval::simulation::model::same_values(a, b)
                                })
                    })
            }) {
                accepting
                    .paths
                    .push(fsl_replay::ProbabilityWitnessPath { steps });
            }
        }
    }
    rekey(&world, "WorkMax", &mut accepting);
    accepting.scheduler.clear();
    assert_eq!(accepting.paths.len(), 6);
    assert_eq!(mass(&world, &accepting), ratio(55, 64));
    let mut duplicated = copy_witness(&world, &accepting);
    duplicated.paths.push(accepting.paths.remove(0));
    assert!(matches!(
        replay(
            &world,
            &duplicated,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
}

#[trace("TC-637", "FR-202-AC-16")]
#[test]
fn adapter_exhaustion_preserves_incomplete_without_accepted_evidence() {
    use fsl_replay::IncompleteCause;
    for fixture in [model(CLAIMS), health(false)] {
        let world = World::new(&fixture);
        for budget in [
            "paths",
            "states",
            "transitions",
            "value",
            "storage",
            "expansion",
        ] {
            let mut request = world.request("Min", ModelCheckLimits::default());
            let mut value = crate::route::value_limits();
            match budget {
                "paths" => request.limits.max_witness_paths = 0,
                "states" => request.limits.model.limits.max_states = 0,
                "transitions" => request.limits.model.limits.max_transitions = 0,
                "value" => value = crate::counter::ZERO,
                "storage" => request.limits.document.storage_bytes = 0,
                "expansion" => request.subject.simulation.limits.expansion.max_candidates = 0,
                _ => unreachable!(),
            }
            let record = {
                let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                    fsl_analyze::analyze::DeadlineSupply::Unbounded,
                );
                let mut output_admission =
                    crate::analyze_cli_support::output_admission_for_limits(&output_limits);
                analyze_items(
                    &Engines::fsl().unwrap(),
                    vec![exact_probabilistic_item(
                        RequestIndex::new(0),
                        request,
                        value,
                    )],
                    &Cancel::new(),
                    &crate::route::TestRoot::new().exec(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared analysis output allowance admits this request")
            }
            .remove(0);
            assert!(record.terminal().is_some(), "{budget}: {record:?}");
            assert!(
                matches!(
                    record.terminal().unwrap().value(),
                    TerminalValue::Incomplete(IncompleteCause::Stopped { .. })
                ),
                "{budget}: {:?}",
                record.terminal().unwrap().value()
            );
            assert!(record.probabilistic_counterexample.is_none(), "{budget}");
            assert!(record.exact_probabilistic.is_none(), "{budget}");
        }
    }
}

#[trace("TC-637", "FR-202-AC-14", "FR-202-AC-15")]
#[test]
fn a_decided_initial_path_cannot_continue_and_policy_keys_keep_horizons_distinct() {
    let world = World::new(&model(CLAIMS));
    let mut failure = evidence(&world, "Min");
    let zero_source = "probabilistic Zero using ev on M over (m: M::Msg) under every scheduler on origin { probability <= 0.5 [ eventually[0,0] holds(m.delivered) ] }";
    let mut fixture = model(zero_source);
    fixture.initial["delivered"] = serde_json::json!({"boolean":true});
    let zero = World::new(&fixture);
    let mut extended = evidence(&zero, "Zero");
    extended.paths[0]
        .steps
        .push(failure.paths[0].steps.remove(0));
    assert!(matches!(
        replay(
            &zero,
            &extended,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Parity)
    ));
    let source = CLAIMS.replace(">= 0.8", ">= 0.9");
    let varying = World::new(&model(&source));
    let mut witness = evidence(&varying, "Min");
    let system = ModelSystem::new(
        varying.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let state = &witness.paths[0].steps[0].post;
    let action = system
        .actions(state, &mut TestRoot::new().exec())
        .unwrap()
        .unwrap()
        .into_iter()
        .find(|action| {
            witness.paths[0].steps[1]
                .action
                .as_ref()
                .is_some_and(|identity| action.identity != *identity)
        })
        .unwrap();
    let draw = action
        .draws
        .into_iter()
        .find(|draw| matches!(draw.random.as_slice(), [Value::Boolean(true)]))
        .unwrap();
    let (transition, post) = draw.successors.into_iter().next().unwrap();
    let step = &mut witness.paths[0].steps[1];
    step.choice = fsl_replay::ProductAction::Identity(
        fsl_replay::Schedule::of(&system, &action.identity).unwrap(),
    );
    step.action = Some(action.identity);
    step.draw = Some(draw.random);
    step.transition = Some(transition);
    step.post = post;
    rekey(&varying, "Min", &mut witness);
    assert_eq!(witness.scheduler.len(), 2);
    assert_ne!(witness.scheduler[0].1, witness.scheduler[1].1);
    assert_eq!(mass(&varying, &witness), ratio(1, 8));
}

#[trace("TC-637", "FR-202-AC-16")]
#[test]
fn interval_bounds_and_precision_budget_cannot_be_cast_into_bounded_refutations() {
    for fixture in [model(CLAIMS), health(false)] {
        let world = World::new(&fixture);
        for precision_budget in [false, true] {
            let mut request = world.request("Min", ModelCheckLimits::default());
            request.limits.max_rational_bits = 1;
            if precision_budget {
                request.limits.precision_bits = 1;
                request.limits.max_precision_bits = 1;
            }
            let record = {
                let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                    fsl_analyze::analyze::DeadlineSupply::Unbounded,
                );
                let mut output_admission =
                    crate::analyze_cli_support::output_admission_for_limits(&output_limits);
                analyze_items(
                    &Engines::fsl().unwrap(),
                    vec![exact_probabilistic_item(
                        RequestIndex::new(0),
                        request,
                        crate::route::value_limits(),
                    )],
                    &Cancel::new(),
                    &crate::route::TestRoot::new().exec(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared analysis output allowance admits this request")
            }
            .remove(0);
            if precision_budget {
                assert!(matches!(
                    record.terminal().unwrap().value(),
                    TerminalValue::Incomplete(fsl_replay::IncompleteCause::PrecisionBudget { .. })
                ));
            } else {
                // FR-202-AC-16 forbids a reproduced token for Bounds; the run stops at
                // the rational budget, which is `incomplete` naming it.
                assert!(matches!(
                    record.terminal().unwrap().value(),
                    TerminalValue::Incomplete(fsl_replay::IncompleteCause::Stopped { stop })
                        if stop.setting == Some(fsl_replay::ModelCheckLimit::ExactProbMaxRationalBits.setting())
                            && stop.bound == Some(1)
                ));
            }
            assert!(record.probabilistic_counterexample.is_none());
            assert!(record.exact_probabilistic.is_none());
        }
    }
}

#[trace("TC-637", "FR-202-AC-13")]
#[test]
fn one_admitted_over_binding_uses_the_actual_s3_parameter_node() {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use fsl_eval::automaton::{ContextBinding, QualifiedBoundedMonitor};
    let world = World::with_universe(&model(CLAIMS), &["m", "other"]);
    let mut request = world.request("Min", ModelCheckLimits::default());
    request.subject.simulation.universes[0]
        .keys
        .retain(|key| key == "m");
    let system = ModelSystem::new(
        request.subject.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let subject = world.checker_with(fsl_replay::ProbabilitySubjectInput {
        universes: request.subject.simulation.universes.clone(),
        ..world.subject_input()
    });
    let record = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                request,
                crate::route::value_limits(),
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    }
    .remove(0);
    assert!(matches!(
        record.terminal().unwrap().value(),
        TerminalValue::Refuted
    ));
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap()
        .evidence();
    assert!(matches!(
        subject.replay_witness(
            &witness.item,
            witness,
            &ExactProbLimits::default(),
            &Cancel::new()
        ),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
    let claim = world.claim("Min");
    let parameter = claim.over().unwrap().2.unwrap();
    let context = monitor_context(claim, witness.binding.as_ref()).unwrap();
    let [actual] = context.binding.as_slice() else {
        panic!("one admitted binding");
    };
    assert_eq!(&actual.parameter, parameter);
    assert!(
        matches!(&actual.value, fsl_eval::automaton::ContextBindingValue::Instance(key) if key == "m")
    );
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = &claim.form()
    else {
        panic!("bounded formula")
    };
    for binding in [
        ContextBinding::instance(witness.item.node().clone(), "m"),
        ContextBinding::instance(parameter.clone(), "other"),
    ] {
        let mut altered = context.clone();
        altered.binding = vec![binding];
        let evaluator_formula = formula.formula();
        let mut monitor = QualifiedBoundedMonitor::new(evaluator_formula, &altered, 1000).unwrap();
        let root = monitor.start(false).unwrap();
        let mut counterfeit = copy_witness_with_system(&system, witness);
        counterfeit.initial_key = fsl_replay::formula_product_key_with_budget(
            witness.binding.as_ref(),
            &system
                .state_key(
                    &witness.initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &TestRoot::new().exec(),
                )
                .unwrap()
                .0,
            Some(&monitor.key(root).unwrap()),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &TestRoot::new().exec(),
        )
        .unwrap();
        assert!(matches!(
            subject.replay_witness(
                &counterfeit.item,
                &counterfeit,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Err(ProbabilityWitnessError::Refused)
        ));
    }
}

#[trace("TC-637", "FR-202-AC-15", "FR-202-AC-16")]
#[test]
fn an_exact_engine_value_cannot_settle_refuted_after_bounded_replay_disagrees() {
    use fsl_analyze::analyze::exact_probabilistic_item_witness_tampered;
    use fsl_replay::InconclusiveCause;
    let world = World::new(&model(CLAIMS));
    for duplicate in [true, false] {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item_witness_tampered(
            RequestIndex::new(0),
            world.request("Min", ModelCheckLimits::default()),
            |witness| {
                if duplicate {
                    let mut copied = copy_witness(&world, witness);
                    witness.paths.push(copied.paths.remove(0));
                } else {
                    witness.paths[0].steps[0]
                        .action
                        .as_mut()
                        .unwrap()
                        .operation
                        .push_str("-disabled");
                }
            },
            crate::route::value_limits(),
        );
        let record = {
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &Engines::fsl().unwrap(),
                vec![item],
                &Cancel::new(),
                &crate::route::TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0);
        if duplicate {
            assert!(matches!(
                record.terminal().unwrap().value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
            ));
        } else {
            assert!(matches!(
                record.terminal().unwrap().value(),
                TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
            ));
        }
        assert!(record.probabilistic_counterexample.is_none());
        assert!(record.exact_probabilistic.is_none());
    }
}

#[trace("TC-3196", "FR-202-AC-40")]
#[test]
fn an_unwindowed_atom_claim_replays_exactly_as_eventually_at_horizon_zero() {
    let mut outcomes = Vec::new();
    for spelling in ["holds(c.heads)", "eventually[0,0] holds(c.heads)"] {
        let claims = format!(
            "probabilistic AtLeast using ev on M over (c: M::Coin) under every scheduler on origin {{ probability >= 0.5 [ {spelling} ] }}\n\
             probabilistic AtMost using ev on M over (c: M::Coin) under every scheduler on origin {{ probability <= 0.5 [ {spelling} ] }}"
        );
        let tails = World::new(&coin(&claims));
        let mut heads_model = coin(&claims);
        heads_model.initial["heads"] = serde_json::json!({"boolean": true});
        let heads = World::new(&heads_model);

        // Step 1: the tails state rejects at position 0.
        let witness = evidence(&tails, "AtLeast");
        assert_eq!(witness.paths.len(), 1);
        assert!(witness.paths[0].steps.is_empty());
        assert!(witness.scheduler.is_empty());
        let refuted = mass(&tails, &witness);
        assert_eq!(refuted, ratio(1, 1));
        assert_eq!(mass(&tails, &witness), refuted);

        // Step 2: the same empty path, rebuilt for the opposite claim, is parity.
        let mut opposite = copy_witness(&tails, &witness);
        opposite.item = claim_identity(tails.claim("AtMost")).unwrap();
        rekey(&tails, "AtMost", &mut opposite);
        assert!(matches!(
            replay(
                &tails,
                &opposite,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Ok(ProbabilityWitnessReplay::Parity)
        ));

        // FR-202-AC-13: offered unchanged for the at-most claim, the step 1
        // counterexample is not reusable.
        let subject = tails.checker();
        let at_most = claim_identity(tails.claim("AtMost")).unwrap();
        let reused = subject.replay_witness(
            &at_most,
            &witness,
            &ExactProbLimits::default(),
            &Cancel::new(),
        );
        assert!(
            matches!(reused, Err(ProbabilityWitnessError::Refused)),
            "{reused:?}"
        );

        // Step 3: the heads state offered over the tails subject is refused.
        let accepting = evidence(&heads, "AtMost");
        let mut forged = witness;
        forged.initial = accepting.initial.clone();
        forged.initial_key = accepting.initial_key.clone();
        no_token(&tails, &forged);

        // Step 4: the heads fixture refutes the at-most claim with an empty path.
        assert!(accepting.paths[0].steps.is_empty());
        let heads_mass = mass(&heads, &accepting);
        assert_eq!(heads_mass, ratio(1, 1));
        outcomes.push((refuted, heads_mass));
    }
    assert_eq!(outcomes[0], outcomes[1]);
}

fn proof_document(world: &World, claim: &str) -> Vec<u8> {
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                world.request(claim, ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            &Cancel::new(),
            &crate::route::TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let terminal = records[0].terminal().expect("a settled claim");
    assert!(
        matches!(terminal.value(), TerminalValue::Proved { .. }),
        "{:?}",
        terminal.value()
    );
    terminal
        .exact_certificate_document()
        .expect("a proof carries its document")
        .to_vec()
}

fn check_document(
    world: &World,
    claim: &str,
    bytes: &[u8],
) -> fsl_replay::ExactProbabilityCertificateCheck {
    let subject = world.checker();
    let item = claim_identity(world.claim(claim)).unwrap();
    let limits = fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
    subject
        .check_document(
            world.package.checked().probabilistic_model().claims(),
            &item,
            bytes,
            limits,
            &Cancel::new(),
        )
        .unwrap()
}

#[trace("TC-3195", "FR-201-AC-57")]
#[test]
fn an_unwindowed_atom_claim_is_proved_exactly_as_eventually_at_horizon_zero() {
    // (initial value, claim operator, expected value, expected side, targets)
    for (heads, operator, value, at_least, targets) in [
        (false, "<=", 0_i64, false, 0_usize),
        (true, ">=", 1, true, 1),
    ] {
        let mut shapes = Vec::new();
        for spelling in ["holds(c.heads)", "eventually[0,0] holds(c.heads)"] {
            let claims = format!(
                "probabilistic Atom using ev on M over (c: M::Coin) under every scheduler on origin {{ probability {operator} 0.5 [ {spelling} ] }}"
            );
            let mut fixture = coin(&claims);
            fixture.initial["heads"] = serde_json::json!({"boolean": heads});
            let world = World::new(&fixture);
            let bytes = proof_document(&world, "Atom");
            let document: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(
                document["objective"]["profile"],
                "filament.probability-objective/reachability/v1"
            );
            assert_eq!(document["kind"], "exact");
            assert_eq!(
                document["objective"]["targets"].as_array().unwrap().len(),
                targets
            );
            let values = document["values"].as_array().unwrap();
            assert_eq!(values.len(), 1);
            assert_eq!(
                values[0]["value"],
                serde_json::json!({"numerator": value.to_string(), "denominator": "1"})
            );
            assert_eq!(document["ranking"].as_array().unwrap()[0]["rank"], 0);
            let fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted) =
                check_document(&world, "Atom", &bytes)
            else {
                panic!("the atom document is accepted");
            };
            assert_eq!(accepted.value(), &ratio(value, 1));
            assert_eq!(
                accepted.side(),
                if at_least {
                    fsl_replay::ProbabilityBoundSide::AtLeast
                } else {
                    fsl_replay::ProbabilityBoundSide::AtMost
                }
            );
            // The initial value replaced by 1/2 fails at the initial key.
            let mut changed = document.clone();
            changed["values"][0]["value"] =
                serde_json::json!({"numerator": "1", "denominator": "2"});
            let changed = serde_json::to_vec(&changed).unwrap();
            let rejected = check_document(&world, "Atom", &changed);
            let fsl_replay::ExactProbabilityCertificateCheck::Rejected(rejection) = rejected else {
                panic!("a changed initial value is rejected");
            };
            assert_eq!(
                rejection.rule,
                fsl_replay::ProbabilityCertificateRule::InequalityFails
            );
            let parsed = fsl_replay::read_probability_proof_document(
                &bytes,
                fsl_replay::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default()),
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(
                rejection.at,
                fsl_replay::ProbabilityCertificateLocus::ProductState(
                    parsed.document().values[0].state.clone()
                ),
                "the rejection is located at the initial key"
            );
            shapes.push((
                document["objective"]["optimization"].clone(),
                document["objective"]["targets"].as_array().unwrap().len(),
                values[0]["value"].clone(),
                document["ranking"][0]["rank"].clone(),
            ));
        }
        assert_eq!(shapes[0], shapes[1]);
    }
}
