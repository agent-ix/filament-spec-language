// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct infinite-trace state-event witnesses use independent native replay.
use crate::route::TestRoot;
use crate::prob_world::{self, Operation, World};
use filament_exact::{Cancel, Rational};
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_analyze::analyze::{claim_binding, claim_identity};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_foundation::RequestIndex;
use fsl_replay::{
    ExactProbLimits, ModelCheckLimits, ProbabilisticCounterexample, ProbabilityWitnessError,
    ProbabilityWitnessPath, ProbabilityWitnessReplay, ProbabilityWitnessStep, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_integer_value, fixture_rational, FixtureCheckedCopy, FixtureContext};
use ix_trace_rs::trace;

fn ratio(a: i64, b: i64) -> Rational {
    fixture_rational(a, b)
}

pub(crate) fn copy_step(
    system: &ModelSystem<'_>,
    step: &ProbabilityWitnessStep,
    fixture: &FixtureContext,
) -> ProbabilityWitnessStep {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    ProbabilityWitnessStep {
        choice: step.choice.clone(),
        action: step.action.as_ref().map(|action| {
            system.clone_scheduled_identity_within(action, identity, bounds, storage)
                .expect("the scheduled identity copies within fixture limits")
        }),
        transition: step.transition.as_ref().map(|transition| {
            system.clone_transition_within(transition, identity, bounds, storage)
                .expect("the transition copies within fixture limits")
        }),
        draw: step.draw.as_ref().map(|draw| {
            draw.iter().map(|value| value.checked_copy(bounds, storage)
                .expect("the drawn value copies within fixture limits")).collect()
        }),
        post: system.clone_state_within(&step.post, identity, bounds, storage).unwrap(),
        post_key: step.post_key.clone(),
        resolved: step.resolved.clone(),
        elapsed: step.elapsed.fixture_copy(),
    }
}

/// Copy evidence for independent mutations through the model's bounded copy operations.
pub(crate) fn copy_witness(
    world: &World,
    witness: &ProbabilisticCounterexample,
) -> ProbabilisticCounterexample {
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the witness's original subject admits");
    copy_witness_with_system(&system, witness)
}

/// Copy evidence using an already admitted model subject.
pub(crate) fn copy_witness_with_system(
    system: &ModelSystem<'_>,
    witness: &ProbabilisticCounterexample,
) -> ProbabilisticCounterexample {
    use fsl_replay::ProbabilisticSchedulerChoice;
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let storage = fixture.storage();
    let copy_reference = |reference: &filament_exact::ObjectReference| {
        reference.checked_copy(bounds, storage).expect("the reference copies within fixture limits")
    };
    ProbabilisticCounterexample {
        item: witness.item.clone(),
        binding: witness.binding.as_ref().map(copy_reference),
        instance: witness.instance.as_ref().map(copy_reference),
        initial: system.clone_state_within(&witness.initial, Default::default(), bounds, storage).unwrap(),
        initial_key: witness.initial_key.clone(),
        scheduler: witness.scheduler.iter().map(|(state, choice)| {
            let choice = match choice {
                ProbabilisticSchedulerChoice::Deterministic(action) => {
                    ProbabilisticSchedulerChoice::Deterministic(action.clone())
                }
                ProbabilisticSchedulerChoice::Randomized(distribution) => {
                    ProbabilisticSchedulerChoice::Randomized(distribution.iter().map(
                        |(action, weight)| (action.clone(), weight.fixture_copy()),
                    ).collect())
                }
            };
            (state.clone(), choice)
        }).collect(),
        paths: witness.paths.iter().map(|path| ProbabilityWitnessPath {
            steps: path.steps.iter().map(|step| copy_step(system, step, &fixture)).collect(),
        }).collect(),
        subsystem: witness.subsystem.clone(),
    }
}
fn model(event: &str, scheduler: &str, operator: &str, threshold: &str) -> prob_world::Model {
    let claims = format!("probabilistic Claim using inf on M over (m: M::Msg) under {scheduler} on origin {{ probability {operator} {threshold} [ {event} ] }}");
    let mut model = prob_world::link(&claims);
    model.body = model
        .body
        .replace("true: 1, false: 9", "true: 3, false: 1")
        .replace("true: 1, false: 4", "true: 1, false: 3")
        .replace("self.attempts < 2", "self.attempts = 0")
        .replace("reward cost on Msg::send_a = 1;", "")
        .replace("reward cost on Msg::send_b = 1;", "");
    model.operations.push(Operation {
        name: "recover",
        parameters: vec![],
        modifies: vec!["delivered", "attempts"],
        deletes: false,
    });
    model.body.push_str("\npre Ready_recover using v on M::Msg::recover { not self.delivered and self.attempts = 1 }\npost Recovered using v on M::Msg::recover { self.delivered and self.attempts = 2 }\n");
    // A resolved workload must also name the deterministic continuation.
    model.body = model.body.replace(
        "weight Msg::send_b = 1;",
        "weight Msg::send_b = 1; weight Msg::recover = 1;",
    );
    model
}
fn world(event: &str, scheduler: &str, operator: &str, threshold: &str) -> World {
    World::new(&model(event, scheduler, operator, threshold))
}
fn evidence(world: &World) -> ProbabilisticCounterexample {
    let analysis_request = world.request("Claim", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            output_limits.value,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    let record = records.remove(0);
    assert!(
        matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ),
        "{record:?}"
    );
    assert!(record.exact_probabilistic.is_none());
    let witness = record
        .probabilistic_counterexample
        .as_ref()
        .unwrap();
    copy_witness(world, witness.evidence())
}
fn replay(
    world: &World,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let subject = world.checker();
    let root = crate::route::TestRoot::with_cancel(cancel);
    let mut exec = root.exec();
    subject.replay_witness(&witness.item, witness, limits, &mut exec)
}
fn mass(world: &World, witness: &ProbabilisticCounterexample) -> Rational {
    match replay(world, witness, &ExactProbLimits::default(), &Cancel::new()).unwrap() {
        ProbabilityWitnessReplay::Reproduced(token) => {
            token.mass().expect("replayed path-set mass").fixture_copy()
        }
        ProbabilityWitnessReplay::Parity => panic!("direct state event must reproduce"),
    }
}
fn no_token(world: &World, witness: &ProbabilisticCounterexample) {
    assert!(!matches!(
        replay(world, witness, &ExactProbLimits::default(), &Cancel::new()),
        Ok(ProbabilityWitnessReplay::Reproduced(_))
    ));
}
const UNTIL: &str = "holds(m.attempts = 0) until holds(m.delivered)";
const ALWAYS: &str = "always holds(m.attempts = 0 or m.delivered)";

#[trace("TC-637", "FR-202-AC-17", "FR-202-AC-18")]
#[test]
fn direct_until_and_always_refute_both_extrema_and_resolved_workloads() {
    for event in [UNTIL, ALWAYS] {
        for (scheduler, operator, threshold, expected) in [
            ("every scheduler", ">=", "0.5", ratio(3, 4)),
            ("every scheduler", "<=", "0.5", ratio(3, 4)),
            ("Even", ">=", "0.6", ratio(1, 2)),
            ("Even", "<=", "0.4", ratio(1, 2)),
        ] {
            let world = world(event, scheduler, operator, threshold);
            let witness = evidence(&world);
            assert_eq!(mass(&world, &witness), expected);
            assert_eq!(mass(&world, &witness), expected);
            assert!(
                witness.paths.iter().all(|path| path.steps.len() == 1),
                "first verdict ends the path before recovery"
            );
            assert_eq!(witness.scheduler.is_empty(), scheduler == "Even");
        }
    }
}

#[trace("TC-637", "FR-202-AC-19")]
#[test]
fn initial_state_verdicts_use_empty_cylinders() {
    for (event, operator) in [
        ("holds(false) until holds(m.attempts = 0)", "<="),
        ("holds(false) until holds(m.delivered)", ">="),
        ("always holds(m.attempts > 0)", ">="),
    ] {
        let world = world(event, "every scheduler", operator, "0.5");
        let witness = evidence(&world);
        assert_eq!(witness.paths.len(), 1);
        assert!(witness.paths[0].steps.is_empty());
        assert_eq!(mass(&world, &witness), ratio(1, 1));
    }
}

#[trace("TC-637", "FR-202-AC-20", "FR-202-AC-21")]
#[test]
fn altered_semantics_prefixes_policy_and_duplicate_cylinders_have_no_token() {
    for event in [UNTIL, ALWAYS] {
        let world = world(event, "every scheduler", ">=", "0.5");
        let witness = evidence(&world);
        let mut changed = copy_witness(&world, &witness);
        changed.paths.push(copy_witness(&world, &witness).paths.remove(0));
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths = vec![ProbabilityWitnessPath { steps: vec![] }];
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths[0].steps[0].post = witness.initial.clone();
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths[0].steps[0].post_key = witness.initial_key.clone();
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths[0].steps[0].draw =
            Some(vec![filament_exact::Value::Integer(fixture_integer_value(7))]);
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.binding = None;
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths[0].steps[0]
            .action
            .as_mut()
            .unwrap()
            .operation
            .push_str("-invalid");
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.paths[0]
            .steps
            .push(copy_witness(&world, &witness).paths.remove(0).steps.remove(0));
        no_token(&world, &changed);
        let mut changed = copy_witness(&world, &witness);
        changed.scheduler.clear();
        no_token(&world, &changed);
    }
}

#[trace("TC-637", "FR-202-AC-22")]
#[test]
fn cancellation_and_caller_storage_arithmetic_limits_return_no_token() {
    for event in [UNTIL, ALWAYS] {
        let world = world(event, "every scheduler", ">=", "0.5");
        let witness = evidence(&world);
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(replay(&world, &witness, &ExactProbLimits::default(), &cancel).is_err());
        let mut limits = ExactProbLimits::default();
        limits.document.storage_bytes = 1;
        assert!(replay(&world, &witness, &limits, &Cancel::new()).is_err());
        let limits = ExactProbLimits {
            max_rational_bits: 1,
            ..ExactProbLimits::default()
        };
        assert!(replay(&world, &witness, &limits, &Cancel::new()).is_err());
    }
}

fn empty(world: &World) -> ProbabilisticCounterexample {
    let root = TestRoot::new();
    let exec = fsl_engine_probabilistic::exact_probabilistic::ItemExec::new(root.exec(), ExactProbLimits::default().max_state_edge_visits);
    let system = ModelSystem::new(world.subject().simulation, &mut exec.ctx_mut()).unwrap();
    let binding = claim_binding(&system, world.claim("Claim"), &exec)
        .unwrap_or_else(|_| panic!("the claim binding admits"));
    let reference = binding.map(|binding| binding.reference);
    let initial = system
        .try_initial(&mut exec.ctx_mut())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let bytes = system
        .state_key(
            &initial,
            filament_semantic_value::identity_limits::IdentityLimits::default(), &TestRoot::new().exec())
        .unwrap()
        .0;
    ProbabilisticCounterexample {
        item: claim_identity(world.claim("Claim")).unwrap(),
        initial_key: fsl_replay::model_state_product_key(reference.as_ref(), &bytes).unwrap(),
        binding: reference,
        instance: None,
        initial,
        scheduler: vec![],
        paths: vec![ProbabilityWitnessPath { steps: vec![] }],
        subsystem: None,
    }
}

#[trace("TC-637", "FR-202-AC-19", "FR-202-AC-20")]
#[test]
fn terminal_stutter_is_evaluated_without_fabricating_a_model_step() {
    for (event, operator, delivered) in [
        ("holds(true) until holds(m.delivered)", ">=", false),
        ("always holds(true)", "<=", false),
    ] {
        let mut model = model(event, "every scheduler", operator, "0.5");
        model.initial =
            serde_json::json!({"delivered": {"boolean": delivered}, "attempts": {"integer": "2"}});
        let world = World::new(&model);
        let witness = evidence(&world);
        assert!(witness.paths[0].steps.is_empty());
        assert_eq!(mass(&world, &witness), ratio(1, 1));
        assert_eq!(mass(&world, &empty(&world)), ratio(1, 1));
        let mut changed = witness;
        changed.item = claim_identity(world.claim("Claim")).unwrap();
        changed.initial_key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(vec![]);
        no_token(&world, &changed);
    }
}

#[trace("TC-637", "FR-202-AC-20")]
#[test]
fn equality_source_identity_and_opposite_verdicts_do_not_reproduce() {
    for event in [UNTIL, ALWAYS] {
        let original = world(event, "every scheduler", ">=", "0.5");
        let witness = evidence(&original);
        let equal = world(event, "every scheduler", ">=", "0.25");
        no_token(&equal, &witness);
        let mut rebound = copy_witness(&original, &witness);
        rebound.item = claim_identity(equal.claim("Claim")).unwrap();
        assert!(matches!(
            replay(
                &equal,
                &rebound,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Ok(ProbabilityWitnessReplay::Parity)
        ));
        let changed_event = if event == UNTIL {
            "holds(true) until holds(m.delivered or m.attempts = 1)"
        } else {
            "always holds(true)"
        };
        let changed_formula = world(changed_event, "every scheduler", ">=", "0.5");
        let mut wrong_formula = copy_witness(&original, &witness);
        wrong_formula.item = claim_identity(changed_formula.claim("Claim")).unwrap();
        no_token(&changed_formula, &wrong_formula);
        let opposite = world(event, "every scheduler", "<=", "0.5");
        rebound.item = claim_identity(opposite.claim("Claim")).unwrap();
        no_token(&opposite, &rebound);
    }
}

#[trace("TC-637", "FR-202-AC-21")]
#[test]
fn original_cycles_are_rejected_even_beyond_initial_state_boundaries() {
    for event in ["holds(false) until holds(true)", "always holds(false)"] {
        let mut cyclic = model(event, "every scheduler", "<=", "0.5");
        cyclic.body = cyclic.body.replace(
            "self.attempts - pre(self.attempts) = 1",
            "self.attempts = pre(self.attempts)",
        );
        let world = World::new(&cyclic);
        let witness = empty(&world);
        assert!(matches!(
            replay(
                &world,
                &witness,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Err(ProbabilityWitnessError::Graph(
                fsl_replay::ExactProbabilityGraphError::Cycle
            ))
        ));
    }
}

#[trace("TC-637", "FR-202-AC-22")]
#[test]
fn cancellation_at_the_final_acceptance_poll_cannot_release_a_token() {
    use std::sync::{
        atomic::{AtomicU32, Ordering},
        Arc, OnceLock,
    };
    for event in [UNTIL, ALWAYS] {
        let world = world(event, "every scheduler", ">=", "0.5");
        let witness = evidence(&world);
        let live = Cancel::new();
        let _count = live.count_charges();
        assert!(matches!(
            replay(&world, &witness, &ExactProbLimits::default(), &live),
            Ok(ProbabilityWitnessReplay::Reproduced(_))
        ));
        let final_poll = live.charges();
        let slot = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&slot);
        let count = Arc::new(AtomicU32::new(0));
        let observed = Arc::clone(&count);
        let cancel = Cancel::observing(move || {
            if observed.fetch_add(1, Ordering::Relaxed) + 1 == final_poll {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Requested);
            }
        });
        slot.set(cancel.clone()).unwrap();
        assert!(matches!(
            replay(&world, &witness, &ExactProbLimits::default(), &cancel),
            Err(ProbabilityWitnessError::Graph(
                fsl_replay::ExactProbabilityGraphError::Cancelled(_)
            ))
        ));
        assert_eq!(count.load(Ordering::Relaxed), final_poll);
    }
}

#[trace("TC-637", "FR-202-AC-20", "FR-202-AC-21")]
#[test]
fn disjoint_actual_draws_to_one_post_state_count_once_each() {
    for event in [UNTIL, ALWAYS] {
        let mut model = model(event, "every scheduler", "<=", "0.5");
        model.body = model
            .body
            .replace("self.delivered = (not lost)", "self.delivered");
        let world = World::new(&model);
        let witness = evidence(&world);
        assert_eq!(
            witness.paths.len(),
            2,
            "merged producer edge expands to actual draw cylinders"
        );
        assert_eq!(
            witness.paths[0].steps[0].post_key,
            witness.paths[1].steps[0].post_key
        );
        assert!(witness.paths[0].steps[0]
            .draw
            .as_deref()
            .zip(witness.paths[1].steps[0].draw.as_deref())
            .is_some_and(|(left, right)| !fsl_eval::simulation::model::same_values(left, right)));
        assert_eq!(mass(&world, &witness), ratio(1, 1));
        let mut repeated = copy_witness(&world, &witness);
        repeated.paths.push(copy_witness(&world, &witness).paths.remove(0));
        no_token(&world, &repeated);
        let mut changed = copy_witness(&world, &witness);
        let key: serde_json::Value =
            serde_json::from_slice(witness.initial_key.as_bytes()).unwrap();
        assert!(!key[1].is_null());
        assert!(
            key[2].is_null()
                && key[3].is_null()
                && key[5].is_null()
                && key[6].is_null()
                && key[7].is_null()
        );
        let mut missing_binding = key.clone();
        missing_binding[1] = serde_json::Value::Null;
        changed.initial_key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
            serde_json::to_vec(&missing_binding).unwrap(),
        );
        no_token(&world, &changed);
        let mut fake_monitor = key;
        fake_monitor[5] = serde_json::json!(["formula", 0]);
        changed.initial_key = fsl_replay::ProbabilityProductKey::from_canonical_bytes(
            serde_json::to_vec(&fake_monitor).unwrap(),
        );
        no_token(&world, &changed);
    }
}

#[trace("TC-637", "FR-202-AC-21")]
#[test]
fn choices_at_one_complete_key_and_workload_policies_must_be_consistent() {
    for event in [UNTIL, ALWAYS] {
        let world = world(event, "every scheduler", ">=", "0.5");
        let mut witness = evidence(&world);
        let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let step = &witness.paths[0].steps[0];
        let other = system
            .actions(&witness.initial, &mut TestRoot::new().exec())
            .unwrap()
            .unwrap()
            .into_iter()
            .find(|action| {
                step.action
                    .as_ref()
                    .is_some_and(|identity| action.identity != *identity)
            })
            .unwrap();
        let draw = other
            .draws
            .into_iter()
            .find(|draw| {
                step.draw.as_deref().is_some_and(|expected| {
                    fsl_eval::simulation::model::same_values(&draw.random, expected)
                })
            })
            .unwrap();
        let (transition, post) = draw.successors.into_iter().next().unwrap();
        let mut alternative = copy_step(&system, step, &FixtureContext::new());
        alternative.choice = fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &other.identity).unwrap(),
        );
        alternative.action = Some(other.identity);
        alternative.transition = Some(transition);
        alternative.post = post;
        witness.paths.push(ProbabilityWitnessPath {
            steps: vec![alternative],
        });
        no_token(&world, &witness);
        let resolved = self::world(event, "Even", ">=", "0.6");
        let mut workload = evidence(&resolved);
        workload.scheduler = witness.scheduler;
        no_token(&resolved, &workload);
    }
}

#[trace("TC-637", "FR-202-AC-22")]
#[test]
fn adapter_budget_exhaustion_keeps_incomplete_without_evidence() {
    for event in [UNTIL, ALWAYS] {
        let world = world(event, "every scheduler", ">=", "0.5");
        for budget in [
            "paths",
            "states",
            "transitions",
            "storage",
            "expansion",
            "scalar",
        ] {
            let mut request = world.request("Claim", ModelCheckLimits::default());
            match budget {
                "paths" => request.limits.max_witness_paths = 0,
                "states" => request.limits.model.limits.max_states = 0,
                "transitions" => request.limits.model.limits.max_transitions = 0,
                "storage" => request.limits.document.storage_bytes = 0,
                "expansion" => request.subject.simulation.limits.expansion.max_candidates = 0,
                "scalar" => request.limits.max_rational_bits = 1,
                _ => unreachable!(),
            }
            let analysis_request = request;
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let record = analyze_items(
                &Engines::fsl().unwrap(),
                vec![exact_probabilistic_item(
                    RequestIndex::new(0),
                    analysis_request,
                    output_limits.value,
                )],
                &Cancel::new(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the explicit analysis request admits its output")
            .remove(0);
            assert!(
                matches!(
                    record.terminal().unwrap().value(),
                    TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached { .. })
                ),
                "{budget}: {:?}",
                record.terminal().unwrap().value()
            );
            assert!(record.probabilistic_counterexample.is_none(), "{budget}");
            assert!(record.exact_probabilistic.is_none(), "{budget}");
        }
    }
}

#[trace("TC-637", "FR-202-AC-20", "FR-202-AC-48")]
#[test]
fn actual_s3_over_parameter_and_single_admitted_instance_drive_replay() {
    for event in [UNTIL, ALWAYS] {
        let world = World::with_universe(
            &model(event, "every scheduler", ">=", "0.5"),
            &["m", "other"],
        );
        let mut request = world.request("Claim", ModelCheckLimits::default());
        request.subject.simulation.universes[0]
            .keys
            .retain(|key| key == "m");
        let subject = world.checker_with(fsl_replay::ProbabilitySubjectInput {
            universes: request.subject.simulation.universes.clone(),
            ..world.subject_input()
        });
        let analysis_request = request;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let record = analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                RequestIndex::new(0),
                analysis_request, crate::route::value_limits())],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        assert!(matches!(
            record.terminal().unwrap().value().native_value(),
            TerminalValue::Refuted
        ));
        let witness = record
            .probabilistic_counterexample
            .as_ref()
            .unwrap()
            .evidence();
        let actual_parameter = world.claim("Claim").claim().over().unwrap().2.unwrap();
        assert_ne!(
            actual_parameter,
            witness.item.node(),
            "the actual checked over node differs from the claim node"
        );
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        assert!(matches!(
            subject.replay_witness(&witness.item, witness, &ExactProbLimits::default(), &mut exec),
            Ok(ProbabilityWitnessReplay::Reproduced(_))
        ));
        // FR-125: only a universe key an initial record admits is an instance,
        // so the unrestricted subject holds both objects initially.
        let model = model(event, "every scheduler", ">=", "0.5");
        let both = World::with_object_initials(
            &model,
            &["m", "other"],
            std::slice::from_ref(&model.initial),
        );
        let system = ModelSystem::new(both.subject().simulation, &mut TestRoot::new().exec()).unwrap();
        let initial = system
            .try_initial(&mut TestRoot::new().exec())
            .expect("the initial states construct")
            .remove(0);
        let state_key = system
            .state_key(
                &initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(), &TestRoot::new().exec())
            .unwrap();
        let mut foreign_initial = copy_witness(&world, witness);
        foreign_initial.initial_key =
            fsl_replay::model_state_product_key(witness.binding.as_ref(), &state_key.0).unwrap();
        let replayed = subject.replay_witness(
            &foreign_initial.item,
            &foreign_initial,
            &ExactProbLimits::default(),
            &mut exec,
        );
        assert!(
            matches!(replayed, Err(ProbabilityWitnessError::Refused)),
            "the selected subject has no initial state with the two-object key: {replayed:?}"
        );
        let unrestricted_subject = both.checker();
        let replayed = unrestricted_subject.replay_witness(
            &witness.item,
            witness,
            &ExactProbLimits::default(),
            &mut exec,
        );
        assert!(
            matches!(
                replayed,
                Err(ProbabilityWitnessError::Graph(
                    fsl_replay::ExactProbabilityGraphError::UnsupportedDraw
                ))
            ),
            "the unrestricted subject has several post-states per actual draw: {replayed:?}"
        );
    }
}

#[trace("TC-637", "FR-202-AC-20")]
#[test]
fn maximum_mass_equal_to_the_authored_threshold_yields_parity() {
    for event in [UNTIL, ALWAYS] {
        let original = world(event, "every scheduler", "<=", "0.5");
        let mut witness = evidence(&original);
        let equal = world(event, "every scheduler", "<=", "0.75");
        witness.item = claim_identity(equal.claim("Claim")).unwrap();
        assert!(matches!(
            replay(
                &equal,
                &witness,
                &ExactProbLimits::default(),
                &Cancel::new()
            ),
            Ok(ProbabilityWitnessReplay::Parity)
        ));
    }
}

#[trace("TC-637", "FR-202-AC-22")]
#[test]
fn cancellation_inside_qualified_expansion_step_and_predicate_returns_no_token() {
    use fsl_replay::{
        ExactProbabilityGraphError, PhaseProbe, ProbabilityWitnessSemanticPhase as Phase,
    };
    for event in [UNTIL, ALWAYS] {
        for scheduler in ["every scheduler", "Even"] {
            let mut fixture = model(event, scheduler, ">=", "0.5");
            // Workload rejection mass is 1/2, so use its strict interior bound.
            if scheduler == "Even" {
                fixture.body = fixture.body.replace(">= 0.5", ">= 0.6");
            }
            fixture.body.push_str(
                "\ninvariant Valid using v on M::Msg at current { self.attempts >= 0 }\n",
            );
            let world = World::new(&fixture);
            let witness = evidence(&world);
            let subject = world.checker();
            for (entered, returned) in [
                (Phase::ExpansionEntered, Phase::ExpansionReturned),
                (Phase::PredicateEntered, Phase::PredicateReturned),
                (Phase::StepEntered, Phase::StepReturned),
            ] {
                let mut probe = PhaseProbe::watching();
                let control_root = crate::route::TestRoot::new();
                let control_exec = control_root.exec();
                let control = subject
                    .replay_witness_observing(
                        &witness.item,
                        &witness,
                        &ExactProbLimits::default(),
                        &control_exec,
                        &mut probe,
                    )
                    .unwrap();
                assert!(matches!(control, ProbabilityWitnessReplay::Reproduced(_)));
                assert!(
                    probe.has_reached(entered) && probe.has_reached(returned),
                    "uncancelled control traverses the same semantic call"
                );
                let cancel = Cancel::new();
                let cancelled_root = crate::route::TestRoot::with_cancel(&cancel);
                let cancelled = cancelled_root.exec();
                let mut probe =
                    PhaseProbe::stopping_at(entered, filament_exact::CancelCause::Deadline);
                let result = subject.replay_witness_observing(
                    &witness.item,
                    &witness,
                    &ExactProbLimits::default(),
                    &cancelled,
                    &mut probe,
                );
                assert!(probe.has_reached(entered));
                assert!(!probe.has_reached(returned), "{scheduler} {entered:?}: cancellation must trip inside the qualified call, before it returns uncancelled");
                assert!(matches!(
                    result,
                    Err(ProbabilityWitnessError::Graph(
                        ExactProbabilityGraphError::Cancelled(
                            filament_exact::CancelCause::Deadline
                        )
                    ))
                ));
            }
        }
    }
}

/// FR-201-AC-63: an undefined state predicate met while replaying a
/// counterexample keeps the graph refusal replay always gave it; the typed
/// `UndefinedPredicate` of the proof checker never reaches the replay.
#[trace("TC-3185", "FR-201-AC-63")]
#[test]
fn an_undefined_predicate_in_counterexample_replay_keeps_its_graph_refusal() {
    use filament_semantic_value::checking::CheckMode;
    let defined = world(UNTIL, "every scheduler", ">=", "0.5");
    let witness = evidence(&defined);
    let mut undefined_model = model(
        "holds(m.attempts = 0) until holds(if m.attempts = 1 then zero_mod(0) else m.delivered)",
        "every scheduler",
        ">=",
        "0.5",
    );
    undefined_model.body.insert_str(
        0,
        "function zero_mod using vc(n: Int[0, 0]): Boolean pure { 1 mod n = 0 }\n",
    );
    let undefined = World::new_with_mode(&undefined_model, CheckMode::Kernel);
    let mut offered = copy_witness(&defined, &witness);
    offered.item = claim_identity(undefined.claim("Claim")).unwrap();
    let result = replay(
        &undefined,
        &offered,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        matches!(
            &result,
            Err(ProbabilityWitnessError::Graph(
                fsl_replay::ExactProbabilityGraphError::ExpansionRefused
            ))
        ),
        "{result:?}"
    );
}
