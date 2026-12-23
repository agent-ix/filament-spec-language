// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-183 (TC-608): the replay of a hyper counterexample through each trace
//! variable's `ModelSystem`, on the vault of `crate::hyper_world`.
//!
//! The counterexamples are the engine's own (FR-176, FR-177) or built from
//! their traces by changing one thing, and each refusal is the one thing
//! changed. Replay resolves the authored claim from its checked owner and
//! reconstructs its systems, atoms, matches and selected instance.

use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause, Undefined};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::Code;
use fsl_replay::{
    check_match_witness, replay_hyper_trace_tuple, settle_hyper_check, DisagreementCause,
    HyperCounterexample, HyperCounterexampleKind, HyperLocus, HyperOutcome, HyperStep, HyperTrace,
    MatchWitness, MatchWitnessCheck, ModelCheckLimit, ModelCheckLimits, ModelStep,
    ModelTraceObservation, ModelTraceRefusal, ModelTraceSettlement, ModelTraceValue, ReplayLimits,
    ReplayRefusal, RunStats, StepMark, TerminalValue,
};
use fsl_replay_base::test_support::{FixtureCheckedCopy, FixtureContext};
use ix_trace_rs::trace;

use crate::hyper_projected_support::{aligned, IDLE, MID_OPERATION};
use crate::hyper_support::positions;
use crate::hyper_witness::{
    members, GUARDED_CLAUSE, KERNEL_DIV_FUNCTION, KERNEL_GUARDED, KERNEL_MOD_FUNCTION,
};
use crate::hyper_world::{
    busy_of, high, low, non_interference, opaque, Vault, World, EQUAL_INPUTS, STARTS,
};

fn fixture_output_admission() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    })
}

mod certificate_boundary_cases;
mod false_claim;

/// The counterexample of `world`'s run.
fn refuted(world: &World) -> HyperCounterexample {
    match world
        .run(ModelCheckLimits::default(), &Cancel::new())
        .expect("the run is not refused")
    {
        HyperOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

fn copy_model_step(
    system: &ModelSystem<'_>,
    step: &ModelStep,
    fixture: &FixtureContext,
) -> ModelStep {
    ModelStep {
        transition: system
            .clone_transition_within(
                &step.transition,
                Default::default(),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("the original transition copies within fixture limits"),
        post_state: step.post_state.clone(),
        delay: step.delay.as_ref().map(FixtureCheckedCopy::fixture_copy),
    }
}

fn copy_hyper_step(
    system: &ModelSystem<'_>,
    step: &HyperStep,
    fixture: &FixtureContext,
) -> HyperStep {
    match step {
        HyperStep::Model(step) => HyperStep::Model(copy_model_step(system, step, fixture)),
        HyperStep::TerminalStutter => HyperStep::TerminalStutter,
    }
}

fn copy_trace(
    system: &ModelSystem<'_>,
    trace: &HyperTrace,
    fixture: &FixtureContext,
) -> HyperTrace {
    HyperTrace {
        variable: trace.variable.clone(),
        alias: trace.alias.clone(),
        initial: trace.initial,
        steps: trace
            .steps
            .iter()
            .map(|step| copy_hyper_step(system, step, fixture))
            .collect(),
        results: trace.results.clone(),
        marks: trace.marks.clone(),
    }
}

/// Copy native evidence under fixture bounds for separately mutated replay cases.
pub(crate) fn copy_counterexample(
    world: &World,
    original: &HyperCounterexample,
) -> HyperCounterexample {
    let fixture = FixtureContext::new();
    let system = ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the original subject admits");
    let kind = match &original.kind {
        HyperCounterexampleKind::Undefined(undefined) => {
            HyperCounterexampleKind::Undefined(fsl_replay::HyperUndefined {
                position: undefined.position,
                state_keys: undefined.state_keys.clone(),
                variables: undefined.variables.clone(),
                locus: undefined.locus.clone(),
                transition: undefined.transition.as_ref().map(|transition| {
                    system
                        .clone_transition_within(
                            transition,
                            Default::default(),
                            fixture.bounds(),
                            fixture.storage(),
                        )
                        .expect("the undefined guard transition copies")
                }),
                cause: undefined.cause.clone(),
            })
        }
        HyperCounterexampleKind::Lockstep { loop_entry } => HyperCounterexampleKind::Lockstep {
            loop_entry: *loop_entry,
        },
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry,
            position,
        } => HyperCounterexampleKind::WitnessExhausted {
            loop_entry: *loop_entry,
            position: *position,
        },
        HyperCounterexampleKind::Projected => HyperCounterexampleKind::Projected,
        HyperCounterexampleKind::Closed => HyperCounterexampleKind::Closed,
        HyperCounterexampleKind::StepTuple => HyperCounterexampleKind::StepTuple,
    };
    HyperCounterexample {
        kind,
        instance: original.instance.clone(),
        traces: original
            .traces
            .iter()
            .map(|trace| copy_trace(&system, trace, &fixture))
            .collect(),
        trace_position: original.trace_position,
    }
}

/// The model refusal of a refused replay.
fn refusal(result: Result<ModelTraceSettlement, ReplayRefusal>) -> ModelTraceRefusal {
    match result {
        Err(ReplayRefusal::ModelTrace(refusal)) => *refusal,
        other => panic!("expected a model-trace refusal, got {other:?}"),
    }
}

fn assert_reproduced(
    result: ModelTraceSettlement,
    value: ModelTraceValue,
    trace_position: Option<u64>,
) {
    let ModelTraceObservation::Reproduced {
        value: actual,
        trace_position: position,
    } = result.into_observation()
    else {
        panic!("the replay reproduces a value");
    };
    assert_eq!(actual, value);
    assert_eq!(position, trace_position);
}

fn assert_same_settlement(left: ModelTraceSettlement, right: ModelTraceSettlement) {
    match (left.into_observation(), right.into_observation()) {
        (
            ModelTraceObservation::Reproduced {
                value: left,
                trace_position: left_position,
            },
            ModelTraceObservation::Reproduced {
                value: right,
                trace_position: right_position,
            },
        ) => {
            assert_eq!(left, right);
            assert_eq!(left_position, right_position);
        }
        (
            ModelTraceObservation::Stopped {
                stop: left,
                count: left_count,
            },
            ModelTraceObservation::Stopped {
                stop: right,
                count: right_count,
            },
        ) => {
            assert_eq!(left, right);
            assert_eq!(left_count, right_count);
        }
        (
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts {
                proved: left_proved,
                replayed: left_replayed,
            }),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts {
                proved: right_proved,
                replayed: right_replayed,
            }),
        ) => {
            assert_eq!(left_proved, right_proved);
            assert_eq!(left_replayed, right_replayed);
        }
        _ => panic!("repeated replay settles to the same typed result"),
    }
}

/// The step `step(input)` out of `state` and the state it reaches.
fn take(world: &World, state: &ModelSimState, input: i64) -> (ModelStep, ModelSimState) {
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let (transition, next) = system
        .successors(state, &mut crate::route::TestRoot::new().exec())
        .expect("the vault expands")
        .successors
        .into_iter()
        .find(|(transition, _)| {
            transition.operation().contains("/Vault/step\"")
                && transition.arguments()[0].contains(&format!("\"value\":\"{input}\""))
        })
        .expect("step(i) is enabled");
    let post_state = system
        .state_key(
            &next,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
        )
        .expect("a key")
        .0
        .into();
    (
        ModelStep {
            transition,
            post_state,
            delay: None,
        },
        next,
    )
}

fn leaky() -> World {
    World::new(
        Vault::Leaky,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    )
}

/// ADR-023 section 8.1's leaky `Lockstep` counterexample replays to
/// `reproduced-with-evaluated-witness` with `trace_position` 1, and replaying
/// one counterexample twice gives equal results.
#[trace("TC-608", "FR-183-AC-1")]
#[test]
fn the_leaky_lockstep_counterexample_replays_to_its_evaluated_witness() {
    let world = leaky();
    let counterexample = refuted(&world);
    let replayed = world.replay(&counterexample).expect("the replay settles");
    assert_reproduced(replayed, ModelTraceValue::Truth(false), Some(1));
    assert_reproduced(
        world.replay(&counterexample).expect("settles"),
        ModelTraceValue::Truth(false),
        Some(1),
    );
}

/// FR-183 criterion 3, the refusals that settle no result: a counterexample with one
/// trace one step shorter; with `b`'s inputs changed to 1, which makes `μ_U`
/// false; with one post-state key altered; with a loop that does not
/// close; and with a stutter marker on a state that is not terminal.
#[trace("TC-608")]
#[test]
fn a_counterexample_that_breaks_a_replay_rule_is_refused() {
    let world = leaky();
    let counterexample = refuted(&world);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");

    let mut shorter = copy_counterexample(&world, &counterexample);
    shorter.traces[1].steps.pop();
    assert!(matches!(
        refusal(world.replay(&shorter)),
        ModelTraceRefusal::HyperShape { .. }
    ));

    let mut unmatched = copy_counterexample(&world, &counterexample);
    // `b`'s input is changed to 1 at both steps. Changing its first input alone
    // leaves its loop (re-entered at 1) open, since the second `step(0)` sets
    // `l` to 1, and the loop is checked before `μ_U`; with both changed the
    // loop closes (its secret is 1, and `l` stays 0) and only `μ_U` is false.
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        [unmatched.traces[1].initial as usize]
        .clone();
    let (step, _) = take(&world, &initial, 1);
    unmatched.traces[1].steps = vec![
        HyperStep::Model(copy_model_step(&system, &step, &FixtureContext::new())),
        HyperStep::Model(step),
    ];
    assert_eq!(
        refusal(world.replay(&unmatched)),
        ModelTraceRefusal::HyperUnmatched { joint: 1 }
    );

    let mut altered = copy_counterexample(&world, &counterexample);
    let HyperStep::Model(step) = &mut altered.traces[0].steps[1] else {
        panic!("a model step");
    };
    step.post_state = system
        .state_key(
            &system
                .try_initial(&mut crate::route::TestRoot::new().exec())
                .expect("the fixture native initial domain constructs")[1],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::route::TestRoot::new().exec(),
        )
        .expect("a key")
        .0
        .into();
    assert!(matches!(
        refusal(world.replay(&altered)),
        ModelTraceRefusal::PostState { step: 1, .. }
    ));

    // `a` returns to its initial state, `b` does not: the loop re-entered at 0
    // closes for `a` and not for `b`.
    let mut open = copy_counterexample(&world, &counterexample);
    open.kind = HyperCounterexampleKind::Lockstep { loop_entry: 0 };
    assert!(matches!(
        refusal(world.replay(&open)),
        ModelTraceRefusal::LoopOpen { entry: 0, steps: 2 }
    ));

    let mut stutter = counterexample;
    stutter.traces[0].steps[1] = HyperStep::TerminalStutter;
    assert_eq!(
        refusal(world.replay(&stutter)),
        ModelTraceRefusal::StutterNotTerminal { position: 1 }
    );
}

/// FR-183 criterion 3, last sentence: a counterexample under `fair weak
/// V::Vault::reset` on `a` whose loop never takes or disables `reset` is
/// refused as unfair. The loop is the engine's counterexample of the same
/// clause without the fairness set.
#[trace("TC-608")]
#[test]
fn a_loop_that_is_unfair_under_its_own_fairness_set_is_refused() {
    let clause = |fairness: &str| {
        format!(
            "hyper Returns using inf over behaviours (v: V::Vault) \
             forall trace a of V {fairness} {{ always eventually holds(v.l @ a = 0) }}"
        )
    };
    let unfair = World::new(Vault::Secure, true, &STARTS[..1], &clause(""));
    let counterexample = refuted(&unfair);
    let fair = World::new(
        Vault::Secure,
        true,
        &STARTS[..1],
        &clause("fair weak V::Vault::reset;"),
    );
    assert_eq!(
        refusal(fair.replay(&counterexample)),
        ModelTraceRefusal::HyperUnfair {
            variable: "a".to_owned()
        }
    );
    // Without the constraint the same loop replays.
    assert!(matches!(
        unfair
            .replay(&counterexample)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Reproduced { .. })
    ));
}

/// The checker reads the package-authored `holds` atom itself: the honest
/// leaky counterexample is Reproduced, and the same witness with trace `b`
/// forged to equal trace `a` (so the atom `v.l @ a = v.l @ b` holds) is not.
#[trace("FR-487-AC-3", "FR-487-AC-9")]
#[test]
fn a_witness_forged_to_differ_in_a_holds_atom_is_not_reproduced() {
    let world = leaky();
    let honest = refuted(&world);
    assert!(matches!(
        world
            .replay(&honest)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Reproduced { .. })
    ));
    let mut forged = copy_counterexample(&world, &honest);
    forged.traces[1] = copy_counterexample(&world, &honest).traces.remove(0);
    forged.traces[1].variable = "b".to_owned();
    assert!(
        matches!(
            world
                .replay(&forged)
                .map(fsl_replay::ModelTraceSettlement::into_observation),
            Ok(ModelTraceObservation::Inconclusive(
                DisagreementCause::Verdicts { .. }
            ))
        ),
        "the body holds on the forged witness, so the verdicts disagree"
    );
}

/// A hand-built `Lockstep` counterexample over the leaky vault with `a` and
/// `b` both from `(0, 0)` taking `step(0)`, loop entry 1, on which `l` stays
/// equal, settles `inconclusive`.
#[trace("TC-608", "FR-183-AC-4")]
#[test]
fn a_lockstep_counterexample_on_which_the_body_holds_is_inconclusive() {
    let world = leaky();
    let mut counterexample = refuted(&world);
    counterexample.traces[1] = copy_counterexample(&world, &counterexample)
        .traces
        .remove(0);
    counterexample.traces[1].variable = "b".to_owned();
    assert!(matches!(
        world
            .replay(&counterexample)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(
            DisagreementCause::Verdicts { .. }
        ))
    ));
}

/// FR-183 "Undefined evaluation": an `Undefined` counterexample replays to
/// the `UndefinedEvaluation` it carries, with one path per variable, and the
/// same payload with its locus changed settles `inconclusive`.
#[trace("TC-608")]
#[test]
fn an_undefined_match_counterexample_replays_to_its_value() {
    let divided = "match { a.step.op = b.step.op and \
         a.step.Vault::step.i = b.step.Vault::step.i and \
         (if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = 0 }";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(divided),
        KERNEL_MOD_FUNCTION,
    );
    let counterexample = refuted(&world);
    let HyperCounterexampleKind::Undefined(claimed) =
        copy_counterexample(&world, &counterexample).kind
    else {
        panic!("expected an undefined-evaluation counterexample");
    };
    assert_eq!(
        claimed.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::HyperUndefined(claimed),
        Some(1),
    );

    let mut elsewhere = counterexample;
    let HyperCounterexampleKind::Undefined(changed) = &mut elsewhere.kind else {
        panic!("expected an undefined-evaluation counterexample");
    };
    changed.locus = HyperLocus::Match { conjunct: 1 };
    assert!(matches!(
        world
            .replay(&elsewhere)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(_))
    ));
}

/// FR-183-AC-9: on a symmetric HP-2 product, an undefined `μ_U` on the step
/// into position 1 precedes an undefined body letter at that position. The
/// same witness with the letter as its locus must not replay as the match.
#[trace("TC-608", "FR-183-AC-9")]
#[test]
fn a_symmetric_undefined_match_at_a_joint_step_precedes_its_letter() {
    let matched = "match { a.step.op = b.step.op and \
         a.step.Vault::step.i = b.step.Vault::step.i and \
         (if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = \
         (if present(b.step.Vault::step.i) then q(value(b.step.Vault::step.i)) else 0) }";
    let body = "always holds(q(1 - v.l @ a) = q(1 - v.l @ b))";
    let clause = format!(
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V {matched} {{ {body} }}"
    );
    let world =
        World::new_with_kernel_function(Vault::Leaky, false, &STARTS, &clause, KERNEL_MOD_FUNCTION);
    assert!(
        !world.extra.clause.copy_group().classes().is_empty(),
        "the clause admits copy-swap"
    );

    let counterexample = refuted(&world);
    let HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind else {
        panic!(
            "expected an undefined-evaluation counterexample, got {:?}",
            counterexample.kind
        );
    };
    assert_eq!(counterexample.trace_position, 1);
    assert_eq!(undefined.position, 1);
    assert_eq!(undefined.locus, HyperLocus::Match { conjunct: 2 });
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert!(matches!(
        world.replay(&counterexample).expect("the replay settles").into_observation(),
        ModelTraceObservation::Reproduced { value: ModelTraceValue::HyperUndefined(value), trace_position: Some(1) } if &value == undefined
    ));

    let mut letter_first = counterexample;
    let HyperCounterexampleKind::Undefined(undefined) = &mut letter_first.kind else {
        panic!("expected an undefined-evaluation counterexample");
    };
    undefined.locus =
        HyperLocus::Atom(filament_checked::model::temporal::FormulaNodeId::from_arena_index(0));
    assert!(matches!(
        world
            .replay(&letter_first)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(_))
    ));
}

/// FR-176-AC-5 (TC-601): on ADR-023 §8's secure vault, an undefined body at
/// the first canonical tuple is a body atom at `(0, 0), (1, 0)`, not the
/// undefined precondition `G`, and replays as a reproduced refutation. When
/// the body is defined there, the same tuple identifies `G` and only `b`'s
/// step transition.
#[trace("TC-601", "FR-176-AC-5")]
#[test]
fn undefined_body_at_the_first_tuple_precedes_the_undefined_guard() {
    const GUARDED_SECURE: &str = "pre G using v on V::Vault::step { q(1 - self.h) = 0 }\n\
         post Step using v on V::Vault::step { self.l = i }\n";
    let body = "always holds(q(1 - v.h @ a) = q(1 - v.h @ b))";
    let clause = format!(
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V {EQUAL_INPUTS} {{ {body} }}"
    );
    let world = World::new_with_kernel_function(
        Vault::Custom(GUARDED_SECURE),
        false,
        &STARTS,
        &clause,
        KERNEL_MOD_FUNCTION,
    );
    let counterexample = refuted(&world);
    let HyperCounterexampleKind::Undefined(undefined) = &counterexample.kind else {
        panic!(
            "expected an undefined body counterexample, got {:?}",
            counterexample.kind
        );
    };
    assert_eq!(counterexample.trace_position, 0);
    assert_eq!(undefined.position, 0);
    assert!(matches!(&undefined.locus, HyperLocus::Atom(_)));
    assert_ne!(undefined.locus, HyperLocus::Contract("G".to_owned()));
    assert_eq!(
        undefined.variables,
        [
            ("a".to_owned(), "V".to_owned()),
            ("b".to_owned(), "V".to_owned())
        ]
    );
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert_eq!(counterexample.traces.len(), 2);
    assert_eq!(counterexample.traces[0].variable, "a");
    assert_eq!(counterexample.traces[0].initial, 0);
    assert_eq!(counterexample.traces[1].variable, "b");
    assert_eq!(counterexample.traces[1].initial, 1);
    assert!(counterexample
        .traces
        .iter()
        .all(|trace| trace.steps.is_empty()));
    assert_eq!(positions(&world, &counterexample, 0), [(0, 0)]);
    assert_eq!(positions(&world, &counterexample, 1), [(1, 0)]);
    assert!(matches!(
        world.replay(&counterexample).expect("the replay settles").into_observation(),
        ModelTraceObservation::Reproduced { value: ModelTraceValue::HyperUndefined(value), trace_position: Some(0) } if &value == undefined
    ));

    let defined_clause = format!(
        "hyper NonInterference using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V {EQUAL_INPUTS} {{ always holds(v.l @ a = v.l @ b) }}"
    );
    let defined_world = World::new_with_kernel_function(
        Vault::Custom(GUARDED_SECURE),
        false,
        &STARTS,
        &defined_clause,
        KERNEL_MOD_FUNCTION,
    );
    let guarded = refuted(&defined_world);
    let HyperCounterexampleKind::Undefined(guard_undefined) = &guarded.kind else {
        panic!(
            "expected undefined guard counterexample, got {:?}",
            guarded.kind
        );
    };
    assert_eq!(guarded.trace_position, 0);
    assert_eq!(guard_undefined.position, 0);
    assert_eq!(guard_undefined.locus, HyperLocus::Contract("G".to_owned()));
    assert_eq!(
        guard_undefined.variables,
        [("b".to_owned(), "V".to_owned())]
    );
    assert_eq!(guard_undefined.state_keys.len(), 1);
    let Some(transition) = &guard_undefined.transition else {
        panic!("the undefined guard names its step transition");
    };
    assert!(transition.operation().contains("/Vault/step\""));
    // The locus names `b` alone; FR-183 "Undefined evaluation" still gives
    // one path per trace variable.
    assert_eq!(guarded.traces.len(), 2);
    assert_eq!(guarded.traces[0].variable, "a");
    assert_eq!(guarded.traces[0].initial, 0);
    assert_eq!(guarded.traces[1].variable, "b");
    assert_eq!(guarded.traces[1].initial, 1);
    assert!(guarded.traces.iter().all(|trace| trace.steps.is_empty()));
    assert_eq!(positions(&defined_world, &guarded, 0), [(0, 0)]);
    assert_eq!(positions(&defined_world, &guarded, 1), [(1, 0)]);
}

/// ADR-023 section 8.2's `Opaque` over `vault`.
fn opaque_over(vault: Vault) -> World {
    World::new(vault, false, &STARTS, &opaque(""))
}

/// The leaky `Opaque` counterexample: `a`'s lasso `(0, 0) -step(0)-> (0, 0)`
/// with loop entry 0 and position 1.
fn exhausted() -> HyperCounterexample {
    refuted(&opaque_over(Vault::Leaky))
}

/// ADR-023 section 8.2's leaky counterexample recomputes the witness sets
/// along `a`'s lasso, `X_0` holding the partner with the other secret and
/// `X_1` empty, and reproduces at position 1. The replay recomputes the sets
/// with the engine's witness product and does not return them, so the test
/// reads `X_0` of the counterexample's initial state off the same product and
/// asserts the replay reproduces at the position after it; the leaky
/// `Lockstep` test above covers the other counterexample the criterion
/// names.
#[trace("TC-608", "FR-183-AC-1")]
#[test]
fn the_leaky_witness_exhausted_counterexample_replays_to_its_empty_set() {
    let world = opaque_over(Vault::Leaky);
    let counterexample = exhausted();
    let explored = world.explore_witness();
    let start_id = explored
        .graph
        .initial()
        .get(counterexample.traces[0].initial as usize)
        .copied()
        .expect("the trace starts at an initial product state");
    let start = &explored.states[start_id.index()];
    assert_eq!(
        (high(&start.components[0]), low(&start.components[0])),
        (0, 0)
    );
    assert_eq!(members(start), [(1, 0)]);
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::Truth(false),
        Some(1),
    );
}

/// The hand-built `WitnessExhausted` envelopes: the leaky counterexample
/// replayed over the secure vault, whose `X_1` is not empty, settles
/// `inconclusive`; replayed with `max_witness_set` 0 it returns the replay
/// stopped with that limit and its value, and with 1 it reproduces; one
/// envelope replayed twice gives equal results. A claim that `X_0` is empty,
/// and one that `X_2` is the first empty set when `X_1` is, each settle
/// `inconclusive`.
#[trace("TC-608", "FR-183-AC-4")]
#[test]
fn a_witness_envelope_whose_sets_disagree_is_inconclusive_and_a_small_budget_stops_it() {
    let counterexample = exhausted();
    let secure = opaque_over(Vault::Secure);
    let nonempty = secure.replay(&counterexample).expect("the replay settles");
    assert!(
        matches!(
            nonempty.observation(),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{nonempty:?}"
    );
    assert_same_settlement(
        secure.replay(&counterexample).expect("the replay settles"),
        nonempty,
    );

    let leaky = opaque_over(Vault::Leaky);
    let stopped = leaky
        .replay_under(&counterexample, 0)
        .expect("the replay settles");
    let ModelTraceObservation::Stopped { stop, count } = stopped.observation() else {
        panic!("the replay stops at the requested witness-set bound");
    };
    assert_eq!(stop.setting, Some(ModelCheckLimit::MaxWitnessSet.setting()));
    assert_eq!(stop.bound, Some(0));
    assert_eq!(*count, Some(1));
    assert_same_settlement(
        leaky
            .replay_under(&counterexample, 0)
            .expect("the replay settles"),
        stopped,
    );
    assert!(matches!(
        leaky
            .replay_under(&counterexample, 1)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Reproduced { .. })
    ));

    let at = |position: u64, extra_step: bool| {
        let mut changed = copy_counterexample(&leaky, &counterexample);
        if extra_step {
            let again = copy_counterexample(&leaky, &counterexample)
                .traces
                .remove(0)
                .steps
                .remove(0);
            changed.traces[0].steps.push(again);
        }
        changed.kind = HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position,
        };
        changed.trace_position = position;
        leaky.replay(&changed)
    };
    assert!(matches!(
        at(0, false).map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(_))
    ));
    assert!(matches!(
        at(2, true).map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(_))
    ));
}

/// A `WitnessExhausted` counterexample that breaks a reader rule is refused
/// with no result: a trace for the existential variable, a trace position
/// other than its position, a loop entry outside its steps, and a clause that is not forall-exists. The universal traces are
/// checked as a lasso is, so a loop that does not close, a joint step `μ_U`
/// rejects and an unfair loop are refused as they are for `Lockstep`.
#[trace("TC-608")]
#[test]
fn a_witness_exhausted_counterexample_that_breaks_a_replay_rule_is_refused() {
    let world = opaque_over(Vault::Leaky);
    let counterexample = exhausted();
    let shape = |changed: &HyperCounterexample| {
        assert!(
            matches!(
                refusal(world.replay(changed)),
                ModelTraceRefusal::HyperShape { .. }
            ),
            "{changed:?}"
        );
    };

    let mut with_partner = copy_counterexample(&world, &counterexample);
    let mut partner = copy_counterexample(&world, &counterexample)
        .traces
        .remove(0);
    partner.variable = "b".to_owned();
    with_partner.traces.push(partner);
    shape(&with_partner);

    let mut moved = copy_counterexample(&world, &counterexample);
    moved.trace_position = 0;
    shape(&moved);

    let mut outside = copy_counterexample(&world, &counterexample);
    outside.kind = HyperCounterexampleKind::WitnessExhausted {
        loop_entry: 1,
        position: 1,
    };
    shape(&outside);

    // `step(0)` then `step(1)` from (0, 0) ends at (0, 1), not where it began.
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let (first, after) = take(&world, &initial, 0);
    let (second, _) = take(&world, &after, 1);
    let mut open = copy_counterexample(&world, &counterexample);
    open.traces[0].steps = vec![HyperStep::Model(first), HyperStep::Model(second)];
    open.kind = HyperCounterexampleKind::WitnessExhausted {
        loop_entry: 0,
        position: 1,
    };
    assert!(matches!(
        refusal(world.replay(&open)),
        ModelTraceRefusal::LoopOpen { entry: 0, steps: 2 }
    ));

    // A clause with two universal variables is not forall-exists. The
    // envelope carries the clause's own variables `a` and `b`, so only its
    // form is wrong.
    let lockstep = leaky();
    let mut universal = refuted(&lockstep);
    universal.kind = HyperCounterexampleKind::WitnessExhausted {
        loop_entry: 1,
        position: 1,
    };
    shape_of(&lockstep, &universal);
}

/// The refusal of `world` replaying `changed` is a hyper shape one.
fn shape_of(world: &World, changed: &HyperCounterexample) {
    assert!(matches!(
        refusal(world.replay(changed)),
        ModelTraceRefusal::HyperShape { .. }
    ));
}

/// ADR-023 section 8.2's `Opaque` over a vault whose `l` is the last input, run
/// from the starts `(0, 0)` and `(1, 1)` with a body that reads the past: the
/// engine rotates the universal lasso to its canonical form, so its
/// `WitnessExhausted` counterexample can have fewer steps than its joint
/// position.
const ROTATED: &str = "hyper Rotated using inf over behaviours (v: V::Vault) \
     forall trace a of V exists trace b of V \
     match { a.step.Vault::step.i = b.step.Vault::step.i } \
     { holds(v.h @ a != v.h @ b) and always (once[2,2] holds(v.l @ b = 1) \
     implies holds(v.l @ b = 1)) }";

fn rotated() -> World {
    World::new(
        Vault::Custom("post Step using v on V::Vault::step { self.l = i }\n"),
        false,
        &[(0, 0), (1, 1)],
        ROTATED,
    )
}

/// FR-183 "WitnessExhausted": the replay reads joint positions past the last
/// step around the loop, so the engine's own counterexample, whose position
/// the canonical rotation leaves past its steps, replays to its position.
#[trace("TC-608")]
#[test]
fn a_witness_exhausted_position_past_a_rotated_lasso_reads_around_the_loop() {
    let world = rotated();
    let counterexample = refuted(&world);
    let HyperCounterexampleKind::WitnessExhausted {
        loop_entry,
        position,
    } = counterexample.kind
    else {
        panic!("expected a witness-exhausted counterexample");
    };
    assert_eq!((loop_entry, position), (0, 2));
    assert_eq!(counterexample.steps(), 1);
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::Truth(false),
        Some(2),
    );
}

fn no_value_settlement(result: Result<ModelTraceSettlement, ReplayRefusal>) {
    assert!(
        matches!(
            result.as_ref().map(ModelTraceSettlement::observation),
            Ok(ModelTraceObservation::Inconclusive(
                DisagreementCause::NoValue { .. }
            ))
        ),
        "{result:?}"
    );
}

/// FR-183 "WitnessExhausted": a set emptied by a member the replay could not
/// keep is not an empty set. §8.2's leaky counterexample replayed over the
/// secure vault under a cancelled context never reproduces: the unfinished
/// witness-set calculation is not a reproduced empty set, and settlement
/// retains no refutation.
#[trace("TC-608", "FR-183-AC-4")]
#[test]
fn a_cancelled_replay_reproduces_nothing() {
    let secure = opaque_over(Vault::Secure);
    let counterexample = exhausted();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let mut request = secure.replay_request(&cancel);
    request.max_witness_set = 65_536;
    let replayed = replay_hyper_trace_tuple(&request, &counterexample, &mut exec);
    assert!(
        !matches!(
            replayed.as_ref().map(ModelTraceSettlement::observation),
            Ok(ModelTraceObservation::Reproduced { .. })
        ),
        "{replayed:?}"
    );

    let mut output_owner = fixture_output_admission();
    let settled = settle_hyper_check(
        HyperOutcome::Violated {
            counterexample: Box::new(counterexample),
            stats: RunStats::default(),
        },
        &fsl_replay::HyperSettlementRequest {
            replay: request,
            limits: ModelCheckLimits::default(),
            requested: &[],
        },
        &mut output_owner,
        &mut exec,
    );
    assert!(
        matches!(
            settled,
            Err(fsl_replay::HyperSettleRefusal::Certificate(ref refusal))
                if matches!(
                    refusal.as_ref(),
                    fsl_replay::ProductClosureRefusal::Stopped(
                        fsl_replay::IncompleteCause::Stopped { ref stop }
                    ) if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
                )
        ),
        "settlement propagates the cancelled certificate replay: {settled:?}"
    );
}

/// A set emptied by an existential `μ_E` with no value is the same: §8.2's
/// leaky counterexample replayed over the leaky vault with `b`'s input divided
/// into, whose engine run is `Undefined`, not an exhausted set.
#[trace("TC-608")]
#[test]
fn a_witness_set_emptied_by_an_undefined_match_reproduces_nothing() {
    let divided = " and (if present(b.step.Vault::step.i) then q(value(b.step.Vault::step.i)) \
                   else 0) = 0";
    let world = World::new_with_kernel_function(
        Vault::Leaky,
        false,
        &STARTS,
        &opaque(divided),
        KERNEL_MOD_FUNCTION,
    );
    no_value_settlement(world.replay(&exhausted()));
}

/// The same for a member whose contract has no value: the partner from
/// `(0, 0)` is dropped where `step(1)` leaves it at `(0, 1)`, a state in
/// which the guard divides by zero. `a` runs `(1, 0) -step(0)-> (1, 1)` and
/// loops there; the replay reads the guard's finding when it expands the
/// product state at joint position 1.
#[trace("TC-608")]
#[test]
fn a_witness_set_that_lost_a_member_to_an_undefined_contract_reproduces_nothing() {
    let world = World::new_with_kernel_function(
        KERNEL_GUARDED,
        false,
        &STARTS,
        GUARDED_CLAUSE,
        KERNEL_DIV_FUNCTION,
    );
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[1]
        .clone();
    let (first, after) = take(&world, &initial, 0);
    let (second, _) = take(&world, &after, 0);
    let mut counterexample = exhausted();
    counterexample.traces[0].initial = 1;
    counterexample.traces[0].steps = vec![HyperStep::Model(first), HyperStep::Model(second)];
    counterexample.kind = HyperCounterexampleKind::WitnessExhausted {
        loop_entry: 1,
        position: 2,
    };
    counterexample.trace_position = 2;
    no_value_settlement(world.replay(&counterexample));
}

/// The `Opaque` whose `match` has a universal conjunct, `a` takes only
/// `step(0)`, and an existential one that divides by `b`'s input.
fn divided_over_a_universal_match() -> World {
    let divided = " and (if present(a.step.Vault::step.i) then value(a.step.Vault::step.i) else 0) = 0 \
                   and (if present(b.step.Vault::step.i) then q(value(b.step.Vault::step.i)) else 0) = 0";
    World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &opaque(divided),
        KERNEL_MOD_FUNCTION,
    )
}

/// FR-183 "Undefined evaluation" for an HP-3 clause: `μ_U` is read over the
/// universal variables' steps and `μ_E` over every variable's, and a step `μ_E`
/// rejects is not one the existential path took, so it settles `inconclusive`
/// with the replay's `Verdicts`. The payload is FR-177-AC-5's with `b`'s
/// first step changed to `step(1)`, which breaks the first conjunct.
#[trace("TC-608", "FR-183-AC-6")]
#[test]
fn an_undefined_witness_counterexample_reads_each_match_over_its_own_variables() {
    let world = divided_over_a_universal_match();
    let counterexample = refuted(&world);
    assert!(matches!(
        counterexample.kind,
        HyperCounterexampleKind::Undefined(_)
    ));
    let replayed = world.replay(&counterexample).expect("the replay settles");
    assert!(
        matches!(
            replayed.observation(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );

    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        [counterexample.traces[1].initial as usize]
        .clone();
    let (other, _) = take(&world, &initial, 1);
    let mut rejected = counterexample;
    rejected.traces[1].steps = vec![HyperStep::Model(other)];
    let replayed = world.replay(&rejected).expect("the replay settles");
    assert!(
        matches!(
            replayed.observation(),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{replayed:?}"
    );
}

/// A vault whose `step` leaves `l` either 0 or 1.
const CHOOSING: Vault =
    Vault::Custom("post Step using v on V::Vault::step { self.l = 0 or self.l = 1 }\n");

/// FR-183 "WitnessExhausted": a step is replayed to the post-state its trace
/// records, not to any successor of its transition. `step` leaves `l` either
/// 0 or 1 and the body needs `l = 0` on `a`, so the set empties only along a
/// path that takes the post-state with `l = 1`; the replay follows the
/// engine's counterexample to it and reproduces.
#[trace("TC-608")]
#[test]
fn a_witness_replay_follows_the_post_state_a_nondeterministic_step_took() {
    let clause = "hyper Chosen using inf over behaviours (v: V::Vault) \
         forall trace a of V exists trace b of V \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = 0) }";
    let world = World::new(CHOOSING, false, &STARTS, clause);
    let counterexample = refuted(&world);
    let HyperCounterexampleKind::WitnessExhausted { .. } = counterexample.kind else {
        panic!("expected a witness-exhausted counterexample");
    };
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::Truth(false),
        Some(counterexample.trace_position),
    );
    // The first post-state `a`'s first step has is not the one it took.
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        [counterexample.traces[0].initial as usize]
        .clone();
    let HyperStep::Model(first) = &counterexample.traces[0].steps[0] else {
        panic!("a model step");
    };
    let posts: Vec<_> = system
        .successors(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("the vault expands")
        .successors
        .into_iter()
        .filter(|(transition, _)| *transition == first.transition)
        .map(|(_, state)| {
            system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("a key")
                .1
        })
        .collect();
    assert_eq!(posts.len(), 2, "a step with two post-states");
    assert_ne!(posts[0], first.post_state, "the second one is taken");
}

/// Further counterexamples the engine produces with a position past their
/// steps, one that goes around a two-step loop from its first step and one
/// that goes around a one-step loop re-entered at step 1: the replay reads
/// the position through the loop, whatever its entry and length.
#[trace("TC-608")]
#[test]
fn a_position_past_a_longer_or_late_loop_reads_the_state_it_goes_around_to() {
    let toggling = Vault::Custom(
        "post Step using v on V::Vault::step { (pre(self.l) = 0 and self.l = 1) or (pre(self.l) = 1 and self.l = 0) }\n",
    );
    let fresh = Vault::Custom(
        "pre Fresh using v on V::Vault::step { self.l = 0 }\npost Step using v on V::Vault::step { self.l = i }\n",
    );
    // A loop of two different transitions: only `step(1)` leaves `l = 0` and
    // only `step(0)` leaves `l = 1`, so reading the wrong step of the loop
    // reaches no state of the lasso.
    let alternating = Vault::Custom(
        "post Step using v on V::Vault::step { (pre(self.l) = 0 and self.l = 1 and i = 1) or (pre(self.l) = 1 and self.l = 0 and i = 0) }\n",
    );
    let cases = [
        (
            toggling,
            &[(0, 1), (1, 0)][..],
            "hyper P using inf over behaviours (v: V::Vault) \
             forall trace a of V exists trace b of V \
             { holds(v.h @ a != v.h @ b) and always (once[3,3] holds(v.l @ b = 1) \
             implies holds(v.l @ b = 1)) }",
            (0, 2, 3),
        ),
        (
            alternating,
            &[(0, 1), (1, 0)][..],
            "hyper P using inf over behaviours (v: V::Vault) \
             forall trace a of V exists trace b of V \
             { holds(v.h @ a != v.h @ b) and always (once[3,3] holds(v.l @ b = 1) \
             implies holds(v.l @ b = 1)) }",
            (0, 2, 3),
        ),
        (
            fresh,
            &[(0, 0)][..],
            "hyper P using inf over behaviours (v: V::Vault) \
             forall trace a of V exists trace b of V match { a.step.op = b.step.op } \
             { always (once[3,3] holds(v.l @ b = 1) implies holds(v.l @ a = 0)) }",
            (1, 2, 4),
        ),
    ];
    for (vault, starts, clause, (entry, steps, position)) in cases {
        let world = World::new(vault, false, starts, clause);
        let counterexample = refuted(&world);
        assert_eq!(
            (
                &counterexample.kind,
                counterexample.steps(),
                counterexample.trace_position
            ),
            (
                &HyperCounterexampleKind::WitnessExhausted {
                    loop_entry: entry,
                    position
                },
                steps,
                position
            ),
            "{clause}"
        );
        assert_reproduced(
            world.replay(&counterexample).expect("the replay settles"),
            ModelTraceValue::Truth(false),
            Some(position),
        );
        // One position earlier or later is a different claim: the set is not
        // first empty there.
        for claimed in [position - 1, position + 1] {
            let mut moved = copy_counterexample(&world, &counterexample);
            moved.kind = HyperCounterexampleKind::WitnessExhausted {
                loop_entry: entry,
                position: claimed,
            };
            moved.trace_position = claimed;
            assert!(
                matches!(
                    world
                        .replay(&moved)
                        .map(fsl_replay::ModelTraceSettlement::into_observation),
                    Ok(ModelTraceObservation::Inconclusive(
                        DisagreementCause::Verdicts { .. }
                    ))
                ),
                "{clause} at {claimed}"
            );
        }
    }
}

/// FR-183 "Undefined evaluation": a step `μ_E` rejects is not one the
/// existential path took, so the path is not the engine's even when a later
/// expression on it has no value. `b` takes `step(1)` against `a`'s `step(0)`,
/// which the `match` rejects, into a state where an atom has no value and the
/// payload names that atom: without the rejection the replay would
/// reproduce it, with it the replay settles `inconclusive`, `Verdicts`.
#[trace("TC-608")]
#[test]
fn an_undefined_witness_path_through_a_rejected_existential_step_is_not_reproduced() {
    let clause = opaque("").replace(
        "holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b)",
        "always holds(q(1 - v.l @ b) = 0)",
    );
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &clause,
        KERNEL_MOD_FUNCTION,
    );
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let (a_step, _) = take(
        &world,
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[0],
        0,
    );
    let (b_step, _) = take(
        &world,
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[1],
        1,
    );
    let evaluator_clause = &world.extra.clause;
    let atom = fsl_eval::automaton::translate_negation(
        evaluator_clause.formula(),
        evaluator_clause.profile(),
        u64::MAX,
        None,
        filament_exact::Cancel::new(),
    )
    .expect("the body translates")
    .atoms()[0];
    let mut counterexample = exhausted();
    counterexample.traces.push(
        copy_counterexample(&world, &counterexample)
            .traces
            .remove(0),
    );
    counterexample.traces[1].variable = "b".to_owned();
    counterexample.traces[1].initial = 1;
    let state_keys = vec![a_step.post_state.clone(), b_step.post_state.clone()];
    counterexample.traces[0].steps = vec![HyperStep::Model(a_step)];
    counterexample.traces[1].steps = vec![HyperStep::Model(b_step)];
    counterexample.trace_position = 1;
    counterexample.kind = HyperCounterexampleKind::Undefined(fsl_replay::HyperUndefined {
        position: 1,
        state_keys,
        variables: vec![
            ("a".to_owned(), "V".to_owned()),
            ("b".to_owned(), "V".to_owned()),
        ],
        locus: HyperLocus::Atom(
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom.index()),
        ),
        transition: None,
        cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
    });
    let replayed = world.replay(&counterexample).expect("the replay settles");
    assert!(
        matches!(
            replayed.observation(),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{replayed:?}"
    );
}

/// A contract the replay's own universal variable cannot evaluate: `reset`'s
/// guard divides by `h`, which is 0 where `a` starts and 1 for its partner, so
/// the expansion of the product state at joint position 0 has a finding for
/// `a`'s component and none for a member. The
/// counterexample is the leaky one with `reset` in the vault, which the
/// engine would not return from such a run.
#[trace("TC-608")]
#[test]
fn a_witness_set_computed_past_a_universal_contract_with_no_value_reproduces_nothing() {
    let world = World::new_with_kernel_function(
        Vault::Custom(
            "post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n\
             pre Guard using v on V::Vault::reset { q(self.h) >= 0 }\n\
             post Reset using v on V::Vault::reset { self.l = 0 }\n",
        ),
        true,
        &STARTS,
        &opaque(""),
        KERNEL_DIV_FUNCTION,
    );
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let (step, _) = take(
        &world,
        &system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[0],
        0,
    );
    let mut counterexample = exhausted();
    counterexample.traces[0].steps = vec![HyperStep::Model(step)];
    no_value_settlement(world.replay(&counterexample));
}

/// A sibling step whose `μ_U` has no value is a step the expansion left out
/// without saying whether the path's witness set kept a member through it:
/// the set that follows is not the one the engine computed, so the replay
/// reproduces nothing. §8.2's leaky counterexample, which takes `step(0)`
/// throughout, is replayed with a `μ_U` that has no value on `step(1)`.
#[trace("TC-608")]
#[test]
fn a_witness_set_beside_a_step_whose_universal_match_is_undefined_reproduces_nothing() {
    let confined = " and (if present(a.step.Vault::step.i) then value(a.step.Vault::step.i) \
                    else 0) = 0";
    let world = World::new(Vault::Leaky, false, &STARTS, &opaque(confined));
    let counterexample = refuted(&world);
    assert!(matches!(
        counterexample.kind,
        HyperCounterexampleKind::WitnessExhausted { .. }
    ));
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::Truth(false),
        Some(counterexample.trace_position),
    );
    let partial_match = " and (if present(a.step.Vault::step.i) then q(1 - value(a.step.Vault::step.i)) else 0) = 0";
    let partial = World::new_with_kernel_function(
        Vault::Leaky,
        false,
        &STARTS,
        &opaque(partial_match),
        KERNEL_MOD_FUNCTION,
    );
    no_value_settlement(partial.replay(&counterexample));
}

/// The vault of [`crate::hyper_witness::GUARDED`] whose guard is refused rather than undefined where
/// `l = 1` and `h = 1`: a protocol reference is a clause no stage evaluates
/// (FR-308), and the guard reaches it only there.
const REFUSED: Vault = Vault::Custom(
    "protocol Fill using p over (input: V::Vault) on origin { role R on V::Vault; run sequence Main { } finish End as (outcome: Boolean) { true }; }\n\
     pre Guard using v on V::Vault::step { self.l = 0 or self.h = 0 or protocol Fill }\n\
     post Step using v on V::Vault::step { (i = self.h and self.l = 0) or (i != self.h and self.l = 1) }\n",
);

/// The same for a universal variable's own contract that is refused: `a` runs
/// `(1, 0) -step(0)-> (1, 1)` and rests there, a state whose guard is refused,
/// so the successor relation of the state is not exactly known and the replay
/// reproduces nothing, as it does where the contract has no value.
#[trace("TC-608")]
#[test]
fn a_witness_replay_through_a_state_with_a_refused_contract_reproduces_nothing() {
    let world = World::new(REFUSED, false, &STARTS, GUARDED_CLAUSE);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[1]
        .clone();
    let (first, _) = take(&world, &initial, 0);
    let mut counterexample = exhausted();
    counterexample.traces[0].initial = 1;
    counterexample.traces[0].steps = vec![HyperStep::Model(first), HyperStep::TerminalStutter];
    counterexample.kind = HyperCounterexampleKind::WitnessExhausted {
        loop_entry: 1,
        position: 2,
    };
    counterexample.trace_position = 2;
    no_value_settlement(world.replay(&counterexample));
}

/// FR-183 "Projected" (HP-6): the engine's `Projected` counterexamples of the
/// leaky vault replay to `reproduced-with-evaluated-witness` at their
/// projected position: the one whose secret-1 run takes a skipped `mix` before
/// its visible `step`, so the traces' total lengths are 1 and 2, and the one
/// started idle, whose lengths are 1 and 1. Replaying one twice gives equal
/// results.
#[trace("TC-608")]
#[test]
fn a_projected_counterexample_replays_to_its_evaluated_witness() {
    for starts in [&MID_OPERATION, &IDLE] {
        let world = World::busy(Vault::BusyLeaky, starts, &aligned(&[]));
        let counterexample = refuted(&world);
        assert_eq!(counterexample.kind, HyperCounterexampleKind::Projected);
        let lengths: Vec<_> = counterexample
            .traces
            .iter()
            .map(|trace| trace.steps.len())
            .collect();
        assert_eq!(
            lengths.iter().max(),
            Some(if starts == &MID_OPERATION { &2 } else { &1 })
        );
        let replayed = world.replay(&counterexample).expect("the replay settles");
        assert_reproduced(replayed, ModelTraceValue::Truth(false), Some(1));
        assert_reproduced(
            world.replay(&counterexample).expect("settles"),
            ModelTraceValue::Truth(false),
            Some(1),
        );
    }
}

/// FR-183 "Projected": a `Projected` counterexample whose projected prefix is
/// not a bad prefix of the body settles `inconclusive`: both traces take the
/// same run, so the outputs never differ.
#[trace("TC-608")]
#[test]
fn a_projected_counterexample_on_which_the_body_holds_is_inconclusive() {
    let world = World::busy(Vault::BusyLeaky, &IDLE, &aligned(&[]));
    let mut counterexample = refuted(&world);
    counterexample.traces[1] = copy_counterexample(&world, &counterexample)
        .traces
        .remove(0);
    counterexample.traces[1].variable = "b".to_owned();
    assert!(matches!(
        world
            .replay(&counterexample)
            .map(fsl_replay::ModelTraceSettlement::into_observation),
        Ok(ModelTraceObservation::Inconclusive(
            DisagreementCause::Verdicts { .. }
        ))
    ));
}

/// The reason a replay gave for refusing `counterexample` as the shape it
/// breaks.
fn shape_reason(world: &World, counterexample: &HyperCounterexample) -> &'static str {
    assert!(counterexample.marks_match_kind());
    match refusal(world.replay(counterexample)) {
        ModelTraceRefusal::HyperShape { reason } => reason,
        other => panic!("expected a shape refusal, got {other:?}"),
    }
}

/// The number of visible marks of `trace`.
fn visible_marks(trace: &fsl_replay::HyperTrace) -> u64 {
    trace
        .marks
        .iter()
        .filter(|mark| **mark == StepMark::Visible)
        .count() as u64
}

/// FR-183 "Projected": the refusals that settle no result, each isolated so
/// that no other rule refuses it.
///
/// - The mark rules: every step marked skipped, so the visible counts (0 and
///   0) and the position (0) agree and only the `step` marked skipped is
///   wrong; and both runs mid-operation with their `mix` marked visible, so
///   the counts (2 and 2) and the position (2) agree and only the `mix` marked
///   visible is wrong.
/// - The count rule: a trace with a step fewer, the position being the first
///   trace's visible count.
/// - The position rule: equal counts and a position beside them.
/// - A stutter step.
/// - A joint visible step at which `μ_U` is false.
#[trace("TC-608")]
#[test]
fn a_projected_counterexample_that_breaks_a_replay_rule_is_refused() {
    let world = World::busy(Vault::BusyLeaky, &MID_OPERATION, &aligned(&[]));
    let counterexample = refuted(&world);
    // The trace that takes a skipped `mix` first, and the one that does not.
    let (long, short) = if counterexample.traces[0].steps.len() == 2 {
        (0, 1)
    } else {
        (1, 0)
    };
    assert_eq!(counterexample.traces[long].marks[0], StepMark::Skipped);

    let mut skipped_step = copy_counterexample(&world, &counterexample);
    for trace in &mut skipped_step.traces {
        trace.marks.fill(StepMark::Skipped);
    }
    skipped_step.trace_position = 0;
    assert!(shape_reason(&world, &skipped_step).contains("skipped whose operation is not in"));

    let mut visible_mix = copy_counterexample(&world, &counterexample);
    visible_mix.traces[short] = copy_counterexample(&world, &counterexample)
        .traces
        .remove(long);
    visible_mix.traces[short].variable = counterexample.traces[short].variable.clone();
    for trace in &mut visible_mix.traces {
        trace.marks = vec![StepMark::Visible; trace.steps.len()];
    }
    visible_mix.trace_position = 2;
    assert!(shape_reason(&world, &visible_mix).contains("visible whose operation is in"));

    // The first trace's visible count is the position, so only the unequal
    // counts are wrong.
    let mut fewer = copy_counterexample(&world, &counterexample);
    fewer.traces[short].steps.clear();
    fewer.traces[short].marks.clear();
    fewer.trace_position = visible_marks(&fewer.traces[0]);
    assert!(shape_reason(&world, &fewer).contains("unequal visible step counts"));

    let mut elsewhere = copy_counterexample(&world, &counterexample);
    elsewhere.trace_position = 2;
    assert!(shape_reason(&world, &elsewhere).contains("other than its visible step count"));

    let mut stutter = counterexample;
    stutter.traces[short].steps[0] = HyperStep::TerminalStutter;
    assert!(shape_reason(&world, &stutter).contains("terminal stutter"));

    // `b` takes `step(1)` where `a` takes `step(0)`: both re-execute, and
    // `μ_U` is false at the one joint visible step.
    let idle = World::busy(Vault::BusyLeaky, &IDLE, &aligned(&[]));
    let mut unmatched = refuted(&idle);
    let system = ModelSystem::new(
        idle.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        [unmatched.traces[1].initial as usize]
        .clone();
    let (step, _) = take(&idle, &initial, 1);
    unmatched.traces[1].steps = vec![HyperStep::Model(step)];
    assert_eq!(
        refusal(idle.replay(&unmatched)),
        ModelTraceRefusal::HyperUnmatched { joint: 1 }
    );
}

/// FR-183 "Projected": a prefix that is bad before its last position
/// reproduces at the position that fixes the `false`, not at the position the
/// payload names. Both runs of the idle leaky vault take a second visible
/// `step(0)` after the one that already separates their outputs (the secret-1
/// run takes a skipped `mix` before it), and the payload names position 2.
#[trace("TC-608")]
#[test]
fn a_projected_prefix_that_is_bad_early_reproduces_at_the_position_that_fixes_it() {
    let world = World::busy(Vault::BusyLeaky, &IDLE, &aligned(&[]));
    let mut counterexample = refuted(&world);
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    for trace in &mut counterexample.traces {
        let mut state = system
            .try_initial(&mut crate::route::TestRoot::new().exec())
            .expect("the fixture native initial domain constructs")[trace.initial as usize]
            .clone();
        let (_, next) = take(&world, &state, 0);
        state = next;
        if busy_of(&state) == 1 {
            let (transition, next) = system
                .successors(&state, &mut crate::route::TestRoot::new().exec())
                .expect("the vault expands")
                .successors
                .into_iter()
                .find(|(transition, _)| transition.operation().contains("/Vault/mix\""))
                .expect("mix is enabled");
            let post_state = system
                .state_key(
                    &next,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &crate::route::TestRoot::new().exec(),
                )
                .expect("a key")
                .0
                .into();
            trace.steps.push(HyperStep::Model(ModelStep {
                transition,
                post_state,
                delay: None,
            }));
            trace.marks.push(StepMark::Skipped);
            state = next;
        }
        let (step, _) = take(&world, &state, 0);
        trace.steps.push(HyperStep::Model(step));
        trace.marks.push(StepMark::Visible);
    }
    counterexample.trace_position = 2;
    assert_reproduced(
        world.replay(&counterexample).expect("the replay settles"),
        ModelTraceValue::Truth(false),
        Some(1),
    );
}

/// FR-183 "Projected": a `Lockstep` or `WitnessExhausted` counterexample of a
/// clause with `align skip` is of a kind the clause is not read as, and is
/// refused as the shape it breaks, not as an unsupported replay.
#[trace("TC-608")]
#[test]
fn a_lockstep_or_witness_counterexample_of_an_align_skip_clause_is_refused_as_a_shape() {
    let world = World::busy(Vault::BusyLeaky, &IDLE, &aligned(&[]));
    for kind in [
        HyperCounterexampleKind::Lockstep { loop_entry: 0 },
        HyperCounterexampleKind::WitnessExhausted {
            loop_entry: 0,
            position: 1,
        },
    ] {
        let mut counterexample = refuted(&world);
        counterexample.kind = kind;
        for trace in &mut counterexample.traces {
            trace.marks.clear();
        }
        assert!(shape_reason(&world, &counterexample).contains("projected"));
    }
}

/// FR-183 "Projected": a `Projected` counterexample handed in with a
/// clause that has no `align skip` list is refused as the shape it breaks.
#[trace("TC-608")]
#[test]
fn a_projected_counterexample_of_a_lockstep_clause_is_refused() {
    let projected = World::busy(Vault::BusyLeaky, &IDLE, &aligned(&[]));
    let counterexample = refuted(&projected);
    let lockstep = World::busy(
        Vault::BusyLeaky,
        &IDLE,
        &non_interference(crate::hyper_world::EQUAL_INPUTS),
    );
    assert!(matches!(
        refusal(lockstep.replay(&counterexample)),
        ModelTraceRefusal::HyperShape { .. }
    ));
}

/// FR-183-AC-3: every refusal it lists settles no result: §8.1's counterexample
/// with one trace one step shorter, with `b`'s inputs changed to 1 (both of
/// its steps, to keep its loop closed) so `μ_U` is false,
/// with one post-state key altered, a `Projected` counterexample with a
/// `step` marked skipped, and the `Lockstep` counterexample whose loop is unfair
/// under its own fairness set.
#[trace("TC-608", "FR-183-AC-3")]
#[test]
fn every_listed_refusal_settles_no_result() {
    a_counterexample_that_breaks_a_replay_rule_is_refused();
    a_projected_counterexample_that_breaks_a_replay_rule_is_refused();
    a_loop_that_is_unfair_under_its_own_fairness_set_is_refused();
}

/// `check_match_witness` of `witness` over `world`'s systems, twice, with the
/// request binding `v` to `bound`; both checks answer alike.
fn checked_witness(world: &World, bound: &str, witness: &MatchWitness) -> MatchWitnessCheck {
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let mut request = world.replay_request(&cancel);
    request.instance = vec![("v".to_owned(), bound.to_owned())];
    let mut check = || check_match_witness(&request, witness, ReplayLimits::default(), &mut exec);
    let first = check();
    assert_eq!(format!("{first:?}"), format!("{:?}", check()));
    first
}

/// The trace of `variable` from `(h, l) = (0, 0)` taking `step` with each of
/// `inputs`.
fn witness_trace(world: &World, variable: &str, inputs: [i64; 2]) -> HyperTrace {
    let system = ModelSystem::new(
        world.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let start = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("initial state 0");
    assert_eq!((high(&start), low(&start)), (0, 0));
    let (first, middle) = take(world, &start, inputs[0]);
    let (second, _) = take(world, &middle, inputs[1]);
    HyperTrace {
        variable: variable.to_owned(),
        alias: "V".to_owned(),
        initial: 0,
        steps: vec![HyperStep::Model(first), HyperStep::Model(second)],
        results: Vec::new(),
        marks: Vec::new(),
    }
}

/// The refusal of a refused match witness, which is
/// `invalid_runtime_input`/`invalid-value`.
fn witness_refusal(check: MatchWitnessCheck) -> ModelTraceRefusal {
    let MatchWitnessCheck::Refused(ReplayRefusal::ModelTrace(refusal)) = check else {
        panic!("expected a model-trace refusal, got {check:?}");
    };
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), "invalid-value");
    *refusal
}

/// FR-183-AC-8: over the secure vault and `NonInterference` at `v`, the
/// matched witness is accepted without reading the body, the unmatched one is
/// re-executed and refused at joint step 1, and one binding `v` to a key
/// outside the `vaults` universe is refused before any trace is re-executed,
/// whichever instance the request names.
#[trace("TC-608", "FR-183-AC-8")]
#[test]
fn a_match_witness_is_checked_without_the_body_against_its_instance_and_match() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let witness = |key: &str, traces: Vec<HyperTrace>| MatchWitness {
        instance: vec![("v".to_owned(), key.to_owned())],
        traces,
        loop_entry: 0,
    };
    let a = witness_trace(&world, "a", [0, 0]);

    let matched = witness(
        "v",
        vec![
            witness_trace(&world, "a", [0, 0]),
            witness_trace(&world, "b", [0, 0]),
        ],
    );
    assert!(matches!(
        checked_witness(&world, "v", &matched),
        MatchWitnessCheck::Accepted
    ));

    let partial_body =
        non_interference(EQUAL_INPUTS).replace("v.l @ a = v.l @ b", "q(v.l @ a) = q(v.l @ b)");
    let partial = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &STARTS,
        &partial_body,
        KERNEL_MOD_FUNCTION,
    );
    assert!(matches!(
        refuted(&partial).kind,
        HyperCounterexampleKind::Undefined(_)
    ));
    assert!(
        matches!(
            checked_witness(&partial, "v", &matched),
            MatchWitnessCheck::Accepted
        ),
        "an undefined body does not prevent checking the actual match"
    );

    let unmatched = witness("v", vec![a, witness_trace(&world, "b", [1, 0])]);
    let refused = witness_refusal(checked_witness(&world, "v", &unmatched));
    assert!(
        matches!(refused, ModelTraceRefusal::HyperUnmatched { joint: 1 }),
        "{refused:?}"
    );

    // No subject has initial state 7, so a re-executed trace would refuse that.
    let mut outside = witness("w", matched.traces);
    for trace in &mut outside.traces {
        trace.initial = 7;
    }
    for (bound, reason) in [
        (
            "w",
            "binds a parameter to a key that is not one of its instances",
        ),
        ("v", "names an instance other than the request's"),
    ] {
        let refused = witness_refusal(checked_witness(&world, bound, &outside));
        assert!(
            matches!(&refused, ModelTraceRefusal::HyperShape { reason: found } if *found == reason),
            "{bound}: {refused:?}"
        );
    }
}

/// The vault over a universe of `v` and `w` whose initial states hold a vault
/// under `v` alone.
fn unadmitted_w(vault: Vault) -> World {
    World::with_snapshots(
        vault,
        STARTS.iter().map(|start| vec![("v", *start)]).collect(),
        &["v", "w"],
        &non_interference(EQUAL_INPUTS),
    )
}

/// FR-183-AC-13: a match witness or a counterexample at `w`, a universe key no
/// initial state admits, is refused before any trace is re-executed; the same
/// traces at `v` are not refused for the instance.
#[trace("TC-3219", "FR-183-AC-13")]
#[test]
fn an_instance_no_initial_state_admits_is_refused_before_replay() {
    const NOT_AN_INSTANCE: &str = "binds a parameter to a key that is not one of its instances";
    let not_an_instance = |refused: &ModelTraceRefusal| matches!(refused, ModelTraceRefusal::HyperShape { reason } if *reason == NOT_AN_INSTANCE);

    let world = unadmitted_w(Vault::Secure);
    let witness = |key: &str, initial: u32| {
        let mut traces = vec![
            witness_trace(&world, "a", [0, 0]),
            witness_trace(&world, "b", [0, 0]),
        ];
        for trace in &mut traces {
            trace.initial = initial;
        }
        MatchWitness {
            instance: vec![("v".to_owned(), key.to_owned())],
            traces,
            loop_entry: 0,
        }
    };
    assert!(matches!(
        checked_witness(&world, "v", &witness("v", 0)),
        MatchWitnessCheck::Accepted
    ));
    // No subject has initial state 7, so a re-executed trace would refuse that.
    let refused = witness_refusal(checked_witness(&world, "w", &witness("w", 7)));
    assert!(not_an_instance(&refused), "{refused:?}");

    let world = unadmitted_w(Vault::Leaky);
    let counterexample = refuted(&world);
    assert_reproduced(
        world.replay(&counterexample).expect("`v` replays"),
        ModelTraceValue::Truth(false),
        Some(1),
    );
    let mut at_w = counterexample;
    at_w.instance = vec![("v".to_owned(), "w".to_owned())];
    for trace in &mut at_w.traces {
        trace.initial = 7;
    }
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let mut exec = root.exec();
    let mut request = world.replay_request(&cancel);
    request.instance = vec![("v".to_owned(), "w".to_owned())];
    let result = replay_hyper_trace_tuple(&request, &at_w, &mut exec);
    let refused = refusal(result);
    assert!(not_an_instance(&refused), "{refused:?}");
}
