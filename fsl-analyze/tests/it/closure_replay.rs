// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-128-AC-10 to AC-14: the replay of FSpec FR-364's `closure-stutter` lasso
//! over the `Counter` subject. Every lasso is written by hand, since EN-1 may
//! find another violating lasso, and the item selects `stutter_closure`
//! through `ModelTraceSubject` or, on the reference-literal source route,
//! through the entry's own argument.

use crate::route::TestRoot;
use filament_exact::Cancel;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{StateKey, TransitionSystem};
use fsl_foundation::diagnostic::Code;
use fsl_replay::{
    replay_checked_source_model_trace, replay_model_trace_with_temporal_selections,
    settle_model_check_over_stutter_closure, ClosureRule, ClosureStutter, CounterexampleKind,
    DisagreementCause, InconclusiveCause, Lasso, ModelCheckLimits, ModelCheckOutcome, ModelStep,
    ModelTraceObservation, ModelTraceRefusal, ModelTraceReplayResult, ModelTraceSubject,
    ModelTraceValue, ReplayLimits, ReplayRefusal, RunStats, StepSite, TemporalCounterexample,
    TerminalValue,
};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::counter;
use crate::counter::{
    document, document_with_ranged_parameter, subject, value, CounterStarts, CONTRACT,
};
use crate::lasso_replay::{clause_identity, found, refusal, subject_of};
use crate::liveness_support::{counter, fixture_in_mode, is_zero, Fixture};
use crate::model_settle_support::{envelope_at, request};

const FORMULA: &str = "always eventually holds(c.value = 3)";
const ZERO: &str = "always eventually holds(c.value = 0)";

fn copy_occurrence(
    occurrence: &filament_semantic_value::provenance::OccurrenceKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> filament_semantic_value::provenance::OccurrenceKey {
    let role = filament_exact::Role::construct(
        occurrence.origin().role().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("fixture claim role copies within bounds");
    let origin = filament_exact::Origin::construct(
        role,
        occurrence.origin().ordinal(),
        bounds,
        storage,
    )
    .expect("fixture claim origin copies within bounds");
    filament_semantic_value::provenance::OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(occurrence.node().view(), bounds, storage)
            .expect("fixture claim identity copies within bounds"),
        origin,
    )
}

#[test]
#[trace("FSpec-FR-362-AC-3", "FSpec-FR-362-AC-9")]
fn alternating_enabled_identities_are_weak_each_fair_but_not_weak_whole_fair() {
    // TC-291's phase is `value`, Toggle is `inc`, and Op(x) is `setTo(n)`.
    let domain = document_with_ranged_parameter();
    let body = "pre Phase using v on M::Counter::inc { self.value = 1 or self.value = 2 }\n\
        post Toggle using v on M::Counter::inc { (pre(self.value) = 1 and self.value = 2) or (pre(self.value) = 2 and self.value = 1) }\n\
        pre Enabled using v on M::Counter::setTo { self.value = n }\n\
        post Op using v on M::Counter::setTo { self.value = pre(self.value) }\n";
    for (fairness, accepts_starvation) in [
        ("fair weak each M::Counter::setTo;", true),
        ("fair weak whole M::Counter::setTo;", false),
        ("fair strong each M::Counter::setTo;", false),
        ("fair strong whole M::Counter::setTo;", false),
    ] {
        let fixture =
            crate::liveness_support::fixture(domain.clone(), body, fairness, FORMULA, &[("c", 1)]);
        for taking_both in [false, true] {
            let moves: &[(&str, i64)] = if taking_both {
                &[("setTo", 1), ("inc", 2), ("setTo", 2), ("inc", 1)]
            } else {
                &[("inc", 2), ("inc", 1)]
            };
            let (prefix, _) = walk(&fixture, moves);
            let payload = TemporalCounterexample {
                initial_state: 0,
                prefix,
                over_binding: Some(ModelInstance {
                    population: crate::counter::key("counters"),
                    key: "c".to_owned(),
                }),
                fairness: fixture.clauses[0].fairness().to_vec(),
                kind: CounterexampleKind::Formula,
                lasso: Some(Lasso {
                    entry: 0,
                    terminal_stutter: false,
                    terminal_stutter_delay: None,
                }),
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            };
            assert_eq!(
                fixture.values(&payload, "c"),
                if taking_both {
                    vec![1, 1, 2, 2, 1]
                } else {
                    vec![1, 2, 1]
                }
            );
            let replayed = replay_entry(&fixture, payload, false);
            if taking_both || accepts_starvation {
                assert!(
                    matches!(
                        replayed.as_ref().map(|actual| actual.settlement()),
                        Ok(ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            ..
                        })
                    ),
                    "{fairness}, taking_both={taking_both}: {replayed:?}"
                );
            } else {
                assert!(
                    matches!(replayed, Err(ReplayRefusal::UnfairLasso { ref constraint })
                    if *constraint == fixture.clauses[0].fairness()[0]),
                    "{fairness}: {replayed:?}"
                );
            }
        }
    }
}

fn system(fixture: &Fixture) -> ModelSystem<'_> {
    ModelSystem::new(
        subject(
            &fixture.package,
            &fixture.documents,
            fixture.initial.clone(),
            &fixture.keys,
        )
        .simulation,
        &mut TestRoot::new().exec(),
    )
    .expect("the subject admits")
}

fn key_of(system: &ModelSystem<'_>, state: &ModelSimState) -> StateKey {
    StateKey::from_canonical_bytes(
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &TestRoot::new().exec(),
            )
            .expect("the state encodes")
            .0,
    )
}

/// The model steps that take `Counter` from its initial state through each
/// `(operation, value reached)` move, and the key of the state they end at.
fn walk(fixture: &Fixture, moves: &[(&str, i64)]) -> (Vec<ModelStep>, StateKey) {
    let system = system(fixture);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut current = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut steps = Vec::new();
    for (operation, reached) in moves {
        let text = system
            .operations()
            .into_iter()
            .find(|(_, name, _)| *name == *operation)
            .map(|(_, _, text)| text)
            .expect("the operation is declared");
        let (transition, next) = system
            .successors(&current, &mut exec)
            .expect("the state expands")
            .successors
            .into_iter()
            .find(|(transition, state)| {
                transition.operation() == text && value(state, "c") == *reached
            })
            .expect("a move of the operation reaches the value");
        steps.push(ModelStep {
            transition,
            post_state: key_of(&system, &next),
            delay: None,
        });
        current = next;
    }
    let key = key_of(&system, &current);
    (steps, key)
}

/// The counterexample whose sole loop step is a closure stutter at the
/// state `stem` reaches, recorded under `key`.
fn closure_lasso(fixture: &Fixture, stem: Vec<ModelStep>, key: StateKey) -> TemporalCounterexample {
    TemporalCounterexample {
        initial_state: 0,
        over_binding: Some(ModelInstance {
            population: crate::counter::key("counters"),
            key: "c".to_owned(),
        }),
        fairness: fixture.clauses[0].fairness().to_vec(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: stem.len(),
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        prefix: stem,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: vec![ClosureStutter {
            site: StepSite::Loop(0),
            post_state: key,
            delay: None,
        }],
    }
}

/// The replay entry of a package-route-free source replay, with the item
/// selecting `stutter_closure` or not.
fn replay_entry(
    fixture: &Fixture,
    payload: TemporalCounterexample,
    selected: bool,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let (node, occurrence) = clause_identity(fixture);
    crate::model_intake_support::replay_model_trace_with_temporal_selections(
        request(
            &fixture.package,
            &fixture.temporal_clock_selections,
            &fixture.documents.document,
            fixture.documents.snapshot_bytes(),
            &fixture.unit,
        ),
        &ModelTraceSubject {
            stutter_closure: selected,
            ..subject_of(fixture)
        },
        &envelope_at(payload, node, occurrence),
        None,
        &fixture.temporal_clock_selections,
        ReplayLimits::default(),
        &filament_exact::Cancel::new(),
    )
}

fn each_activation_fixture() -> crate::liveness_support::Fixture {
    let document = counter::document_with_ranged_parameter();
    let body = format!(
        "{}post SetTo using v on M::Counter::setTo {{ self.value = n }}\n",
        CONTRACT
    );
    let activation = "on each (q: M::Counter)";
    let formula = "always[0,1] holds(c.value = 0)";
    let (package, clauses) =
        counter::package_with_activated_clause(&document, &body, "C", activation, formula);
    let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&package);
    let unit = counter::unit_text(&(body + &counter::clause_text_on("C", activation, formula)))
        .into_bytes();
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = vec![documents.start("s0", &[("c", 0)])];
    crate::liveness_support::Fixture {
        claims: crate::liveness_support::claims_of(&package),
        package,
        temporal_clock_selections,
        clauses,
        documents,
        initial,
        keys: vec!["c"],
        unit,
    }
}

/// A bounded `on each` clause can open a new window at the last supplied
/// position even when the prefix length reaches the origin's horizon.
#[trace("FSpec-FR-331-AC-87")]
#[test]
fn each_activation_at_horizon_end_keeps_finite_prefix_open() {
    let fixture = each_activation_fixture();
    let (prefix, _) = walk(&fixture, &[("setTo", 0)]);
    let payload = TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: Some(ModelInstance {
            population: crate::counter::key("counters"),
            key: "c".to_owned(),
        }),
        fairness: fixture.clauses[0].fairness().to_vec(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let (cause, ..) = refusal(replay_entry(&fixture, payload, false));
    assert!(
        matches!(
            cause,
            ModelTraceRefusal::PrefixShort {
                horizon: 1,
                positions: 2
            }
        ),
        "{cause:?}"
    );
}

/// Exact replay rejects a typed argument outside a random parameter's support.
#[trace("FSpec-FR-485-AC-18")]
#[test]
fn exact_transition_replay_rejects_argument_outside_random_support() {
    let body = format!(
        "{}post SetTo using v on M::Counter::setTo {{ self.value = n }}\n\
         random Counter::setTo(n) ~ {{ 0: 1 }};\n",
        CONTRACT
    );
    let fixture = crate::liveness_support::fixture(
        counter::document_with_ranged_parameter(),
        &body,
        "",
        "always eventually holds(c.value = 0)",
        &[("c", 0)],
    );
    let system = system(&fixture);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let initial = system
        .try_initial(&mut exec)
        .expect("the initial state is admitted")[0]
        .clone();
    let (operation, text) = system
        .operations()
        .into_iter()
        .find(|(_, name, _)| *name == "setTo")
        .map(|(_, name, text)| (name.to_owned(), text.to_owned()))
        .expect("setTo is declared");
    let valid = system
        .successors(&initial, &mut exec)
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.operation() == text)
        .map(|(transition, _)| transition)
        .expect("the supported setTo value is enabled");
    assert_eq!(valid.arguments(), [r#"{"type":"integer","value":"0"}"#]);
    let outside_support = ModelTransition::new(
        text,
        valid.receiver().map(str::to_owned),
        vec![r#"{"type":"integer","value":"1"}"#.to_owned()],
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("the typed argument is a canonical transition");
    let cases = system
        .operation_cases_for_transition(&initial, &outside_support, &|_| true, &mut exec)
        .expect("exact application checks the supplied transition")
        .expect("the operation is admitted");
    assert!(cases.steps.is_empty(), "{operation}: {cases:?}");
    assert_eq!(cases.enabled, 0, "{operation}: {cases:?}");
}

/// Exact replay checks references nested inside optional operation arguments.
#[trace("FSpec-FR-485-AC-18")]
#[test]
fn exact_transition_replay_rejects_nested_option_with_missing_reference() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&counter::document_with_ranged_parameter())
            .expect("Counter document");
    let parameter = &mut document["types"][1]["operations"][1]["params"][0];
    parameter["typeRef"] = serde_json::json!(format!("ix://{}/Counter", counter::PACKAGE));
    parameter["presence"] = serde_json::json!("optional");
    parameter["nullable"] = serde_json::json!(true);
    let fixture = crate::liveness_support::fixture(
        serde_json::to_vec(&document).expect("optional reference document"),
        "",
        "",
        "always eventually holds(c.value = 0)",
        &[("c", 0)],
    );
    let system = system(&fixture);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let initial = system
        .try_initial(&mut exec)
        .expect("the initial state is admitted")[0]
        .clone();
    let operation = system
        .operations()
        .into_iter()
        .find(|(_, name, _)| *name == "setTo")
        .map(|(_, _, operation)| operation.to_owned())
        .expect("setTo is declared");
    let receiver = system
        .successors(&initial, &mut exec)
        .expect("the state expands")
        .successors
        .into_iter()
        .next()
        .and_then(|(transition, _)| transition.receiver().map(str::to_owned))
        .expect("the state has a native receiver");
    let reference: serde_json::Value =
        serde_json::from_str(&receiver).expect("canonical receiver reference");
    let live_argument = serde_json::json!({"type": "option", "value": reference});
    let live = ModelTransition::new(
        operation.clone(),
        Some(receiver.clone()),
        vec![serde_json::to_string(&live_argument).expect("live option argument")],
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("the live typed argument is canonical");
    let live_cases = system
        .operation_cases_for_transition(&initial, &live, &|_| true, &mut exec)
        .expect("exact application checks the live transition")
        .expect("the operation and live reference are admitted");
    assert!(live_cases.enabled > 0, "{live_cases:?}");
    let mut missing_argument: serde_json::Value =
        serde_json::from_str(&serde_json::to_string(&live_argument).expect("live JSON"))
            .expect("live option value");
    missing_argument["value"]["identity"] = serde_json::json!("missing");
    let forged = ModelTransition::new(
        operation,
        Some(receiver),
        vec![serde_json::to_string(&missing_argument).expect("forged option argument")],
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("the typed argument is a canonical transition");
    let cases = system
        .operation_cases_for_transition(&initial, &forged, &|_| true, &mut exec)
        .expect("exact application checks the supplied transition");
    assert!(
        cases
            .as_ref()
            .is_none_or(|cases| cases.steps.is_empty() && cases.enabled == 0),
        "the missing nested reference is rejected: {cases:?}"
    );
}

/// Exact replay admits a state-present subtype reference for a base parameter.
#[trace("FSpec-FR-485-AC-18")]
#[test]
fn exact_transition_replay_admits_reference_to_present_subtype() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&counter::document_with_ranged_parameter())
            .expect("Counter document");
    let counter_type = format!("ix://{}/Counter", counter::PACKAGE);
    let derived_type = format!("ix://{}/Derived", counter::PACKAGE);
    document["types"][1]["operations"][1]["params"][0]["typeRef"] = serde_json::json!(counter_type);
    document["types"][1]["operations"][1]["params"][0]["nullable"] = serde_json::json!(false);
    document["types"]
        .as_array_mut()
        .expect("type declarations")
        .push(serde_json::json!({
            "identity": derived_type,
            "displayName": "Derived",
            "kind": {"module": counter::PACKAGE, "name": "object_type"},
            "roles": [],
            "origin": {"generated": {"generatorIdentity": derived_type, "generatorVersion": "1.0.0", "inputIdentities": [derived_type]}},
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "supertypes": [counter_type], "fields": [], "operations": [], "relationships": []
        }));
    document["populations"][0]["members"] = serde_json::json!([derived_type]);
    let mut fixture = crate::liveness_support::fixture(
        serde_json::to_vec(&document).expect("subtype document"),
        "",
        "",
        "always eventually holds(c.value = 0)",
        &[],
    );
    fixture.initial = vec![fixture.documents.write(
        "derived-start",
        counter::PACKAGE,
        vec![serde_json::json!({
            "population": format!("ix://{}/counters", counter::PACKAGE),
            "complete": true,
            "objects": [{
                "key": "c", "type": format!("ix://{}/Derived", counter::PACKAGE),
                "fields": {"value": {"integer": "0"}}
            }]
        })],
    )];
    fixture.keys = vec!["c"];
    let system = system(&fixture);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let initial = system
        .try_initial(&mut exec)
        .expect("the subtype initial state is admitted")[0]
        .clone();
    let operation = system
        .operations()
        .into_iter()
        .find(|(_, name, _)| *name == "setTo")
        .map(|(_, _, operation)| operation.to_owned())
        .expect("setTo is declared");
    let (transition, ordinary_post) = system
        .successors(&initial, &mut exec)
        .expect("the subtype state expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.operation() == operation)
        .expect("the base-typed parameter accepts the subtype reference");
    let ordinary_post_key = key_of(&system, &ordinary_post);
    let cases = system
        .operation_cases_for_transition(&initial, &transition, &|_| true, &mut exec)
        .expect("exact application checks the supplied transition")
        .expect("the operation is admitted");
    assert_eq!(cases.enabled, 1, "{cases:?}");
    assert!(
        cases
            .steps
            .iter()
            .any(|step| key_of(&system, &step.post) == ordinary_post_key),
        "the exact result includes the ordinary subtype witness: {cases:?}"
    );
}

/// The reference-literal source route, which bypasses `ModelTraceSubject`.
fn replay_reference_route(
    fixture: &Fixture,
    payload: TemporalCounterexample,
    selected: bool,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let (node_key, occurrence) = clause_identity(fixture);
    let simulation = subject(
        &fixture.package,
        &fixture.documents,
        fixture.initial.clone(),
        &fixture.keys,
    )
    .simulation;
    let checked =
        fsl_replay::checked_subject(&simulation, Vec::new()).expect("the checked source subject");
    let root = TestRoot::new();
    replay_checked_source_model_trace(
        &checked,
        &envelope_at(payload, node_key, occurrence),
        selected,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &mut root.exec(),
    )
}

/// Both entries that replay a model trace, each over the same payload.
fn both_routes(
    fixture: &Fixture,
    payload: &TemporalCounterexample,
    selected: bool,
) -> [Result<ModelTraceReplayResult, ReplayRefusal>; 2] {
    [
        replay_entry(fixture, payload.fixture_copy(), selected),
        replay_reference_route(fixture, payload.fixture_copy(), selected),
    ]
}

fn reproduced_at(result: Result<ModelTraceReplayResult, ReplayRefusal>) -> Option<u64> {
    match result.expect("replays").into_observations().0 {
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            trace_position,
        } => trace_position,
        other => panic!("expected a reproduction, got {other:?}"),
    }
}

/// The pointer and rule a closure-stutter refusal names, with its catalog code.
fn closure_refusal(result: Result<ModelTraceReplayResult, ReplayRefusal>) -> (String, ClosureRule) {
    let (refused, code, cause) = refusal(result);
    assert_eq!((code, cause), (Code::InvalidRuntimeInput, "invalid-value"));
    match refused {
        ModelTraceRefusal::ClosureStutter { pointer, rule } => (pointer, rule),
        other => panic!("expected a closure-stutter refusal, got {other:?}"),
    }
}

/// FR-128-AC-10: the closure stutter at the initial state (empty stem) and at
/// the state one `inc` reaches (non-empty stem) reproduce at position 0 when
/// the item selects `stutter_closure`, and refuse at `/loop/0/transition/type`
/// when it does not.
#[trace("TC-523", "FR-128-AC-10")]
#[test]
fn a_closure_lasso_reproduces_over_an_empty_and_a_non_empty_stem() {
    let empty = counter(document(false), "", FORMULA);
    let (stem, key) = walk(&empty, &[]);
    assert!(stem.is_empty());
    let payload = closure_lasso(&empty, stem, key);
    for result in both_routes(&empty, &payload, true) {
        assert_eq!(reproduced_at(result), Some(0));
    }

    let stemmed = counter(document(false), "", ZERO);
    let (stem, key) = walk(&stemmed, &[("inc", 1)]);
    let payload = closure_lasso(&stemmed, stem, key);
    for result in both_routes(&stemmed, &payload, true) {
        assert_eq!(reproduced_at(result), Some(0));
    }

    for (fixture, payload) in [
        (&stemmed, payload),
        (
            &empty,
            closure_lasso(&empty, Vec::new(), walk(&empty, &[]).1),
        ),
    ] {
        for result in both_routes(fixture, &payload, false) {
            assert_eq!(
                closure_refusal(result),
                ("/loop/0/transition/type".to_owned(), ClosureRule::Alphabet)
            );
        }
    }
}

/// FR-128-AC-11 and FR-330 "Admit": the native model entry reads the closed
/// alphabet, selecting no `stutter_closure`, so it refuses a closure lasso at
/// its `/loop/0/transition/type` as the alphabet refusal, never as an open
/// loop, while the selected model entry reproduces the same payload.
#[trace("TC-523", "FR-128-AC-11")]
#[test]
fn the_native_admit_entry_refuses_a_closure_lasso_at_its_alphabet() {
    let fixture = counter(document(false), "", FORMULA);
    let (stem, key) = walk(&fixture, &[]);
    let payload = closure_lasso(&fixture, stem, key);
    assert_eq!(
        reproduced_at(replay_entry(&fixture, payload.fixture_copy(), true,)),
        Some(0)
    );
    let system = system(&fixture);
    let root = TestRoot::new();
    let letters = system
        .clause_letters(&fixture.package.checked().temporal_clauses()[0], &root.exec())
        .expect("the clause's letters");
    let Err(ReplayRefusal::ModelTrace(refusal)) = fsl_replay::evaluate_model_trace(
        &system,
        &payload,
        &fixture.clauses[0],
        &letters,
        &mut root.exec(),
    ) else {
        panic!("the native entry refuses the closure lasso");
    };
    assert_eq!(
        *refusal,
        ModelTraceRefusal::ClosureStutter {
            pointer: "/loop/0/transition/type".to_owned(),
            rule: ClosureRule::Alphabet,
        }
    );
}

/// FR-128-AC-11: each refusal names FSpec FR-364's pointer, in its order, and
/// settles no result; the reference-literal source route refuses each alike.
#[trace("TC-523", "FR-128-AC-11")]
#[test]
fn a_misplaced_closure_step_refuses_at_its_pointer_in_the_normative_order() {
    let fixture = counter(document(false), "", ZERO);
    let (stem, key) = walk(&fixture, &[("inc", 1)]);
    let sole = closure_lasso(&fixture, stem, key.clone());
    let site = |site, delay| ClosureStutter {
        site,
        post_state: key.clone(),
        delay,
    };
    let zero = || Some(fixture_rational(0, 1));

    let mut cases: Vec<(&str, TemporalCounterexample, &str, ClosureRule)> = Vec::new();

    let mut in_prefix = sole.fixture_copy();
    in_prefix
        .closure_stutters
        .insert(0, site(StepSite::Prefix(0), None));
    cases.push((
        "a closure step in the prefix",
        in_prefix,
        "/prefix/0/transition/type",
        ClosureRule::Placement,
    ));

    // The loop is a closure step and a model step.
    let mut two_step = sole.fixture_copy();
    two_step.lasso = Some(Lasso {
        entry: 0,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    cases.push((
        "a loop of two steps, the closure first",
        two_step,
        "/loop/0/transition/type",
        ClosureRule::Placement,
    ));

    let mut undefined = sole.fixture_copy();
    undefined.kind = CounterexampleKind::UndefinedEvaluation(fsl_replay::UndefinedEvaluation {
        site: fsl_replay::UndefinedSite {
            position: 1,
            state_key: key.clone(),
            locus: fsl_replay::UndefinedLocus::Activation,
            transition: None,
            time: None,
        },
        cause: fsl_eval::temporal::UndefinedCause::Kernel(
            filament_exact::Undefined::DivisionByZero,
        ),
    });
    cases.push((
        "an undefined-evaluation counterexample",
        undefined,
        "/loop/0/transition/type",
        ClosureRule::Kind,
    ));

    let mut delayed = sole.fixture_copy();
    delayed.closure_stutters[0].delay = zero();
    cases.push((
        "a delay member of zero",
        delayed,
        "/loop/0/delay",
        ClosureRule::Delay,
    ));

    // The order: the prefix step is refused at its type, not its delay, and
    // before a later loop step that fails too.
    let mut prefix_with_delay = sole.fixture_copy();
    prefix_with_delay
        .closure_stutters
        .insert(0, site(StepSite::Prefix(0), zero()));
    cases.push((
        "a prefix step with a delay",
        prefix_with_delay,
        "/prefix/0/transition/type",
        ClosureRule::Placement,
    ));
    let mut prefix_then_loop = sole.fixture_copy();
    prefix_then_loop.closure_stutters[0].delay = zero();
    prefix_then_loop
        .closure_stutters
        .insert(0, site(StepSite::Prefix(0), None));
    cases.push((
        "a prefix step before a failing loop step",
        prefix_then_loop,
        "/prefix/0/transition/type",
        ClosureRule::Placement,
    ));

    // After re-execution: the loop at the terminal value 3, and a key that is
    // not the entry's.
    let (to_three, three) = walk(&fixture, &[("inc", 1), ("inc", 2), ("inc", 3)]);
    cases.push((
        "a terminal loop state",
        closure_lasso(&fixture, to_three, three),
        "/loop/0/transition",
        ClosureRule::Terminal,
    ));
    let (_, two) = walk(&fixture, &[("inc", 1), ("inc", 2)]);
    cases.push((
        "another state's key",
        closure_lasso(&fixture, sole.prefix, two),
        "/loop/0/post_state",
        ClosureRule::PostState,
    ));

    for (name, payload, pointer, rule) in cases {
        for result in both_routes(&fixture, &payload, true) {
            assert_eq!(
                closure_refusal(result),
                (pointer.to_owned(), rule),
                "{name}"
            );
        }
    }
}

/// FR-128-AC-12: the closure step takes no transition and satisfies no
/// constraint, so a weak or strong constraint, whole or `each`, that is
/// enabled at the loop's state makes the lasso unfair, and one that is
/// disabled there leaves it fair. The terminal stutter is unchanged.
#[trace("TC-523", "FR-128-AC-12")]
#[test]
fn a_closure_lasso_is_fair_only_where_the_constraint_is_disabled() {
    for fairness in [
        "fair weak M::Counter::inc;",
        "fair strong M::Counter::inc;",
        "fair weak each M::Counter::inc;",
        "fair strong each M::Counter::inc;",
    ] {
        let fixture = counter(document_with_ranged_parameter(), fairness, ZERO);

        // At value 3 `inc` is disabled, while `setTo` keeps the state
        // non-terminal.
        let (stem, key) = walk(&fixture, &[("inc", 1), ("inc", 2), ("inc", 3)]);
        let disabled = closure_lasso(&fixture, stem, key);
        for result in both_routes(&fixture, &disabled, true) {
            assert_eq!(reproduced_at(result), Some(0), "{fairness}");
        }

        let (stem, key) = walk(&fixture, &[("inc", 1)]);
        let enabled = closure_lasso(&fixture, stem, key);
        let constraint = fixture.clauses[0].fairness()[0].clone();
        for result in both_routes(&fixture, &enabled, true) {
            let Err(ReplayRefusal::UnfairLasso { constraint: named }) = result else {
                panic!("{fairness}: expected an unfair lasso, got {result:?}");
            };
            assert_eq!(named, constraint, "{fairness}");
        }
    }

    // The terminal stutter at value 3 replays as before, with or without the
    // flag.
    let terminal = counter(document(false), "", ZERO);
    let payload = found(&terminal, is_zero);
    assert!(payload
        .lasso
        .as_ref()
        .is_some_and(|lasso| lasso.terminal_stutter));
    assert!(payload.closure_stutters.is_empty());
    for selected in [false, true] {
        for result in both_routes(&terminal, &payload, selected) {
            assert_eq!(reproduced_at(result), Some(0));
        }
    }
}

/// FR-128-AC-13: a closure lasso whose atoms read true at every position
/// settles `inconclusive`, `ReplayParity` by `Verdicts`, and one whose atom
/// reads undefined settles `inconclusive` with `NoValue`.
#[trace("TC-523", "FR-128-AC-13")]
#[test]
fn a_closure_lasso_the_evaluator_does_not_refute_disagrees() {
    let fixture = counter(document(false), "", "always eventually holds(c.value >= 0)");
    let (stem, key) = walk(&fixture, &[]);
    let payload = closure_lasso(&fixture, stem, key);

    for result in both_routes(&fixture, &payload, true) {
        let ModelTraceObservation::Inconclusive(cause) =
            result.expect("replays").into_observations().0
        else {
            panic!("a true claim disagrees with the refutation");
        };
        assert!(
            matches!(cause, DisagreementCause::Verdicts { .. }),
            "{cause:?}"
        );
    }
    let partial = fixture_in_mode(
        document(false),
        &format!("{CONTRACT}function remainder using v(x: Integer): Integer pure {{ 6 mod x }}\n"),
        "",
        "always eventually holds(remainder(c.value) >= 0)",
        &[("c", 0)],
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let (stem, key) = walk(&partial, &[]);
    let partial_payload = closure_lasso(&partial, stem, key);
    for result in both_routes(&partial, &partial_payload, true) {
        let ModelTraceObservation::Inconclusive(cause) =
            result.expect("replays").into_observations().0
        else {
            panic!("an undefined atom completes no value");
        };
        assert!(
            matches!(cause, DisagreementCause::NoValue { .. }),
            "{cause:?}"
        );
    }

    // The item that offered the lasso settles `inconclusive` with the item
    // cause `ReplayParity`, carrying that disagreement.
    let model = subject(
        &partial.package,
        &partial.documents,
        partial.initial.clone(),
        &partial.keys,
    );
    let request = fsl_replay::CertificateRequest {
        subject: fsl_replay::checked_subject(&model.simulation, Vec::new())
            .expect("the partial source subject"),
        temporal_clock_selections: &partial.temporal_clock_selections,
        item: fsl_replay::CheckItem::Clause {
            claim: &partial.claims[0],
        },
        package_provision: fsl_package::provide_package(
            &partial.package,
            &partial.temporal_clock_selections,
            fsl_package::EmitLimits::fixture(),
            &filament_exact::Cancel::new(),
        )
        .map(Some),
        smt_encoding: Default::default(),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let fixture = FixtureContext::new();
    let claim = copy_occurrence(&partial.claims[0], fixture.bounds(), fixture.storage());
    let claim_node = fsl_foundation::node_wire::node_key_from_view(
        claim.node().view(),
        fixture.bounds(),
        fixture.storage(),
    )
        .expect("fixture claim identity copies within bounds");
    let root = TestRoot::new();
    let settled = settle_model_check_over_stutter_closure(
        ModelCheckOutcome::Violated {
            counterexample: Box::new(partial_payload),
            stats: RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &request,
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::Configured(
                partial.temporal_clock_selections.clone(),
            ),
            reading: None,
            replay: Ok(crate::model_settle_support::source_trace_data(
                &partial.package,
                &partial.unit,
                claim_node,
                claim,
                &partial.temporal_clock_selections,
            )),
        },
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(
        matches!(
            &settled.value(),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(
                DisagreementCause::NoValue { .. }
            ))
        ),
        "{:?}",
        settled.value()
    );
    assert!(settled.counterexample().is_none());
}

/// Both native replay entries read the authored atom after re-executing a
/// genuine stem, even when a supplied formula witness claims the opposite.
#[trace("FR-1051-AC-16")]
#[test]
fn model_and_checked_source_replay_rederive_the_authored_atom() {
    for (formula, refuted) in [
        ("always eventually holds(c.value >= 0)", false),
        (ZERO, true),
    ] {
        let fixture = counter(document(false), "", formula);
        let (stem, key) = walk(&fixture, &[("inc", 1)]);
        assert_eq!(stem.len(), 1);
        let payload = closure_lasso(&fixture, stem, key);
        for replayed in both_routes(&fixture, &payload, true) {
            let replayed = replayed.expect("the native clause and genuine stem admit");
            if refuted {
                assert!(
                    matches!(
                        replayed.settlement(),
                        ModelTraceObservation::Reproduced {
                            value: ModelTraceValue::Truth(false),
                            ..
                        }
                    ),
                    "{replayed:?}"
                );
            } else {
                assert!(
                    matches!(
                        replayed.settlement(),
                        ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
                    ),
                    "{replayed:?}"
                );
            }
        }
    }
}

/// FR-128-AC-13, FSpec FR-364 "Named limit": a constructed engine lasso with a
/// closure stutter among its model steps is written without the stutter, and
/// the written lasso, on which the stutter-sensitive clause is true, settles
/// `inconclusive`, `ReplayParity` by `Verdicts`, never `reproduced`. The
/// mixed form itself is no closure lasso and refuses placement.
#[trace("TC-523", "FR-128-AC-13", "FSpec-FR-364-AC-29")]
#[test]
fn a_mixed_loop_is_written_without_its_closure_stutter_and_never_refutes() {
    let clause = "(always (holds(c.value = 1) implies not once[1,1] holds(c.value = 1))) \
                  and (always eventually holds(c.value = 2))";
    let fixture = counter(document_with_ranged_parameter(), "", clause);
    // Product walk: inc (to 1); then the loop closure at 1, inc (to 2),
    // setTo(1) (back to 1).
    let (steps, key) = walk(&fixture, &[("inc", 1), ("inc", 2), ("setTo", 1)]);
    let mut engine = closure_lasso(&fixture, steps, key);
    engine.lasso = Some(Lasso {
        entry: 1,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    assert!(engine.closure_loop().is_none());

    let (pointer, rule) = closure_refusal(replay_entry(&fixture, engine.fixture_copy(), true));
    assert_eq!(
        (pointer.as_str(), rule),
        ("/loop/0/transition/type", ClosureRule::Placement)
    );

    let mut unbound = engine.fixture_copy();
    unbound.over_binding = None;
    let wire = fsl_replay::temporal_wire(&unbound, None, None).expect("the lasso is spelled");
    assert_eq!(wire["prefix"].as_array().map(Vec::len), Some(1));
    assert_eq!(
        wire["loop"].as_array().map(Vec::len),
        Some(2),
        "the closure stutter is dropped: inc and setTo remain"
    );
    let mut written = fsl_replay::read_temporal_counterexample::<ModelTransition>(&wire)
        .expect("the written lasso reads back");
    assert!(written.closure_stutters.is_empty());
    written.over_binding = engine.over_binding.clone();
    for result in both_routes(&fixture, &written, true) {
        let ModelTraceObservation::Inconclusive(cause) =
            result.expect("replays").into_observations().0
        else {
            panic!("the written lasso is true, so it never reproduces");
        };
        assert!(
            matches!(cause, DisagreementCause::Verdicts { .. }),
            "{cause:?}"
        );
    }
}
