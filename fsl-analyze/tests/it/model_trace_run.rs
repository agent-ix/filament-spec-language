// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-641-AC-4 (TC-1663), FR-330-AC-16 (TC-840): a model-arm behaviour reaches
//! FR-330 as `TraceInput::Model` and reports the outcome of the lasso
//! evaluator over the states its steps reconstruct. The behaviours are the
//! ones EN-1 finds over the `Counter` subject, so the steps and post-state
//! keys are the model's own.

use filament_exact::Value;
use filament_semantic_value::value_path::ValuePathSubject;
use fsl_eval::simulation::StateKey;
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    run_clause, run_clause_with_cancel, ClauseDisposition, ClauseRunRequest, ClauseRunSource,
    ClauseRunStage,
    DependencyInput, OverObject, SpineLimits, TemporalVerdict,
};
use fsl_replay::{CounterexampleKind, ModelCheckLimit, TemporalCounterexample};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_replay_clause::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{ClauseRunSelection, TraceInput};
use fsl_semantics::model::observation::ObservationLimits;
use ix_trace_rs::trace;

use crate::counter::{document, document_with_ranged_parameter, PACKAGE};
use crate::lasso_replay::found;
use crate::liveness_support::{counter, Fixture};

/// The candidate bound a model run stops its first expansion at.
const STOPS_AT: u64 = 0;

fn is_three(value: i64) -> Option<bool> {
    Some(value == 3)
}

fn is_zero(value: i64) -> Option<bool> {
    Some(value == 0)
}

fn at_most_one(value: i64) -> Option<bool> {
    Some(value <= 1)
}

/// The model-arm behaviour `payload` as a run's `TraceInput::Model`.
fn model_trace(fixture: &Fixture, payload: &TemporalCounterexample) -> TraceInput {
    let (terminal_stutter, entry) = match payload.lasso.as_ref() {
        Some(lasso) => (lasso.terminal_stutter, lasso.entry),
        None => (false, payload.prefix.len()),
    };
    let mut prefix = payload
        .prefix
        .iter()
        .map(|step| {
            step.copy_within(fixture_bounds(), fixture_storage())
                .expect("the fixture step fits")
        })
        .collect::<Vec<_>>();
    let repeat = prefix.split_off(entry.min(prefix.len()));
    TraceInput::Model {
        initial: fixture.initial[0].clone(),
        universes: fixture.initial.clone(),
        prefix,
        repeat,
        terminal_stutter,
        max_candidates: fsl_replay::spine::DEFAULT_MODEL_MAX_CANDIDATES,
    }
}

/// The selection of the fixture's clause `C` over `trace`.
fn selection(trace: TraceInput) -> ClauseRunSelection {
    ClauseRunSelection::Temporal {
        name: "C".to_owned(),
        trace,
        over: OverObject {
            population: fsl_semantics::model::key::PopulationKey::decode(format!(
                "ix://{PACKAGE}/counters"
            )),
            key: "c".to_owned(),
        },
        ledger: None,
    }
}

/// The run of the fixture's clause `C` over `trace`.
fn run(fixture: &Fixture, trace: TraceInput) -> ClauseRunReport {
    run_clause(request(fixture, trace)).expect("a request that forms always reports")
}

fn request(fixture: &Fixture, trace: TraceInput) -> ClauseRunRequest {
    ClauseRunRequest {
        clocks: Default::default(),
        source: ClauseRunSource::Program {
            identity: SourceIdentity::new("test", "model-trace"),
            path: "model-trace.native".to_owned(),
            bytes: fixture.unit.clone(),
        },
        packages: fixture.documents.packages.clone(),
        dependencies: DependencyInput::default(),
        snapshots: fixture.documents.snapshots.clone(),
        invocations: Default::default(),
        selection: selection(trace),
        package_name: "fixture".to_owned(),
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: scalar_limits(),
        cancel: Cancel::new(),
    }
}

/// The behaviour EN-1 finds against `always holds(c.value <= 1)`, and the
/// fixture of the same clause.
fn violating() -> (Fixture, TemporalCounterexample) {
    let fixture = counter(
        document_with_ranged_parameter(),
        "",
        "always holds(c.value <= 1)",
    );
    let payload = found(&fixture, at_most_one);
    assert!(
        matches!(payload.kind, CounterexampleKind::Formula),
        "{payload:?}"
    );
    (fixture, payload)
}

/// The lasso `0 -inc-> 1 -inc-> 2 -inc-> 3` ending in the terminal stutter at
/// 3, and the fixture of `always holds(c.value <= 1)` over it. The steps and
/// post-state keys are the ones EN-1 finds for a liveness clause over the
/// same subject, so they are the model's own.
fn stuttering() -> (Fixture, TemporalCounterexample) {
    let liveness = counter(document(false), "", "always eventually holds(c.value = 0)");
    let payload = found(&liveness, is_zero);
    assert_eq!(payload.prefix.len(), 3, "{payload:?}");
    assert!(
        matches!(payload.lasso.as_ref(), Some(lasso) if lasso.terminal_stutter && lasso.entry == 3),
        "{payload:?}"
    );
    let fixture = counter(document(false), "", "always holds(c.value <= 1)");
    (fixture, payload)
}

fn response_request(
    fixture: &Fixture,
    trace: TraceInput,
    guard: &str,
    endpoint: u32,
) -> ClauseRunRequest {
    let mut request = request(fixture, trace);
    let clause = crate::counter::clause_text_on(
        "C",
        &format!("on each (q: M::Counter) when ({guard})"),
        &format!("eventually[0,{endpoint}] holds(c.value = 3)"),
    );
    let ClauseRunSource::Program { bytes, .. } = &mut request.source else {
        unreachable!("the fixture supplies a native program");
    };
    *bytes =
        crate::counter::unit_text(&(crate::counter::CONTRACT.to_owned() + &clause)).into_bytes();
    request
}

#[test]
#[trace("FR-1075-AC-3")]
fn model_trace_records_the_active_endpoint_and_inactive_scope() {
    use fsl_eval::temporal::{ActivationPresence, TemporalPosition};
    use fsl_replay::spine::run_model_clause_observing_activation;

    let (fixture, payload) = stuttering();
    let cancel = Cancel::new();
    let at = TemporalPosition::new(1);
    let run = |guard, endpoint, at| {
        run_model_clause_observing_activation(
            response_request(&fixture, model_trace(&fixture, &payload), guard, endpoint),
            at,
            &cancel,
        )
        .expect("the native request reaches model evaluation")
    };
    let (narrow, narrow_activation) = run("q.value = 1", 1, at);
    let (wide, wide_activation) = run("q.value = 1", 2, at);
    assert!(
        matches!(narrow.disposition, ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 1 })),
        "{:?}", narrow.disposition,
    );
    assert!(
        matches!(wide.disposition, ClauseDisposition::Temporal(TemporalVerdict::Holds)),
        "{:?}", wide.disposition,
    );
    for activation in [narrow_activation, wide_activation] {
        let activation = activation.expect("a completed model lasso retains its activation");
        assert_eq!(activation.at, at);
        assert_eq!(activation.presence, ActivationPresence::Active);
        assert!(!activation.clause_inactive);
    }
    let witness = narrow
        .counterexample
        .expect("the narrow clause supplies a native witness");
    let fsl_replay::ClauseRunCounterexample::Model(witness) = witness else {
        panic!("the model lasso supplies the model witness arm");
    };
    assert_eq!(witness.trace_position, at);
    assert_eq!(witness.behaviour.trace_position(), Some(0));
    let (_, wrong_anchor) = run("q.value = 1", 2, TemporalPosition::new(0));
    let wrong_anchor = wrong_anchor.expect("the completed run records its requested guard");
    assert_eq!(wrong_anchor.presence, ActivationPresence::Inactive);
    assert!(!wrong_anchor.clause_inactive);
    for endpoint in [1, 2] {
        let (inactive, activation) = run("q.value < 0", endpoint, at);
        assert!(
            matches!(inactive.disposition, ClauseDisposition::Temporal(TemporalVerdict::Holds)),
            "{:?}", inactive.disposition,
        );
        assert!(inactive.counterexample.is_none());
        let ordinary = run_clause_with_cancel(
            response_request(
                &fixture,
                model_trace(&fixture, &payload),
                "q.value < 0",
                endpoint,
            ),
            &Cancel::new(),
        )
        .expect("the ordinary inactive model lasso completes");
        assert!(matches!(
            ordinary.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Holds)
        ));
        let activation = activation.expect("the inactive model lasso retains its guard reading");
        assert_eq!(activation.at, at);
        assert_eq!(activation.presence, ActivationPresence::Inactive);
        assert!(activation.clause_inactive);
    }
}

#[test]
#[trace("FR-1075-AC-3")]
fn model_trace_with_a_disabled_step_has_no_activation_evidence() {
    let (fixture, payload) = stuttering();
    let mut trace = model_trace(&fixture, &payload);
    let TraceInput::Model {
        prefix,
        terminal_stutter: true,
        ..
    } = &mut trace else {
        panic!("the fixture supplies an admitted terminal stutter");
    };
    prefix.push(
        prefix.last().expect("the counter reached 3 by a model step")
            .copy_within(fixture_bounds(), fixture_storage()).expect("the fixture step fits"),
    );
    let (report, activation) = fsl_replay::spine::run_model_clause_observing_activation(
        response_request(&fixture, trace, "q.value = 1", 1),
        fsl_eval::temporal::TemporalPosition::new(1),
        &Cancel::new(),
    )
    .expect("the native model route reports the blocked step");
    let ClauseDisposition::Admit(fsl_semantics::model::observation::AdmissionFailure::Refused(refusal)) = &report.disposition else {
        panic!("the disabled step is an admission refusal: {:?}", report.disposition);
    };
    assert!(
        refusal.fields.get("reason").is_some_and(|reason| reason.contains("not enabled")),
        "{refusal:?}",
    );
    assert!(report.counterexample.is_none());
    assert!(activation.is_none());
}

#[test]
#[trace("FR-1075-AC-3")]
fn paired_mutation_replays_the_checked_activation_and_scores_only_its_fixed_oracle() {
    use std::time::Instant;

    use crate::counter::{clause_text_on, package_from_text, unit_text, universe, CounterStarts, CONTRACT};
    use fsl_analyze::analyze::temporal_mutation::{
        assess_model_lasso, TemporalCasePurpose, TemporalCaseResult, TemporalMutationCase,
        TemporalMutationRefusal, TemporalMutationSide, TemporalSide,
    };
    use fsl_analyze::analyze::{
        AnalyzeLimits, ClauseExplorationLimits, ClauseSubject, DeadlineSupply, RunInput,
        SourceProvision, SubjectBinding,
    };
    use fsl_eval::temporal::TemporalPosition;

    let setup_started = Instant::now();
    let (mut fixture, payload) = stuttering();
    let other_initial = fixture.documents.start("other-initial", &[("c", 2)]);
    let mut body = CONTRACT.to_owned();
    for (name, guard, endpoint) in [
        ("Narrow", "q.value = 1", 1),
        ("Wide", "q.value = 1", 2),
        ("Alternate", "q.value = 1", 1),
        ("Inactive", "q.value < 0", 1),
    ] {
        body.push_str(&clause_text_on(
            name,
            &format!("on each (q: M::Counter) when ({guard})"),
            &format!("eventually[0,{endpoint}] holds(c.value = 3)"),
        ));
    }
    let unit = unit_text(&body);
    let package = package_from_text(&fixture.documents.document, &unit);
    let source = package.checker_record().source();
    let provision = SourceProvision::single(source, unit.as_bytes());
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let binding = SubjectBinding {
        packages: &fixture.documents.packages,
        snapshots: &fixture.documents.snapshots,
        initial: vec![other_initial, fixture.initial[0].clone()],
        universe_selectors: fixture.initial.clone(),
        universes: universe(&fixture.keys),
    };
    let at = TemporalPosition::new(1);
    let make_subject = |name| {
        let node = package.checked().temporal_clauses().iter()
            .find(|node| node.clause().name() == name).expect("the source declares both variants and controls");
        ClauseSubject::new(
            &RunInput::source(&package),
            binding.clone(),
            limits,
            &provision,
            &fsl_replay::node_occurrence(node),
            ClauseExplorationLimits::default(),
        ).expect("the authored claim has independent checked identity")
    };
    let original = make_subject("Narrow");
    let wide = make_subject("Wide");
    let alternate = make_subject("Alternate");
    let inactive = make_subject("Inactive");
    let run_trace = |original, names: (&str, &str), mutant, purpose, trace| {
        let side = |subject, name: &str| TemporalMutationSide {
            subject,
            source: ClauseRunSource::Program {
                identity: SourceIdentity::new(source.authority(), source.identity()),
                path: "counter.native".to_owned(),
                bytes: unit.as_bytes().to_vec(),
            },
            name: name.to_owned(),
            package_name: "package".to_owned(),
            dependencies: DependencyInput::default(),
        };
        let ClauseRunSelection::Temporal { trace, over, .. } = selection(trace) else {
            unreachable!("the fixture selects a model temporal claim");
        };
        assess_model_lasso(side(original, names.0), side(mutant, names.1), TemporalMutationCase {
            trace, over, activation: at, purpose, source_limits: SpineLimits::default(),
        }, &Cancel::new())
    };
    let run = |original, names: (&str, &str), mutant, purpose| {
        run_trace(
            original,
            names,
            mutant,
            purpose,
            model_trace(&fixture, &payload),
        )
    };
    let setup_wall = setup_started.elapsed();
    let semantic = run(&original, ("Narrow", "Wide"), &wide, TemporalCasePurpose::Semantic)
        .expect("both declared variants bind");
    let semantic_receipt = format!(
        "{:?} {:?} {:?}",
        semantic.original, semantic.mutant, semantic.result
    );
    let TemporalCaseResult::Different(witness) = semantic.result else {
        panic!("the native false outcome must replay at the actual activation: {:?}", semantic.result);
    };
    assert_eq!(witness.violated, TemporalSide::Original);
    assert_eq!(witness.witness.trace_position, at);
    let fixed = |expected_original| TemporalCasePurpose::Fixed { expected_original };
    let fixed_report = run(&original, ("Narrow", "Wide"), &wide, fixed(false)).unwrap();
    assert!(matches!(
        &fixed_report.result,
        TemporalCaseResult::Detected(_)
    ));
    let fixed_receipt = format!(
        "{:?} {:?} {:?}",
        fixed_report.original, fixed_report.mutant, fixed_report.result
    );
    assert!(matches!(
        run(&original, ("Narrow", "Wide"), &wide, fixed(true))
            .unwrap()
            .result,
        TemporalCaseResult::OracleMismatch
    ));
    assert!(matches!(
        run(&original, ("Narrow", "Alternate"), &alternate, fixed(false))
            .unwrap()
            .result,
        TemporalCaseResult::Missed
    ));
    let inactive_pair = run(&original, ("Narrow", "Inactive"), &inactive, fixed(false)).unwrap();
    assert!(matches!(inactive_pair.mutant, ClauseDisposition::Temporal(TemporalVerdict::Holds)));
    assert!(matches!(inactive_pair.result, TemporalCaseResult::Unresolved));
    // Alternate has the same source package and native false result. Use its
    // name with Narrow's checked occurrence to try to substitute that witness.
    assert!(matches!(
        run(&original, ("Alternate", "Wide"), &wide, fixed(false)),
        Err(TemporalMutationRefusal::Binding(TemporalSide::Original))
    ));

    for round in 0..11 {
        for (purpose, expected, role) in [
            (TemporalCasePurpose::Semantic, &semantic_receipt, "semantic"),
            (fixed(false), &fixed_receipt, "fixed-suite"),
        ] {
            let started = Instant::now();
            let observed = run(&original, ("Narrow", "Wide"), &wide, purpose)
                .expect("the qualified native temporal scope remains admitted");
            let receipt = format!(
                "{:?} {:?} {:?}",
                observed.original, observed.mutant, observed.result
            );
            let elapsed = started.elapsed();
            let witness_position = match &observed.result {
                TemporalCaseResult::Different(witness) | TemporalCaseResult::Detected(witness) => {
                    Some(witness.witness.trace_position.index())
                }
                _ => None,
            };
            let replay_confirmed = witness_position == Some(at.index());
            let matched = receipt == expected.as_str();
            eprintln!(
                "{}",
                serde_json::json!({
                    "schema": "fsl-temporal-mutation-native-observation/1",
                    "qualification": "native_only_no_temporal_candidate",
                    "candidate_route": null,
                    "censor_status": "no_temporal_accelerated_candidate",
                    "case": "bounded-response-over-admitted-model-lasso",
                    "role": role,
                    "round": round,
                    "route": "fsl_analyze::analyze::temporal_mutation::assess_model_lasso",
                    "workers": 1,
                    "setup_wall_ns_separate": setup_wall.as_nanos(),
                    "measured_wall_ns": elapsed.as_nanos(),
                    "measurement_scope": "request-side construction through native paired clause readings, replay settlement, and full Debug receipt string; outer JSON and stderr write excluded",
                    "possible_mutant_trace_pairs": 1,
                    "assessed_mutant_trace_pairs": 1,
                    "initial_pair_clause_evaluations": 2,
                    "additional_native_witness_replay": "settle invokes the existing confirm path for each detected difference; replay cell count is not exposed",
                    "witness_replay_confirmed": replay_confirmed,
                    "witness_trace_position": witness_position,
                    "matches_first_receipt": matched,
                    "complete_debug_receipt": receipt,
                    "complete_debug_receipt_bytes": receipt.len(),
                    "performance_status": "not_qualified_no_candidate"
                })
                .to_string()
            );
            assert!(
                matched,
                "round {round} {role} temporal receipt changed: {receipt}"
            );
            assert!(
                replay_confirmed,
                "round {round} {role} lacks its active replayed witness"
            );
        }
    }

    let mut disabled_trace = model_trace(&fixture, &payload);
    let TraceInput::Model {
        prefix,
        terminal_stutter: true,
        ..
    } = &mut disabled_trace else {
        panic!("the fixture supplies an admitted terminal stutter");
    };
    prefix.push(
        prefix
            .last()
            .expect("the counter reached 3 by a model step")
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("the fixture step fits"),
    );
    let refused_pair = run_trace(
        &original,
        ("Narrow", "Wide"),
        &wide,
        fixed(false),
        disabled_trace,
    )
    .expect("the paired fixed route preserves the native admission refusal");
    for disposition in [&refused_pair.original, &refused_pair.mutant] {
        let ClauseDisposition::Admit(fsl_semantics::model::observation::AdmissionFailure::Refused(
            refusal,
        )) = disposition
        else {
            panic!("the disabled model step keeps its typed refusal: {disposition:?}");
        };
        assert!(
            refusal
                .fields
                .get("reason")
                .is_some_and(|reason| reason.contains("not enabled")),
            "{refusal:?}",
        );
    }
    assert!(matches!(refused_pair.result, TemporalCaseResult::Unresolved));
}

/// FR-641-AC-4, FR-330-AC-16: over the model lasso `0, 1, 2, 3` and its
/// terminal stutter, `always holds(c.value <= 1)` is violated at position 0.
/// The decisive atom is read at position 2, the first state where it is
/// false, over that state's observation: no quantifier decides it, so the
/// element is the atom's value `false` at the root of the counter's own
/// observation.
#[trace("TC-1663", "FR-641-AC-4", "TC-840", "FR-330-AC-16")]
#[test]
fn a_model_trace_reports_violated_with_a_decisive_position() {
    let (fixture, payload) = stuttering();
    let report = run(&fixture, model_trace(&fixture, &payload));
    assert!(
        matches!(
            report.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })
        ),
        "{:?}",
        report.disposition
    );
    let decisive = report
        .decisive
        .expect("a violation names its decisive atom");
    assert_eq!(decisive.position, Some(2));
    assert_eq!(decisive.quantifier, None);
    assert_eq!(decisive.index, None);
    assert!(
        matches!(decisive.element, Value::Boolean(false)),
        "{:?}",
        decisive.element
    );
    assert_eq!(
        decisive.value_path.observation.identity,
        "filament.simulation.state"
    );
    assert!(decisive.value_path.steps.is_empty());
    let ValuePathSubject::Object(reference) = &decisive.value_path.subject else {
        panic!("{:?}", decisive.value_path.subject);
    };
    assert_eq!(reference.object().as_str(), "c");
}

/// FR-641-AC-4: the same lasso answers a clause that holds over every state it
/// visits.
#[trace("TC-1663", "FR-641-AC-4")]
#[test]
fn a_model_trace_holds_over_every_state_it_visits() {
    let liveness = counter(
        document_with_ranged_parameter(),
        "",
        "always eventually holds(c.value = 3)",
    );
    let payload = found(&liveness, is_three);
    assert!(payload.lasso.is_some(), "{payload:?}");
    let holds = counter(
        document_with_ranged_parameter(),
        "",
        "always holds(c.value <= 3)",
    );
    let report = run(&holds, model_trace(&holds, &payload));
    assert!(
        matches!(
            report.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Holds)
        ),
        "{:?}",
        report.disposition
    );
}

/// FR-645-AC-2, FR-329-AC-3: a model behaviour whose loop holds no step is
/// refused `empty-lasso-loop` at stage `evaluate`, never read as a finite
/// prefix, and the request member it is about is the model's `loop`.
#[trace("TC-1670", "FR-645-AC-2", "FR-329-AC-3")]
#[test]
fn a_model_trace_with_an_empty_loop_is_refused() {
    let liveness = counter(
        document_with_ranged_parameter(),
        "",
        "always eventually holds(c.value = 3)",
    );
    let mut payload = found(&liveness, is_three);
    payload.lasso = None;
    let holds = counter(
        document_with_ranged_parameter(),
        "",
        "always holds(c.value <= 3)",
    );
    let trace = model_trace(&holds, &payload);
    assert_eq!(
        trace.request_pointer("empty-lasso-loop"),
        "selection.temporal.trace.model.loop"
    );
    let report = run(&holds, trace);
    let ClauseDisposition::TraceRefused(refusal) = &report.disposition else {
        panic!("{:?}", report.disposition);
    };
    assert_eq!(refusal.reason, "empty-lasso-loop");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
}

/// FR-203, FR-255: an expansion that stops at a caller-raisable bound is an
/// `incomplete` run naming the bound, its value and the setting that raises
/// it, never a verdict and never `pending` (exit 0).
#[trace("TC-1663", "FR-641-AC-4")]
#[trace("FR-267-AC-14")]
#[test]
fn a_model_trace_whose_expansion_stops_is_incomplete_naming_the_limit() {
    let (fixture, payload) = stuttering();
    // A zero candidate bound stops the first expansion.
    let TraceInput::Model {
        initial,
        universes,
        prefix,
        repeat,
        terminal_stutter,
        ..
    } = model_trace(&fixture, &payload)
    else {
        unreachable!("model_trace builds a model trace");
    };
    let trace = TraceInput::Model {
        initial,
        universes,
        prefix,
        repeat,
        terminal_stutter,
        max_candidates: STOPS_AT,
    };
    let report = run(&fixture, trace);
    let ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(reached)) =
        &report.disposition
    else {
        panic!("{:?}", report.disposition);
    };
    assert_eq!(
        reached.setting,
        Some(ModelCheckLimit::MaxCandidates.setting())
    );
    assert_eq!(reached.bound, Some(STOPS_AT));
    let setting = "expansion.max_candidates";
    assert_eq!(reached.setting, Some(setting));
    assert_eq!(
        report.disposition.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
    assert_ne!(report.disposition.exit_code(), 0);
    // The record reads back as the limit it wrote.
    let bytes = fsl_replay::spine::write_clause_run_result(&report).expect("the report writes");
    let written: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
    // The incomplete temporal row retains its common execution stop.
    assert_eq!(
        written["disposition"]["temporal"]["kind"], "incomplete",
        "{written}"
    );
    let outcome = &written["disposition"]["outcome"];
    assert_eq!(outcome["kind"], "stopped", "{written}");
    assert_eq!(
        outcome["stop"]["bound"],
        reached.bound.expect("a bound").to_string(),
        "{written}"
    );
    assert_eq!(outcome["stop"]["setting"], setting, "{written}");
    let fsl_replay::spine::NativeRunResult::Clause(read_back) =
        fsl_replay::spine::read_native_run_result(&bytes).expect("the written record reads back")
    else {
        panic!("the clause result writer selects a clause result");
    };
    // FR-267: the `incomplete` row of a stage `evaluate` temporal
    // disposition has no truth and an `unavailable` basis.
    assert_eq!(read_back.stage(), "evaluate");
    assert_eq!(read_back.category(), "incomplete");
    assert_eq!(read_back.basis(), "unavailable");
    assert_eq!(read_back.truth(), None);
    assert!(matches!(
        read_back.outcome(),
        Some(fsl_replay::spine::NativeRunOutcome::Stopped(stop)) if stop == reached
    ));
}

/// FR-330 "Admit": a post-state no successor of the step has refuses with
/// `invalid_runtime_input`/`invalid-value`, never a verdict.
#[trace("TC-1663", "FR-641-AC-4")]
#[test]
fn a_model_trace_with_an_unreachable_post_state_is_refused() {
    let (fixture, payload) = violating();
    let TraceInput::Model {
        initial,
        universes,
        mut prefix,
        mut repeat,
        terminal_stutter,
        max_candidates,
    } = model_trace(&fixture, &payload)
    else {
        unreachable!("model_trace builds a model trace");
    };
    // A post-state key no successor of the step has.
    if let Some(last) = repeat.last_mut().or(prefix.last_mut()) {
        last.post_state = StateKey::from_canonical_bytes(b"[]".to_vec());
    }
    let report = run(
        &fixture,
        TraceInput::Model {
            initial,
            universes,
            prefix,
            repeat,
            terminal_stutter,
            max_candidates,
        },
    );
    assert!(
        !matches!(report.disposition, ClauseDisposition::Temporal(_)),
        "{:?}",
        report.disposition
    );
}

/// The `stuttering` behaviour with the candidate bound `max_candidates`.
fn stuttering_under(max_candidates: u64) -> ClauseRunReport {
    let (fixture, payload) = stuttering();
    run(&fixture, model_trace_with_bound(&fixture, &payload, max_candidates))
}

fn model_trace_with_bound(
    fixture: &Fixture,
    payload: &TemporalCounterexample,
    bound: u64,
) -> TraceInput {
    let mut trace = model_trace(fixture, payload);
    let TraceInput::Model {
        max_candidates, ..
    } = &mut trace
    else {
        unreachable!("model_trace builds a model trace");
    };
    *max_candidates = bound;
    trace
}

/// The most candidates any one step of the `stuttering` behaviour expands.
const LARGEST_STEP: u64 = 5;

/// FR-641-AC-7 (TC-2246): a bound below the candidates a step expands stops
/// the run `incomplete`, exit 22, naming `max_candidates`, the bound and
/// `expansion.max_candidates`, with no truth, no counterexample and no
/// decisive record.
#[trace("TC-2246", "FR-641-AC-7")]
#[trace("FR-267-AC-43", "FSpec-FR-352-AC-30")]
#[test]
fn a_model_trace_over_its_candidate_bound_is_incomplete() {
    let report = stuttering_under(LARGEST_STEP - 1);
    let ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(reached)) =
        &report.disposition
    else {
        panic!("{:?}", report.disposition);
    };
    assert_eq!(
        reached.setting,
        Some(ModelCheckLimit::MaxCandidates.setting())
    );
    assert_eq!(reached.bound, Some(LARGEST_STEP - 1));
    assert_eq!(reached.setting, Some("expansion.max_candidates"));
    assert_eq!(report.disposition.exit_code(), 22);
    assert!(report.counterexample.is_none() && report.decisive.is_none());
    let bytes = fsl_replay::spine::write_clause_run_result(&report).expect("the report writes");
    let written: serde_json::Value = serde_json::from_slice(&bytes).expect("JSON");
    assert_eq!(
        written["disposition"]["outcome"],
        serde_json::json!({
            "kind": "stopped",
            "stop": {
                "cause": "search-limit",
                "setting": "expansion.max_candidates",
                "bound": (LARGEST_STEP - 1).to_string(),
                "needed": {"kind": "exact", "amount": LARGEST_STEP.to_string(), "unit": "count"},
                "location": null, "call_stack": null, "position": null
            }
        }),
        "{written}"
    );
    let fsl_replay::spine::NativeRunResult::Clause(read_back) =
        fsl_replay::spine::read_native_run_result(&bytes).expect("the written record reads back")
    else {
        panic!("the clause result writer selects a clause result");
    };
    assert!(matches!(
        read_back.outcome(),
        Some(fsl_replay::spine::NativeRunOutcome::Stopped(stop)) if stop == reached
    ));
}

#[trace("FR-267-AC-43", "FSpec-FR-352-AC-30")]
#[test]
fn a_model_trace_stop_keeps_the_refused_candidate_on_both_routes() {
    use filament_exact::{Needed, StopNeeded, StopUnit};
    use fsl_replay::spine::{PackageEmissionLimits, PackageSnapshotRequest};

    let (fixture, behavior) = stuttering();
    let source = run(&fixture, model_trace_with_bound(&fixture, &behavior, 1));
    let handoff =
        crate::model_settle_support::handoff_package(&fixture.package, &fixture.documents.packages);
    let bare = handoff.bare();
    let cancel = Cancel::new();
    let root = crate::route::TestRoot::with_cancel(&cancel);
    let ctx = root.exec();
    let limits = SpineLimits::default();
    let packages = &fixture.documents.packages;
    let model = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare, packages, limits.model, ctx.bounds(), ctx.builder(),
    )
    .expect("the original package admits");
    let model = model.with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            ctx.bounds(), ctx.builder(),
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let claim = &fixture.claims[0];
    let (clause, _) = model.temporal_run_clause_with_source(
        claim,
        filament_semantic_value::checking::CheckingLimits::default().nodes(),
        ctx.bounds(),
        ctx.builder(),
    ).expect("the package carries its clause");
    let input = fsl_replay::PackageModelCheckInput::from(model.input());
    let ClauseRunSelection::Temporal { trace, over, .. } =
        selection(model_trace_with_bound(&fixture, &behavior, 1))
    else {
        unreachable!("temporal selection");
    };
    let packaged = fsl_replay::spine::run_package_snapshots(&PackageSnapshotRequest {
        sources: &[],
        progress_capacity: limits.progress.covered_positions,
        package: &bare,
        input: &input,
        name: "C",
        clause: Some((&clause, claim.node())),
        packages,
        model_limits: limits.model,
        snapshots: &fixture.documents.snapshots,
        observation_limits: ObservationLimits::default(),
        accounting: scalar_limits(),
        trace: &trace,
        over: &over,
        ledger: None,
        emit: PackageEmissionLimits::default().emit(),
        cancel: &cancel,
    }).expect("the package route reports");
    let schema: serde_json::Value =
        serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the outcome schema compiles");
    for report in [&source, &packaged] {
        let ClauseDisposition::Temporal(TemporalVerdict::ExpansionLimitReached(stop)) =
            &report.disposition
        else {
            panic!("the second candidate stops the run: {:?}", report.disposition);
        };
        assert_eq!(stop.bound, Some(1));
        assert_eq!(stop.needed, Some(StopNeeded { amount: Needed::Exact(2), unit: StopUnit::Count }));
        let bytes = fsl_replay::spine::write_clause_run_result(report).unwrap();
        let fsl_replay::spine::NativeRunResult::Clause(read) =
            fsl_replay::spine::read_native_run_result(&bytes).unwrap()
        else {
            panic!("the written stop is a clause result");
        };
        assert!(matches!(read.outcome(), Some(fsl_replay::spine::NativeRunOutcome::Stopped(restored))
            if restored == stop));
        let native: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let monitor = fsl_replay::outcome::OutcomeDocument::from_clause_runs(
            Some(fsl_replay::outcome::OutcomeStage::S6a), [("C", report)],
        ).unwrap();
        let monitor = fsl_command::outcome_format::outcome_document_bytes(&monitor).unwrap();
        let mut monitor: serde_json::Value = serde_json::from_slice(&monitor).unwrap();
        assert_eq!(monitor["items"][0]["cause"], native["disposition"]["outcome"]);
        assert!(schema.is_valid(&monitor), "{monitor}");
        monitor["items"][0]["cause"]["setting"] = serde_json::json!("expansion.max_candidates");
        assert!(!schema.is_valid(&monitor), "a common stop has no legacy setting sibling");
    }
}

/// FR-641-AC-7: a step with exactly `max_candidates` candidates is expanded
/// in full, so the bound equal to the largest step reports FR-330-AC-16's
/// outcome, as the default bound does, never `incomplete`.
#[trace("TC-2246", "FR-641-AC-7")]
#[test]
fn a_model_trace_at_exactly_its_candidate_bound_reports_the_violation() {
    for bound in [
        LARGEST_STEP,
        LARGEST_STEP + 1,
        fsl_replay::spine::DEFAULT_MODEL_MAX_CANDIDATES,
    ] {
        let report = stuttering_under(bound);
        assert!(
            matches!(
                report.disposition,
                ClauseDisposition::Temporal(TemporalVerdict::Violated { at: 0 })
            ),
            "bound {bound}: {:?}",
            report.disposition
        );
    }
}

/// FR-641-AC-8, FSpec FR-352-AC-19: the result `command::run` writes for a
/// `model` trace (`write_clause_run_result_for` with the request's selection)
/// carries the effective candidate bound as its `limits` member, the default
/// written out; a bound of 5, which expands every step in full, gives a
/// document otherwise equal to the default's.
#[trace("TC-2299", "FR-641-AC-8", "FSpec-TC-1701", "FSpec-FR-352-AC-19")]
#[test]
fn a_model_trace_result_writes_its_limits() {
    let written = |bound: u64| {
        let (fixture, payload) = stuttering();
        let trace = || {
            let mut trace = model_trace(&fixture, &payload);
            let TraceInput::Model { max_candidates, .. } = &mut trace else {
                unreachable!("model_trace builds a model trace");
            };
            *max_candidates = bound;
            trace
        };
        let report = run(&fixture, trace());
        let bytes =
            fsl_replay::spine::write_clause_run_result_for(&report, Some(&selection(trace())))
                .expect("the report writes");
        serde_json::from_slice::<serde_json::Value>(&bytes).expect("JSON")
    };
    let default = written(fsl_replay::spine::DEFAULT_MODEL_MAX_CANDIDATES);
    assert_eq!(
        default["limits"],
        serde_json::json!({"expansion.max_candidates": "1000000"}),
        "{default}"
    );
    let five = written(LARGEST_STEP);
    assert_eq!(
        five["limits"],
        serde_json::json!({"expansion.max_candidates": "5"}),
        "{five}"
    );
    let without_limits = |document: &serde_json::Value| {
        let mut document = document.clone();
        if let Some(members) = document.as_object_mut() {
            members.remove("limits");
        }
        document
    };
    assert_eq!(without_limits(&default), without_limits(&five));
}
