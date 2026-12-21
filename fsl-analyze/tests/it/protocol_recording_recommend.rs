// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recorded `recommend` steps matched against the native protocol prefix
//! (FSpec FR-737, FR-822) on the genuine source and package routes.

use std::sync::Arc;

use crate::protocol_recording_fixture_handoffs::{
    advance, raw_step, with_fixture_routes_for, FixtureModel,
};
use crate::recording_fixture::native_fixture_bounds;
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingAssessment, RecordingCause, RecordingObligation,
    RecordingRefusal, RecordingVerdict,
};
use fsl_analyze::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings;
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{
    ProtocolState, ProtocolSystem, ProtocolTransition, Sc, StepKind,
};
use fsl_eval::simulation::{SubjectSystem as _, TransitionSystem as _};
use fsl_foundation::WorkflowInstanceKey;
use fsl_replay::{
    ConformanceRecoveryOutcome, NativeProtocolPrefixMember, NativeProtocolPrefixRefusal,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// An observe-only role recommends the call another role then applies.
const REVIEW: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/litmus";
pre Room using v on M::Cell::add { self.id = 0 and self.v < 2 }
post AddOne using v on M::Cell::add { self.v - pre(self.v) = 1 }
protocol Review using pp over (k: M::Core) on origin {
observe role Buyer on M::Cell;
role Seller on M::Cell;
run sequence Main {
recommend Advise by Buyer on M::Cell::add contracts [Room] as (advice: Boolean) { true };
attempt Apply by Seller on M::Cell::add contracts [Room, AddOne] as (applied: Boolean) { true };
recommend Again by Buyer on M::Cell::add contracts [Room] as (again: Boolean) { true };
event Noted by Seller as (noted: Boolean) { true };
}
finish Closed as (closed: Boolean) { true };
}
"#;

const WORKFLOW: &[u8] = b"w-1";

fn without_advice() -> String {
    REVIEW.replace(
        "recommend Advise by Buyer on M::Cell::add contracts [Room] as (advice: Boolean) { true };\n",
        "",
    )
}

fn execution_instance() -> Value {
    json!({"authority": "test/workflow", "kind": "workflow-instance", "identity": WORKFLOW})
}

fn selected() -> WorkflowInstanceKey {
    WorkflowInstanceKey::try_new("test/workflow".into(), WORKFLOW.to_vec())
        .expect("authored opaque workflow key")
}

/// The genuine native `Main/Advise` then `Main/Apply` steps from the initial
/// state, with the full key of each successor.
struct Native {
    selector: usize,
    initial: Value,
    advise: Value,
    apply: Value,
}

fn native(system: &ProtocolSystem<'_, Sc>, advice: bool) -> Native {
    let bounds = native_fixture_bounds(system);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let (selector, state) = system
        .try_initial(&mut ctx)
        .expect("authentic initial states")
        .into_iter()
        .enumerate()
        .next()
        .expect("one initial selector");
    let initial_key = system
        .encoded_state_key(&state, system.identity_limits(), &ctx)
        .expect("initial state key");
    let initial = json!(fsl_replay::shared_wire::StateLocus::from(&initial_key));
    let (advise, state) = if advice {
        let (step, next) = advance(system, &state, |step| step.kind() == StepKind::Recommend);
        (raw_step(system, &step, &next), next)
    } else {
        (Value::Null, state)
    };
    let (apply, next) = advance(system, &state, |step| step.kind() == StepKind::Attempt);
    Native {
        selector,
        initial,
        advise,
        apply: raw_step(system, &apply, &next),
    }
}

fn recommend_observation(native: &Native) -> Value {
    json!({"kind": "recommend", "node": "Review::Main::Advise", "role": "Buyer",
        "record": native.advise["transition"]["recommendation"]})
}

fn apply_observation() -> Value {
    json!({"kind": "attempt", "node": "Review::Main::Apply", "role": "Seller",
        "instance": execution_instance(), "keys": {"attempt": "apply-1"}, "outcome": "successful"})
}

fn document(
    observations: Vec<Value>,
    local_order: Value,
    selector: usize,
    prefix: Vec<Value>,
    bindings: Value,
) -> Value {
    let n = observations.len();
    let l = prefix.len();
    json!({"format": "filament.protocol-recording/1", "protocol": "Review",
        "identity": {"authority": "test", "identity": "recording"},
        "execution_instance": execution_instance(),
        "observations": observations, "local_order": local_order,
        "correlations": [], "closure": {"state": "open", "premises": []},
        "lifecycle": {"initial_state": selector, "prefix": prefix, "bindings": bindings,
            "horizon": {"observations": n, "checkpoint": l}}})
}

/// The Advise-then-Apply recording: the recommendation bound to step 0 and
/// the successful attempt bound to step 1.
fn review_recording(native: &Native) -> Value {
    document(
        vec![recommend_observation(native), apply_observation()],
        json!({"Buyer": [0], "Seller": [1]}),
        native.selector,
        vec![native.advise.clone(), native.apply.clone()],
        json!([{"observation": 0, "transition": 0}, {"observation": 1, "transition": 1}]),
    )
}

fn assess(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    recording: &Value,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    assess_in(system, budget, cancel, recording, Some(&selected()), None)
}

/// [`assess`] with an origin or on-each workflow selection.
fn assess_in(
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    recording: &Value,
    selection: Option<&WorkflowInstanceKey>,
    bindings: Option<&RecordingWorkflowBindings>,
) -> Result<Arc<RecordingAssessment>, RecordingRefusal> {
    recording_assessment_native(
        system,
        &serde_json::to_vec(recording).expect("recording bytes"),
        &fsl_semantics::model::observation::DocumentRef {
            authority: "test".into(),
            identity: "recording".into(),
        },
        fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
            compensation_limits: &Default::default(),
            execution_instance: selection,
            workflow_bindings: bindings,
        },
        budget,
        &mut crate::route::TestRoot::with_cancel(cancel).exec(),
        NativeJoinLocus {
            source: NativeJoinLocusSource::PreparationOutput(0),
            form: "recording-recommend-fixture",
        },
    )
}

fn admitted(
    route: &str,
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    recording: &Value,
) -> Arc<RecordingAssessment> {
    assess(system, budget, cancel, recording)
        .unwrap_or_else(|error| panic!("{route}: the authored rows must admit: {error}"))
}

fn diagnostic(assessed: &RecordingAssessment) -> String {
    let native = assessed.native_facts().expect("retained native facts");
    format!(
        "evidence={:?}; prefix={:?}; owner={:?}; summary={:?}",
        native.evidence_refusal(),
        native.prefix_refusal(),
        native.owner_refusal(),
        native.instance_recovery()
    )
}

/// The recording settles with lifecycle authority: no refusal, and one
/// instance summary for the selected workflow instance.
fn settled_outcome(route: &str, assessed: &RecordingAssessment) -> ConformanceRecoveryOutcome {
    let native = assessed.native_facts().expect("retained native facts");
    assert!(
        native.evidence_refusal().is_none()
            && native.prefix_refusal().is_none()
            && native.owner_refusal().is_none(),
        "{route}: {}",
        diagnostic(assessed)
    );
    let summaries = native
        .instance_recovery()
        .unwrap_or_else(|| panic!("{route}: lifecycle authority: {}", diagnostic(assessed)));
    assert_eq!(summaries.len(), 1, "{route}");
    assert_eq!(summaries[0].instance, selected(), "{route}");
    summaries[0].outcome
}

/// The raw rows are retained: one enabledness row for each observation, each
/// naming its own observation, and the published output carries every row
/// with no lifecycle summary. With no summary the caller declines the item
/// `incomplete-input` (FR-059), since only complete native coverage makes the
/// summaries publishable.
fn rows_retained(route: &str, assessed: &RecordingAssessment, observations: &[&str]) {
    for (position, node) in observations.iter().enumerate() {
        let rows: Vec<_> = assessed
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "enabledness" && row.witness == [position])
            .collect();
        assert_eq!(rows.len(), 1, "{route}: observation {position}: {rows:?}");
        assert_eq!(
            rows[0].obligation.node.as_deref(),
            Some(*node),
            "{route}: observation {position}"
        );
    }
    let published = assessed
        .safe_output()
        .unwrap_or_else(|| panic!("{route}: the raw rows are published"));
    assert_eq!(
        published.obligations.len(),
        assessed.obligations().len(),
        "{route}"
    );
    assert!(
        published.instance_recovery.is_none(),
        "{route}: no lifecycle summary is published"
    );
}

/// The lifecycle refusal at `pointer`, with the raw rows of `observations`
/// kept. Its only native cause is the prefix reader's own post-key mismatch
/// for a `/lifecycle/prefix/<k>/post_state` pointer, and none otherwise.
fn refused_at(route: &str, assessed: &RecordingAssessment, pointer: &str, observations: &[&str]) {
    let native = assessed.native_facts().expect("retained native facts");
    let refusal = native
        .evidence_refusal()
        .unwrap_or_else(|| panic!("{route}: expected {pointer}: {}", diagnostic(assessed)));
    assert_eq!(refusal.pointer(), Some(pointer), "{route}: {refusal:?}");
    assert_eq!(refusal.cause(), "invalid-value", "{route}: {refusal:?}");
    let post_key = pointer
        .strip_prefix("/lifecycle/prefix/")
        .and_then(|rest| rest.strip_suffix("/post_state"))
        .map(|step| NativeProtocolPrefixRefusal::Mismatch {
            step: step.parse().expect("a prefix step"),
            member: NativeProtocolPrefixMember::PostState,
        });
    assert_eq!(
        native.prefix_refusal(),
        post_key.as_ref(),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(
        native.owner_refusal().is_none(),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(native.instance_recovery().is_none(), "{route}");
    rows_retained(route, assessed, observations);
}

/// Lifecycle authority is unavailable with no refusal of any kind: missing
/// coverage, with the raw rows of `observations` kept.
fn incomplete(route: &str, assessed: &RecordingAssessment, observations: &[&str]) {
    let native = assessed.native_facts().expect("retained native facts");
    assert!(
        native.evidence_refusal().is_none()
            && native.prefix_refusal().is_none()
            && native.owner_refusal().is_none(),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(
        native.instance_recovery().is_none(),
        "{route}: lifecycle authority is unavailable: {}",
        diagnostic(assessed)
    );
    rows_retained(route, assessed, observations);
}

/// The wrapper at `step` is no successor the protocol offers there. The
/// existing prefix reader leaves lifecycle authority unavailable for any such
/// wrapper, as missing coverage and never an evidence refusal; the recording
/// is never accepted as conforming.
fn not_offered(route: &str, assessed: &RecordingAssessment, step: usize, observations: &[&str]) {
    let native = assessed.native_facts().expect("retained native facts");
    assert_eq!(
        native.prefix_refusal(),
        Some(&NativeProtocolPrefixRefusal::Mismatch {
            step,
            member: NativeProtocolPrefixMember::Transition,
        }),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(
        native.evidence_refusal().is_none() && native.owner_refusal().is_none(),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(native.instance_recovery().is_none(), "{route}");
    rows_retained(route, assessed, observations);
}

const ADVISE: &str = "Review::Main::Advise";
const APPLY: &str = "Review::Main::Apply";

/// Run `inspect` on the source route. The package recording slice
/// (`package_recording_supported`) admits no `recommend` control, so the
/// package route does not hold this protocol for recording assessment.
fn with_review(
    source: &str,
    inspect: impl Fn(&str, &ProtocolSystem<'_, Sc>, &ReferenceBudget, &Cancel),
) {
    with_fixture_routes_for(
        source,
        "Review",
        FixtureModel::Litmus,
        None,
        |route, _, system, budget, cancel, _| {
            if route == "source" {
                inspect(route, system, budget, cancel);
            }
        },
    );
}

/// The canonical state-key document of a `{key}` locus.
fn decoded(post_state: &Value) -> Value {
    let locus =
        fsl_replay::shared_wire::StateLocus::read(post_state).expect("a canonical state locus");
    serde_json::from_slice(locus.key().as_bytes()).expect("a canonical JSON state key")
}

fn encoded(key: &Value) -> Value {
    let bytes = filament_canonical::to_vec(key, filament_canonical::Limits::new(u64::MAX))
        .expect("canonical key bytes");
    json!(fsl_replay::shared_wire::StateLocus::from(
        &fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
    ))
}

/// One obligation row without its publication key, whose anchor names the
/// declaring protocol text, and with every witness index moved by `shift`.
fn row(entry: &RecordingObligation, shift: usize) -> impl PartialEq + std::fmt::Debug {
    (
        entry.obligation.clone(),
        entry.verdict,
        entry.cause,
        entry
            .witness
            .iter()
            .map(|index| index + shift)
            .collect::<Vec<_>>(),
        entry.attempt_outcomes.clone(),
        entry.violations.clone(),
        entry.awaiting.clone(),
    )
}

/// The enabledness verdict and cause of the only enabledness row of the
/// observation at `position`.
fn enabledness(
    assessed: &RecordingAssessment,
    position: usize,
) -> (RecordingVerdict, Option<RecordingCause>) {
    let rows: Vec<_> = assessed
        .obligations()
        .iter()
        .filter(|row| row.obligation.kind == "enabledness" && row.witness == [position])
        .collect();
    assert_eq!(
        rows.len(),
        1,
        "one enabledness row per observation: {rows:?}"
    );
    (rows[0].verdict, rows[0].cause)
}

/// The raw rows of a recording of `observations` in `state`, with no
/// lifecycle prefix: they are kept whatever the lifecycle outcome. A closed
/// history names the premises of `premises`.
fn history(
    route: &str,
    system: &ProtocolSystem<'_, Sc>,
    (budget, cancel): (&ReferenceBudget, &Cancel),
    observations: Vec<Value>,
    local_order: Value,
    (state, premises): (&str, Value),
) -> Arc<RecordingAssessment> {
    let mut recording = document(observations, local_order, 0, Vec::new(), json!([]));
    recording["closure"] = json!({"state": state, "premises": premises});
    admitted(route, system, budget, cancel, &recording)
}

fn raw_rows(
    route: &str,
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    observations: Vec<Value>,
    local_order: Value,
) -> Arc<RecordingAssessment> {
    history(
        route,
        system,
        (budget, cancel),
        observations,
        local_order,
        ("open", json!([])),
    )
}

/// The open and the closed history of `observations`, with the verdict each
/// gives the omitted predecessor's dependent step at `position`.
fn omitted(
    route: &str,
    system: &ProtocolSystem<'_, Sc>,
    (budget, cancel): (&ReferenceBudget, &Cancel),
    (observations, local_order): (Vec<Value>, Value),
    premises: Value,
    position: usize,
) {
    for (state, premises, expected) in [
        ("open", json!([]), (RecordingVerdict::Pending, None)),
        (
            "closed",
            premises,
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
        ),
    ] {
        let assessed = history(
            route,
            system,
            (budget, cancel),
            observations.clone(),
            local_order.clone(),
            (state, premises),
        );
        assert_eq!(
            enabledness(&assessed, position),
            expected,
            "{route}: {state} history"
        );
    }
}

fn closed_premises() -> Value {
    json!([{"kind": "execution", "node": "Review::Closed"}])
}

fn advise_by(role: &str) -> Value {
    json!({"kind": "recommend", "node": ADVISE, "role": role, "record": {}})
}

/// SR-013 FND-001, SR-014 FND-001: [Advise, Apply] against `Apply` alone over
/// the protocol without `Advise`, each over its own genuine prefix.
#[test]
#[trace("FSpec-FR-737-AC-15", "FR-895-AC-70")]
fn review_recording_with_advise_before_apply_settles_like_apply_alone_without_the_step() {
    let without = std::cell::RefCell::new(None);
    with_review(&without_advice(), |route, system, budget, cancel| {
        let native = native(system, false);
        let recording = document(
            vec![apply_observation()],
            json!({"Seller": [0]}),
            native.selector,
            vec![native.apply.clone()],
            json!([{"observation": 0, "transition": 0}]),
        );
        let assessed = admitted(route, system, budget, cancel, &recording);
        // Apply is observation 0 here and 1 with the step.
        without.replace(Some((
            settled_outcome(route, &assessed),
            assessed.global().clone(),
            assessed.closure().clone(),
            assessed
                .obligations()
                .iter()
                .map(|entry| row(entry, 1))
                .collect::<Vec<_>>(),
        )));
    });
    let (outcome, global, closure, common) = without
        .into_inner()
        .expect("the recording without the step was assessed");
    assert_eq!(outcome, ConformanceRecoveryOutcome::Untriggered);
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let assessed = admitted(route, system, budget, cancel, &review_recording(&native));
        assert_ne!(assessed.global().label, "refuted", "{route}");
        assert_eq!(
            enabledness(&assessed, 1),
            (RecordingVerdict::Satisfied, None),
            "{route}: another role's recommendation is no enabledness predecessor"
        );
        assert_eq!(settled_outcome(route, &assessed), outcome, "{route}");
        assert_eq!(assessed.global(), &global, "{route}");
        assert_eq!(assessed.closure(), &closure, "{route}");
        let mut extra: Vec<&RecordingObligation> = assessed.obligations().iter().collect();
        for expected in &common {
            let at = extra
                .iter()
                .position(|entry| row(entry, 0) == *expected)
                .unwrap_or_else(|| panic!("{route}: no row equals {expected:?}: {extra:?}"));
            extra.remove(at);
        }
        // The extra rows are exactly the observed Advise step's own: its one
        // enabledness row and its one `as (...) { true }` constraint row,
        // both satisfied.
        let kinds: Vec<&str> = extra
            .iter()
            .map(|entry| entry.obligation.kind.as_str())
            .collect();
        assert_eq!(kinds, ["enabledness", "constraint"], "{route}: {extra:?}");
        for advise in extra {
            assert_eq!(advise.obligation.node.as_deref(), Some(ADVISE), "{route}");
            assert_eq!(advise.witness, [0], "{route}");
            assert_eq!(
                (advise.verdict, advise.cause),
                (RecordingVerdict::Satisfied, None),
                "{route}"
            );
            assert!(
                advise.attempt_outcomes.is_none()
                    && advise.violations.is_empty()
                    && advise.awaiting.is_empty(),
                "{route}: {advise:?}"
            );
        }
    });
}

/// SR-014 FND-002: a `recommend` step of the step's own role keeps rule 1,
/// observed but reversed and omitted.
#[test]
#[trace("FR-895-AC-70")]
fn recommend_step_of_the_same_role_stays_an_enabledness_predecessor() {
    let source = REVIEW.replace("recommend Advise by Buyer", "recommend Advise by Seller");
    with_review(&source, |route, system, budget, cancel| {
        let assessed = raw_rows(
            route,
            system,
            budget,
            cancel,
            vec![apply_observation(), advise_by("Seller")],
            json!({"Seller": [0, 1]}),
        );
        assert_eq!(
            enabledness(&assessed, 0),
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            "{route}: Apply before its own role's Advise"
        );
        assert_eq!(assessed.global().label, "refuted", "{route}");
        omitted(
            route,
            system,
            (budget, cancel),
            (vec![apply_observation()], json!({"Seller": [0]})),
            closed_premises(),
            0,
        );
    });
}

/// SR-014 FND-002: with the cross-role `Advise` present, an omitted
/// same-role event and an omitted or unordered cross-role ordinary
/// predecessor stay required.
#[test]
#[trace("FR-895-AC-70")]
fn other_predecessors_stay_required_with_a_cross_role_recommendation_present() {
    let advise_line =
        "recommend Advise by Buyer on M::Cell::add contracts [Room] as (advice: Boolean) { true };\n";
    let source = REVIEW.replace(
        advise_line,
        &format!("{advise_line}event Ready by Seller as (ready: Boolean) {{ true }};\n"),
    );
    with_review(&source, |route, system, budget, cancel| {
        omitted(
            route,
            system,
            (budget, cancel),
            (
                vec![advise_by("Buyer"), apply_observation()],
                json!({"Buyer": [0], "Seller": [1]}),
            ),
            closed_premises(),
            1,
        );
    });
    let source = REVIEW
        .replace(
            "role Seller on M::Cell;",
            "role Seller on M::Cell;\nrole Carol on M::Cell;",
        )
        .replace(
            advise_line,
            &format!("{advise_line}event Told by Carol as (told: Boolean) {{ true }};\n"),
        );
    with_review(&source, |route, system, budget, cancel| {
        omitted(
            route,
            system,
            (budget, cancel),
            (
                vec![advise_by("Buyer"), apply_observation()],
                json!({"Buyer": [0], "Seller": [1]}),
            ),
            closed_premises(),
            1,
        );
        let told = json!({"kind": "event", "node": "Review::Main::Told", "role": "Carol",
            "record": true});
        let assessed = raw_rows(
            route,
            system,
            budget,
            cancel,
            vec![advise_by("Buyer"), apply_observation(), told],
            json!({"Buyer": [0], "Seller": [1], "Carol": [2]}),
        );
        assert_eq!(
            enabledness(&assessed, 1),
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            "{route}: Told observed but not ordered before Apply"
        );
    });
}

#[test]
#[trace("FR-895-AC-70")]
fn cross_role_step_that_is_not_a_recommendation_stays_an_enabledness_predecessor() {
    let source = REVIEW.replace("observe role Buyer", "role Buyer").replace(
        "recommend Advise by Buyer on M::Cell::add contracts [Room] as (advice: Boolean) { true };",
        "event Told by Buyer as (told: Boolean) { true };",
    );
    with_review(&source, |route, system, budget, cancel| {
        let told = json!({"kind": "event", "node": "Review::Main::Told", "role": "Buyer",
            "record": true});
        let assessed = raw_rows(
            route,
            system,
            budget,
            cancel,
            vec![apply_observation(), told],
            json!({"Seller": [0], "Buyer": [1]}),
        );
        assert_eq!(
            enabledness(&assessed, 0),
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            "{route}: an unordered cross-role event stays a predecessor"
        );
        assert_eq!(assessed.global().label, "refuted", "{route}");
    });
}

/// SR-012 FND-001: a `recommend` step that a `join all` branch or a taken
/// case supplies keeps that control's rule. Dropping it would leave its
/// branch empty and Apply satisfied.
#[test]
#[trace("FR-895-AC-70")]
fn recommend_step_under_a_join_or_a_taken_case_stays_an_enabledness_predecessor() {
    let advise =
        "recommend Advise by Buyer on M::Cell::add contracts [Room] as (advice: Boolean) { true };";
    let joined = REVIEW.replace(
        advise,
        &format!(
            "parallel Both {{ branch left sequence Left {{ {advise} }} \
             branch right sequence Right {{ event Ready by Seller as (ready: Boolean) {{ true }}; }} }} \
             join all [left, right];"
        ),
    );
    with_review(&joined, |route, system, budget, cancel| {
        let ready = json!({"kind": "event", "node": "Review::Main::Both::right::Right::Ready",
            "role": "Seller", "record": true});
        omitted(
            route,
            system,
            (budget, cancel),
            (vec![ready, apply_observation()], json!({"Seller": [0, 1]})),
            json!([
                {"kind": "execution", "node": "Review::Closed"},
                {"kind": "branch", "node": "Review::Main::Both::left"},
                {"kind": "branch", "node": "Review::Main::Both::right"}
            ]),
            1,
        );
    });
    let cased = REVIEW.replace(
        advise,
        &format!(
            "event Ready by Seller as (ready: Boolean) {{ true }};\n\
             choice Decide by Seller visible (ready) {{ case yes when {{ ready }} sequence Yes {{ {advise} }} \
             case no when {{ not ready }} sequence No {{ }} }}"
        ),
    );
    with_review(&cased, |route, system, budget, cancel| {
        let ready = json!({"kind": "event", "node": "Review::Main::Ready", "role": "Seller",
            "record": true});
        let case = json!({"kind": "case", "node": "Review::Main::Decide::yes", "role": "Seller",
            "keys": {}});
        let assessed = raw_rows(
            route,
            system,
            budget,
            cancel,
            vec![ready, case, apply_observation()],
            json!({"Seller": [0, 1, 2]}),
        );
        assert_eq!(
            enabledness(&assessed, 2),
            (RecordingVerdict::Pending, None),
            "{route}: the taken case's Advise is still required"
        );
    });
}

/// An `on each` protocol in which `Buyer` can also message `Seller` after
/// `Apply`.
fn channel_review() -> String {
    REVIEW
        .replace(
            "protocol Review using pp over (k: M::Core) on origin {",
            "record Ack { ok: Boolean; }\n\
             protocol Review using pp over (k: M::Core) on each (trigger: M::Cell) {",
        )
        .replace("observe role Buyer on M::Cell;", "role Buyer on M::Cell;")
        .replace(
            "role Seller on M::Cell;",
            "role Seller on M::Cell;\n\
             channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;",
        )
        .replace(
            "event Noted by Seller as (noted: Boolean) { true };",
            "event Noted by Seller as (noted: Boolean) { true };\n\
             send Placed via Order as (placed: Ack) { true };\n\
             receive Got via Order of Placed as (got: Ack) { true };",
        )
}

fn workflow(identity: &[u8]) -> Value {
    json!({"authority": "test/workflow", "kind": "workflow-instance", "identity": identity})
}

/// An `on each` recording of `observations`, with no lifecycle.
fn on_each(observations: Vec<Value>, local_order: Value, correlations: Value) -> Value {
    json!({"format": "filament.protocol-recording/1", "protocol": "Review",
        "identity": {"authority": "test", "identity": "recording"},
        "observations": observations, "local_order": local_order,
        "correlations": correlations, "closure": {"state": "open", "premises": []}})
}

/// SR-012 FND-002: only a correlated message in the step's own instance
/// keeps another role's `recommend` step a predecessor.
#[test]
#[trace("FR-895-AC-70", "FSpec-FR-737-AC-16")]
fn only_a_channel_in_the_steps_instance_keeps_a_cross_role_recommendation() {
    with_review(&channel_review(), |route, system, budget, cancel| {
        let at = |kind: &str, node: &str, role: &str, instance: &[u8], extra: Value| {
            let mut observation = json!({"kind": kind, "node": format!("Review::Main::{node}"),
                "role": role, "instance": workflow(instance)});
            for (member, value) in extra.as_object().expect("members") {
                observation[member] = value.clone();
            }
            observation
        };
        let message = json!({"keys": {"message": "m", "delivery": "d"}, "record": {"ok": true}});
        let recording = |channel: &[u8]| {
            on_each(
                vec![
                    at(
                        "recommend",
                        "Advise",
                        "Buyer",
                        b"w-1",
                        json!({"record": {}}),
                    ),
                    at(
                        "attempt",
                        "Apply",
                        "Seller",
                        b"w-1",
                        json!({"keys": {"attempt": "apply-1"}, "outcome": "successful"}),
                    ),
                    at("send", "Placed", "Buyer", channel, message.clone()),
                    at("receive", "Got", "Seller", channel, message.clone()),
                ],
                // The message is sent before Advise and received after Apply,
                // so Advise is never causally before Apply.
                json!({"Buyer": [2, 0], "Seller": [1, 3]}),
                json!([{"send": 2, "receive": 3}]),
            )
        };
        let assess = |recording: &Value| {
            assess_in(system, budget, cancel, recording, None, None)
                .unwrap_or_else(|error| panic!("{route}: the authored rows must admit: {error}"))
        };
        let unrelated = assess(&recording(b"w-2"));
        assert_eq!(
            enabledness(&unrelated, 1),
            (RecordingVerdict::Satisfied, None),
            "{route}: a channel in another instance leaves Apply unchanged"
        );
        let relevant = assess(&recording(b"w-1"));
        assert_eq!(
            enabledness(&relevant, 1),
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            "{route}: a channel in Apply's instance keeps Advise a predecessor"
        );

        // SR-014 FND-003 (FSpec FR-737 "Execution binding", AC-16): an `on
        // each` observation with no typed instance, a recommendation or any
        // other kind, is admitted with its raw rows and leaves relationship
        // authority unavailable; it is never refused `missing-member`.
        for position in [0, 1] {
            let mut missing = recording(b"w-2");
            missing["observations"][position]
                .as_object_mut()
                .expect("observation")
                .remove("instance");
            let assessed = assess(&missing);
            enabledness(&assessed, position);
            assert!(
                assessed
                    .native_facts()
                    .is_none_or(|native| native.instance_recovery().is_none()),
                "{route}: observation {position}: no relationship authority"
            );
            assert_ne!(assessed.global().label, "proved", "{route}");
        }
    });
}

#[test]
#[trace("FSpec-FR-520-AC-23", "FSpec-FR-737-AC-11", "FSpec-FR-737-AC-16")]
fn an_absent_observation_key_does_not_hide_contradictory_workflow_bindings() {
    with_review(&channel_review(), |route, system, budget, cancel| {
        let root = crate::route::TestRoot::with_cancel(cancel);
        let initial = system
            .try_initial(&mut root.exec())
            .expect("initial states")
            .into_iter()
            .next()
            .expect("initial state");
        let (mut prefix, state, _) =
            path_to(system, initial, |step| step.kind() == StepKind::Activate);
        let activation = prefix.len() - 1;
        let (path, _, _) = path_to(system, state, |step| step.kind() == StepKind::Recommend);
        prefix.extend(path);
        let advise = prefix.len() - 1;
        let mut recording = on_each(
            vec![json!({"kind":"recommend", "node": ADVISE, "role":"Buyer",
                "record":prefix[advise]["transition"]["recommendation"]})],
            json!({"Buyer":[0]}),
            json!([]),
        );
        recording["lifecycle"] = json!({"initial_state":0, "prefix":prefix,
            "bindings":[{"observation":0,"transition":advise}],
            "horizon":{"observations":1,"checkpoint":prefix.len()}});
        let selected = json!({"authority":"test/workflow","entries":[
            {"observation":0,"instance":workflow(WORKFLOW),"activation":activation}
        ]});
        let assess = |selection: Value| {
            let bindings = serde_json::from_value(selection).expect("shape-valid carrier");
            assess_in(system, budget, cancel, &recording, None, Some(&bindings))
                .expect("raw observation is admitted")
        };
        incomplete(route, &assess(selected.clone()), &[ADVISE]);

        let selection_refused = |selection, pointer: &str| {
            let refused = assess(selection);
            refused_at(route, &refused, pointer, &[ADVISE]);
            assert!(refused
                .native_facts()
                .unwrap()
                .evidence_refusal()
                .unwrap()
                .is_selection());
        };
        let mut foreign = selected.clone();
        foreign["entries"][0]["instance"]["authority"] = json!("other/workflow");
        selection_refused(foreign, "/workflow_bindings/entries/0/instance/authority");
        for invalid in [prefix.len(), advise] {
            let mut wrong_activation = selected.clone();
            wrong_activation["entries"][0]["activation"] = json!(invalid);
            selection_refused(wrong_activation, "/workflow_bindings/entries/0/activation");
        }
    });
}

#[test]
#[trace("FSpec-FR-737-AC-16")]
fn recording_whose_recommendation_the_protocol_does_not_offer_there_is_a_mismatch() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let honest = review_recording(&native);

        // A prefix wrapper claiming a recommendation the protocol does not
        // offer at step 0: another argument vector.
        let mut recording = honest.clone();
        recording["lifecycle"]["prefix"][0]["transition"]["recommendation"]["arguments"] =
            json!([{"type": "boolean", "value": true}]);
        recording["observations"][0]["record"] =
            recording["lifecycle"]["prefix"][0]["transition"]["recommendation"].clone();
        let assessed = admitted(route, system, budget, cancel, &recording);
        not_offered(route, &assessed, 0, &[ADVISE, APPLY]);

        // Each FR-822 member of the bound record is compared.
        let record = &native.advise["transition"]["recommendation"];
        for (member, changed) in [
            ("type", json!("protocol-advice")),
            ("node", json!("Main/Apply")),
            ("role", json!("Seller")),
            ("instance", json!("1")),
            (
                "operation",
                json!("{\"node\":\"ix://test/litmus/Cell/set\",\"package\":\"test/litmus\"}"),
            ),
            ("receiver", {
                let mut receiver = record["receiver"].clone();
                receiver["identity"] = json!("79");
                receiver
            }),
            ("arguments", json!([{"type": "boolean", "value": true}])),
            ("actor", record["receiver"].clone()),
        ] {
            let mut recording = honest.clone();
            recording["observations"][0]["record"][member] = changed;
            let assessed = admitted(route, system, budget, cancel, &recording);
            refused_at(route, &assessed, "/observations/0/record", &[ADVISE, APPLY]);
        }

        // Another checked recommend control, and another role.
        let mut recording = honest.clone();
        recording["observations"][0]["node"] = json!("Review::Main::Again");
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(
            route,
            &assessed,
            "/lifecycle/bindings/0/transition",
            &["Review::Main::Again", APPLY],
        );
        let mut recording = honest.clone();
        recording["observations"][0]["role"] = json!("Seller");
        recording["local_order"] = json!({"Seller": [0, 1]});
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(
            route,
            &assessed,
            "/lifecycle/bindings/0/transition",
            &[ADVISE, APPLY],
        );

        // A node that is no checked recommend control, of the same construct
        // kind and of another kind, is refused at ordinary admission.
        for node in ["Review::Main::Noted", "Review::Main::Apply"] {
            let mut recording = honest.clone();
            recording["observations"][0]["node"] = json!(node);
            let error = assess(system, budget, cancel, &recording)
                .err()
                .unwrap_or_else(|| panic!("{route}: {node} is no recommend control"));
            assert_eq!(error.cause(), "invalid-value", "{route}: {node}: {error}");
            assert_eq!(
                error.pointer(),
                Some("/observations/0/node"),
                "{route}: {node}: {error}"
            );
        }

        // SR-012 FND-004: a supplied member name is escaped as a pointer
        // token, here at observation 1.
        let mut escaped = advise_by("Buyer");
        escaped["a~/b"] = json!(1);
        let recording = document(
            vec![apply_observation(), escaped],
            json!({"Seller": [0], "Buyer": [1]}),
            0,
            Vec::new(),
            json!([]),
        );
        let error = assess(system, budget, cancel, &recording)
            .err()
            .unwrap_or_else(|| panic!("{route}: `a~/b` is not a recommend member"));
        assert_eq!(error.cause(), "unknown-member", "{route}: {error}");
        assert_eq!(
            error.pointer(),
            Some("/observations/1/a~0~1b"),
            "{route}: {error}"
        );

        // SR-012 FND-004: a node that names no protocol node is refused at
        // its `node`, like a wrong control.
        let mut recording = honest.clone();
        recording["observations"][0]["node"] = json!("Review::Main::Absent");
        let error = assess(system, budget, cancel, &recording)
            .err()
            .unwrap_or_else(|| panic!("{route}: an unknown node is no recommend control"));
        assert_eq!(error.cause(), "invalid-value", "{route}: {error}");
        assert_eq!(error.pointer(), Some("/observations/0/node"), "{route}");

        // SR-012 FND-003/FND-004: the observation's member set is closed and
        // read from the supplied member names, whatever their values.
        let mut cases = Vec::new();
        for (member, value) in [
            ("keys", json!({"attempt": "advise-1"})),
            ("keys", json!({})),
            ("keys", json!(5)),
            ("clocks", json!({})),
            ("outcome", json!("successful")),
            ("outcome", Value::Null),
            ("evidence", json!({"checkpoint": 1})),
            ("occurrence", json!({"path": {"steps": []}, "ordinal": 0})),
            ("occurrence", Value::Null),
            ("fresh", json!(1)),
        ] {
            let mut recording = honest.clone();
            recording["observations"][0][member] = value;
            cases.push((recording, "unknown-member", member));
        }
        for member in ["node", "role", "record"] {
            let mut recording = honest.clone();
            recording["observations"][0]
                .as_object_mut()
                .expect("observation")
                .remove(member);
            cases.push((recording, "missing-member", member));
        }
        for (recording, cause, member) in cases {
            let error = assess(system, budget, cancel, &recording)
                .err()
                .unwrap_or_else(|| panic!("{route}: `{member}`: {cause}"));
            assert_eq!(error.cause(), cause, "{route}: {member}: {error}");
            assert_eq!(
                error.pointer(),
                Some(format!("/observations/0/{member}").as_str()),
                "{route}: {error}"
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-737-AC-15", "FSpec-FR-737-AC-16")]
fn recommend_observation_with_an_explicit_origin_instance_matches_like_one_that_inherits_it() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let mut recording = review_recording(&native);
        recording["observations"][0]["instance"] = execution_instance();
        let assessed = admitted(route, system, budget, cancel, &recording);
        assert_eq!(
            settled_outcome(route, &assessed),
            ConformanceRecoveryOutcome::Untriggered,
            "{route}"
        );
        let other_instance =
            WorkflowInstanceKey::try_new("test/workflow".into(), b"w-2".to_vec())
                .expect("another authored opaque workflow key");
        let other_wire =
            json!({"authority": "test/workflow", "kind": "workflow-instance", "identity": b"w-2"});
        recording["execution_instance"] = other_wire.clone();
        recording["observations"][0]["instance"] = other_wire.clone();
        recording["observations"][1]["instance"] = other_wire;
        let assessed =
            assess_in(system, budget, cancel, &recording, Some(&other_instance), None)
                .unwrap_or_else(|error| {
                    panic!("{route}: the matching workflow instance is admitted: {error}")
                });
        assert_eq!(
            settled_outcome(route, &assessed),
            ConformanceRecoveryOutcome::Untriggered,
            "{route}: native instance recovery remains visible for its matching origin"
        );
    });
}

/// The genuine native path from `state` to the first transition `select`
/// accepts, breadth first: its raw steps, its post-state and that transition.
fn path_to(
    system: &ProtocolSystem<'_, Sc>,
    state: ProtocolState<Sc>,
    select: impl Fn(&ProtocolTransition) -> bool,
) -> (Vec<Value>, ProtocolState<Sc>, ProtocolTransition) {
    let mut queue = std::collections::VecDeque::from([(state, Vec::<Value>::new())]);
    let bounds = native_fixture_bounds(system);
    let mut exec = fsl_replay_spine::route::route_ctx(&bounds, crate::route::storage());
    let mut visited = 0usize;
    while let Some((state, path)) = queue.pop_front() {
        visited += 1;
        assert!(visited <= 10_000, "the authored route is reachable");
        let expansion = system
            .successors(&state, &mut exec)
            .expect("genuine expansion");
        for (transition, next) in expansion.successors {
            let mut path = path.clone();
            path.push(raw_step(system, &transition, &next));
            if select(&transition) {
                return (path, next, transition);
            }
            queue.push_back((next, path));
        }
    }
    panic!("the authored transition is genuinely reachable")
}

/// SR-014 FND-003: a live replicated member's actor-bearing recommendation,
/// matched natively with an explicit and with an inherited origin instance;
/// a changed actor refuses at the record.
#[test]
#[trace("FSpec-FR-737-AC-15", "FSpec-FR-737-AC-16")]
fn live_member_recommendation_matches_with_an_explicit_or_an_inherited_origin_instance() {
    let source = REVIEW.replace(
        "observe role Buyer on M::Cell;",
        "observe role Buyer each M::Cell from cells max 1 lifetime workflow;",
    );
    with_review(&source, |route, system, budget, cancel| {
        let root = crate::route::TestRoot::with_cancel(cancel);
        let (selector, initial) = system
            .try_initial(&mut root.exec())
            .expect("authentic initial states")
            .into_iter()
            .enumerate()
            .next()
            .expect("one initial selector");
        let (mut prefix, state, spawn) =
            path_to(system, initial, |step| step.kind() == StepKind::Spawn);
        let spawned: Value = serde_json::from_slice(
            &system
                .transition_key(&spawn)
                .expect("the original transition identity"),
        )
        .expect("the transition identity is JSON");
        let member = json!({"authority": "test", "identity": spawned["object"]["identity"]});
        let (path, state, _) = path_to(system, state, |step| step.kind() == StepKind::Recommend);
        prefix.extend(path);
        let advise_step = prefix.len() - 1;
        let record = prefix[advise_step]["transition"]["recommendation"].clone();
        assert!(
            record.get("actor").is_some_and(|actor| !actor.is_null()),
            "{route}: the member's recommendation names its actor: {record}"
        );
        let (path, _, _) = path_to(system, state, |step| step.kind() == StepKind::Attempt);
        prefix.extend(path);
        let apply_step = prefix.len() - 1;
        let advise = json!({"kind": "recommend", "node": ADVISE, "role": "Buyer",
            "role_instance": member, "record": record});
        let recording = |advise: Value| {
            document(
                vec![advise, apply_observation()],
                json!({"Buyer": [0], "Seller": [1]}),
                selector,
                prefix.clone(),
                json!([
                    {"observation": 0, "transition": advise_step},
                    {"observation": 1, "transition": apply_step}
                ]),
            )
        };
        let inherited = admitted(route, system, budget, cancel, &recording(advise.clone()));
        let mut explicit_advise = advise.clone();
        explicit_advise["instance"] = execution_instance();
        let explicit = admitted(route, system, budget, cancel, &recording(explicit_advise));
        assert_eq!(
            settled_outcome(route, &inherited),
            settled_outcome(route, &explicit),
            "{route}"
        );
        assert_eq!(inherited.global(), explicit.global(), "{route}");
        assert_eq!(
            inherited
                .obligations()
                .iter()
                .map(|entry| row(entry, 0))
                .collect::<Vec<_>>(),
            explicit
                .obligations()
                .iter()
                .map(|entry| row(entry, 0))
                .collect::<Vec<_>>(),
            "{route}"
        );

        // A changed actor: the record no longer equals the member's own.
        let mut changed = advise;
        changed["record"]["actor"]["identity"] = json!("79");
        assert_ne!(changed["record"]["actor"], record["actor"], "{route}");
        let assessed = admitted(route, system, budget, cancel, &recording(changed));
        refused_at(route, &assessed, "/observations/0/record", &[ADVISE, APPLY]);
    });
}

/// SR-014 FND-003: a replicated role's recommendation, naming its member, is
/// admitted, and an explicit origin instance assesses like an inherited one.
#[test]
#[trace("FSpec-FR-737-AC-15", "FSpec-FR-737-AC-16")]
fn replicated_recommendation_admits_with_an_explicit_or_an_inherited_origin_instance() {
    let source = REVIEW.replace(
        "observe role Buyer on M::Cell;",
        "observe role Buyer each M::Cell from cells max 1 lifetime workflow;",
    );
    with_review(&source, |route, system, budget, cancel| {
        let advise = json!({"kind": "recommend", "node": ADVISE, "role": "Buyer",
            "role_instance": {"authority": "test", "identity": "cell-a"}, "record": {}});
        let rows_of = |advise: Value| {
            let assessed = raw_rows(
                route,
                system,
                budget,
                cancel,
                vec![advise, apply_observation()],
                json!({"Buyer": [0], "Seller": [1]}),
            );
            assert_eq!(
                enabledness(&assessed, 1),
                (RecordingVerdict::Satisfied, None),
                "{route}"
            );
            assessed
                .obligations()
                .iter()
                .map(|entry| row(entry, 0))
                .collect::<Vec<_>>()
        };
        let mut explicit = advise.clone();
        explicit["instance"] = execution_instance();
        assert_eq!(rows_of(advise), rows_of(explicit), "{route}");
    });
}

#[test]
#[trace("FSpec-FR-737-AC-17")]
fn recording_that_omits_the_recommendation_before_apply_is_not_conforming() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        // With the recommend step absent from the prefix, Apply is not
        // offered at the initial state.
        let recording = document(
            vec![apply_observation()],
            json!({"Seller": [0]}),
            native.selector,
            vec![native.apply.clone()],
            json!([{"observation": 0, "transition": 0}]),
        );
        let assessed = admitted(route, system, budget, cancel, &recording);
        not_offered(route, &assessed, 0, &[APPLY]);
    });
}

#[test]
#[trace("FSpec-FR-737-AC-17")]
fn recommend_step_without_a_bound_observation_is_incomplete() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let recording = document(
            vec![apply_observation()],
            json!({"Seller": [0]}),
            native.selector,
            vec![native.advise.clone(), native.apply.clone()],
            json!([{"observation": 0, "transition": 1}]),
        );
        let assessed = admitted(route, system, budget, cancel, &recording);
        incomplete(route, &assessed, &[APPLY]);
    });
}

#[test]
#[trace("FSpec-FR-737-AC-17")]
fn recommend_step_with_two_bound_observations_refuses_at_bindings() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let recording = document(
            vec![
                recommend_observation(&native),
                recommend_observation(&native),
                apply_observation(),
            ],
            json!({"Buyer": [0, 1], "Seller": [2]}),
            native.selector,
            vec![native.advise.clone(), native.apply.clone()],
            json!([
                {"observation": 0, "transition": 0},
                {"observation": 1, "transition": 0},
                {"observation": 2, "transition": 1}
            ]),
        );
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(
            route,
            &assessed,
            "/lifecycle/bindings/1/transition",
            &[ADVISE, ADVISE, APPLY],
        );

        // SR-012 FND-005: the later supplied entry is named whatever the
        // observations' order: bindings naming observations [1, 0, 2].
        let mut permuted = recording.clone();
        permuted["lifecycle"]["bindings"] = json!([
            {"observation": 1, "transition": 0},
            {"observation": 0, "transition": 0},
            {"observation": 2, "transition": 1}
        ]);
        let assessed = admitted(route, system, budget, cancel, &permuted);
        refused_at(
            route,
            &assessed,
            "/lifecycle/bindings/1/transition",
            &[ADVISE, ADVISE, APPLY],
        );

        // SR-012 FND-005 round 2: three Advise observations in Buyer order
        // [0, 1, 2], bound in the order [1, 2, 0]: entry 1 already binds a
        // second observation.
        let three = document(
            vec![
                recommend_observation(&native),
                recommend_observation(&native),
                recommend_observation(&native),
                apply_observation(),
            ],
            json!({"Buyer": [0, 1, 2], "Seller": [3]}),
            native.selector,
            vec![native.advise.clone(), native.apply.clone()],
            json!([
                {"observation": 1, "transition": 0},
                {"observation": 2, "transition": 0},
                {"observation": 0, "transition": 0},
                {"observation": 3, "transition": 1}
            ]),
        );
        let assessed = admitted(route, system, budget, cancel, &three);
        refused_at(
            route,
            &assessed,
            "/lifecycle/bindings/1/transition",
            &[ADVISE, ADVISE, ADVISE, APPLY],
        );
    });
}

#[test]
#[trace("FSpec-FR-737-AC-18")]
fn recommend_successor_changes_only_control_and_a_forged_post_key_refuses() {
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        let assessed = admitted(route, system, budget, cancel, &review_recording(&native));
        settled_outcome(route, &assessed);

        let before = decoded(&native.initial);
        let after = decoded(&native.advise["post_state"]);
        let applied = decoded(&native.apply["post_state"]);
        for member in ["semantic", "queues", "roles", "observations", "bounds"] {
            assert_eq!(
                before[member], after[member],
                "{route}: {member} is unchanged"
            );
        }
        assert_ne!(
            before["control"], after["control"],
            "{route}: the thread advances"
        );
        assert_ne!(
            after["semantic"], applied["semantic"],
            "{route}: Apply writes the model"
        );

        // Control not advanced: the predecessor's own full key.
        let mut recording = review_recording(&native);
        recording["lifecycle"]["prefix"][0]["post_state"] = native.initial.clone();
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(
            route,
            &assessed,
            "/lifecycle/prefix/0/post_state",
            &[ADVISE, APPLY],
        );

        // A changed model value with the honest control advance.
        let mut forged = after.clone();
        forged["semantic"] = applied["semantic"].clone();
        let mut recording = review_recording(&native);
        recording["lifecycle"]["prefix"][0]["post_state"] = encoded(&forged);
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(
            route,
            &assessed,
            "/lifecycle/prefix/0/post_state",
            &[ADVISE, APPLY],
        );
    });
}
