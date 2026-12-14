// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recorded `recommend` steps matched against the native protocol prefix
//! (FSpec FR-737, FR-822) on the genuine source and package routes.

use std::sync::Arc;

use crate::protocol_recording_fixture_handoffs::{
    advance, raw_step, with_fixture_routes_for, FixtureModel,
};
use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_native, RecordingAssessment, RecordingCause, RecordingObligationId,
    RecordingRefusal, RecordingVerdict,
};
use fsl_eval::simulation::model::ReferenceBudget;
use fsl_eval::simulation::protocol::{ProtocolSystem, Sc, StepKind};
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
    let (selector, state) = system
        .initial_iter()
        .enumerate()
        .next()
        .map(|(selector, state)| (selector, state.expect("authentic initial state")))
        .expect("one initial selector");
    let initial_key = system
        .encoded_state_key(&state, system.identity_limits())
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
    recording_assessment_native(
        system,
        &serde_json::to_vec(recording).expect("recording bytes"),
        &fsl_semantics::model::observation::DocumentRef {
            authority: "test".into(),
            identity: "recording".into(),
        },
        &Default::default(),
        Some(&selected()),
        None,
        budget,
        cancel,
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

/// The lifecycle refusal at `pointer`, with the raw rows kept.
fn refused_at(route: &str, assessed: &RecordingAssessment, pointer: &str) {
    let native = assessed.native_facts().expect("retained native facts");
    let refusal = native
        .evidence_refusal()
        .unwrap_or_else(|| panic!("{route}: expected {pointer}: {}", diagnostic(assessed)));
    assert_eq!(refusal.pointer(), Some(pointer), "{route}: {refusal:?}");
    assert_eq!(refusal.cause(), "invalid-value", "{route}: {refusal:?}");
    assert!(native.instance_recovery().is_none(), "{route}");
    assert!(
        !assessed.obligations.is_empty(),
        "{route}: the raw rows are retained"
    );
}

fn incomplete(route: &str, assessed: &RecordingAssessment) {
    let native = assessed.native_facts().expect("retained native facts");
    assert!(
        native.evidence_refusal().is_none() && native.owner_refusal().is_none(),
        "{route}: {}",
        diagnostic(assessed)
    );
    assert!(
        native.instance_recovery().is_none(),
        "{route}: lifecycle authority is unavailable: {}",
        diagnostic(assessed)
    );
}

/// The wrapper at `step` is no successor the protocol offers there. The
/// existing prefix reader leaves lifecycle authority unavailable for any such
/// wrapper; the recording is never accepted as conforming.
fn not_offered(route: &str, assessed: &RecordingAssessment, step: usize) {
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
    assert!(native.instance_recovery().is_none(), "{route}");
    assert!(
        !assessed.obligations.is_empty(),
        "{route}: the raw rows are retained"
    );
}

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

type Row = (
    RecordingObligationId,
    RecordingVerdict,
    Option<RecordingCause>,
    Vec<usize>,
);

/// Every obligation row except those of `node`, without publication keys,
/// whose anchors name the declaring protocol text.
fn rows_except(assessed: &RecordingAssessment, node: &str) -> Vec<Row> {
    assessed
        .obligations
        .iter()
        .filter(|row| row.obligation.node.as_deref() != Some(node))
        .map(|row| {
            (
                row.obligation.clone(),
                row.verdict,
                row.cause,
                row.witness.clone(),
            )
        })
        .collect()
}

/// The enabledness verdict and cause of the observation at `position`.
fn enabledness(
    assessed: &RecordingAssessment,
    position: usize,
) -> (RecordingVerdict, Option<RecordingCause>) {
    let row = assessed
        .obligations
        .iter()
        .find(|row| row.obligation.kind == "enabledness" && row.witness == [position])
        .expect("one enabledness row per observation");
    (row.verdict, row.cause)
}

/// The rows of a recording with no lifecycle prefix: the raw rows are kept
/// whatever the lifecycle outcome.
fn raw_rows(
    route: &str,
    system: &ProtocolSystem<'_, Sc>,
    budget: &ReferenceBudget,
    cancel: &Cancel,
    observations: Vec<Value>,
    local_order: Value,
) -> Arc<RecordingAssessment> {
    let recording = document(observations, local_order, 0, Vec::new(), json!([]));
    admitted(route, system, budget, cancel, &recording)
}

#[test]
#[trace("FSpec-FR-737-AC-15", "FR-895-AC-64")]
fn review_recording_with_advise_before_apply_settles_like_the_same_recording_without_the_step() {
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
        without.replace(Some((
            settled_outcome(route, &assessed),
            assessed.global.clone(),
            assessed.closure.clone(),
            rows_except(&assessed, "Review::Main::Advise"),
        )));
    });
    let without = without
        .into_inner()
        .expect("the recording without the step was assessed");
    assert_eq!(without.0, ConformanceRecoveryOutcome::Untriggered);
    with_review(REVIEW, |route, system, budget, cancel| {
        let native = native(system, true);
        // [Advise, Apply]: Apply is observation 1 here and 0 without the step.
        let assessed = admitted(route, system, budget, cancel, &review_recording(&native));
        assert_ne!(assessed.global.label, "refuted", "{route}");
        assert_eq!(
            enabledness(&assessed, 0),
            (RecordingVerdict::Satisfied, None),
            "{route}: the extra Advise row is satisfied"
        );
        assert_eq!(
            enabledness(&assessed, 1),
            (RecordingVerdict::Satisfied, None),
            "{route}: another role's recommendation is no enabledness predecessor"
        );
        let mut expected = without.clone();
        for row in &mut expected.3 {
            for witness in &mut row.3 {
                *witness += 1;
            }
        }
        assert_eq!(
            (
                settled_outcome(route, &assessed),
                assessed.global.clone(),
                assessed.closure.clone(),
                rows_except(&assessed, "Review::Main::Advise"),
            ),
            expected,
            "{route}: equal to the recording without the step on every other member"
        );
    });
}

#[test]
#[trace("FR-895-AC-64")]
fn recommend_step_of_the_same_role_stays_an_enabledness_predecessor() {
    let source = REVIEW.replace("recommend Advise by Buyer", "recommend Advise by Seller");
    with_review(&source, |route, system, budget, cancel| {
        let advise = json!({"kind": "recommend", "node": "Review::Main::Advise",
            "role": "Seller", "record": {}});
        let assessed = raw_rows(
            route,
            system,
            budget,
            cancel,
            vec![apply_observation(), advise],
            json!({"Seller": [0, 1]}),
        );
        assert_eq!(
            enabledness(&assessed, 0),
            (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            "{route}: Apply before its own role's Advise"
        );
        assert_eq!(assessed.global.label, "refuted", "{route}");
    });

    // A required same-role event before Apply, omitted from the recording:
    // undecided while the history is open, violated once it is closed.
    let source = without_advice().replace(
        "attempt Apply by Seller",
        "event Ready by Seller as (ready: Boolean) { true };\nattempt Apply by Seller",
    );
    with_review(&source, |route, system, budget, cancel| {
        for (state, expected) in [
            ("open", (RecordingVerdict::Pending, None)),
            (
                "closed",
                (RecordingVerdict::Violated, Some(RecordingCause::Unexpected)),
            ),
        ] {
            let mut recording = document(
                vec![apply_observation()],
                json!({"Seller": [0]}),
                0,
                Vec::new(),
                json!([]),
            );
            recording["closure"]["state"] = json!(state);
            if state == "closed" {
                recording["closure"]["premises"] =
                    json!([{"kind": "execution", "node": "Review::Closed"}]);
            }
            let assessed = admitted(route, system, budget, cancel, &recording);
            assert_eq!(
                enabledness(&assessed, 0),
                expected,
                "{route}: {state} history without Ready"
            );
        }
    });
}

#[test]
#[trace("FR-895-AC-64")]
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
        assert_eq!(assessed.global.label, "refuted", "{route}");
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
        not_offered(route, &assessed, 0);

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
            refused_at(route, &assessed, "/observations/0/record");
        }

        // Another checked recommend control, and another role.
        let mut recording = honest.clone();
        recording["observations"][0]["node"] = json!("Review::Main::Again");
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(route, &assessed, "/lifecycle/bindings/0/transition");
        let mut recording = honest.clone();
        recording["observations"][0]["role"] = json!("Seller");
        recording["local_order"] = json!({"Seller": [0, 1]});
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(route, &assessed, "/lifecycle/bindings/0/transition");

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

        // The observation's member set is closed.
        for (member, value) in [
            ("keys", json!({"attempt": "advise-1"})),
            ("outcome", json!("successful")),
            ("evidence", json!({"checkpoint": 1})),
            ("occurrence", json!({"path": {"steps": []}, "ordinal": 0})),
        ] {
            let mut recording = honest.clone();
            recording["observations"][0][member] = value;
            let error = assess(system, budget, cancel, &recording)
                .err()
                .unwrap_or_else(|| panic!("{route}: `{member}` is not a recommend member"));
            assert_eq!(
                error.cause(),
                "unknown-member",
                "{route}: {member}: {error}"
            );
            assert_eq!(
                error.pointer(),
                Some(format!("/observations/0/{member}").as_str()),
                "{route}: {error}"
            );
        }
        let mut recording = honest.clone();
        recording["observations"][0]
            .as_object_mut()
            .expect("observation")
            .remove("record");
        let error = assess(system, budget, cancel, &recording)
            .err()
            .unwrap_or_else(|| panic!("{route}: a recommend observation requires its record"));
        assert_eq!(error.cause(), "missing-member", "{route}: {error}");
        assert_eq!(error.pointer(), Some("/observations/0/record"), "{route}");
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
        recording["observations"][0]["instance"] =
            json!({"authority": "test/workflow", "kind": "workflow-instance", "identity": b"w-2"});
        assert!(
            assess(system, budget, cancel, &recording).map_or(true, |assessed| assessed
                .native_facts()
                .is_some_and(|native| native.instance_recovery().is_none())),
            "{route}: another workflow instance is never matched"
        );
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
        not_offered(route, &assessed, 0);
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
        incomplete(route, &assessed);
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
        refused_at(route, &assessed, "/lifecycle/bindings/1/transition");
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
        refused_at(route, &assessed, "/lifecycle/prefix/0/post_state");

        // A changed model value with the honest control advance.
        let mut forged = after.clone();
        forged["semantic"] = applied["semantic"].clone();
        let mut recording = review_recording(&native);
        recording["lifecycle"]["prefix"][0]["post_state"] = encoded(&forged);
        let assessed = admitted(route, system, budget, cancel, &recording);
        refused_at(route, &assessed, "/lifecycle/prefix/0/post_state");
    });
}
