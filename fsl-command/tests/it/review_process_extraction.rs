// SPDX-License-Identifier: AGPL-3.0-or-later
//! A synthetic review trace runs from an identity-bound Markdown native fence.

use crate::cli_contract::{analyze, Case, Outcome};
use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

const MODEL: &[u8] = include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json");
const PROTOCOL_REQUEST: &str =
    include_str!("../../../examples/protocol-recommendation/analyze.json");
const PROTOCOL_SNAPSHOT: &[u8] =
    include_bytes!("../../../examples/protocol-recommendation/start.json");
const PROFILE: &str = "filament.temporal.timestamped-event.finite-window/v1";
const ORIGINAL_IDENTITY: &str = "ix://synthetic/review-process";
const BODY_IDENTITY: &str = "ix://synthetic/review-process#review_acceptance";
/// SHA-256 of `native_source()`'s exact bytes.
const ACTIVE_SOURCE_CONTENT_DIGEST: &str =
    "sha256:9e0e36ed73d74d86b480fc3b71b04dca1f2d752a94bc5f49e673d63f69f3244e";
/// SHA-256 of a stale body with `ReviewAccepted` renamed `ReviewAcceptedStale`.
const OTHER_SOURCE_CONTENT_DIGEST: &str =
    "sha256:c83d894812450e39b1173bf1f3dd3d0787b84836dfb86388ae6d68e1cb66ced1";

fn native_source() -> String {
    r#"language "ix:native" edition "1-draft";
profile p = "filament.protocol.finite-global/v1";
profile t = "filament.temporal.timestamped-event.finite-window/v1";
model M = "test/counter";

record ReviewMessage { accepted: Boolean; }

protocol Review using p over (view: M::Counter) on origin {
  role Requester on M::Counter;
  role Reviewer on M::Counter;
  channel Receipt from Requester to Reviewer carries ReviewMessage
    ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
  channel Acknowledgement from Reviewer to Requester carries ReviewMessage
    ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
  run sequence Main {
    send ReceiptSent via Receipt as (sent_receipt: ReviewMessage) { true };
    receive ReceiptReceived via Receipt of ReceiptSent as (received_receipt: ReviewMessage) { true };
    send AcknowledgementSent via Acknowledgement as (accepted: ReviewMessage) { true };
    receive AcknowledgementReceived via Acknowledgement of AcknowledgementSent
      as (acknowledged: ReviewMessage) { true };
  }
  finish Closed as (closed: Boolean) { true };
}

record ReviewEvent {
  process_identity: Integer;
  repository_identity: Integer;
  repository_revision_identity: Integer;
  case_identity: Integer;
  source_authority_identity: Integer;
  source_reported_actor_identity: Integer;
  event_kind_identity: Integer;
  active_source_content_digest: String;
  reviewed_source_content_digest: String;
  attempt_identity: Integer;
  event_identity: Integer;
  author_identity: Integer;
  reviewer_identity: Integer;
  assignment_identity: Integer;
  acknowledged: Boolean;
  accepted: Boolean;
  reassigned: Boolean;
  assignment_accepted: Boolean;
}

temporal ReviewAccepted using t over (review: ReviewEvent) clock "review-ms" on origin {
  eventually[0,5] holds(
    review.acknowledged and review.accepted and
    review.process_identity = 11 and review.repository_identity = 12 and
    review.repository_revision_identity = 14 and review.case_identity = 13 and
    review.source_authority_identity = 17 and
    review.source_reported_actor_identity = review.reviewer_identity and
    review.event_kind_identity = 1 and
    review.attempt_identity = 15 and review.event_identity = 18 and
    review.assignment_identity = 16 and
    review.reviewer_identity != review.author_identity and
    review.reviewed_source_content_digest = review.active_source_content_digest and
    (not review.reassigned or review.assignment_accepted)
  )
}
"#
    .to_owned()
}

fn event(variant: EventVariant) -> Value {
    let event_kind = if matches!(variant, EventVariant::Receipt) {
        2
    } else {
        1
    };
    let repository_revision = if matches!(variant, EventVariant::WrongRevision) {
        99
    } else {
        14
    };
    let attempt = if matches!(variant, EventVariant::WrongAttempt) {
        99
    } else {
        15
    };
    let (
        author,
        reviewer,
        reviewed_digest,
        active_digest,
        source_authority,
        event_identity,
        reassigned,
        assignment_accepted,
        acknowledged,
        accepted,
    ) = match variant {
        EventVariant::Qualified => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            true,
        ),
        EventVariant::Receipt => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            23,
            24,
            false,
            false,
            false,
            true,
        ),
        EventVariant::SelfReview => (
            1,
            1,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            true,
        ),
        EventVariant::StaleSourceContent => (
            1,
            2,
            OTHER_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            true,
        ),
        EventVariant::WrongActiveSourceContent => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            OTHER_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            true,
        ),
        EventVariant::UnacceptedReview => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            false,
        ),
        EventVariant::UnacceptedReassignment => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            true,
            false,
            true,
            true,
        ),
        EventVariant::AcceptedReassignment => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            true,
            true,
            true,
            true,
        ),
        EventVariant::WrongSourceEvent => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            99,
            false,
            false,
            true,
            true,
        ),
        EventVariant::WrongSourceAuthority => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            99,
            18,
            false,
            false,
            true,
            true,
        ),
        EventVariant::WrongRevision
        | EventVariant::WrongAttempt
        | EventVariant::WrongSourceActor => (
            1,
            2,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            ACTIVE_SOURCE_CONTENT_DIGEST,
            17,
            18,
            false,
            false,
            true,
            true,
        ),
    };
    let source_actor = if matches!(variant, EventVariant::WrongSourceActor) {
        99
    } else {
        reviewer
    };
    json!({
        "position": {"sample": {
            "process_identity": {"integer": "11"},
            "repository_identity": {"integer": "12"},
            "repository_revision_identity": {"integer": repository_revision.to_string()},
            "case_identity": {"integer": "13"},
            "source_authority_identity": {"integer": source_authority.to_string()},
            "source_reported_actor_identity": {"integer": source_actor.to_string()},
            "event_kind_identity": {"integer": event_kind.to_string()},
            "active_source_content_digest": {"kind": "string", "text": active_digest},
            "reviewed_source_content_digest": {"kind": "string", "text": reviewed_digest},
            "attempt_identity": {"integer": attempt.to_string()},
            "event_identity": {"integer": event_identity.to_string()},
            "author_identity": {"integer": author.to_string()},
            "reviewer_identity": {"integer": reviewer.to_string()},
            "assignment_identity": {"integer": "16"},
            "acknowledged": {"boolean": acknowledged},
            "accepted": {"boolean": accepted},
            "reassigned": {"boolean": reassigned},
            "assignment_accepted": {"boolean": assignment_accepted}
        }}, "stamp": 3
    })
}

#[derive(Clone, Copy)]
enum EventVariant {
    Qualified,
    Receipt,
    SelfReview,
    StaleSourceContent,
    WrongActiveSourceContent,
    UnacceptedReview,
    UnacceptedReassignment,
    AcceptedReassignment,
    WrongSourceEvent,
    WrongSourceAuthority,
    WrongSourceActor,
    WrongRevision,
    WrongAttempt,
}

fn request(
    directory: &Path,
    variant: EventVariant,
    stamp: u64,
    incomplete: bool,
    pending: bool,
) -> std::path::PathBuf {
    let source = native_source();
    let markdown = format!(
        "# Synthetic process\n\n## Invariants\n\n### review_acceptance\n```ix:native\n{source}```\n"
    );
    std::fs::write(directory.join("process.md"), markdown).expect("Markdown source writes");
    std::fs::write(directory.join("counter.json"), MODEL).expect("model writes");

    let mut opening_receipt = event(EventVariant::Receipt);
    opening_receipt["stamp"] = json!(0);
    let mut observation = event(variant);
    observation["stamp"] = json!(stamp);
    if matches!(variant, EventVariant::Receipt) {
        observation["position"]["sample"]["event_identity"] = json!({"integer": "25"});
    }
    let receipt_sample = &opening_receipt["position"]["sample"];
    let review_sample = &observation["position"]["sample"];
    if matches!(variant, EventVariant::Receipt) {
        assert_eq!(
            receipt_sample["source_authority_identity"],
            review_sample["source_authority_identity"]
        );
    } else {
        assert_ne!(
            receipt_sample["source_authority_identity"],
            review_sample["source_authority_identity"]
        );
    }
    assert_ne!(
        receipt_sample["event_identity"],
        review_sample["event_identity"]
    );
    for sample in [receipt_sample, review_sample] {
        for field in [
            "github_event_identity",
            "linear_event_identity",
            "relay_event_identity",
            "gate_event_identity",
        ] {
            assert!(
                sample.get(field).is_none(),
                "unexpected cross-source field {field}"
            );
        }
    }
    let completeness = if incomplete {
        json!("incomplete")
    } else {
        json!({"complete": {"through": if pending { 3 } else { 5 }}})
    };
    let watermark = if pending {
        3
    } else if incomplete {
        5
    } else {
        6
    };
    let scope = if pending { "open" } else { "closed" };
    let clocks = json!({"review-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}});
    let request = json!({"format": "native-run/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {
            "file": "counter.json", "authority": "synthetic", "identity": "synthetic:counter",
            "document": "Counter", "formal_revision": 1
        }}],
        "program": {
            "source": {"file": "process.md", "authority": "synthetic",
                "identity": ORIGINAL_IDENTITY, "document": "ReviewProcess", "formal_revision": 1},
            "extraction": {"body": {"authority": "synthetic",
                "identity": BODY_IDENTITY, "document": "ReviewAcceptance"}},
            "clauses": [{"clause": "review_acceptance", "package": "test/counter"}]
        },
        "clocks": clocks,
        "clause": {"selection": {"temporal": {"name": "ReviewAccepted", "trace": {"timestamped": {
            "observations": [opening_receipt, observation],
            "progress": {"watermark": watermark, "completeness": completeness,
                "scope": scope, "execution": "closed"},
            "lower_boundary": "authoritative-origin",
            "binding": {"profile": PROFILE, "clock": "review-ms", "parameters": clocks["review-ms"]},
            "missing": []
        }} }}, "observations": {}}
    }});
    assert_eq!(
        request["request"]["program"]["extraction"]["body"]["identity"],
        BODY_IDENTITY
    );
    assert_eq!(
        request["request"]["models"][0]["source"]["identity"],
        "synthetic:counter"
    );
    let path = directory.join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

fn run(path: &Path) -> command::RunResult {
    command::run(&fsl_command::command::RunRequest::new(
        path,
        &crate::negotiation::Fr290,
    ))
    .unwrap_or_else(|error| panic!("{}", error.value().expect("error document")))
}

fn result(
    directory: &Path,
    variant: EventVariant,
    stamp: u64,
    incomplete: bool,
    pending: bool,
) -> command::RunResult {
    run(&request(directory, variant, stamp, incomplete, pending))
}

fn analyze_embedded_protocol(body: &[u8]) -> Outcome {
    analyze_embedded_protocol_with_classification(body, "effective")
}

fn analyze_embedded_protocol_with_classification(body: &[u8], classification: &str) -> Outcome {
    let case = Case::new();
    case.write("review.native", body);
    case.write("counter.json", MODEL);
    case.write(
        "source-invocation.json",
        include_bytes!("../../../examples/protocol-recommendation/source-invocation.json"),
    );
    case.write(
        "source-pre.json",
        include_bytes!("../../../examples/protocol-recommendation/source-pre.json"),
    );
    case.write(
        "source-post.json",
        include_bytes!("../../../examples/protocol-recommendation/source-post.json"),
    );
    let mut snapshot: Value = serde_json::from_slice(PROTOCOL_SNAPSHOT).expect("snapshot fixture");
    snapshot["identity"] =
        json!({"authority": "synthetic", "identity": "synthetic:review-process-start"});
    case.json("start.json", &snapshot);

    let mut request: Value =
        serde_json::from_str(PROTOCOL_REQUEST).expect("protocol request fixture");
    request["request"]["program"]["source"] = json!({
        "file": "review.native", "authority": "synthetic",
        "identity": BODY_IDENTITY,
        "document": "ReviewAcceptance", "formal_revision": 1
    });
    request["request"]["models"][0]["source"] = json!({
        "file": "counter.json", "authority": "synthetic", "identity": "synthetic:counter",
        "document": "Counter", "formal_revision": 1
    });
    request["request"]["clocks"] =
        json!({"review-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}});
    request["request"]["documents"][0]["file"] = json!("start.json");
    request["request"]["subject"]["initial_states"] =
        json!([{"authority": "synthetic", "identity": "synthetic:review-process-start"}]);
    request["request"]["subject"]["universes"] =
        json!([{"authority": "synthetic", "identity": "synthetic:review-process-start"}]);
    request["request"]["subject"]["protocol"]["roles"] = json!({
        "Requester": quire_role_binding("requester", classification),
        "Reviewer": quire_role_binding("reviewer", classification)
    });
    assert_eq!(
        request["request"]["program"]["source"]["identity"],
        BODY_IDENTITY
    );
    assert_eq!(
        request["request"]["models"][0]["source"]["identity"],
        "synthetic:counter"
    );
    analyze(&case.json("analyze.json", &request))
}

fn quire_assignment(role: &str, classification: &str) -> Value {
    let identity =
        |kind: &str| json!({"authority": "synthetic", "identity": format!("review/{role}/{kind}")});
    json!({
        "declaration": identity("declaration"),
        "principal": identity("principal"),
        "role_spec": identity("role-spec"),
        "assigned_principal": identity("principal"),
        "assigned_role": identity("role-spec"),
        "assignment": identity("assignment"),
        "applies_to_scope": [identity("scope")],
        "classification": classification
    })
}

fn quire_role_binding(role: &str, classification: &str) -> Value {
    let identity =
        |kind: &str| json!({"authority": "synthetic", "identity": format!("review/{role}/{kind}")});
    json!({
        "type": "model-binding",
        "selection": "test/counter",
        "expected_role_spec": identity("role-spec"),
        "selected_scope": identity("scope"),
        "quire_assignment": quire_assignment(role, classification)
    })
}

#[test]
#[trace("FR-1050-AC-1", "FR-1050-AC-7", "FR-1050-AC-11", "FR-1050-AC-13")]
fn an_embedded_review_trace_keeps_source_identity_and_repeats_deterministically() {
    let first_dir = tempfile::tempdir().expect("first case directory");
    let first = result(first_dir.path(), EventVariant::Qualified, 3, false, false);
    let first_doc = first.value.as_value();
    assert_eq!(first.exit_code, 0, "{first_doc}");
    assert_eq!(
        first_doc["disposition"]["category"], "success",
        "{first_doc}"
    );
    assert_eq!(first_doc["axes"]["truth"], "true", "{first_doc}");
    assert_eq!(
        first_doc["extraction"]["original"]["identity"],
        ORIGINAL_IDENTITY
    );
    assert_eq!(first_doc["extraction"]["body"]["identity"], BODY_IDENTITY);
    assert_eq!(
        first_doc["extraction"]["binding"]["clause"],
        "review_acceptance"
    );
    let body = first_doc["extraction"]["body"]["bytes"]
        .as_array()
        .expect("body bytes are retained")
        .iter()
        .map(|byte| u8::try_from(byte.as_u64().expect("byte is an integer")).expect("u8"))
        .collect::<Vec<_>>();
    let body = String::from_utf8(body).expect("body is UTF-8");
    assert!(
        body.contains("protocol Review"),
        "the selected body declares its protocol"
    );
    assert!(
        body.contains("model M = \"test/counter\""),
        "the protocol model identity is retained"
    );
    for field in [
        "process_identity",
        "repository_identity",
        "repository_revision_identity",
        "case_identity",
        "source_authority_identity",
        "source_reported_actor_identity",
        "event_kind_identity",
        "active_source_content_digest",
        "reviewed_source_content_digest",
        "attempt_identity",
        "event_identity",
        "assignment_identity",
    ] {
        assert!(body.contains(field), "{field} absent from extracted body");
    }
    for field in [
        "github_event_identity",
        "linear_event_identity",
        "relay_event_identity",
        "gate_event_identity",
    ] {
        assert!(
            !body.contains(field),
            "one source event must not carry {field}"
        );
    }
    let protocol = analyze_embedded_protocol(body.as_bytes());
    let protocol_document = protocol.expect("analyze", "success", 0);
    assert_eq!(protocol_document["items"][0]["claim_name"], "Review");
    assert_eq!(protocol_document["items"][0]["record"]["result"], "proved");
    assert_eq!(
        protocol_document["items"][0]["certificate"]["accepted"],
        true
    );
    assert_eq!(
        protocol_document["items"][0]["certificate"]["identity"]["model"],
        "test/counter"
    );
    assert_eq!(
        protocol_document["items"][0]["request"]["claim"]["node"]["package"],
        BODY_IDENTITY
    );
    let assignment = &protocol_document["items"][0]["request"]["temporal"]["subject"]["protocol"]
        ["roles"]["Reviewer"]["quire_assignment"];
    assert_eq!(
        assignment["declaration"]["identity"],
        "review/reviewer/declaration"
    );
    assert_eq!(
        protocol_document["items"][0]["request"]["temporal"]["subject"]["protocol"]["roles"]
            ["Reviewer"]["expected_role_spec"]["identity"],
        "review/reviewer/role-spec"
    );
    assert_eq!(
        protocol_document["items"][0]["request"]["temporal"]["subject"]["protocol"]["roles"]
            ["Reviewer"]["selected_scope"]["identity"],
        "review/reviewer/scope"
    );
    assert_eq!(
        assignment["principal"]["identity"],
        "review/reviewer/principal"
    );
    assert_eq!(
        assignment["role_spec"]["identity"],
        "review/reviewer/role-spec"
    );
    assert_eq!(
        assignment["assignment"]["identity"],
        "review/reviewer/assignment"
    );
    assert_eq!(
        assignment["assigned_principal"]["identity"],
        "review/reviewer/principal"
    );
    assert_eq!(
        assignment["assigned_role"]["identity"],
        "review/reviewer/role-spec"
    );
    assert_eq!(
        assignment["applies_to_scope"][0]["identity"],
        "review/reviewer/scope"
    );
    assert_eq!(assignment["classification"], "effective");

    let second_dir = tempfile::tempdir().expect("second case directory");
    let second = result(second_dir.path(), EventVariant::Qualified, 3, false, false);
    assert_eq!(first_doc, second.value.as_value());
}

#[test]
#[trace("FR-1050-AC-8", "FR-1050-AC-9")]
fn classifications_are_preserved_and_only_effective_binds_a_checked_protocol_role() {
    let effective = PROTOCOL_SNAPSHOT;
    let request_case = Case::new();
    request_case.write("review.native", native_source().as_bytes());
    request_case.write("counter.json", MODEL);
    request_case.write(
        "source-invocation.json",
        include_bytes!("../../../examples/protocol-recommendation/source-invocation.json"),
    );
    request_case.write(
        "source-pre.json",
        include_bytes!("../../../examples/protocol-recommendation/source-pre.json"),
    );
    request_case.write(
        "source-post.json",
        include_bytes!("../../../examples/protocol-recommendation/source-post.json"),
    );
    let mut snapshot: Value = serde_json::from_slice(effective).expect("snapshot fixture");
    snapshot["identity"] = json!({"authority": "synthetic", "identity": "start"});
    request_case.json("start.json", &snapshot);
    let mut request: Value = serde_json::from_str(PROTOCOL_REQUEST).expect("request fixture");
    request["request"]["program"]["source"] = json!({
        "file": "review.native", "authority": "synthetic", "identity": "review", "document": "Review", "formal_revision": 1
    });
    request["request"]["models"][0]["source"] = json!({
        "file": "counter.json", "authority": "synthetic", "identity": "counter", "document": "Counter", "formal_revision": 1
    });
    request["request"]["documents"][0]["file"] = json!("start.json");
    request["request"]["clocks"] = json!({
        "review-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"}
    });
    request["request"]["subject"]["initial_states"] =
        json!([{"authority":"synthetic","identity":"start"}]);
    request["request"]["subject"]["universes"] =
        json!([{"authority":"synthetic","identity":"start"}]);
    request["request"]["subject"]["protocol"]["protocol"] = json!("Review");
    request["request"]["subject"]["protocol"]["roles"] = json!({
        "Requester": quire_role_binding("requester", "effective"),
        "Reviewer": quire_role_binding("reviewer", "effective")
    });
    for classification in ["not_yet_effective", "expired", "out_of_scope"] {
        request["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
            ["classification"] = json!(classification);
        let result = analyze(&request_case.json("analyze.json", &request));
        assert_eq!(result.exit, 20, "{}", result.document);
        assert_eq!(result.document["items"][0]["record"]["result"], "declined");
        let assignment = &result.document["items"][0]["request"]["temporal"]["subject"]["protocol"]
            ["roles"]["Reviewer"]["quire_assignment"];
        assert_eq!(
            assignment["declaration"]["identity"],
            "review/reviewer/declaration"
        );
        assert_eq!(
            result.document["items"][0]["request"]["temporal"]["subject"]["protocol"]["roles"]
                ["Reviewer"]["expected_role_spec"]["identity"],
            "review/reviewer/role-spec"
        );
        assert_eq!(
            result.document["items"][0]["request"]["temporal"]["subject"]["protocol"]["roles"]
                ["Reviewer"]["selected_scope"]["identity"],
            "review/reviewer/scope"
        );
        assert_eq!(
            assignment["principal"]["identity"],
            "review/reviewer/principal"
        );
        assert_eq!(
            assignment["role_spec"]["identity"],
            "review/reviewer/role-spec"
        );
        assert_eq!(
            assignment["assignment"]["identity"],
            "review/reviewer/assignment"
        );
        assert_eq!(
            assignment["assigned_principal"]["identity"],
            "review/reviewer/principal"
        );
        assert_eq!(
            assignment["assigned_role"]["identity"],
            "review/reviewer/role-spec"
        );
        assert_eq!(
            assignment["applies_to_scope"][0]["identity"],
            "review/reviewer/scope"
        );
        assert_eq!(assignment["classification"], classification);
    }

    let mut missing_principal = request.clone();
    missing_principal["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        .as_object_mut()
        .expect("typed assignment is an object")
        .remove("principal");
    missing_principal["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        ["relay_session"] = json!("synthetic/relay/session");

    let mut missing_role_spec = request.clone();
    missing_role_spec["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        .as_object_mut()
        .expect("typed assignment is an object")
        .remove("role_spec");

    let mut missing_scope = request.clone();
    missing_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        ["applies_to_scope"] = json!([]);

    let mut missing_expected_role = request.clone();
    missing_expected_role["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        .as_object_mut()
        .expect("role selection is an object")
        .remove("expected_role_spec");

    let mut missing_selected_scope = request.clone();
    missing_selected_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        .as_object_mut()
        .expect("role selection is an object")
        .remove("selected_scope");

    let mut mismatched_principal = request.clone();
    mismatched_principal["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["assigned_principal"]["identity"] =
        json!("review/reviewer/other-principal");

    let mut mismatched_role = request.clone();
    mismatched_role["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        ["assigned_role"]["identity"] = json!("review/reviewer/other-role");

    let mut wrong_expected_role = request.clone();
    wrong_expected_role["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["role_spec"]["identity"] = json!("review/reviewer/other-role");
    wrong_expected_role["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["assigned_role"]["identity"] = json!("review/reviewer/other-role");
    wrong_expected_role["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["classification"] = json!("effective");

    let mut wrong_selected_scope = request.clone();
    wrong_selected_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["applies_to_scope"][0]["identity"] =
        json!("review/reviewer/other-scope");
    wrong_selected_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["classification"] = json!("effective");

    let mut ambiguous_scope = request.clone();
    let scope = ambiguous_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["applies_to_scope"][0]
        .clone();
    ambiguous_scope["request"]["subject"]["protocol"]["roles"]["Reviewer"]["quire_assignment"]
        ["applies_to_scope"]
        .as_array_mut()
        .expect("scopes are an array")
        .push(scope);

    let mut duplicate_assignment = request.clone();
    duplicate_assignment["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["assignment"] = duplicate_assignment["request"]["subject"]["protocol"]
        ["roles"]["Requester"]["quire_assignment"]["assignment"]
        .clone();

    let mut duplicate_declaration = request.clone();
    duplicate_declaration["request"]["subject"]["protocol"]["roles"]["Reviewer"]
        ["quire_assignment"]["declaration"] = duplicate_declaration["request"]["subject"]
        ["protocol"]["roles"]["Requester"]["quire_assignment"]["declaration"]
        .clone();

    for (label, invalid_request) in [
        (
            "principal is missing despite relay session",
            missing_principal,
        ),
        ("RoleSpec reference is missing", missing_role_spec),
        ("scope reference is missing", missing_scope),
        ("expected RoleSpec is missing", missing_expected_role),
        ("selected scope is missing", missing_selected_scope),
        (
            "assigned Principal reference disagrees",
            mismatched_principal,
        ),
        ("assigned RoleSpec reference disagrees", mismatched_role),
        (
            "internally consistent RoleSpec is unexpected",
            wrong_expected_role,
        ),
        (
            "internally consistent scope does not contain selected scope",
            wrong_selected_scope,
        ),
        ("scope reference is ambiguous", ambiguous_scope),
        (
            "RoleAssignment reference is ambiguous",
            duplicate_assignment,
        ),
        (
            "RoleAssignment declaration is ambiguous",
            duplicate_declaration,
        ),
    ] {
        let result = analyze(&request_case.json("analyze.json", &invalid_request));
        assert_eq!(result.exit, 20, "{label}: {}", result.document);
        assert_eq!(result.document["category"], "refusal", "{label}");
    }
}

#[test]
#[trace(
    "FR-1050-AC-2",
    "FR-1050-AC-3",
    "FR-1050-AC-5",
    "FR-1050-AC-6",
    "FR-1050-AC-11"
)]
fn receipt_late_self_review_stale_revision_and_unaccepted_reassignment_do_not_qualify() {
    for (variant, stamp, description) in [
        (EventVariant::Receipt, 2, "receipt is not acknowledgement"),
        (
            EventVariant::Qualified,
            6,
            "late acknowledgement misses the window",
        ),
        (
            EventVariant::SelfReview,
            3,
            "self-review is not independent",
        ),
        (
            EventVariant::StaleSourceContent,
            3,
            "stale source content does not qualify",
        ),
        (
            EventVariant::WrongActiveSourceContent,
            3,
            "unbound active source content does not qualify",
        ),
        (
            EventVariant::UnacceptedReassignment,
            3,
            "unaccepted reassignment does not qualify",
        ),
        (
            EventVariant::UnacceptedReview,
            3,
            "unaccepted review does not qualify",
        ),
        (
            EventVariant::WrongSourceEvent,
            3,
            "unbound source event identity does not qualify",
        ),
        (
            EventVariant::WrongSourceAuthority,
            3,
            "unbound source authority identity does not qualify",
        ),
        (
            EventVariant::WrongSourceActor,
            3,
            "source-reported actor must match the review actor",
        ),
        (
            EventVariant::WrongRevision,
            3,
            "wrong repository revision does not qualify with identical bytes",
        ),
        (
            EventVariant::WrongAttempt,
            3,
            "wrong attempt does not qualify with identical bytes",
        ),
    ] {
        let directory = tempfile::tempdir().expect("case directory");
        let outcome = result(directory.path(), variant, stamp, false, false);
        let document = outcome.value.as_value();
        assert_eq!(outcome.exit_code, 10, "{description}: {document}");
        assert_eq!(
            document["disposition"]["category"], "violation",
            "{description}: {document}"
        );
        assert_eq!(
            document["axes"]["truth"], "false",
            "{description}: {document}"
        );
        let repeat_directory = tempfile::tempdir().expect("repeat case directory");
        let repeated = result(repeat_directory.path(), variant, stamp, false, false);
        assert_eq!(document, repeated.value.as_value(), "{description} repeats");
    }
}

#[test]
#[trace("FR-1050-AC-5")]
fn accepted_reassignment_recovers_to_success() {
    let directory = tempfile::tempdir().expect("case directory");
    let outcome = result(
        directory.path(),
        EventVariant::AcceptedReassignment,
        3,
        false,
        false,
    );
    let document = outcome.value.as_value();
    assert_eq!(outcome.exit_code, 0, "{document}");
    assert_eq!(document["disposition"]["category"], "success", "{document}");
    assert_eq!(document["axes"]["truth"], "true", "{document}");
}

#[test]
#[trace("FR-1050-AC-4")]
fn incomplete_review_trace_has_no_completed_truth() {
    let directory = tempfile::tempdir().expect("case directory");
    let outcome = result(directory.path(), EventVariant::Receipt, 3, true, false);
    let document = outcome.value.as_value();
    assert_eq!(outcome.exit_code, 11, "{document}");
    assert_eq!(
        document["disposition"]["category"], "indeterminate",
        "{document}"
    );
    assert_eq!(document["axes"]["truth"], Value::Null, "{document}");
    assert_eq!(
        document["disposition"]["temporal"]["reason"]["kind"], "incomplete-input",
        "{document}"
    );
    let repeated_directory = tempfile::tempdir().expect("repeated incomplete directory");
    let repeated = result(
        repeated_directory.path(),
        EventVariant::Receipt,
        3,
        true,
        false,
    );
    assert_eq!(document, repeated.value.as_value());

    let pending_directory = tempfile::tempdir().expect("pending case directory");
    let pending = result(
        pending_directory.path(),
        EventVariant::Receipt,
        3,
        false,
        true,
    );
    let pending_doc = pending.value.as_value();
    assert_eq!(
        pending_doc["disposition"]["category"], "pending",
        "{pending_doc}"
    );
    assert_eq!(pending_doc["axes"]["truth"], "pending", "{pending_doc}");
    assert_eq!(
        pending_doc["disposition"]["temporal"]["deadline"], 5,
        "{pending_doc}"
    );
    let repeated_pending_directory = tempfile::tempdir().expect("repeated pending directory");
    let repeated_pending = result(
        repeated_pending_directory.path(),
        EventVariant::Receipt,
        3,
        false,
        true,
    );
    assert_eq!(pending_doc, repeated_pending.value.as_value());
}
