// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public analyze diagnostics for supplied protocol traces.

use super::{
    analyze, label, order_steps, prepare_replay_item, replay_item, trace_document, StepKind,
};
use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, LimitKind};
use fsl_analyze::protocol_analysis::{SuppliedTrace, TraceDefect};
use fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError;
use fsl_eval::simulation::model::plan_ledger::PlanLedger;
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn trace_budget(work: u64, cancel: &Cancel) -> fsl_foundation::budget::Budget {
    fsl_analyze::analyze::EngineBounds::default()
        .item_budget(fsl_replay::spine::default_accounting(work), cancel)
}

fn read_defect(trace: &Value) -> TraceDefect {
    let item = trace_budget(fsl_replay::spine::DEFAULT_WORK_UNITS, &Cancel::new());
    let ledger = PlanLedger::for_finite_replay(&item);
    let Err(TraceReadError::Defect(defect)) =
        SuppliedTrace::read(trace.to_string().as_bytes(), &ledger)
    else {
        panic!("funded malformed trace must report its strict reader defect")
    };
    defect
}

/// Byte admission precedes even strict duplicate detection. A denied
/// indivisible read leaves the earlier prefix paid and the input untouched.
#[trace("FR-941-AC-15")]
#[test]
fn trace_admission_preserves_paid_work_and_the_original_cancel_before_parsing() {
    let raw = br#"{"prefix":[],"prefix":[]}"#;
    let size = raw.len() as u64;
    for prefix in [0_u64, 3] {
        let bound = prefix + size - 1;
        let item = trace_budget(bound, &Cancel::new());
        let ledger = PlanLedger::for_finite_replay(&item);
        if prefix != 0 {
            ledger
                .meter()
                .charge(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(prefix)))
                .unwrap();
        }
        let Err(TraceReadError::Accounting(stop)) = SuppliedTrace::read(raw, &ledger) else {
            panic!("byte admission must stop before duplicate detection")
        };
        assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
        assert_eq!((stop.limit, stop.consumed), (bound, prefix));
        assert_eq!(stop.next_charge, Integer::from(size));
        assert_eq!(item.work_scope().consumed_work(), prefix);
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let caller = Cancel::new();
        let item = trace_budget(size - 1, &caller);
        let ledger = PlanLedger::for_finite_replay(&item);
        caller.cancel(cause);
        assert!(
            matches!(SuppliedTrace::read(raw,&ledger),Err(TraceReadError::Cancelled(source)) if source==cause)
        );
        assert_eq!(item.work_scope().consumed_work(), 0);
    }
    let item = trace_budget(fsl_replay::spine::DEFAULT_WORK_UNITS, &Cancel::new());
    let ledger = PlanLedger::for_finite_replay(&item);
    let Err(TraceReadError::Defect(defect)) = SuppliedTrace::read(raw, &ledger) else {
        panic!("funded trace reaches strict duplicate detection")
    };
    assert_eq!(defect.cause(), "duplicate-member");
    assert_eq!(defect.path(), "/prefix");
}

fn declined(item: Value, cause: &str, pointer: &str, position: Option<usize>) {
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "invalid_runtime_input", "{item}");
    assert_eq!(diagnostic["cause"], cause, "{item}");
    assert_eq!(diagnostic["detail"]["path"], pointer, "{item}");
    assert_eq!(diagnostic["detail"]["position"], json!(position), "{item}");
}

#[trace("FR-941-AC-11")]
#[test]
fn a_duplicate_nested_member_is_refused_even_when_the_last_value_is_correct() {
    let trace = trace_document("duplicate", &order_steps(&[StepKind::Send]));
    let (ws, path) = prepare_replay_item("duplicate", &trace);
    let duplicate =
        trace
            .to_string()
            .replacen(r#""step":"send""#, r#""st\u0065p":"lose","step":"send""#, 1);
    ws.write("trace.json", duplicate.as_bytes());
    declined(
        analyze(&path).item(0),
        "duplicate-member",
        "/prefix/0/transition/step",
        Some(0),
    );
}

#[trace("FR-941-AC-11")]
#[test]
fn a_duplicate_document_member_is_refused_at_the_second_occurrence() {
    let trace = trace_document("root-duplicate", &[]);
    let (ws, path) = prepare_replay_item("root-duplicate", &trace);
    let duplicate = trace
        .to_string()
        .replacen(r#""prefix":[]"#, r#""prefix":[],"prefix":[]"#, 1);
    ws.write("trace.json", duplicate.as_bytes());
    declined(analyze(&path).item(0), "duplicate-member", "/prefix", None);
}

fn refused_at(path: &std::path::Path, pointer: &str) {
    let run = analyze(path);
    let refusal = run.document();
    assert_eq!(run.exit, 20, "{refusal}");
    assert_eq!(refusal["category"], "refusal", "{refusal}");
    assert_eq!(refusal["diagnostics"][0]["code"], "invalid-request");
    let message = refusal["diagnostics"][0]["message"]
        .as_str()
        .expect("message");
    assert!(message.contains(pointer), "{message}");
}

#[trace("FR-941-AC-12")]
#[test]
fn a_trace_must_declare_its_identity_even_with_a_matching_wrapper() {
    let mut trace = trace_document(
        "declaration",
        &order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]),
    );
    let (ws, path) = prepare_replay_item("declaration", &trace);
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    let documents = request["request"]["documents"]
        .as_array_mut()
        .expect("documents");
    let index = documents
        .iter()
        .position(|entry| entry["file"] == "trace.json")
        .expect("trace");
    documents[index]["identity"] = trace["identity"].clone();
    ws.write("analyze.json", request.to_string().as_bytes());
    let accepted = analyze(&path).item(0);
    assert_eq!(label(&accepted), "proved", "{accepted}");

    trace
        .as_object_mut()
        .expect("trace")
        .remove("identity")
        .expect("declaration");
    ws.write("trace.json", trace.to_string().as_bytes());
    let defect = read_defect(&trace);
    assert_eq!(defect.cause(), "missing-member");
    assert_eq!(defect.path(), "/identity");
    assert_eq!(defect.position(), None);

    let pointer = format!("/documents/{index}/identity");
    refused_at(&path, &pointer);
    request["request"]["documents"][index] = json!({"file":"trace.json"});
    ws.write("analyze.json", request.to_string().as_bytes());
    refused_at(&path, &pointer);
}

#[trace("FR-941-AC-12")]
#[test]
fn empty_trace_labels_are_refused_at_provision_and_in_the_reader() {
    for field in ["authority", "identity"] {
        let mut trace = trace_document("empty-label", &[]);
        trace["identity"][field] = json!("");
        let (_ws, path) = prepare_replay_item("empty-label", &trace);
        let request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
        let index = request["request"]["documents"]
            .as_array()
            .expect("documents")
            .iter()
            .position(|document| document["file"] == "trace.json")
            .expect("trace index");
        refused_at(&path, &format!("/documents/{index}/identity/{field}"));

        let defect = read_defect(&trace);
        assert_eq!(defect.cause(), "invalid-value");
        assert_eq!(defect.path(), format!("/identity/{field}"));
        assert_eq!(defect.position(), None);
    }
}

#[trace("FR-941-AC-13")]
#[test]
fn extra_document_member_escapes_the_slash_in_its_pointer() {
    let mut trace = trace_document("slash", &[]);
    trace["extra/name"] = json!(1);
    declined(
        replay_item("slash", &trace).item(0),
        "unknown-member",
        "/extra~1name",
        None,
    );
}

#[trace("FR-941-AC-13")]
#[test]
fn extra_step_member_escapes_the_tilde_in_its_pointer() {
    let mut trace = trace_document("tilde", &order_steps(&[StepKind::Send]));
    trace["prefix"][0]["extra~1name"] = json!(1);
    declined(
        replay_item("tilde", &trace).item(0),
        "unknown-member",
        "/prefix/0/extra~01name",
        Some(0),
    );
}

#[trace("FR-941-AC-10")]
#[test]
fn interval_send_requires_the_count_and_a_complete_entry() {
    let body =
        super::order_protocol(true).replace("delivery exactly-once-premise", "delivery [1,1]");
    let package = crate::litmus::package_called("analyze-unit", &body);
    let steps = super::order_steps_over(&package, &[StepKind::Send]);
    let trace = trace_document("interval", &steps);
    let replay = |trace: &Value| super::replay_item_over("interval", &body, trace).item(0);
    let emitted = replay(&trace);
    assert_eq!(label(&emitted), "proved", "{emitted}");
    for (parent, member) in [
        ("/transition", "count"),
        ("/send_record/entries/0", "outcome"),
    ] {
        let mut changed = trace.clone();
        changed["prefix"][0]
            .pointer_mut(parent)
            .and_then(Value::as_object_mut)
            .and_then(|object| object.remove(member))
            .expect("a required member");
        declined(
            replay(&changed),
            "missing-member",
            &format!("/prefix/0{parent}/{member}"),
            Some(0),
        );
    }
}
