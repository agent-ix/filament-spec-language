// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940, FR-636 (QSL-2785): a
//! `finite-replay` item over a supplied protocol trace and a
//! `global-conformance` item over a supplied recording settle from the
//! package bytes exactly as they settle from the authored source.

#[path = "analyze_package_replay_conformance/search.rs"]
mod search;

use fsl_eval::simulation::protocol::{ProtocolTransition, StepKind};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, litmus_request, order_protocol, package_selection, request_over, Run,
    Workspace, HANDOFF,
};
use crate::protocol_composition::{
    order_steps, order_steps_for_protocol_with_roles_selecting, order_steps_with_roles,
    trace_document,
};

mod finite_replay_budget;

fn selected_recording_root(source: &str, protocol: &str) -> Value {
    use crate::protocol_recording_fixture_handoffs::{with_fixture_routes_for, FixtureModel};

    let selected = std::cell::RefCell::new(None);
    with_fixture_routes_for(
        source,
        protocol,
        FixtureModel::Litmus,
        None,
        |route, _, system, _, _, _| {
            if route == "source" {
                *selected.borrow_mut() = Some(crate::recording_root_input::caller_root(
                    system.model(),
                    &crate::litmus::key("Core"),
                    &fsl_eval::model_subject::ModelInstance {
                        population: crate::litmus::key("cores"),
                        key: "core".to_owned(),
                    },
                    fsl_replay::ObservationIdentity {
                        authority: "test".to_owned(),
                        identity: "selected-origin-claim".to_owned(),
                    },
                ));
            }
        },
    );
    selected
        .into_inner()
        .expect("the source route exposes the selected model owner")
}

fn selected_recording_routes(name: &str, protocol: &str, item: Value) -> (Run, Run) {
    // Selection retention is independent of later recording evidence admission.
    let mut recording = recording_document("Flow");
    recording["execution_instance"] = workflow_key();
    for observation in recording["observations"].as_array_mut().unwrap() {
        observation["instance"] = workflow_key();
    }
    recording_routes(name, protocol, json!([item]), recording)
}

fn recording_routes(name: &str, protocol: &str, items: Value, recording: Value) -> (Run, Run) {
    let ws = Workspace::new(name);
    let path = litmus_request(&ws, protocol, json!({"items":items}));
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    ws.write("selected-recording.json", recording.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file":"selected-recording.json"}));
    let (mut members, _) = package_selection(&ws, &request["request"]);
    for (index, item) in request["request"]["items"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .enumerate()
    {
        if item.get("recording").is_some() && item["kind"] == "global-conformance" {
            let root = selected_recording_root(&crate::litmus::unit_text(protocol), "Flow");
            item["assessed_root"] = root.clone();
            members["items"][index]["assessed_root"] = root;
        }
    }
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(&path);
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package = analyze(
        &ws.write(
            "selected-package.json",
            json!({"format":"native-analyze/1","request":members})
                .to_string()
                .as_bytes(),
        ),
    );
    (source, package)
}

fn workflow_key() -> Value {
    json!({"authority":"runtime-B","kind":"workflow-instance","identity":[0,255,128]})
}

#[test]
#[trace("FSpec-FR-520-AC-22")]
fn selected_origin_key_echoes_exactly_on_source_and_admitted_package_routes() {
    let item = json!({"claim":"Flow","kind":"global-conformance",
        "recording":{"authority":"test","identity":"recording"},
        "execution_instance":workflow_key(),
        "temporal":{"subject":bound_protocol_subject("core")}});
    let (source, package) =
        selected_recording_routes("origin-selection-echo", &order_protocol(true), item);
    for run in [&source, &package] {
        assert_eq!(
            run.item(0)["request"]["execution_instance"],
            workflow_key(),
            "{}",
            run.document()
        );
        assert!(run.item(0)["request"].get("workflow_bindings").is_none());
    }
}

#[test]
#[trace("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn selected_workflow_carriers_refuse_wrong_routes_and_actual_activation_arms() {
    let bindings = json!({"authority":"runtime-B","entries":[]});
    let origin = order_protocol(true);
    let each = origin.replace("on origin", "on each (t: M::Cell)");
    assert_ne!(
        origin, each,
        "the control must change the authored activation"
    );
    for (name, protocol, item, member, cause) in [
        (
            "origin-bindings",
            origin.as_str(),
            json!({"claim":"Flow","kind":"global-conformance",
            "recording":{"authority":"test","identity":"recording"},
            "execution_instance":workflow_key(),"workflow_bindings":bindings}),
            "workflow_bindings",
            "invalid-value",
        ),
        (
            "each-origin-key",
            each.as_str(),
            json!({"claim":"Flow","kind":"global-conformance",
            "recording":{"authority":"test","identity":"recording"},
            "execution_instance":workflow_key()}),
            "execution_instance",
            "invalid-value",
        ),
        (
            "origin-missing-key",
            origin.as_str(),
            json!({"claim":"Flow","kind":"global-conformance",
            "recording":{"authority":"test","identity":"recording"}}),
            "execution_instance",
            "missing-member",
        ),
        (
            "enumeration-bindings",
            origin.as_str(),
            json!({"claim":"Flow","kind":"global-conformance",
            "workflow_bindings":{"authority":"runtime-B","entries":[]}}),
            "workflow_bindings",
            "invalid-value",
        ),
        (
            "finite-bindings",
            origin.as_str(),
            json!({"claim":"Flow","kind":"finite-replay",
            "workflow_bindings":{"authority":"runtime-B","entries":[]}}),
            "workflow_bindings",
            "invalid-value",
        ),
        (
            "value-key",
            origin.as_str(),
            json!({"claim":"Flow","kind":"value-validity","execution_instance":workflow_key()}),
            "execution_instance",
            "invalid-value",
        ),
    ] {
        let (source, package) = selected_recording_routes(name, protocol, item);
        for run in [&source, &package] {
            assert_eq!(run.exit, 20, "{}", run.document());
            let item = run.item(0);
            assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
            assert_eq!(
                item["record"]["diagnostic"]["detail"]["member"], member,
                "{item}"
            );
        }
    }
}

/// The source run of `items` over the order protocol with `documents`
/// provisioned, then the package run of the same request once the authored
/// unit and the handoff's `sources/` directory are deleted.
fn both_routes(name: &str, items: Value, documents: &[(&str, Value)]) -> (Run, Run) {
    let has_recording = documents
        .iter()
        .any(|(_, document)| document["format"] == "filament.protocol-recording/1");
    let protocol = if has_recording {
        recording_order_protocol()
    } else {
        order_protocol(true)
    };
    both_routes_with_protocol(name, &protocol, items, documents)
}

/// [`both_routes`] with an explicitly supplied protocol unit.
fn both_routes_with_protocol(
    name: &str,
    protocol: &str,
    items: Value,
    documents: &[(&str, Value)],
) -> (Run, Run) {
    both_routes_with_protocol_expect(name, protocol, items, documents, 0)
}

fn both_routes_with_protocol_expect(
    name: &str,
    protocol: &str,
    items: Value,
    documents: &[(&str, Value)],
    expected_exit: i32,
) -> (Run, Run) {
    let ws = Workspace::new(name);
    let path = litmus_request(&ws, protocol, json!({"items": items}));
    both_routes_from_request(&ws, &path, documents, expected_exit)
}

fn both_routes_from_request(
    ws: &Workspace,
    path: &std::path::Path,
    documents: &[(&str, Value)],
    expected_exit: i32,
) -> (Run, Run) {
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(path).expect("request")).expect("json");
    for (file, document) in documents {
        ws.write(file, document.to_string().as_bytes());
        request["request"]["documents"]
            .as_array_mut()
            .expect("documents")
            .push(json!({"file": file}));
    }
    if documents
        .iter()
        .any(|(_, document)| document["format"] == "filament.protocol-recording/1")
    {
        for item in request["request"]["items"]
            .as_array_mut()
            .expect("request items")
        {
            if item["kind"] == "global-conformance"
                && item.get("execution_instance").is_some()
                && item.get("recording").is_some()
                && item.get("assessed_root").is_none()
            {
                let protocol = item["claim"].as_str().expect("protocol claim");
                let source = std::fs::read_to_string(ws.path("program.fsl"))
                    .expect("the original program is available");
                item["assessed_root"] = selected_recording_root(&source, protocol);
            }
        }
    }
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(path);
    assert_eq!(source.exit, expected_exit, "{}", source.document());
    let (members, bytes) = package_selection(ws, &request["request"]);
    for (_, document) in documents {
        if document["format"] == "filament.protocol-recording/1" {
            assert_recording_predicate_parity(ws, &bytes, document);
        }
    }
    std::fs::remove_file(ws.path("program.fsl")).expect("the authored unit is removed");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("the handoff sources are removed");
    assert!(!sources.exists(), "the handoff sources are gone");
    let document = json!({"format": "native-analyze/1", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (source, package)
}

/// [`both_routes`] with a hand-supplied subject snapshot set.
fn both_routes_with_snapshots(
    name: &str,
    items: Value,
    snapshots: &[Vec<u8>],
    subject: Value,
) -> (Run, Run) {
    let ws = Workspace::new(name);
    let protocol = order_protocol(true);
    let path = request_over(
        &ws,
        &crate::litmus::unit_text(&protocol),
        &crate::litmus::resulting_document(),
        snapshots,
        json!({"items": items, "subject": subject}),
    );
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("the authored unit is removed");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("the handoff sources are removed");
    assert!(!sources.exists(), "the handoff sources are gone");
    let document = json!({"format": "native-analyze/1", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    (source, package)
}

fn keyed_core_snapshots(q_r1: &str) -> Vec<Vec<u8>> {
    crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .map(|bytes| {
            let mut snapshot: Value = serde_json::from_slice(&bytes).expect("snapshot JSON");
            for population in snapshot["populations"]
                .as_array_mut()
                .expect("snapshot populations")
            {
                if population["population"].to_string().contains("cores") {
                    let core = |key: &str, r1: &str| {
                        json!({"key": key, "type": "ix://test/litmus/Core", "fields": {
                            "r1": {"integer": r1}, "r2": {"integer": "0"},
                            "r3": {"integer": "0"}, "r4": {"integer": "0"}}})
                    };
                    population["objects"] = json!([core("p", "0"), core("q", q_r1)]);
                }
            }
            serde_json::to_vec(&snapshot).expect("snapshot JSON")
        })
        .collect()
}

fn both_routes_for_unit_with_snapshots(
    name: &str,
    unit: &str,
    items: Value,
    snapshots: &[Vec<u8>],
    subject: Option<Value>,
) -> (Run, Run) {
    let ws = Workspace::new(name);
    let mut extra = match subject {
        Some(subject) => json!({"items": items, "subject": subject}),
        None => json!({"items": items}),
    };
    extra["invocation"] = json!({"authority": "test", "identity": "analyze", "revision_namespace": "test", "revision": "1"});
    let path = request_over(
        &ws,
        &crate::litmus::unit_text(unit),
        &crate::litmus::resulting_document(),
        snapshots,
        extra,
    );
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    let source = analyze(&path);
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("authored unit is removed");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("handoff sources are removed");
    let package = analyze(
        &ws.write(
            "analyze-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    (source, package)
}

/// Compare the real recording assessor's causal binder frame and predicate
/// path, including the admitted package evaluator, before testing CLI parity.
fn assert_recording_predicate_parity(ws: &Workspace, bytes: &[u8], document: &Value) {
    use filament_exact::Value as ExactValue;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use std::sync::Arc;

    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the genuine producer handoff compiles");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(bytes, compiled.packages(), limits)
        .expect("the producer bytes admit");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("the producer identity rows join");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, witness_bounds, &witness_storage)
                .expect("equality rows join")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the actual producer supply joins");
    let owner = PackageModelInput::of_bounded(
        &bare,
        compiled.packages(),
        ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("native package input admits")
    .with_reference_budget(
        Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            witness_bounds,
            &witness_storage,
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let input = owner.input();
    let mut payload = document.clone();
    payload
        .as_object_mut()
        .expect("recording document")
        .remove("identity");
    let payload = serde_json::to_vec(&payload).expect("recording payload");
    let root = crate::route::TestRoot::new();
    let mut source_exec = root.exec();
    let mut package_exec = root.exec();
    let source = fsl_analyze::protocol_analysis::recording::recording_predicate_source(
        compiled.checked(),
        &payload,
        "Flow::Main::Decide::yes",
        2,
        &mut source_exec,
    )
    .unwrap_or_else(|error| panic!("source recording predicate: {error:?}"));
    let package = fsl_analyze::protocol_analysis::recording::recording_predicate_package(
        &input,
        &payload,
        "Flow::Main::Decide::yes",
        2,
        &mut package_exec,
    )
    .unwrap_or_else(|error| panic!("package recording predicate: {error:?}"));
    assert!(matches!(source, Some(ExactValue::Boolean(true))));
    match (&package, &source) {
        (Some(ExactValue::Boolean(actual)), Some(ExactValue::Boolean(expected))) => {
            assert_eq!(actual, expected);
        }
        _ => panic!(
            "recording predicate must evaluate to Boolean on both routes: package={package:?}, source={source:?}"
        ),
    }
    let mut foreign = document.clone();
    foreign["protocol"] = json!("Foreign");
    foreign
        .as_object_mut()
        .expect("recording")
        .remove("identity");
    let foreign = serde_json::to_vec(&foreign).expect("foreign recording");
    assert!(
        fsl_analyze::protocol_analysis::recording::recording_predicate_source(
            compiled.checked(),
            &foreign,
            "Flow::Main::Decide::yes",
            2,
            &mut root.exec(),
        )
        .unwrap_or_else(|error| panic!("foreign source recording predicate: {error:?}"))
        .is_none()
    );
    assert!(
        fsl_analyze::protocol_analysis::recording::recording_predicate_package(
            &input,
            &foreign,
            "Flow::Main::Decide::yes",
            2,
            &mut root.exec(),
        )
        .unwrap_or_else(|error| panic!("foreign package recording predicate: {error:?}"))
        .is_none()
    );
}

/// The package run's whole result equals the source run's.
fn assert_equal(source: &Run, package: &Run) {
    assert_equal_with_context(source, package, "");
}

fn assert_equal_with_context(source: &Run, package: &Run, context: &str) {
    for member in ["items", "aggregate", "last_stage", "category", "registry"] {
        assert_eq!(
            package.document()[member],
            source.document()[member],
            "{member} ({context}): {}",
            package.document(),
        );
    }
    assert_eq!(
        package.exit,
        source.exit,
        "{context}: {}",
        package.document()
    );
}

/// FR-636-AC-3, FR-850-AC-2: a supplied trace of `Placed`, `Got` and `Ship`
/// replays `proved` from the package exactly as from the source.
#[trace("TC-2410", "FR-850-AC-2", "FR-941-AC-1")]
#[test]
fn a_finite_replay_of_a_recorded_trace_settles_as_the_source_route() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let mut trace = trace_document("replayed", &steps);
    trace["initial_state"] = json!(0);
    let (source, package) = both_routes(
        "package-finite-replay",
        json!([{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "replayed"}}]),
        &[("trace.json", trace)],
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_equal(&source, &package);
    // FR-941 "Outputs": a finite-replay item publishes its record, which names
    // the trace and the replayed step count; it carries no recording
    // obligation rows.
    let item = source.item(0);
    assert_eq!(item["record"]["steps"], json!(3), "{item}");
    assert_eq!(
        item["record"]["trace"],
        json!({"authority": "test", "identity": "replayed"}),
        "{item}"
    );
    assert!(item.get("obligations").is_none(), "{item}");
    assert!(item["record"].get("obligations").is_none(), "{item}");
}

#[trace("FR-941-AC-14", "FR-941-AC-15")]
#[test]
fn finite_replay_stops_at_each_producer_boundary_with_the_callers_cause() {
    use crate::analyze_cli_support::Fr290;
    use filament_exact::{Cancel, CancelCause};
    use fsl_engine_protocol::protocol_analysis::finite_replay::cancellation_probe::{
        observe,
        Event::{
            Admitted, PackageInstances, PackageReplay, Parsing, Read, SourceInstances, SourceReplay,
        },
    };

    let ws = Workspace::new("finite-replay-cancellation");
    let source = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "empty"}}]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&source).unwrap()).unwrap();
    ws.write(
        "trace.json",
        trace_document("empty", &[]).to_string().as_bytes(),
    );
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "trace.json"}));
    ws.write("analyze.json", request.to_string().as_bytes());
    let (members, _) = package_selection(&ws, &request["request"]);
    let package = ws.write(
        "analyze-package.json",
        json!({"format":"native-analyze/1", "request":members})
            .to_string()
            .as_bytes(),
    );
    for (path, instances, replay) in [
        (&source, SourceInstances, SourceReplay),
        (&package, PackageInstances, PackageReplay),
    ] {
        let control = analyze(path);
        assert_eq!(label(&control.item(0)), "proved", "{}", control.document());
        for (target, expected) in [
            (Read, vec![Read]),
            (instances, vec![Read, Parsing, instances]),
            (replay, vec![Read, Parsing, instances, Admitted, replay]),
        ] {
            for (cause, wire) in [
                (CancelCause::Requested, "requested"),
                (CancelCause::Deadline, "deadline"),
            ] {
                let caller = Cancel::new();
                let (result, events) = observe(target, &caller, cause, || {
                    fsl_command::command::analyze_with_providers(
                        path,
                        &mut Fr290,
                        Vec::new(),
                        &fsl_analyze::provider::ProviderOptions::default(),
                        &caller,
                    )
                });
                // The analyzer can also observe cancellation after work returns.
                // Prove the producer stopped before admitting the next model.
                assert_eq!(events, expected, "{target:?} {cause:?}");
                assert_eq!(caller.cause(), Some(cause));
                let run = Run::from_analyze_result(result);
                assert_eq!(run.exit, 22, "{}", run.document());
                let item = run.item(0);
                assert_eq!(label(&item), "incomplete", "{item}");
                assert_eq!(
                    item["record"]["cause"],
                    json!({"kind": "cancelled", "source": wire}),
                    "{item}"
                );
            }
        }
    }
}

#[trace("FR-941-AC-8", "FSpec-FR-520-AC-20", "FR-850-AC-2")]
#[test]
fn bare_finite_replay_dispositions_preserve_trace_settlement() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    for (name, prefix) in [
        ("empty", &steps[..0]),
        ("prefix", &steps[..1]),
        ("complete", &steps[..]),
    ] {
        let (source, package) = both_routes(
            &format!("bare-disposition-{name}"),
            json!([{"claim":"Flow", "kind":"finite-replay", "trace":{"authority":"test", "identity":name}}]),
            &[("trace.json", trace_document(name, prefix))],
        );
        assert_equal(&source, &package);
        let item = source.item(0);
        assert_eq!(label(&item), "proved", "{item}");
        assert_eq!(item["record"]["steps"], prefix.len(), "{item}");
        assert_eq!(
            item["disposition"],
            json!({
                "stage":"evaluate", "category":"success", "truth":true,
                "outcome":{"kind":"completed", "value":{"kind":"boolean", "value":true}},
                "basis":"closed-scope"
            }),
            "{item}"
        );
    }
    let mut malformed = trace_document("malformed", &steps);
    malformed["prefix"][0]
        .as_object_mut()
        .unwrap()
        .remove("send_record");
    for (name, trace, cause, fields) in [
        (
            "malformed",
            malformed,
            "missing-member",
            json!({"position":"0", "path":"/prefix/0/send_record"}),
        ),
        (
            "stale",
            trace_document("stale", &steps[1..2]),
            "invalid-value",
            json!({"position":"0"}),
        ),
    ] {
        let (source, package) = both_routes_with_protocol_expect(
            &format!("bare-disposition-{name}"),
            &order_protocol(true),
            json!([{"claim":"Flow", "kind":"finite-replay", "trace":{"authority":"test", "identity":name}}]),
            &[("trace.json", trace)],
            20,
        );
        assert_equal(&source, &package);
        let item = source.item(0);
        assert_eq!(label(&item), "declined", "{item}");
        assert_eq!(
            item["disposition"],
            json!({
                "stage":"admit", "category":"refusal", "basis":"unavailable",
                "refusal":{"code":"invalid_runtime_input", "cause":cause, "fields":fields}
            }),
            "{item}"
        );
        assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
    }
}

#[trace("FR-941-AC-8", "FSpec-FR-520-AC-20")]
#[test]
fn generic_undefined_finite_replay_disposition_round_trips() {
    let mut document = fsl_replay::spine::item_run_result_value(
        &fsl_replay::spine::ItemRunOutcome::Settled(false),
        &Default::default(),
        None,
    )
    .unwrap();
    fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&document).unwrap())
        .expect("the Boolean fixture reads before its outcome is changed");
    document["disposition"]["outcome"] = json!({"kind":"undefined", "reason":"division-by-zero"});
    let bytes = serde_json::to_vec(&document).unwrap();
    fsl_replay::spine::read_native_run_result(&bytes).expect("generic undefined violation reads");
    for (member, value) in [
        ("category", json!("success")),
        ("truth", json!(true)),
        (
            "refusal",
            json!({"code":"invalid_runtime_input", "cause":"invalid-value"}),
        ),
    ] {
        let mut changed = document.clone();
        changed["disposition"][member] = value;
        assert!(
            fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&changed).unwrap())
                .is_err(),
            "{member}: {changed}"
        );
    }
}

#[trace("FR-850-AC-2", "FR-941-AC-4")]
#[test]
fn a_required_formula_finite_replay_settles_as_the_source_route() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    for (name, clauses, result, temporal, exit) in [
        (
            "holds",
            vec![("R", "eventually holds(k.r1 = k.r1)")],
            "proved",
            "holds",
            0,
        ),
        (
            "violated",
            vec![("R", "always holds(k.r1 != k.r1)")],
            "refuted",
            "violated",
            10,
        ),
        (
            "pending",
            vec![("R", "always holds(k.r1 = k.r1)")],
            "inconclusive",
            "pending",
            0,
        ),
        (
            "ordered",
            vec![
                ("P", "always holds(k.r1 = k.r1)"),
                ("R", "always holds(k.r1 != k.r1)"),
            ],
            "refuted",
            "violated",
            10,
        ),
    ] {
        let protocol = crate::protocol_composition::order_requiring(&clauses);
        let mut trace = trace_document(name, &steps);
        trace["initial_state"] = json!(0);
        let (source, package) = both_routes_with_protocol_expect(
            &format!("required-finite-{name}"),
            &protocol,
            json!([{"claim": "Flow", "kind": "finite-replay", "trace": {"authority": "test", "identity": name}}]),
            &[("trace.json", trace)],
            exit,
        );
        assert_equal(&source, &package);
        let item = package.item(0);
        assert_eq!(label(&item), result, "{item}");
        assert_eq!(item["disposition"]["temporal"]["kind"], temporal, "{item}");
        if result == "refuted" {
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
        }
    }
}

#[test]
#[trace("FR-941-AC-4", "FR-941-AC-7", "FR-850-AC-17", "FSpec-FR-464-AC-29")]
fn finite_replay_reads_both_authored_claims_at_one_structural_node() {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_engine_protocol::protocol_analysis::finite_replay::package_selection_probe;

    let pending = "always holds(k.r1 = k.r1)";
    let refutes = "always holds(k.r1 != k.r1)";
    let protocol = crate::protocol_composition::order_requiring(&[
        ("Unselected", pending),
        ("Later", refutes),
        ("Earlier", refutes),
    ])
    .replace("requires temporal Unselected;\n", "")
    .replace(
        "requires temporal Later;\nrequires temporal Earlier;",
        "requires temporal Earlier;\nrequires temporal Earlier;\nrequires temporal Later;",
    );
    let checked = crate::litmus::package_called("analyze-unit", &protocol);
    let clauses = checked.checked().temporal_clauses();
    let same_node = clauses
        .iter()
        .filter(|node| ["Earlier", "Later"].contains(&node.clause().name()))
        .collect::<Vec<_>>();
    assert_eq!(same_node.len(), 2);
    assert_eq!(same_node[0].identity(), same_node[1].identity());
    assert_ne!(same_node[0].claim(), same_node[1].claim());
    let mut claim_keys = same_node
        .iter()
        .map(|node| OccurrenceKey::new(node.identity().clone(), node.claim().clone()))
        .collect::<Vec<_>>();
    claim_keys.sort_by_key(|key| key.origin().ordinal());
    let steps = crate::protocol_composition::order_steps_over(
        &checked,
        &[StepKind::Send, StepKind::Receive, StepKind::Finish],
    );
    let reversed = protocol.replace(
        "requires temporal Earlier;\nrequires temporal Earlier;\nrequires temporal Later;",
        "requires temporal Later;\nrequires temporal Earlier;\nrequires temporal Earlier;",
    );
    assert_ne!(protocol, reversed);
    let mut first = None;
    for (identity, text) in [
        ("shared-claim-forward", protocol),
        ("shared-claim-reverse", reversed),
    ] {
        let mut trace = trace_document(identity, &steps);
        trace["initial_state"] = json!(0);
        let ((source, package), selected) = package_selection_probe::observe(|| {
            both_routes_with_protocol_expect(
                identity,
                &text,
                json!([{"claim":"Flow","kind":"finite-replay","trace":{"authority":"test","identity":identity}}]),
                &[("trace.json", trace)],
                10,
            )
        });
        assert_equal(&source, &package);
        assert_eq!(package.exit, 10);
        let item = package.item(0);
        assert_eq!(label(&item), "refuted", "{item}");
        assert_eq!(
            item["disposition"]["temporal"]["kind"], "violated",
            "{item}"
        );
        assert_eq!(item["replay"]["reproduced"], true, "{item}");
        let evidence = (
            item["disposition"]["temporal"].clone(),
            item["counterexample"].clone(),
        );
        assert_eq!(first.get_or_insert_with(|| evidence.clone()), &evidence);
        assert_eq!(selected, [claim_keys.clone()], "{identity}");
    }
}

#[test]
#[trace("FSpec-FR-464-AC-30", "FR-941-AC-4")]
fn legacy_requirements_do_not_guess_a_finite_replay_claim() {
    let ws = Workspace::new("legacy-replay-requirements");
    let identity = "legacy-requirement";
    let protocol =
        crate::protocol_composition::order_requiring(&[("R", "always holds(k.r1 != k.r1)")]);
    let path = litmus_request(
        &ws,
        &protocol,
        json!({"items":[{
            "claim":"Flow","kind":"finite-replay","trace":{"authority":"test","identity":identity}
        }]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let mut trace = trace_document(
        identity,
        &order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]),
    );
    trace["initial_state"] = json!(0);
    ws.write("trace.json", &serde_json::to_vec(&trace).unwrap());
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file":"trace.json"}));
    ws.write("analyze.json", &serde_json::to_vec(&request).unwrap());
    let source = analyze(&path);
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(source.item(0)["replay"]["reproduced"], true);
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
    assert!(wire
        .as_object_mut()
        .unwrap()
        .remove("protocol_requirement_occurrences")
        .is_some());
    ws.write(
        &format!("{HANDOFF}/checked-package.json"),
        &serde_json::to_vec(&wire).unwrap(),
    );
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package = analyze(
        &ws.write(
            "analyze-package.json",
            &serde_json::to_vec(&json!({
                "format":"native-analyze/1", "request": members,
            }))
            .unwrap(),
        ),
    );
    assert_eq!(package.exit, 21, "{}", package.document());
    let item = package.item(0);
    assert_eq!(label(&item), "unsupported", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["fact"],
        "unavailable_protocol_requirement_provenance",
        "{item}"
    );
}

#[trace("FR-1051-AC-43", "FR-850-AC-2", "FR-941-AC-4")]
#[test]
fn finite_replay_keeps_the_selected_identity_and_its_native_denial_on_both_routes() {
    use crate::analyze_cli_support::analyze_under;
    use fsl_foundation::Setting;

    let ws = Workspace::new("finite-replay-owned-identity");
    let protocol =
        crate::protocol_composition::order_requiring(&[("R", "always holds(k.r1 != k.r1)")]);
    let path = litmus_request(
        &ws,
        &protocol,
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "owned-identity"}}]}),
    );
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let mut trace = trace_document("owned-identity", &steps);
    trace["initial_state"] = json!(0);
    ws.write("trace.json", trace.to_string().as_bytes());
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "trace.json"}));
    ws.write("analyze.json", request.to_string().as_bytes());
    let (members, _) = package_selection(&ws, &request["request"]);
    let bounds = [1_000_003, 0];
    let source: Vec<_> = bounds
        .iter()
        .map(|bound| analyze_under(&path, &[(Setting::IdentityInputBytes, *bound)]))
        .collect();
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package_path = ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    for (bound, source) in bounds.into_iter().zip(source) {
        let package = analyze_under(&package_path, &[(Setting::IdentityInputBytes, bound)]);
        assert_equal(&source, &package);
        for run in [&source, &package] {
            let item = run.item(0);
            if bound != 0 {
                assert_eq!(label(&item), "refuted", "{item}");
                assert_eq!(item["replay"]["reproduced"], true, "{item}");
            } else {
                assert_eq!(label(&item), "incomplete", "{item}");
                assert_eq!(
                    item["record"]["diagnostic"]["code"], "stage_limit_exceeded",
                    "{item}"
                );
                assert_eq!(item["record"]["cause"]["kind"], "limit-reached", "{item}");
                assert_eq!(item["record"]["cause"]["limit"], "input_bytes", "{item}");
                assert_eq!(item["record"]["cause"]["value"], 0, "{item}");
                assert!(
                    item.get("replay").is_none_or(Value::is_null),
                    "native denial precedes settlement replay: {item}"
                );
                assert_eq!(run.exit, 22, "{item}");
            }
        }
    }
}

#[trace("FR-850-AC-2", "FR-941-AC-5", "FR-941-AC-8", "FSpec-FR-520-AC-20")]
#[test]
fn an_undefined_protocol_finite_replay_refutes_as_the_source_route() {
    use crate::protocol_composition::{
        kernel_replay_items, order_steps_over, undefined_receive_unit,
    };
    let protocol = undefined_receive_unit();
    let checked = crate::litmus::package_kernel(&protocol);
    let sent = order_steps_over(&checked, &[StepKind::Send]);
    for (name, trace, expected) in [
        ("undefined", trace_document("undefined", &sent), "refuted"),
        (
            "undefined-before-stale",
            {
                let mut steps = sent.clone();
                let mut stale = sent[0].clone();
                stale["post_state"]["key"] = json!("AAAA");
                steps.push(stale);
                trace_document("undefined-before-stale", &steps)
            },
            "refuted",
        ),
        (
            "stale-first",
            {
                let mut steps = sent.clone();
                steps[0]["post_state"]["key"] = json!("AAAA");
                trace_document("stale-first", &steps)
            },
            "declined",
        ),
    ] {
        let source = kernel_replay_items(&protocol, name, &trace);
        assert_eq!(label(&source[0]), expected, "{}", source[0]);
        let package = kernel_package_replay(&protocol, name, &trace);
        let item = package.item(0);
        assert_eq!(label(&item), expected, "{item}");
        assert_eq!(source[0], item, "source/package undefined replay parity");
        if expected == "refuted" {
            assert_eq!(
                item["record"]["cause"]["kind"], "undefined-evaluation",
                "{item}"
            );
            assert_eq!(item["record"]["cause"]["where"]["position"], 1, "{item}");
            assert_eq!(
                item["counterexample"]["kind"]["cause"], "division-by-zero",
                "{item}"
            );
            assert_eq!(
                item["counterexample"]["prefix"].as_array().unwrap().len(),
                1,
                "{item}"
            );
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
            assert_eq!(
                item["disposition"],
                json!({
                    "stage":"evaluate", "category":"violation", "truth":false,
                    "outcome":{"kind":"undefined", "reason":"division-by-zero"},
                    "basis":"decisive-counterexample"
                }),
                "{item}"
            );
        } else {
            assert_eq!(
                item["record"]["diagnostic"]["detail"]["position"], 0,
                "{item}"
            );
        }
    }
}

/// Compile a Kernel-checked protocol through the public handoff writer,
/// remove every authored source, then enter the package reader and engine.
fn kernel_package_replay(protocol: &str, identity: &str, trace: &Value) -> Run {
    let ws = Workspace::new("kernel-package-finite-replay");
    let path = litmus_request(
        &ws,
        protocol,
        json!({"items": [{"claim": "Flow", "kind": "finite-replay", "trace": {"authority": "test", "identity": identity}}]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    ws.write("trace.json", trace.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "trace.json"}));
    let (members, _) = crate::analyze_cli_support::package_selection_named_with_mode(
        &ws,
        &request["request"],
        "package",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    std::fs::remove_file(ws.path("program.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    analyze(
        &ws.write(
            "package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

#[trace("TC-2965", "TC-2410", "FR-941-AC-7", "FR-850-AC-17")]
#[test]
fn two_refuting_requirements_select_the_same_canonical_evidence_in_either_source_order() {
    use crate::protocol_composition::{kernel_replay_items, order_requiring, order_steps_over};
    use fsl_package::wire_id::structural_id;
    let mut witnessed_orders = [false; 2];
    for (fails_formula, undefined_formula) in [
        (
            "always holds(k.r1 != k.r1)",
            "not eventually holds(q(k.r1 - k.r1) >= 0)",
        ),
        (
            "not eventually holds(k.r1 = k.r1)",
            "always holds(q(k.r1 - k.r1) >= 0)",
        ),
    ] {
        let (fails, undefined) = ("Fails", "Undefined");
        let declarations = format!(
            "function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{}",
            order_requiring(&[(fails, fails_formula), (undefined, undefined_formula)])
        );
        let checked = crate::litmus::package_kernel(&declarations);
        let clauses = checked.checked().temporal_clauses();
        let fail_key = clauses
            .iter()
            .find(|node| node.clause().name() == fails)
            .unwrap()
            .identity();
        let undefined_key = clauses
            .iter()
            .find(|node| node.clause().name() == undefined)
            .unwrap()
            .identity();
        let fail_first = structural_id(&fail_key) < structural_id(&undefined_key);
        assert_ne!(fail_key, undefined_key);
        witnessed_orders[usize::from(fail_first)] = true;
        let trace = trace_document(
            "canonical",
            &order_steps_over(
                &checked,
                &[StepKind::Send, StepKind::Receive, StepKind::Finish],
            ),
        );
        let reversed = declarations.replacen(
            &format!("requires temporal {fails};\nrequires temporal {undefined};"),
            &format!("requires temporal {undefined};\nrequires temporal {fails};"),
            1,
        );
        assert_ne!(declarations, reversed, "only the requirements are reversed");
        let mut first = None;
        for protocol in [&declarations, &reversed] {
            let source = kernel_replay_items(protocol, "canonical", &trace);
            let package = kernel_package_replay(protocol, "canonical", &trace);
            let item = package.item(0);
            assert_eq!(source[0], item, "canonical source/package parity");
            assert_eq!(label(&item), "refuted", "{item}");
            assert_eq!(
                item["disposition"]["temporal"]["kind"],
                if fail_first { "violated" } else { "undefined" },
                "{item}"
            );
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
            if fail_first {
                assert_eq!(item["counterexample"]["kind"], "formula", "{item}");
            } else {
                assert_eq!(
                    item["counterexample"]["kind"]["cause"], "division-by-zero",
                    "{item}"
                );
            }
            let selected = (
                item["disposition"]["temporal"].clone(),
                item["counterexample"].clone(),
                item["record"]["cause"].clone(),
            );
            match &first {
                Some(first) => {
                    assert_eq!(first, &selected, "authored order must not select evidence")
                }
                None => first = Some(selected),
            }
        }
    }
    assert_eq!(
        witnessed_orders,
        [true, true],
        "fixture covers both resolved-key orders"
    );
}

#[trace("FR-620-AC-17", "FR-850-AC-2")]
#[test]
fn finite_protocol_replay_requires_the_callers_invocation_before_execution() {
    let ws = Workspace::new("finite-replay-invocation");
    let path = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay", "trace": {"authority": "test", "identity": "empty"}}]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    ws.write(
        "trace.json",
        trace_document("empty", &[]).to_string().as_bytes(),
    );
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "trace.json"}));
    request["request"]["source_observation"] =
        json!({"authority": "caller", "identity": "pre-call"});
    let (mut selected, _) = package_selection(&ws, &request["request"]);
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("invocation");
    selected.as_object_mut().unwrap().remove("invocation");
    for (name, request) in [
        ("missing-source.json", request["request"].clone()),
        ("missing-package.json", selected),
    ] {
        let run = analyze(
            &ws.write(
                name,
                json!({"format": "native-analyze/1", "request": request})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(run.exit, 20, "{}", run.document());
        assert_eq!(
            run.document()["diagnostics"][0]["code"],
            "invalid-request",
            "{}",
            run.document()
        );
        assert!(
            run.document()["diagnostics"][0]["message"]
                .as_str()
                .is_some_and(|message| message.contains("invocation")),
            "{}",
            run.document()
        );
        assert_eq!(run.document()["items"], json!([]), "{}", run.document());
    }
}

#[trace("FR-620-AC-22", "FR-850-AC-2")]
#[test]
fn finite_protocol_replay_requires_the_callers_source_observation_before_execution() {
    let ws = Workspace::new("finite-replay-source-observation");
    let path = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay", "trace": {"authority": "test", "identity": "empty"}}]}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    ws.write(
        "trace.json",
        trace_document("empty", &[]).to_string().as_bytes(),
    );
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "trace.json"}));
    let (mut selected, _) = package_selection(&ws, &request["request"]);
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("source_observation");
    selected
        .as_object_mut()
        .unwrap()
        .remove("source_observation");
    for (name, request) in [
        (
            "missing-source-observation-source.json",
            request["request"].clone(),
        ),
        ("missing-source-observation-package.json", selected),
    ] {
        let run = analyze(
            &ws.write(
                name,
                json!({"format": "native-analyze/1", "request": request})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(run.exit, 20, "{}", run.document());
        assert!(
            run.document()["diagnostics"][0]["message"]
                .as_str()
                .is_some_and(|message| message.contains("source observation")),
            "{}",
            run.document()
        );
        assert_eq!(run.document()["items"], json!([]), "{}", run.document());
    }
}

#[trace("FR-850-AC-2", "FR-941-AC-4")]
#[test]
fn a_package_finite_replay_preserves_an_undefined_required_atom() {
    use crate::protocol_composition::{kernel_replay_items, order_requiring, order_steps_over};
    let protocol = format!(
        "function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{}",
        order_requiring(&[("R", "always holds(q(k.r1 - k.r1) >= 0)")])
    );
    let checked = crate::litmus::package_kernel(&protocol);
    let trace = trace_document(
        "undefined-atom",
        &order_steps_over(
            &checked,
            &[StepKind::Send, StepKind::Receive, StepKind::Finish],
        ),
    );
    let source = kernel_replay_items(&protocol, "undefined-atom", &trace);
    assert_eq!(label(&source[0]), "refuted", "{}", source[0]);
    let package = kernel_package_replay(&protocol, "undefined-atom", &trace);
    let item = package.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(source[0], item, "source/package required-atom parity");
    assert_eq!(
        item["disposition"]["temporal"]["kind"], "undefined",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["kind"]["cause"], "division-by-zero",
        "{item}"
    );
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FR-205-AC-1: source and checked-package finite replay derive whole-model
/// role bindings instead of sending them as caller bindings.
#[trace("FR-205-AC-1")]
#[test]
fn a_whole_model_role_finite_replay_settles_as_the_source_route() {
    let protocol = order_protocol(true)
        .replace("role Buyer on M::Cell;", "role Buyer on M;")
        .replace("role Seller on M::Cell;", "role Seller on M;");
    let package = crate::litmus::package_called("analyze-unit", &protocol);
    let steps = order_steps_with_roles(
        &package,
        &[],
        &[StepKind::Send, StepKind::Receive, StepKind::Finish],
    );
    let mut trace = trace_document("whole-model-replay", &steps);
    trace["initial_state"] = json!(0);
    let (source, package) = both_routes_with_protocol(
        "package-whole-model-finite-replay",
        &protocol,
        json!([{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "whole-model-replay"}}]),
        &[("trace.json", trace)],
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_equal(&source, &package);
}

/// FR-895, FR-896, FR-850-AC-2: a supplied non-empty recording is checked in
/// replay mode against its closure premises, and the package settles it
/// exactly as the source does.
#[trace(
    "TC-2410",
    "FR-850-AC-2",
    "FR-990-AC-12",
    "FR-990-AC-14",
    "FR-990-AC-19",
    "FSpec-FR-059-AC-7",
    "FR-895-AC-56"
)]
#[test]
fn a_conformance_recording_settles_as_the_source_route() {
    let protocol = recording_order_protocol();
    let checked = crate::litmus::package_called("analyze-unit", &protocol);
    let mut recording = recording_document("Flow");
    let lifecycle = order_recording_lifecycle(&mut recording, &checked, "Flow");
    recording["lifecycle"] = lifecycle;
    let (source, package) = both_routes_with_protocol(
        "package-conformance-recording",
        &protocol,
        json!([{"claim": "Flow", "kind": "global-conformance",
            "recording": {"authority": "test", "identity": "recording"},
            "execution_instance": workflow_key(),
            "temporal": {"subject": bound_protocol_subject("core")}}]),
        &[("recording.json", recording)],
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(source.item(0)["global"]["complete"], true);
    assert_equal(&source, &package);
    // FR-990-AC-12: both the communication and the Message-edge `causal-order`
    // rows of Placed -> Got remain, with their witnesses, and the package
    // publishes the same rows as the source. Rows are matched by identity, not
    // by their position in the published array.
    let causal = |run: &Run| {
        let item = run.item(0);
        let mut rows: Vec<_> = item["obligations"]
            .as_array()
            .expect("recording obligations")
            .iter()
            .filter(|row| row["obligation"]["kind"] == "causal-order")
            .filter(|row| row["obligation"]["node"] == "Flow::Main::Placed -> Flow::Main::Got")
            .cloned()
            .collect();
        rows.sort_by_key(ToString::to_string);
        rows
    };
    let from_source = causal(&source);
    assert_eq!(from_source.len(), 2, "{}", source.document());
    assert!(
        from_source.iter().all(|row| !row["witness"].is_null()),
        "{from_source:?}"
    );
    assert_eq!(causal(&package), from_source);
}

#[test]
#[trace("FR-895-AC-67", "FR-850-AC-2", "FSpec-FR-464-AC-29")]
fn authored_shared_node_requirements_publish_equal_closed_and_open_recordings() {
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_engine_protocol::protocol_analysis::recording_input::form_probe;
    use fsl_eval::simulation::model::PendingClauseForm;
    use fsl_package::BareClauseFormRefusal;

    let profile = "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n";
    let temporal = |name| {
        format!(
            "temporal {name} using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) {{ always[0,0] holds(a.ok) }}\n"
        )
    };
    let protocol = format!(
        "{}{}{}",
        temporal("Never"),
        temporal("Twin"),
        recording_order_protocol().replace(
            "run sequence Main {",
            "requires temporal Never;\nrequires temporal Twin;\nrun sequence Main {",
        ),
    );
    let checked = crate::litmus::package_called_with_profiles("analyze-unit", profile, &protocol);
    let clauses = checked.checked().temporal_clauses();
    assert_eq!(clauses.len(), 2);
    assert_eq!(clauses[0].identity(), clauses[1].identity());
    assert_ne!(clauses[0].claim(), clauses[1].claim());
    let mut recording = recording_document("Flow");
    recording["lifecycle"] = order_recording_lifecycle(&mut recording, &checked, "Flow");
    let mut item = recording_item();
    item["assessed_root"] = selected_recording_root(
        &crate::litmus::unit_text(&recording_order_protocol()),
        "Flow",
    );
    let program = crate::litmus::unit_text_with(profile, &protocol);
    let model = crate::litmus::resulting_document();
    let snapshots = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .collect::<Vec<_>>();
    for (closure, exit, verdict) in [("closed", 0, "satisfied"), ("open", 22, "pending")] {
        let mut recording = recording.clone();
        if closure == "open" {
            recording["closure"] = json!({"state":"open","premises":[]});
        }
        let ws = Workspace::new(&format!("exact-requirement-recording-{closure}"));
        let path = request_over(
            &ws,
            &program,
            &model,
            &snapshots,
            json!({
                "items": [item],
                "clocks": {"events": {"kind": "event_position", "sequence_authority": "events"}},
            }),
        );
        let (source, package) =
            both_routes_from_request(&ws, &path, &[("recording.json", recording)], exit);
        assert_equal(&source, &package);
        let item = package.item(0);
        let rows = item["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| row["obligation"]["kind"] == "requirement")
            .map(|row| {
                (
                    row["obligation"]["node"].as_str().unwrap(),
                    row["verdict"].as_str().unwrap(),
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(
            rows,
            [("temporal:0", verdict), ("temporal:1", verdict)],
            "{item}"
        );
        if closure == "closed" {
            let requested = usize::MAX;
            let source = Vec::<u8>::new().try_reserve_exact(requested).unwrap_err();
            let failure = PendingClauseForm::Use(BareClauseFormRefusal::NativeAllocation {
                requested,
                source,
            });
            let (refused, read) =
                form_probe::refuse_next(failure, || analyze(&ws.path("analyze-package.json")));
            let first = clauses
                .iter()
                .find(|clause| clause.clause().name() == "Never")
                .expect("first authored requirement");
            assert_eq!(
                read,
                Some(OccurrenceKey::new(
                    first.identity().clone(),
                    first.claim().clone()
                ))
            );
            assert_eq!(refused.exit, 22, "{}", refused.document());
            let item = refused.item(0);
            assert_eq!(label(&item), "incomplete", "{item}");
            let diagnostic = &item["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], "resource_exhausted", "{item}");
            assert_eq!(diagnostic["cause"], "allocation-failed", "{item}");
            assert_eq!(
                diagnostic["detail"]["requested"],
                requested.to_string(),
                "{item}"
            );
        }
    }
}

/// FR-205-AC-1: source and checked-package global conformance derive
/// whole-model role bindings instead of sending them as caller bindings.
#[trace("FR-205-AC-1")]
#[test]
fn whole_model_roles_in_global_conformance_settle_as_the_source_route() {
    let protocol = order_protocol(true)
        .replace("role Buyer on M::Cell;", "role Buyer on M;")
        .replace("role Seller on M::Cell;", "role Seller on M;");
    let (source, package) = both_routes_with_protocol(
        "package-whole-model-global-conformance",
        &protocol,
        json!([{"claim": "Flow", "kind": "global-conformance"}]),
        &[],
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_equal(&source, &package);
}

/// TC-2410: seeded source models settle alike after the source route and the
/// checked-package route.
#[trace("TC-2410")]
#[test]
fn generated_source_and_package_routes_agree() {
    const SEED: u64 = 0x5145_4C2D_3334_3534;
    let snapshots = keyed_core_snapshots("0");
    let items = json!([{"claim": "Flow", "kind": "global-conformance"}]);
    for index in 0..8_u64 {
        let predicate = format!("generated_{index}");
        let argument = if (SEED ^ index.wrapping_mul(0x9E37_79B9)) & 1 == 0 {
            "true"
        } else {
            "false"
        };
        let protocol = format!(
            "function {predicate} using v(x: Boolean): Boolean pure {{ x }}\n{}",
            order_protocol(true).replace(
                "send Placed via Order as (placed: Ack) { true }",
                &format!("send Placed via Order as (placed: Ack) {{ {predicate}({argument}) }}"),
            )
        );
        let (source, package) = both_routes_for_unit_with_snapshots(
            &format!("generated-source-package-{SEED}-{index}"),
            &protocol,
            items.clone(),
            &snapshots,
            None,
        );
        assert_equal_with_context(
            &source,
            &package,
            &format!("seed={SEED}, index={index}, source:\n{protocol}"),
        );
    }
}

/// FR-125-AC-13 and FR-990: the source and checked-package conformance routes
/// both report the hand-computed NoInstance cause for an empty admitted set.
#[trace("TC-2410", "FR-125-AC-13", "FR-990-AC-11")]
#[test]
fn empty_protocol_over_settles_no_instance_in_both_routes() {
    let snapshots: Vec<Vec<u8>> = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .collect();
    let mut initial: Value =
        serde_json::from_slice(snapshots.first().expect("one initial snapshot"))
            .expect("snapshot JSON");
    initial["identity"]["identity"] = json!("s0");
    initial["populations"][2]["objects"] = json!([]);
    let mut universe = initial.clone();
    universe["identity"]["identity"] = json!("u0");
    universe["populations"][2]["objects"] = json!([
        {"key": "q", "type": "ix://test/litmus/Core", "fields": {
            "r1": {"integer": "3"}, "r2": {"integer": "3"},
            "r3": {"integer": "3"}, "r4": {"integer": "3"}
        }}
    ]);
    let snapshots = [
        serde_json::to_vec(&initial).expect("initial snapshot JSON"),
        serde_json::to_vec(&universe).expect("universe snapshot JSON"),
    ];
    let (source, package) = both_routes_with_snapshots(
        "package-no-instance",
        json!([{"claim": "Flow", "kind": "global-conformance"}]),
        &snapshots,
        json!({
            "initial_states": [{"authority": "test", "identity": "s0"}],
            "universes": [{"authority": "test", "identity": "u0"}]
        }),
    );
    // FR-990-AC-11: `inconclusive` / `no-instance` is exit 22.
    assert_eq!(source.exit, 22, "{}", source.document());
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(
            item["record"]["result"].as_str(),
            Some("inconclusive"),
            "{}",
            run.document()
        );
        assert_eq!(item["record"]["cause"]["kind"], "no-instance", "{item}");
        for member in [
            "obligations",
            "closure",
            "global",
            "projections",
            "counterexample",
        ] {
            assert!(item[member].is_null(), "NoInstance omits {member}: {item}");
        }
    }
    assert_equal(&source, &package);

    let (source, package) = both_routes(
        "package-admitted-control",
        json!([{"claim": "Flow", "kind": "global-conformance"}]),
        &[],
    );
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(label(&package.item(0)), "proved", "{}", package.document());
    assert_equal(&source, &package);
}

fn bound_protocol_subject(key: &str) -> Value {
    bound_protocol_subject_for("Flow", key)
}

fn bound_protocol_subject_for(protocol: &str, key: &str) -> Value {
    let model = json!({"type": "model-binding", "selection": "test/litmus"});
    json!({"protocol": {"protocol": protocol,
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": key}},
        "roles": {"Buyer": model, "Seller": model}}})
}

/// FR-896-AC-7/8: the unbound claim checks every admitted key, and a bound
/// claim checks the selected key. p satisfies `Ready`; q does not.
#[trace("TC-2410", "FR-896-AC-7", "FR-896-AC-8", "FR-850-AC-2")]
#[test]
fn source_and_package_global_conformance_check_the_expected_instances() {
    // FR-896-AC-7: the constraint of `send Placed` is `{ k.r1 = 0 }`.
    let protocol = order_protocol(true).replace(
        "send Placed via Order as (placed: Ack) { true }",
        "send Placed via Order as (placed: Ack) { k.r1 = 0 }",
    );
    let snapshots = keyed_core_snapshots("1");
    let items = json!([{"claim": "Flow", "kind": "global-conformance"}]);
    let (source, package) = both_routes_for_unit_with_snapshots(
        "package-every-key",
        &protocol,
        items.clone(),
        &snapshots,
        None,
    );
    // FR-896-AC-7: `refuted` is exit 10.
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(label(&source.item(0)), "refuted", "q violates Ready");
    assert_eq!(label(&package.item(0)), "refuted", "q violates Ready");
    assert_equal(&source, &package);

    for (key, expected) in [("p", "proved"), ("q", "refuted")] {
        let (source, package) = both_routes_for_unit_with_snapshots(
            &format!("package-bound-{key}"),
            &protocol,
            items.clone(),
            &snapshots,
            Some(bound_protocol_subject(key)),
        );
        // FR-896-AC-8: `proved` is exit 0, `refuted` exit 10.
        assert_eq!(source.exit, if expected == "proved" { 0 } else { 10 });
        assert_eq!(label(&source.item(0)), expected, "bound to {key}");
        assert_eq!(label(&package.item(0)), expected, "bound to {key}");
        assert_equal(&source, &package);
    }
}

/// FR-125-AC-13: an empty initial list settles NoInitialState on both routes.
#[trace("TC-2410", "FR-125-AC-13", "FR-850-AC-2")]
#[test]
fn no_initial_protocol_over_settles_on_source_and_package_routes() {
    // FR-125-AC-13: "A subject in which an overlapping population has no
    // universe returns `RequiresBound` naming it, also when its `initial`
    // list is empty. A subject with an empty `initial` list and bounded
    // universes reports `NoInitialState`" (FR-125-AC-23: "With a universe
    // removed and an empty `initial` list it returns `NotSimulated(RequiresBound)`").
    // So `universes: []` is RequiresBound; the universe `u0` bounds it.
    let mut universe: Value = serde_json::from_slice(
        crate::litmus::Documents::new()
            .snapshots
            .into_values()
            .next()
            .as_ref()
            .expect("one snapshot"),
    )
    .expect("snapshot JSON");
    universe["identity"]["identity"] = json!("u0");
    let snapshots = [serde_json::to_vec(&universe).expect("universe snapshot JSON")];
    let (source, package) = both_routes_with_snapshots(
        "package-no-initial",
        json!([{"claim": "Flow", "kind": "global-conformance"}]),
        &snapshots,
        json!({"initial_states": [], "universes": [{"authority": "test", "identity": "u0"}]}),
    );
    // FR-125-AC-13: `inconclusive` is exit 22.
    assert_eq!(source.exit, 22, "{}", source.document());
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(
            item["record"]["result"],
            "inconclusive",
            "{}",
            run.document()
        );
        assert_eq!(
            item["record"]["cause"]["kind"], "no-initial-state",
            "{item}"
        );
    }
    assert_equal(&source, &package);
}

/// FR-896 scalar `over` ranges over Boolean values, including on the package route.
#[trace("TC-2410", "FR-882-AC-3", "FR-850-AC-2")]
#[test]
fn scalar_protocol_over_is_checked_on_source_and_package_routes() {
    let protocol = order_protocol(true).replace("over (k: M::Core)", "over (n: Boolean)");
    // FR-125-AC-13: an empty `initial` list reports `NoInitialState` for any
    // claim, so the scalar run is given the litmus initial state.
    let snapshots: Vec<Vec<u8>> = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .collect();
    let (source, package) = both_routes_for_unit_with_snapshots(
        "package-scalar-over",
        &protocol,
        json!([{"claim": "Flow", "kind": "global-conformance"}]),
        &snapshots,
        None,
    );
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(label(&source.item(0)), "proved", "{}", source.document());
    assert_eq!(label(&package.item(0)), "proved", "{}", package.document());
    assert_equal(&source, &package);
}

/// FR-896-AC-9 on both routes: the first item inherits a `subject.protocol`
/// that binds `Other` and is declined, the second binds `Flow` to `p` and
/// settles proved.
#[trace("TC-2410", "FR-896-AC-9", "FR-850-AC-2")]
#[test]
fn a_binding_to_another_protocol_is_declined_on_source_and_package_routes() {
    let flow = order_protocol(true).replace(
        "send Placed via Order as (placed: Ack) { true }",
        "send Placed via Order as (placed: Ack) { k.r1 = 0 }",
    );
    let (_, other) = flow.split_once("protocol Flow").expect("Flow declaration");
    let unit = format!("{flow}\nprotocol Other{other}");
    let mut subject = bound_protocol_subject("p");
    subject["protocol"]["protocol"] = json!("Other");
    let (source, package) = both_routes_for_unit_with_snapshots(
        "package-other-protocol",
        &unit,
        json!([
            {"claim": "Flow", "kind": "global-conformance"},
            {"claim": "Flow", "kind": "global-conformance",
                "temporal": {"subject": bound_protocol_subject("p")}}
        ]),
        &keyed_core_snapshots("1"),
        Some(subject),
    );
    for run in [&source, &package] {
        crate::protocol_conformance::assert_other_protocol_declined(&run.item(0));
        assert_eq!(label(&run.item(1)), "proved", "{}", run.document());
    }
    assert_equal(&source, &package);
}

/// FR-896-AC-10 on both routes: a protocol deadlock item, as the plain
/// deadlock-freedom kind and as `global-conformance`, declines without a
/// `subject.protocol`.
#[trace("TC-2410", "FR-896-AC-10", "FR-850-AC-2")]
#[test]
fn a_deadlock_item_without_subject_protocol_is_declined_on_both_routes() {
    for (name, item) in crate::protocol_conformance::deadlock_items() {
        let (source, package) = both_routes_for_unit_with_snapshots(
            &format!("package-deadlock-{name}"),
            &order_protocol(true),
            json!([item]),
            &[],
            None,
        );
        for run in [&source, &package] {
            crate::protocol_conformance::assert_deadlock_declined(name, &run.item(0));
        }
        assert_equal(&source, &package);
    }
}

/// FR-896-AC-7 and FR-101: the max-state budget is shared by all object keys.
/// One run explores 5 product states: 9 fits one run, not two (FR-101-AC-15).
#[trace("TC-2410", "FR-896-AC-7", "FR-101-AC-15", "FR-850-AC-2")]
#[test]
fn global_conformance_shares_limits_across_object_keys() {
    let snapshots = keyed_core_snapshots("0");
    let mut one_key = snapshots.clone();
    for bytes in &mut one_key {
        let mut snapshot: Value = serde_json::from_slice(bytes).expect("snapshot JSON");
        for population in snapshot["populations"]
            .as_array_mut()
            .expect("snapshot populations")
        {
            if population["population"].to_string().contains("cores") {
                population["objects"]
                    .as_array_mut()
                    .expect("core objects")
                    .truncate(1);
            }
        }
        *bytes = serde_json::to_vec(&snapshot).expect("snapshot JSON");
    }
    let item = json!([{"claim": "Flow", "kind": "global-conformance",
        "temporal": {"limits": {"max_states": 9}}}]);
    let (source_one, package_one) = both_routes_for_unit_with_snapshots(
        "package-one-key-budget",
        &order_protocol(true),
        item.clone(),
        &one_key,
        None,
    );
    assert_eq!(
        label(&source_one.item(0)),
        "proved",
        "{}",
        source_one.document()
    );
    assert_eq!(
        label(&package_one.item(0)),
        "proved",
        "{}",
        package_one.document()
    );
    assert_eq!(source_one.exit, 0, "{}", source_one.document());
    assert_equal(&source_one, &package_one);

    let (source_two, package_two) = both_routes_for_unit_with_snapshots(
        "package-two-key-budget",
        &order_protocol(true),
        item,
        &snapshots,
        None,
    );
    assert_eq!(
        label(&source_two.item(0)),
        "incomplete",
        "{}",
        source_two.document()
    );
    assert_eq!(
        label(&package_two.item(0)),
        "incomplete",
        "{}",
        package_two.document()
    );
    // FR-101-AC-15: a budget run out is `incomplete`, exit 22.
    assert_eq!(source_two.exit, 22, "{}", source_two.document());
    // FR-126: the reached limit names the value the item configured (9), not
    // the share of it the second key had left.
    for run in [&source_two, &package_two] {
        let cause = &run.item(0)["record"]["cause"];
        assert_eq!(cause["kind"], "limit-reached", "{}", run.document());
        assert_eq!(cause["limit"], "max_states", "{}", run.document());
        assert_eq!(cause["value"], 9, "{}", run.document());
    }
    assert_equal(&source_two, &package_two);
}

/// FR-896-AC-4: a role backed by an unselected model declines the item on
/// both routes before conformance exploration.
#[trace("TC-2532", "FR-896-AC-4", "FR-850-AC-2")]
#[test]
fn missing_protocol_role_declines_on_source_and_package_routes() {
    let ws = Workspace::new("package-missing-role");
    let protocol = order_protocol(true).replace(
        "role Seller on M::Cell;",
        "role Seller on M::Cell;\nrole Courier on N::Core;",
    );
    let request_path = litmus_request(
        &ws,
        &protocol,
        json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
    );
    let source_unit = crate::litmus::unit_text(&protocol).replace(
        "model M = \"test/litmus\";",
        "model M = \"test/litmus\";\nmodel N = \"test/second\";",
    );
    ws.write("program.fsl", source_unit.as_bytes());
    let second_model = String::from_utf8(crate::litmus::document())
        .expect("litmus model is UTF-8")
        .replace("test/litmus", "test/second");
    ws.write("second-model.json", second_model.as_bytes());
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&request_path).expect("request"))
            .expect("request JSON");
    request["request"]["models"]
        .as_array_mut()
        .expect("model selections")
        .push(json!({
            "format": "semantic-ir/2.0.0",
            "source": {"file": "second-model.json", "authority": "test",
                "identity": "second-model", "document": "Second", "formal_revision": 1}
        }));
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(&request_path);
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("authored unit is removed");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("handoff sources are removed");
    let package = analyze(
        &ws.write(
            "analyze-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    // FR-896-AC-4: `declined` is exit 20.
    assert_eq!(source.exit, 20, "{}", source.document());
    for run in [&source, &package] {
        let item = run.item(0);
        assert_eq!(item["record"]["result"], "declined", "{}", run.document());
        assert_eq!(
            item["record"]["diagnostic"]["code"], "missing_declaration",
            "{item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "missing-name",
            "{item}"
        );
    }
    assert_equal(&source, &package);
}

fn recording_document(protocol: &str) -> Value {
    let mut document = json!({
        "format": "filament.protocol-recording/1",
        "protocol": protocol,
        "observations": [
            {"kind": "send", "node": format!("{protocol}::Main::Placed"), "role": "Buyer",
             "instance": "w-1", "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}},
            {"kind": "receive", "node": format!("{protocol}::Main::Got"), "role": "Seller",
             "instance": "w-1", "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"ok": true}},
            {"kind": "case", "node": format!("{protocol}::Main::Decide::yes"), "role": "Seller",
             "instance": "w-1", "keys": {}},
            {"kind": "finish", "node": format!("{protocol}::Done"), "role": "Seller",
             "instance": "w-1", "keys": {}, "record": true}
        ],
        "local_order": {"Seller": [1, 2, 3], "Buyer": [0]},
        "correlations": [{"send": 0, "receive": 1}],
        "identity": {"authority": "test", "identity": "recording"},
        "closure": {"state": "closed", "premises": [
            {"kind": "execution", "node": format!("{protocol}::Done")},
            {"kind": "branch", "node": format!("{protocol}::Main::Decide::no")},
            {"kind": "branch", "node": format!("{protocol}::Main::Decide::yes")}
        ]}
    });
    document["execution_instance"] = workflow_key();
    for observation in document["observations"].as_array_mut().unwrap() {
        observation["instance"] = workflow_key();
    }
    document
}

/// The order protocol used by recording routes, matching `both_routes` exactly.
fn recording_order_protocol() -> String {
    format!(
        "function observed using v(x: Boolean): Boolean pure {{ x }}\n{}",
        order_protocol(true)
            .replace("when { not got.ok }", "when { not observed(got.ok) }")
            .replace("when { got.ok }", "when { observed(got.ok) }")
    )
}

fn order_recording_lifecycle(
    recording: &mut Value,
    package: &fsl_package::CheckedPackage,
    protocol: &str,
) -> Value {
    let finish_record = recording["observations"][3]["record"]
        .as_bool()
        .expect("the finish observation carries its typed Boolean binder");
    let prefix = order_steps_for_protocol_with_roles_selecting(
        package,
        protocol,
        &["Buyer", "Seller"],
        &[StepKind::Send, StepKind::Receive, StepKind::Finish],
        |transition: &ProtocolTransition| {
            if transition.kind() == StepKind::Finish {
                return matches!(
                    transition.binder_record(),
                    Some(filament_exact::Value::Boolean(value)) if *value == finish_record
                );
            }
            if transition.kind() != StepKind::Send {
                return true;
            }
            transition
                .send_record()
                .and_then(fsl_replay::shared_wire::protocol_send_record_wire)
                .and_then(|record| record.pointer("/payload/fields/0/value/value").cloned())
                == Some(json!(true))
        },
    );
    json!({
        "initial_state": 0,
        "prefix": prefix,
        "bindings": [
            {"observation": 0, "transition": 0},
            {"observation": 1, "transition": 1},
            {"observation": 3, "transition": 2}
        ],
        "horizon": {"observations": 4, "checkpoint": 3}
    })
}

/// Admission: an admitted recording of another declared protocol
/// cannot settle the selected claim, even when its own closed execution holds.
#[trace("FR-850-AC-2", "FR-940-AC-6", "FR-990-AC-19")]
#[test]
fn a_recording_of_another_declared_protocol_refuses_on_both_routes() {
    let flow = order_protocol(true);
    let (_, other) = flow.split_once("protocol Flow").expect("Flow declaration");
    let body = format!("{flow}\nprotocol Other{other}");
    let ws = Workspace::new("package-other-declared-recording");
    let path = litmus_request(
        &ws,
        &body,
        json!({"items": [{"claim": "Other", "kind": "global-conformance",
            "recording": {"authority": "test", "identity": "recording"},
            "execution_instance": workflow_key(),
            "temporal": {"subject": bound_protocol_subject_for("Other", "core")}}]}),
    );
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    request["request"]["items"][0]["assessed_root"] =
        selected_recording_root(&crate::litmus::unit_text(&body), "Other");
    let checked = crate::litmus::package_called("analyze-unit", &body);
    let mut recording = recording_document("Other");
    let lifecycle = order_recording_lifecycle(&mut recording, &checked, "Other");
    recording["lifecycle"] = lifecycle;
    ws.write("recording.json", recording.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "recording.json"}));
    ws.write("analyze.json", request.to_string().as_bytes());
    let own = analyze(&path);
    assert_eq!(own.exit, 0, "{}", own.document());
    assert_eq!(label(&own.item(0)), "proved", "{}", own.document());
    assert_eq!(own.item(0)["global"]["complete"], true);

    request["request"]["items"][0]["claim"] = json!("Flow");
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(&path);
    assert_eq!(source.exit, 20, "{}", source.document());
    let item = source.item(0);
    assert_eq!(item["claim_name"], "Flow", "{item}");
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert!(item.get("global").is_none(), "{item}");
    assert!(item.get("obligations").is_none(), "{item}");

    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("delete retained source files");
    assert!(!ws.path("program.fsl").exists());
    assert!(!sources.exists());
    let package = analyze(
        &ws.write(
            "other-protocol-package.json",
            json!({
                "format": "native-analyze/1", "request": members,
            })
            .to_string()
            .as_bytes(),
        ),
    );
    assert_equal(&source, &package);
    assert_eq!(
        package.stdout, source.stdout,
        "whole selected-protocol refusal"
    );
}

fn refused_routes(name: &str, item: Value, file: &str, document: &Value) -> (Run, Run) {
    let ws = Workspace::new(name);
    let path = litmus_request(&ws, &order_protocol(true), json!({"items": [item]}));
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    ws.write(file, document.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": file}));
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(&path);
    assert_eq!(source.exit, 20, "{}", source.document());
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("delete retained source files");
    assert!(!ws.path("program.fsl").exists());
    assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());
    let package = analyze(
        &ws.write(
            "refused-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    (source, package)
}

/// An authentic transition identity does not authenticate a forged post-state.
#[trace("FR-850-AC-2", "FR-940-AC-6")]
#[test]
fn a_package_finite_replay_rejects_a_foreign_post_state_as_the_source_route() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let mut trace = trace_document("stale", &steps);
    trace["initial_state"] = json!(0);
    trace["prefix"][0]["post_state"]["key"] = json!("Zm9yZWlnbi1zdGF0ZQ");
    let (source, package) = refused_routes(
        "package-stale-protocol-state",
        json!({"claim": "Flow", "kind": "finite-replay", "trace": {"authority": "test", "identity": "stale"}}),
        "trace.json",
        &trace,
    );
    assert_equal(&source, &package);
    assert_eq!(package.stdout, source.stdout, "whole stale-step refusal");
}

/// Recording identity never substitutes for membership in the admitted package.
#[trace("FR-850-AC-2", "FR-940-AC-6")]
#[test]
fn a_package_recording_rejects_a_foreign_protocol_as_the_source_route() {
    let recording = json!({"format": "filament.protocol-recording/1", "protocol": "Foreign",
        "identity": {"authority": "test", "identity": "foreign"},
        "observations": [], "local_order": {}, "correlations": [],
        "closure": {"state": "open", "premises": []}});
    let (source, package) = refused_routes(
        "package-foreign-recording",
        json!({"claim": "Flow", "kind": "global-conformance", "recording": {"authority": "test", "identity": "foreign"}}),
        "recording.json",
        &recording,
    );
    assert_equal(&source, &package);
    assert_eq!(
        package.stdout, source.stdout,
        "whole foreign-protocol refusal"
    );
}

/// The source and source-removed package assess the open predicate recording alike.
#[trace("TC-2531", "FR-895-AC-36")]
#[test]
fn a_predicate_join_over_a_package_preserves_the_source_verdict_and_obligations() {
    let protocol = format!(
        "function both using v(left: Boolean, right: Boolean): Boolean pure {{ left and right }}\n{}",
        order_protocol(false).replace(
            "run sequence Main {",
            "run sequence Main { parallel Both memory sc { branch left sequence Left { event L by Buyer as (l: Ack) { true }; } branch right sequence Right { event R by Buyer as (r: Ack) { true }; } } join predicate(both) [left, right] outstanding continue;",
        )
    );
    let recording = json!({
        "format": "filament.protocol-recording/1", "protocol": "Flow",
        "execution_instance": workflow_key(),
        "observations": [], "local_order": {}, "correlations": [],
        "identity": {"authority": "test", "identity": "recording"},
        "closure": {"state": "open", "premises": []},
        "lifecycle": {"initial_state": 0, "prefix": [], "bindings": [],
            "horizon": {"observations": 0, "checkpoint": 0}}
    });
    let ws = Workspace::new("package-predicate-join");
    let items = json!([{"claim": "Flow", "kind": "global-conformance",
        "recording": {"authority": "test", "identity": "recording"},
        "execution_instance": workflow_key(),
        "temporal": {"subject": bound_protocol_subject("core")}}]);
    let path = litmus_request(&ws, &protocol, json!({"items": items}));
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    request["request"]["items"][0]["assessed_root"] =
        selected_recording_root(&crate::litmus::unit_text(&order_protocol(true)), "Flow");
    ws.write("recording.json", recording.to_string().as_bytes());
    request["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "recording.json"}));
    ws.write("analyze.json", request.to_string().as_bytes());
    let source = analyze(&path);
    assert_eq!(
        label(&source.item(0)),
        "inconclusive",
        "{}",
        source.document()
    );
    let (members, _) = package_selection(&ws, &request["request"]);
    std::fs::remove_file(ws.path("program.fsl")).expect("the authored unit is removed");
    let sources = ws.path(&format!("{HANDOFF}/sources"));
    std::fs::remove_dir_all(&sources).expect("the handoff sources are removed");
    let document = json!({"format": "native-analyze/1", "request": members});
    let package = analyze(&ws.write("analyze-package.json", document.to_string().as_bytes()));
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(label(&package.item(0)), label(&source.item(0)));
    let obligations = source.item(0)["obligations"].clone();
    assert!(!obligations
        .as_array()
        .expect("recording obligations")
        .is_empty());
    assert_eq!(package.item(0)["obligations"], obligations);
    assert_eq!(package.item(0), source.item(0));
}

fn repeat_order() -> String {
    order_protocol(false)
        .replace("overflow reject", "overflow block")
        .replace("run sequence Main {", "run sequence Main { repeat Loop by Buyer visible () max 2 while { true } sequence Body {")
        .replace("as (placed: Ack) { true };", "as (placed: Ack) { placed.ok };\n\
            receive Got via Order of Main::Loop::Body::Placed as (got: Ack) { true };\n\
            } exhausted sequence Out { }")
        .replace("(zz: Boolean) { true }", "(d: Boolean) { d }")
}

fn recording_item() -> Value {
    json!({"claim":"Flow","kind":"global-conformance",
        "recording":{"authority":"test","identity":"recording"},
        "execution_instance":workflow_key(),
        "temporal":{"subject":bound_protocol_subject("core")}})
}

fn repeat_order_prefix(protocol: &str) -> Value {
    let checked = crate::litmus::package_called("analyze-unit", protocol);
    let prefix = order_steps_for_protocol_with_roles_selecting(
        &checked,
        "Flow",
        &["Buyer", "Seller"],
        &[StepKind::Send, StepKind::Receive],
        |_| true,
    );
    let observed = |kind: &str, node: &str, role: &str, delivery: &str| {
        json!({"kind":kind, "node":format!("Flow::Main::Loop::Body::{node}"), "role":role,
            "instance":workflow_key(), "keys":{"message":"m-1","delivery":delivery},
            "record":{"ok":true}})
    };
    json!({
        "format":"filament.protocol-recording/1", "protocol":"Flow",
        "execution_instance":workflow_key(), "identity":{"authority":"test","identity":"recording"},
        "observations":[observed("send","Placed","Buyer","d-0"),
            observed("receive","Got","Seller","d-0")],
        "local_order":{"Buyer":[0],"Seller":[1]},
        "correlations":[{"send":0,"receive":1}],
        "closure":{"state":"open","premises":[]},
        "lifecycle":{"initial_state":0,"prefix":prefix,
            "bindings":[{"observation":0,"transition":0},{"observation":1,"transition":1}],
            "horizon":{"observations":2,"checkpoint":2}}
    })
}

#[trace("TC-2531", "FR-895-AC-46")]
#[test]
fn repeat_duplicate_delivery_refuses_the_later_binding_on_both_routes() {
    let protocol = repeat_order();
    let mut recording = repeat_order_prefix(&protocol);
    recording["observations"][1]["keys"]["delivery"] = json!("d-1");
    let mut second = recording["observations"][1].clone();
    second["keys"]["delivery"] = json!("d-2");
    recording["observations"]
        .as_array_mut()
        .unwrap()
        .push(second);
    recording["local_order"]["Seller"] = json!([1, 2]);
    recording["correlations"]
        .as_array_mut()
        .unwrap()
        .push(json!({"send":0,"receive":2}));
    recording["closure"] =
        json!({"state":"closed","premises":[{"kind":"execution","node":"Flow::Done"}]});
    recording["lifecycle"]["bindings"]
        .as_array_mut()
        .unwrap()
        .push(json!({"observation":2,"transition":1}));
    recording["lifecycle"]["horizon"]["observations"] = json!(3);
    let (source, package) = recording_routes(
        "repeat-duplicate-delivery",
        &protocol,
        json!([recording_item()]),
        recording,
    );
    for run in [&source, &package] {
        assert_eq!(run.exit, 20, "{}", run.document());
        let item = run.item(0);
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(diagnostic["code"], "invalid_runtime_input", "{item}");
        assert_eq!(diagnostic["cause"], "invalid-value", "{item}");
        assert_eq!(
            diagnostic["detail"]["pointer"], "/lifecycle/bindings/2/transition",
            "{item}"
        );
        let rows = item["obligations"]
            .as_array()
            .expect("recording obligations");
        let closure = rows
            .iter()
            .find(|row| row["obligation"]["kind"] == "closure")
            .expect("the workflow's closure obligation");
        assert_eq!(closure["verdict"], "violated", "{item}");
        assert_eq!(closure["cause"], "missing", "{item}");
        let finish = rows
            .iter()
            .find(|row| {
                row["obligation"]["kind"] == "constraint"
                    && row["obligation"]["node"] == "Flow::Done"
            })
            .expect("the finish constraint");
        assert_eq!(finish["verdict"], "pending", "{item}");
        assert!(finish["cause"].is_null(), "{item}");
    }
    assert_equal(&source, &package);
}

#[trace("TC-2531", "FR-895-AC-46")]
#[test]
fn an_open_repeat_prefix_settles_on_source_and_package_routes() {
    let protocol = repeat_order();
    let (source, package) = recording_routes(
        "repeat-open-prefix",
        &protocol,
        json!([recording_item()]),
        repeat_order_prefix(&protocol),
    );
    let item = source.item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert!(
        item["obligations"]
            .as_array()
            .expect("recording obligations")
            .iter()
            .any(|row| row["obligation"]["kind"] == "closure" && row["verdict"] == "pending"),
        "{item}"
    );
    assert_equal(&source, &package);
}

#[trace("FR-940-AC-83")]
#[test]
fn unsupported_replicated_recording_identifies_the_item_after_a_supported_sibling() {
    let supported = order_protocol(false).replace("protocol Flow", "protocol Ready");
    let replicated = order_protocol(true).replace(
        "role Buyer on M::Cell;",
        "role Buyer each M::Cell from cells max 2 lifetime workflow;",
    );
    let (_, flow) = replicated
        .split_once("protocol Flow")
        .expect("Flow declaration");
    let protocol = format!("{supported}\nprotocol Flow{flow}");
    let recording = json!({
        "format": "filament.protocol-recording/1", "protocol": "Flow",
        "execution_instance": workflow_key(),
        "identity": {"authority": "test", "identity": "recording"},
        "observations": [], "local_order": {}, "correlations": [],
        "closure": {"state": "open", "premises": []},
        "lifecycle": {"initial_state": 0, "prefix": [], "bindings": [],
            "horizon": {"observations": 0, "checkpoint": 0}}
    });
    let items = json!([{"claim":"Ready","kind":"global-conformance",
        "temporal":{"subject":bound_protocol_subject_for("Ready","core")}},recording_item()]);
    let (_, package) = recording_routes("replicated-recording", &protocol, items, recording);
    let settled = package.document();
    assert_eq!(package.exit, 21, "{settled}");
    assert_eq!(settled["category"], "unsupported", "{settled}");
    let diagnostic = &settled["diagnostics"][0];
    assert_eq!(diagnostic["code"], "unsupported_construct", "{settled}");
    assert_eq!(diagnostic["cause"], "not-yet-implemented", "{settled}");
    let read = fsl_replay::read_outcome_document(&package.stdout)
        .expect("unsupported package response is a strict outcome document");
    let item = read
        .items()
        .iter()
        .find(|item| item["request_index"] == 1)
        .unwrap_or_else(|| panic!("the unsupported item retains its index: {settled}"));
    assert_eq!(item["claim_name"], "Flow", "{settled}");
    assert_eq!(item["category"], "unsupported", "{settled}");
    assert_eq!(item["record"]["result"], "unsupported", "{settled}");
    assert_eq!(item.get("request"), Some(&Value::Null), "{settled}");
    for key in ["code", "cause"] {
        assert_eq!(
            item["record"]["diagnostic"][key], diagnostic[key],
            "{settled}"
        );
    }
    assert_eq!(item["record"]["settled_by"], "disposition", "{settled}");
    assert_eq!(item["accounting"]["request_index"], 1, "{settled}");
    assert_eq!(item["accounting"]["settled_by"], "disposition", "{settled}");
    assert_eq!(
        item["axes"],
        json!({"activation":"unavailable","execution":null,
        "truth":null,"settlement":"unavailable"}),
        "{settled}"
    );
    assert!(item.get("obligations").is_none(), "{settled}");
    assert!(
        read.items()
            .iter()
            .all(|row| row["request_index"] != 0 || row["category"] != "unsupported"),
        "{settled}"
    );
}
