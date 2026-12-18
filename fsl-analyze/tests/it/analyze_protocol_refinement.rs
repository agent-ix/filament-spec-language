// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: a refinement whose concrete subject is a protocol is read back
//! from its own package. The unit is the lock example's `Handover` protocol
//! refining a second copy of the lock model, every protocol step mapped to
//! `stutter` (FSL FR-136 "Selecting the concrete protocol", FR-214).

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, package_selection_named, Workspace};

const CONCRETE: &str = "example/lock";
const ABSTRACT: &str = "example/lock-abstract";

const LOCK_MODEL: &str =
    include_str!("../fixtures/hidden-choice-source/model/lock.semantic-ir.json");
const LOCK_FREE: &str = include_str!("../fixtures/hidden-choice-source/data/lock-free.json");
const HANDOVER: &str =
    include_str!("../fixtures/hidden-choice-source/rules/protocols/handover-hidden-choice.fsl");

/// The unit: the lock example's `Handover` and a refinement of the abstract
/// lock copy `A` by it, one `stutter` row per protocol step class.
fn unit() -> String {
    let protocol = HANDOVER.replace(
        "model L = \"example/lock\";\n",
        &format!(
            "profile t = \"filament.temporal.infinite-trace/v1\";\n\
             model L = \"{CONCRETE}\";\nmodel A = \"{ABSTRACT}\";\n"
        ),
    );
    format!(
        "{protocol}\
         refinement HandoverRefinesLock using t abstract A concrete L {{\n\
         population A::locks from L::locks;\n\
         object A::Lock from L::Lock {{ owner = self.owner; }}\n\
         step L::Handover::Asked -> stutter;\n\
         step L::Handover::Heard -> stutter;\n\
         step L::Handover::GrantedNotice -> stutter;\n\
         step L::Handover::ObservedGrant -> stutter;\n\
         step L::Handover::Done -> stutter;\n\
         }}\n"
    )
}

fn abstract_copy(text: &str) -> String {
    text.replace(CONCRETE, ABSTRACT)
}

fn protocol_subject() -> Value {
    let binding = json!({"type": "model-binding", "selection": CONCRETE});
    json!({"protocol": {
        "protocol": "Handover",
        "over": {"reference": {"population": "ix://example/lock/locks", "key": "m"}},
        "roles": {"Asker": binding, "Holder": binding, "Observer": binding},
    }})
}

/// Handover changes protocol control and queues while all model projections stutter.
#[trace("FR-940-AC-81", "FR-136-AC-15", "FR-214-AC-7")]
#[test]
fn protocol_concrete_refinement_package_reads_back() {
    let (item, package) = analyze_handover("protocol-concrete-refinement", &unit(), None);
    let binder_types = handover_binders(&package);
    let boolean = binder_types("Done");
    assert_eq!(boolean.len(), 1);
    for name in ["Asked", "Heard", "GrantedNotice", "ObservedGrant"] {
        assert_eq!(
            binder_types(name),
            boolean,
            "effective Boolean field of {name}"
        );
    }
    assert_eq!(item["category"], "success", "{item}");
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert_eq!(item["record"]["certification"], "certified", "{item}");
}

#[trace("FR-214-AC-7")]
#[test]
fn protocol_send_and_receive_preserve_declared_field_order() {
    // Done and the single-field Grant provide independent type IDs. Sorting
    // Request by name would put attempt_number before granted.
    let source = unit()
        .replace(
            "Request { granted: Boolean; }",
            "Request { granted: Boolean; attempt_number: Int[0, 1]; }",
        )
        .replace(
            "Grant { granted: Boolean; }",
            "Grant { number: Int[0, 1]; }",
        );
    let (item, package) = analyze_handover("protocol-declared-field-order", &source, None);
    let binder_types = handover_binders(&package);
    let [boolean] = binder_types("Done") else {
        panic!("one Boolean")
    };
    let [number] = binder_types("GrantedNotice") else {
        panic!("one bounded integer")
    };
    assert_ne!(boolean, number);
    let expected = [boolean.clone(), number.clone()];
    assert_eq!(binder_types("Asked"), expected);
    assert_eq!(binder_types("Heard"), expected);
    assert_eq!(item["record"]["result"], "proved", "{item}");
}

#[trace("FR-144-AC-11")]
#[test]
fn protocol_concrete_refinement_max_states_is_incomplete() {
    let (item, _) = analyze_handover("protocol-concrete-refinement-limited", &unit(), Some(1));
    assert_eq!(item["category"], "incomplete", "{item}");
    let evidence = json!({"kind":"limit-reached","limit":"max_states","value":1,"setting":"model_check.max_states"});
    assert_eq!(item["record"]["cause"], evidence, "{item}");
}

#[trace("FR-214-AC-6")]
#[test]
fn protocol_concrete_refinement_names_unenumerable_record() {
    let source = unit()
        .replace("on origin", "on each (tick: Integer) when (true)")
        .replace(
            "step L::Handover::Asked",
            "step activate L::Handover -> stutter;\nstep L::Handover::Asked",
        );
    let (item, _) = analyze_handover("protocol-concrete-refinement-unenumerable", &source, None);
    assert_eq!(item["category"], "unsupported", "{item}");
    assert!(
        item.to_string()
            .contains("step binder of an unenumerable record type"),
        "{item}"
    );
}

fn analyze_handover(name: &str, source: &str, max_states: Option<u64>) -> (Value, Value) {
    let ws = Workspace::new(name);
    ws.write("model/lock.json", LOCK_MODEL.as_bytes());
    ws.write(
        "model/lock-abstract.json",
        abstract_copy(LOCK_MODEL).as_bytes(),
    );
    ws.write("data/lock-free.json", LOCK_FREE.as_bytes());
    ws.write("program.fsl", source.as_bytes());

    let mut request = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
        "models": [
            {"format": "semantic-ir/2.0.0", "source": {"file": "model/lock.json",
                "authority": "example", "identity": "example:lock/model",
                "document": "model", "formal_revision": 1}},
            {"format": "semantic-ir/2.0.0", "source": {"file": "model/lock-abstract.json",
                "authority": "example", "identity": "example:lock/abstract-model",
                "document": "model", "formal_revision": 1}},
        ],
        "documents": [{"file": "data/lock-free.json"}],
        "subject": protocol_subject_request(),
        "items": [{"claim": "HandoverRefinesLock", "kind": "refinement",
            "temporal": {"item_kind": "refinement"}}],
    }});
    if let Some(max_states) = max_states {
        request["request"]["items"][0]["temporal"]["limits"] = json!({"max_states":max_states});
    }
    let (members, bytes) = package_selection_named(&ws, &request["request"], "handover");
    request["request"] = members;
    let package: Value = serde_json::from_slice(&bytes).expect("checked package");
    let path = ws.write("analyze.json", request.to_string().as_bytes());
    let run = analyze(&path);
    let document = run.document();
    let reads_back = document["diagnostics"]
        .as_array()
        .is_some_and(|diagnostics| {
            diagnostics
                .iter()
                .all(|diagnostic| diagnostic["code"] != "invalid_package")
        });
    assert!(
        reads_back,
        "the package reads back: exit {}: {document}",
        run.exit
    );
    (document["items"][0].clone(), package)
}

fn handover_binders<'a>(package: &'a Value) -> impl Fn(&str) -> &'a [Value] {
    let node = package["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .find(|node| node["semantic_form"] == "refinement")
        .expect("refinement node");
    let catalog = node["body"]["class_catalog"]["concrete"]
        .as_array()
        .expect("catalog");
    move |name: &str| {
        catalog
            .iter()
            .find(|row| row["class"] == format!("Handover::{name}"))
            .and_then(|row| row["binder_types"].as_array())
            .expect("class binder types")
            .as_slice()
    }
}

fn protocol_subject_request() -> Value {
    let mut subject = json!({"initial_states": [{"authority": "example",
        "identity": "example:lock/lock-free"}]});
    subject["universes"] = subject["initial_states"].clone();
    subject["proof_bounds"] = json!([]);
    subject["protocol"] = protocol_subject()["protocol"].clone();
    subject
}
