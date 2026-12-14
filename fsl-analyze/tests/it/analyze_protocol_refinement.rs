// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: a refinement whose concrete subject is a protocol is read back
//! from its own package. The unit is the lock example's `Handover` protocol
//! refining a second copy of the lock model, every protocol step mapped to
//! `stutter` (FSL FR-136 "Selecting the concrete protocol", FR-214).

use fsl_command::command::{self, CheckInputs};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, Workspace};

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

/// QSL-4596: `fsl check` admits the refinement, and `fsl analyze` with a
/// `refinement` item over it decides or settles `unsupported`; it never
/// refuses the compiler's own package as `invalid_package`.
#[trace("FR-940-AC-75")]
#[test]
fn protocol_concrete_refinement_package_reads_back() {
    let ws = Workspace::new("protocol-concrete-refinement");
    ws.write("model/lock.json", LOCK_MODEL.as_bytes());
    ws.write("model/lock-abstract.json", abstract_copy(LOCK_MODEL).as_bytes());
    ws.write("data/lock-free.json", LOCK_FREE.as_bytes());
    ws.write("program.fsl", unit().as_bytes());

    let inputs = CheckInputs {
        models: vec![
            (CONCRETE.to_owned(), ws.path("model/lock.json")),
            (ABSTRACT.to_owned(), ws.path("model/lock-abstract.json")),
        ],
        ..CheckInputs::default()
    };
    let checked = command::check_outcome(&ws.path("program.fsl"), &inputs);
    let checked: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(checked.document())
            .expect("the check outcome encodes"),
    )
    .expect("the check outcome is JSON");
    assert_eq!(checked["category"], "success", "check admits: {checked}");

    let request = json!({"format": "native-analyze/1", "request": {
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
    let path = ws.write("analyze.json", request.to_string().as_bytes());
    let run = analyze(&path);
    let document = run.document();
    let reads_back = document["diagnostics"].as_array().is_some_and(|diagnostics| {
        diagnostics.iter().all(|diagnostic| diagnostic["code"] != "invalid_package")
    });
    assert!(reads_back, "the package reads back: exit {}: {document}", run.exit);
    let item = &document["items"][0];
    assert!(
        matches!(
            item["category"].as_str(),
            Some("proved" | "refuted" | "unsupported" | "inconclusive")
        ),
        "a decided or typed `unsupported` outcome: {document}"
    );
}

fn protocol_subject_request() -> Value {
    let mut subject = json!({"initial_states": [{"authority": "example",
        "identity": "example:lock/lock-free"}]});
    subject["universes"] = subject["initial_states"].clone();
    subject["proof_bounds"] = json!([]);
    subject["protocol"] = protocol_subject()["protocol"].clone();
    subject
}
