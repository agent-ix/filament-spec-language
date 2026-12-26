// SPDX-License-Identifier: AGPL-3.0-or-later
//! The text of a refuted temporal claim lists the counterexample steps, each
//! with its operation and the fields it changed, enum cases by name.

use filament_exact::Cancel;
use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[path = "counterexample_state_view.rs"]
mod state_view;

const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
    domain \"example/review\";\n\
    enum Status { Planned, Ready, Blocked, InReview }\n\
    object Change identity (id) {\n\
      id: Int[0, 9];\n\
      status: Status;\n\
      operation to_blocked(): Boolean modifies self.status;\n\
      operation to_review(image: Status, passes: Boolean): Boolean modifies self.status;\n\
    }\n\
    population changes: Change;\n";

const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model R = \"example/review\";\n\
    pre CanBlock using values on R::Change::to_blocked { self.status = R::Status::Planned }\n\
    post Blocks using values on R::Change::to_blocked { self.status = R::Status::Blocked }\n\
    pre CanReview using values on R::Change::to_review { self.status = R::Status::Blocked and image = R::Status::Planned and passes }\n\
    post Reviews using values on R::Change::to_review { self.status = R::Status::InReview }\n\
    temporal NeverInReview using paths over (c: R::Change) clock \"model-steps\" on origin {\n\
      always holds(c.status != R::Status::InReview)\n\
    }\n";

const START: &str = r#"{
  "format": "filament.state.snapshot/v1",
  "identity": {"authority": "agent-ix", "identity": "test:review:start"},
  "model": {"identity": "example/review"},
  "observation": "current",
  "anchor": {"kind": "initialization", "name": "start"},
  "populations": [{
    "population": "ix://example/review/changes",
    "complete": true,
    "objects": [{
      "key": "c1",
      "type": "ix://example/review/Change",
      "fields": {"id": {"integer": "1"}, "status": {"variant": {"type": "ix://example/review/Status", "case": "Planned"}}}
    }]
  }]
}"#;

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix",
        "identity": format!("test:review:{file}"), "document": file, "formal_revision": 1})
}

/// The refuted claim's text lists the steps that reach `InReview` through
/// `Blocked`, by case name and in order.
#[test]
#[trace("FR-865-AC-26", "FR-865-AC-27")]
fn a_refuted_claim_text_lists_the_counterexample_steps_with_enum_case_names() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("model.fsl"), MODEL).unwrap();
    std::fs::write(dir.join("program.fsl"), PROGRAM).unwrap();
    std::fs::write(dir.join("start.json"), START).unwrap();
    let request = json!({"format": "native-prove/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "documents": [{"file": "start.json"}],
        "program": {"source": source("program.fsl")},
        "items": [{"claim": "NeverInReview"}]}});
    let path = dir.join("prove.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let result = command::prove(&path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("the claim settles");
    let item = &result.outcome.items()[0];
    assert_eq!(item["result"], "refuted", "{item}");
    let lines = fsl_inspect::counterexample_lines(&item["counterexample"])
        .expect("a refuted claim lists its steps");
    let text = lines.join("\n");
    let blocked = text.find("Blocked").unwrap_or_else(|| panic!("{text}"));
    let review = text.find("InReview").unwrap_or_else(|| panic!("{text}"));
    assert!(blocked < review, "{text}");
    assert!(
        text.contains("Change::to_review(Planned, true) on c1"),
        "{text}"
    );
    let named = fsl_command::render_sources(&result.sources)
        .counterexample_lines(&item["counterexample"])
        .unwrap()
        .join("\n");
    assert!(
        named.contains("Change::to_review(image = Planned, passes = true) on c1"),
        "{named}\n{}",
        item["counterexample"]
    );
    let mut repeated = item["counterexample"].clone();
    let prefix = repeated["prefix"].as_array_mut().unwrap();
    let last = prefix.last().unwrap().clone();
    prefix.push(last);
    let repeated = fsl_command::render_sources(&result.sources)
        .counterexample_lines(&repeated)
        .unwrap();
    assert!(
        repeated.windows(2).any(|pair| {
            pair[0] == "    step 3: Change::to_review(image = Planned, passes = true) on c1"
                && !pair[1].starts_with("      ")
        }),
        "{repeated:?}"
    );
}

#[test]
#[trace("FR-865-AC-27")]
fn an_observed_rover_counterexample_names_the_recorded_states() {
    let state = |name: &str| {
        json!({"document": {
            "authority": "example",
            "identity": format!("ix://example/rover/data/{name}")
        }})
    };
    let counterexample = json!({
        "trace": "observed",
        "prefix": [state("t0-driving"), state("t1-lidar-lost"), state("u2-still-driving")],
        "loop": [state("u5-stopped")]
    });
    let text = fsl_inspect::counterexample_lines(&counterexample)
        .unwrap()
        .join("\n");
    let mut remaining = text.as_str();
    for name in [
        "t0-driving",
        "t1-lidar-lost",
        "u2-still-driving",
        "u5-stopped",
    ] {
        remaining = remaining
            .split_once(name)
            .unwrap_or_else(|| panic!("{text}"))
            .1;
    }
}
