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
    enum Image { First, Second }\n\
    object Incident identity (id) {\n\
      id: Int[0, 9];\n\
      status: Status;\n\
      operation to_blocked(): Boolean modifies self.status;\n\
      operation retest(image: Image, passes: Boolean): Boolean modifies self.status;\n\
    }\n\
    population changes: Incident;\n";

const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model R = \"example/review\";\n\
    pre CanBlock using values on R::Incident::to_blocked { self.status = R::Status::Planned }\n\
    post Blocks using values on R::Incident::to_blocked { self.status = R::Status::Blocked }\n\
    pre CanReview using values on R::Incident::retest { self.status = R::Status::Blocked and image = R::Image::First and passes }\n\
    post Reviews using values on R::Incident::retest { self.status = R::Status::InReview }\n\
    temporal NeverInReview using paths over (c: R::Incident) clock \"model-steps\" on origin {\n\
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
      "key": "incident",
      "type": "ix://example/review/Incident",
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
    let mut request = json!({"format": "native-prove/1", "request": {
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
        text.contains("Incident::retest(First, true) on incident"),
        "{text}"
    );
    let named = fsl_command::render_sources(&result.sources)
        .counterexample_lines(&item["counterexample"])
        .unwrap()
        .join("\n");
    assert!(
        named.contains("Incident::retest(image = First, passes = true) on incident"),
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
    let step = repeated
        .iter()
        .position(|line| {
            line == "    step 3: Incident::retest(image = First, passes = true) on incident"
        })
        .unwrap_or_else(|| panic!("{repeated:?}"));
    assert!(
        repeated
            .get(step + 1)
            .is_none_or(|line| !line.starts_with("      ")),
        "{repeated:?}"
    );

    request["format"] = json!("native-analyze/1");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let analyzed = command::analyze(&path, &mut crate::negotiation::Fr290, &Cancel::new()).unwrap();
    let item = &analyzed.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    let analyzed_text = fsl_command::render_sources(analyzed.sources())
        .counterexample_lines(&item["counterexample"])
        .unwrap()
        .join("\n");
    assert!(
        analyzed_text.contains("Incident::retest(image = First, passes = true) on incident"),
        "{analyzed_text}"
    );
}

#[test]
#[trace("FR-865-AC-27", "FR-297-AC-11")]
fn an_observed_rover_counterexample_names_the_recorded_states() {
    let state = |name: &str| {
        json!({"document": {
            "authority": "example",
            "identity": format!("ix://example/rover/data/{name}")
        }})
    };
    let counterexample = json!({
        "trace": "observed",
        "kind": "formula",
        "fairness": [],
        "over_binding": null,
        "initial_state": null,
        "interval": {"lower": "0", "upper": "3"},
        "trace_position": 0,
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
    state_view::assert_observed_view(counterexample);
    let escaped = fsl_inspect::counterexample_lines(&json!({
        "trace": "observed",
        "prefix": [state("first\nsecond\u{001b}")]
    }))
    .unwrap();
    assert_eq!(escaped.len(), 2, "{escaped:?}");
    assert_eq!(
        escaped[1],
        r#"    step 1: "ix://example/rover/data/first\nsecond\u{1b}""#
    );
}

#[test]
#[trace("FR-865-AC-27")]
fn text_arguments_keep_delimiters_and_newlines_inside_the_argument() {
    let lines = |first: &str, second: &str| {
        fsl_inspect::counterexample_lines(&json!({"prefix": [{
            "transition": {"type": "transition", "operation": "ix://example/review/Incident/retest",
                           "receiver": null, "arguments": [
                {"type": "text", "value": first},
                {"type": "text", "value": second}
            ]}
        }]}))
        .unwrap()
    };
    assert_eq!(
        lines("a, b", "c")[1],
        r#"    step 1: Incident::retest("a, b", "c")"#
    );
    assert_eq!(
        lines("a", "b, c")[1],
        r#"    step 1: Incident::retest("a", "b, c")"#
    );
    let with_newline = lines("first\nsecond", "last").join("\n");
    assert_eq!(with_newline.lines().count(), 2, "{with_newline}");
    assert!(with_newline.contains(r#"Incident::retest("first\nsecond", "last")"#));
}
