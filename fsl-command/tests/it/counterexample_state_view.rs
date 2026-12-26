// SPDX-License-Identifier: AGPL-3.0-or-later

use std::num::NonZeroU64;

use fsl_inspect::query::{query_view, QuerySubject, ViewQueryOptions};
use fsl_inspect::{InspectLimits, RenderForm};
use fsl_replay::test_support::FixtureContext;

use super::{command, json, source, trace, Value};

pub(super) fn assert_observed_view(counterexample: Value) {
    let document = json!({
        "format": "filament-outcome/1",
        "operation": "monitor",
        "last_stage": "S6a",
        "category": "violation",
        "items": [{
            "request_index": 0,
            "clause": "SafeStopWithin3Steps",
            "result": "refuted",
            "category": "violation",
            "cause": null,
            "axes": {"activation": "active", "execution": "completed",
                     "settlement": "closed-scope", "truth": "false"},
            "counterexample": counterexample
        }],
        "diagnostics": [],
        "artifacts": [],
        "result": null
    });
    let outcome =
        fsl_replay::read_outcome_document(&serde_json::to_vec(&document).unwrap()).unwrap();
    let fixture = FixtureContext::new();
    let view = query_view(
        QuerySubject::<(), (), (), ()>::TraceCounterexample {
            outcome: &outcome,
            item: 0,
        },
        &ViewQueryOptions {
            bound: NonZeroU64::new(4).unwrap(),
            form: RenderForm::Json,
        },
        &fsl_inspect::RenderSources::from_sources([]),
        InspectLimits::default(),
        fsl_replay::RenderLimits::default(),
        fixture.bounds().cancel(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .into_value();
    assert!(view.complete);
    let view: Value = serde_json::from_str(view.rendered.as_str()).unwrap();
    assert_eq!(
        view["view"]["data"],
        json!({
            "trace": "observed",
            "prefix": counterexample["prefix"],
            "loop": counterexample["loop"]
        })
    );
}

const MODEL: &str = r#"
language "ix:native" edition "1-draft";
domain "example/brake";
enum Phase { Idle, Armed, Fault }
object Turbine identity (id) {
  id: Int[0, 9];
  phase: Phase;
  brake: Boolean;
  overspeed: Boolean;
  operation arm(): Boolean modifies self.phase, self.brake;
  operation trip(fast: Boolean): Boolean modifies self.phase, self.brake, self.overspeed;
}
population turbines: Turbine;
"#;

const PROGRAM: &str = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile paths = "filament.temporal.infinite-trace/v1";
model B = "example/brake";
pre CanArm using v on B::Turbine::arm { self.phase = B::Phase::Idle }
post Arms using v on B::Turbine::arm { self.phase = B::Phase::Armed and self.brake }
pre CanTrip using v on B::Turbine::trip { self.phase = B::Phase::Armed and fast }
post TripsWithFault using v on B::Turbine::trip {
  self.phase = B::Phase::Fault and self.overspeed = fast and not self.brake
}
temporal BrakeAtOverspeed using paths over (t: B::Turbine) clock "model-steps" on origin {
  always holds(t.overspeed implies t.brake)
}
"#;

const START: &str = r#"{
  "format": "filament.state.snapshot/v1",
  "identity": {"authority": "agent-ix", "identity": "test:brake:start"},
  "model": {"identity": "example/brake"},
  "observation": "current",
  "anchor": {"kind": "initialization", "name": "start"},
  "populations": [{
    "population": "ix://example/brake/turbines",
    "complete": true,
    "objects": [{
      "key": "test-turbine",
      "type": "ix://example/brake/Turbine",
      "fields": {
        "id": {"integer": "1"},
        "phase": {"variant": {"type": "ix://example/brake/Phase", "case": "Idle"}},
        "brake": {"boolean": false},
        "overspeed": {"boolean": false}
      }
    }]
  }]
}"#;

#[test]
#[trace("FR-297-AC-11", "FR-1068-AC-2")]
fn a_planted_brake_fault_has_an_ordered_typed_counterexample_view() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("model.fsl"), MODEL).unwrap();
    std::fs::write(dir.join("program.fsl"), PROGRAM).unwrap();
    std::fs::write(dir.join("start.json"), START).unwrap();
    let request = json!({"format": "native-prove/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "documents": [{"file": "start.json"}],
        "program": {"source": source("program.fsl")},
        "items": [{"claim": "BrakeAtOverspeed"}]}});
    let path = dir.join("prove.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let fixture = FixtureContext::new();
    let result = command::prove(
        &path,
        &mut crate::negotiation::Fr290,
        fixture.bounds().cancel(),
    )
    .unwrap();
    let item = &result.outcome.items()[0];
    assert_eq!(item["result"], "refuted", "{item}");
    let original = &item["counterexample"];
    let original_outcome = result.outcome.as_json();
    let sources = fsl_command::render_sources(&result.sources);
    let query = |bound| {
        query_view(
            QuerySubject::<(), (), (), ()>::TraceCounterexample {
                outcome: &result.outcome,
                item: 0,
            },
            &ViewQueryOptions {
                bound: NonZeroU64::new(bound).unwrap(),
                form: RenderForm::Json,
            },
            &sources,
            InspectLimits::default(),
            fsl_replay::RenderLimits::default(),
            fixture.bounds().cancel(),
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap()
        .into_value()
    };
    let total = ["prefix", "loop"]
        .iter()
        .map(|section| original[section].as_array().unwrap().len())
        .sum::<usize>() as u64;
    assert!(total >= 2, "{original}");
    let full = query(total);
    assert!(full.complete);
    assert_eq!(full.rendered.as_str(), query(total).rendered.as_str());
    let incomplete = query(total - 1);
    assert!(!incomplete.complete);
    let last_section = if original["loop"].as_array().unwrap().is_empty() {
        "prefix"
    } else {
        "loop"
    };
    let last_position = original[last_section].as_array().unwrap().len() - 1;
    assert_eq!(
        incomplete
            .document(fixture.bounds(), fixture.storage())
            .unwrap()["omitted"],
        json!([{"kind": "step", "name": format!("/{last_section}/{last_position}")}])
    );
    let view: Value = serde_json::from_str(full.rendered.as_str()).unwrap();
    assert_eq!(view["format"], "filament.inspect-view/v1");
    assert_eq!(view["view"]["kind"], "counterexample");
    let mut confirmed = Vec::new();
    for section in ["prefix", "loop"] {
        let steps = view["view"]["data"][section].as_array().unwrap();
        let saved = original[section].as_array().unwrap();
        assert_eq!(steps.len(), saved.len());
        for (projected, recorded) in steps.iter().zip(saved) {
            assert_eq!(projected["post_state"], recorded["post_state"]);
            assert_eq!(projected["transition"], recorded["transition"]);
            let fields = projected["state_value"]["entries"][0]["value"]["entries"][0]["value"]
                ["fields"]
                .as_array()
                .unwrap_or_else(|| panic!("{projected}"));
            let field =
                |name: &str| &fields.iter().find(|field| field["name"] == name).unwrap()["value"];
            let boolean = |name| {
                let value = field(name);
                assert_eq!(value["type"], "boolean");
                value["value"].as_bool().unwrap()
            };
            let transition = &projected["transition"];
            if let Some(operation) = transition["operation"].as_str() {
                confirmed.push((
                    operation.rsplit('/').next().unwrap(),
                    boolean("brake"),
                    boolean("overspeed"),
                ));
                if operation.ends_with("/trip") {
                    assert_eq!(
                        transition["arguments"],
                        json!([{"type": "boolean", "value": true}])
                    );
                }
            }
        }
    }
    assert_eq!(confirmed, [("arm", true, false), ("trip", false, true)]);
    assert_eq!(result.outcome.as_json(), original_outcome);
    assert_eq!(original_outcome["artifacts"], json!([]));
}
