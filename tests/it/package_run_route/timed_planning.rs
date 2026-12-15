// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same actual delayed plans and captured policy truth through both hosts.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{compile, run, source, without_package_name};

fn timed_plan_request(
    formula: &str,
    activation: &str,
    instances: usize,
) -> (tempfile::TempDir, String, Value, Value) {
    let directory = tempfile::tempdir().unwrap();
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            operation go() modifies self.done {
                pre Enabled { not self.done };
                post Finished { self.done };
            }
        }
        population machines: Machine;
    "#;
    std::fs::write(
        directory.path().join("model.json"),
        crate::support::plan_model::compile(model),
    )
    .unwrap();
    let objects: Vec<_> = (0..instances)
        .map(|index| {
            json!({"key":if index == 0 {"a"} else {"b"},
            "type":"ix://test/plan-time/Machine",
            "fields":{"done":false,"mark":{"integer":index.to_string()}}})
        })
        .collect();
    let snapshot = json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"test","identity":"plan-time-start"},
        "observation":"current", "model":{"identity":"test/plan-time"},
        "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":"ix://test/plan-time/machines", "complete":true,"objects":objects}]
    });
    std::fs::write(
        directory.path().join("initial.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\"; \
         profile v = \"filament.value.complete/v1\"; \
         profile t = \"filament.temporal.timed/v1\"; \
         model M = \"test/plan-time\"; dimension Time; unit s : Time = rational(1,1); \
         time M dense unit s; type Lengths = Int[{instances},{instances}]; \
         temporal Policy using t over (c: M::Machine) clock \"model-time\" {activation} {{ {formula} }} \
         synthesis Reach using v grammar M::Machine domain Lengths satisfies {{ true }};"
    );
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let models = json!([{"format":"semantic-ir/2.0.0", "source":source("model.json")}]);
    let synthesis = json!({"declaration":"Reach", "initial":"initial.json", "policy":["Policy"]});
    (directory, unit, models, synthesis)
}

/// Delay zero cannot establish completeness. Fixed captures also read the
/// original pre-activation history, and every transient Each activation is
/// checked before the periodic tail. Strictly read package execution keeps
/// the same exact delays, native replay and independent certificate outcome.
#[trace("FR-1012-AC-16", "FR-1012-AC-17", "FR-1012-AC-18", "FR-1012-AC-19")]
#[test]
fn timed_policy_regions_and_actual_captures_agree_between_source_and_package() {
    for (formula, activation, instances, kept, first_delay) in [
        (
            "always[0 s,1 s] holds(not c.done) and eventually[2 s,2 s] holds(c.done)",
            "on origin",
            1,
            true,
            "2",
        ),
        (
            "always[0 s,1 s] holds(not c.done) and eventually[0 s,0 s] holds(c.done)",
            "on origin",
            1,
            false,
            "0",
        ),
        (
            "once[2 s,3 s] holds(c.done)",
            "on each (q: M::Machine) when (q.done)",
            1,
            false,
            "0",
        ),
        (
            "capture n: Boolean = q.done; once[2 s,3 s] holds(c.done = n)",
            "on each (q: M::Machine) when (q.done)",
            1,
            false,
            "0",
        ),
        (
            "capture n: Int[0,1] = q.mark; once[1 s,3 s] holds(c.mark = n)",
            "on each (q: M::Machine) when (q.done)",
            2,
            true,
            "1",
        ),
    ] {
        let (directory, unit, models, synthesis) =
            timed_plan_request(formula, activation, instances);
        let from_source = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
            }),
        );
        compile(directory.path(), &unit, json!({"models":models}));
        let from_package = run(
            directory.path(),
            json!({
                "models":[], "package":{"directory":"handoff"}, "synthesis":synthesis
            }),
        );
        assert_eq!(
            from_source.0,
            if kept { 0 } else { 10 },
            "{unit}: {}",
            from_source.1
        );
        assert_eq!(from_package.0, from_source.0, "{unit}: {}", from_package.1);
        assert_eq!(
            without_package_name(from_source.1.clone()),
            without_package_name(from_package.1),
            "{unit}"
        );
        let outcome = &from_source.1["synthesis"];
        assert_eq!(
            outcome["status"],
            if kept { "optimal" } else { "infeasible" },
            "{outcome}"
        );
        assert_eq!(outcome["certification"], "certified", "{outcome}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        if kept {
            assert_eq!(outcome["plan"]["length"], instances);
            assert_eq!(
                outcome["objective"]["value"],
                json!({"type":"integer", "value":instances.to_string()})
            );
            assert_eq!(
                outcome["plan"]["steps"][0]["delay"],
                json!({"type":"rational", "numerator":first_delay,"denominator":"1","unit":"s"})
            );
            assert_eq!(outcome["replay"]["outcome"], "reproduced");
        } else {
            assert!(outcome["plan"].is_null());
        }
    }
}
