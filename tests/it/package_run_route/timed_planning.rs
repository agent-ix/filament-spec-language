// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same actual delayed plans and captured policy truth through both hosts.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{compile, run, source, without_package_name};

const GO_MODEL: &str = r#"language "ix:native" edition "1-draft";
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

fn timed_plan_request(
    model: &str,
    formula: &str,
    activation: &str,
    instances: usize,
) -> (tempfile::TempDir, String, Value, Value) {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        crate::support::plan_model::compile(model),
    )
    .unwrap();
    let objects: Vec<_> = (0..instances)
        .map(|index| {
            json!({"key":if index == 0 {"a"} else {"b"},
            "type":"ix://test/plan-time/Machine",
            "fields":{"done":{"boolean":false},"mark":{"integer":index.to_string()}}})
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
         profile timing = \"filament.temporal.complete/v1\"; \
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
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(GO_MODEL, formula, activation, instances);
        if instances > 1 {
            synthesis["accounting"] = json!({"work_units": 100_000_000_u64});
        }
        let from_source = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
            }),
        );
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let from_package = run(
            directory.path(),
            json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis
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

/// The alternatives require disjoint exact delays. Coverage retains both;
/// the later operation wins the default-length tie by its smaller delay.
#[trace("FR-1012-AC-18", "FR-1012-AC-20")]
#[test]
fn timed_delay_precedes_operation_order_with_disjoint_policy_alternatives() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            operation slow() modifies self.done, self.mark {
                pre SlowEnabled { not self.done };
                post SlowFinished { self.done and self.mark = 0 };
            }
            operation fast() modifies self.done, self.mark {
                pre FastEnabled { not self.done };
                post FastFinished { self.done and self.mark = 1 };
            }
        }
        population machines: Machine;
    "#;
    let formula = "(always[0 s,1 s] holds(not c.done) and eventually[2 s,2 s] holds(c.done and c.mark = 0)) \
        or (always[0 s,0 s] holds(not c.done) and eventually[1 s,1 s] holds(c.done and c.mark = 1))";
    let (directory, unit, models, synthesis) = timed_plan_request(model, formula, "on origin", 1);
    let from_source = run(
        directory.path(),
        json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
        }),
    );
    compile(directory.path(), &unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    let from_package = run(
        directory.path(),
        json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis
        }),
    );
    assert_eq!(from_source.0, 0, "{}", from_source.1);
    assert_eq!(from_package.0, 0, "{}", from_package.1);
    assert_eq!(
        without_package_name(from_source.1.clone()),
        without_package_name(from_package.1)
    );
    let outcome = &from_source.1["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{outcome}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
    assert_eq!(outcome["certification"], "certified", "{outcome}");
    assert_eq!(
        outcome["plan"]["steps"][0]["operation"], "fast",
        "{outcome}"
    );
    assert_eq!(
        outcome["plan"]["steps"][0]["delay"],
        json!({"type":"rational", "numerator":"1", "denominator":"1", "unit":"s"})
    );
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
}
/// A snapshot bound applies even though neither the plan goal nor a policy
/// reads the bounded population. The package route has no source file.
#[test]
#[trace("FR-1013-AC-2", "FR-1012-AC-12")]
fn an_unused_authored_plan_bound_refuses_the_same_source_and_package_snapshot() {
    let (directory, mut unit, models, mut synthesis) =
        timed_plan_request(GO_MODEL, "holds(c.done)", "on origin", 2);
    unit.push_str("\nbound MachineBound on M::machines [1]\n");
    // The selected synthesis has no policy or population read.
    synthesis.as_object_mut().unwrap().remove("policy");
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();

    let source_result = run(
        directory.path(),
        json!({
            "models":models,
            "program":{"source":source("unit.native")},
            "synthesis":synthesis
        }),
    );
    assert_eq!(source_result.0, 20, "{}", source_result.1);
    assert_eq!(source_result.1["code"], "cardinality_out_of_bound", "{}", source_result.1);
    assert_eq!(source_result.1["cause"], "above-maximum", "{}", source_result.1);
    compile(directory.path(), &unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    let package_result = run(
        directory.path(),
        json!({
            "models":models,
            "package":{"directory":"handoff"},
            "synthesis":synthesis
        }),
    );
    assert_eq!(package_result.0, 20, "{}", package_result.1);
    assert_eq!(package_result.1["code"], "cardinality_out_of_bound");
    assert_eq!(package_result.1["cause"], "above-maximum");
    assert!(package_result.1.get("synthesis").is_none());
}

/// The strict package's independent checker must see the dense successor
/// cells, and original replay must reject a native-valid delay that
/// violates the selected policy.
#[test]
#[trace("FR-755-AC-2", "FR-755-AC-4", "FR-1012-AC-17", "FR-1012-AC-18", "FR-1012-AC-20")]
fn a_strict_package_cannot_certify_a_missing_delay_cell_or_replay_the_wrong_delay() {
    use fsl_analyze::plan_search::PlanFault;
    use fsl_command::command::{run, RunRequest};

    for (deadline, baseline, demoted) in [(2, "optimal", "feasible"), (0, "infeasible", "incomplete")] {
        let formula = format!(
            "always[0 s,1 s] holds(not c.done) and eventually[{deadline} s,{deadline} s] holds(c.done)",
        );
        let (directory, unit, models, synthesis) = timed_plan_request(GO_MODEL, &formula, "on origin", 1);
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let request = json!({"models":models, "package":{"directory":"handoff"}, "synthesis":synthesis});
        let (_, control) = super::run(directory.path(), request);
        assert_eq!(control["synthesis"]["status"], baseline, "{control}");
        assert_eq!(control["synthesis"]["certificate"]["outcome"], "accepted", "{control}");

        let path = directory.path().join("request.json");
        let dropped = run(&RunRequest {
            plan_fault: Some(&PlanFault::DropSuccessor { entry: 1, successor: 0 }),
            ..RunRequest::new(&path, &crate::negotiation::Fr290)
        }).expect("a rejected proof still returns its plan outcome");
        let document: Value = serde_json::from_str(&dropped.value.to_string()).unwrap();
        let outcome = &document["synthesis"];
        assert_eq!(outcome["status"], demoted, "{document}");
        assert_eq!(outcome["certificate"]["outcome"], "rejected", "{document}");
        assert_eq!(outcome["certificate"]["rule"], "closure", "{document}");
        assert_eq!(outcome["certificate"]["entry"], 1, "{document}");

        if deadline == 2 {
            let result = run(&RunRequest {
                plan_fault: Some(&PlanFault::ReportPlan(vec!["go".to_owned()])),
                ..RunRequest::new(&path, &crate::negotiation::Fr290)
            });
            let failure = result.err().expect("delay zero is native-valid but violates the policy");
            let failure = failure.value().unwrap();
            assert_eq!(failure["cause"], "replay-failed", "{failure}");
            assert!(failure.get("synthesis").is_none(), "{failure}");
        }
    }
}

/// The original native identity ceiling reaches the actual long operation
/// constructor even when the snapshot and structural package read fit.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-20")]
fn a_strict_package_plan_keeps_the_original_operation_identity_refusal() {
    use fsl_command::command::{run, RequestOverrides, RunRequest};
    use fsl_foundation::Setting;

    let operation = "reach".repeat(512);
    let key = filament_checked::key::DeclarationKey {
        package: "test/plan-time".to_owned(),
        node: format!("ix://test/plan-time/Machine/{operation}"),
    };
    let required = fsl_eval::simulation::model::declaration_identity_text(&key).unwrap().len();
    let required = u64::try_from(required).unwrap();
    let ceiling = required - 1;
    let model = GO_MODEL.replace("operation go()", &format!("operation {operation}()"));
    let (directory, unit, models, mut synthesis) = timed_plan_request(&model, "holds(c.done)", "on origin", 1);
    synthesis.as_object_mut().unwrap().remove("policy");
    compile(directory.path(), &unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    let request = json!({"models":models, "package":{"directory":"handoff"}, "synthesis":synthesis});
    let (exit, control) = super::run(directory.path(), request);
    assert_eq!(exit, 0, "{control}");
    assert_eq!(control["synthesis"]["plan"]["steps"][0]["operation"], operation);

    let path = directory.path().join("request.json");
    let limits = std::collections::BTreeMap::from([(Setting::IdentityInputBytes, ceiling)]);
    let denial = run(&RunRequest {
        overrides: RequestOverrides { limits: Some(&limits), ..RequestOverrides::default() },
        ..RunRequest::new(&path, &crate::negotiation::Fr290)
    }).err().expect("the original operation identity requires precisely one more byte");
    let legacy = denial.value().unwrap();
    assert_eq!(legacy["code"], "stage_limit_exceeded", "{legacy}");
    assert_eq!(legacy["cause"], "input-bytes-exceeded", "{legacy}");
    let original = &legacy["details"];
    assert_eq!(original["setting"], "identity.input_bytes", "{legacy}");
    assert_eq!(original["bound"], ceiling.to_string(), "{legacy}");
    assert_eq!(original["site"], json!({"type":"operation"}), "{legacy}");
    assert_eq!(original["actual"], required.to_string(), "{legacy}");
    let bytes = fsl_command::outcome_format::outcome_document_bytes(&denial.outcome_document()).unwrap();
    let outcome: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(outcome["diagnostics"][0]["details"], *original, "{outcome}");
}

/// The default scalar allowance stays in force when the caller supplies no
/// override, including across native policy search, replay and checking.
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-19")]
fn a_two_instance_capture_keeps_the_original_default_work_denial() {
    let (directory, _, models, synthesis) = timed_plan_request(
        GO_MODEL,
        "capture n: Int[0,1] = q.mark; once[1 s,3 s] holds(c.mark = n)",
        "on each (q: M::Machine) when (q.done)",
        2,
    );
    let (exit, result) = run(directory.path(), json!({
        "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
    }));
    let outcome = &result["synthesis"];
    assert_eq!(exit, 22, "{result}");
    assert_eq!(outcome["status"], "incomplete", "{result}");
    assert_eq!(outcome["cause"], json!({"type":"limit-reached", "limit":"work_units",
        "setting":"accounting.work_units", "value":1000000}));
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{result}");
    assert_eq!(outcome["certification"], "uncertified", "{result}");
}
