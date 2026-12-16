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

/// The second operation must use the same timestamp after both positive
/// draws of the first operation. Distinct allowed stamps prove infeasibility.
#[test]
#[trace(
    "FR-1012-AC-19",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-2"
)]
fn a_weighted_dense_plan_preserves_the_common_delay_of_every_positive_draw() {
    common_native_clock_guard(true);
}

#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn a_weighted_source_plan_preserves_the_common_native_clock_guard() {
    common_native_clock_guard(false);
}

fn common_native_clock_guard(include_package: bool) {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            ready: Boolean;
            x: Clock;
            operation flip(ok: Boolean) modifies self.ready, self.mark {
                pre Unflipped { not self.ready };
                post Chosen { self.ready and ((ok and self.mark = 0) or (not ok and self.mark = 1)) };
            }
            operation go() modifies self.done {
                post Complete { self.done };
            }
        }
        population machines: Machine;
    "#;
    for (other, exit, status) in [(2, 0, "optimal"), (3, 10, "infeasible")] {
        let (directory, mut unit, models, mut synthesis) =
            timed_plan_request(model, "eventually[2 s,3 s] holds(c.done)", "on origin", 1);
        unit = unit.replace("Int[1,1]", "Int[2,2]").replace(
            "satisfies { true }",
            "minimize Reach.elapsed satisfies { Reach.final.done }",
        );
        unit = unit.replacen(
            "profile v",
            "profile ops_profile = \"filament.model.complete/v1\"; profile v",
            1,
        );
        unit.push_str(&format!(
            "\nrandom M::Machine::flip(ok) ~ {{ true: 1, false: 1 }};\n\
             pre Synchronized using ops_profile on M::Machine::go {{ self.ready and not self.done and \
               ((self.mark = 0 and self.x = 2 s) or (self.mark = 1 and self.x = {other} s)) }}",
        ));
        let snapshot_path = directory.path().join("initial.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        snapshot["populations"][0]["objects"][0]["fields"]["ready"] = json!({"boolean":false});
        std::fs::write(snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        synthesis["accounting"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let source_result = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
            }),
        );
        assert_eq!(source_result.0, exit, "{}", source_result.1);
        let outcome = &source_result.1["synthesis"];
        assert_eq!(outcome["status"], status, "{outcome}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        if exit == 0 {
            assert_eq!(
                outcome["plan"]["steps"][0]["operation"], "flip",
                "{outcome}"
            );
            assert_eq!(outcome["plan"]["steps"][1]["operation"], "go", "{outcome}");
            assert_eq!(outcome["objective"]["value"]["numerator"], "2", "{outcome}");
            assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
        } else {
            assert!(outcome["plan"].is_null(), "{outcome}");
        }
        if include_package {
            compile(directory.path(), &unit, json!({"models":models}));
            assert!(!directory.path().join("unit.native").exists());
            synthesis["i2"] = json!({"work_units":100_000_000_u64});
            let package_result = run(directory.path(), json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis
            }));
            assert_eq!(package_result.0, exit, "{}", package_result.1);
            assert_eq!(
                without_package_name(source_result.1),
                without_package_name(package_result.1),
            );
        }
    }
}

/// Use the original timed policy to constrain a shared delay after two draws.
#[test]
#[trace("FR-1012-AC-18", "FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn a_dense_policy_requires_one_schedule_for_every_weighted_history() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            operation flip(ok: Boolean) modifies self.done, self.mark {
                pre Unflipped { not self.done };
                post Chosen { self.done and ((ok and self.mark = 0) or (not ok and self.mark = 1)) };
            }
        }
        population machines: Machine;
    "#;
    for (right_through, right_at, expected_exit) in [(1, 2, 0), (2, 3, 10)] {
        let formula = format!(
            "(always[0 s,1 s] holds(not c.done) and eventually[2 s,2 s] holds(c.done and c.mark = 0)) \
             or (always[0 s,{right_through} s] holds(not c.done) \
                 and eventually[{right_at} s,{right_at} s] holds(c.done and c.mark = 1))",
        );
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(model, &formula, "on origin", 1);
        let unit = unit.replace("satisfies { true }", "satisfies { Reach.final.done }")
            + "\nrandom M::Machine::flip(ok) ~ { true: 1, false: 1 };";
        synthesis["accounting"] = json!({"work_units":100_000_000_u64});
        synthesis["i2"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(directory.path(), json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        }));
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let from_package = run(directory.path(), json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
        }));
        assert_eq!(from_source.0, expected_exit, "{}", from_source.1);
        assert_eq!(from_package.0, expected_exit, "{}", from_package.1);
        assert_eq!(
            without_package_name(from_source.1.clone()),
            without_package_name(from_package.1),
        );
        let outcome = &from_source.1["synthesis"];
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        if expected_exit == 0 {
            assert_eq!(outcome["status"], "optimal", "{outcome}");
            assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "2", "{outcome}");
            assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
        } else {
            assert_eq!(outcome["status"], "infeasible", "{outcome}");
            assert!(outcome["plan"].is_null(), "{outcome}");
        }
    }
}

/// The checker reads its own admitted clause and rejects a substitute claim.
#[test]
#[trace(
    "FR-1051-AC-4",
    "FR-1051-AC-16"
)]
fn an_independent_package_plan_check_binds_its_actual_declaration_and_policy_occurrence() {
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};

    use filament_exact::{Cancel, Origin, Role};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{
        plan_ledger::PlanLedger, ExpansionLimits, ModelSimulationRequest, PackageModelInput,
        PendingClauseForm, PendingPackageForm, PopulationUniverse, SubjectRunLimits,
    };
    use fsl_foundation::budget::Budget;
    use fsl_foundation::intake_limits::IntakeLimits;
    use fsl_package::{
        BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows, V2ReadLimits,
    };
    use fsl_replay::plan_certificate_transport::{
        CertificateKind, CertificateObjective, PlanCertificateCheckConfig, PlanCertificateTransport,
    };
    use fsl_replay::{
        check_plan_certificate, checked_subject, PlanCertificateCheckFailure,
        PlanCertificateCheckRequest, PlanCertificateCheckStop, PlanCertificateOutcome,
        PlanCertificateRule, PlanCertificateSelection,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::{document_reference, ObservationLimits};

    let (directory, _, models, _) = timed_plan_request(GO_MODEL, "holds(c.done)", "on origin", 1);
    let unit = r#"language "ix:native" edition "1-draft";
        profile v = "filament.value.complete/v1";
        profile t = "filament.temporal.infinite-trace/v1";
        model M = "test/plan-time";
        type Lengths = Int[0,0];
        temporal Reject using t over (c: M::Machine) clock "model-steps" on origin {
            always[0,0] holds(c.done)
        }
        temporal Admit using t over (c: M::Machine) clock "model-steps" on origin {
            always[0,0] holds(not c.done)
        }
        synthesis Reach using v grammar M::Machine domain Lengths satisfies { true };
    "#;
    compile(directory.path(), unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    let read = |file| std::fs::read(directory.path().join(file)).unwrap();
    let model = read("model.json");
    let packages = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let evidence = fsl_package::checked_package_evidence(&packages, &BTreeMap::new()).unwrap();
    let limits = V2ReadLimits::fixture();
    let mut native_join = limits.native_join_budget();
    let document = fsl_package::admit_checked_package_with_evidence(
        &read("handoff/checked-package.json"),
        &evidence,
        limits,
        &mut native_join,
    )
    .unwrap();
    let document = &document;
    let identities =
        ReadIdentityRows::read(&read("handoff/identities.json"), document, &mut native_join)
            .unwrap();
    let equality = ReadEqualityRows::read(&read("handoff/equality.json"), document).unwrap();
    let bare = BarePackage::new(document)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut native_join,
        )
        .unwrap();
    let other_binding = BarePackage::new(document);
    let cancel = Cancel::new();
    let normalization = ModelNormalizationLimits::default();
    let owner = PackageModelInput::of_with_native_budget(
        &bare,
        &packages,
        normalization,
        &cancel,
        Some(&mut native_join),
    )
    .unwrap()
    .with_reference_budget(Arc::new(Mutex::new(native_join)), IdentityLimits::default());
    let declaration = &document
        .claim_names()
        .unwrap()
        .iter()
        .find(|row| row.name.as_ref() == "Reach")
        .unwrap()
        .declaration;
    let clauses = document.temporal_clause_names().unwrap();
    let occurrence = |name| {
        let row = clauses
            .iter()
            .find(|row| row.name.as_ref() == name)
            .unwrap();
        let key = owner.prepare_node_key(&bare, &row.declaration).unwrap();
        (
            &row.declaration,
            OccurrenceKey::new(key, Origin::new(Role::new("claim"), row.occurrence)),
        )
    };
    let reject = occurrence("Reject");
    let admit = occurrence("Admit");
    let snapshot = read("initial.json");
    let start = document_reference(&snapshot).unwrap();
    let snapshots = BTreeMap::from([(start.clone(), snapshot)]);
    let scalar = filament_exact::ScalarLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 20,
        value_occurrences: 1 << 20,
        work_units: 10_000_000,
        result_units: 1 << 30,
        projection_bytes: 1 << 30,
    };
    let request = ModelSimulationRequest {
        input: owner.input(),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![start],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "test/plan-time".to_owned(),
                node: "ix://test/plan-time/machines".to_owned(),
            },
            keys: vec!["a".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization,
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: scalar,
            emit: EmitLimits::fixture(),
        },
    };
    let subject = checked_subject(&request, Vec::new()).unwrap();
    let check = |package, declaration, policies| {
        let ledger = PlanLedger::from_original_meter(
            filament_exact::Meter::new(scalar).with_cancel(cancel.clone()),
        );
        let transport = PlanCertificateTransport {
            kind: CertificateKind::Closure,
            objective: CertificateObjective::General,
            merges: false,
            config: PlanCertificateCheckConfig {
                min_length: 0,
                max_length: 0,
                max_state_key_bytes: 1 << 20,
                max_check_work: 1 << 20,
            },
            entries: Vec::new(),
        };
        check_plan_certificate(PlanCertificateCheckRequest {
            subject: &subject,
            selection: &PlanCertificateSelection::Package {
                package,
                declaration,
                policies,
            },
            ledger,
            transport,
            budget: Budget::from_settings(&IntakeLimits::default(), scalar, &cancel),
            cancel: &cancel,
            plan_value: None,
        })
    };
    assert_eq!(
        check(&bare, declaration, std::slice::from_ref(&reject)).unwrap(),
        PlanCertificateOutcome::Accepted,
    );
    assert_eq!(
        check(&bare, declaration, std::slice::from_ref(&admit)).unwrap(),
        PlanCertificateOutcome::Rejected {
            rule: PlanCertificateRule::Initial,
            entry: 0
        },
    );
    let wrong_binding = [(admit.0, reject.1.clone())];
    for (package, policies) in [
        (&other_binding, std::slice::from_ref(&reject)),
        (&bare, wrong_binding.as_slice()),
    ] {
        let original = check(package, declaration, policies).unwrap_err();
        assert!(
            matches!(&original,
                PlanCertificateCheckStop::NativeFailure(original) if matches!(original.as_ref(),
                    PlanCertificateCheckFailure::PackageInput(original) if matches!(original.as_ref(), PendingPackageForm::InvalidBinding)
                )
            ),
            "the original binding refusal is required"
        );
    }
    let wrong_claim = (
        reject.0,
        OccurrenceKey::new(
            reject.1.node().clone(),
            Origin::new(Role::new("claim"), u64::MAX),
        ),
    );
    let wrong_occurrence =
        check(&bare, declaration, std::slice::from_ref(&wrong_claim)).unwrap_err();
    assert!(
        matches!(wrong_occurrence, PlanCertificateCheckStop::NativeFailure(original)
        if matches!(original.as_ref(), PlanCertificateCheckFailure::PackagePolicy(original)
            if matches!(original.as_ref(), PendingClauseForm::Use(fsl_package::BareClauseFormRefusal::Use(
                fsl_package::occurrence_source::UseSourceRefusal::Source(
                    fsl_package::occurrence_source::OccurrenceSourceRefusal::UnknownOccurrence
                )
            )))))
    );
    let mut missing = declaration.clone();
    missing.ordinal = u64::MAX;
    let wrong_declaration = check(&bare, &missing, &[]).unwrap_err();
    assert!(
        matches!(wrong_declaration, PlanCertificateCheckStop::NativeFailure(original)
        if matches!(original.as_ref(), PlanCertificateCheckFailure::PackageInput(original)
            if matches!(original.as_ref(), PendingPackageForm::Preparation(_))))
    );
    let wrong_kind = check(&bare, reject.0, &[]).unwrap_err();
    assert!(
        matches!(wrong_kind, PlanCertificateCheckStop::NativeFailure(original)
        if matches!(original.as_ref(), PlanCertificateCheckFailure::PackageInput(original)
            if matches!(original.as_ref(), PendingPackageForm::PlanProjection(_))))
    );

    cancel.cancel(filament_exact::CancelCause::Requested);
    let cancelled = check(&bare, declaration, std::slice::from_ref(&reject)).unwrap_err();
    assert!(
        matches!(cancelled, PlanCertificateCheckStop::NativeFailure(original)
        if matches!(original.as_ref(), PlanCertificateCheckFailure::PackageInput(original)
            if matches!(original.as_ref(), PendingPackageForm::Preparation(original)
                if original.catalog() == (fsl_foundation::Code::Cancelled, Some("requested")))))
    );
}

/// Resolve the requested policy against the selected plan model before reading
/// any plan word. Retain the strict package reader's own malformed-row error.
#[test]
#[trace("FR-1012-AC-13")]
fn a_package_plan_preserves_the_original_policy_selection_and_malformed_row_refusals() {
    let model = GO_MODEL.replace(
        "population machines: Machine;",
        "population machines: Machine; population spares: Machine;",
    );
    let (directory, unit, mut models, mut synthesis) = timed_plan_request(
        &model,
        "eventually[0,1] holds(c.done)",
        "on origin",
        1,
    );
    let other_model = GO_MODEL.replace("test/plan-time", "test/foreign-plan-time");
    std::fs::write(
        directory.path().join("foreign.json"),
        crate::support::plan_model::compile(&other_model),
    )
    .unwrap();
    models.as_array_mut().unwrap().push(json!({
        "format":"semantic-ir/2.0.0", "source":source("foreign.json"),
    }));
    let unit = unit
        .replace("model M = \"test/plan-time\";", "model M = \"test/plan-time\"; model Other = \"test/foreign-plan-time\";")
        .replace("filament.temporal.timed/v1", "filament.temporal.infinite-trace/v1")
        .replace("time M dense unit s;", "")
        .replace("clock \"model-time\"", "clock \"model-steps\"")
        + r#"
        temporal Foreign using t over (c: Other::Machine) clock "model-steps" on origin {
            eventually[0,1] holds(c.done)
        }
    "#;
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let cases = [
        ("Missing", 20, "missing_declaration", "missing-name", "/request/synthesis/policy/0"),
        ("Foreign", 20, "ill_typed", "type-mismatch", "/request/synthesis/policy/0"),
        ("Policy", 22, "incomplete_population", "missing-required-artifact", "/request/synthesis/initial"),
    ];
    let mut source_refusals = Vec::new();
    for (policy, _, _, _, _) in cases {
        synthesis["policy"] = json!([policy]);
        source_refusals.push(run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
            }),
        ));
    }
    compile(directory.path(), &unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    for ((policy, expected_exit, code, cause, path), from_source) in cases.into_iter().zip(source_refusals) {
        synthesis["policy"] = json!([policy]);
        let from_package = run(
            directory.path(),
            json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
            }),
        );
        for (exit, original) in [from_source, from_package] {
            assert_eq!(exit, expected_exit, "{original}");
            assert_eq!(original["code"], code, "{original}");
            assert_eq!(original["cause"], cause, "{original}");
            super::names(&original, path);
            assert!(original.get("synthesis").is_none(), "{original}");
        }
    }
    let mut package: Value = serde_json::from_slice(
        &std::fs::read(directory.path().join("handoff/checked-package.json")).unwrap(),
    )
    .unwrap();
    package
        .as_object_mut()
        .unwrap()
        .remove("temporal_clause_names")
        .unwrap();
    std::fs::write(directory.path().join("bad-names.json"), package.to_string()).unwrap();
    synthesis["policy"] = json!(["Policy"]);
    let (exit, original) = run(
        directory.path(),
        json!({
            "models":models, "package":{"file":"bad-names.json"}, "synthesis":synthesis,
        }),
    );
    assert_eq!(exit, 20, "{original}");
    assert_eq!(original["stage"], "request", "{original}");
    assert_eq!(original["code"], "invalid_package", "{original}");
    assert_eq!(original["cause"], "invalid-value", "{original}");
    super::names(&original, "/request/package/temporal_clause_names");
    assert!(original.get("synthesis").is_none(), "{original}");
}

/// An empty native clock region leaves no word on which to read an atom.
/// A reachable region still reports the atom's original accounting stop.
#[test]
#[trace("FR-1012-AC-19")]
fn an_empty_native_delay_region_does_not_read_a_timed_policy_atom() {
    empty_native_delay_region(true);
}

#[test]
#[trace("FR-1012-AC-19")]
fn an_empty_source_delay_region_does_not_read_a_timed_policy_atom() {
    empty_native_delay_region(false);
}

fn empty_native_delay_region(include_package: bool) {
    let model = GO_MODEL
        .replace("mark: Int[0,1];", "mark: Int[0,1]; x: Clock;")
        .replace("pre Enabled { not self.done };", "");
    let atom = "holds(100 * 100 > 1 and c.done)";
    for (guard, expected) in [("self.x < 1 s and self.x > 2 s", 10), ("self.x = 2 s", 22)] {
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(&model, atom, "on origin", 1);
        synthesis["accounting"] = json!({"integer_bits": 12});
        let unit = unit.replacen(
            "profile v",
            "profile ops_profile = \"filament.model.complete/v1\"; profile v",
            1,
        ) + &format!(
            "\npre Enabled using ops_profile on M::Machine::go {{ not self.done and {guard} }}"
        );
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(directory.path(), json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
        }));
        let from_package = include_package.then(|| {
            compile(directory.path(), &unit, json!({"models":models}));
            assert!(!directory.path().join("unit.native").exists());
            run(directory.path(), json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis
            }))
        });
        for (exit, result) in std::iter::once(from_source).chain(from_package) {
            let outcome = &result["synthesis"];
            assert_eq!(exit, expected, "{guard}: {result}");
            if expected == 10 {
                assert_eq!(outcome["status"], "infeasible", "{outcome}");
                assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
            } else {
                assert_eq!(outcome["status"], "incomplete", "{outcome}");
                assert_eq!(outcome["cause"]["setting"], "accounting.integer_bits", "{outcome}");
            }
        }
    }
}

/// A discrete post-state reached only through an empty dense region cannot
/// contribute the accounting stop of a later invocation.
#[test]
#[trace("FR-1012-AC-19")]
fn an_impossible_dense_prefix_cannot_reach_a_later_stopped_contract() {
    impossible_native_dense_prefix(true);
}

#[test]
#[trace("FR-1012-AC-19")]
fn an_impossible_source_prefix_cannot_reach_a_later_stopped_contract() {
    impossible_native_dense_prefix(false);
}

fn impossible_native_dense_prefix(include_package: bool) {
    const MARK: &str = "9223372036854775807";
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,9223372036854775807];
            ready: Boolean;
            x: Clock;
            operation go() modifies self.done {
                post Gone { self.done };
            }
            operation engage() modifies self.done, self.ready {
                pre Ready { not self.done };
                post Engaged { self.done and self.ready };
            }
            operation finalize_step() modifies self.done {
                post Finished { not self.done };
            }
        }
        population machines: Machine;
    "#;
    for (clock_guard, reaches_accounting_stop) in [
        ("self.x < 1 s and self.x > 2 s", false),
        ("self.x < 1 s", true),
    ] {
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(model, "eventually[0 s,4 s] holds(c.ready)", "on origin", 1);
        synthesis["accounting"] = json!({"integer_bits": 63});
        let snapshot_path = directory.path().join("initial.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        let fields = &mut snapshot["populations"][0]["objects"][0]["fields"];
        fields["mark"] = json!({"integer":MARK});
        fields["ready"] = json!({"boolean":false});
        std::fs::write(snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        let unit = unit.replace("Int[1,1]", "Int[2,2]").replacen(
            "profile v",
            "profile ops_profile = \"filament.model.complete/v1\"; profile v",
            1,
        )
            + &format!(
                r#"
                pre GoClock using ops_profile on M::Machine::go {{
                    not self.done and {clock_guard}
                }}
                pre FinalizeReady using ops_profile on M::Machine::finalize_step {{
                    self.done and (self.ready or self.mark + self.mark > 0)
                }}
                "#,
            );
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis
            }),
        );
        let from_package = include_package.then(|| {
            compile(directory.path(), &unit, json!({"models":models}));
            assert!(!directory.path().join("unit.native").exists());
            run(directory.path(), json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis
            }))
        });

        let routes = std::iter::once(("source", from_source))
            .chain(from_package.map(|result| ("package", result)));
        for (route, (exit, result)) in routes {
            let outcome = &result["synthesis"];
            let context = format!("{route}, {clock_guard}: {result}");
            if reaches_accounting_stop {
                assert_eq!(exit, 22, "{context}");
                assert_eq!(outcome["status"], "incomplete", "{context}");
                assert_eq!(
                    outcome["cause"]["setting"],
                    "accounting.integer_bits",
                    "{context}"
                );
                assert_ne!(outcome["certificate"]["outcome"], "accepted", "{context}");
            } else {
                assert_eq!(exit, 0, "{context}");
                assert_eq!(outcome["status"], "optimal", "{context}");
                assert_eq!(outcome["certification"], "certified", "{context}");
                assert_eq!(outcome["certificate"]["outcome"], "accepted", "{context}");
                assert_eq!(outcome["replay"]["outcome"], "reproduced", "{context}");
                assert_eq!(outcome["plan"]["length"], 2, "{context}");
                assert_eq!(outcome["plan"]["steps"][0]["operation"], "engage", "{context}");
                assert_eq!(outcome["plan"]["steps"][1]["operation"], "finalize_step", "{context}");
            }
        }
    }
}

/// A package reads its authored affine objective at the exact optimal
/// endpoint and keeps an open endpoint distinct from a replayed witness.
#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn an_affine_dense_objective_keeps_the_same_exact_endpoint_in_a_strict_package() {
    for (formula, status, delay, witness, open) in [
        (
            "eventually[0 s,3 s] holds(c.done)",
            "optimal",
            ("2", "1"),
            "7",
            false,
        ),
        (
            "always[0 s,2 s] holds(not c.done) and eventually[0 s,3 s] holds(c.done)",
            "feasible",
            ("5", "2"),
            "8",
            true,
        ),
    ] {
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(GO_MODEL, formula, "on origin", 1);
        let unit = unit.replace(
            "satisfies { true }",
            "minimize Reach.elapsed * 2 + 3 s satisfies { \
             Reach.final.done and Reach.elapsed * 2 + 1 s >= 5 s }",
        );
        synthesis["i2"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
            }),
        );
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let from_package = run(
            directory.path(),
            json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
            }),
        );
        assert_eq!(from_source.0, 0, "{}", from_source.1);
        assert_eq!(from_package.0, 0, "{}", from_package.1);
        assert_eq!(
            without_package_name(from_source.1.clone()),
            without_package_name(from_package.1),
        );
        let outcome = &from_source.1["synthesis"];
        assert_eq!(outcome["status"], status, "{outcome}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
        assert_eq!(
            outcome["plan"]["steps"][0]["delay"]["numerator"], delay.0,
            "{outcome}"
        );
        assert_eq!(
            outcome["plan"]["steps"][0]["delay"]["denominator"], delay.1,
            "{outcome}"
        );
        assert_eq!(
            outcome["objective"]["value"]["numerator"], witness,
            "{outcome}"
        );
        if open {
            assert_eq!(outcome["bound"]["side"], "lower", "{outcome}");
            assert_eq!(outcome["bound"]["value"]["numerator"], "7", "{outcome}");
            assert_eq!(outcome["bound"]["attained"], false, "{outcome}");
        }
    }
}
