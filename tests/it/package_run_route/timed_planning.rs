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

#[test]
#[trace("TC-3019", "FR-1039-AC-23")]
fn a_package_plan_with_no_identity_witness_names_the_handoff() {
    let (directory, mut unit, models, mut synthesis) =
        timed_plan_request(GO_MODEL, "holds(c.done)", "on origin", 1);
    unit.push_str("\nenum Mode { On, Off }\n");
    synthesis.as_object_mut().unwrap().remove("policy");
    compile(directory.path(), &unit, json!({"models":models}));

    let (exit, refusal) = run(directory.path(), json!({
        "models":models,
        "package":{"file":"handoff/checked-package.json", "equality":"handoff/equality.json"},
        "synthesis":synthesis,
    }));
    assert_eq!(exit, 20, "{refusal}");
    assert_eq!(refusal["code"], "invalid_package");
    assert_eq!(refusal["cause"], "missing-file");
    assert_eq!(refusal["stage"], "request");
    assert_eq!(refusal["details"]["path"], "/request/package");
    let message = refusal["message"].as_str().unwrap();
    assert!(message.contains("identities.json"), "{message}");
    assert!(message.contains("package.directory"), "{message}");
    assert!(refusal.get("synthesis").is_none());

    let (exit, outcome) = run(directory.path(), json!({
        "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
    }));
    assert_eq!(exit, 0, "{outcome}");
    assert_eq!(outcome["synthesis"]["certification"], "certified");
    assert_eq!(outcome["synthesis"]["plan"]["length"], 1);
}



/// A snapshot bound applies even though neither the plan goal nor a policy
/// reads the bounded population. The package route has no source file.
#[test]
#[trace("FR-1013-AC-2")]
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
/// violates the original goal.
#[test]
#[trace("FR-755-AC-2", "FR-755-AC-4", "FR-1012-AC-18")]
fn a_strict_package_rejects_a_missing_geometric_cell_or_a_wrong_delay() {
    use fsl_analyze::plan_search::PlanFault;
    use fsl_command::command::{run, RunRequest};

    for (deadline, baseline, demoted) in [(2, "optimal", "feasible"), (0, "infeasible", "incomplete")] {
        let formula = format!(
            "always[0 s,1 s] holds(not c.done) and eventually[{deadline} s,{deadline} s] holds(c.done)",
        );
        let (directory, unit, models, mut synthesis) = timed_plan_request(GO_MODEL, &formula, "on origin", 1);
        let unit = unit.replace("satisfies { true }", &format!(
            "satisfies {{ Reach.final.done and Reach.elapsed >= 1 s and Reach.elapsed = {deadline} s }}"
        ));
        synthesis.as_object_mut().unwrap().remove("policy");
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
            let failure = result.err().expect("delay zero is native-valid but violates the goal");
            let failure = failure.value().unwrap();
            assert_eq!(failure["cause"], "replay-failed", "{failure}");
            assert!(failure.get("synthesis").is_none(), "{failure}");
        }
    }
}

/// The original native identity ceiling reaches the actual long operation
/// constructor even when the snapshot and structural package read fit.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7")]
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



/// The second operation must use the same timestamp after both positive
/// draws of the first operation. Disjoint guards prove infeasibility.
#[test]
#[trace(
    "FR-755-AC-2",
    "FR-1012-AC-18",
    "FR-1012-AC-19",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-2"
)]
fn a_weighted_dense_plan_preserves_the_common_delay_of_every_positive_draw() {
    common_native_clock_guard(true);
}

#[test]
#[trace(
    "FR-755-AC-2",
    "FR-1012-AC-18",
    "FR-1012-AC-19",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-2"
)]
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
        synthesis.as_object_mut().unwrap().remove("policy");
        unit = unit.replacen(
            "profile v",
            "profile ops_profile = \"filament.model.complete/v1\"; profile v",
            1,
        );
        unit.push_str(&format!(
            "\nrandom M::Machine::flip(ok) ~ {{ true: 1, false: 1 }};\n\
             pre Synchronized using ops_profile on M::Machine::go {{ self.ready and not self.done and \
               ((self.mark = 0 and self.x <= 2 s) or (self.mark = 1 and self.x >= {other} s)) }}",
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
            assert_removed_weighted_overlap_refuses(directory.path());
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
            if exit == 0 {
                assert_removed_weighted_overlap_refuses(directory.path());
            }
        }
    }
}

fn assert_removed_weighted_overlap_refuses(directory: &std::path::Path) {
    use fsl_analyze::plan_search::PlanFault;
    use fsl_command::command::{run, RunRequest};

    let path = directory.join("request.json");
    // The first action has one prefix cell. Its single successor is the
    // common boundary where both positive histories enable the second action.
    let dropped = run(&RunRequest {
        plan_fault: Some(&PlanFault::DropSuccessor { entry: 1, successor: 0 }),
        ..RunRequest::new(&path, &crate::negotiation::Fr290)
    })
    .expect("the replayed best survives rejection of its incomplete closure");
    let document: Value = serde_json::from_str(&dropped.value.to_string()).unwrap();
    let outcome = &document["synthesis"];
    assert_eq!(outcome["status"], "feasible", "{outcome}");
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
    assert_eq!(outcome["certificate"]["outcome"], "rejected", "{outcome}");
    assert_eq!(outcome["certificate"]["rule"], "closure", "{outcome}");
    assert_eq!(outcome["certificate"]["entry"], 1, "{outcome}");
}



/// The checker reads its own admitted clause and rejects a substitute claim.
#[test]
#[trace(
    "FR-1051-AC-4",
    "FR-1051-AC-16",
    "FR-1012-AC-21"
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
        profile unsupported = "filament.temporal.timed/v1";
        profile timing = "filament.temporal.complete/v1";
        model M = "test/plan-time";
        dimension Time;
        unit s : Time = rational(1,1);
        time M dense unit s;
        type Lengths = Int[0,0];
        temporal Reject using t over (c: M::Machine) clock "model-steps" on origin {
            always[0,0] holds(c.done)
        }
        temporal Admit using t over (c: M::Machine) clock "model-steps" on origin {
            always[0,0] holds(not c.done)
        }
        temporal Unsupported using unsupported over (c: M::Machine) clock "model-time" on origin {
            always[0 s,1 s] holds(not c.done)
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
    let unsupported = occurrence("Unsupported");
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
            evaluation_live_occurrences: 1_048_576,
            accounting_work_units: 1_000_000,
            meter: scalar,
            emit: EmitLimits::fixture(),
        },
    };
    let subject = checked_subject(&request, Vec::new()).unwrap();
    check_package_plan_replay_custody(&request);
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
    let timed_stop = check(&bare, declaration, std::slice::from_ref(&unsupported)).unwrap_err();
    let PlanCertificateCheckStop::NativeFailure(timed_stop) = timed_stop else {
        panic!("the independent checker must refuse the timed policy");
    };
    assert!(matches!(
        timed_stop.as_ref(),
        PlanCertificateCheckFailure::NativePolicy(
            fsl_eval::automaton::PolicyStateError::Automaton(
                fsl_eval::automaton::AutomatonError::ProfileNotTranslated {
                    profile: filament_checked::model::temporal::TemporalProfile::Timed,
                }
            )
        )
    ), "{timed_stop:?}");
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
        synthesis.as_object_mut().unwrap().remove("policy");
        synthesis["accounting"] = json!({"integer_bits": 63});
        let snapshot_path = directory.path().join("initial.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        let fields = &mut snapshot["populations"][0]["objects"][0]["fields"];
        fields["mark"] = json!({"integer":MARK});
        fields["ready"] = json!({"boolean":false});
        std::fs::write(snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        let unit = unit.replace("Int[1,1]", "Int[2,2]")
            .replace("satisfies { true }", "satisfies { Reach.final.ready }").replacen(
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
fn a_geometric_affine_objective_keeps_its_endpoint_in_a_strict_package() {
    for (comparison, status, delay, witness, open) in [
        (
            ">=",
            "optimal",
            ("2", "1"),
            "7",
            false,
        ),
        (
            ">",
            "feasible",
            ("5", "2"),
            "8",
            true,
        ),
    ] {
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(GO_MODEL, "holds(c.done)", "on origin", 1);
        let unit = unit.replace(
            "satisfies { true }",
            &format!("minimize Reach.elapsed * 2 + 3 s satisfies {{ \
             Reach.final.done and Reach.elapsed * 2 + 1 s {comparison} 5 s and Reach.elapsed <= 3 s }}"),
        );
        synthesis.as_object_mut().unwrap().remove("policy");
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

#[test]
#[trace("FR-1012-AC-20")]
fn one_step_timed_plans_order_the_delay_before_the_operation() {
    use fsl_analyze::plan_search::PlanFault;
    use fsl_command::command::RunRequest;

    let model = GO_MODEL.replace("operation go()", "x: Clock; operation earlier()")
        .replace("post Finished { self.done };\n            }", r#"post Finished { self.done };
            }
            operation later() modifies self.done {
                pre LaterEnabled { not self.done };
                post LaterFinished { self.done };
            }"#);
    let (directory, unit, models, mut synthesis) =
        timed_plan_request(&model, "holds(c.done)", "on origin", 1);
    let unit = unit.replacen("profile v", "profile guards = \"filament.model.complete/v1\"; profile v", 1)
        .replace("satisfies { true }", "satisfies { Reach.final.done and (Reach.elapsed = 2 s or Reach.elapsed = 1 s) }")
        + r#"
        pre EarlyDelay using guards on M::Machine::earlier { self.x = 2 s }
        pre LateDelay using guards on M::Machine::later { self.mark = 0 and self.x = 1 s }
        "#;
    synthesis.as_object_mut().unwrap().remove("policy");
    synthesis["i2"] = json!({"work_units":100_000_000_u64});
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let snapshot = directory.path().join("initial.json");
    let initial = std::fs::read(&snapshot).unwrap();
    let mut earlier_only: Value = serde_json::from_slice(&initial).unwrap();
    earlier_only["populations"][0]["objects"][0]["fields"]["mark"] = json!({"integer":"1"});

    for package in [false, true] {
        let input = if package {
            compile(directory.path(), &unit, json!({"models": models}));
            assert!(!directory.path().join("unit.native").exists());
            json!({"package": {"directory": "handoff"}})
        } else {
            json!({"program": {"source": source("unit.native")}})
        };
        let mut request = json!({"models": models, "synthesis": synthesis});
        request.as_object_mut().unwrap().extend(input.as_object().unwrap().clone());
        let (exit, document) = run(directory.path(), request.clone());
        let outcome = &document["synthesis"];
        assert_eq!(exit, 0, "{document}");
        assert_eq!(outcome["status"], "optimal", "{outcome}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        assert_eq!(outcome["plan"]["length"], 1, "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["operation"], "later", "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "1", "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["delay"]["denominator"], "1", "{outcome}");
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");

        // Each alternative is independently required to close the initial node.
        let path = directory.path().join("request.json");
        for successor in [0, 1] {
            let fault = PlanFault::DropSuccessor { entry: 0, successor };
            let stopped = fsl_command::command::run(&RunRequest {
                plan_fault: Some(&fault),
                ..RunRequest::new(&path, &crate::negotiation::Fr290)
            }).unwrap();
            let document: Value = serde_json::from_str(&stopped.value.to_string()).unwrap();
            let certificate = &document["synthesis"]["certificate"];
            assert_eq!(certificate["outcome"], "rejected", "{document}");
            assert_eq!(certificate["rule"], "closure", "{document}");
            assert_eq!(certificate["entry"], 0, "{document}");
        }

        // Restrict the same model to the other goal arm through its native
        // precondition. Losing either disjunct changes a winning plan.
        std::fs::write(&snapshot, serde_json::to_vec(&earlier_only).unwrap()).unwrap();
        let (exit, document) = run(directory.path(), request);
        let outcome = &document["synthesis"];
        assert_eq!(exit, 0, "{document}");
        assert_eq!(outcome["status"], "optimal", "{outcome}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
        assert_eq!(outcome["plan"]["length"], 1, "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["operation"], "earlier", "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "2", "{outcome}");
        assert_eq!(outcome["plan"]["steps"][0]["delay"]["denominator"], "1", "{outcome}");
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{outcome}");
        std::fs::write(&snapshot, &initial).unwrap();
    }
}

#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-19")]
fn a_wide_strict_endpoint_admits_the_midpoint_at_its_integer_bit_limit() {
    let model = GO_MODEL.replace("operation go()", "x: Clock; operation go()");
    let (directory, unit, models, mut synthesis) =
        timed_plan_request(&model, "holds(c.done)", "on origin", 1);
    let unit = unit.replacen("profile v", "profile guards = \"filament.model.complete/v1\"; profile v", 1)
        .replace("satisfies { true }", "minimize Reach.elapsed satisfies { Reach.final.done }")
        + r#"
        pre StrictDelay using guards on M::Machine::go { self.x > 170141183460469231731687303715884105729 s }
        "#;
    synthesis.as_object_mut().unwrap().remove("policy");
    synthesis["i2"] = json!({"work_units":100_000_000_u64});
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();

    for package in [false, true] {
        let input = if package {
            compile(directory.path(), &unit, json!({"models": models}));
            assert!(!directory.path().join("unit.native").exists());
            json!({"package": {"directory": "handoff"}})
        } else {
            json!({"program": {"source": source("unit.native")}})
        };
        // The 129-bit midpoint must pass a direct DBM addition during
        // witness closure. That addition's declared allowance is 130 bits.
        // Confirm the same independently accepted replay at the exact
        // boundary and under the larger caller allowance.
        for bits in [512, 130, 129, 128] {
            synthesis["accounting"] = json!({"integer_bits": bits});
            let mut request = json!({"models": models, "synthesis": synthesis});
            request.as_object_mut().unwrap().extend(input.as_object().unwrap().clone());
            let (exit, document) = run(directory.path(), request);
            let outcome = &document["synthesis"];
            if bits >= 130 {
                assert_eq!(exit, 0, "{document}");
                assert_eq!(outcome["status"], "feasible", "{outcome}");
                assert_eq!(outcome["certificate"]["outcome"], "accepted", "{outcome}");
                assert_eq!(outcome["bound"]["attained"], false, "{outcome}");
                assert_eq!(outcome["bound"]["value"]["numerator"], "170141183460469231731687303715884105729", "{outcome}");
                assert_eq!(outcome["bound"]["value"]["denominator"], "1", "{outcome}");
            } else {
                assert_eq!(exit, 22, "{document}");
                assert_eq!(outcome["status"], "incomplete", "{outcome}");
                assert_eq!(outcome["cause"], json!({
                    "type": "limit-reached", "limit": "integer_bits",
                    "setting": "accounting.integer_bits", "value": bits,
                }), "{outcome}");
                assert!(outcome["bound"].is_null() && outcome["certificate"].is_null(), "{outcome}");
            }
            assert_eq!(outcome["explored"]["states"], 2, "{outcome}");
            if bits >= 130 {
                assert_eq!(outcome["plan"]["length"], 1, "{outcome}");
                assert_eq!(outcome["plan"]["steps"][0]["operation"], "go", "{outcome}");
                assert_eq!(outcome["replay"], json!({"outcome": "reproduced", "steps": 1}), "{outcome}");
                assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "340282366920938463463374607431768211459", "{outcome}");
                assert_eq!(outcome["plan"]["steps"][0]["delay"]["denominator"], "2", "{outcome}");
                assert_eq!(outcome["objective"]["value"], outcome["plan"]["steps"][0]["delay"], "{outcome}");
            } else {
                assert!(outcome["plan"].is_null() && outcome["replay"].is_null(), "{outcome}");
            }
        }
    }
}

#[test]
#[trace("FR-1012-AC-21")]
fn uncovered_policy_forms_refuse_before_source_or_package_planning() {
    use fsl_eval::automaton::AutomatonError;

    let timed_forms = [
        (
            "eventually[0 s,2 s] always[1 s,1 s] holds(c.done)",
            "on origin",
            Some(AutomatonError::RepeatedPunctualInterval),
        ),
        (
            "once[1 s,2 s] eventually[0 s,1 s] holds(c.done)",
            "on each (q: M::Machine) when (q.done)",
            Some(AutomatonError::PastOverFuture),
        ),
        ("always[0 s,1 s] holds(c.done)", "on origin", None),
    ];
    for (time, forms) in [
        ("dense unit s", &timed_forms[..]),
        ("tick M::Machine::go period 2 s unit s", &timed_forms[1..]),
    ] {
        for &(formula, activation, expected) in forms {
            for length in [0, 1] {
                let (directory, unit, models, mut synthesis) =
                    timed_plan_request(GO_MODEL, formula, activation, 1);
                let unit = unit.replacen("profile v", "profile invariants = \"filament.model.complete/v1\"; profile v", 1)
                    .replace("time M dense unit s", &format!("time M {time}"))
                    .replace("Int[1,1]", &format!("Int[{length},{length}]"))
                    + r#"
                    invariant InitialDone using invariants on M::Machine at current { self.done }
                    "#;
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
                for (exit, document) in [from_source, from_package] {
                    let context = format!("{time}, length {length}, {formula}: {document}");
                    if expected.is_some() {
                        assert_eq!(exit, 21, "{context}");
                        assert_eq!(document["code"], "unsupported_construct", "{context}");
                        assert_eq!(document["cause"], "not-yet-implemented", "{context}");
                        super::names(&document, "/request/synthesis/policy/0");
                        assert!(document["synthesis"].is_null(), "{context}");
                    } else {
                        assert_eq!(exit, 10, "{context}");
                        assert_eq!(document["synthesis"]["status"], "infeasible", "{context}");
                        assert_eq!(
                            document["synthesis"]["certificate"]["outcome"],
                            "accepted",
                            "{context}"
                        );
                    }
                }
                directly_check_policy_admission(directory.path(), &unit, length, expected);
            }
        }
    }
}

#[test]
#[trace("FR-1012-AC-22", "FR-1012-AC-23")]
fn fixed_tick_and_counted_plan_policy_words_agree_on_both_routes() {
    let tick = "time M tick M::Machine::go period 2 s unit s";
    for (time, profile, clock, length, activation, formula, expected) in [
        (tick, "filament.temporal.timed/v1", "model-time", 0, "on origin", "eventually[2 s,2 s] holds(not c.done)", "optimal"),
        (tick, "filament.temporal.timed/v1", "model-time", 0, "on origin", "eventually[1 s,1 s] holds(not c.done)", "infeasible"),
        (tick, "filament.temporal.timed/v1", "model-time", 0, "on each (q: M::Machine)", "eventually(0 s,2 s] holds(not c.done)", "optimal"),
        ("time M dense unit s", "filament.temporal.event-position.false-extension/v1", "model-steps", 0, "on origin", "once[1,1] (not holds(not c.done))", "optimal"),
        ("time M dense unit s", "filament.temporal.event-position.false-extension/v1", "model-steps", 1, "on each (q: M::Machine) when (q.done)", "capture e: Boolean = q.done; always[1,2] (once[1,1] holds(c.done = e) and eventually[1,1] holds(c.done))", "optimal"),
        ("time M dense unit s", "filament.temporal.event-position.false-extension/v1", "model-steps", 1, "on each (q: M::Machine) when (q.done)", "capture e: Boolean = q.done; always[0,2] (once[1,1] holds(c.done = e) and eventually[1,1] holds(c.done))", "infeasible"),
    ] {
        let (directory, unit, models, mut synthesis) = timed_plan_request(GO_MODEL, formula, activation, 1);
        let unit = unit.replace("filament.temporal.timed/v1", profile)
            .replace("time M dense unit s", time)
            .replace("model-time", clock)
            .replace("Int[1,1]", &format!("Int[{length},{length}]"));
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
        for (exit, document) in [from_source, from_package] {
            assert_eq!(exit, if expected == "infeasible" { 10 } else { 0 }, "{formula}: {document}");
            assert_eq!(document["synthesis"]["status"], expected, "{formula}: {document}");
            assert_eq!(document["synthesis"]["certificate"]["outcome"], "accepted", "{document}");
        }
    }
}

#[test]
#[trace("FR-1012-AC-23")]
fn tick_each_cannot_skip_the_only_bad_costamped_activation() {
    let model = GO_MODEL.replace("        }\n        population", r#"
            operation tick() modifies self.mark {
                pre Waiting { self.done and self.mark = 0 };
                post Ticked { self.mark = 1 };
            }
        }
        population"#);
    let formula = "capture e: Boolean = q.done and q.mark = 0; once[2 s,2 s] holds((c.done and c.mark = 0) = e)";
    for (activation, expected) in [
        ("on each (q: M::Machine) when (q.done)", "infeasible"),
        ("on each (q: M::Machine) when (q.done and q.mark = 1)", "optimal"),
    ] {
        let (directory, unit, models, mut synthesis) = timed_plan_request(&model, formula, activation, 1);
        let unit = unit.replace("time M dense unit s", "time M tick M::Machine::tick period 2 s unit s")
            .replace("Int[1,1]", "Int[2,2]")
            .replace("satisfies { true }", "satisfies { Reach.elapsed = 2 s }");
        synthesis["i2"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(directory.path(), json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        }));
        compile(directory.path(), &unit, json!({"models":models}));
        let from_package = run(directory.path(), json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
        }));
        for (exit, document) in [from_source, from_package] {
            assert_eq!(exit, if expected == "infeasible" { 10 } else { 0 }, "{activation}: {document}");
            assert_eq!(document["synthesis"]["status"], expected, "{activation}: {document}");
            assert_eq!(document["synthesis"]["certificate"]["outcome"], "accepted", "{document}");
            if expected == "optimal" {
                let steps = document["synthesis"]["plan"]["steps"].as_array().unwrap();
                assert_eq!(steps.len(), 2, "{document}");
                for (step, operation) in steps.iter().zip(["go", "tick"]) {
                    assert_eq!(step["operation"], operation);
                    assert_eq!(step["delay"]["numerator"], "0");
                }
            }
        }
    }
}

#[test]
fn counted_model_clock_admission_does_not_supply_a_foreign_or_external_clock() {
    let (directory, unit, models, synthesis) =
        timed_plan_request(GO_MODEL, "always[0,1] holds(not c.done)", "on origin", 1);
    let counted = unit.replace("filament.temporal.timed/v1", "filament.temporal.event-position.false-extension/v1")
        .replace("model-time", "model-steps");
    std::fs::write(directory.path().join("unit.native"), &counted).unwrap();
    let (exit, document) = run(directory.path(), json!({
        "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        "clocks":{"model-steps":{"kind":"event_position","sequence_authority":"foreign"}},
    }));
    assert_eq!(exit, 20, "{document}");
    assert_eq!(document["code"], "invalid-request", "{document}");
    super::names(&document, "clocks");

    let foreign = counted.replace("clock \"model-steps\"", "clock \"foreign\"");
    std::fs::write(directory.path().join("unit.native"), foreign).unwrap();
    let (exit, document) = run(directory.path(), json!({
        "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
    }));
    assert_eq!(exit, 21, "{document}");
    assert_eq!(document["code"], "unsupported_construct", "{document}");
    assert_eq!(document["cause"], "declaration-form", "{document}");
    assert_eq!(document["stage"], "check", "{document}");
    assert!(document["message"].as_str().is_some_and(|message|
        message.contains("the clock of a model claim is `model-steps` or `model-time`")), "{document}");
    assert!(document["synthesis"].is_null(), "{document}");
}
/// Different positive idle delays can hit or skip the same punctual window.
/// Infinite positions with a bounded time sum supply no admissible tail.
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-24")]
fn dense_plan_policies_quantify_over_every_divergent_idle_continuation() {
    for (length, activation, formula, expected) in [
        (
            0,
            "on origin",
            "always[1 half,1 half] holds(c.done)",
            "infeasible",
        ),
        (
            0,
            "on origin",
            "eventually[2 s,2 s] holds(not c.done)",
            "infeasible",
        ),
        (
            0,
            "on origin",
            "always[0 s,1 s] holds(not c.done)",
            "optimal",
        ),
        (
            1,
            "on origin",
            "always[0 s,1 s] holds(not c.done) and eventually[2 s,2 s] holds(c.done)",
            "optimal",
        ),
        (
            1,
            "on each (q: M::Machine) when (q.done)",
            "capture e: Boolean = q.done; always[0 s,1 s] holds(c.done = e)",
            "optimal",
        ),
        (
            1,
            "on each (q: M::Machine) when (q.done)",
            "capture e: Boolean = q.done; always[0 s,1 s] (once[0 s,1 s] holds(c.done = e) and holds(c.done))",
            "optimal",
        ),
        (
            0,
            "on origin",
            "eventually(3 s,*) holds(not c.done)",
            "optimal",
        ),
    ] {
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(GO_MODEL, formula, activation, 1);
        let unit = unit
            .replace("time M dense unit s;", "unit half : Time = rational(1,2) * s; time M dense unit s;")
            .replace("Int[1,1]", &format!("Int[{length},{length}]"));
        synthesis["accounting"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
            }),
        );
        assert_eq!(
            from_source.0,
            if expected == "infeasible" { 10 } else { 0 },
            "{formula}: {}", from_source.1
        );
        compile(directory.path(), &unit, json!({"models":models}));
        let from_package = run(
            directory.path(),
            json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
            }),
        );
        for (exit, document) in [from_source, from_package] {
            assert_eq!(
                exit,
                if expected == "infeasible" { 10 } else { 0 },
                "{formula}: {document}"
            );
            assert_eq!(
                document["synthesis"]["status"], expected,
                "{formula}: {document}"
            );
            assert_eq!(
                document["synthesis"]["certificate"]["outcome"], "accepted",
                "{document}"
            );
            if length == 1 && activation == "on origin" {
                let step = &document["synthesis"]["plan"]["steps"][0];
                assert_eq!(step["delay"]["numerator"], "2", "{document}");
                assert_eq!(step["delay"]["denominator"], "1", "{document}");
                assert_eq!(
                    document["synthesis"]["replay"]["outcome"], "reproduced",
                    "{document}"
                );
            }
        }
    }
}
#[test]
fn dense_plan_guard_capture_and_atom_cannot_read_physical_clock_values() {
    let model = GO_MODEL.replace("done: Boolean;", "done: Boolean; age: Clock;");
    for (activation, formula) in [
        ("on origin", "holds(c.age >= 1 s)"),
        (
            "on each (q: M::Machine) when (q.age >= 1 s)",
            "holds(not c.done)",
        ),
        (
            "on origin",
            "capture e: Quantity<s> = c.age; holds(e >= 1 s)",
        ),
    ] {
        let (directory, unit, models, synthesis) =
            timed_plan_request(&model, formula, activation, 1);
        let unit = unit.replace("Int[1,1]", "Int[0,0]");
        std::fs::write(directory.path().join("unit.native"), unit).unwrap();
        let (exit, result) = run(
            directory.path(),
            json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
            }),
        );
        assert_eq!(exit, 20, "{formula}: {result}");
        assert_eq!(result["stage"], "check", "{result}");
        assert_eq!(result["code"], "ill_typed", "{result}");
        assert_eq!(result["cause"], "type-mismatch", "{result}");
        assert!(result["message"].as_str().is_some_and(|message| message.contains("has no field `age`")), "{result}");
        assert!(result["synthesis"].is_null(), "{result}");
    }
}
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-24")]
fn dense_policy_requires_an_admitted_idle_tail_after_the_actual_final_state() {
    let model = GO_MODEL.replace("done: Boolean;", "done: Boolean; age: Clock;");
    let (directory, unit, models, mut synthesis) = timed_plan_request(
        &model,
        "always[0 s,1 s] holds(not c.done) and eventually[2 s,2 s] holds(c.done)",
        "on origin",
        1,
    );
    let unit = unit.replace("satisfies { true }", "satisfies { Reach.final.done }")
        + "\ntime invariant Bounded when { self.done } { self.age <= 3 s }\n";
    synthesis["i2"] = json!({"work_units":100_000_000_u64});
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let from_source = run(
        directory.path(),
        json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        }),
    );
    compile(directory.path(), &unit, json!({"models":models}));
    let from_package = run(
        directory.path(),
        json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
        }),
    );
    for (exit, document) in [from_source, from_package] {
        assert_eq!(exit, 10, "{document}");
        assert_eq!(document["synthesis"]["status"], "infeasible", "{document}");
        assert_eq!(
            document["synthesis"]["certificate"]["outcome"], "accepted",
            "{document}"
        );
    }
}

fn directly_check_policy_admission(
    directory: &std::path::Path,
    unit: &str,
    length: u64,
    expected: Option<fsl_eval::automaton::AutomatonError>,
) {
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};

    use filament_exact::{Cancel, Meter, Origin, Role};
    use filament_semantic_value::{identity_limits::IdentityLimits, provenance::OccurrenceKey};
    use fsl_eval::automaton::PolicyStateError;
    use fsl_eval::simulation::model::{
        plan_ledger::PlanLedger, ExpansionLimits, ModelCheckInput, ModelSimulationRequest,
        PackageModelInput, PopulationUniverse, SubjectRunLimits,
    };
    use fsl_foundation::{budget::Budget, intake_limits::IntakeLimits, SourceIdentity};
    use fsl_package::{BarePackage, BareSupply, EmitLimits, ReadEqualityRows, ReadIdentityRows, V2ReadLimits};
    use fsl_replay::{
        check_plan_certificate, checked_subject, PlanCertificateCheckFailure,
        PlanCertificateCheckRequest, PlanCertificateCheckStop, PlanCertificateOutcome,
        PlanCertificateSelection, SourcePlanSelection,
    };
    use fsl_replay::plan_certificate_transport::{
        CertificateKind, CertificateObjective, PlanCertificateCheckConfig, PlanCertificateTransport,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::{document_reference, ObservationLimits};

    let read = |file| std::fs::read(directory.join(file)).unwrap();
    let model = read("model.json");
    let packages = fsl_model_intake::package_input([model.as_slice()]).unwrap();
    let checked = crate::support::front_end::checked(
        SourceIdentity::new("test", "excluded-plan-policy"), "unit.native", unit.as_bytes(),
        &packages, &fsl_replay::spine::DependencyInput::default(),
    ).unwrap();
    let package = checked.package();
    let source_declaration = &package.checker_record().syntheses()[0];
    let source_policy = &package.checked().temporal_clauses()[0];
    let evidence = fsl_package::checked_package_evidence(&packages, &BTreeMap::new()).unwrap();
    let limits = V2ReadLimits::fixture();
    let mut join = limits.native_join_budget();
    let document = fsl_package::admit_checked_package_with_evidence(
        &read("handoff/checked-package.json"), &evidence, limits, &mut join,
    ).unwrap();
    let identities = ReadIdentityRows::read(&read("handoff/identities.json"), &document, &mut join).unwrap();
    let equality = ReadEqualityRows::read(&read("handoff/equality.json"), &document).unwrap();
    let bare = BarePackage::new(&document).with_supply(
        BareSupply { identities: &identities, equality: Some(&equality) }, &mut join,
    ).unwrap();
    let cancel = Cancel::new();
    let normalization = ModelNormalizationLimits::default();
    let owner = PackageModelInput::of_with_native_budget(
        &bare, &packages, normalization, &cancel, Some(&mut join),
    ).unwrap().with_reference_budget(Arc::new(Mutex::new(join)), IdentityLimits::default());
    let declaration = &document.claim_names().unwrap().iter()
        .find(|row| row.name.as_ref() == "Reach").unwrap().declaration;
    let clauses = document.temporal_clause_names().unwrap();
    let policy = clauses.iter().find(|row| row.name.as_ref() == "Policy").unwrap();
    let occurrence = OccurrenceKey::new(
        owner.prepare_node_key(&bare, &policy.declaration).unwrap(),
        Origin::new(Role::new("claim"), policy.occurrence),
    );
    let snapshot = read("initial.json");
    let start = document_reference(&snapshot).unwrap();
    let snapshots = BTreeMap::from([(start.clone(), snapshot)]);
    let scalar = filament_exact::ScalarLimits {
        integer_bits: 1 << 20, decimal_digits: 1 << 20, scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20, text_scalars: 1 << 20, normalized_scalars: 1 << 20,
        unit_edges: 1 << 20, value_occurrences: 1 << 20, work_units: 10_000_000,
        result_units: 1 << 30, projection_bytes: 1 << 30,
    };
    let request = ModelSimulationRequest {
        input: ModelCheckInput::source(package), packages: &packages, snapshots: &snapshots,
        initial: vec![start],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "test/plan-time".to_owned(),
                node: "ix://test/plan-time/machines".to_owned(),
            },
            keys: vec!["a".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization, observation: ObservationLimits::default(),
            expansion: ExpansionLimits { max_candidates: 1_000_000 },
            evaluation_live_occurrences: 1_048_576,
            accounting_work_units: 1_000_000,
            meter: scalar, emit: EmitLimits::fixture(),
        },
    };
    let source_subject = checked_subject(&request, Vec::new()).unwrap();
    let package_subject = checked_subject(&ModelSimulationRequest {
        input: owner.input(), ..request
    }, Vec::new()).unwrap();
    let check = |subject: &_, selection: &_| {
        check_plan_certificate(PlanCertificateCheckRequest {
            subject, selection,
            ledger: PlanLedger::from_original_meter(Meter::new(scalar).with_cancel(cancel.clone())),
            transport: PlanCertificateTransport {
                kind: CertificateKind::Closure, objective: CertificateObjective::General, merges: false,
                config: PlanCertificateCheckConfig {
                    min_length: length, max_length: length,
                    max_state_key_bytes: 1 << 20, max_check_work: 1 << 20,
                },
                entries: Vec::new(),
            },
            budget: Budget::from_settings(&IntakeLimits::default(), scalar, &cancel),
            cancel: &cancel, plan_value: None,
        })
    };
    let source_policies = [source_policy];
    let package_policies = [(&policy.declaration, occurrence)];
    for with_policy in [false, true] {
        let source = PlanCertificateSelection::Source(SourcePlanSelection::new(
            package, source_declaration, if with_policy { &source_policies } else { &[] },
        ));
        let packaged = PlanCertificateSelection::Package {
            package: &bare, declaration,
            policies: if with_policy { &package_policies } else { &[] },
        };
        for result in [check(&source_subject, &source), check(&package_subject, &packaged)] {
            if let Some(expected) = expected.filter(|_| with_policy) {
                assert!(matches!(&result,
                    Err(PlanCertificateCheckStop::NativeFailure(original)) if matches!(original.as_ref(),
                        PlanCertificateCheckFailure::NativePolicy(PolicyStateError::Automaton(
                            error
                        )) if *error == expected
                    )
                ), "length {length}, expected {expected:?}: {result:?}");
            } else {
                assert_eq!(result.unwrap(), PlanCertificateOutcome::Accepted);
            }
        }
    }
}

#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-15")]
fn source_plan_command_settles_selection_denial_before_search() {
    let (directory, unit, models, mut synthesis) = timed_plan_request(
        GO_MODEL, "eventually[0,2] holds(c.done)", "on origin", 1,
    );
    let unit = unit
        .replace("filament.temporal.timed/v1", "filament.temporal.event-position.false-extension/v1")
        .replace("model-time", "model-steps");
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    synthesis["i2"] = json!({"work_units": 100_000_000_u64});
    let request = |synthesis: &Value| json!({
        "models": models,
        "program": {"source": source("unit.native")},
        "synthesis": synthesis,
    });
    let (exit, admitted) = run(directory.path(), request(&synthesis));
    assert_eq!(exit, 0, "{admitted}");
    assert_eq!(admitted["synthesis"]["certificate"]["outcome"], "accepted", "{admitted}");

    // A positive host setting below one selected occurrence pointer.
    synthesis["accounting"] = json!({"result_units": 1});
    let (exit, refused) = run(directory.path(), request(&synthesis));
    assert_eq!(exit, 22, "{refused}");
    let outcome = &refused["synthesis"];
    assert_eq!(outcome["status"], "incomplete", "{outcome}");
    assert_eq!(outcome["cause"], json!({
        "type": "limit-reached", "limit": "result_units", "value": 1,
        "setting": "accounting.result_units",
    }), "{outcome}");
    assert!(outcome["plan"].is_null() && outcome["certificate"].is_null() && outcome["replay"].is_null(), "{outcome}");
    assert_eq!(outcome["explored"]["states"], 0, "{outcome}");
}

#[test]
#[trace("FSpec-FR-801-AC-3", "FR-1011-AC-2")]
fn stopped_native_search_replays_the_same_best_plan_on_source_and_package() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::RunRequest;

    const MODEL: &str = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,2];
            operation advance() modifies self.mark {
                pre Enabled { self.mark < 2 };
                post Advanced {
                    (pre(self.mark) = 0 and self.mark = 1) or
                    (pre(self.mark) = 1 and self.mark = 2)
                };
            }
        }
        population machines: Machine;
    "#;
    const UNIT: &str = r#"language "ix:native" edition "1-draft";
        profile v = "filament.value.complete/v1";
        model M = "test/plan-time";
        type Lengths = Int[1,2];
        synthesis Reach using v grammar M::Machine domain Lengths satisfies { Reach.final.mark >= 1 };
    "#;
    const WORK: u64 = 100_000;
    // Admit the first invocation, its goal and its objective. The second
    // invocation requires another search charge after the winner is stored.
    const AFTER_BEST: u64 = 3;
    const FULL_SEARCH: u64 = 100;

    let (directory, _, models, _) = timed_plan_request(MODEL, "holds(c.done)", "on origin", 1);
    let path = directory.path().join("request.json");
    std::fs::write(directory.path().join("unit.native"), UNIT).unwrap();
    let mut source_plan = None;
    for package in [false, true] {
        let input = if package {
            compile(directory.path(), UNIT, json!({"models": models}));
            assert!(!directory.path().join("unit.native").exists());
            json!({"package": {"directory": "handoff"}})
        } else {
            json!({"program": {"source": source("unit.native")}})
        };
        let run = |search_work, accounting_work, cancel: &Cancel| {
            let mut request = json!({
                "models": models,
                "synthesis": {
                    "declaration": "Reach", "initial": "initial.json",
                    "limits": {"max_work": search_work},
                    "accounting": {"work_units": accounting_work},
                    "i2": {"work_units": 100_000_000_u64},
                },
            });
            request.as_object_mut().unwrap().extend(input.as_object().unwrap().clone());
            std::fs::write(&path, json!({"format": "native-run/1", "request": request}).to_string()).unwrap();
            match fsl_command::command::run(&RunRequest {
                cancel: Some(cancel),
                ..RunRequest::new(&path, &crate::negotiation::Fr290)
            }) {
                Ok(result) => (result.exit_code, serde_json::from_str(&result.value.to_string()).unwrap()),
                Err(error) => (error.category().exit_code(), error.value().unwrap()),
            }
        };
        let (exit, full) = run(FULL_SEARCH, WORK, &Cancel::new());
        assert_eq!(exit, 0, "{full}");
        let full = &full["synthesis"];
        let plan = &full["plan"];
        assert_eq!(full["certificate"]["outcome"], "accepted", "{full}");
        assert_eq!(plan["length"], 1, "{full}");
        assert_eq!(plan["steps"][0]["operation"], "advance", "{full}");
        if let Some(source) = &source_plan {
            assert_eq!(plan, source);
        } else {
            source_plan = Some(plan.clone());
        }
        let assert_best = |(exit, document): (u8, Value), cause: Value| {
            let outcome = &document["synthesis"];
            assert_eq!(exit, 22, "package {package}: {document}");
            assert_eq!(outcome["status"], "incomplete", "{outcome}");
            assert_eq!(outcome["plan"], *plan, "{outcome}");
            assert_eq!(outcome["replay"], json!({"outcome": "reproduced", "steps": 1}), "{outcome}");
            assert_eq!(outcome["certification"], "uncertified", "{outcome}");
            assert!(outcome["certificate"].is_null(), "{outcome}");
            assert_eq!(outcome["cause"], cause, "{outcome}");
        };
        let search_cutoff = json!({
            "type": "limit-reached", "limit": "max_work",
            "setting": "plan_search.max_work", "value": AFTER_BEST,
        });
        let probe = Cancel::new();
        let _count = probe.count_charges();
        assert_best(run(AFTER_BEST, WORK, &probe), search_cutoff.clone());
        let final_poll = probe.charges();
        assert!(final_poll > 1);

        for (cause, source) in [(CancelCause::Requested, "requested"), (CancelCause::Deadline, "deadline")] {
            let saved = Arc::new(OnceLock::<Cancel>::new());
            let handle = Arc::downgrade(&saved);
            let seen = AtomicU32::new(0);
            let cancel = Cancel::observing(move || {
                if seen.fetch_add(1, Ordering::Relaxed) + 1 == final_poll {
                    handle.upgrade().unwrap().get().unwrap().cancel(cause);
                }
            });
            saved.set(cancel.clone()).unwrap();
            assert_best(run(AFTER_BEST, WORK, &cancel), json!({"type": "cancelled", "source": source}));
            assert_eq!(cancel.tripped(), Some(cause));
        }

        // Measure the smallest original scalar grant that reaches the
        // known post-best search cutoff. Move only the separate search cap
        // so the next native scalar charge becomes the first denial.
        let (mut below, mut exact) = (0, WORK);
        while below + 1 < exact {
            let middle = below + (exact - below) / 2;
            let (exit, document) = run(AFTER_BEST, middle, &Cancel::new());
            if exit == 22 && document["synthesis"]["cause"] == search_cutoff {
                exact = middle;
            } else {
                below = middle;
            }
        }
        assert_best(run(AFTER_BEST, exact, &Cancel::new()), search_cutoff);
        assert_best(run(FULL_SEARCH, exact, &Cancel::new()), json!({
            "type": "limit-reached", "limit": "work_units",
            "setting": "accounting.work_units", "value": exact,
        }));
    }
}

fn check_package_plan_replay_custody(request: &fsl_eval::simulation::model::ModelSimulationRequest<'_>) {
    use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, LimitKind, Meter};
    use fsl_eval::simulation::model::{plan_ledger::PlanLedger, ExpansionLimits, ModelSystem};
    use fsl_foundation::budget::DiagnosticBudget;

    let search = Cancel::new();
    let limits = request.limits.meter;
    let ledger = PlanLedger::from_original_meter(Meter::new(limits).with_cancel(search.clone()));
    let system = ModelSystem::over_plan_model(request.clone(), "test/plan-time", &ledger, &search).unwrap();
    let work = || Charge::new(ChargePoint::ModelCandidate).work(Integer::one());
    ledger.meter().charge(work()).unwrap();
    let prior = ledger.meter().consumed(LimitKind::WorkUnits);
    search.cancel(CancelCause::Deadline);
    assert!(ledger.meter().charge(work()).is_err());
    {
        let _replay = system.begin_package_plan_replay().expect("ordinary package replay owns a separate allowance");
        assert_eq!(*ledger.meter().limits(), limits);
        assert_eq!(ledger.meter().consumed(LimitKind::WorkUnits), 0);
        assert_eq!(system.plan_cancel_cause(), None);
        ledger.meter().charge(work()).unwrap();
    }
    assert_eq!(system.plan_cancel_cause(), Some(CancelCause::Deadline));
    assert_eq!(ledger.meter().consumed(LimitKind::WorkUnits), prior);
    assert_eq!(ledger.meter().cancel().and_then(Cancel::tripped), Some(CancelCause::Deadline));

    let diagnostic_request = Cancel::new();
    let grant = DiagnosticBudget::new(1 << 20, limits, &diagnostic_request);
    let diagnostic = system.for_diagnostics(&grant, ExpansionLimits { max_candidates: 0 });
    diagnostic.evaluation_meter().charge(work()).unwrap();
    assert!(diagnostic.begin_package_plan_replay().is_none());
    diagnostic.evaluation_meter().charge(work()).unwrap();
    assert_eq!(grant.meter().consumed(LimitKind::WorkUnits), 2);
    diagnostic_request.cancel(CancelCause::Requested);
    assert!(diagnostic.evaluation_meter().charge(work()).is_err());
    assert_eq!(grant.cancellation_cause(), Some(CancelCause::Requested));
}
/// Each single-mark policy holds on one complete word and fails on the other.
/// A checker that uses either representative word misses one failure.
#[test]
#[trace("FR-1012-AC-24", "FSpec-FR-809-AC-2")]
fn a_dense_policy_reads_every_positive_weighted_word() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            ready: Boolean;
            operation flip(ok: Boolean) modifies self.ready, self.mark {
                pre Unflipped { not self.ready };
                post Chosen { self.ready and ((ok and self.mark = 0) or (not ok and self.mark = 1)) };
            }
        }
        population machines: Machine;
    "#;
    for (mark_policy, expected_exit, expected_status) in [
        ("c.mark = 0 or c.mark = 1", 0, "optimal"),
        ("c.mark = 0", 10, "infeasible"),
        ("c.mark = 1", 10, "infeasible"),
    ] {
        let formula = format!("always[0 s,1 s] holds(not c.ready or {mark_policy})");
        let (directory, unit, models, mut synthesis) =
            timed_plan_request(model, &formula, "on origin", 1);
        let mut unit = unit.replace("satisfies { true }", "satisfies { Reach.elapsed = 1 s }");
        unit.push_str("\nrandom M::Machine::flip(ok) ~ { true: 1, false: 1 };\n");
        let snapshot_path = directory.path().join("initial.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        snapshot["populations"][0]["objects"][0]["fields"]["ready"] = json!({"boolean":false});
        std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        synthesis["i2"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let source_result = run(
            directory.path(),
            json!({"models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis}),
        );
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let package_result = run(
            directory.path(),
            json!({"models":models, "package":{"directory":"handoff"}, "synthesis":synthesis}),
        );
        for (exit, result) in [source_result, package_result] {
            assert_eq!(exit, expected_exit, "{mark_policy}: {result}");
            let outcome = &result["synthesis"];
            assert_eq!(
                outcome["status"], expected_status,
                "{mark_policy}: {result}"
            );
            assert_eq!(outcome["certificate"]["outcome"], "accepted", "{result}");
            if expected_exit == 0 {
                let steps = outcome["plan"]["steps"].as_array().unwrap();
                assert_eq!(steps.len(), 1, "{result}");
                assert_eq!(steps[0]["operation"], "flip", "{result}");
                assert_eq!(steps[0]["delay"]["numerator"], "1", "{result}");
            } else {
                assert!(outcome["plan"].is_null(), "{result}");
            }
        }
    }
}
#[test]
#[trace("FR-1012-AC-17")]
fn dense_each_reads_each_instances_captured_prehistory() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            active: Boolean;
            settled: Boolean;
            mark: Int[0,1];
            x: Clock;
            operation go() modifies self.active, self.done {
                pre Before { not self.active and not self.settled };
                post Active { self.active and (self.done = (self.mark = 0)) };
            }
            operation settle() modifies self.active, self.settled {
                pre During { self.active };
                post Settled { not self.active and self.settled };
            }
        }
        population machines: Machine;"#;
    let activation = "on each (q: M::Machine) when (q.active)";
    // Neither post-state can witness its own body. The first instance reads
    // its false initial value, and the second must read its own true value.
    let body = "capture e: Boolean = q.mark = 0; once[0 s,2 s] holds(((c.mark = 0) = e) and (c.done = not e))";
    for (second_initial, expected) in [(true, "optimal"), (false, "infeasible")] {
        let (directory, unit, models, mut synthesis) = timed_plan_request(model, body, activation, 2);
        let path = directory.path().join("initial.json");
        let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let objects = snapshot["populations"][0]["objects"].as_array_mut().unwrap();
        for (index, object) in objects.iter_mut().enumerate() {
            object["fields"]["done"] = json!({"boolean": index == 1 && second_initial});
            object["fields"]["active"] = json!({"boolean":false});
            object["fields"]["settled"] = json!({"boolean":false});
        }
        std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        let unit = unit
            .replacen("profile v", "profile ops = \"filament.model.complete/v1\"; profile v", 1)
            .replace("Int[2,2]", "Int[4,4]").replace(
            "satisfies { true }", "satisfies { Reach.elapsed = 2 s }",
        ) + r#"
            pre StartAt using ops on M::Machine::go {
                (self.mark = 0 and self.x = 1 s) or (self.mark = 1 and self.x = 2 s)
            }
            pre SettleAt using ops on M::Machine::settle {
                (self.mark = 0 and self.x = 1 s) or (self.mark = 1 and self.x = 2 s)
            }
            "#;
        synthesis["accounting"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(directory.path(), json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        }));
        compile(directory.path(), &unit, json!({"models":models}));
        assert!(!directory.path().join("unit.native").exists());
        let from_package = run(directory.path(), json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
        }));
        for (exit, document) in [from_source, from_package] {
            assert_eq!(exit, if expected == "optimal" { 0 } else { 10 }, "second initial {second_initial}: {document}");
            let outcome = &document["synthesis"];
            assert_eq!(outcome["status"], expected, "second initial {second_initial}: {document}");
            assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
            if expected == "optimal" {
                assert_eq!(outcome["replay"]["outcome"], "reproduced", "{document}");
                assert_eq!(outcome["plan"]["length"], 4, "{document}");
                let steps = outcome["plan"]["steps"].as_array().unwrap();
                for (step, operation) in steps.iter().zip(["go", "settle", "go", "settle"]) {
                    assert_eq!(step["operation"], operation, "{document}");
                }
                for (step, delay) in steps.iter().zip(["1", "0", "1", "0"]) {
                    assert_eq!(step["delay"]["numerator"], delay, "{document}");
                    assert_eq!(step["delay"]["denominator"], "1", "{document}");
                }
            }
        }
    }
}

#[test]
fn dense_safety_prunes_at_the_first_decisive_model_position() {
    for (formula, length, work, expected) in [
        ("always[0 s,1 s] holds(c.done)", 1, 1, "infeasible"),
        ("always[0 s,1 s] holds(not c.done)", 2, 3, "infeasible"),
        ("always[0 s,1 s] holds(not c.done)", 1, 100, "optimal"),
    ] {
        let model = GO_MODEL.replace("mark: Int[0,1];", "mark: Int[0,1]; x: Clock;");
        let (directory, unit, models, mut synthesis) = timed_plan_request(&model, formula, "on origin", 1);
        let unit = unit.replace("Int[1,1]", &format!("Int[{length},{length}]"));
        // At 1 s the existing goal has both a boundary and an open region.
        // Pin the rejecting controls, and leave the viable chamber free.
        let unit = if work == 3 {
            unit.replacen("profile v", "profile ops = \"filament.model.complete/v1\"; profile v", 1)
                .replace("satisfies { true }", "satisfies { Reach.elapsed = 0 s }")
                + "\npre AtStart using ops on M::Machine::go { self.x = 0 s }\n"
        } else { unit };
        synthesis["limits"] = json!({"max_work":work});
        synthesis["accounting"] = json!({"work_units":100_000_000_u64});
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let from_source = run(directory.path(), json!({
            "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
        }));
        compile(directory.path(), &unit, json!({"models":models}));
        let from_package = run(directory.path(), json!({
            "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
        }));
        for (exit, document) in [from_source, from_package] {
            assert_eq!(exit, if expected == "optimal" { 0 } else { 10 }, "{formula}: {document}");
            let outcome = &document["synthesis"];
            assert_eq!(outcome["status"], expected, "{formula}: {document}");
            assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
            if expected == "infeasible" {
                assert_eq!(outcome["explored"]["work"], work, "{document}");
                assert_eq!(outcome["explored"]["states"], 1, "{document}");
            }
        }
    }
}

#[test]
fn dense_safety_removes_only_the_child_relation_over_a_refuted_parent() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/plan-time";
        object Machine {
            done: Boolean;
            mark: Int[0,1];
            reached: Boolean;
            x: Clock;
            operation mark_dirty() modifies self.done {
                pre Clean { not self.done };
                post Dirty { self.done };
            }
            operation early() modifies self.reached {
                pre PendingEarly { self.done and not self.reached };
                post Early { self.reached };
            }
            operation late() modifies self.reached {
                pre PendingLate { self.done and not self.reached };
                post Late { self.reached };
            }
        }
        population machines: Machine;"#;
    let formula = "always[0 s,1 s] holds(not c.done)";
    let (directory, unit, models, mut synthesis) = timed_plan_request(model, formula, "on origin", 1);
    let initial = directory.path().join("initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&initial).unwrap()).unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]["reached"] = json!({"boolean":false});
    std::fs::write(initial, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit = unit.replacen("profile v", "profile ops = \"filament.model.complete/v1\"; profile v", 1)
        .replace("Int[1,1]", "Int[2,2]")
        .replace("satisfies { true }", "satisfies { Reach.final.reached }") + r#"
        pre MarkAt using ops on M::Machine::mark_dirty { self.x <= 2 s }
        pre EarlyAt using ops on M::Machine::early { self.x <= 1 s }
        pre LateAt using ops on M::Machine::late { self.x >= 2 s }
    "#;
    // Initial policy, three authored trials per expanded node, two admitted
    // policy updates, one terminal goal and one objective. Early is a raw
    // trial at the live mark node, with no admitted timed child to update.
    synthesis["limits"] = json!({"max_work":11});
    synthesis["accounting"] = json!({"work_units":100_000_000_u64});
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let from_source = run(directory.path(), json!({
        "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
    }));
    compile(directory.path(), &unit, json!({"models":models}));
    assert!(!directory.path().join("unit.native").exists());
    let from_package = run(directory.path(), json!({
        "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
    }));
    for (exit, document) in [from_source, from_package] {
        assert_eq!(exit, 0, "{document}");
        let outcome = &document["synthesis"];
        assert_eq!(outcome["status"], "optimal", "{document}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
        assert_eq!(outcome["explored"]["work"], 11, "{document}");
        assert_eq!(outcome["explored"]["states"], 3, "{document}");
        assert_eq!(outcome["plan"]["steps"][0]["operation"], "mark_dirty", "{document}");
        assert_eq!(outcome["plan"]["steps"][1]["operation"], "late", "{document}");
    }
}
#[test]
#[trace("FR-1012-AC-17")]
fn dense_each_cannot_skip_its_final_position_at_one_second() {
    let model = GO_MODEL.replace("mark: Int[0,1];", "mark: Int[0,1]; x: Clock;");
    for body in [
        "once[2 s,3 s] holds(c.done)",
        "capture e: Boolean = q.done; once[2 s,3 s] holds(c.done = e)",
    ] {
        for (guard, expected) in [("q.done", "infeasible"), ("q.done and q.mark = 1", "optimal")] {
            let activation = format!("on each (q: M::Machine) when ({guard})");
            let (directory, unit, models, mut synthesis) = timed_plan_request(&model, body, &activation, 1);
            let unit = unit.replacen("profile v", "profile ops = \"filament.model.complete/v1\"; profile v", 1).replace("satisfies { true }", "satisfies { Reach.final.done and Reach.elapsed = 1 s }")
                + "\npre AtOne using ops on M::Machine::go { self.x = 1 s }\n";
            synthesis["accounting"] = json!({"work_units":100_000_000_u64});
            std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
            let from_source = run(directory.path(), json!({
                "models":models, "program":{"source":source("unit.native")}, "synthesis":synthesis,
            }));
            compile(directory.path(), &unit, json!({"models":models}));
            assert!(!directory.path().join("unit.native").exists());
            let from_package = run(directory.path(), json!({
                "models":models, "package":{"directory":"handoff"}, "synthesis":synthesis,
            }));
            for (exit, document) in [from_source, from_package] {
                assert_eq!(exit, if expected == "optimal" { 0 } else { 10 }, "{guard} {body}: {document}");
                let outcome = &document["synthesis"];
                assert_eq!(outcome["status"], expected, "{document}");
                assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
                if expected == "optimal" {
                    assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "1", "{document}");
                    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{document}");
                }
            }
        }
    }
}
