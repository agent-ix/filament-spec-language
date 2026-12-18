// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1052 (TC-3240): a `native-analyze/2` request with `require_certified`
//! settles a proof that is not `certified` `inconclusive`,
//! `proof-not-certified`, and leaves every other result as it is.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_with_providers, below_three, bounded, counter_request_with, label,
    litmus_request, order_protocol, package_selection, request_members, Run, Workspace,
};
use crate::analyze_family_cli::{process_provider, PROCESS_PROVIDER};
use crate::protocol_conformance::{order_premises, order_recording, recording_member};

/// The Counter request of `items` with `require_certified` set to `required`,
/// analyzed with a process provider that answers `proved`.
fn counter_run(name: &str, body: &str, items: Value, required: bool) -> Run {
    use fsl_analyze::provider::ProviderVerdict;
    let ws = Workspace::new(name);
    let mut members = request_members(Some(items));
    members["require_certified"] = json!(required);
    analyze_with_providers(
        &counter_request_with(&ws, body, members),
        vec![process_provider(PROCESS_PROVIDER, ProviderVerdict::Proved)],
    )
}

/// Analyze a bounded claim with an uncertified source constraint, optionally
/// selecting the assurance profile in the program header.
fn assurance_profile_run(
    name: &str,
    selected: bool,
    require_certified: Option<bool>,
    package_route: bool,
) -> Run {
    let ws = Workspace::new(name);
    let body = format!(
        "constraint Wide using v on M::Counter at current {{ self.value <= 10 }}\n{}",
        bounded()
    );
    let items = json!([{"claim": "Bounded", "reductions": {"constraint": "Wide"}}]);
    let mut members = request_members(Some(items));
    if let Some(required) = require_certified {
        members["require_certified"] = json!(required);
    }
    let path = counter_request_with(&ws, &body, members.clone());
    if selected {
        let program = ws.path("program.fsl");
        let source = std::fs::read_to_string(&program).expect("program source is present");
        let anchor = concat!(
            r#"profile t0 = "filament.temporal.infinite-trace/v1";"#,
            "\n"
        );
        let assurance = "profile assurance = \"filament.assurance.certified/v1\";\n";
        assert!(
            source.contains(anchor),
            "the program has its temporal profile"
        );
        std::fs::write(
            &program,
            source.replacen(anchor, &format!("{anchor}{assurance}"), 1),
        )
        .expect("assurance selection is written");
    }
    if package_route {
        let (members, bytes) = package_selection(&ws, &members);
        let package: Value = serde_json::from_slice(&bytes).expect("the package is JSON");
        assert!(package["lock"]["profile_selections"]
            .as_array()
            .is_some_and(|rows| rows.contains(&json!({
                "role": "assurance_profile",
                "definition": {"authority": "agent-ix", "identity": "filament.assurance.certified/v1"}
            }))));
        let request = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": members});
        let request_path = ws.write("package-analyze.json", request.to_string().as_bytes());
        analyze(&request_path)
    } else {
        analyze(&path)
    }
}

/// Run `sq` with a process provider for each value-validity requirement. The
/// optional profile is selected in the source, or carried by a checked-package
/// handoff when `package_route` is true.
fn assurance_profile_native_run(
    name: &str,
    profile_selected: bool,
    require_certified: Option<bool>,
    package_route: bool,
) -> Value {
    let ws = Workspace::new(name);
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{}function sq using v(x: Integer): Integer pure {{ (x + 1) * (x + 1) }}\n",
        if profile_selected {
            "profile assurance = \"filament.assurance.certified/v1\";\n"
        } else {
            ""
        }
    );
    let source = json!({
        "file": "unit.native", "authority": "agent-ix", "identity": format!("test:{name}"),
        "document": "AssuranceProfileRun", "formal_revision": 1
    });
    let unit_path = ws.path("unit.native");
    std::fs::write(&unit_path, unit.as_bytes()).expect("the run program is written");
    let call = json!({
        "function": "sq",
        "arguments": [{"parameter": "x", "value": {"type": "integer", "value": "3"}}],
        "requirements": {"backend": PROCESS_PROVIDER}
    });
    let mut request = json!({"models": [], "call": call});
    if package_route {
        let compile = json!({"format":"native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
            "models": [], "program": {"source": source},
            "handoff": {"directory": "handoff", "package_name": "test:assurance-profile-run",
                "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}
        }});
        let compile_path = ws.write("compile.json", compile.to_string().as_bytes());
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .expect("the run package compiles");
        request["package"] = json!({"directory": "handoff"});
    } else {
        request["program"] = json!({"source": source});
    }
    if let Some(required) = require_certified {
        request["require_certified"] = json!(required);
    }
    let path = ws.write(
        "run.json",
        json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2", "request": request})
            .to_string()
            .as_bytes(),
    );
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        providers: vec![process_provider(
            PROCESS_PROVIDER,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&path, &crate::analyze_cli_support::Fr290)
    })
    .expect("the function run completes");
    serde_json::from_str(&result.value.to_string()).expect("the run result is JSON")
}

/// Run monitor's provider-routed `items` against the same checked source and
/// document provision as the analyzer fixture.
fn assurance_profile_monitor(
    name: &str,
    profile_selected: bool,
    require_certified: Option<bool>,
) -> Value {
    let ws = Workspace::new(name);
    let body = format!(
        "constraint Wide using v on M::Counter at current {{ self.value <= 10 }}\n\
         record Reading {{ level: Int[0, 9]; }}\n\
         temporal Watch using t0 over (r: Reading) clock \"steps\" on origin {{ always holds(r.level >= 0) }}\n{}",
        bounded()
    );
    let items = json!([{"claim": "Bounded", "reductions": {"constraint": "Wide"}}]);
    let members = request_members(Some(items));
    counter_request_with(&ws, &body, members);
    if profile_selected {
        let program = ws.path("program.fsl");
        let source = std::fs::read_to_string(&program).expect("the program source is present");
        let anchor = concat!(
            r#"profile t0 = "filament.temporal.infinite-trace/v1";"#,
            "\n"
        );
        let assurance = "profile assurance = \"filament.assurance.certified/v1\";\n";
        std::fs::write(
            &program,
            source.replacen(anchor, &format!("{anchor}{assurance}"), 1),
        )
        .expect("assurance selection is written");
    }
    let mut request: Value = serde_json::from_slice(
        &std::fs::read(ws.path("analyze.json")).expect("the analyzer request is written"),
    )
    .expect("the analyzer request is JSON");
    request["format"] = json!("native-monitor/2");
    request["request"]["clauses"] = json!([{"name": "Watch"}]);
    request["request"]["trace"] = json!({"kind": "finite"});
    if let Some(required) = require_certified {
        request["request"]["require_certified"] = json!(required);
    }
    let path = ws.write("monitor.json", request.to_string().as_bytes());
    let mut sink = |_event: &fsl_command::command::MonitorEvent| {};
    let options = fsl_analyze::provider::ProviderOptions::default();
    let summary = fsl_command::command::monitor(
        &path,
        [
            Ok(br#"{"observation":{"sample":{"level":{"integer":"0"}}}}"#.to_vec()),
            Ok(br#"{"end":true}"#.to_vec()),
        ]
        .into_iter(),
        &mut sink,
        fsl_command::command::MonitorProviders {
            negotiate: &crate::analyze_cli_support::Fr290,
            providers: Vec::new(),
            options: &options,
        },
        fsl_command::command::RunLimits::default(),
        &fsl_command::command::CommandLimits::monitor(
            fsl_command::command::MonitorPreparationLimits {
                work: u64::MAX,
                storage: u64::MAX,
            },
        ),
        &filament_exact::Cancel::new(),
    )
    .expect("the monitor run completes");
    summary.as_value().clone()
}

/// Run a source verification plan with the checked engine and optional
/// assurance profile selection.
fn assurance_profile_plan(
    name: &str,
    profile_selected: bool,
    require_certified: Option<bool>,
) -> Value {
    let ws = Workspace::new(name);
    let entry = json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "bounded-solver", "method": "delta-complete",
            "horizon": {"numerator": "10", "denominator": "1"}, "jumps": 1,
            "exhaustive": ["time"]}});
    let hybrid_source = crate::hybrid_requests::braking_pair();
    let hybrid_body = hybrid_source
        .split_once("hybrid Braking")
        .expect("the hybrid fixture declares Braking");
    let profiles = format!(
        "profile p = \"filament.temporal.infinite-trace/v1\";\n{}",
        if profile_selected {
            "profile assurance = \"filament.assurance.certified/v1\";\n"
        } else {
            ""
        }
    );
    let source = crate::counter::unit_text_with_profiles(
        crate::counter::PACKAGE,
        &profiles,
        &format!(
            "hybrid Braking{}verify Release using p {{ check safe claim SlowEnough method hybrid_solver domain M::Counter bound 10; }}\n",
            hybrid_body.1
        ),
    );
    ws.write("program.fsl", source.as_bytes());
    ws.write("model.json", &crate::counter::document(false));
    let mut request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request": {
            "models": [{"format": "semantic-ir/2.0.0", "source": {
                "file": "model.json", "authority": "test", "identity": "counter-model",
                "document": "Counter", "formal_revision": 1}}],
            "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AssuranceProfilePlan", "formal_revision": 1}},
            "requirements": {"backend": "hybrid-fixture"},
            "verification_plan": {"plan": "Release", "execute": true, "emit": true}
        }
    });
    if let Some(required) = require_certified {
        request["request"]["require_certified"] = json!(required);
    }
    let path = ws.write("plan-run.json", request.to_string().as_bytes());
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        providers: vec![crate::hybrid_requests::hybrid_fixture(
            "hybrid-fixture",
            &entry,
        )],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&path, &crate::analyze_cli_support::Fr290)
    })
    .expect("the verification plan run completes");
    serde_json::from_str(&result.value.to_string()).expect("the plan result is JSON")
}

/// Run the transfer route with the selected assurance policy.
fn assurance_profile_transfer(
    name: &str,
    profile_selected: bool,
    require_certified: Option<bool>,
) -> Value {
    let ws = Workspace::new(name);
    const SPEC: &str = "test/counter-spec";
    let contract = crate::counter::CONTRACT
        .replace("M::", "Spec::")
        .replace("CanInc", "SpecCanInc")
        .replace("post Inc", "post SpecInc");
    let clause = crate::counter::clause_text("SpecBounded", "", "always holds(c.value <= 3)")
        .replace("M::", "Spec::");
    let refinement = "refinement Same using t0 abstract Spec concrete M {\n\
         population Spec::counters from M::counters;\n\
         object Spec::Counter from M::Counter { value = self.value; }\n\
         step M::Counter::inc -> Spec::Counter::inc(self);\n}\n";
    let body = format!("{}{}{}", contract, clause, refinement);
    let unit = crate::counter::unit_text(&body).replacen(
        "model M = \"test/counter\";\n",
        &format!("model M = \"test/counter\";\nmodel Spec = \"{SPEC}\";\n"),
        1,
    );
    let unit = if profile_selected {
        let anchor = concat!(
            r#"profile t0 = "filament.temporal.infinite-trace/v1";"#,
            "\n"
        );
        unit.replacen(
            anchor,
            &format!("{anchor}profile assurance = \"filament.assurance.certified/v1\";\n"),
            1,
        )
    } else {
        unit
    };
    ws.write("program.fsl", unit.as_bytes());
    let spec_bytes = String::from_utf8(crate::counter::document(false))
        .expect("the model fixture is UTF-8")
        .replace("test/counter", SPEC)
        .into_bytes();
    ws.write("model.json", &crate::counter::document(false));
    ws.write("spec.json", &spec_bytes);
    ws.write(
        "start.json",
        &crate::analyze_cli_support::counter_snapshot(&[("a", 0)]),
    );
    let spec_start = String::from_utf8(crate::analyze_cli_support::counter_snapshot(&[("a", 0)]))
        .expect("the snapshot is UTF-8")
        .replace("\"identity\":\"start\"", "\"identity\":\"spec-start\"")
        .replace("test/counter", SPEC)
        .into_bytes();
    ws.write("spec-start.json", &spec_start);

    let selected = json!({"authority": "test", "identity": "spec-start"});
    let mut analysis = request_members(None);
    analysis["models"].as_array_mut().unwrap().push(json!({
        "format": "semantic-ir/2.0.0", "source": {"file": "spec.json",
            "authority": "test", "identity": "counter-spec-model", "document": "Counter",
            "formal_revision": 1}
    }));
    analysis["documents"] = json!([{"file": "start.json"}, {"file": "spec-start.json"}]);
    analysis["subject"] =
        json!({"initial_states": [selected], "universes": [selected], "proof_bounds": []});
    let refinement_premise = json!({
        "request": {
            "request_index": 0,
            "kind": "temporal-satisfaction",
            "claim": {"node": {"ordinal": 0, "package": "analyze-unit", "path": ["relation", "refinement", "Same"]},
                "occurrence": {"ordinal": 0, "role": "declaration"}},
            "extent": {"classification": "unbounded"},
            "temporal": {"fairness": [], "item_kind": "refinement", "subject": {
                "initial_states": [{"authority": "test", "identity": "start"}],
                "proof_bounds": [],
                "universes": [{"authority": "test", "identity": "start"}]}}
        },
        "result": {"request_index": 0, "result": "proved", "backend": "fsl-hybrid-reference",
            "kind": "temporal-satisfaction",
            "basis": {"type": "inductive-solver", "method": "inductive-enclosure"},
            "certification": "uncertified"}
    });
    let mut request = json!({
        "models": analysis["models"],
        "program": analysis["program"],
        "refinement_transfer": {
            "refinement": "Same",
            "abstract": {"model": "Spec", "initial": ["spec-start"]},
            "concrete": {"model": "M", "initial": ["start"]},
            "clauses": ["SpecBounded"],
            "observations": {"start": "start.json", "spec-start": "spec-start.json"},
            "premises": {"refinement": refinement_premise}
        }
    });
    if let Some(required) = require_certified {
        request["require_certified"] = json!(required);
    }
    let transfer_path = ws.write(
        "transfer.json",
        json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2", "request": request})
            .to_string()
            .as_bytes(),
    );
    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &transfer_path,
        &crate::analyze_cli_support::Fr290,
    ))
    .expect("the refinement transfer runs");
    serde_json::from_str(&result.value.to_string()).expect("the transfer result is JSON")
}

/// The state-constraint proof and the process provider's proof are not
/// certified; the closure-certificate proof beside them is, and stays.
#[trace("TC-3240", "FR-1052-AC-3", "FR-1052-AC-4", "FR-1052-AC-5")]
#[test]
fn constrained_and_trusted_proofs_are_withheld_and_a_certified_proof_stays() {
    let body = format!(
        "function Even using v(n: Integer): Boolean pure {{ n * 2 - n = n }}\n\
         constraint Wide using v on M::Counter at current {{ self.value <= 10 }}\n{}",
        bounded()
    );
    let items = json!([
        {"claim": "Bounded"},
        {"claim": "Bounded", "reductions": {"constraint": "Wide"}},
        {"claim": "Even", "kind": "value-validity", "backend": PROCESS_PROVIDER},
    ]);
    let default = counter_run("require-1052-3-default", &body, items.clone(), false);
    let required = counter_run("require-1052-3-required", &body, items, true);
    for (run, index) in [(&default, 0), (&required, 0)] {
        let item = run.item(index);
        assert_eq!(label(&item), "proved", "{item}");
        assert_eq!(item["record"]["certification"], "certified", "{item}");
    }
    for (index, certification) in [(1, "uncertified"), (2, "trusted")] {
        let proved = default.item(index);
        assert_eq!(label(&proved), "proved", "{proved}");
        assert_eq!(proved["record"]["certification"], certification, "{proved}");
        let withheld = required.item(index);
        assert_eq!(label(&withheld), "inconclusive", "{withheld}");
        assert!(
            withheld["record"].get("certification").is_none(),
            "{withheld}"
        );
        let cause = &withheld["record"]["cause"];
        assert_eq!(cause["kind"], "proof-not-certified", "{withheld}");
        assert_eq!(cause["certification"], certification, "{withheld}");
        assert_eq!(cause["basis"], proved["record"]["basis"], "{withheld}");
    }
    assert_eq!(
        default.item(1)["record"]["basis"]["type"],
        "exhaustive",
        "{}",
        default.item(1)
    );
}

#[trace("TC-3240", "FR-1052-AC-17")]
#[test]
fn assurance_profile_defaults_to_certification_and_explicit_false_overrides_it() {
    let unprofiled = assurance_profile_run("assurance-profile-unselected", false, None, false);
    let defaulted = assurance_profile_run("assurance-profile-default", true, None, false);
    let overridden = assurance_profile_run("assurance-profile-false", true, Some(false), false);
    let required = assurance_profile_run("assurance-profile-true", true, Some(true), false);

    for run in [&unprofiled, &overridden] {
        let item = run.item(0);
        assert!(!item.is_null(), "outcome: {}", run.document());
        assert_eq!(label(&item), "proved", "{item}");
        assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    }
    for run in [&defaulted, &required] {
        let item = run.item(0);
        assert!(!item.is_null(), "outcome: {}", run.document());
        assert_eq!(label(&item), "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "proof-not-certified",
            "{item}"
        );
    }

    let defaulted_package =
        assurance_profile_run("assurance-profile-package-default", true, None, true);
    let overridden_package =
        assurance_profile_run("assurance-profile-package-false", true, Some(false), true);
    assert_eq!(
        label(&defaulted_package.item(0)),
        "inconclusive",
        "{}",
        defaulted_package.document()
    );
    let package_override = overridden_package.item(0);
    assert_eq!(label(&package_override), "proved", "{package_override}");
    assert_eq!(
        package_override["record"]["certification"], "uncertified",
        "{package_override}"
    );
}

#[trace("TC-3240", "FR-1052-AC-17")]
#[test]
fn assurance_profile_policy_reaches_native_run_source_and_package_routes() {
    for (name, profile, override_value, package_route, expected) in [
        ("source-default", true, None, false, "inconclusive"),
        ("source-false", true, Some(false), false, "proved"),
        ("source-true", true, Some(true), false, "inconclusive"),
        ("source-unprofiled", false, None, false, "proved"),
        ("package-default", true, None, true, "inconclusive"),
        ("package-false", true, Some(false), true, "proved"),
        ("package-true", true, Some(true), true, "inconclusive"),
        ("package-unprofiled", false, None, true, "proved"),
    ] {
        let result = assurance_profile_native_run(name, profile, override_value, package_route);
        let items = result["requirements"]
            .as_array()
            .expect("settled call items");
        assert!(!items.is_empty(), "{name}: {result}");
        for item in items {
            assert_eq!(item["record"]["result"], expected, "{name}: {item}");
            if expected == "inconclusive" {
                assert_eq!(
                    item["record"]["cause"]["kind"], "proof-not-certified",
                    "{name}: {item}"
                );
            } else {
                assert_eq!(item["record"]["certification"], "trusted", "{name}: {item}");
            }
        }
    }
}

#[trace("TC-3240", "FR-1052-AC-17")]
#[test]
fn assurance_profile_policy_reaches_monitor_provider_routed_items() {
    for (name, profile, override_value, expected) in [
        ("monitor-default", true, None, "inconclusive"),
        ("monitor-false", true, Some(false), "proved"),
        ("monitor-true", true, Some(true), "inconclusive"),
        ("monitor-unprofiled", false, None, "proved"),
    ] {
        let summary = assurance_profile_monitor(name, profile, override_value);
        let items = summary["items"].as_array().expect("settled monitor items");
        assert_eq!(items.len(), 1, "{name}: {summary}");
        assert_eq!(items[0]["record"]["result"], expected, "{name}: {summary}");
        if expected == "inconclusive" {
            assert_eq!(
                items[0]["record"]["cause"]["kind"], "proof-not-certified",
                "{name}: {summary}"
            );
        } else {
            assert_eq!(
                items[0]["record"]["certification"], "uncertified",
                "{name}: {summary}"
            );
        }
    }
}

#[trace("TC-3240", "FR-1052-AC-17")]
#[test]
fn assurance_profile_policy_reaches_verification_plan_steps() {
    for (name, profile, override_value, expected) in [
        ("plan-default", true, None, "inconclusive"),
        ("plan-false", true, Some(false), "proved"),
        ("plan-true", true, Some(true), "inconclusive"),
        ("plan-unprofiled", false, None, "proved"),
    ] {
        let result = assurance_profile_plan(name, profile, override_value);
        let dispositions = result["verification_plan"]["dispositions"]
            .as_object()
            .expect("plan step dispositions");
        assert_eq!(dispositions.len(), 1, "{name}: {result}");
        let status = dispositions.values().next().unwrap()["status"]
            .as_str()
            .unwrap();
        assert_eq!(status, expected, "{name}: {result}");
        let step = dispositions.values().next().unwrap();
        assert_eq!(step["result"]["result"], expected, "{name}: {step}");
        if expected == "inconclusive" {
            assert_eq!(
                step["result"]["cause"]["kind"], "proof-not-certified",
                "{name}: {step}"
            );
        } else {
            assert_eq!(
                step["result"]["certification"], "uncertified",
                "{name}: {step}"
            );
        }
    }
}

#[trace("TC-3240", "FR-1052-AC-17")]
#[test]
fn assurance_profile_policy_reaches_refinement_transfer_premises() {
    for (name, profile, override_value, expected) in [
        ("transfer-default", true, None, "inconclusive"),
        ("transfer-false", true, Some(false), "proved"),
        ("transfer-true", true, Some(true), "inconclusive"),
        ("transfer-unprofiled", false, None, "proved"),
    ] {
        let result = assurance_profile_transfer(name, profile, override_value);
        let transfers = result["refinement_transfer"]["transfers"]
            .as_array()
            .expect("transfer results");
        assert_eq!(transfers.len(), 1, "{name}: {result}");
        assert_eq!(
            transfers[0]["result"]["value"], expected,
            "{name}: {result}"
        );
        if expected == "inconclusive" {
            assert_eq!(
                transfers[0]["result"]["cause"]["type"], "proof-not-certified",
                "{name}: {result}"
            );
        } else {
            assert_eq!(
                transfers[0]["result"]["certification"], "uncertified",
                "{name}: {result}"
            );
        }
    }
}

#[trace("TC-3240", "FR-1052-AC-5")]
#[test]
fn results_that_are_not_proofs_are_unchanged_by_the_policy() {
    let body = format!("{}{}", bounded(), below_three());
    let items = json!([
        {"claim": "BelowThree"},
        {"claim": "Bounded", "temporal": {"limits": {"max_states": 1}}},
        {"claim": "Missing"},
    ]);
    let default = counter_run("require-1052-5-default", &body, items.clone(), false);
    let required = counter_run("require-1052-5-required", &body, items, true);
    assert_eq!(label(&default.item(0)), "refuted");
    assert_eq!(label(&default.item(1)), "incomplete");
    assert_eq!(default.item(2)["category"], "refusal");
    assert_eq!(default.document()["items"], required.document()["items"]);
    assert_eq!(default.exit, required.exit);
}

#[trace("TC-3240", "FR-1052-AC-7")]
#[test]
fn a_require_certified_that_is_not_a_boolean_refuses_the_request() {
    for (name, value) in [
        ("require-1052-7-string", json!("yes")),
        ("require-1052-7-number", json!(1)),
    ] {
        let ws = Workspace::new(name);
        let mut members = request_members(Some(json!([{"claim": "Bounded"}])));
        members["require_certified"] = value;
        let run = analyze(&counter_request_with(&ws, &bounded(), members));
        let document = run.document();
        assert_eq!(run.exit, 20, "{document}");
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid-request",
            "{document}"
        );
        assert!(
            document["diagnostics"][0]
                .to_string()
                .contains("require_certified"),
            "{document}"
        );
        assert!(
            document["items"].as_array().is_none_or(Vec::is_empty),
            "{document}"
        );
    }
}

/// A conformance verdict over a recording has no core checker; one the
/// engine closed carries a certified record and stays.
#[trace("TC-3240", "FR-1052-AC-9")]
#[test]
fn a_recording_conformance_proof_is_withheld_when_certification_is_required() {
    let recorded = |name: &str, required: bool| {
        let ws = Workspace::new(name);
        let recording = crate::recording_fixture::complete_litmus_origin_document(
            order_recording(json!({"state": "closed", "premises": order_premises()})),
            &order_protocol(true),
            "Flow",
            "cores",
            "core",
            crate::recording_fixture::workflow_instance(),
            &[],
        )
        .expect("the closed order recording has a genuine covering native prefix");
        ws.write("recording.json", recording.to_string().as_bytes());
        let mut item = json!({"claim": "Flow", "kind": "global-conformance"});
        item["recording"] = recording_member()["recording"].clone();
        item = crate::recording_fixture::complete_item(
            item,
            crate::recording_fixture::litmus_root(
                &order_protocol(true),
                "Flow",
                "Core",
                "cores",
                "core",
            ),
            crate::recording_fixture::workflow_instance(),
            Some(crate::recording_fixture::litmus_subject(
                &order_protocol(true),
                "Flow",
                "cores",
                "core",
            )),
        );
        let extra = json!({"items": [item], "require_certified": required});
        let request = litmus_request(&ws, &order_protocol(true), extra);
        crate::recording_fixture::append_documents(
            &request,
            vec![json!({"file": "recording.json"})],
        );
        analyze(&request).item(0)
    };
    let default = recorded("require-1052-9-default", false);
    assert_eq!(default["global"]["label"], "proved", "{default}");
    assert_eq!(
        default["record"]["certification"], "uncertified",
        "{default}"
    );
    let required = recorded("require-1052-9-required", true);
    assert_eq!(
        required["global"],
        json!({"label": "inconclusive", "basis": "unsettled", "complete": false,
            "cause": "proof-not-certified"}),
        "{required}"
    );
    assert_eq!(required["closure"], default["closure"], "{required}");
    assert_eq!(
        required["obligations"], default["obligations"],
        "{required}"
    );
    assert_eq!(label(&required), "inconclusive", "{required}");

    let engine = |name: &str, required: bool, delivery: &str, receive: bool| {
        let ws = Workspace::new(name);
        let extra = json!({"items": [{"claim": "Flow", "kind": "global-conformance"}],
            "require_certified": required});
        let protocol = order_protocol(receive).replace("exactly-once-premise", delivery);
        analyze(&litmus_request(&ws, &protocol, extra)).item(0)
    };
    // At-most-once and no `requires temporal`: the core closure check covers
    // every obligation, so the proof is `certified` and unchanged.
    let closed = engine("require-1052-9-engine", true, "at-most-once", false);
    assert_eq!(closed["record"]["certification"], "certified", "{closed}");
    assert_eq!(closed["global"]["label"], "proved", "{closed}");
    assert_eq!(
        closed,
        engine(
            "require-1052-9-engine-default",
            false,
            "at-most-once",
            false
        )
    );
    // FR-896-AC-11: an `exactly-once-premise` channel is not read by the
    // closure check, so the proof is `uncertified` and withheld.
    let premise = engine("require-1052-9-premise", true, "exactly-once-premise", true);
    assert_eq!(premise["global"]["label"], "inconclusive", "{premise}");
}

/// A global-conformance claim over a protocol with an
/// `exactly-once-premise` channel, every obligation satisfied: the default
/// run is `proved`, `uncertified`; with `require_certified` it is withheld.
#[trace("TC-3240", "FR-1052-AC-16")]
#[test]
fn a_premise_channel_conformance_proof_is_uncertified_and_withheld() {
    let run = |name: &str, required: bool| {
        let ws = Workspace::new(name);
        let extra = json!({"items": [{"claim": "Flow", "kind": "global-conformance"}],
            "require_certified": required});
        analyze(&litmus_request(&ws, &order_protocol(true), extra)).item(0)
    };
    let default = run("require-1052-16-default", false);
    assert_eq!(default["global"]["label"], "proved", "{default}");
    assert_eq!(
        default["record"]["certification"], "uncertified",
        "{default}"
    );
    assert!(
        obligations_all_satisfied(&default),
        "every obligation is satisfied: {default}"
    );
    let required = run("require-1052-16-required", true);
    assert_eq!(
        required["global"],
        json!({"label": "inconclusive", "basis": "unsettled", "complete": false,
            "cause": "proof-not-certified"}),
        "{required}"
    );
}

fn obligations_all_satisfied(item: &Value) -> bool {
    item["obligations"].as_array().is_some_and(|all| {
        !all.is_empty() && all.iter().all(|entry| entry["verdict"] == "satisfied")
    })
}
