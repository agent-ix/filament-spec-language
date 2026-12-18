// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-59 at the public command entry points. The four tool settings
//! belong to evidence alone, even when another route also compiles a unit.

use crate::negotiation::Fr290;
use fsl_command::command::{self, CommandLimits, ExportSelection, RequestOverrides, RunRoute};
use fsl_foundation::{Setting, SettingLimits, SettingName};
use fsl_replay::{spine::SpineLimits, CallerLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

const SETTINGS: [(Setting, &str, u64); 4] = [
    (
        Setting::ExportEvidenceMaxWallTime,
        "export_evidence.max_wall_time",
        120,
    ),
    (
        Setting::ExportEvidenceMaxMemory,
        "export_evidence.max_memory",
        2_147_483_648,
    ),
    (
        Setting::ExportEvidenceMaxOutput,
        "export_evidence.max_output",
        4_194_304,
    ),
    (
        Setting::ExportEvidenceMaxArtifact,
        "export_evidence.max_artifact",
        16_777_216,
    ),
];

#[trace("FR-255-AC-59")]
#[test]
fn only_the_evidence_route_lists_the_tool_settings() {
    use RunRoute::*;
    for route in [
        Check,
        CheckArgv,
        Analyze,
        Compile,
        ModelUnitCompile,
        Monitor,
        Replay,
        Synthesis,
        ValueSynthesis,
        PlanSynthesis,
        PackageSynthesis,
        ModelBasedTest,
        RefinementTransfer,
        Call,
        PackageCall,
        Clause,
        PackageClause,
        TlLowering,
        PackageTlLowering,
        Items,
        ValueInvariants,
        VerificationPlan,
        Export,
        PackageExport,
        ExportEvidence,
    ] {
        let names = command::accepted_settings(route);
        for (setting, name, _) in SETTINGS {
            assert_eq!(
                names
                    .iter()
                    .filter(|&&key| key == SettingName::Stage(setting))
                    .count(),
                usize::from(route == ExportEvidence),
                "{route:?}: {name}"
            );
        }
    }

    // Positive controls distinguish real route lists from empty allowlists.
    let accounting = SettingName::Accounting(fsl_foundation::AccountingSetting::WorkUnits);
    let prepare = SettingName::Stage(Setting::PrepareCodeBytes);
    let tokens = SettingName::Stage(Setting::S1Tokens);
    let export = SettingName::Stage(Setting::ExportNodes);
    for route in [
        Check,
        Compile,
        Call,
        Analyze,
        Monitor,
        Replay,
        Export,
        ExportEvidence,
    ] {
        let names = command::accepted_settings(route);
        assert!(names.contains(&tokens), "{route:?}");
        assert_eq!(
            names.contains(&accounting),
            matches!(route, Call | Analyze | Monitor | Replay),
            "{route:?}"
        );
        assert_eq!(names.contains(&prepare), route == Call, "{route:?}");
    }
    for route in [Export, PackageExport, ExportEvidence] {
        assert!(command::accepted_settings(route).contains(&export));
    }
    assert!(!command::accepted_settings(Compile).contains(&export));
    assert!(command::accepted_settings(CheckArgv).is_empty());
    assert!(command::accepted_settings(ModelUnitCompile).is_empty());
    assert!(!command::accepted_settings(PackageCall).contains(&tokens));
}

fn case() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    fs::write(
        dir.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function one using v(): Integer pure { 1 }\n",
    )
    .unwrap();
    dir
}

fn program() -> Value {
    json!({"source": {"file": "unit.native", "authority": "agent-ix",
        "identity": "test:override-members", "document": "OverrideMembers", "formal_revision": 1}})
}

fn request(dir: &Path, body: Value) -> PathBuf {
    let path = dir.join("request.json");
    fs::write(&path, serde_json::to_vec(&body).unwrap()).unwrap();
    path
}

fn refusal(err: &command::RunError, route: &str, name: &str) {
    let value = err.value().unwrap();
    let exit = err.category().exit_code();
    assert_eq!(value["code"], "invalid-request");
    assert_eq!(value["stage"], "request");
    assert_eq!(exit, 20);
    assert!(value["message"].as_str().unwrap().contains(&format!(
        "the {name} override cannot be applied to a {route} run"
    )));
}

fn rejected(path: &Path, route: &str, export: Option<ExportSelection>) {
    for (setting, name, _) in SETTINGS {
        let map = BTreeMap::from([(setting, 17)]);
        let error = command::run(&command::RunRequest {
            overrides: RequestOverrides {
                limits: Some(&map),
                ..Default::default()
            },
            export,
            ..command::RunRequest::new(path, &Fr290)
        })
        .unwrap_err();
        refusal(&error, route, name);
    }
}

fn control(path: &Path, export: Option<ExportSelection>) {
    let result = command::run(&command::RunRequest {
        export,
        ..command::RunRequest::new(path, &Fr290)
    })
    .unwrap();
    assert_eq!(result.exit_code, 0, "{}", result.value);
}

fn unlisted(mut limits: impl SettingLimits) {
    let before = limits.bounds();
    assert!(before.iter().any(|(key, _)| *key == Setting::S1Tokens));
    for (setting, name, _) in SETTINGS {
        assert!(!before.iter().any(|(key, _)| *key == setting), "{name}");
        assert!(!limits.set_bound(setting, 17), "{name}");
    }
    assert_eq!(limits.bounds(), before);
    assert!(limits.set_bound(Setting::S1Tokens, 1_234_567));
}

#[trace("FR-255-AC-59")]
#[test]
fn shared_compile_stage_listing() {
    unlisted(SpineLimits::default());
}

#[trace("FR-255-AC-59")]
#[test]
fn direct_check() {
    let dir = case();
    let mut inputs = command::CheckInputs::default();
    unlisted(inputs.limits);
    assert!(inputs.limits.set_bound(Setting::S1Tokens, 123_456));
    let outcome = command::check_outcome(&dir.path().join("unit.native"), &inputs);
    let doc = serde_json::from_slice::<Value>(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(doc["category"], "success");
    assert_eq!(doc["last_stage"], "S4");
}

#[trace("FR-255-AC-59")]
#[test]
fn check_override() {
    let dir = case();
    let path = request(dir.path(), json!({"argv":["check","unit.native"]}));
    control(&path, None);
    rejected(&path, "check", None);
}

#[trace("FR-255-AC-59")]
#[test]
fn compile_override() {
    let dir = case();
    let path = request(
        dir.path(),
        json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2","request":{"models":[],"program":program()}}),
    );
    command::compile(&command::CompileRequest::new(&path))
        .map(|c| c.package_bytes().len())
        .unwrap();
    for (setting, name, _) in SETTINGS {
        let map = BTreeMap::from([(setting, 17)]);
        let err = command::compile(&command::CompileRequest {
            overrides: RequestOverrides {
                limits: Some(&map),
                ..Default::default()
            },
            ..command::CompileRequest::new(&path)
        })
        .map(|c| c.package_bytes().len())
        .unwrap_err();
        refusal(&err, "compile", name);
    }
}

#[trace("FR-255-AC-59")]
#[test]
fn run_override() {
    let dir = case();
    let path = request(
        dir.path(),
        json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{"models":[],"program":program(),"call":{"function":"one","arguments":[]}}}),
    );
    control(&path, None);
    rejected(&path, "call", None);
}

fn unavailable(mut caller: CommandLimits, verb: &str) -> CommandLimits {
    let before = caller.bounds();
    for (setting, name, _) in SETTINGS {
        assert!(!before.iter().any(|(key, _)| *key == setting));
        assert!(!caller.exposes(setting));
        let err = caller.set(SettingName::Stage(setting), 17).unwrap_err();
        assert_eq!(err.setting, SettingName::Stage(setting));
        assert_eq!(err.operation, caller.operation());
        assert_eq!(
            err.to_string(),
            format!("setting `{name}` is unavailable for the `{verb}` operation")
        );
        assert_eq!(caller.bounds(), before);
    }
    caller
        .set(SettingName::Stage(Setting::S1Tokens), 1_234_567)
        .unwrap();
    caller
}

#[trace("FR-255-AC-59", "FR-255-AC-24")]
#[test]
fn analyze() {
    let caller = unavailable(CommandLimits::analyze(), "analyze");
    let dir = case();
    let body = json!({"format": "native-analyze/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [], "program": program(), "documents": [], "items": []}});
    let path = request(dir.path(), body.clone());
    let result = command::analyze_with_limits(
        &path,
        command::RunLimits::default(),
        &caller,
        &Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert_eq!(result.exit_code, 0, "{}", result.value);

    // The caller setting was refused before dispatch. Putting the same
    // name inside the request's limits object cannot bypass that check.
    for (_, name, _) in SETTINGS {
        let mut supplied = body.clone();
        supplied["request"]["limits"][name] = json!(17);
        let path = request(dir.path(), supplied);
        let error = command::analyze(&path, &Fr290, &filament_exact::Cancel::new()).unwrap_err();
        let value = error.value().unwrap();
        assert_eq!(error.category().exit_code(), 20, "{value}");
        assert_eq!(value["stage"], "request", "{value}");
        assert_eq!(value["code"], "invalid-request", "{value}");
        assert!(value["message"].as_str().unwrap().contains(name), "{value}");
    }
}

#[trace("FR-255-AC-59", "FR-255-AC-24")]
#[test]
fn monitor() {
    unavailable(
        CommandLimits::monitor(command::MonitorPreparationLimits {
            work: 10000,
            storage: 10000,
        }),
        "monitor",
    );
    let dir = case();
    fs::write(dir.path().join("records.jsonl"), "").unwrap();
    fs::write(
        dir.path().join("unit.native"),
        r#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.infinite-trace/v1";
profile v = "filament.value.complete/v1";
record Load { bins: Int[0, 15]; }
temporal StaysLow using t over (s: Load) clock "steps" on origin {
    always holds(s.bins <= 6)
}
"#,
    )
    .unwrap();
    let path = request(
        dir.path(),
        json!({"format":"native-monitor/2", "accounting_policy":"filament.value.accounting/v2","request":{"models":[],"program":program(),"clauses":[{"name":"StaysLow"}],"trace":{"kind":"finite"},"records":"records.jsonl"}}),
    );
    control(&path, None);
    rejected(&path, "monitor", None);
}

fn replay_case() -> (tempfile::TempDir, Value) {
    let dir = case();
    let example: Value =
        serde_json::from_str(&command::request_example("native-replay/2", None).unwrap()).unwrap();
    let path = request(dir.path(), example.clone());
    fs::write(
        dir.path().join("source-invocation.json"),
        include_bytes!("../fixtures/cli-contract/source-invocation.json"),
    )
    .unwrap();
    fs::write(
        dir.path().join("source-pre.json"),
        include_bytes!("../fixtures/cli-contract/source-pre.json"),
    )
    .unwrap();
    // The unmodified example gets as far as recompiling the empty source.
    // A refused override must stop earlier at request admission.
    fs::write(dir.path().join("entry.fsl"), "").unwrap();
    let control = command::run(&command::RunRequest::new(&path, &Fr290)).unwrap_err();
    assert_eq!(control.value().unwrap()["stage"], "source");
    assert_eq!(control.value().unwrap()["code"], "invalid_syntax");
    (dir, example)
}

fn refused_replay_member(dir: &Path, mut body: Value, name: &str) {
    body["request"]["stage_limits"][name] = json!("17");
    let path = request(dir, body);
    let err = command::run(&command::RunRequest::new(&path, &Fr290)).unwrap_err();
    let value = err.value().unwrap();
    assert_eq!(value["code"], "invalid-request");
    assert_eq!(value["stage"], "request");
    assert_eq!(err.category().exit_code(), 20);
    let message = value["message"].as_str().unwrap();
    assert!(
        message.contains("invalid_runtime_input/unknown-member"),
        "{message}"
    );
    assert!(
        message.contains(&format!("/stage_limits/{name}")),
        "{message}"
    );
}

#[trace("FR-255-AC-59", "FR-255-AC-24")]
#[test]
fn native_replay() {
    unavailable(CommandLimits::replay(), "replay");
    let (dir, example) = replay_case();
    rejected(&dir.path().join("request.json"), "replay", None);
    for (_, name, _) in SETTINGS {
        refused_replay_member(dir.path(), example.clone(), name);
    }
}

#[trace("FR-255-AC-24")]
#[test]
fn native_replay_refuses_library_only_extraction_limits() {
    let (dir, example) = replay_case();
    for name in ["extraction.source_bytes", "extraction.lines"] {
        refused_replay_member(dir.path(), example.clone(), name);
    }
}

#[trace("FR-255-AC-24")]
#[test]
fn replay_listing_excludes_library_only_extraction_limits() {
    let names = command::accepted_settings(RunRoute::Replay);
    let mut caller = CommandLimits::replay();
    for key in [Setting::ExtractionSourceBytes, Setting::ExtractionLines] {
        let name = SettingName::Stage(key);
        assert!(!names.contains(&name));
        assert!(!caller.bounds().iter().any(|(setting, _)| *setting == key));
        assert_eq!(caller.set(name, 17).unwrap_err().setting, name);
    }
}

fn counter(dir: &Path) -> Value {
    fs::write(
        dir.join("unit.native"),
        include_str!("../fixtures/cli-contract/counter.native"),
    )
    .unwrap();
    fs::write(
        dir.join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    serde_json::from_str(
        &command::request_example("native-run/2", Some(ExportSelection::Evidence)).unwrap(),
    )
    .unwrap()
}

#[trace("FR-255-AC-59")]
#[test]
fn ordinary_export() {
    let dir = case();
    let mut body = counter(dir.path());
    body["request"]
        .as_object_mut()
        .unwrap()
        .remove("export_evidence");
    body["request"]["export"] = json!({"profile":"filament.output.tla2/v1","obligations":["Bounded"],"minimum_fidelity":"any"});
    let path = request(dir.path(), body);
    control(&path, Some(ExportSelection::Ordinary));
    rejected(&path, "export", Some(ExportSelection::Ordinary));
}

#[trace("FR-255-AC-59", "FR-255-AC-3")]
#[test]
fn evidence_defaults_and_application() {
    let defaults = CallerLimits::default().bounds();
    let refusal = fsl_foundation::setting::parse_operands(["unrecognized=1"])
        .unwrap_err()
        .to_string();
    let (_, list) = refusal.split_once("accepted settings:").unwrap();
    for (setting, name, default) in SETTINGS {
        assert_eq!(
            list.split_whitespace()
                .filter(|&entry| entry == name)
                .count(),
            1
        );
        assert_eq!(setting.name(), name);
        assert_eq!(
            defaults
                .iter()
                .filter(|(key, _)| *key == setting)
                .copied()
                .collect::<Vec<_>>(),
            vec![(setting, default)]
        );
        let operand = format!("{name}=17");
        let caller = CallerLimits::from_operands([operand.as_str()]).unwrap();
        let limits = caller.spine.evidence.bounds();
        for (other, _, published) in SETTINGS {
            assert!(limits.contains(&(other, if other == setting { 17 } else { published })));
        }
    }
}

#[trace("FR-255-AC-59")]
#[test]
fn export_evidence() {
    assert!(["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"]
        .iter()
        .all(|k| std::env::var_os(k).is_none()));
    let dir = case();
    let body = counter(dir.path());
    let path = request(dir.path(), body.clone());
    for (setting, name, _) in SETTINGS {
        let map = BTreeMap::from([(setting, 17)]);
        let result = command::run(&command::RunRequest {
            overrides: RequestOverrides {
                limits: Some(&map),
                ..Default::default()
            },
            export: Some(ExportSelection::Evidence),
            ..command::RunRequest::new(&path, &Fr290)
        })
        .unwrap();
        let doc = result.value.as_value()["export_evidence"].clone();
        assert_eq!(result.exit_code, 21, "{name}: {doc}");
        assert_eq!(doc["diagnostics"][0]["code"], "tool-unavailable", "{doc}");
        assert_eq!(doc["tool"], "tlc");
        assert_eq!(
            doc["package"],
            body["request"]["export_evidence"]["package"]
        );
    }
}
