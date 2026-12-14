// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-obligation accounting of the two export targets, `filament.output.tla2/v1`
//! and `filament.output.lean4/v1` (FSpec FR-651, FR-121, FR-811, FR-817; FSL
//! FR-756, FR-1015, FR-1022). Six cases per target: represented input, a
//! conditional mapping, an unrepresented obligation, a failed target consumer,
//! source-map identity and atomic output failure. Each case runs a
//! `native-run/1` request through the command adapter and reads the export
//! outcome, the records and the file system.

use crate::plan_export_surface::{braking_request, counter_request, COUNTER_UNIT};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug)]
enum Target {
    Tla,
    Lean,
}

impl Target {
    fn profile(self) -> &'static str {
        match self {
            Self::Tla => "filament.output.tla2/v1",
            Self::Lean => "filament.output.lean4/v1",
        }
    }

    fn family(self) -> &'static str {
        match self {
            Self::Tla => "tla",
            Self::Lean => "lean",
        }
    }

    /// The comment marker that opens each `fsl:` source comment (FSpec FR-814).
    fn comment(self) -> &'static str {
        match self {
            Self::Tla => "\\* fsl: ",
            Self::Lean => "-- fsl: ",
        }
    }

    /// The evidence tool whose profile is this target's (FR-1022 "Binding").
    fn tool(self) -> &'static str {
        match self {
            Self::Tla => "tlc",
            Self::Lean => "lean",
        }
    }
}

/// The counter unit with a temporal profile and `tail` appended.
fn counter_unit_with(tail: &str) -> String {
    let unit = COUNTER_UNIT.replace(
        "model Counter",
        "profile t = \"filament.temporal.infinite-trace/v1\";\nmodel Counter",
    );
    format!("{unit}{tail}")
}

/// `temporal T` over the counter: a future clause the target can state.
const TEMPORAL_T: &str = "temporal T using t over (c: Counter::Counter) clock \"model-steps\" \
     on origin { holds(c.value >= 1) until holds(c.value >= 3) }\n";

/// `hyper Equal`: a hyperproperty with two universal trace quantifiers, which
/// FSpec FR-651 "Fidelity" maps `conditional` under either target.
const HYPER_EQUAL: &str = "hyper Equal using t over behaviours (c: Counter::Counter) \
     forall trace a of Counter forall trace b of Counter \
     { always holds(c.value @ a = c.value @ b) }\n";

/// Writes the counter request into `directory` with `member`, replaces its
/// unit with `unit` when given, and drops `initial` when `fixed` is false.
fn counter_case(directory: &Path, unit: Option<&str>, member: Value, fixed: bool) -> PathBuf {
    let path = counter_request(directory, member);
    if let Some(unit) = unit {
        std::fs::write(directory.join("unit.native"), unit).unwrap();
    }
    if !fixed {
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        request["request"]["export"]
            .as_object_mut()
            .unwrap()
            .remove("initial");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    }
    path
}

/// Runs the request at `path`: its exit code and its run document.
fn run(path: &Path) -> (u8, Value) {
    match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// Runs the request at `path` as an `export --evidence` request.
fn run_evidence(path: &Path) -> (u8, Value) {
    use fsl_command::command::{ExportSelection, RequestOverrides, RunLimits};
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        export: Some(ExportSelection::Evidence),
        limits: RunLimits::default(),
        overrides: RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn export_member(target: Target, obligations: &[&str]) -> Value {
    json!({"profile": target.profile(), "obligations": obligations})
}

/// FSpec FR-121-AC-2 and FR-125-AC-3 for every record of an assembled export:
/// a `preserved` record has no condition or cause and at least one region, a
/// `conditional` one a nonempty condition list and at least one region, an
/// `unrepresented` or `refused` one a cause and no region; every region lies
/// inside `target_text`.
fn assert_record_invariants(export: &Value) {
    let text = export["target_text"].as_str().expect("target text");
    for record in export["records"].as_array().expect("records") {
        let regions = record["regions"].as_array().expect("regions");
        let conditions = record["conditions"].as_array().expect("conditions");
        let causes = record["causes"].as_array().expect("causes");
        match record["disposition"].as_str() {
            Some("preserved") => {
                assert!(conditions.is_empty() && causes.is_empty(), "{record}");
                assert!(
                    !regions.is_empty(),
                    "a preserved record claims a region: {record}"
                );
            }
            Some("conditional") => {
                assert!(!conditions.is_empty(), "{record}");
                assert!(
                    !regions.is_empty(),
                    "a conditional record claims a region: {record}"
                );
            }
            Some("unrepresented" | "refused") => {
                assert!(!causes.is_empty(), "{record}");
                assert!(regions.is_empty(), "{record}");
            }
            other => panic!("disposition {other:?}: {record}"),
        }
        for region in regions {
            let start = region[0].as_u64().unwrap() as usize;
            let end = region[1].as_u64().unwrap() as usize;
            assert!(
                start < end && end <= text.len(),
                "{region} in {}",
                text.len()
            );
        }
    }
}

// ---- represented input ------------------------------------------------------

fn represented_input(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded"]);
    member["output"] = json!({"file": "m.out"});
    let path = counter_case(directory.path(), None, member, true);
    let (exit, value) = run(&path);
    let export = &value["export"];
    assert_eq!(export["status"], "assembled", "{value}");
    assert_eq!(exit, 0, "{value}");
    let records = export["records"].as_array().unwrap();
    assert_eq!(records.len(), 1, "{value}");
    assert_eq!(records[0]["obligation"], "Bounded", "{value}");
    assert_eq!(records[0]["disposition"], "preserved", "{value}");
    assert_record_invariants(export);
    let text = export["target_text"].as_str().unwrap();
    let ob = match target {
        Target::Tla => "c_Bounded ==",
        Target::Lean => "def Ob_Bounded : Prop",
    };
    let claimed: Vec<&str> = records[0]["regions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|region| {
            &text[region[0].as_u64().unwrap() as usize..region[1].as_u64().unwrap() as usize]
        })
        .collect();
    assert!(
        claimed.iter().any(|body| body.starts_with(ob)),
        "a region of Bounded states it ({ob}): {claimed:?}"
    );
    assert_eq!(
        std::fs::read(directory.path().join("m.out")).unwrap(),
        text.as_bytes()
    );
}

/// FSpec FR-651-AC-1, FR-121-AC-2: the counter's `Bounded` exports to TLA+
/// `preserved` with a region that states it, and the file holds the text.
#[test]
#[trace("FSpec-TC-1604", "FSpec-FR-651-AC-1")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2")]
#[trace("TC-2106", "FR-756-AC-1")]
fn tla_represented_input_is_preserved_with_its_region() {
    represented_input(Target::Tla);
}

/// FSpec FR-651-AC-2, FR-121-AC-2: the same under Lean, `Ob_Bounded` claimed.
#[test]
#[trace("FSpec-TC-1604", "FSpec-FR-651-AC-2")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2")]
#[trace("TC-2106", "FR-756-AC-1")]
fn lean_represented_input_is_preserved_with_its_region() {
    represented_input(Target::Lean);
}

// ---- conditional mapping ----------------------------------------------------

/// FSpec FR-811 "Coverage" (FR-813-AC-7): a temporal clause over an object
/// type with no `initial` snapshot is `conditional` with
/// `bounded-identity-universe` under TLA+, with its regions.
#[test]
#[trace("FSpec-TC-1970", "FSpec-FR-811-AC-5")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2")]
fn tla_conditional_mapping_names_its_condition_and_regions() {
    let directory = tempfile::tempdir().unwrap();
    let path = counter_case(
        directory.path(),
        Some(&counter_unit_with(TEMPORAL_T)),
        export_member(Target::Tla, &["T"]),
        false,
    );
    let (exit, value) = run(&path);
    let export = &value["export"];
    assert_eq!(export["status"], "assembled", "{value}");
    assert_eq!(exit, 0, "{value}");
    let record = &export["records"][0];
    assert_eq!(record["disposition"], "conditional", "{value}");
    assert_eq!(
        record["conditions"][0]["type"], "bounded-identity-universe",
        "{value}"
    );
    assert_record_invariants(export);
}

/// FSpec FR-651 "Fidelity", FR-121: a hyperproperty is an obligation of the
/// program, never a `refused` `not-an-obligation` record. This build lowers
/// no hyperproperty, so the export stops with the typed refusal of a
/// construct it does not lower (FSpec FR-811 "Decision", FR-817), naming the
/// clause's node, exit 21, with no package, no text and no file, even under
/// `minimum_fidelity` `any` beside an obligation it does lower.
fn hyper_obligation(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded", "Equal"]);
    member["minimum_fidelity"] = json!("any");
    member["output"] = json!({"file": "m.out"});
    let path = counter_case(
        directory.path(),
        Some(&counter_unit_with(HYPER_EQUAL)),
        member,
        true,
    );
    let (exit, value) = run(&path);
    let export = &value["export"];
    assert_eq!(export["status"], "refused", "{value}");
    let refusal = &export["refusal"];
    assert_eq!(refusal["code"], "unimplemented_capability", "{value}");
    assert_eq!(refusal["cause"], "unimplemented-meaning", "{value}");
    assert_eq!(refusal["target"], target.family(), "{value}");
    let construct = refusal["construct"].as_str().unwrap();
    assert_eq!(
        refusal["capability"],
        format!("export:{}:{construct}", target.family()),
        "{value}"
    );
    assert!(refusal["node"].is_string(), "{value}");
    assert!(!value.to_string().contains("not-an-obligation"), "{value}");
    assert!(export.get("target_text").is_none(), "{value}");
    assert!(export.get("package").is_none(), "{value}");
    assert!(!directory.path().join("m.out").exists());
    assert_eq!(exit, 21, "{value}");
}

/// The TLA+ side of [`hyper_obligation`].
#[test]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-1")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2")]
fn tla_hyperproperty_obligation_is_a_typed_refusal_not_a_record() {
    hyper_obligation(Target::Tla);
}

/// The Lean side of [`hyper_obligation`].
#[test]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-1")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2")]
fn lean_hyperproperty_obligation_is_a_typed_refusal_not_a_record() {
    hyper_obligation(Target::Lean);
}

// ---- unrepresented obligation ----------------------------------------------

/// FSpec FR-811-AC-6/AC-7: `SlowEnough` over `Braking` under `any` is
/// `unrepresented` with one `target-unrepresentable` cause per flow node, its
/// record claims no region, and its closure's representable nodes are still
/// written, each with a `name_map` entry, so the file is never an empty
/// module.
fn unrepresented_obligation(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["SlowEnough"]);
    member["minimum_fidelity"] = json!("any");
    member["output"] = json!({"file": "m.out"});
    let path = braking_request(directory.path(), member);
    let (exit, value) = run(&path);
    let export = &value["export"];
    assert_eq!(export["status"], "assembled", "{value}");
    assert_eq!(exit, 0, "{value}");
    let record = &export["records"][0];
    assert_eq!(record["disposition"], "unrepresented", "{value}");
    let causes = record["causes"].as_array().unwrap();
    assert!(!causes.is_empty(), "{value}");
    for cause in causes {
        assert_eq!(cause["kind"], "target-unrepresentable", "{cause}");
        assert_eq!(cause["target"], target.family(), "{cause}");
        assert!(cause["node"].is_string(), "{cause}");
    }
    assert_record_invariants(export);
    let names = export["name_map"].as_array().unwrap();
    assert!(
        names.iter().any(|entry| entry["name"] == "Init"),
        "the mode skeleton's Init is written and named: {value}"
    );
    let text = export["target_text"].as_str().unwrap();
    assert!(
        text.contains("Moving") && text.contains("Stopped"),
        "{text}"
    );
    let skeleton: &[&str] = match target {
        Target::Tla => &[
            "VARIABLES mode_Braking",
            "Init == ",
            "jump_Braking_N_Moving_N_0 ==",
            "CONSTANT F_flow_Braking_N_Moving_N_",
        ],
        Target::Lean => &[
            "structure State where\n  mode_Braking : String",
            "def Init (s : State) : Prop",
            "def jump_Braking_N_Moving_N_0 (s s' : State) : Prop",
            "def F_flow_Braking_N_Moving_N_",
            ": Type := State -> State -> Q -> Q -> Prop",
            "def c_SlowEnough (o_h : Q -> State) : Prop",
        ],
    };
    for part in skeleton {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(text.is_ascii(), "{text}");
    assert!(
        !text.contains("theorem") && !text.contains("sorry"),
        "{text}"
    );
    assert_eq!(
        std::fs::read(directory.path().join("m.out")).unwrap(),
        text.as_bytes()
    );
}

#[test]
#[trace("FSpec-TC-2029", "FSpec-FR-811-AC-6")]
#[trace("FSpec-TC-2040", "FSpec-FR-811-AC-7")]
fn tla_unrepresented_obligation_keeps_causes_and_skeleton() {
    unrepresented_obligation(Target::Tla);
}

#[test]
#[trace("FSpec-TC-2029", "FSpec-FR-811-AC-6")]
#[trace("FSpec-TC-2040", "FSpec-FR-811-AC-7")]
fn lean_unrepresented_obligation_keeps_causes_and_skeleton() {
    unrepresented_obligation(Target::Lean);
}

/// FR-447's `Braking` with `SlowEnough` under the counter's profile `t`.
const BRAKING_TAIL: &str = "hybrid Braking using t {\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; }\n\
     }\n\
     temporal SlowEnough using t over (h: Braking) clock \"model-time\" \
     on origin { always holds(h.v < 30) }\n";

/// FSpec FR-811 "Representable nodes": a request that holds an obligation
/// the target states beside an unrepresented hybrid one writes both, the
/// stated obligation's regions still naming its own definitions and the
/// hybrid's mode skeleton joined into the same module with its names.
fn mixed_obligations(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded", "SlowEnough"]);
    member["minimum_fidelity"] = json!("any");
    member["output"] = json!({"file": "m.out"});
    let unit = counter_unit_with(BRAKING_TAIL);
    let path = counter_case(directory.path(), Some(&unit), member, true);
    let (exit, value) = run(&path);
    let export = &value["export"];
    assert_eq!(export["status"], "assembled", "{value}");
    assert_eq!(exit, 0, "{value}");
    assert_eq!(export["records"][0]["disposition"], "preserved", "{value}");
    assert_eq!(
        export["records"][1]["disposition"], "unrepresented",
        "{value}"
    );
    assert_record_invariants(export);
    let text = export["target_text"].as_str().unwrap();
    let ob = match target {
        Target::Tla => "c_Bounded ==",
        Target::Lean => "def Ob_Bounded : Prop",
    };
    let regions = export["records"][0]["regions"].as_array().unwrap();
    assert!(
        regions
            .iter()
            .any(|region| { text[region[0].as_u64().unwrap() as usize..].starts_with(ob) }),
        "a region of Bounded starts at its definition: {value}"
    );
    let names = export["name_map"].as_array().unwrap();
    let init = match target {
        Target::Tla => "Init_Braking",
        Target::Lean => "Init",
    };
    for name in [init, "mode_Braking", "jump_Braking_N_Moving_N_0"] {
        assert!(
            names.iter().any(|entry| entry["name"] == name),
            "{name}: {value}"
        );
    }
    assert!(text.contains("\"Moving\""), "{text}");
    if let Target::Lean = target {
        assert!(text.contains("namespace H_Braking\n"), "{text}");
    } else {
        assert!(text.lines().nth(1).unwrap().contains("Reals"), "{text}");
    }
    assert_eq!(
        std::fs::read(directory.path().join("m.out")).unwrap(),
        text.as_bytes()
    );
}

#[test]
#[trace("FSpec-TC-2040", "FSpec-FR-811-AC-7")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-1")]
fn tla_mixed_obligations_write_the_skeleton_beside_the_lowered_module() {
    mixed_obligations(Target::Tla);
}

#[test]
#[trace("FSpec-TC-2040", "FSpec-FR-811-AC-7")]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-1")]
fn lean_mixed_obligations_write_the_skeleton_beside_the_lowered_module() {
    mixed_obligations(Target::Lean);
}

// ---- failed target consumer -------------------------------------------------

/// FR-1022-AC-20/AC-23 (TLC) and FR-1022-AC-1 (Lean): a bound evidence
/// request whose tool the host does not provide settles `unsupported` with
/// `tool-unavailable`, exit 21, and never a verdict.
fn evidence_without_tool(target: Target) {
    for variable in [
        "FSL_TOOL_JAVA",
        "FSL_TOOL_TLA2TOOLS",
        "FSL_TOOL_LEAN",
        "FSL_TOOL_LEAN4CHECKER",
    ] {
        assert!(std::env::var_os(variable).is_none(), "{variable} is set");
    }
    let directory = tempfile::tempdir().unwrap();
    let path = counter_case(
        directory.path(),
        None,
        export_member(target, &["Bounded"]),
        true,
    );
    let (exit, exported) = run(&path);
    assert_eq!(exit, 0, "{exported}");
    let package = exported["export"]["package"].clone();
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let nested = request["request"]
        .as_object_mut()
        .unwrap()
        .remove("export")
        .unwrap();
    request["request"]["export_evidence"] = json!({
        "package": package, "obligation": "Bounded", "tool": target.tool(),
        "export": nested, "artifact": "absent-artifact"
    });
    let evidence = directory.path().join("evidence.json");
    std::fs::write(&evidence, serde_json::to_vec(&request).unwrap()).unwrap();
    let (exit, value) = run_evidence(&evidence);
    let result = &value["export_evidence"];
    assert_eq!(result["value"], "unsupported", "{value}");
    assert_eq!(
        result["diagnostics"][0]["code"], "tool-unavailable",
        "{value}"
    );
    assert_eq!(exit, 21, "{value}");
}

#[test]
#[trace("TC-2872", "FR-1022-AC-20")]
#[trace("TC-2872", "FR-1022-AC-23")]
fn tla_evidence_without_tlc_settles_tool_unavailable() {
    evidence_without_tool(Target::Tla);
}

#[test]
#[trace("TC-2872", "FR-1022-AC-1")]
#[trace("TC-2872", "FR-1022-AC-23")]
fn lean_evidence_without_lean_settles_tool_unavailable() {
    evidence_without_tool(Target::Lean);
}

/// FR-1015-AC-20: an observer the build runs whose tool the host lacks
/// (TLC with neither `FSL_TOOL_JAVA` nor `FSL_TOOL_TLA2TOOLS` set) refuses
/// `unsupported_projection`/`tool-unavailable` naming the observer and the
/// tool, and one the build has no backend for (`lean`) refuses
/// `unsupported-requested-capability`; each exits 21 with `details`
/// `{"path": "/request/export/observer"}`, no package, no target text, no
/// stage and no file.
fn observer_without_tool(target: Target, observer: &str, cause: &str) {
    for variable in ["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"] {
        assert!(std::env::var_os(variable).is_none(), "{variable} is set");
    }
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded"]);
    member["observer"] = json!(observer);
    let file = match target {
        Target::Tla => "m.tla",
        Target::Lean => "m.lean",
    };
    member["output"] = json!({"file": file});
    let path = counter_case(directory.path(), None, member, true);
    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .expect("an observer refusal is a result");
    let value: Value = serde_json::from_str(&result.value.to_string()).unwrap();
    let export = &value["export"];
    assert_eq!(export["status"], "refused", "{value}");
    let refusal = &export["refusal"];
    assert_eq!(refusal["code"], "unsupported_projection", "{value}");
    assert_eq!(refusal["cause"], cause, "{value}");
    assert_eq!(refusal["capability"], "observer", "{value}");
    assert_eq!(refusal["observer"], observer, "{value}");
    assert!(
        refusal["reason"]
            .as_str()
            .is_some_and(|reason| !reason.is_empty()),
        "{value}"
    );
    assert_eq!(
        refusal["details"],
        json!({"path": "/request/export/observer"}),
        "{value}"
    );
    let mut members: Vec<&str> = refusal
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    members.sort_unstable();
    let mut expected = vec![
        "capability",
        "cause",
        "code",
        "details",
        "observer",
        "reason",
    ];
    if cause == "tool-unavailable" {
        assert_eq!(refusal["tool"], observer, "{value}");
        expected.push("tool");
    }
    expected.sort_unstable();
    assert_eq!(members, expected, "{value}");
    assert!(export.get("target_text").is_none(), "{value}");
    assert!(export.get("package").is_none(), "{value}");
    assert!(!directory.path().join(file).exists());
    assert_eq!(result.exit_code, 21, "{value}");
    let document = crate::plan_export_surface::outcome_json(
        result.outcome.as_ref().expect("an outcome document"),
    );
    assert_eq!(document["last_stage"], Value::Null, "{document}");
    assert_eq!(document["diagnostics"][0]["cause"], cause, "{document}");
}

#[test]
#[trace("TC-3020", "FR-1015-AC-20")]
fn tla_observer_without_tlc_refuses_with_no_file() {
    observer_without_tool(Target::Tla, "tlc", "tool-unavailable");
}

#[test]
#[trace("TC-3020", "FR-1015-AC-20")]
fn lean_observer_without_lean_refuses_with_no_file() {
    observer_without_tool(Target::Lean, "lean", "unsupported-requested-capability");
}

// ---- source-map identity ----------------------------------------------------

/// FR-756-AC-1, FSpec FR-651-AC-1/AC-2: each region of the record carries, on
/// the comment line before it, its source obligation's node identity and
/// span; that span in the unit text is the clause body, and the `name_map`
/// entry of the obligation's definition names the same node and span.
fn source_map_identity(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let path = counter_case(
        directory.path(),
        None,
        export_member(target, &["Bounded"]),
        true,
    );
    let (exit, value) = run(&path);
    assert_eq!(exit, 0, "{value}");
    let export = &value["export"];
    let text = export["target_text"].as_str().unwrap();
    let source = std::fs::read_to_string(directory.path().join("unit.native")).unwrap();
    let regions = export["records"][0]["regions"].as_array().unwrap();
    assert!(!regions.is_empty(), "{value}");
    let mut identities = std::collections::BTreeSet::new();
    for region in regions {
        let start = region[0].as_u64().unwrap() as usize;
        let before = text[..start].trim_end_matches('\n');
        let comment = before.rsplit('\n').next().unwrap();
        let rest = comment
            .strip_prefix(target.comment())
            .unwrap_or_else(|| panic!("a region follows an fsl: comment: {comment:?}"));
        let (node, span) = rest.rsplit_once(' ').unwrap();
        let (_, offsets) = span.rsplit_once(':').unwrap();
        let (from, to) = offsets.split_once('-').unwrap();
        let (from, to): (usize, usize) = (from.parse().unwrap(), to.parse().unwrap());
        assert!(
            source[from..to].contains("self.value <= 5"),
            "the span {from}-{to} is Bounded's clause: {:?}",
            &source[from..to]
        );
        identities.insert((node.to_owned(), from, to));
    }
    assert_eq!(identities.len(), 1, "one source obligation: {identities:?}");
    let (node, from, to) = identities.into_iter().next().unwrap();
    let ob = match target {
        Target::Tla => "c_Bounded",
        Target::Lean => "Ob_Bounded",
    };
    let entry = export["name_map"]
        .as_array()
        .unwrap()
        .iter()
        .find(|entry| entry["name"] == ob)
        .unwrap_or_else(|| panic!("{ob} has a name_map entry: {value}"));
    assert_eq!(entry["node"], node.as_str(), "{entry}");
    assert_eq!(entry["region"], json!([from, to]), "{entry}");
}

#[test]
#[trace("TC-2106", "FR-756-AC-1")]
#[trace("FSpec-TC-1604", "FSpec-FR-651-AC-1")]
fn tla_source_map_names_the_obligation_identity_and_span() {
    source_map_identity(Target::Tla);
}

#[test]
#[trace("TC-2106", "FR-756-AC-1")]
#[trace("FSpec-TC-1604", "FSpec-FR-651-AC-2")]
fn lean_source_map_names_the_obligation_identity_and_span() {
    source_map_identity(Target::Lean);
}

// ---- atomic output failure --------------------------------------------------

/// FSpec FR-817-AC-15 and AC-3: an assembled export whose file cannot be
/// written exits 30 `output-failure` and creates nothing; an export below its
/// floor writes no file.
fn atomic_output_failure(target: Target) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded"]);
    member["output"] = json!({"file": "missing-directory/m.out"});
    let path = counter_case(directory.path(), None, member, true);
    let (exit, value) = run(&path);
    assert_eq!(exit, 30, "{value}");
    assert_eq!(value["code"], "output-failure", "{value}");
    assert!(!directory.path().join("missing-directory").exists());

    let below = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["SlowEnough"]);
    member["output"] = json!({"file": "m.out"});
    let path = braking_request(below.path(), member);
    let (exit, value) = run(&path);
    assert_eq!(exit, 21, "{value}");
    assert_eq!(value["export"]["status"], "refused", "{value}");
    assert!(!below.path().join("m.out").exists());
}

#[test]
#[trace("FSpec-TC-2047", "FSpec-FR-817-AC-15")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-3")]
fn tla_output_failure_leaves_no_file() {
    atomic_output_failure(Target::Tla);
}

#[test]
#[trace("FSpec-TC-2047", "FSpec-FR-817-AC-15")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-3")]
fn lean_output_failure_leaves_no_file() {
    atomic_output_failure(Target::Lean);
}
