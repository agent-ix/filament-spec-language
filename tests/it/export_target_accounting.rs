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
    match fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        path,
        &mut crate::negotiation::Fr290,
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
    match fsl_command::command::run(&mut fsl_command::command::RunRequest {
        export: Some(ExportSelection::Evidence),
        limits: RunLimits::default(),
        overrides: RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(path, &mut crate::negotiation::Fr290)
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

/// The host tool variables FSL reads (FR-1022 "Host tools").
const TOOL_VARIABLES: [&str; 5] = [
    "FSL_TOOL_JAVA",
    "FSL_TOOL_TLA2TOOLS",
    "FSL_TOOL_LEAN",
    "FSL_TOOL_LEAN4CHECKER",
    "FSL_TOOL_BWRAP",
];

/// Set in a child of this test binary that runs one missing-tool case.
const ISOLATED: &str = "FSL_EXPORT_ACCOUNTING_ISOLATED";

/// Runs `case` on a host with no tool configured, whatever the parent's
/// environment: this binary re-runs only `test` in a child process with
/// every [`TOOL_VARIABLES`] entry removed, and the child runs `case`.
fn without_host_tools(test: &str, case: impl FnOnce()) {
    if std::env::var_os(ISOLATED).is_some() {
        for variable in TOOL_VARIABLES {
            assert!(std::env::var_os(variable).is_none(), "{variable} is set");
        }
        case();
        return;
    }
    let name = format!("export_target_accounting::{test}");
    let mut child = std::process::Command::new(std::env::current_exe().unwrap());
    child
        .args(["--exact", &name, "--test-threads=1"])
        .env(ISOLATED, "1");
    for variable in TOOL_VARIABLES {
        child.env_remove(variable);
    }
    let output = child.output().expect("the isolated child runs");
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(output.status.success(), "{stdout}\n{stderr}");
    assert!(
        stdout.contains("test result: ok. 1 passed"),
        "the child ran {name}: {stdout}"
    );
}

/// Every `name_map` entry is keyed once by its name and binding (FSpec
/// FR-817-AC-19), and the entries are in that order.
fn assert_names_unique(export: &Value) {
    let names = export["name_map"].as_array().expect("name_map");
    let keys: Vec<(&str, Option<&str>)> = names
        .iter()
        .map(|entry| (entry["name"].as_str().unwrap(), entry["binding"].as_str()))
        .collect();
    for pair in keys.windows(2) {
        assert!(
            pair[0] < pair[1],
            "{:?} then {:?}: {export}",
            pair[0],
            pair[1]
        );
    }
}

/// The blank-line-separated definitions of a Lean file, comments dropped.
fn lean_definitions(text: &str) -> Vec<String> {
    text.split("\n\n")
        .map(|block| {
            block
                .lines()
                .filter(|line| !line.starts_with("-- fsl: "))
                .collect::<Vec<_>>()
                .join("\n")
        })
        .collect()
}

/// FSpec FR-812: a Lean `Q` is a rational only under `Q_wf`, a positive
/// denominator in lowest terms. The skeleton defines `Q_wf` exactly; guards
/// every rational field of `State` by it in `State_wf`; requires `State_wf`
/// of `Init`'s state, of both states of every jump and every flow, `Q_wf` of
/// every flow's step, and of every time a formula reads; the claim reads a
/// behaviour only when each of its states is well formed; and every `Q.mk`
/// it writes is a literal in lowest terms or one of the normalising
/// operations, so no pair such as `Q.mk 0 0` enters through the text.
fn assert_lean_rationals_guarded(text: &str, variables: &[&str]) {
    assert!(
        text.contains("def Q_wf (x : Q) : Prop := 0 < x.den /\\ x.num.natAbs.gcd x.den = 1"),
        "{text}"
    );
    let guards = variables
        .iter()
        .map(|variable| format!("Q_wf s.{variable}"))
        .collect::<Vec<_>>()
        .join(" /\\ ");
    assert!(
        text.contains(&format!("def State_wf (s : State) : Prop :=\n  {guards}")),
        "every rational field is guarded: {text}"
    );
    for variable in variables {
        assert!(
            text.contains(&format!("  {variable} : Q")),
            "{variable}: {text}"
        );
    }
    let definitions = lean_definitions(text);
    let mut seen = [0_usize; 4];
    for definition in &definitions {
        if definition.starts_with("def Init (s : State) : Prop :=") {
            seen[0] += 1;
            assert!(
                definition.contains(":=\n  State_wf s /\\ ("),
                "{definition}"
            );
        } else if definition.starts_with("def jump_") {
            seen[1] += 1;
            assert!(
                definition.contains(":=\n  State_wf s /\\\n  State_wf s' /\\\n"),
                "{definition}"
            );
        } else if definition.starts_with("def flow_") {
            seen[2] += 1;
            assert!(
                definition.contains(
                    ":=\n  State_wf pre /\\ State_wf post /\\ Q_wf dt /\\\n  R pre post dt "
                ),
                "{definition}"
            );
        } else if definition.starts_with("def F_hybrid_") && definition.contains("{T : Type}") {
            assert!(definition.contains("(W : T -> Prop)"), "{definition}");
            for quantifier in ["(forall t, (", "(exists t, ("] {
                for (at, _) in definition.match_indices(quantifier) {
                    assert!(
                        definition[at + quantifier.len()..].starts_with("W t /\\ "),
                        "{definition}"
                    );
                }
            }
        } else if definition.starts_with("def c_") {
            seen[3] += 1;
            assert!(
                definition.contains("(forall t, Q_wf t -> State_wf (o_h t)) -> F_hybrid_")
                    && definition.ends_with(" Q_wf o_h 0"),
                "{definition}"
            );
        }
    }
    assert!(seen.iter().all(|count| *count > 0), "{seen:?}: {text}");
    for (at, _) in text.match_indices("Q.mk ") {
        let rest = &text[at + "Q.mk ".len()..];
        if rest.starts_with("(n / Int.ofNat g) (d / g)")
            || rest.starts_with("(-a.num) a.den")
            || rest.starts_with("0 1")
        {
            continue;
        }
        let literal = rest
            .strip_prefix('(')
            .and_then(|rest| rest.split_once(") "))
            .and_then(|(numerator, rest)| {
                let denominator: String = rest.chars().take_while(char::is_ascii_digit).collect();
                Some((
                    numerator.parse::<i64>().ok()?,
                    denominator.parse::<u64>().ok()?,
                ))
            });
        let (numerator, denominator) =
            literal.unwrap_or_else(|| panic!("an unchecked Q.mk: {}", &rest[..rest.len().min(40)]));
        let (mut a, mut b) = (numerator.unsigned_abs(), denominator);
        while b != 0 {
            (a, b) = (b, a % b);
        }
        assert!(
            denominator > 0 && a == 1,
            "Q.mk ({numerator}) {denominator} is not in lowest terms"
        );
    }
}

/// Compiles the counter-family request at `path` into `package.json` beside
/// it and returns the request of the same export over that admitted package
/// (the package route) and the checked package.
fn package_route(directory: &Path, path: &Path) -> (PathBuf, Value) {
    let request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut compile = request.clone();
    compile["format"] = json!("native-compile/1");
    let body = compile["request"].as_object_mut().unwrap();
    body.remove("export");
    body.insert("output".to_owned(), json!({"package": "package.json"}));
    body.insert(
        "handoff".to_owned(),
        json!({"directory": "handoff", "package_name": "test:w21:unit.native",
            "native_join": {"storage": 1_u64 << 24}}),
    );
    let compile_path = directory.join("compile.json");
    std::fs::write(&compile_path, compile.to_string()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the unit compiles to a checked package");
    let mut package = request;
    let body = package["request"].as_object_mut().unwrap();
    body.remove("program");
    body.insert(
        "package".to_owned(),
        json!({"file": "package.json", "equality": "handoff/equality.json",
            "source_package": {"identity": "test:w21:unit.native", "version": "1"}}),
    );
    let package_path = directory.join("package-request.json");
    std::fs::write(&package_path, package.to_string()).unwrap();
    let mut checked: Value =
        serde_json::from_slice(&std::fs::read(directory.join("package.json")).unwrap()).unwrap();
    fsl_package::wire_id::resolve_operand_slots_bounded(
        &mut checked,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the native operand slots resolve");
    (package_path, checked)
}

/// The canonical node id, `node_tag/semantic_form` construct and first
/// source region (the FR-817 `locus`) of the claim named `name`.
fn claim_declaration(checked: &Value, name: &str) -> (String, String, Value) {
    let row = checked["claim_names"]
        .as_array()
        .expect("claim names")
        .iter()
        .find(|row| row["name"] == name)
        .unwrap_or_else(|| panic!("{name} has a claim name row"));
    let id = &row["declaration"];
    let node = checked["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["node_id"] == *id)
        .expect("the declaration is a node");
    let construct = format!(
        "{}/{}",
        node["node_tag"].as_str().unwrap(),
        node["semantic_form"].as_str().unwrap()
    );
    let locus = checked["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["node_id"] == *id)
        .find_map(|entry| entry["regions"].as_array()?.first())
        .map_or(Value::Null, |region| {
            let mut region = region.clone();
            region["kind"] = json!("region");
            region
        });
    let id: fsl_package::CheckedNodeId = serde_json::from_value(id.clone()).unwrap();
    let text = fsl_replay::shared_wire::node_id_text::node_text(&id).unwrap();
    (text, construct, locus)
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

/// FR-1015-AC-21: the no-initial conditional TLA+ prelude is charged by
/// declaration even though its CONSTANTS, ASSUME and VARIABLES lines touch.
#[test]
#[trace("TC-3020", "FR-1015-AC-21")]
fn tla_conditional_prelude_steps_have_an_exact_boundary() {
    let directory = tempfile::tempdir().unwrap();
    let unit = counter_unit_with(TEMPORAL_T);
    let mut unbounded_member = export_member(Target::Tla, &["T"]);
    unbounded_member["output"] = json!({"file": "unbounded.tla"});
    let unbounded_path = counter_case(directory.path(), Some(&unit), unbounded_member, false);
    let (unbounded_exit, unbounded) = run(&unbounded_path);
    assert_eq!(unbounded_exit, 0, "{unbounded}");
    let text = unbounded["export"]["target_text"]
        .as_str()
        .expect("target text");
    let lines: Vec<_> = text.lines().collect();
    let constants = lines
        .iter()
        .position(|line| line.starts_with("CONSTANTS "))
        .expect("conditional prelude CONSTANTS");
    let variables = lines
        .iter()
        .position(|line| line.starts_with("VARIABLES "))
        .expect("conditional prelude VARIABLES");
    assert!(variables > constants + 1, "{text}");
    assert!(
        lines[constants + 1..variables]
            .iter()
            .all(|line| line.starts_with("ASSUME ")),
        "{text}"
    );
    let prelude_statements = 2 + lines[constants + 1..variables].len();
    let n = text
        .split("\n\n")
        .filter_map(|block| {
            let statements: Vec<_> = block
                .lines()
                .filter(|line| {
                    !line.starts_with("\\*")
                        && !line.starts_with("---- MODULE")
                        && *line != "===="
                        && !line.starts_with("EXTENDS ")
                })
                .collect();
            (!statements.is_empty()).then_some(statements)
        })
        .map(|statements| {
            if statements.iter().any(|line| line.starts_with("CONSTANTS ")) {
                prelude_statements
            } else {
                1
            }
        })
        .sum::<usize>();

    // Determine the classification charge independently through export.nodes.
    let classification_charge = (1..256)
        .find(|bound| {
            let mut member = export_member(Target::Tla, &["T"]);
            member["limits"] = json!({"export.nodes": bound});
            let path = counter_case(directory.path(), Some(&unit), member, false);
            run(&path).1["export"]["status"] == "assembled"
        })
        .expect("the conditional export fits within the node search bound");
    let exact_steps = classification_charge + n;

    let mut exact_member = export_member(Target::Tla, &["T"]);
    exact_member["output"] = json!({"file": "exact.tla"});
    exact_member["limits"] = json!({"export.steps": exact_steps});
    let exact_path = counter_case(directory.path(), Some(&unit), exact_member, false);
    let (exit, exact) = run(&exact_path);
    assert_eq!(exit, 0, "{exact}");
    let exact_text = exact["export"]["target_text"]
        .as_str()
        .expect("target text");
    assert_eq!(exact_text, text);
    assert_eq!(
        std::fs::read(directory.path().join("exact.tla")).unwrap(),
        text.as_bytes()
    );

    let mut under_member = export_member(Target::Tla, &["T"]);
    under_member["output"] = json!({"file": "under.tla"});
    under_member["limits"] = json!({"export.steps": exact_steps - 1});
    let under_path = counter_case(directory.path(), Some(&unit), under_member, false);
    let (exit, under) = run(&under_path);
    assert_eq!(exit, 22, "{under}");
    assert_eq!(under["export"]["status"], "incomplete", "{under}");
    assert_eq!(under["export"]["records"], json!([]), "{under}");
    assert_eq!(under["export"]["cause"]["type"], "limit-reached", "{under}");
    assert_eq!(under["export"]["cause"]["limit"], "steps", "{under}");
    assert_eq!(
        under["export"]["cause"]["value"],
        exact_steps - 1,
        "{under}"
    );
    assert_eq!(
        under["export"]["cause"]["setting"], "export.steps",
        "{under}"
    );
    assert!(under["export"].get("target_text").is_none(), "{under}");
    assert!(under["export"].get("package").is_none(), "{under}");
    assert!(!directory.path().join("under.tla").exists());
}

/// FSpec FR-651 "Fidelity", FR-121: a hyperproperty is an obligation of the
/// program, never a `refused` `not-an-obligation` record. This build lowers
/// no hyperproperty, so the export stops with the typed refusal of a
/// construct it does not lower (FSpec FR-811 "Decision", FR-817), exit 21,
/// with no package, no text and no file, even under `minimum_fidelity`
/// `any` beside an obligation it does lower. The source route and the
/// admitted package route give the same refusal, and its `node`,
/// `construct` and `locus` are those of `Equal`'s declaration in the checked
/// package.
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
    let (package_path, checked) = package_route(directory.path(), &path);
    let (node, construct, locus) = claim_declaration(&checked, "Equal");
    assert!(locus.is_object(), "Equal has a source region: {locus}");
    let mut refusals = Vec::new();
    for route in [&path, &package_path] {
        let (exit, value) = run(route);
        let export = &value["export"];
        assert_eq!(export["status"], "refused", "{value}");
        let refusal = &export["refusal"];
        assert_eq!(
            refusal,
            &json!({"code": "unimplemented_capability", "cause": "unimplemented-meaning",
                "capability": format!("export:{}:{construct}", target.family()),
                "target": target.family(), "construct": construct, "node": node,
                "locus": locus}),
            "{value}"
        );
        assert!(!value.to_string().contains("not-an-obligation"), "{value}");
        assert!(export.get("target_text").is_none(), "{value}");
        assert!(export.get("package").is_none(), "{value}");
        assert!(!directory.path().join("m.out").exists());
        assert_eq!(exit, 21, "{value}");
        refusals.push(refusal.clone());
    }
    assert_eq!(refusals[0], refusals[1], "both routes refuse alike");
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

#[test]
#[trace("FSpec-TC-150", "FSpec-FR-121-AC-2", "FSpec-FR-817-AC-11")]
fn an_unimplemented_construct_stops_before_a_later_obligations_node_charge() {
    let directory = tempfile::tempdir().unwrap();
    let unit = counter_unit_with(HYPER_EQUAL);
    let run_with = |obligations: &[&str], bound: u64| {
        let mut member = export_member(Target::Tla, obligations);
        member["minimum_fidelity"] = json!("any");
        member["output"] = json!({"file": "m.out"});
        member["limits"] = json!({"export.steps": bound});
        let path = counter_case(directory.path(), Some(&unit), member, true);
        let result = run(&path);
        assert!(!directory.path().join("m.out").exists());
        result
    };
    let check_stop = |value: &Value, bound: u64| {
        assert_eq!(value["export"]["status"], "incomplete", "{value}");
        assert_eq!(value["export"]["records"], json!([]), "{value}");
        assert_eq!(
            value["export"]["cause"],
            json!({"type": "limit-reached", "limit": "steps",
            "setting": "export.steps", "value": bound}),
            "{value}"
        );
    };
    let (exit, value) = run_with(&["Equal", "Bounded"], 0);
    assert_eq!(exit, 22, "{value}");
    check_stop(&value, 0);
    let (exit, single) = run_with(&["Equal"], 1);
    assert_eq!(exit, 21, "{single}");
    assert_eq!(
        single["export"]["refusal"]["cause"], "unimplemented-meaning",
        "{single}"
    );
    let (exit, value) = run_with(&["Equal", "Bounded"], 1);
    assert_eq!(exit, 21, "{value}");
    assert_eq!(
        value["export"]["refusal"], single["export"]["refusal"],
        "{value}"
    );
    let (exit, value) = run_with(&["Bounded", "Equal"], 1);
    assert_eq!(exit, 22, "{value}");
    check_stop(&value, 1);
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
    assert_names_unique(export);
    if let Target::Lean = target {
        assert_lean_rationals_guarded(text, &["v_Braking_N_v", "v_Braking_N_a"]);
        let q: Vec<&Value> = names.iter().filter(|entry| entry["name"] == "Q").collect();
        let model = names
            .iter()
            .find(|entry| entry["name"] == "mode_Braking")
            .expect("the model is named");
        assert_eq!(q.len(), 1, "Q is named once: {value}");
        assert_ne!(
            q[0]["node"], model["node"],
            "Q names the rational type: {value}"
        );
    }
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
    // A joined TLA+ skeleton renames what the lowered module also defines;
    // a joined Lean skeleton keeps its namespace, so its names are scoped.
    let expected: &[&str] = match target {
        Target::Tla => &["Init_Braking", "mode_Braking", "jump_Braking_N_Moving_N_0"],
        Target::Lean => &[
            "H_Braking.Init",
            "H_Braking.mode_Braking",
            "H_Braking.jump_Braking_N_Moving_N_0",
            "H_Braking.Q",
        ],
    };
    for name in expected {
        assert!(
            names.iter().any(|entry| entry["name"] == *name),
            "{name}: {value}"
        );
    }
    if let Target::Lean = target {
        // A bound name is local to its definition: inside `namespace
        // H_Braking` the claim's behaviour parameter is spelled `o_h`, and
        // the joined map keys it by that name and the clause's binding,
        // exactly as the standalone skeleton does (FSpec FR-817-AC-19).
        let bound = |names: &[Value]| -> Vec<Value> {
            names
                .iter()
                .filter(|entry| entry.get("binding").is_some())
                .cloned()
                .collect()
        };
        let joined = bound(names);
        let o_h = joined
            .iter()
            .find(|entry| entry["name"] == "o_h")
            .unwrap_or_else(|| panic!("o_h keeps its spelling: {value}"));
        let claim = names
            .iter()
            .find(|entry| entry["name"] == "H_Braking.c_SlowEnough")
            .expect("the claim is named in its scope");
        assert_eq!(
            o_h["binding"], claim["node"],
            "o_h is bound by SlowEnough: {value}"
        );
        assert!(
            names
                .iter()
                .all(|entry| !entry["name"].as_str().unwrap().contains(".o_")),
            "no bound name is scoped: {value}"
        );
        let mut alone = export_member(target, &["SlowEnough"]);
        alone["minimum_fidelity"] = json!("any");
        let separate = tempfile::tempdir().unwrap();
        let path = counter_case(separate.path(), Some(&unit), alone, true);
        let (exit, standalone) = run(&path);
        assert_eq!(exit, 0, "{standalone}");
        let standalone = bound(standalone["export"]["name_map"].as_array().unwrap());
        assert!(!standalone.is_empty(), "{value}");
        for entry in &standalone {
            let scoped = format!("H_Braking.{}", entry["name"].as_str().unwrap());
            assert!(
                joined.iter().any(|joined| joined["name"] == entry["name"]
                    && joined["binding"] == entry["binding"]
                    && joined["node"] == entry["node"]),
                "the joined map resolves {entry} as the standalone one does: {value}"
            );
            assert!(
                names.iter().all(|joined| joined["name"] != scoped.as_str()),
                "{scoped}: {value}"
            );
        }
    }
    assert!(text.contains("\"Moving\""), "{text}");
    assert_names_unique(export);
    if let Target::Lean = target {
        assert!(text.contains("namespace H_Braking\n"), "{text}");
        let (_, scoped) = text.split_once("namespace H_Braking\n").unwrap();
        let (scoped, _) = scoped.split_once("\nend H_Braking\n").unwrap();
        assert_lean_rationals_guarded(scoped, &["v_Braking_N_v", "v_Braking_N_a"]);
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
/// `tool-unavailable`, exit 21, and never a verdict. Each case runs in an
/// isolated child with no host tool configured.
fn evidence_without_tool(target: Target) {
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
    without_host_tools("tla_evidence_without_tlc_settles_tool_unavailable", || {
        evidence_without_tool(Target::Tla);
    });
}

#[test]
#[trace("TC-2872", "FR-1022-AC-1")]
#[trace("TC-2872", "FR-1022-AC-23")]
fn lean_evidence_without_lean_settles_tool_unavailable() {
    without_host_tools(
        "lean_evidence_without_lean_settles_tool_unavailable",
        || {
            evidence_without_tool(Target::Lean);
        },
    );
}

/// FR-1015-AC-20 and AC-10: an observer the build runs whose tool the host
/// lacks (TLC, on a host with no tool configured) refuses
/// `unsupported_projection`/`tool-unavailable` naming the observer and the
/// tool, and one the build has no backend for (`lean`) refuses
/// `unsupported-requested-capability`; each exits 21 with `details`
/// `{"path": "/request/export/observer"}`, no package, no target text, no
/// stage and no file. The observer is admitted before the export is
/// metered, so `limits` `{"export.nodes": 1}`, which the mapping would
/// reach, changes neither refusal.
fn observer_without_tool(target: Target, observer: &str, cause: &str, limited: bool) {
    let directory = tempfile::tempdir().unwrap();
    let mut member = export_member(target, &["Bounded"]);
    member["observer"] = json!(observer);
    if limited {
        member["limits"] = json!({"export.nodes": 1});
    }
    let file = match target {
        Target::Tla => "m.tla",
        Target::Lean => "m.lean",
    };
    member["output"] = json!({"file": file});
    let path = counter_case(directory.path(), None, member, true);
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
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
    assert!(export.get("cause").is_none(), "not incomplete: {value}");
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
    without_host_tools("tla_observer_without_tlc_refuses_with_no_file", || {
        observer_without_tool(Target::Tla, "tlc", "tool-unavailable", false);
    });
}

/// FSpec FR-817's order: the missing tool is named before any limit the
/// mapping would reach.
#[test]
#[trace("TC-3020", "FR-1015-AC-20")]
fn tla_observer_without_tlc_refuses_before_the_export_is_metered() {
    without_host_tools(
        "tla_observer_without_tlc_refuses_before_the_export_is_metered",
        || observer_without_tool(Target::Tla, "tlc", "tool-unavailable", true),
    );
}

#[test]
#[trace("TC-3020", "FR-1015-AC-10")]
fn lean_observer_without_lean_refuses_with_no_file() {
    without_host_tools("lean_observer_without_lean_refuses_with_no_file", || {
        observer_without_tool(
            Target::Lean,
            "lean",
            "unsupported-requested-capability",
            false,
        );
    });
}

/// The control beside the metered TLC case: an observer with no backend
/// refuses the same way under a limit the mapping would reach.
#[test]
#[trace("TC-3020", "FR-1015-AC-10")]
fn lean_observer_with_no_backend_refuses_before_the_export_is_metered() {
    without_host_tools(
        "lean_observer_with_no_backend_refuses_before_the_export_is_metered",
        || {
            observer_without_tool(
                Target::Lean,
                "lean",
                "unsupported-requested-capability",
                true,
            )
        },
    );
}

/// FR-1015 admits the request before its observer: on the source route a
/// request-level refusal (an export that asks for extraction) is the same
/// with an observer with no backend (`apalache`) or one whose tool may be
/// absent (`tlc`) as without one, never `unsupported_projection`.
#[test]
#[trace("TC-3020", "FR-1015-AC-10")]
fn source_request_refusals_precede_the_observer() {
    let refusal = |observer: Option<&str>| {
        let directory = tempfile::tempdir().unwrap();
        let mut member = export_member(Target::Tla, &["Bounded"]);
        if let Some(observer) = observer {
            member["observer"] = json!(observer);
        }
        let path = counter_case(directory.path(), None, member, true);
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        request["request"]["program"]["extraction"] = json!({"body": {"authority": "agent-ix",
            "identity": "original:body", "document": "Counter"}});
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        run(&path)
    };
    let (exit, plain) = refusal(None);
    assert_eq!(exit, 20, "{plain}");
    for observer in ["apalache", "tlc"] {
        let (observed_exit, observed) = refusal(Some(observer));
        assert_eq!(observed_exit, exit, "{observer}: {observed}");
        assert_eq!(observed, plain, "{observer}");
    }
}

/// FR-1022-AC-5: an evidence request's nested `export` that names an
/// observer refuses `invalid-value` at `/export_evidence/export/observer`,
/// exit 20, before any observer is admitted or any tool probed.
#[test]
#[trace("TC-2872", "FR-1022-AC-5")]
fn evidence_request_refuses_an_observer_before_admitting_it() {
    for observer in ["apalache", "tlc"] {
        let directory = tempfile::tempdir().unwrap();
        let path = counter_case(
            directory.path(),
            None,
            export_member(Target::Tla, &["Bounded"]),
            true,
        );
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let mut nested = request["request"]
            .as_object_mut()
            .unwrap()
            .remove("export")
            .unwrap();
        nested["observer"] = json!(observer);
        request["request"]["export_evidence"] = json!({
            "package": {"identity": "test:w21:unit.native", "version": "1"},
            "obligation": "Bounded", "tool": "tlc", "export": nested,
            "artifact": "absent-artifact"
        });
        let evidence = directory.path().join("evidence.json");
        std::fs::write(&evidence, serde_json::to_vec(&request).unwrap()).unwrap();
        let (exit, value) = run_evidence(&evidence);
        assert_eq!(exit, 20, "{observer}: {value}");
        assert!(
            value
                .to_string()
                .contains("/export_evidence/export/observer"),
            "{value}"
        );
        assert!(value.to_string().contains("invalid-value"), "{value}");
        assert!(
            !value.to_string().contains("unsupported_projection"),
            "{value}"
        );
    }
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
