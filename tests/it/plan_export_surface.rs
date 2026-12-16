// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-surface tests for the plan outcome document, the plan search
//! limits, plan refusals and the reference planning examples (FR-1010 to
//! FR-1014), and for the TLA+ and Lean export outcome, mappers and golden
//! corpus (FR-1015 to FR-1018). Each feeds source and a `native-run/1`
//! request through the command adapter (`fsl_command::command::run`) and
//! asserts on the output document. Separately staged extensions retain named ignores.

use crate::support::config_version_spine::{spine, Case};
use fsl_analyze::plan_search::PlanFault;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const MODEL_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.model.complete/v1\";\n\
     model Config = \"example/config-version\";\n";

// The domain document supplies the operation frame; the authored spine
// postcondition constrains that frame's possible post-states.
// The postcondition needs both object navigation and Integer conversion;
// its model layer includes graph and value forms. The plan uses temporal v.
const PLAN_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.temporal.infinite-trace/v1\";\n\
     profile g = \"filament.model.complete/v1\";\n\
     model Config = \"example/config-version\";\n\
     post VersionAdvances using g on Config::ConfigVersion::attemptUpdate {\n\
       (result implies convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1)\n\
       and (not result implies self.versionNumber = pre(self.versionNumber)) }\n";

/// FR-447's `Braking` without `t`, with `SlowEnough` over it.
const BRAKING: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     hybrid Braking using p {\n\
       mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
         flow { v' = -a; a' = 0; }\n\
         transition to Stopped when { v = 0 } reset { v = 0 };\n\
       mode Stopped invariant { v = 0 }\n\
         flow { v' = 0; a' = 0; }\n\
     }\n\
     temporal SlowEnough using p over (h: Braking) clock \"model-time\" \
     on origin { always holds(h.v < 30) }\n";

pub(crate) fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:w21:{file}"),
        "document": "W21", "formal_revision": 1})
}

/// Writes the spine files, `unit` as `unit.native` and a `native-run/1`
/// request whose `request` carries `member`, runs it through the command
/// adapter, and returns its exit code and document.
fn run(unit: &str, with_model: bool, member: (&str, Value)) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let models = if with_model {
        json!([{"format": "semantic-ir/2.0.0", "source": source("spine-model.semantic-ir.json")}])
    } else {
        json!([])
    };
    let mut request = json!({"models": models, "program": {"source": source("unit.native")}});
    request[member.0] = member.1;
    write_request(
        directory.path(),
        &json!({"format": "native-run/1", "request": request}),
    )
}

fn write_request(directory: &Path, request: &Value) -> (u8, Value) {
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn names(value: &Value, member: &str) {
    assert!(
        value.to_string().contains(member),
        "names {member}: {value}"
    );
}

/// A plan synthesis over the explicitly named finite planning model with an
/// optional objective, plus the two temporal clauses a policy may name.
fn plan_unit(lengths: &str, objective: &str, goal: &str) -> String {
    format!(
        "{PLAN_HEADER}type Lengths = {lengths};\n\
         temporal SomeTime using v over (c: Config::ConfigVersion) clock \"model-steps\" \
         on origin {{ eventually holds(c.versionNumber = 3) }}\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         {objective} satisfies {{ {goal} }};\n"
    )
}

fn plan(unit: &str, synthesis: Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    plan_in(
        directory.path(),
        unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        synthesis,
    )
}

/// Plan over the genuine corpus model without substituting its type domain.
fn spine_plan(unit: &str, synthesis: Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    plan_in(
        directory.path(),
        unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        synthesis,
    )
}

fn plan_in(
    directory: &Path,
    unit: &str,
    model: &str,
    initial: &str,
    synthesis: Value,
) -> (u8, Value) {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut member = json!({"declaration": "Reach", "initial": initial});
    for (key, value) in synthesis.as_object().into_iter().flatten() {
        member[key] = value.clone();
    }
    write_request(
        directory,
        &json!({"format": "native-run/1", "request": {
            "models": [{"format": "semantic-ir/2.0.0", "source": source(model)}],
            "program": {"source": source("unit.native")}, "synthesis": member
        }}),
    )
}

/// Real authored enum/reference invocations reach the ordinary native-run
/// adapter, retaining canonical typed wire values and deterministic results.
/// The unit's constraint reads both arguments by equality: FR-800-AC-1 makes an
/// argument every operation takes a required field, which `present(...)`
/// refuses. The test asserts the typed reference receiver, the enum argument
/// and the replay, not the constraint.
#[test]
#[trace("FSpec-FR-800-AC-1", "FSpec-FR-804-AC-3", "FSpec-FR-804-AC-4")]

fn finite_arguments_render_typed_reference_and_enum_values_deterministically() {
    let directory = tempfile::tempdir().unwrap();
    let model = r#"language "ix:native" edition "1-draft";
domain "example/config-version";
enum Cell { c1, c0 }
object Robot { operation move(r: Robot, c: Cell); }
population robots: Robot;
"#;
    std::fs::write(
        directory.path().join("finite-model.json"),
        crate::support::plan_model::compile(model),
    )
    .unwrap();
    let snapshot = json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"test","identity":"finite-start"},
        "observation":"current", "model":{"identity":"example/config-version"}, "anchor":{"kind":"initialization","name":"start"},
        "populations":[{"population":"ix://example/config-version/robots", "complete":true,
        "objects":[{"key":"b","type":"ix://example/config-version/Robot","fields":{}},{"key":"a","type":"ix://example/config-version/Robot","fields":{}}]}]
    });
    std::fs::write(
        directory.path().join("finite-start.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
model M = "example/config-version";
type Lengths = Int[1,1];
synthesis Reach using v grammar M::Robot domain Lengths satisfies { forall(s in Reach.steps: s.arguments.r = s.arguments.r and s.arguments.c = s.arguments.c) };
"#;
    let (exit, first) = plan_in(
        directory.path(),
        unit,
        "finite-model.json",
        "finite-start.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{first}");
    let outcome = &first["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{first}");
    assert_eq!(outcome["certification"], "certified", "{first}");
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{first}");
    let steps = outcome["plan"]["steps"].as_array().unwrap();
    assert_eq!(steps.len(), 1, "{first}");
    assert_eq!(steps[0]["receiver"]["type"], "reference", "{first}");
    assert_eq!(steps[0]["receiver"]["identity"], "61", "{first}");
    assert_eq!(steps[0]["arguments"][0]["parameter"], "r", "{first}");
    assert_eq!(
        steps[0]["arguments"][0]["value"], steps[0]["receiver"],
        "{first}"
    );
    assert_eq!(steps[0]["arguments"][1]["parameter"], "c", "{first}");
    assert_eq!(steps[0]["arguments"][1]["value"]["type"], "enum", "{first}");
    assert_eq!(steps[0]["arguments"][1]["value"]["member"], "c0", "{first}");
    let (exit, second) = plan_in(
        directory.path(),
        unit,
        "finite-model.json",
        "finite-start.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{second}");
    assert_eq!(first.to_string(), second.to_string());
    let limited = json!({"limits":{"max_work":1}});
    let (_, first) = plan_in(
        directory.path(),
        unit,
        "finite-model.json",
        "finite-start.json",
        limited.clone(),
    );
    let (_, second) = plan_in(
        directory.path(),
        unit,
        "finite-model.json",
        "finite-start.json",
        limited,
    );
    assert_eq!(first["synthesis"]["status"], "incomplete", "{first}");
    assert_eq!(first.to_string(), second.to_string());
}

fn finite_parameter_model() -> Value {
    serde_json::from_slice(&crate::support::plan_model::compile(
        "language \"ix:native\" edition \"1-draft\";\ndomain \"example/config-version\";\nobject Robot {\n  operation move(n: Integer);\n}\npopulation robots: Robot;\n",
    )).unwrap()
}

fn finite_parameter(document: &mut Value) -> &mut Value {
    &mut document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty.get("operations").is_some())
        .unwrap()["operations"][0]["params"][0]
}

/// Exercise both public command adapters before any synthesis input is read.
fn finite_parameter_refusals(model: &Value, label: &str) -> Vec<(Value, Value, Option<Value>)> {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("finite-model.json"),
        serde_json::to_vec(model).unwrap(),
    )
    .unwrap();
    std::fs::write(directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.temporal.infinite-trace/v1\"; model M = \"example/config-version\"; type Lengths = Int[0,1]; synthesis Reach using v grammar M::Robot domain Lengths satisfies { true };").unwrap();
    [false, true].into_iter().map(|running| {
        let mut program = source("unit.native");
        program["identity"] = json!(label);
        let mut request = json!({"format": if running { "native-run/1" } else { "native-compile/1" },
            "request":{"models":[{"format":"semantic-ir/2.0.0","source":source("finite-model.json")}],"program":{"source":program}}});
        if running { request["request"]["synthesis"] = json!({"declaration":"Reach","initial":"not-read.json"}); }
        let path = directory.path().join("request.json");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        let failure = if running {
            fsl_command::command::run(&fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)).map(|_| ()).unwrap_err()
        } else {
            fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path)).map(|_| ()).unwrap_err()
        };
        assert_eq!(failure.category().exit_code(),21,"{failure}");
        let native = failure.value().unwrap();
        assert_eq!(native["stage"],"check","{native}");
        assert_eq!(native["code"],"unsupported_projection","{native}");
        assert_eq!(native["cause"],"unbounded-extent","{native}");
        assert!(native.get("synthesis").is_none(),"{native}");
        names(&native,"parameter n");
        let canonical: Value = serde_json::from_slice(&fsl_command::outcome_format::outcome_document_bytes(&failure.outcome_document()).unwrap()).unwrap();
        let diagnostics = fsl_replay::read_outcome_diagnostics(&serde_json::to_vec(&canonical).unwrap(),fsl_replay::spine::NativeRunLimits::UNBOUNDED).unwrap();
        assert_eq!(diagnostics[0].code(),"unsupported_projection");
        assert_eq!(diagnostics[0].cause(),Some("unbounded-extent"));
        assert!(matches!(fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&native).unwrap()).unwrap(),fsl_replay::spine::NativeRunResult::CommandError(_)));
        let fsl_command::command::RunCause::Spine(failure) = &failure.cause else { panic!("the parameter is refused during compilation") };
        let origin = failure.refusal.unbounded_parameter_origin().expect("the parameter refusal remains typed").map(|origin| origin.original.clone());
        (native, canonical, origin)
    }).collect()
}

#[test]
#[trace(
    "TC-1746",
    "TC-3081",
    "FR-663-AC-4",
    "FR-267-AC-33",
    "FSpec-FR-806-AC-1"
)]
fn finite_imported_parameter_origins_preserve_uri_endpoints_and_flat_details() {
    let original = finite_parameter(&mut finite_parameter_model())["origin"].clone();
    let mut complete = json!({"source":{"sourceIdentity":"ix://example/Invoice:Model_V1","path":"Invoice.model","startLine":17,"startColumn":9,"endLine":21,"endColumn":14}});
    for vector in 0..4 {
        let origin = match vector {
            0 => original.clone(),
            1 => complete.clone(),
            2 => {
                let mut partial = complete.clone();
                partial["source"]
                    .as_object_mut()
                    .unwrap()
                    .remove("endColumn");
                partial
            }
            _ => {
                complete["source"]["sourceIdentity"] = json!("ix://example/invoice:model_v1");
                complete.clone()
            }
        };
        let coordinates = &origin["source"];
        let start = json!({"line":coordinates["startLine"],"column":coordinates["startColumn"]});
        let end = if coordinates.get("endLine").is_some() && coordinates.get("endColumn").is_some()
        {
            json!({"line":coordinates["endLine"],"column":coordinates["endColumn"]})
        } else {
            start.clone()
        };
        let span = json!({"start":start,"end":end});
        let expected = json!({"kind":"located","file":coordinates["path"],"sourceIdentity":coordinates["sourceIdentity"],"span":span});
        let mut model = finite_parameter_model();
        finite_parameter(&mut model)["origin"] = origin.clone();
        for label in ["program-A", "program-B"] {
            for (native, canonical, retained) in finite_parameter_refusals(&model, label) {
                assert_eq!(
                    retained,
                    Some(origin.clone()),
                    "partial origin remains retained"
                );
                assert_eq!(
                    canonical["diagnostics"][0]["locus"], expected,
                    "{canonical}"
                );
                assert_eq!(
                    native["details"],
                    json!({"path":coordinates["path"],"sourceIdentity":coordinates["sourceIdentity"],"span":span}),
                    "{native}"
                );
            }
        }
    }
}

#[test]
#[trace("TC-1746", "FR-663-AC-4", "FSpec-FR-806-AC-1")]
fn finite_missing_parameter_origins_remain_unavailable() {
    let mut model = finite_parameter_model();
    // The fixture generator consumes the actual parameter's original model
    // source artifact, while supplying no source coordinates of its own.
    let input = finite_parameter(&mut model)["origin"]["source"]["sourceIdentity"].clone();
    assert!(
        input.is_string(),
        "the native parameter retains its actual input artifact"
    );
    finite_parameter(&mut model)["origin"] = json!({"generated":{
        "generatorIdentity":"ix://example/generated-parameter",
        "generatorVersion":"1.0.0","inputIdentities":[input]
    }});
    for (native, canonical, retained) in
        finite_parameter_refusals(&model, "program-with-native-labels")
    {
        assert!(retained.is_none());
        assert!(
            canonical["diagnostics"][0]["locus"].is_null(),
            "operation/program origins cannot replace the parameter origin: {canonical}"
        );
        assert!(native["details"].is_null(), "{native}");
    }
}

// ---- QSL-1978: planner and optimizer ------------------------------------

/// FR-1010-AC-1 and FSpec FR-805-AC-1: an optimal plan writes the
/// `filament.plan-outcome/v1` document with all its members and exits 0.
#[test]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-1")]
fn an_optimal_plan_writes_the_plan_outcome_document() {
    for objective in ["", "minimize Reach.length"] {
        let (exit, value) = plan(
            &plan_unit("Int[0, 3]", objective, "Reach.length >= 1"),
            json!({}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(outcome["format"], "filament.plan-outcome/v1", "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        for member in [
            "objective",
            "plan",
            "replay",
            "certificate",
            "certification",
            "explored",
            "limits",
        ] {
            assert!(outcome.get(member).is_some(), "{member}: {value}");
        }
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
        let steps = outcome["plan"]["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 1, "the shortest admissible plan: {value}");
        assert_eq!(steps[0]["index"], 0, "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "integer", "value": "1"}),
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
        assert_eq!(outcome["certification"], "certified", "{value}");
        assert_eq!(
            outcome["plan"]["states"].as_array().map(Vec::len),
            Some(steps.len() + 1),
            "{value}"
        );
        assert_eq!(exit, 0, "{value}");
    }
}

/// FR-1010-AC-2 and FSpec FR-805-AC-2/AC-4, FR-806-AC-5: `infeasible`
/// writes a null plan and exits 10; an unknown member refuses, exit 20.
#[test]
#[trace("TC-2860", "FR-1010-AC-2")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-2")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-4")]
#[trace("FSpec-TC-1956", "FSpec-FR-806-AC-5")]
fn an_infeasible_plan_exits_ten_and_a_malformed_request_refuses() {
    let unit = plan_unit("Int[0, 0]", "", "Reach.length >= 1");
    let (exit, value) = plan(&unit, json!({}));
    assert_eq!(value["synthesis"]["status"], "infeasible", "{value}");
    assert!(value["synthesis"]["plan"].is_null(), "{value}");
    assert_eq!(exit, 10, "{value}");
    let (exit, value) = plan(&unit, json!({"strategy": "greedy"}));
    assert_eq!(exit, 20, "{value}");
    names(&value, "unknown-member");
    names(&value, "/synthesis/strategy");
}

/// FR-1011-AC-1, FSpec FR-801-AC-1/AC-6: the plan search stops at its own
/// named limits, distinct from the verification planner's.
#[test]
#[trace("TC-2861", "FR-1011-AC-1")]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-1")]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-6")]
fn the_plan_search_stops_at_its_named_limits() {
    let unit = plan_unit("Int[0, 3]", "", "Reach.length >= 3");
    for (member, setting) in [
        ("max_work", "plan_search.max_work"),
        ("max_states", "plan_search.max_states"),
    ] {
        let (exit, value) = plan(&unit, json!({"limits": {member: 1}}));
        let outcome = &value["synthesis"];
        assert_eq!(outcome["status"], "incomplete", "{value}");
        assert_eq!(outcome["cause"]["setting"], setting, "{value}");
        assert_eq!(exit, 22, "{value}");
    }
}

/// FSpec FR-801-AC-7: every plan search limit has its published default, a
/// request overrides one member only, and an invalid value refuses at its
/// pointer before any search.
#[test]
#[trace("FSpec-TC-2003", "FSpec-FR-801-AC-7")]
#[trace("TC-2861", "FR-1011-AC-3")]
fn plan_search_limits_have_published_defaults_and_refuse_invalid_values() {
    let unit = plan_unit("Int[0, 3]", "", "Reach.length >= 1");
    let defaults = json!({
        "plan_search.max_states": 10_000_000_u64,
        "plan_search.max_work": 100_000_000_u64,
        "plan_search.max_certificate_entries": 16_777_216_u64,
        "plan_search.max_check_work": 100_000_000_u64,
        "plan_search.max_state_key_bytes": 1_048_576_u64,
    });
    let (_, value) = plan(&unit, json!({}));
    assert_eq!(value["synthesis"]["limits"], defaults, "{value}");

    let (_, value) = plan(&unit, json!({"limits": {"max_states": 500}}));
    let mut overridden = defaults.clone();
    overridden["plan_search.max_states"] = json!(500);
    assert_eq!(value["synthesis"]["limits"], overridden, "{value}");

    for (limit, cause) in [
        (json!(0), "invalid-value"),
        (json!(-1), "invalid-value"),
        (json!(1.5), "invalid-value"),
        (
            serde_json::from_str::<Value>("18446744073709551616").unwrap(),
            "invalid-value",
        ),
        (json!("10"), "wrong-value-kind"),
    ] {
        let (exit, value) = plan(&unit, json!({"limits": {"max_work": limit}}));
        assert_eq!(exit, 20, "{value}");
        names(&value, cause);
        names(&value, "/synthesis/limits/max_work");
        assert!(value["synthesis"].get("status").is_none(), "{value}");
    }
    let (exit, value) = plan(&unit, json!({"limits": {"max_steps": 1}}));
    assert_eq!(exit, 20, "{value}");
    names(&value, "unknown-member");
    names(&value, "/synthesis/limits/max_steps");
}

/// FR-1011-AC-2, FSpec FR-801-AC-2: an exhausted evaluation meter names
/// its `accounting` setting.
#[test]
#[trace("TC-2861", "FR-1011-AC-2")]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-2")]
fn an_exhausted_evaluation_meter_names_its_accounting_setting() {
    let (_, value) = plan(
        &plan_unit("Int[0, 3]", "", "Reach.length >= 3"),
        json!({"accounting": {"work_units": 1}}),
    );
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "accounting.work_units",
        "{value}"
    );
}

/// FR-1012-AC-1, FSpec FR-803-AC-2: a non-safety policy is evaluated on
/// each completed plan, never refused.
#[test]
#[trace("TC-2862", "FR-1012-AC-1")]
#[trace("FSpec-TC-1603", "FSpec-FR-803-AC-2")]
fn a_non_safety_policy_is_evaluated_on_each_completed_plan() {
    let (exit, value) = plan(
        &plan_unit("Int[0, 3]", "", "Reach.length >= 1"),
        json!({"policy": ["SomeTime"]}),
    );
    assert_ne!(exit, 20, "{value}");
    let outcome = &value["synthesis"];
    if outcome["status"] == "optimal" {
        let visits = outcome["plan"]["states"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|state| {
                state["populations"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .any(|population| {
                        population["objects"]
                            .as_array()
                            .into_iter()
                            .flatten()
                            .any(|object| {
                                object["fields"]["versionNumber"]
                                    == json!({"type": "integer", "value": "3"})
                            })
                    })
            });
        assert!(visits, "{value}");
    } else {
        assert_eq!(outcome["status"], "infeasible", "{value}");
    }
}

/// FR-1012-AC-2, FSpec FR-804-AC-4: equal requests give byte-identical
/// plan outcome documents.
#[test]
#[trace("TC-2862", "FR-1012-AC-2")]
#[trace("FSpec-TC-1954", "FSpec-FR-804-AC-4")]
fn equal_plan_requests_give_byte_identical_outcomes() {
    let unit = plan_unit("Int[0, 3]", "", "Reach.length >= 2");
    let (_, first) = plan(&unit, json!({}));
    let (_, second) = plan(&unit, json!({}));
    assert_eq!(first["synthesis"]["status"], "optimal", "{first}");
    assert_eq!(first.to_string(), second.to_string());
}

/// FSpec FR-802-AC-1 and FR-805-AC-3: the annotated decimal per-step
/// cost totals exactly 0.25, certified by `potential`, never a JSON float.
#[test]
#[trace("TC-2862")]
#[trace("FSpec-TC-1952", "FSpec-FR-802-AC-1")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-3")]
fn a_decimal_step_cost_is_exact_and_certified() {
    let (_, value) = plan(
        &plan_unit(
            "Int[0, 3]",
            "minimize Reach.steps.sum(s => let cost: Decimal[0,10000;2,2;exact] = if s.index < 2 then 0.10 else 0.05 in cost)",
            "Reach.length >= 3",
        ),
        json!({}),
    );
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert!(!outcome["objective"]["value"].is_f64(), "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "decimal", "coefficient": "25", "scale": "2"}),
        "{value}"
    );
    assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
}

/// The offset is charged once at every length, including the empty plan;
/// replay and the independent potential checker must agree with search.
#[test]
#[trace("FSpec-FR-802-AC-1")]
fn a_step_sum_adds_its_offset_once_and_certifies_empty_plans() {
    for (minimum, expected) in [(0, "7"), (1, "9"), (3, "13")] {
        let (exit, value) = plan(
            &plan_unit(
                "Int[0, 3]",
                "minimize Reach.steps.sum(s => 2) + 7",
                &format!("Reach.length >= {minimum}"),
            ),
            json!({}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(exit, 0, "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "integer", "value": expected}),
            "{value}"
        );
        assert_eq!(
            outcome["plan"]["steps"].as_array().unwrap().len(),
            minimum,
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
        assert_eq!(outcome["certification"], "certified", "{value}");
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    }
}

#[test]
#[trace("FSpec-FR-802-AC-7", "FR-1012-AC-3")]
fn a_converted_decimal_step_sum_preserves_cost_and_adds_one_typed_offset() {
    for (offset, expected) in [("", "30"), (" + 0.05", "35")] {
        let unit = plan_unit(
            "Int[0, 3]",
            &format!("minimize Reach.steps.sum(s => convert<Cost>(0.10)){offset}"),
            "Reach.length >= 3",
        )
        .replace(
            "type Lengths",
            "type Cost = Decimal[0,10000;2,2;exact];\ntype Lengths",
        );
        let (exit, value) = plan(&unit, json!({}));
        let outcome = &value["synthesis"];
        assert_eq!(exit, 0, "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "decimal", "coefficient": expected, "scale": "2"}),
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
    }
}

#[test]
#[trace("FSpec-FR-802-AC-2")]
fn a_rational_step_sum_and_its_offset_are_exact_and_certified() {
    for (offset, numerator, denominator) in [("", "1", "1"), (" + rational(1,3)", "4", "3")] {
        let unit = plan_unit(
            "Int[0, 3]",
            &format!(
                "minimize Reach.steps.sum(s => let cost: Cost = rational(1,3) in cost){offset}"
            ),
            "Reach.length = 3",
        )
        .replace(
            "type Lengths",
            "type Cost = Rational[0,100;1,100];\ntype Lengths",
        );
        let (exit, value) = plan(&unit, json!({}));
        let outcome = &value["synthesis"];
        assert_eq!(exit, 0, "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "rational", "numerator": numerator, "denominator": denominator}),
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
    }
}

#[test]
#[trace("FSpec-FR-802-AC-2")]
fn a_step_sum_integer_intermediate_obeys_its_accounting_limit() {
    let (exit, value) = plan(
        &plan_unit(
            "Int[0, 2]",
            "minimize Reach.steps.sum(s => 100 * 100)",
            "Reach.length = 2",
        ),
        json!({"accounting": {"integer_bits": 12}}),
    );
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "accounting.integer_bits",
        "{value}"
    );
}

#[test]
#[trace("FSpec-FR-802-AC-1")]
fn a_step_sum_outside_its_authored_decimal_domain_is_undefined() {
    let (exit, value) = plan(
        &plan_unit(
            "Int[0, 2]",
            "minimize Reach.steps.sum(s => let cost: Decimal[0,100;2,2;exact] = 0.60 in cost)",
            "Reach.length = 2",
        ),
        json!({}),
    );
    assert_eq!(exit, 10, "{value}");
    assert_eq!(value["synthesis"]["status"], "infeasible", "{value}");
    assert!(
        value["synthesis"]["explored"]["undefined_objectives"]
            .as_u64()
            .is_some_and(|count| count > 0),
        "{value}"
    );
}

#[test]
#[trace("FSpec-FR-802-AC-8")]
fn decimal_step_objectives_refuse_untyped_primaries_and_constructors() {
    for term in [
        "if s.index < 2 then 0.10 else 0.05",
        "if s.index < 2 then decimal(10,2) else decimal(5,2)",
    ] {
        let (exit, value) = plan(
            &plan_unit(
                "Int[0, 3]",
                &format!("minimize Reach.steps.sum(s => {term})"),
                "true",
            ),
            json!({}),
        );
        assert_eq!(exit, 20, "{value}");
        names(&value, "ambiguous-literal");
    }
}

/// Coefficients beyond 10^4096 are governed by the declared decimal domain
/// and the named evaluation budget, with no manufactured semantic ceiling.
#[test]
#[trace("FSpec-FR-802-AC-2", "FSpec-FR-801-AC-2")]
fn a_large_step_sum_coefficient_obeys_the_named_decimal_budget() {
    let coefficient = format!("9{}", "0".repeat(4095));
    let upper = format!("1{}", "0".repeat(4098));
    let unit = plan_unit(
        "Int[0, 2]",
        &format!("minimize Reach.steps.sum(s => convert<Cost>(decimal({coefficient},0)))"),
        "Reach.length = 2",
    )
    .replace(
        "type Lengths",
        &format!("type Cost = Decimal[0,{upper};0,0;exact];\ntype Lengths"),
    );
    let (exit, value) = plan(&unit, json!({"accounting": {"decimal_digits": 4096}}));
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "accounting.decimal_digits",
        "{value}"
    );
    let (exit, value) = plan(&unit, json!({"accounting": {"decimal_digits": 5000}}));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(
        value["synthesis"]["objective"]["value"],
        json!({"type": "decimal", "coefficient": format!("18{}", "0".repeat(4095)), "scale": "0"}),
        "{value}"
    );
    assert_eq!(
        value["synthesis"]["certificate"]["type"], "potential",
        "{value}"
    );
}

#[test]
#[trace("FSpec-FR-802-AC-4")]
fn negative_and_maximized_step_sums_keep_their_once_only_offset_and_closure() {
    for (objective, expected) in [
        ("minimize Reach.steps.sum(s => -2) + 7", "1"),
        ("maximize Reach.steps.sum(s => 2) + -7", "-1"),
    ] {
        let (exit, value) = plan(&plan_unit("Int[0, 3]", objective, "true"), json!({}));
        let outcome = &value["synthesis"];
        assert_eq!(exit, 0, "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "integer", "value": expected}),
            "{value}"
        );
        assert_eq!(
            outcome["plan"]["steps"].as_array().unwrap().len(),
            3,
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "closure", "{value}");
    }
}

#[test]
#[trace("FSpec-FR-802")]
fn a_nonconstant_suffix_on_an_explicit_sum_remains_general() {
    for (objective, expected) in [
        (
            "minimize sum<SumTotal>(s in Reach.steps: 2) + Reach.length",
            "6",
        ),
        (
            "minimize let costs: Costs = sequence[1,2] in sum<SumTotal>(s in costs: s) + 7",
            "10",
        ),
    ] {
        let (exit, value) = plan(
            &plan_unit("Int[0, 3]", objective, "Reach.length >= 2").replace(
                "type Lengths",
                "type SumTotal = Integer;\ntype Costs = Sequence<Integer>[2,2];\ntype Lengths",
            ),
            json!({}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(exit, 0, "{value}");
        assert_eq!(outcome["status"], "optimal", "{value}");
        assert_eq!(
            outcome["objective"]["value"],
            json!({"type": "integer", "value": expected}),
            "{value}"
        );
        assert_eq!(outcome["certificate"]["type"], "closure", "{value}");
    }
}

/// FR-1013-AC-1, FSpec FR-806-AC-2: a negative plan length and a read of
/// `elapsed` over an untimed model refuse at S3.
#[test]
#[trace("TC-2863", "FR-1013-AC-1")]
#[trace("FSpec-TC-1956", "FSpec-FR-806-AC-2")]
fn plan_declarations_refuse_at_check() {
    let (exit, value) = plan(&plan_unit("Int[-1, 3]", "", "Reach.length >= 1"), json!({}));
    assert_eq!(exit, 20, "{value}");
    names(&value, "type-mismatch");
}

/// FSpec FR-806-AC-2: a read of `elapsed` over an untimed model refuses
/// `missing-name`.
#[test]
#[trace("FSpec-TC-1956", "FSpec-FR-806-AC-2")]
fn an_elapsed_read_over_an_untimed_plan_refuses_missing_name() {
    let (exit, value) = plan(
        &plan_unit("Int[0, 3]", "minimize Reach.elapsed", "Reach.length >= 1"),
        json!({}),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "missing-name");
    names(&value, "elapsed");
}

/// FR-1014-AC-1, FSpec FR-810-AC-1 to AC-6: each reference planning
/// example plans with its stated result and exact objective.
#[test]
#[trace("TC-2864", "FR-1014-AC-1")]
#[trace("FSpec-TC-1960", "FSpec-FR-810-AC-1")]
#[trace("FSpec-TC-1961", "FSpec-FR-810-AC-2", "TC-1418", "FR-120-AC-43")]
#[trace("FSpec-TC-1962", "FSpec-FR-810-AC-3")]
#[trace("FSpec-TC-1963", "FSpec-FR-810-AC-4")]
#[trace("FSpec-TC-1964", "FSpec-FR-810-AC-5")]
#[trace("FSpec-TC-1965", "FSpec-FR-810-AC-6")]
fn the_six_reference_planning_examples_plan_as_specified() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/planning");
    for (case, objective) in [
        ("o1-rollout", json!({"type": "integer", "value": "15"})),
        (
            "o2-battery-dispatch",
            // Exactly 0.30 at the declared `Cost` scale of 4.
            json!({"type": "decimal", "coefficient": "3000", "scale": "4"}),
        ),
        (
            "o3-production-schedule",
            json!({"type": "rational", "numerator": "60", "denominator": "1", "unit": "min"}),
        ),
        ("o4-staffing", json!({"type": "integer", "value": "20"})),
        (
            "o5-robot-routing",
            json!({"type": "integer", "value": "10"}),
        ),
        (
            "o6-autoscaling",
            json!({"type": "decimal", "coefficient": "8000", "scale": "4"}),
        ),
    ] {
        // FR-1014: the example holds only its envelope; the unit, model,
        // snapshot and plan are FSpec's published fixture files.
        let (directory, _) = fixture_request(case, &|unit| unit, json!({}));
        let envelope = root.join(case).join("request.json");
        assert!(envelope.is_file(), "missing example {}", envelope.display());
        let request = directory.path().join("request.json");
        std::fs::copy(&envelope, &request).unwrap();
        let (exit, value) = match fsl_command::command::run(&fsl_command::command::RunRequest::new(
            &request,
            &crate::negotiation::Fr290,
        )) {
            Ok(result) => (
                result.exit_code,
                serde_json::from_str::<Value>(&result.value.to_string()).unwrap(),
            ),
            Err(error) => (error.category().exit_code(), error.value().unwrap()),
        };
        assert_eq!(exit, 0, "{case}: {value}");
        assert_eq!(value["synthesis"]["status"], "optimal", "{case}: {value}");
        assert_eq!(
            value["synthesis"]["objective"]["value"], objective,
            "{case}: {value}"
        );
    }
}

/// The rollout's host envelope matches the published fixture and reproduces O1.
#[test]
#[trace("FSpec-TC-1960", "FSpec-FR-810-AC-1")]
#[trace("FSpec-FR-013-AC-8", "FR-1014-AC-2")]
fn the_reference_rollout_plans_with_its_published_request() {
    let (directory, path) = fixture_request("o1-rollout", &|unit| unit, json!({}));
    let model: Value = serde_json::from_slice(
        &std::fs::read(directory.path().join("model.semantic-ir.json")).unwrap(),
    )
    .unwrap();
    let operations = model["types"][2]["operations"].as_array().unwrap();
    assert_eq!(operations.len(), 3);
    for (operation, (name, fields)) in operations.iter().zip([
        ("drain", vec!["ix://example/plan-rollout/Server/state"]),
        (
            "upgrade",
            vec![
                "ix://example/plan-rollout/Server/state",
                "ix://example/plan-rollout/Server/version",
            ],
        ),
        ("rejoin", vec!["ix://example/plan-rollout/Server/state"]),
    ]) {
        assert_eq!(operation["name"], name);
        assert_eq!(operation["frame"]["modifies"], json!([]));
        assert_eq!(operation["frame"]["modifies_receiver"], json!(fields));
        assert_eq!(operation["frame"]["creates"], json!([]));
        assert_eq!(operation["frame"]["deletes"], json!([]));
    }
    std::fs::write(
        &path,
        include_bytes!("../../examples/planning/o1-rollout/request.json"),
    )
    .unwrap();
    let request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let published: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("plan.json")).unwrap())
            .unwrap();
    assert_eq!(request["request"]["synthesis"], published);
    assert_eq!(
        published["accounting"],
        json!({"work_units": 100_000_000_u64})
    );
    eprintln!("actual published rollout request before native execution: {request}");
    let (exit, value) = run_plan_path(&path);
    let outcome = &value["synthesis"];
    eprintln!(
        "published rollout: exit={exit}; status: {}; objective: {}; length: {}; \
         certification: {}; replay: {}; explored: {}",
        outcome["status"],
        outcome["objective"]["value"],
        outcome["plan"]["length"],
        outcome["certification"],
        outcome["replay"],
        outcome["explored"]
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["plan"]["length"], 15, "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "integer", "value": "15"}),
        "{value}"
    );
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["replay"]["steps"], 15, "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
    assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
    let actual_steps: Vec<_> = outcome["plan"]["steps"]
        .as_array()
        .unwrap()
        .iter()
        .map(|step| {
            (
                step["operation"].as_str().unwrap(),
                step["receiver"]["identity"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        actual_steps,
        [
            ("drain", "6e31"),
            ("drain", "6e32"),
            ("upgrade", "6e31"),
            ("upgrade", "6e32"),
            ("rejoin", "6e31"),
            ("drain", "6e33"),
            ("upgrade", "6e33"),
            ("rejoin", "6e32"),
            ("drain", "6e34"),
            ("upgrade", "6e34"),
            ("rejoin", "6e33"),
            ("drain", "6e35"),
            ("upgrade", "6e35"),
            ("rejoin", "6e34"),
            ("rejoin", "6e35"),
        ]
    );
    let states = outcome["plan"]["states"].as_array().unwrap();
    assert_eq!(states.len(), 16);
    let final_objects = states.last().unwrap()["populations"][0]["objects"]
        .as_array()
        .unwrap();
    let mut final_keys: Vec<_> = final_objects
        .iter()
        .map(|object| object["key"].as_str().unwrap())
        .collect();
    final_keys.sort_unstable();
    assert_eq!(final_keys, ["n1", "n2", "n3", "n4", "n5"]);
    for object in final_objects {
        assert_eq!(object["fields"]["state"]["member"], "serving", "{object}");
        assert_eq!(object["fields"]["version"]["member"], "new", "{object}");
    }
    for state in states {
        let objects = state["populations"][0]["objects"].as_array().unwrap();
        assert_eq!(objects.len(), 5);
        let serving = objects
            .iter()
            .filter(|object| object["fields"]["state"]["member"] == "serving")
            .count();
        assert!(serving >= 3, "{state}");
    }
    for (index, pair) in states.windows(2).enumerate() {
        let receiver_hex = actual_steps[index].1;
        let receiver = [
            ("6e31", "n1"),
            ("6e32", "n2"),
            ("6e33", "n3"),
            ("6e34", "n4"),
            ("6e35", "n5"),
        ]
        .into_iter()
        .find(|(identity, _)| *identity == receiver_hex)
        .unwrap()
        .1;
        let before = pair[0]["populations"][0]["objects"].as_array().unwrap();
        let after = pair[1]["populations"][0]["objects"].as_array().unwrap();
        for object in before.iter().filter(|object| object["key"] != receiver) {
            let same = after
                .iter()
                .find(|candidate| candidate["key"] == object["key"])
                .unwrap();
            assert_eq!(same, object, "nonreceiver changed at step {index}");
        }
    }
}

/// Omitting the example's explicit allowance restores the actual global default.
#[test]
#[trace("TC-2861", "FR-1011-AC-2", "NFR-009-AC-1")]
fn the_rollout_without_accounting_stops_at_the_default_work_bound() {
    let (_directory, path) = fixture_request("o1-rollout", &|unit| unit, json!({}));
    let mut request: Value = serde_json::from_slice(include_bytes!(
        "../../examples/planning/o1-rollout/request.json"
    ))
    .unwrap();
    assert_eq!(
        request["request"]["synthesis"]
            .as_object_mut()
            .unwrap()
            .remove("accounting"),
        Some(json!({"work_units": 100_000_000_u64}))
    );
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let actual: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    assert_eq!(actual, request);
    assert!(actual["request"]["synthesis"].get("accounting").is_none());
    let (exit, value) = run_plan_path(&path);
    eprintln!("actual default request: {actual}; native exit={exit}; outcome={value}");
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"],
        json!({"type": "limit-reached", "limit": "work_units", "value": 1_000_000,
            "setting": "accounting.work_units"}),
        "{value}"
    );
}

/// The final request carries its explicit evaluation allowance into the real
/// rollout search, with an effective low bound and larger caller allowances.
#[test]
#[trace("TC-2861", "FR-1011-AC-2", "NFR-009-AC-1")]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-2")]
fn a_rollout_request_uses_work_bounds_above_the_default() {
    let mut explored = Vec::new();
    for bound in [1_u64, 1_000_001, 10_000_000] {
        let (_directory, path) = fixture_request("o1-rollout", &|unit| unit, json!({}));
        let mut request: Value = serde_json::from_slice(include_bytes!(
            "../../examples/planning/o1-rollout/request.json"
        ))
        .unwrap();
        assert_eq!(
            request["request"]["synthesis"]["accounting"],
            json!({"work_units": 100_000_000_u64})
        );
        request["request"]["synthesis"]["accounting"] = json!({"work_units": bound});
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        let actual: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        assert_eq!(actual, request);
        assert_eq!(
            request["request"]["synthesis"]["accounting"]["work_units"],
            bound
        );
        let (exit, value) = run_plan_path(&path);
        let outcome = &value["synthesis"];
        eprintln!(
            "effective request: {request}; exit: {exit}; status: {}; cause: {}; explored: {}",
            outcome["status"], outcome["cause"], outcome["explored"]
        );
        if bound == 1 {
            assert_eq!(outcome["status"], "incomplete", "{value}");
        }
        match outcome["status"].as_str() {
            Some("incomplete") => {
                assert_eq!(exit, 22, "{value}");
                assert_eq!(
                    outcome["cause"],
                    json!({"type": "limit-reached", "limit": "work_units", "value": bound,
                        "setting": "accounting.work_units"}),
                    "{value}"
                );
            }
            Some("optimal") => {
                assert_eq!(exit, 0, "{value}");
                assert_eq!(outcome["plan"]["length"], 15, "{value}");
                assert_eq!(
                    outcome["objective"]["value"],
                    json!({"type": "integer", "value": "15"}),
                    "{value}"
                );
                assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
                assert_eq!(outcome["certification"], "certified", "{value}");
            }
            _ => panic!("the rollout either stops on its allowance or completes: {value}"),
        }
        explored.push((
            outcome["explored"]["work"].as_u64().expect("planner work"),
            outcome["status"] == "optimal",
        ));
    }
    assert!(
        explored[2].0 > explored[1].0 || explored[2].1,
        "the larger evaluation allowance advances or completes the rollout: {explored:?}"
    );
}

// ---- QSL-1979: TLA+ and Lean export -------------------------------------

fn low_unit() -> String {
    format!(
        "{MODEL_HEADER}invariant Low using v on Config::ConfigVersion at current {{ self.versionNumber >= 0 }}\n"
    )
}

fn export(unit: &str, with_model: bool, member: Value) -> (u8, Value) {
    run(unit, with_model, ("export", member))
}

/// FR-756-AC-1's counter (FR-1018 "Behavior"): one `Counter` of
/// `example/counter-third` with `inc` enabled while `value < 5` and adding 1,
/// the state clause `Bounded` (`value <= 5`) and the initial state
/// `value = 0`, so its reachable states are the six values 0 to 5.
pub(crate) const COUNTER_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile m = \"filament.model.complete/v1\";\n\
     model Counter = \"example/counter-third\";\n\
     pre CanInc using v on Counter::Counter::inc { self.value < 5 }\n\
     post Inc using v on Counter::Counter::inc \
     { pre(self.value) < 5 and self.value = pre(self.value) + 1 }\n\
     invariant Bounded using m on Counter::Counter at current { self.value <= 5 }\n";

/// The counter's domain package: the fixture's third counter model with its
/// `Level` widened to `Int[0, 9]`, so `value <= 5` is a clause the
/// precondition keeps and not a consequence of the type.
pub(crate) fn counter_model() -> Vec<u8> {
    use crate::support::refinement_cas::{self, Variant};
    let mut document: Value =
        serde_json::from_slice(&refinement_cas::documents(Variant::CAS)[2]).unwrap();
    let level = format!("ix://{}/Level", refinement_cas::THIRD);
    for node in document["types"].as_array_mut().expect("types") {
        if node["identity"] == level.as_str() {
            for constraint in node["constraints"].as_array_mut().expect("constraints") {
                if constraint["keyword"] == "max" {
                    constraint["operands"]["value"] = json!("9");
                }
            }
        }
    }
    serde_json::to_vec(&document).unwrap()
}

/// Writes the counter's model, unit and initial snapshot into `directory`
/// and a `native-run/1` request whose `export` member is `member` with
/// `initial` naming the snapshot, and returns the request path.
pub(crate) fn counter_request(directory: &Path, mut member: Value) -> PathBuf {
    use crate::support::refinement_cas::THIRD;
    std::fs::write(directory.join("counter.json"), counter_model()).unwrap();
    std::fs::write(directory.join("unit.native"), COUNTER_UNIT).unwrap();
    let start = counter_snapshot(THIRD, json!({"value": {"integer": "0"}}));
    std::fs::write(directory.join("counter-0.json"), start.to_string()).unwrap();
    member["initial"] = json!("counter-0.json");
    let model = json!({"format": "semantic-ir/2.0.0", "source": {"file": "counter.json",
        "authority": "agent-ix", "identity": THIRD, "document": "Counter", "formal_revision": 1}});
    let request = json!({"format": "native-run/1", "request": {"models": [model],
        "program": {"source": source("unit.native")}, "export": member}});
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

/// Runs the request at `path` under `overrides`: its exit code, its native
/// run document and, when FSL returns one, its FR-286 outcome document.
fn run_path(
    path: &Path,
    overrides: &fsl_command::command::RequestOverrides<'_>,
) -> (u8, Value, Option<fsl_replay::OutcomeDocument>) {
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides: *overrides,
        ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
            result.outcome,
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap(), None),
    }
}

/// Exports the counter with `member` in a fresh directory.
pub(crate) fn counter_export(member: Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let path = counter_request(directory.path(), member);
    let (exit, value, _) = run_path(&path, &fsl_command::command::RequestOverrides::default());
    (exit, value)
}

/// Run FSL's analyze route over the same counter unit, package, initial state
/// and `Bounded` claim used by its TLA export.
pub(crate) fn counter_analysis() -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let path = counter_request(
        directory.path(),
        json!({"profile": "filament.output.tla2/v1", "obligations": ["Bounded"]}),
    );
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("read the counter request"))
            .expect("a counter request document");
    request["format"] = json!("native-analyze/1");
    let body = request["request"]
        .as_object_mut()
        .expect("the request body");
    body.remove("export");
    body.insert("documents".to_owned(), json!([{"file": "counter-0.json"}]));
    body.insert("items".to_owned(), json!([{"claim": "Bounded"}]));
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("serialize native-analyze request"),
    )
    .expect("write native-analyze request");
    let result = fsl_command::command::analyze(
        &path,
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect("analyze the counter with FSL");
    (
        result.exit_code,
        serde_json::from_str(&result.value.to_string()).expect("analyze document JSON"),
    )
}

/// The JSON form of an FR-286 outcome document.
pub(crate) fn outcome_json(document: &fsl_replay::OutcomeDocument) -> Value {
    serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(document).expect("serializes"),
    )
    .unwrap()
}

/// Writes `BRAKING` as the unit and a `native-run/1` request whose `export`
/// member is `member` into `directory`; returns the request path. Its one
/// obligation is the hybrid claim `SlowEnough`, whose flows the target cannot
/// state, so under `minimum_fidelity` `any` it assembles a package.
pub(crate) fn braking_request(directory: &Path, member: Value) -> PathBuf {
    std::fs::write(directory.join("unit.native"), BRAKING).unwrap();
    let request = json!({"format": "native-run/1", "request": {"models": [],
        "program": {"source": source("unit.native")}, "export": member}});
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

/// An export of `SlowEnough` that assembles: `member` over the defaults.
pub(crate) fn braking_member() -> Value {
    json!({"profile": "filament.output.tla2/v1", "obligations": ["SlowEnough"],
        "minimum_fidelity": "any"})
}

/// FR-1015-AC-1, FSpec FR-811-AC-2/AC-3 and FR-817-AC-3: below the
/// default floor the export refuses with no text, no package and no file,
/// exit 21; under `any` it assembles with the unrepresented record claiming
/// no region. (The `preserved` companion record of FR-811-AC-2 needs the
/// lowering of FR-812, which stays ignored below.)
#[test]
#[trace("TC-2865", "FR-1015-AC-1")]
#[trace("FSpec-TC-1970", "FSpec-FR-811-AC-2")]
#[trace("FSpec-TC-1970", "FSpec-FR-811-AC-3")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-3")]
fn an_export_below_its_fidelity_floor_refuses_with_no_text() {
    let directory = tempfile::tempdir().unwrap();
    let mut member = braking_member();
    member.as_object_mut().unwrap().remove("minimum_fidelity");
    member["output"] = json!({"file": "m.tla"});
    let path = braking_request(directory.path(), member);
    let (exit, value, outcome) =
        run_path(&path, &fsl_command::command::RequestOverrides::default());
    assert_eq!(
        value["export"]["format"], "filament.export-outcome/v1",
        "{value}"
    );
    assert_eq!(value["export"]["status"], "refused", "{value}");
    assert_eq!(
        value["export"]["refusal"]["code"], "unsupported_projection",
        "{value}"
    );
    names(&value["export"], "below-fidelity-floor");
    names(&value["export"]["refusal"]["failing"], "SlowEnough");
    assert!(value["export"].get("target_text").is_none(), "{value}");
    assert!(value["export"].get("package").is_none(), "{value}");
    assert!(!directory.path().join("m.tla").exists());
    assert_eq!(exit, 21, "{value}");
    assert_eq!(
        outcome_json(&outcome.expect("an outcome"))["category"],
        "unsupported"
    );
    let (exit, value) = export(BRAKING, false, braking_member());
    assert_eq!(value["export"]["status"], "assembled", "{value}");
    let record = &value["export"]["records"][0];
    assert_eq!(record["disposition"], "unrepresented", "{value}");
    assert_eq!(record["regions"], json!([]), "{value}");
    assert_eq!(exit, 0, "{value}");
}

/// FR-1015-AC-2, FSpec FR-817-AC-4: a denied output-byte charge stops the
/// export `incomplete` naming `export.output_bytes` and its bound, exit 22,
/// whether the limit is in the member or the `--limit` override; a `limits`
/// entry that is not an FR-255 setting name refuses, exit 20; a setting given
/// in both refuses naming `limits`.
#[test]
#[trace("TC-2865", "FR-1015-AC-2")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-4")]
fn an_export_stops_at_its_output_byte_limit() {
    use fsl_command::command::RequestOverrides;
    let mut member = braking_member();
    member["limits"] = json!({"export.output_bytes": 1});
    let (exit, value) = export(BRAKING, false, member);
    assert_eq!(value["export"]["status"], "incomplete", "{value}");
    names(&value["export"], "export.output_bytes");
    assert_eq!(
        value["export"]["cause"],
        json!({"type": "limit-reached", "limit": "output_bytes", "value": 1,
            "setting": "export.output_bytes"}),
        "{value}"
    );
    assert!(value["export"].get("target_text").is_none(), "{value}");
    assert_eq!(exit, 22, "{value}");
    let mut member = braking_member();
    member["limits"] = json!({"output_bytes": 1});
    let (exit, value) = export(BRAKING, false, member);
    assert_eq!(exit, 20, "{value}");
    names(&value, "invalid-request");
    names(&value, "output_bytes");
    assert!(value.get("export").is_none(), "{value}");
    let directory = tempfile::tempdir().unwrap();
    let path = braking_request(directory.path(), braking_member());
    let limits =
        std::collections::BTreeMap::from([(fsl_foundation::Setting::ExportOutputBytes, 1)]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let (exit, value, _) = run_path(&path, &overrides);
    assert_eq!(value["export"]["status"], "incomplete", "{value}");
    names(&value["export"], "export.output_bytes");
    assert_eq!(exit, 22, "{value}");
    let mut member = braking_member();
    member["limits"] = json!({"export.output_bytes": 9});
    let doubled = tempfile::tempdir().unwrap();
    let path = braking_request(doubled.path(), member);
    let (exit, value, _) = run_path(&path, &overrides);
    assert_eq!(exit, 20, "{value}");
    names(&value, "limits");
    names(&value, "export.output_bytes");
}

/// FR-1015-AC-3, FSpec FR-817-AC-1/AC-2: FSL writes the target file named
/// by `export.output` or by the `output` request override, byte-identically,
/// never over an existing path, and refuses the two together.
#[test]
#[trace("TC-2992", "FR-1015-AC-3")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-1")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-2")]
fn an_export_writes_its_target_file_from_the_member_or_the_override() {
    use fsl_command::command::RequestOverrides;
    // The request member names the file.
    let first = tempfile::tempdir().unwrap();
    let mut with_output = braking_member();
    with_output["output"] = json!({"file": "m.tla"});
    let path = braking_request(first.path(), with_output);
    let (exit, value, _) = run_path(&path, &RequestOverrides::default());
    assert_eq!(exit, 0, "{value}");
    let text = value["export"]["target_text"]
        .as_str()
        .expect("target text");
    let written = std::fs::read(first.path().join("m.tla")).expect("the target file");
    assert_eq!(written, text.as_bytes());
    assert_eq!(
        value["export"]["output"],
        json!({"path": "m.tla", "bytes_written": text.len()}),
        "{value}"
    );
    // The same path again: refused by path before any stage, bytes unchanged.
    let error = fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides: RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    })
    .expect_err("an existing path refuses");
    assert_eq!(error.category().exit_code(), 20);
    let value = error.value().unwrap();
    names(&value, "invalid-request");
    names(&value, "m.tla");
    let document = outcome_json(&error.outcome_document());
    assert_eq!(document["last_stage"], Value::Null, "{document}");
    assert_eq!(document["result"], Value::Null, "{document}");
    assert_eq!(std::fs::read(first.path().join("m.tla")).unwrap(), written);
    // The override names the file: byte-identical.
    let second = tempfile::tempdir().unwrap();
    let path = braking_request(second.path(), braking_member());
    let target = second.path().join("m.tla");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let (exit, value, _) = run_path(&path, &overrides);
    assert_eq!(exit, 0, "{value}");
    assert_eq!(std::fs::read(&target).expect("the target file"), written);
    // The member and the override together: one writer, refused, no file.
    let third = tempfile::tempdir().unwrap();
    let mut with_output = braking_member();
    with_output["output"] = json!({"file": "member.tla"});
    let path = braking_request(third.path(), with_output);
    let target = third.path().join("option.tla");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let (exit, value, _) = run_path(&path, &overrides);
    assert_eq!(exit, 20, "{value}");
    names(&value, "--output");
    names(&value, "output");
    assert!(!target.exists() && !third.path().join("member.tla").exists());
}

/// FR-1015-AC-4, FSpec FR-817-AC-6: an assembled export carries FSpec
/// FR-299's package key apart from its records, with the three export
/// limits at their compile-lifecycle defaults.
#[test]
#[trace("TC-2992", "FR-1015-AC-4")]
#[trace("FSpec-TC-2020", "FSpec-FR-817-AC-6")]
fn an_assembled_export_carries_its_package_key() {
    let member = braking_member();
    let (_, first) = export(BRAKING, false, member.clone());
    let (_, second) = export(BRAKING, false, member.clone());
    let package = &first["export"]["package"];
    let mut keys: Vec<&str> = package
        .as_object()
        .expect("a package member")
        .keys()
        .map(String::as_str)
        .collect();
    keys.sort_unstable();
    assert_eq!(
        keys,
        ["generator", "limits", "source_package", "target_profile"],
        "{first}"
    );
    assert_eq!(
        package["target_profile"], "filament.output.tla2/v1",
        "{first}"
    );
    assert_eq!(
        package["limits"],
        json!({"export.output_bytes": 16_777_216_u64, "export.nodes": 100_000,
            "export.work_units": 16_777_216_u64}),
        "{first}"
    );
    assert_eq!(package, &second["export"]["package"]);
    let mut lowered = member;
    lowered["limits"] = json!({"export.nodes": 99_999});
    let (_, third) = export(BRAKING, false, lowered);
    let mut expected = package.clone();
    expected["limits"]["export.nodes"] = json!(99_999);
    assert_eq!(third["export"]["package"], expected, "{third}");
}

/// FR-255-AC-22: the three `export.*` settings exist with the compile
/// lifecycle's defaults, `export.nodes=7` parses to that setting alone, and an
/// export stops at `export.work_units` naming the bound.
#[test]
#[trace("TC-2993", "FR-255-AC-22")]
fn the_export_settings_take_the_compile_defaults() {
    use fsl_foundation::setting::{parse_operands, Setting};
    for (name, compile) in [
        ("export.output_bytes", "emit.output_bytes"),
        ("export.nodes", "s3.nodes"),
        ("export.work_units", "s3.work_units"),
    ] {
        assert!(Setting::from_name(compile).is_some(), "{compile}");
        assert!(Setting::from_name(name).is_some(), "{name} is a setting");
    }
    let parsed = parse_operands(["export.nodes=7"]).expect("export.nodes parses");
    assert_eq!(parsed.len(), 1);
    assert_eq!(parsed[0].1, 7);
    let mut member = braking_member();
    member["limits"] = json!({"export.work_units": 1});
    let (exit, value) = export(BRAKING, false, member);
    assert_eq!(value["export"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["export"]["cause"],
        json!({"type": "limit-reached", "limit": "work_units", "value": 1,
            "setting": "export.work_units"}),
        "{value}"
    );
    assert_eq!(exit, 22, "{value}");
    let (exit, value) = counter_export(json!({"profile": "filament.output.tla2/v1",
        "obligations": ["Bounded"], "limits": {"export.work_units": 1}}));
    assert_eq!(value["export"]["status"], "incomplete", "{value}");
    assert_eq!(exit, 22, "{value}");
}

/// FR-286-AC-22: the export's FR-286 document has operation `export`, the
/// standard categories and an `exported` result holding the export outcome.
#[test]
#[trace("TC-2994", "FR-286-AC-22")]
fn an_export_outcome_document_has_operation_export() {
    let directory = tempfile::tempdir().unwrap();
    let path = braking_request(directory.path(), braking_member());
    let (exit, value, outcome) =
        run_path(&path, &fsl_command::command::RequestOverrides::default());
    let document = outcome_json(&outcome.expect("an outcome document"));
    assert_eq!(document["operation"], "export", "{document}");
    assert_eq!(document["category"], "success", "{document}");
    assert_eq!(document["last_stage"], "S4", "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
    assert_eq!(document["artifacts"], json!([]), "{document}");
    assert_eq!(document["result"]["kind"], "exported", "{document}");
    assert_eq!(document["result"]["export"], value["export"], "{document}");
    assert_eq!(exit, 0);
    let limited = tempfile::tempdir().unwrap();
    let mut member = braking_member();
    member["limits"] = json!({"export.output_bytes": 1});
    let path = braking_request(limited.path(), member);
    let (_, _, outcome) = run_path(&path, &fsl_command::command::RequestOverrides::default());
    let document = outcome_json(&outcome.expect("an outcome document"));
    assert_eq!(document["operation"], "export", "{document}");
    assert_eq!(document["category"], "incomplete", "{document}");
    assert_eq!(document["result"]["kind"], "exported", "{document}");
}

/// FR-865-AC-7: an export outcome renders as its header, target, bytes
/// written and output path, and no other line.
#[test]
#[trace("TC-2996", "FR-865-AC-7")]
fn an_export_outcome_renders_as_four_lines() {
    use filament_exact::Cancel;
    use fsl_inspect::{render_outcome, RenderForm, RenderSources};
    let directory = tempfile::tempdir().unwrap();
    let path = counter_request(
        directory.path(),
        json!({"profile": "filament.output.tla2/v1", "obligations": ["Bounded"],
            "output": {"file": "m.tla"}}),
    );
    let (_, value, outcome) = run_path(&path, &fsl_command::command::RequestOverrides::default());
    let document = outcome.expect("an outcome document");
    let rendered = render_outcome(
        &document,
        RenderForm::Text,
        &RenderSources::from_sources(Vec::new()),
        fsl_replay::RenderLimits::default(),
        &Cancel::new(),
    )
    .expect("the document renders");
    let text = rendered.value().as_str().to_owned();
    let length = value["export"]["target_text"]
        .as_str()
        .expect("target text")
        .len();
    assert_eq!(
        text.lines().collect::<Vec<_>>(),
        [
            "export: success (exit 0) at stage packaging".to_owned(),
            "target: tla filament.output.tla2/v1".to_owned(),
            format!("bytes written: {length}"),
            "output: m.tla".to_owned(),
        ],
        "{text}"
    );
}

/// FR-1016-AC-1, FSpec FR-812-AC-1, FR-814-AC-3 and FR-817-AC-1: the TLA+
/// module is canonical ASCII with one `fsl:` comment per definition.
#[test]
#[trace("TC-2866", "FR-1016-AC-1")]
#[trace("FSpec-TC-1971", "FSpec-FR-812-AC-1")]
#[trace("FSpec-TC-1973", "FSpec-FR-814-AC-3")]
#[trace("FSpec-TC-1976", "FSpec-FR-817-AC-1")]
fn the_tla_module_is_canonical_text() {
    let (exit, value) = export(
        &low_unit(),
        true,
        json!({"profile": "filament.output.tla2/v1", "obligations": ["Low"]}),
    );
    let text = value["export"]["target_text"]
        .as_str()
        .expect("target text");
    assert!(text.starts_with("---- MODULE M_"), "{text}");
    assert!(text.is_ascii(), "{text}");
    assert!(
        text.ends_with("====\n") && !text.ends_with("\n\n"),
        "{text}"
    );
    for part in [
        "VARIABLES",
        "Init ==",
        "Next ==",
        "Spec ==",
        "WF_vars(Next)",
        "\\* fsl: ",
    ] {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(!text.lines().any(|line| line.ends_with(' ')), "{text}");
    assert!(value["export"]["name_map"].is_array(), "{value}");
    assert_eq!(exit, 0, "{value}");
}

/// FR-1017-AC-1, FSpec FR-813-AC-5 and FR-651-AC-2: the Lean file states
/// the obligation as a proposition with no theorem, proof or `sorry`.
#[test]
#[trace("TC-2867", "FR-1017-AC-1")]
#[trace("FSpec-TC-1972", "FSpec-FR-813-AC-5")]
fn the_lean_file_states_obligations_without_proofs() {
    let (_, value) = export(
        &low_unit(),
        true,
        json!({"profile": "filament.output.lean4/v1", "obligations": ["Low"]}),
    );
    let text = value["export"]["target_text"]
        .as_str()
        .expect("target text");
    assert!(text.is_ascii(), "{text}");
    for part in [
        "structure State",
        "def Init",
        "def Step",
        "def Ob_",
        "-- fsl: ",
    ] {
        assert!(text.contains(part), "{part}: {text}");
    }
    assert!(
        !text.contains("theorem") && !text.contains("sorry"),
        "{text}"
    );
}

/// FR-1018-AC-1, FSpec FR-818-AC-1: the counter export equals its reviewed
/// golden files byte for byte.
#[test]
#[trace("TC-2868", "FR-1018-AC-1")]
#[trace("FSpec-TC-1977", "FSpec-FR-818-AC-1")]
fn the_counter_export_equals_its_golden_files() {
    let golden = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/export");
    let update = std::env::var_os("FSL_UPDATE_EXPORT_GOLDENS").is_some();
    for (profile, file) in [
        ("filament.output.tla2/v1", "counter.tla"),
        ("filament.output.lean4/v1", "counter.lean"),
    ] {
        let (_, value) = counter_export(json!({"profile": profile, "obligations": ["Bounded"]}));
        let actual = value["export"]["target_text"]
            .as_str()
            .unwrap_or_else(|| panic!("{file}: {value}"));
        if update {
            std::fs::create_dir_all(&golden).expect("create the export golden directory");
            std::fs::write(golden.join(file), actual).expect("write the export golden");
        }
        let expected = std::fs::read_to_string(golden.join(file))
            .unwrap_or_else(|error| panic!("golden {file}: {error}"));
        assert_eq!(actual, expected, "{file}");
    }
}

/// FR-1018-AC-2, FSpec FR-818-AC-2: with TLC present its state count and
/// verdict equal FSL's independent analyze run over the same counter; without
/// it the export refuses `tool-unavailable` naming `tlc` (FR-1015-AC-20).
/// Export itself reports no exploration.
#[test]
#[trace("TC-2868", "FR-1018-AC-2")]
#[trace("TC-3020", "FR-1015-AC-20")]
#[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
fn the_tlc_oracle_agrees_or_names_the_missing_tool() {
    let (analysis_exit, analysis) = counter_analysis();
    assert_eq!(analysis_exit, 0, "{analysis}");
    let fsl_item = analysis["items"]
        .as_array()
        .and_then(|items| items.first())
        .expect("FSL analyzed the Bounded item");
    let fsl_states = fsl_item["exploration"]["states"]
        .as_str()
        .and_then(|states| states.parse::<u64>().ok())
        .expect("FSL reported explored states");
    let fsl_verdict = match fsl_item["category"].as_str() {
        Some("success") => "holds",
        Some("violation") => "violated",
        other => panic!("unexpected FSL result {other:?}: {fsl_item}"),
    };
    let (exit, value) = counter_export(json!({"profile": "filament.output.tla2/v1",
        "obligations": ["Bounded"], "observer": "tlc"}));
    assert!(value["export"].get("native").is_none(), "{value}");
    if value["export"]["status"] == "refused" {
        // FR-1015-AC-20: without TLC the export names the missing tool.
        let refusal = &value["export"]["refusal"];
        assert_eq!(refusal["cause"], "tool-unavailable", "{value}");
        assert_eq!(refusal["tool"], "tlc", "{value}");
        names(refusal, "tlc");
        assert_eq!(exit, 21, "{value}");
        return;
    }
    let observer = &value["export"]["observer"];
    match observer["outcome"].as_str() {
        Some("completed") => {
            assert_eq!(
                observer["reachable_states"], fsl_states,
                "{value}; FSL: {analysis}"
            );
            assert_eq!(observer["verdict"], fsl_verdict, "{value}; FSL: {analysis}");
        }
        other => panic!("unexpected TLC observer outcome {other:?}: {value}"),
    }
}

// ---- QSL-1978: hybrid plans ----------------------------------------------

const TANK: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     hybrid Tank using p {\n\
       initial { mode Fill when { h = 0 }; }\n\
       mode Fill invariant { h <= 10 } flow { h' = 1; }\n\
         transition to Drain when { h >= 8 } reset { h = h };\n\
       mode Drain invariant { h >= 0 } flow { h' = -2; }\n\
     }\n\
     type Lengths = Int[0, 1];\n";

/// The reference hybrid provider (FR-1019) to register beside
/// `Engines::fsl()` through `command::run` (FR-1021: the engine set is
/// a library parameter, never a request member).
fn reference_hybrid_providers() -> Vec<fsl_analyze::analyze::Engine> {
    vec![fsl_analyze::analyze::Engine::hybrid_reference()
        .expect("the reference hybrid provider is registered")]
}

/// Runs `unit` with the `synthesis` member through `command::run`
/// with `providers` registered beside `Engines::fsl()`.
fn run_with_providers(
    unit: &str,
    synthesis: Value,
    providers: Vec<fsl_analyze::analyze::Engine>,
) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [], "program": {"source": source("unit.native")}, "synthesis": synthesis}});
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        providers,
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

#[test]
#[trace("FR-1037-AC-4")]
fn native_plan_grammar_refusals_retain_completed_package_stage() {
    let state_plan = plan_unit("Int[0, 1]", "", "Reach.length >= 0");
    let hybrid = tank_unit("Reach.final.mode = Tank::Mode::Drain");
    for (unit, with_model, member, cause, path, hint) in [
        (
            &state_plan,
            true,
            json!({"declaration": "Reach"}),
            "missing-member",
            "/request/synthesis/initial",
            "Add the required member to the request document.",
        ),
        (
            &hybrid,
            false,
            tank_member(None),
            "missing-member",
            "/request/synthesis/dwell_grid",
            "Add the required member to the request document.",
        ),
        (
            &hybrid,
            false,
            json!({"declaration": "Reach", "initial": "must-not-be-read.json", "dwell_grid": rational("1", "1")}),
            "unknown-member",
            "/request/synthesis/initial",
            "Remove the member that this request format does not define.",
        ),
    ] {
        let directory = tempfile::tempdir().expect("request directory");
        spine::write(directory.path(), Case::Healthy).expect("original model fixtures");
        std::fs::write(directory.path().join("unit.native"), unit).expect("program file");
        let models = if with_model {
            json!([{"format": "semantic-ir/2.0.0", "source": source("spine-model.semantic-ir.json")}])
        } else {
            json!([])
        };
        let request = json!({"format": "native-run/1", "request": {
            "models": models, "program": {"source": source("unit.native")}, "synthesis": member
        }});
        let request_path = directory.path().join("request.json");
        std::fs::write(
            &request_path,
            serde_json::to_vec(&request).expect("request JSON"),
        )
        .expect("request file");
        let error = fsl_command::command::run(&fsl_command::command::RunRequest::new(
            &request_path,
            &crate::negotiation::Fr290,
        ))
        .expect_err("form admission refuses before any engine");
        assert_eq!(error.category().exit_code(), 20);
        let bytes = fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("public native refusal");
        let document: Value = serde_json::from_slice(&bytes).expect("native JSON");
        assert_eq!(
            document,
            json!({
                "format": "filament-outcome/1", "operation": "execute", "last_stage": "S5",
                "category": "refusal", "items": [], "artifacts": [], "result": null,
                "diagnostics": [{
                    "code": "invalid_runtime_input", "cause": cause, "details": {"path": path},
                    "hint": hint, "locus": null,
                    "message": format!("invalid synthesis request member {path}: {cause}: invalid_runtime_input/{cause}: {path}")
                }]
            }),
            "{document}"
        );
    }
}

fn rational(numerator: &str, denominator: &str) -> Value {
    json!({"type": "rational", "numerator": numerator, "denominator": denominator})
}

fn tank_unit(goal: &str) -> String {
    format!("{TANK}synthesis Reach using p grammar Tank domain Lengths satisfies {{ {goal} }};\n")
}

fn tank_member(grid: Option<Value>) -> Value {
    let mut synthesis = json!({"declaration": "Reach"});
    if let Some(grid) = grid {
        synthesis["dwell_grid"] = grid;
    }
    synthesis
}

/// FR-1021-AC-1, FSpec FR-819-AC-1 to AC-4: a hybrid model plans
/// `feasible` through the reference provider registered by the caller,
/// `infeasible` with a certified proof, `unsupported` through `run`, whose
/// engine set holds no hybrid provider, and needs a `dwell_grid`.
#[test]
#[trace("TC-2871", "FR-1021-AC-1")]
#[trace("FSpec-TC-1966", "FSpec-FR-819-AC-1")]
#[trace("FSpec-TC-1966", "FSpec-FR-819-AC-2")]
#[trace("FSpec-TC-1966", "FSpec-FR-819-AC-3")]
#[trace("FSpec-TC-1966", "FSpec-FR-819-AC-4")]
fn a_hybrid_model_plans_through_its_provider() {
    let grid = || Some(rational("1", "1"));
    let (_, value) = run_with_providers(
        &tank_unit("Reach.final.mode = Tank::Mode::Drain"),
        tank_member(grid()),
        reference_hybrid_providers(),
    );
    assert_eq!(value["synthesis"]["status"], "feasible", "{value}");
    assert!(value["synthesis"]["bound"].is_null(), "{value}");
    assert_eq!(
        value["synthesis"]["plan"]["states"],
        json!([{"mode": "Fill"}, {"mode": "Drain"}]),
        "the plan includes its actual initial and terminal hybrid modes: {value}"
    );
    let (_, value) = run_with_providers(
        &tank_unit("Reach.final.h >= 12"),
        tank_member(grid()),
        reference_hybrid_providers(),
    );
    assert_eq!(value["synthesis"]["status"], "infeasible", "{value}");
    assert_eq!(value["synthesis"]["certification"], "certified", "{value}");
    let (exit, value) = run(
        &tank_unit("Reach.final.mode = Tank::Mode::Drain"),
        false,
        ("synthesis", tank_member(grid())),
    );
    assert_eq!(value["synthesis"]["status"], "unsupported", "{value}");
    names(&value["synthesis"], "hybrid-dynamics");
    assert_eq!(exit, 21, "{value}");
    let (exit, value) = run(
        &tank_unit("Reach.final.mode = Tank::Mode::Drain"),
        false,
        ("synthesis", tank_member(None)),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "missing-member");
    names(&value, "/synthesis/dwell_grid");
}

/// FR-1011-AC-1 and FR-1021-AC-1: hybrid search charges generated path
/// states and candidate evaluations to the request's named limits.
#[test]
#[trace("FR-1011-AC-1", "FR-1021-AC-1")]
fn hybrid_plan_search_enforces_actual_state_and_work_limits() {
    let unit = tank_unit("Reach.final.mode = Tank::Mode::Drain");

    let mut member = tank_member(Some(rational("1", "1")));
    member["limits"] = json!({"max_states": 1});
    let (_, value) = run_with_providers(&unit, member, reference_hybrid_providers());
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["limit"], "max_states",
        "{value}"
    );
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "plan_search.max_states",
        "{value}"
    );
    assert_eq!(value["synthesis"]["explored"]["states"], 1, "{value}");
    assert_eq!(
        value["synthesis"]["explored"]["work"], 2,
        "path extension is metered: {value}"
    );

    let mut member = tank_member(Some(rational("1", "1")));
    member["limits"] = json!({"max_work": 1});
    let (_, value) = run_with_providers(&unit, member, reference_hybrid_providers());
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(value["synthesis"]["cause"]["limit"], "max_work", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "plan_search.max_work",
        "{value}"
    );
    assert_eq!(value["synthesis"]["explored"]["states"], 1, "{value}");
    assert_eq!(value["synthesis"]["explored"]["work"], 1, "{value}");
}

/// FR-1021-AC-1: finite grid exhaustion has its own stop cause when neither
/// candidate validation nor the independent infeasibility proof succeeds.
#[test]
#[trace("FR-1021-AC-1")]
fn hybrid_plan_reports_grid_exhaustion_after_unproved_candidates() {
    let member = tank_member(Some(rational("11", "1")));
    let (_, value) = run_with_providers(
        &tank_unit("Reach.final.mode = Tank::Mode::Drain"),
        member,
        reference_hybrid_providers(),
    );
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"],
        json!({
            "type": "grid-exhausted",
            "dwell_grid": rational("11", "1")
        }),
        "{value}"
    );
}

/// FR-1010-AC-3: a deadline of zero is shared by search and provider work
/// and is reported as a deadline cancellation before any state is explored.
#[test]
#[trace("FR-1010-AC-3")]
fn hybrid_plan_observes_the_request_deadline_before_search() {
    let mut member = tank_member(Some(rational("1", "1")));
    member["deadline_ms"] = json!(0);
    let (_, value) = run_with_providers(
        &tank_unit("Reach.final.mode = Tank::Mode::Drain"),
        member,
        reference_hybrid_providers(),
    );
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"],
        json!({"type": "cancelled", "source": "deadline"}),
        "{value}"
    );
    assert_eq!(value["synthesis"]["explored"]["states"], 0, "{value}");
    assert_eq!(value["synthesis"]["explored"]["work"], 0, "{value}");
}

/// FR-1021-AC-2, FSpec FR-805-AC-8 and AC-6: `dwell_grid` is an exact
/// rational in the run value form, `engines` is not a member, and the
/// `unsupported` outcome carries every member with its no-plan members null.
#[test]
#[trace("TC-2871", "FR-1021-AC-2")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-8")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-6")]
fn a_hybrid_plan_request_reads_an_exact_grid_and_no_engine_member() {
    let unit = tank_unit("Reach.final.mode = Tank::Mode::Drain");
    for (grid, cause) in [
        (json!(1), "wrong-value-kind"),
        (rational("0", "1"), "invalid-value"),
    ] {
        let (exit, value) = run(&unit, false, ("synthesis", tank_member(Some(grid))));
        assert_eq!(exit, 20, "{value}");
        names(&value, cause);
        names(&value, "/synthesis/dwell_grid");
    }
    let mut member = tank_member(Some(rational("1", "2")));
    member["engines"] = json!("fsl_with_reference_hybrid");
    let (exit, value) = run(&unit, false, ("synthesis", member));
    assert_eq!(exit, 20, "{value}");
    names(&value, "unknown-member");
    names(&value, "/synthesis/engines");
    let (_, value) = run(
        &unit,
        false,
        ("synthesis", tank_member(Some(rational("1", "2")))),
    );
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "unsupported", "{value}");
    for member in ["plan", "replay", "certificate", "certification", "bound"] {
        assert!(
            outcome.get(member).is_some_and(Value::is_null),
            "{member}: {value}"
        );
    }
    assert!(outcome["objective"]["value"].is_null(), "{value}");
}

// ---- QSL-1978: the counter fixture and the planner's test seams ----------

const PLANNING_FIXTURES: &str = "proposals/planning-v1/fixtures/";

/// The declaration FSpec FR-650 "The counter fixture" holds verbatim.
const COUNTER_REACH: &str =
    "synthesis Reach using p grammar M::Counter domain Upto5 satisfies { Reach.final.value = 8 };";

/// Writes FSpec's published fixture `case` into a directory, the unit with
/// `edit` applied, and returns the directory and its `native-run/1` request
/// whose `synthesis` member is the fixture's `plan.json` merged with
/// `synthesis`.
fn fixture_request(
    case: &str,
    edit: &dyn Fn(String) -> String,
    synthesis: Value,
) -> (tempfile::TempDir, PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    let prefix = format!("{PLANNING_FIXTURES}{case}/");
    let mut files = 0;
    for (path, bytes) in filament_specification::published_files(&prefix) {
        let name = path.strip_prefix(&prefix).expect("a fixture file");
        std::fs::write(directory.path().join(name), bytes).unwrap();
        files += 1;
    }
    assert_eq!(files, 4, "FSpec publishes the {case} fixture's four files");
    // The planning-v1 fixture labels its seed as observation `initial` at a
    // handler anchor. Native-run initial states use the FR-106 current role
    // and initialization anchor, so translate the fixture metadata at this
    // request boundary while preserving its model state verbatim.
    let snapshot_path = directory.path().join("snapshot.json");
    let mut snapshot: Value =
        serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
    assert_eq!(snapshot["observation"], "initial");
    assert_eq!(snapshot["anchor"]["kind"], "handler");
    snapshot["observation"] = json!("current");
    snapshot["anchor"]["kind"] = json!("initialization");
    if case == "timed-go" {
        // Clock places are not snapshot data members in native-run;
        // FR-415 initializes each present clock to zero in TimedSystem.
        let fields = snapshot["populations"][0]["objects"][0]["fields"]
            .as_object_mut()
            .expect("timed-go snapshot fields");
        assert_eq!(
            fields.remove("x"),
            Some(json!({"kind": "rational", "numerator": "0", "denominator": "1"})),
            "the pinned timed-go clock starts at zero"
        );
    }
    std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit_path = directory.path().join("unit.native");
    let unit = std::fs::read_to_string(&unit_path).unwrap();
    std::fs::write(&unit_path, edit(unit)).unwrap();
    let mut member: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("plan.json")).unwrap())
            .unwrap();
    // A `null` member removes the fixture's own member.
    for (key, value) in synthesis.as_object().into_iter().flatten() {
        if value.is_null() {
            member.as_object_mut().expect("a plan object").remove(key);
        } else {
            member[key] = value.clone();
        }
    }
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": source("model.semantic-ir.json")}],
        "program": {"source": source("unit.native")}, "synthesis": member}});
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    (directory, path)
}

fn run_plan_path(path: &Path) -> (u8, Value) {
    run_result(fsl_command::command::run(
        &fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290),
    ))
}

fn run_result(
    result: std::result::Result<
        fsl_command::command::RunResult,
        Box<fsl_command::command::RunError>,
    >,
) -> (u8, Value) {
    match result {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn fixture(case: &str, edit: &dyn Fn(String) -> String, synthesis: Value) -> (u8, Value) {
    let (_directory, path) = fixture_request(case, edit, synthesis);
    run_plan_path(&path)
}

fn counter_goal(goal: &str) -> impl Fn(String) -> String + '_ {
    move |unit: String| {
        unit.replace(
            COUNTER_REACH,
            &COUNTER_REACH.replace("Reach.final.value = 8", goal),
        )
    }
}

const DOUBLE_COSTS_FIVE: &str =
    "minimize sum<Cost>(s in Reach.steps : if s.operation = M::Op::double then 5 else 1) satisfies";

fn operations(outcome: &Value) -> Vec<String> {
    outcome["plan"]["steps"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|step| step["operation"].as_str().unwrap_or_default().to_owned())
        .collect()
}

/// FR-755-AC-1, FSpec FR-650-AC-1/AC-2 and FR-805-AC-7: over the counter,
/// `length` gives `inc, double, double` at `{"type": "integer", "value": "3"}` and the
/// `double`-costs-five sum gives `inc, inc, inc, double` at 8.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
#[trace("FSpec-TC-1603", "FSpec-FR-650-AC-1")]
#[trace("FSpec-TC-1603", "FSpec-FR-650-AC-2")]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-7")]
fn the_counter_plans_by_length_and_by_step_cost() {
    let (exit, value) = fixture("counter", &|unit| unit, json!({}));
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(operations(outcome), ["inc", "double", "double"], "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "integer", "value": "3"}),
        "{value}"
    );
    assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
    assert_eq!(exit, 0, "{value}");
    let (_, value) = fixture(
        "counter",
        &|unit| {
            unit.replace(
                COUNTER_REACH,
                &COUNTER_REACH.replace("satisfies", DOUBLE_COSTS_FIVE),
            )
        },
        json!({}),
    );
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        operations(outcome),
        ["inc", "inc", "inc", "double"],
        "{value}"
    );
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "integer", "value": "8"}),
        "{value}"
    );
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// FR-755-AC-2, FSpec FR-650-AC-5/AC-7: a tampered `potential` certificate
/// demotes the plan to `feasible`; a tampered closure certificate leaves the
/// goal-21 run `incomplete` with `certificate-rejected`, never `infeasible`.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
#[trace("FSpec-TC-1603", "FSpec-FR-650-AC-5")]
#[trace("FSpec-TC-1603", "FSpec-FR-650-AC-7")]
fn a_tampered_certificate_is_rejected_by_the_core() {
    let (_, value) = fixture(
        "counter",
        &counter_goal("Reach.final.value = 21"),
        json!({}),
    );
    assert_eq!(value["synthesis"]["status"], "infeasible", "{value}");
    assert_eq!(
        value["synthesis"]["certificate"]["outcome"], "accepted",
        "{value}"
    );

    let (_directory, path) = fixture_request("counter", &|unit| unit, json!({}));
    let (_, value) = run_result(fsl_command::command::run(
        &fsl_command::command::RunRequest {
            plan_fault: Some(&PlanFault::DropSuccessor {
                entry: 0,
                successor: 1,
            }),
            ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
        },
    ));
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "feasible", "{value}");
    assert_eq!(operations(outcome), ["inc", "double", "double"], "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "rejected", "{value}");
    assert_eq!(outcome["certificate"]["rule"], "closure", "{value}");
    assert_eq!(outcome["certificate"]["entry"], 0, "{value}");
    assert_eq!(outcome["certification"], "uncertified", "{value}");

    let (_directory, path) = fixture_request(
        "counter",
        &counter_goal("Reach.final.value = 21"),
        json!({}),
    );
    let (exit, value) = run_result(fsl_command::command::run(
        &fsl_command::command::RunRequest {
            plan_fault: Some(&PlanFault::DropSuccessor {
                entry: 0,
                successor: 0,
            }),
            ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
        },
    ));
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "incomplete", "{value}");
    names(&outcome["cause"], "certificate-rejected");
    assert!(outcome["plan"].is_null(), "{value}");
    assert_eq!(exit, 22, "{value}");
}

/// FR-755-AC-4, FSpec FR-650-AC-6: a substituted plan whose fifth `double`
/// is disabled is a method failure naming step 4, with no outcome written.
#[test]
#[trace("TC-2105", "FR-755-AC-4")]
#[trace("FSpec-TC-1603", "FSpec-FR-650-AC-6")]
fn a_substituted_plan_that_fails_replay_is_a_method_failure() {
    let (_directory, path) = fixture_request("counter", &|unit| unit, json!({}));
    let (exit, value) = run_result(fsl_command::command::run(
        &fsl_command::command::RunRequest {
            plan_fault: Some(&PlanFault::ReportPlan(vec!["double".to_owned(); 5])),
            ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
        },
    ));
    assert_eq!(exit, 30, "{value}");
    names(&value, "double");
    names(&value, "4");
    assert!(value["synthesis"].get("status").is_none(), "{value}");
}

/// FR-1012-AC-6, FSpec FR-801-AC-8: the canonical exploration pins the
/// counts of a stopped counter search.
#[test]
#[trace("TC-2862", "FR-1012-AC-6")]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-8")]
fn the_canonical_exploration_pins_stopped_counts() {
    for (limits, states, work) in [
        (json!({"max_states": 2}), 2, 6),
        (json!({"max_work": 1}), 1, 1),
    ] {
        let first = fixture("counter", &|unit| unit, json!({"limits": limits}));
        let second = fixture("counter", &|unit| unit, json!({"limits": limits}));
        let outcome = &first.1["synthesis"];
        assert_eq!(outcome["status"], "incomplete", "{}", first.1);
        assert_eq!(outcome["explored"]["states"], states, "{}", first.1);
        assert_eq!(outcome["explored"]["work"], work, "{}", first.1);
        assert!(outcome["plan"].is_null(), "{}", first.1);
        assert_eq!(first.1.to_string(), second.1.to_string());
    }
}

/// FR-1012-AC-4, FSpec FR-808-AC-1/2/3/5: timed plans carry exact delays and
/// `elapsed` in the run value form.
#[test]
#[trace("TC-2862", "FR-1012-AC-4")]
#[trace("FSpec-TC-1958", "FSpec-FR-808-AC-1")]
#[trace("FSpec-TC-1958", "FSpec-FR-808-AC-2")]
#[trace("FSpec-TC-1958", "FSpec-FR-808-AC-3")]
#[trace("FSpec-TC-1958", "FSpec-FR-808-AC-5")]
#[trace("FR-1012-AC-19", "FSpec-FR-802-AC-6")]
fn timed_plans_carry_exact_delays() {
    let (_, value) = fixture("timed-tick", &|unit| unit, json!({}));
    let outcome = &value["synthesis"];
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type":"integer", "value":"5"}),
        "no objective minimizes length: {value}"
    );
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
    let (_, elapsed_value) = fixture(
        "timed-tick",
        &|unit| unit.replace("satisfies", "minimize Reach.elapsed satisfies"),
        json!({}),
    );
    names(
        &elapsed_value["synthesis"]["objective"]["value"],
        "\"unit\":\"min\"",
    );
    names(
        &elapsed_value["synthesis"]["objective"]["value"],
        "\"numerator\":\"30\"",
    );
    for step in outcome["plan"]["steps"].as_array().expect("steps") {
        names(&step["delay"], "\"numerator\":\"0\"");
    }
    let (_, value) = fixture("timed-go", &|unit| unit, json!({}));
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["certificate"]["type"], "closure", "{value}");
    names(&outcome["plan"]["steps"][0]["delay"], "\"numerator\":\"2\"");
    let strict = |unit: String| unit.replace("x >= 2", "x > 2");
    let first = fixture("timed-go", &strict, json!({}));
    let second = fixture("timed-go", &strict, json!({}));
    let outcome = &first.1["synthesis"];
    assert_eq!(outcome["status"], "feasible", "{}", first.1);
    assert_eq!(outcome["bound"]["side"], "lower", "{}", first.1);
    assert_eq!(outcome["bound"]["attained"], false, "{}", first.1);
    names(&outcome["plan"]["steps"][0]["delay"], "\"numerator\":\"5\"");
    names(
        &outcome["plan"]["steps"][0]["delay"],
        "\"denominator\":\"2\"",
    );
    assert_eq!(first.1.to_string(), second.1.to_string());
}

/// Continuous objectives need their own extremum proof; a tick objective
/// still evaluates its original expression instead of borrowing elapsed's bound.
#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-802-AC-5", "FSpec-FR-808-AC-3")]
fn timed_objectives_admit_only_supported_continuous_extrema() {
    for objective in ["minimize Reach.elapsed * Reach.elapsed", "maximize Reach.elapsed"] {
        let (exit, value) = fixture(
            "timed-go",
            &|unit| unit.replace("minimize Reach.elapsed", objective),
            json!({"limits":{"max_work":1}}),
        );
        assert_eq!(exit, 21, "{value}");
        assert_eq!(value["code"], "unsupported_construct", "{value}");
        names(
            &value,
            "continuous-delay objective without an independent extremum proof",
        );
        assert!(value.get("synthesis").is_none(), "{value}");
    }
    let (_, value) = fixture(
        "timed-tick",
        &|unit| unit.replace("satisfies", "minimize Reach.elapsed * 2 satisfies"),
        json!({}),
    );
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
    names(&outcome["objective"]["value"], "\"numerator\":\"60\"");
    names(&outcome["objective"]["value"], "\"unit\":\"min\"");
}

/// The independently proved bound evaluates the authored affine objective
/// at the exact lower endpoint, while replay reports the attained witness.
#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-802-AC-5", "FSpec-FR-808-AC-3")]
fn a_dense_affine_objective_keeps_its_own_proved_bound() {
    for (guard, status, value, delay) in [
        ("x >= 2", "optimal", "4", "2"),
        ("x > 2", "feasible", "5", "5"),
    ] {
        let (exit, document) = fixture(
            "timed-go",
            &|unit| {
                unit.replace("x >= 2", guard)
                    .replace("minimize Reach.elapsed", "minimize Reach.elapsed * 2")
            },
            json!({}),
        );
        let outcome = &document["synthesis"];
        assert_eq!(exit, 0, "{document}");
        assert_eq!(outcome["status"], status, "{document}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
        assert_eq!(outcome["replay"]["outcome"], "reproduced", "{document}");
        assert_eq!(outcome["objective"]["value"]["numerator"], value, "{document}");
        assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], delay, "{document}");
        if status == "feasible" {
            assert_eq!(outcome["bound"]["value"]["numerator"], "4", "{document}");
            assert_eq!(outcome["bound"]["attained"], false, "{document}");
        }
    }
}

/// The tick period advances timed policy positions even when the native
/// invocation's delay is zero. Independent closure must read that same clock.
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
fn positive_length_tick_policies_use_the_original_tick_stamps() {
    for (deadline, expected_exit, expected_status) in [(30, 0, "optimal"), (25, 10, "infeasible")] {
        let (exit, value) = fixture(
            "timed-tick",
            &|unit| {
                let unit = unit.replacen(
                    "model M",
                    "profile policy_clock = \"filament.temporal.timed/v1\";\nmodel M",
                    1,
                )
                    .replace("Int[0, 5]", "Int[3, 3]")
                    .replace("Reach.final.work = 2", "Reach.final.work = 0");
                format!(
                    "{unit}\ntemporal OnSchedule using policy_clock over (c: M::Line) clock \"model-time\" on origin {{\n\
                     always[0 min, 20 min] holds(c.ticks < 3) and eventually[{deadline} min, {deadline} min] holds(c.ticks = 3)\n}}"
                )
            },
            json!({"policy":["OnSchedule"], "accounting":{"work_units":100_000_000_u64}}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(exit, expected_exit, "{value}");
        assert_eq!(outcome["status"], expected_status, "{value}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
        if deadline == 30 {
            assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
            assert_eq!(
                operations(outcome)
                    .iter()
                    .filter(|op| op.as_str() == "tick")
                    .count(),
                3
            );
            assert!(outcome["plan"]["steps"]
                .as_array()
                .unwrap()
                .iter()
                .all(|step| step["delay"]["numerator"] == "0"));
        } else {
            assert!(outcome["plan"].is_null());
        }
    }
}

/// The model's earliest delay violates this policy. Closure has to cover the
/// later satisfying singleton to prove the correct elapsed minimum.
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn positive_dense_policy_finds_the_later_native_delay() {
    for (deadline, expected_exit, expected_status) in [(3, 0, "optimal"), (1, 10, "infeasible")] {
        let (exit, value) = fixture(
            "timed-go",
            &|unit| {
                let unit = unit.replacen(
                    "model M",
                    "profile policy_clock = \"filament.temporal.timed/v1\";\nmodel M",
                    1,
                );
                format!(
                    "{unit}\ntemporal OnSchedule using policy_clock over (c: M::Machine) clock \"model-time\" on origin {{\n\
                     always[0 s, 2 s] holds(not c.done) and eventually[{deadline} s, {deadline} s] holds(c.done)\n}}"
                )
            },
            json!({"policy":["OnSchedule"]}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(exit, expected_exit, "{value}");
        assert_eq!(outcome["status"], expected_status, "{value}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
        if deadline == 3 {
            assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
            assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "3");
        } else {
            assert!(outcome["plan"].is_null());
        }
    }
}

/// Native delay eligibility starts at two seconds, but the authored goal
/// is false there. Both plan owners must search the later goal cells.
#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn a_dense_goal_comparison_changes_the_elapsed_minimum() {
    let (exit, value) = fixture(
        "timed-go",
        &|unit| {
            unit.replace(
                "satisfies { Reach.final.done }",
                "satisfies { Reach.final.done and Reach.elapsed * 2 + 1 s >= 7 s }",
            )
        },
        json!({}),
    );
    let outcome = &value["synthesis"];
    assert_eq!(exit, 0, "{value}");
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["plan"]["steps"][0]["delay"]["numerator"], "3");
}

/// FR-1012-AC-5, FSpec FR-809-AC-1/2: probabilistic plans compute exact
/// probabilities.
#[test]
#[trace("TC-2862", "FR-1012-AC-5")]
#[trace("FSpec-TC-1959", "FSpec-FR-809-AC-1")]
#[trace("FSpec-TC-1959", "FSpec-FR-809-AC-2")]
fn probabilistic_plans_compute_exact_probabilities() {
    let (_, value) = fixture("probabilistic-try", &|unit| unit, json!({}));
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(operations(outcome), ["retry"], "{value}");
    let (_, value) = fixture(
        "probabilistic-try",
        &|unit| {
            unit.replace("satisfies", "maximize Reach.probability satisfies")
                .replace(
                    "Reach.final.done",
                    "Reach.final.done and forall(s in Reach.steps: s.operation = M::Op::try)",
                )
        },
        json!({}),
    );
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(operations(outcome), ["try", "try"], "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "rational", "numerator": "3", "denominator": "4"}),
        "{value}"
    );
}

/// A positive draw can be disabled even though another draw of its action
/// completes. Closure cannot keep the resulting partial support.
#[test]
#[trace("FR-1012-AC-5", "FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn a_probabilistic_plan_cannot_schedule_only_its_enabled_draws() {
    let (exit, document) = fixture(
        "probabilistic-try",
        &|unit| {
            unit.replace("type Lengths = Int[1, 2]", "type Lengths = Int[1, 1]")
                .replace("self.done = (pre(self.done) or ok)", "self.done = (pre(self.done) or ok) and ok")
                .replace(
                    "satisfies { Reach.final.done }",
                    "satisfies { Reach.final.done and forall(s in Reach.steps: s.operation = M::Op::try) }",
                )
        },
        json!({}),
    );
    let outcome = &document["synthesis"];
    assert_eq!(exit, 10, "{document}");
    assert_eq!(outcome["status"], "infeasible", "{document}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
    assert!(outcome["plan"].is_null(), "{document}");
}

/// The cut's final state has a finite native clock invariant. Its terminal
/// stutter cannot supply a time-divergent policy behavior.
#[test]
#[trace("FR-1012-AC-16", "FR-1012-AC-19")]
fn a_dense_plan_cannot_stutter_in_a_native_time_locked_state() {
    let (exit, document) = fixture(
        "timed-go",
        &|unit| {
            unit.replacen("model M", "profile timing_policy = \"filament.temporal.timed/v1\";\nmodel M", 1)
                + "\ntime invariant ClockLimit when { self.done } { self.x <= 2 s }\n\
                   temporal Hold using timing_policy over (c: M::Machine) clock \"model-time\" on origin { eventually[2 s,2 s] holds(c.done) }"
        },
        json!({"policy":["Hold"]}),
    );
    let outcome = &document["synthesis"];
    assert_eq!(exit, 10, "{document}");
    assert_eq!(outcome["status"], "infeasible", "{document}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{document}");
    assert!(outcome["plan"].is_null(), "{document}");
}

/// Every stochastic outcome advances the original policy after preparation;
/// native replay and the independent closure checker keep that same rule.
#[test]
#[trace(
    "FR-1012-AC-5",
    "FSpec-FR-803-AC-5",
    "FSpec-FR-809-AC-1",
    "FSpec-FR-809-AC-3"
)]
fn probabilistic_plan_policies_keep_native_replay_and_independent_certificates() {
    for (formula, status) in [
        ("eventually[1,1] holds(d.done)", "optimal"),
        ("eventually[1,1] holds(not d.done)", "infeasible"),
    ] {
        let (_, value) = fixture(
            "probabilistic-try",
            &|unit| {
                unit.replacen(
                    "model M",
                    "profile policy = \"filament.temporal.infinite-trace/v1\";\nmodel M",
                    1,
                ) + &format!(
                    "\ntemporal FirstOutcome using policy over (d: M::Device) clock \"model-steps\" on origin {{ {formula} }}\n"
                )
            },
            json!({"policy":["FirstOutcome"]}),
        );
        let outcome = &value["synthesis"];
        assert_eq!(outcome["status"], status, "{value}");
        assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
        if status == "optimal" {
            assert_eq!(operations(outcome), ["retry"], "{value}");
        } else {
            assert!(outcome["plan"].is_null(), "{value}");
        }
    }
}

/// FR-1013-AC-2, FSpec FR-806-AC-3/AC-4 and FR-823-AC-4: admission refuses a
/// value-type declaration carrying the plan member `initial`, an unknown
/// declaration, an unknown policy, a policy over another declaration and an
/// inadmissible initial snapshot, each at its `/synthesis` pointer.
#[test]
#[trace("TC-2863", "FR-1013-AC-2")]
#[trace("FSpec-TC-1956", "FSpec-FR-806-AC-3")]
#[trace("FSpec-TC-2038", "FSpec-FR-823-AC-4")]
#[trace("FSpec-TC-1956", "FSpec-FR-806-AC-4")]
fn plan_requests_refuse_at_admission() {
    let unit = format!(
        "{}type Digit = Int[0, 9];\n\
         synthesis Pick using v grammar Digit domain Digit satisfies {{ Pick = 7 }};\n\
         temporal OtherPolicy using p over (o: Other::Widget) clock \"model-steps\" \
         on origin {{ always holds(true) }}\n",
        plan_unit("Int[0, 3]", "", "Reach.length >= 1").replacen(
            PLAN_HEADER,
            &PLAN_HEADER.replace(
                "model Config",
                "profile p = \"filament.temporal.infinite-trace/v1\";\nmodel Other = \"acme/orders\";\nmodel Config"
            ),
            1
        ),
    );
    let admitted = tempfile::tempdir().unwrap();
    spine::write(admitted.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(admitted.path(), "spine-initial.json");
    std::fs::write(admitted.path().join("unit.native"), &unit).unwrap();
    // A genuine existing model policy in another selected model exercises
    // wrong binding; an unknown name separately exercises missing-name.
    std::fs::write(
        admitted.path().join("other-plan-model.semantic-ir.json"),
        crate::support::spine_model::DOCUMENT,
    )
    .unwrap();
    for (synthesis, cause, pointer) in [
        (
            json!({"declaration": "Pick"}),
            "unknown-member",
            "/synthesis/initial",
        ),
        (
            json!({"declaration": "Nope"}),
            "missing-name",
            "/synthesis/declaration",
        ),
        (
            json!({"policy": ["Nowhere"]}),
            "missing-name",
            "/synthesis/policy/0",
        ),
        (
            json!({"policy": ["OtherPolicy"]}),
            "type-mismatch",
            "/synthesis/policy/0",
        ),
    ] {
        let mut member = json!({"declaration":"Reach", "initial":"spine-initial.json"});
        for (key, value) in synthesis.as_object().unwrap() {
            member[key] = value.clone();
        }
        let (exit, value) = write_request(
            admitted.path(),
            &json!({"format":"native-run/1", "request":{
                "models":[
                    {"format":"semantic-ir/2.0.0", "source":source("spine-model.semantic-ir.json")},
                    {"format":"semantic-ir/2.0.0", "source":source("other-plan-model.semantic-ir.json")}
                ], "program":{"source":source("unit.native")}, "synthesis":member
            }}),
        );
        assert_eq!(exit, 20, "{value}");
        names(&value, cause);
        names(&value, pointer);
        assert!(value["synthesis"].get("status").is_none(), "{value}");
    }
    let directory = tempfile::tempdir().unwrap();
    // FSpec FR-806-AC-4: the healthy snapshot holds `root` and `child`, two
    // objects, which the population bound of one object refuses.
    spine::write(directory.path(), Case::Healthy).unwrap();
    std::fs::write(
        directory.path().join("unit.native"),
        plan_unit("Int[0, 3]", "", "Reach.length >= 1")
            + "bound HistoryBound on Config::config_history [1]\n",
    )
    .unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let (exit, value) = write_request(
        directory.path(),
        &json!({"format": "native-run/1", "request": {
            "models": [{"format": "semantic-ir/2.0.0", "source": source("spine-model.semantic-ir.json")}],
            "program": {"source": source("unit.native")},
            "synthesis": {"declaration": "Reach", "initial": "spine-initial.json"}}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "cardinality_out_of_bound", "{value}");
    assert_eq!(value["cause"], "above-maximum", "{value}");
    names(&value, "/request/synthesis/initial");
    names(&value, "spine-initial.json");
    assert!(value["synthesis"].get("status").is_none(), "{value}");
}

/// FR-1014-AC-2: each planning example holds only its host envelope, whose
/// `synthesis` member equals FSpec's published `plan.json`.
#[test]
#[trace("TC-2864", "FR-1014-AC-2")]
fn planning_examples_hold_only_their_envelope() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/planning");
    for case in [
        "o1-rollout",
        "o2-battery-dispatch",
        "o3-production-schedule",
        "o4-staffing",
        "o5-robot-routing",
        "o6-autoscaling",
    ] {
        let directory = root.join(case);
        let entries: Vec<_> = std::fs::read_dir(&directory)
            .unwrap_or_else(|error| panic!("{}: {error}", directory.display()))
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        assert_eq!(entries, ["request.json"], "{case}");
        let request: Value =
            serde_json::from_slice(&std::fs::read(directory.join("request.json")).unwrap())
                .unwrap();
        for (file, reference) in [
            (
                "model.semantic-ir.json",
                request["request"]["models"][0]["source"]["file"]
                    .as_str()
                    .expect("the model source names its published file"),
            ),
            (
                "unit.native",
                request["request"]["program"]["source"]["file"]
                    .as_str()
                    .expect("the program source names its published file"),
            ),
            (
                "snapshot.json",
                request["request"]["synthesis"]["initial"]
                    .as_str()
                    .expect("the initial state names its published file"),
            ),
        ] {
            assert_eq!(reference, file, "{case}: request references {file}");
            filament_specification::published_file(&format!("{PLANNING_FIXTURES}{case}/{file}"))
                .unwrap_or_else(|| panic!("FSpec publishes {case}/{file}"));
        }
        let published =
            filament_specification::published_file(&format!("{PLANNING_FIXTURES}{case}/plan.json"))
                .unwrap_or_else(|| panic!("FSpec publishes {case}/plan.json"));
        let plan: Value = serde_json::from_slice(published).unwrap();
        assert_eq!(request["request"]["synthesis"], plan, "{case}");
    }
}

// ---- QSL-2247: refinement transfer through a native run -------------------

/// The clauses to transfer, the contracts of the third counter model and the
/// identity refinement `ThirdRefinesSpec`, which maps the one concrete
/// operation to the one abstract operation and so is step-for-step.
const TRANSFER_DECLARATIONS: &str =
    "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
     pre ThirdCanInc using v on Third::Counter::inc { self.value < 2 }\n\
     post ThirdInc using v on Third::Counter::inc \
     { pre(self.value) < 2 and self.value = pre(self.value) + 1 }\n\
     temporal PrevSafe using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always (holds(c.value = 1) implies once[1,1] holds(c.value = 0)) }\n\
     temporal PrevStutter using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always (holds(c.value = 2) implies once[1,1] holds(c.value = 1)) }\n\
     temporal PastTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always (holds(c.value = 2) implies once holds(c.value = 1)) }\n\
     temporal SoonTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always (holds(c.value = 1) implies eventually[0,2] holds(c.value = 2)) }\n\
     temporal EventuallyTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { fair weak each Spec::Counter::inc; \
     always eventually holds(c.value = 2) }\n\
     temporal StuckTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always eventually holds(c.value = 2) }\n\
     temporal PendingTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always (holds(c.value = 1) implies eventually holds(c.value = 2)) }\n\
     temporal AtMostTwo using inf over (c: Spec::Counter) clock \"model-steps\" \
     on origin { always holds(c.value <= 2) }\n\
     temporal PrevSafeEach using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) { holds(c.value = 1) implies once[1,1] holds(c.value = 0) }\n\
     temporal SoonTwoEach using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) { holds(c.value = 1) implies eventually[0,2] holds(c.value = 2) }\n\
     temporal PrevSafeWhen using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) when (c.value >= 1) \
     { holds(c.value = 1) implies once[1,1] holds(c.value = 0) }\n\
     temporal PrevJumpEach using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) { holds(c.value = 2) implies once[1,1] holds(c.value = 0) }\n\
     temporal PrevStutterEach using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) { holds(c.value = 2) implies once[1,1] holds(c.value = 1) }\n\
     temporal OlderDebtEach using inf over (c: Spec::Counter) clock \"model-steps\" \
     on each (q: Spec::Counter) { holds(c.value <= 1) implies eventually[0,1] holds(c.value = 2) }\n\
     temporal BoundedTwo using ev over (c: Spec::Counter) clock \"model-steps\" \
     on origin { eventually[0,2] holds(c.value = 2) }\n\
     temporal OverThird using inf over (c: Third::Counter) clock \"model-steps\" \
     on origin { always holds(c.value <= 2) }\n\
     refinement ThirdAnyRefinesSpec using inf abstract Spec concrete Third {\n\
       population Spec::counters from Third::counters;\n\
       object Spec::Counter from Third::Counter { value = self.value; }\n\
       step Third::Counter::inc -> any;\n\
     }\n\
     refinement ThirdRefinesSpec using inf abstract Spec concrete Third {\n\
       population Spec::counters from Third::counters;\n\
       object Spec::Counter from Third::Counter { value = self.value; }\n\
       step Third::Counter::inc -> Spec::Counter::inc(self);\n\
     }\n";

/// An initialization snapshot of the one counter `c` of `package`.
fn counter_snapshot(package: &str, fields: Value) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": format!("{package}/start")},
        "observation": "current", "model": {"identity": package},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": format!("ix://{package}/counters"), "complete": true,
            "objects": [{"key": "c", "type": format!("ix://{package}/Counter"), "fields": fields}]}],
    })
}

/// An initialization snapshot with its own provisioned identity.
fn counter_snapshot_with_identity(package: &str, identity: &str, fields: Value) -> Value {
    let mut snapshot = counter_snapshot(package, fields);
    snapshot["identity"]["identity"] = json!(identity);
    snapshot
}

/// A `refinement_transfer` member over `refinement` between `abstract` and
/// `concrete` for `clauses`, with the fixture's initial snapshots.
fn transfer_member(
    refinement: &str,
    (abstract_model, concrete): (&str, &str),
    clauses: &[&str],
) -> Value {
    let initial = |model: &str| match model {
        "Spec" => "spec-0",
        "Impl" => "cas-0",
        _ => "third-0",
    };
    json!({
        "refinement": refinement,
        "abstract": {"model": abstract_model, "initial": [initial(abstract_model)]},
        "concrete": {"model": concrete, "initial": [initial(concrete)]},
        "clauses": clauses,
        "observations": {"spec-0": "spec-0.json", "cas-0": "cas-0.json", "third-0": "third-0.json"},
    })
}

/// `BoundedTwo`'s declaration inside [`TRANSFER_DECLARATIONS`]: a configured
/// (event-position) clause, which the package emitter refuses without a clock
/// selection, so the closure transfer unit, whose refuted premise needs its own
/// emitted graph for held node ids, leaves it out.
const BOUNDED_TWO: &str =
    "temporal BoundedTwo using ev over (c: Spec::Counter) clock \"model-steps\" \
     on origin { eventually[0,2] holds(c.value = 2) }\n";

/// The refinement unit's declarations: every original caller's is
/// [`TRANSFER_DECLARATIONS`] and `CasRefinesCounter` unchanged; the closure
/// transfer cases and their emission test use the same declarations without
/// the unused configured clause `BoundedTwo`.
fn transfer_declarations(closure_unit: bool) -> String {
    let clauses = if closure_unit {
        assert!(
            TRANSFER_DECLARATIONS.contains(BOUNDED_TWO),
            "the clause to omit is declared"
        );
        TRANSFER_DECLARATIONS.replacen(BOUNDED_TWO, "", 1)
    } else {
        TRANSFER_DECLARATIONS.to_owned()
    };
    format!(
        "{clauses}{}",
        crate::support::refinement_cas::cas_refines_counter()
    )
}

/// Writes ADR-020 §8's counter models, a unit with `CasRefinesCounter` and
/// [`TRANSFER_DECLARATIONS`], the initial snapshots and a `native-run/1`
/// request carrying `members` (with the `Spec` model's entry dropped when
/// `supply_spec` is false), runs it and returns its exit code and document.
fn transfer_run(members: &[(&str, Value)], supply_spec: bool) -> (u8, Value) {
    transfer_run_over(members, supply_spec, false)
}

/// [`transfer_run`] over the emittable unit, without the configured clause
/// `BoundedTwo`, when `closure_unit`: the unit for native outcomes that need
/// held node ids.
fn transfer_run_over(
    members: &[(&str, Value)],
    supply_spec: bool,
    closure_unit: bool,
) -> (u8, Value) {
    let limits = std::collections::BTreeMap::from([(
        fsl_foundation::Setting::I2WorkUnits,
        fsl_bench::package::read_limits().work,
    )]);
    transfer_run_declaring(
        members,
        supply_spec,
        &transfer_declarations(closure_unit),
        &fsl_command::command::RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
    )
}

/// [`transfer_run_over`] over a unit with `declarations`, run with the
/// caller's `overrides`.
fn transfer_run_declaring(
    members: &[(&str, Value)],
    supply_spec: bool,
    declarations: &str,
    overrides: &fsl_command::command::RequestOverrides<'_>,
) -> (u8, Value) {
    use crate::support::refinement_cas::{self, Variant};
    let directory = tempfile::tempdir().unwrap();
    let unit = refinement_cas::unit_text(
        &refinement_cas::packages(Variant::CAS),
        declarations,
        Variant::CAS,
    );
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let identities = [
        refinement_cas::SPEC,
        refinement_cas::CAS,
        refinement_cas::THIRD,
    ];
    let mut models = Vec::new();
    for (index, document) in refinement_cas::documents(Variant::CAS).iter().enumerate() {
        let file = format!("model-{index}.json");
        std::fs::write(directory.path().join(&file), document).unwrap();
        if index > 0 || supply_spec {
            models.push(
                json!({"format": "semantic-ir/2.0.0", "source": {"file": file,
                "authority": "agent-ix", "identity": identities[index],
                "document": format!("Model{index}"), "formal_revision": 1}}),
            );
        }
    }
    let zero = json!({"integer": "0"});
    let snapshots = [
        (
            "spec-0.json",
            counter_snapshot(refinement_cas::SPEC, json!({"value": zero})),
        ),
        (
            "spec-1.json",
            counter_snapshot_with_identity(
                refinement_cas::SPEC,
                "example/counter-spec/value-one",
                json!({"value": {"integer": "1"}}),
            ),
        ),
        (
            "third-0.json",
            counter_snapshot(refinement_cas::THIRD, json!({"value": zero})),
        ),
        (
            "cas-0.json",
            counter_snapshot(
                refinement_cas::CAS,
                json!({"value": zero, "tmpA": zero, "busyA": {"boolean": false},
                    "tmpB": zero, "busyB": {"boolean": false}}),
            ),
        ),
    ];
    for (file, snapshot) in snapshots {
        std::fs::write(directory.path().join(file), snapshot.to_string()).unwrap();
    }
    let mut request = json!({"models": models, "program": {"source": source("unit.native")}});
    for (name, member) in members {
        request[*name] = member.clone();
    }
    let path = directory.path().join("request.json");
    let request = json!({"format": "native-run/1", "request": request});
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides: *overrides,
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// The held-id precondition of a refuted transfer premise: the exact closure
/// unit the two closure transfer cases write (`transfer_declarations(true)`,
/// `CasRefinesCounter` and the three counter models) is emitted at the analyze run's emit limit and read
/// back through the strict reader, as `analyze` does before it holds a result's
/// node ids. A refusal fails the test with its typed cause, not `NotEmitted`.
#[test]
#[trace("TC-2920", "FR-1030-AC-6")]
fn the_transfer_unit_emits_and_strict_reads_its_package() {
    use crate::support::refinement_cas::{self, Variant};
    let packages = refinement_cas::packages(Variant::CAS);
    let declarations = transfer_declarations(true);
    let unit = refinement_cas::unit_text(&packages, &declarations, Variant::CAS);
    let checked = crate::support::front_end::checked(
        fsl_foundation::SourceIdentity::new("agent-ix", "unit.native"),
        "unit.native",
        unit.as_bytes(),
        &packages,
        &fsl_replay::spine::DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("the transfer unit checks: {refusal}"));
    let package = checked.package();
    let emit = fsl_package::EmitLimits::new(fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT);
    let emitted = fsl_package::original_source_operation(package)
        .and_then(|mut operation| operation.emit(&fsl_package::EmitRequest::new(emit)));
    if let Err(refusal) = emitted {
        panic!("the transfer unit's package is not emitted: {refusal:?}");
    }
    let identity = fsl_semantics::library::LibraryName::new(package.checked().package_name())
        .expect("the package is named");
    let read = fsl_package::read_evaluation_package(
        package,
        identity,
        &packages,
        fsl_package::V2ReadLimits::bounded(fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT),
        emit,
    );
    if let Err(refusal) = &read {
        panic!("the strict reader refuses the transfer unit's package: {refusal:?}");
    }
}

/// The transfer result of `clause` in a `refinement_transfer` outcome.
#[test]
#[trace(
    "FR-1030-AC-3",
    "FR-1030-AC-11",
    "FR-1030-AC-13",
    "FR-620-AC-10",
    "FSpec-FR-820-AC-3",
    "FSpec-FR-820-AC-4"
)]
fn checked_transfer_binds_a_mixed_package_claim_to_its_original_subject_and_admission() {
    use crate::support::refinement_cas::{self, Variant};
    use fsl_analyze::analyze::document::*;
    use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, Engines, SourceProvision};
    use fsl_analyze::transfer_adapter::{admit_transfer_subjects, TransferSubjectsInput};
    use fsl_replay::planner::{
        read_premise_item, settle_transfer, Budget, TransferClauseSelection, TransferPremise,
    };
    let packages = refinement_cas::packages(Variant::CAS);
    let unit = refinement_cas::unit_text(&packages, &transfer_declarations(true), Variant::CAS);
    let checked = crate::support::front_end::checked(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:w21:unit.native"),
        "unit.native",
        unit.as_bytes(),
        &packages,
        &fsl_replay::spine::DependencyInput::default(),
    )
    .unwrap_or_else(|error| panic!("the mixed fixture checks: {error}"));
    let observations = std::collections::BTreeMap::from([
        ("spec".to_owned(), "spec.json".to_owned()),
        ("third".to_owned(), "third.json".to_owned()),
        ("third-copy".to_owned(), "third-copy.json".to_owned()),
        (
            "third-incomplete".to_owned(),
            "third-incomplete.json".to_owned(),
        ),
    ]);
    let mut bytes = std::collections::BTreeMap::from([
        (
            "spec.json".to_owned(),
            serde_json::to_vec(&counter_snapshot(
                refinement_cas::SPEC,
                json!({"value": {"integer": "0"}}),
            ))
            .unwrap(),
        ),
        (
            "third.json".to_owned(),
            serde_json::to_vec(&counter_snapshot(
                refinement_cas::THIRD,
                json!({"value": {"integer": "0"}}),
            ))
            .unwrap(),
        ),
    ]);
    let copy = counter_snapshot_with_identity(
        refinement_cas::THIRD,
        "third-copy",
        json!({"value": {"integer": "0"}}),
    );
    bytes.insert(
        "third-copy.json".to_owned(),
        serde_json::to_vec(&copy).unwrap(),
    );
    let mut incomplete = counter_snapshot_with_identity(
        refinement_cas::THIRD,
        "third-incomplete",
        json!({"value": {"integer": "0"}}),
    );
    for population in incomplete["populations"].as_array_mut().unwrap() {
        population["complete"] = json!(false);
    }
    bytes.insert(
        "third-incomplete.json".to_owned(),
        serde_json::to_vec(&incomplete).unwrap(),
    );
    let subjects = admit_transfer_subjects(TransferSubjectsInput::new(
        &observations,
        &bytes,
        &["spec".to_owned()],
        &["third".to_owned()],
    ))
    .unwrap_or_else(|_| panic!("the actual transfer subjects admit"));
    let package = checked.package();
    let graph = package.checker_record();
    let (refinement, facts) = graph
        .refinements_with_facts()
        .find(|(refinement, _)| refinement.name() == "ThirdRefinesSpec")
        .unwrap();
    let concrete = subjects.concrete_subject();
    let abstract_subject = subjects.abstract_subject();
    assert!(!concrete.universes.is_empty() && !abstract_subject.universes.is_empty());
    let concrete_binding = concrete
        .binding_with_source_packages(&packages, subjects.documents(), graph.source_packages())
        .unwrap();
    let abstract_binding = abstract_subject
        .binding_with_source_packages(&packages, subjects.documents(), graph.source_packages())
        .unwrap();
    assert!(!concrete_binding.universes.is_empty() && !abstract_binding.universes.is_empty());
    let selections = [ItemSelection {
        claim: Some("ThirdRefinesSpec".to_owned()),
        kind: Some("refinement".to_owned()),
        temporal: Some(TemporalSelection {
            item_kind: Some(ItemKindSelection::Refinement),
            subject: Some(concrete.clone()),
            abstract_subject: Some(AbstractSubjectSelection {
                identity: facts.abstract_model_selection().identity.clone(),
                initial_states: abstract_subject.initial_states.clone(),
                protocol: None,
            }),
            ..Default::default()
        }),
        ..Default::default()
    }];
    let claim_selection = [ItemSelection {
        claim: Some("PrevSafeEach".to_owned()),
        kind: Some("temporal-satisfaction".to_owned()),
        temporal: Some(TemporalSelection {
            subject: Some(abstract_subject.clone()),
            ..Default::default()
        }),
        ..Default::default()
    }];
    let engines = Engines::fsl().expect("linked manifests");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry.register(descriptor.clone()).unwrap();
    }
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.read = fsl_bench::package::read_limits();
    limits.subject.emit = limits.subject.emit.with_read(limits.read);
    let subject_limits = limits.subject;
    let admitted_subjects = fsl_replay::planner::admit_transfer_subjects(
        package,
        refinement.identity().unwrap(),
        [&concrete_binding, &abstract_binding],
        subject_limits,
    )
    .unwrap();
    let units = [checked.source().reference().clone()];
    let resolved = resolve_items(
        package,
        concrete,
        Some(&selections),
        &registry,
        &units,
        &concrete_binding,
        &limits,
    );
    let resolved_claim = resolve_items(
        package,
        abstract_subject,
        Some(&claim_selection),
        &registry,
        &units,
        &abstract_binding,
        &limits,
    );
    let key = |item: &ResolvedItem, subject: &SubjectSelection| {
        let ResolvedItem::Claim(claim) = item else {
            panic!("the fixture resolves a claim")
        };
        read_premise_item(&claim.item.request_item_wire(subject).unwrap())
            .unwrap()
            .key
    };
    let refinement_key = key(&resolved[0], concrete);
    let claim_key = key(&resolved_claim[0], abstract_subject);
    let mut provision = SourceProvision::default();
    provision.insert(checked.source().reference(), unit.as_bytes().to_vec());
    let native = settle_run(
        AnalyzeRun {
            package,
            binding: concrete_binding.clone(),
            provision,
            items: resolved,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    let read_limits = fsl_bench::package::read_limits();
    let emit = fsl_package::EmitLimits::new(fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT);
    let read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        &packages,
        read_limits,
        emit,
    )
    .unwrap();
    let mut budget = read_limits.native_join_budget();
    let supply = fsl_package::source_supply(&read, &mut budget).unwrap();
    let bare = supply.bare(&read, &mut budget).unwrap();
    let equality = supply.equality_bytes(&read).unwrap();
    let admitted = settle_package_run(
        PackageRun {
            package: &bare,
            package_bytes: read.canonical_bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: supply.dependencies(),
                identities: supply.identity_bytes(),
                equality: Some(&equality),
                definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            },
            subject: abstract_subject.clone(),
            binding: abstract_binding.clone(),
            items: Some(&claim_selection),
            engines: &engines,
            limits,
            budget,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
        },
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        native.records[0].value().certification(),
        Some(fsl_replay::Certification::Certified),
        "{:?}",
        native.items
    );
    assert_eq!(
        admitted.records[0].value().certification(),
        Some(fsl_replay::Certification::Certified),
        "{:?}",
        admitted.items
    );
    let premises = [
        (&refinement_key, &native.records[0]),
        (&claim_key, &admitted.records[0]),
    ];
    let settle = |package,
                  premises: [(&fsl_replay::planner::ItemKey, &fsl_replay::TerminalRecord); 2],
                  read| {
        settle_transfer(
            package,
            TransferClauseSelection {
                refinement: refinement.identity().unwrap(),
                clause: &claim_key.claim,
            },
            premises.map(|(key, record)| TransferPremise::native(key, record)),
            &admitted_subjects,
            Budget::default(),
            Default::default(),
            read,
        )
    };
    let genuine = settle(package, premises, Some(&read)).unwrap();
    assert_eq!(genuine.wire["certification"], "certified");
    for checks in [0, 1] {
        let mut owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: 1024,
                output_bytes: 65_536,
            },
        );
        let (shared, _) = fsl_replay::TerminalRecord::proved(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("shared"),
            checks,
        )
        .try_share_value(&mut owner)
        .unwrap();
        let capped = shared.cap_certification_from_bytes();
        assert!(matches!(
            capped.value(),
            fsl_replay::TerminalValue::ProofView(_)
        ));
        for slot in [0, 1] {
            let inputs = if slot == 0 {
                [
                    TransferPremise::native(&refinement_key, &capped),
                    TransferPremise::native(&claim_key, &admitted.records[0]),
                ]
            } else {
                [
                    TransferPremise::native(&refinement_key, &native.records[0]),
                    TransferPremise::native(&claim_key, &capped),
                ]
            };
            let result = settle_transfer(
                package,
                TransferClauseSelection {
                    refinement: refinement.identity().unwrap(),
                    clause: &claim_key.claim,
                },
                inputs,
                &admitted_subjects,
                Budget::default(),
                fsl_replay::CertificationPolicy::AdmitAny,
                Some(&read),
            );
            if checks == 1 {
                assert!(matches!(
                    result,
                    Err(fsl_replay::planner::TransferSettlementRefusal::Binding(
                        "checked premise custody"
                    ))
                ));
            } else {
                let result = result.unwrap();
                assert_eq!(result.wire["value"], "inconclusive");
                assert_eq!(result.wire["cause"]["type"], "premise-unproved");
                assert_eq!(result.wire["cause"]["premise"], slot);
                assert_eq!(result.wire["cause"]["result"], "inconclusive");
            }
        }
    }
    // All four origin combinations use the same selected-subject admission.
    let supplied_refinement = fsl_replay::planner::read_supplied_transfer_premise(
        &transfer_premise(&refinement_key.to_wire().unwrap(), "proved"),
    )
    .unwrap();
    let supplied_claim = fsl_replay::planner::read_supplied_transfer_premise(&transfer_premise(
        &claim_key.to_wire().unwrap(),
        "proved",
    ))
    .unwrap();
    for native_refinement in [true, false] {
        for native_claim in [true, false] {
            let refinement_input = if native_refinement {
                TransferPremise::native(&refinement_key, &native.records[0])
            } else {
                supplied_refinement.as_premise()
            };
            let claim_input = if native_claim {
                TransferPremise::native(&claim_key, &admitted.records[0])
            } else {
                supplied_claim.as_premise()
            };
            let result = settle_transfer(
                package,
                TransferClauseSelection {
                    refinement: refinement.identity().unwrap(),
                    clause: &claim_key.claim,
                },
                [refinement_input, claim_input],
                &admitted_subjects,
                Budget::default(),
                fsl_replay::CertificationPolicy::AdmitAny,
                Some(&read),
            )
            .unwrap();
            assert_eq!(
                result.wire["value"], "proved",
                "origins {native_refinement}/{native_claim}"
            );
            assert_eq!(
                result.wire["certification"],
                if native_refinement && native_claim {
                    "certified"
                } else {
                    "uncertified"
                }
            );
            for slot in [0, 1] {
                let mut wrong_concrete = concrete_binding.clone();
                let mut wrong_abstract = abstract_binding.clone();
                let original = if slot == 0 {
                    &refinement_key
                } else {
                    &claim_key
                };
                let mut key = original.clone();
                let mut subject: Value =
                    serde_json::from_str(&key.temporal.as_ref().unwrap().subject).unwrap();
                let (side, wrong) = if slot == 0 {
                    wrong_concrete.initial = abstract_binding.initial.clone();
                    ("concrete", &wrong_concrete)
                } else {
                    wrong_abstract.initial = concrete_binding.initial.clone();
                    ("abstract", &wrong_abstract)
                };
                subject["initial_states"] = json!(wrong.initial.iter().map(|document|
                    json!({"authority":document.authority,"identity":document.identity})).collect::<Vec<_>>());
                key.temporal.as_mut().unwrap().subject = subject.to_string();
                let supplied = fsl_replay::planner::read_supplied_transfer_premise(
                    &transfer_premise(&key.to_wire().unwrap(), "proved"),
                )
                .unwrap();
                let mutated = match (slot, native_refinement, native_claim) {
                    (0, true, _) => TransferPremise::native(&key, &native.records[0]),
                    (1, _, true) => TransferPremise::native(&key, &admitted.records[0]),
                    _ => supplied.as_premise(),
                };
                let inputs = if slot == 0 {
                    [mutated, claim_input]
                } else {
                    [refinement_input, mutated]
                };
                let result = fsl_replay::planner::admit_transfer_subjects(
                    package,
                    refinement.identity().unwrap(),
                    [&wrong_concrete, &wrong_abstract],
                    subject_limits,
                )
                .and_then(|selection| {
                    settle_transfer(
                        package,
                        TransferClauseSelection {
                            refinement: refinement.identity().unwrap(),
                            clause: &claim_key.claim,
                        },
                        inputs,
                        &selection,
                        Budget::default(),
                        fsl_replay::CertificationPolicy::AdmitAny,
                        Some(&read),
                    )
                });
                assert!(matches!(result, Err(fsl_replay::planner::TransferSettlementRefusal::Model {
                    side: actual, index: 0, source: fsl_semantics::model::observation::AdmissionFailure::Refused(_),
                }) if actual == side),
                    "coordinated wrong-model selection, origins {native_refinement}/{native_claim}, slot {slot}");
                let mut wrong_concrete = concrete_binding.clone();
                let mut wrong_abstract = abstract_binding.clone();
                let wrong = if slot == 0 {
                    &mut wrong_concrete
                } else {
                    &mut wrong_abstract
                };
                wrong
                    .universe_selectors
                    .push(fsl_semantics::model::observation::DocumentRef {
                        authority: "test".to_owned(),
                        identity: "third-incomplete".to_owned(),
                    });
                assert_eq!(
                    fsl_replay::bind_universes(
                        wrong.universe_selectors.iter().cloned(),
                        fsl_replay::SubjectDocuments::from_provision(wrong.snapshots),
                        graph.source_packages()
                    )
                    .unwrap(),
                    wrong.universes
                );
                let mut key = original.clone();
                let mut subject: Value =
                    serde_json::from_str(&key.temporal.as_ref().unwrap().subject).unwrap();
                subject["universes"] = json!(wrong.universe_selectors.iter().map(|document|
                    json!({"authority":document.authority,"identity":document.identity})).collect::<Vec<_>>());
                key.temporal.as_mut().unwrap().subject = subject.to_string();
                let supplied = fsl_replay::planner::read_supplied_transfer_premise(
                    &transfer_premise(&key.to_wire().unwrap(), "proved"),
                )
                .unwrap();
                let mutated = match (slot, native_refinement, native_claim) {
                    (0, true, _) => TransferPremise::native(&key, &native.records[0]),
                    (1, _, true) => TransferPremise::native(&key, &admitted.records[0]),
                    _ => supplied.as_premise(),
                };
                let inputs = if slot == 0 {
                    [mutated, claim_input]
                } else {
                    [refinement_input, mutated]
                };
                let result = fsl_replay::planner::admit_transfer_subjects(
                    package,
                    refinement.identity().unwrap(),
                    [&wrong_concrete, &wrong_abstract],
                    subject_limits,
                )
                .and_then(|selection| {
                    settle_transfer(
                        package,
                        TransferClauseSelection {
                            refinement: refinement.identity().unwrap(),
                            clause: &claim_key.claim,
                        },
                        inputs,
                        &selection,
                        Budget::default(),
                        fsl_replay::CertificationPolicy::AdmitAny,
                        Some(&read),
                    )
                });
                assert!(matches!(result, Err(fsl_replay::planner::TransferSettlementRefusal::SelectedUniverse {
                    source: fsl_replay::UniverseSelectionRefusal::Incomplete { .. }, .. })),
                    "coordinated incomplete selector, origins {native_refinement}/{native_claim}, slot {slot}");
            }
            for slot in [0, 1] {
                for member in ["initial_states", "universes"] {
                    for replacement in [json!([]), json!([{"authority":"test","identity":"wrong"}])]
                    {
                        let original = if slot == 0 {
                            &refinement_key
                        } else {
                            &claim_key
                        };
                        let mut changed = original.clone();
                        let mut subject: Value =
                            serde_json::from_str(&changed.temporal.as_ref().unwrap().subject)
                                .unwrap();
                        subject[member] = replacement;
                        changed.temporal.as_mut().unwrap().subject = subject.to_string();
                        let supplied = fsl_replay::planner::read_supplied_transfer_premise(
                            &transfer_premise(&changed.to_wire().unwrap(), "proved"),
                        )
                        .unwrap();
                        let mutated = match (slot, native_refinement, native_claim) {
                            (0, true, _) => TransferPremise::native(&changed, &native.records[0]),
                            (1, _, true) => TransferPremise::native(&changed, &admitted.records[0]),
                            _ => supplied.as_premise(),
                        };
                        let inputs = if slot == 0 {
                            [mutated, claim_input]
                        } else {
                            [refinement_input, mutated]
                        };
                        assert!(
                            matches!(
                                settle_transfer(
                                    package,
                                    TransferClauseSelection {
                                        refinement: refinement.identity().unwrap(),
                                        clause: &claim_key.claim,
                                    },
                                    inputs,
                                    &admitted_subjects,
                                    Budget::default(),
                                    fsl_replay::CertificationPolicy::AdmitAny,
                                    Some(&read)
                                ),
                                Err(fsl_replay::planner::TransferSettlementRefusal::Binding(
                                    "original subject selection"
                                ))
                            ),
                            "origins {native_refinement}/{native_claim}, slot {slot}, {member}"
                        );
                    }
                }
            }
        }
    }
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let mut provision = SourceProvision::default();
    provision.insert(checked.source().reference(), unit.as_bytes().to_vec());
    let cancelled = settle_run(
        AnalyzeRun {
            package,
            binding: abstract_binding.clone(),
            provision,
            items: resolved_claim,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &crate::negotiation::Fr290,
        &cancel,
    )
    .unwrap();
    assert!(matches!(
        cancelled.records[0].value(),
        fsl_replay::TerminalValue::Incomplete(_)
    ));
    assert!(
        cancelled.records[0].transfer_context().is_none(),
        "exercise the genuine pre-engine early exit"
    );
    let index = fsl_foundation::RequestIndex::new(0);
    let backend = fsl_foundation::BackendId::new("nonproof");
    for (label, record) in [
        ("incomplete", cancelled.records.into_iter().next().unwrap()),
        (
            "refuted",
            fsl_replay::TerminalRecord::refuted_by_interface_mismatch(index, backend.clone()),
        ),
        (
            "unsupported",
            fsl_replay::TerminalRecord::disposition_unsupported(
                index,
                filament_semantic_value::catalog::CatalogCode::new(
                    "unsupported_fragment",
                    "fixture",
                ),
                Default::default(),
            ),
        ),
        (
            "failed",
            fsl_replay::TerminalRecord::failed(index, backend.clone()),
        ),
        ("tested", fsl_replay::TerminalRecord::tested(index, backend)),
    ] {
        for slot in [0, 1] {
            let inputs = if slot == 0 {
                [
                    TransferPremise::native(&refinement_key, &record),
                    TransferPremise::native(&claim_key, &admitted.records[0]),
                ]
            } else {
                [
                    TransferPremise::native(&refinement_key, &native.records[0]),
                    TransferPremise::native(&claim_key, &record),
                ]
            };
            let result = settle_transfer(
                package,
                TransferClauseSelection {
                    refinement: refinement.identity().unwrap(),
                    clause: &claim_key.claim,
                },
                inputs,
                &admitted_subjects,
                Budget::default(),
                fsl_replay::CertificationPolicy::AdmitAny,
                Some(&read),
            )
            .unwrap();
            assert_eq!(result.wire["value"], "inconclusive");
            assert_eq!(result.wire["cause"]["type"], "premise-unproved");
            assert_eq!(result.wire["cause"]["premise"], slot);
            assert_eq!(result.wire["cause"]["result"], label);
        }
    }
    for replacement in [
        fsl_replay::TerminalRecord::proved_by_provider(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("fixture"),
            fsl_replay::Certification::Trusted,
        ),
        fsl_replay::TerminalRecord::exhaustive(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("fixture"),
        ),
    ] {
        let refused = settle_transfer(
            package,
            TransferClauseSelection {
                refinement: refinement.identity().unwrap(),
                clause: &claim_key.claim,
            },
            [
                TransferPremise::native(&refinement_key, &native.records[0]),
                TransferPremise::native(&claim_key, &replacement),
            ],
            &admitted_subjects,
            Budget::default(),
            fsl_replay::CertificationPolicy::AdmitAny,
            Some(&read),
        );
        assert!(
            matches!(
                refused,
                Err(fsl_replay::planner::TransferSettlementRefusal::Binding(
                    "checked premise custody"
                ))
            ),
            "a context-free native {:?} proof cannot replace the original claim under AdmitAny",
            replacement.value().certification()
        );
    }
    let original_subject: Value =
        serde_json::from_str(&refinement_key.temporal.as_ref().unwrap().subject).unwrap();
    let original_selector = original_subject["universes"][0].clone();
    for (name, selectors) in [
        (
            "duplicate",
            json!([original_selector.clone(), original_selector.clone()]),
        ),
        (
            "equal population replacement",
            json!([{"authority":"test", "identity":"third-copy"}]),
        ),
        (
            "incomplete extra",
            json!([original_selector, {"authority":"test", "identity":"third-incomplete"}]),
        ),
    ] {
        let references = selectors.as_array().unwrap().iter().map(|selector| {
            fsl_semantics::model::observation::DocumentRef {
                authority: selector["authority"].as_str().unwrap().to_owned(),
                identity: selector["identity"].as_str().unwrap().to_owned(),
            }
        });
        assert_eq!(
            fsl_replay::bind_universes(
                references,
                fsl_replay::SubjectDocuments::from_provision(subjects.documents()),
                graph.source_packages()
            )
            .unwrap(),
            native.records[0].transfer_context().unwrap().universes(),
            "{name} preserves the admitted population values and targets selector custody",
        );
        let mut changed = refinement_key.clone();
        let mut subject = original_subject.clone();
        subject["universes"] = selectors;
        changed.temporal.as_mut().unwrap().subject = subject.to_string();
        assert!(
            matches!(
                settle(
                    package,
                    [(&changed, &native.records[0]), premises[1]],
                    Some(&read)
                ),
                Err(fsl_replay::planner::TransferSettlementRefusal::Binding(
                    "original subject selection"
                ))
            ),
            "{name} cannot relabel a genuine Certified record"
        );
    }
    let unrelated_selection = [ItemSelection {
        claim: Some("OverThird".to_owned()),
        kind: Some("temporal-satisfaction".to_owned()),
        temporal: Some(TemporalSelection {
            subject: Some(concrete.clone()),
            ..Default::default()
        }),
        ..Default::default()
    }];
    let unrelated_items = resolve_items(
        package,
        concrete,
        Some(&unrelated_selection),
        &registry,
        &units,
        &concrete_binding,
        &limits,
    );
    let unrelated_key = key(&unrelated_items[0], concrete);
    let mut unrelated_provision = SourceProvision::default();
    unrelated_provision.insert(checked.source().reference(), unit.as_bytes().to_vec());
    let unrelated = settle_run(
        AnalyzeRun {
            package,
            binding: concrete_binding.clone(),
            provision: unrelated_provision,
            items: unrelated_items,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        unrelated.records[0].value().certification(),
        Some(fsl_replay::Certification::Certified),
        "{:?}",
        unrelated.items
    );
    assert!(
        settle_transfer(
            package,
            TransferClauseSelection {
                refinement: refinement.identity().unwrap(),
                clause: &unrelated_key.claim,
            },
            [premises[0], (&unrelated_key, &unrelated.records[0])]
                .map(|(key, record)| TransferPremise::native(key, record)),
            &admitted_subjects,
            Budget::default(),
            Default::default(),
            None
        )
        .is_err(),
        "a genuine proof over the concrete model is not a premise over the declared abstract model"
    );
    let mut changed_documents = subjects.documents().clone();
    changed_documents.insert(
        abstract_subject.initial_states[0].reference(),
        serde_json::to_vec(&counter_snapshot(
            refinement_cas::SPEC,
            json!({"value": {"integer": "2"}}),
        ))
        .unwrap(),
    );
    let changed_binding = abstract_subject
        .binding_with_source_packages(&packages, &changed_documents, graph.source_packages())
        .unwrap();
    let changed_items = resolve_items(
        package,
        abstract_subject,
        Some(&claim_selection),
        &registry,
        &units,
        &changed_binding,
        &limits,
    );
    assert_eq!(
        key(&changed_items[0], abstract_subject),
        claim_key,
        "snapshot content substitution preserves caller document refs"
    );
    let mut changed_provision = SourceProvision::default();
    changed_provision.insert(checked.source().reference(), unit.as_bytes().to_vec());
    let substituted = settle_run(
        AnalyzeRun {
            package,
            binding: changed_binding,
            provision: changed_provision,
            items: changed_items,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        substituted.records[0].value().certification(),
        Some(fsl_replay::Certification::Certified),
        "{:?}",
        substituted.items
    );
    assert!(settle(package, [premises[0], (&claim_key, &substituted.records[0])], None).is_err(),
        "equal document refs cannot bind an abstract claim checked from different initial snapshot contents");
    assert_eq!(
        genuine.wire["transfer"]["subject"],
        serde_json::from_str::<Value>(&refinement_key.temporal.as_ref().unwrap().subject).unwrap()
    );
    assert!(
        settle(package, premises, None).is_err(),
        "a name cannot replace the admission link"
    );
    let other_read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name()).unwrap(),
        &packages,
        read_limits,
        emit,
    )
    .unwrap();
    assert!(
        settle(package, premises, Some(&other_read)).is_err(),
        "equal bytes independently admitted cannot relabel an original record"
    );
    let mut changed = refinement_key.clone();
    changed.component_package = Some("unrelated-component".to_owned());
    assert!(
        settle(
            package,
            [(&changed, &native.records[0]), premises[1]],
            Some(&read)
        )
        .is_err(),
        "a caller component label cannot qualify a genuine ordinary refinement proof"
    );
    let mut changed = claim_key.clone();
    changed.assumptions.push(0);
    assert!(
        settle(
            package,
            [premises[0], (&changed, &admitted.records[0])],
            Some(&read)
        )
        .is_err(),
        "a caller cannot attach peer assumptions to a genuine ordinary claim proof"
    );
    let mut changed = refinement_key.clone();
    changed.extent = match changed.extent {
        fsl_semantics::check::ExtentClass::Bounded => fsl_semantics::check::ExtentClass::Unbounded,
        fsl_semantics::check::ExtentClass::Unbounded => fsl_semantics::check::ExtentClass::Bounded,
    };
    assert!(
        settle(
            package,
            [(&changed, &native.records[0]), premises[1]],
            Some(&read)
        )
        .is_err(),
        "the checked requirement record owns the extent classification"
    );
    let mut changed = refinement_key.clone();
    changed.temporal.as_mut().unwrap().subject = "{".to_owned();
    assert!(
        matches!(settle(package, [(&changed, &native.records[0]), premises[1]], Some(&read)),
        Err(fsl_replay::planner::TransferSettlementRefusal::Subject(source)) if source.is_eof()),
        "the checked entry retains the original malformed-subject parser refusal"
    );
    let mut changed = refinement_key.clone();
    let mut wrong_universes: Value =
        serde_json::from_str(&changed.temporal.as_ref().unwrap().subject).unwrap();
    let abstract_wire: Value =
        serde_json::from_str(&claim_key.temporal.as_ref().unwrap().subject).unwrap();
    wrong_universes["universes"] = abstract_wire["universes"].clone();
    changed.temporal.as_mut().unwrap().subject = wrong_universes.to_string();
    assert!(
        settle(
            package,
            [(&changed, &native.records[0]), premises[1]],
            Some(&read)
        )
        .is_err(),
        "caller-selected universe documents cannot relabel the admitted population set"
    );
    let mut changed = refinement_key.clone();
    changed.temporal.as_mut().unwrap().subject =
        claim_key.temporal.as_ref().unwrap().subject.clone();
    assert!(
        settle(
            package,
            [(&changed, &native.records[0]), premises[1]],
            Some(&read)
        )
        .is_err(),
        "a genuine concrete proof cannot be issued for the abstract subject"
    );
    let edited = crate::support::front_end::checked(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:w21:unit.native"),
        "unit.native",
        unit.as_bytes(),
        &packages,
        &fsl_replay::spine::DependencyInput::default(),
    )
    .unwrap_or_else(|error| panic!("the independently checked same-name fixture checks: {error}"));
    assert!(
        settle(edited.package(), premises, Some(&read)).is_err(),
        "same name and equal structural node identities cannot replace original graph custody"
    );
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1024,
            output_bytes: 65_536,
        },
    );
    let (refinement_record, _) = native
        .records
        .into_iter()
        .next()
        .unwrap()
        .try_share_value(&mut owner)
        .unwrap();
    let (claim_record, _) = admitted
        .records
        .into_iter()
        .next()
        .unwrap()
        .try_share_value(&mut owner)
        .unwrap();
    let refinement_record = refinement_record.cap_certification_from_bytes();
    let claim_record = claim_record.cap_certification_from_bytes();
    let capped = settle_transfer(
        package,
        TransferClauseSelection {
            refinement: refinement.identity().unwrap(),
            clause: &claim_key.claim,
        },
        [
            TransferPremise::native(&refinement_key, &refinement_record),
            TransferPremise::native(&claim_key, &claim_record),
        ],
        &admitted_subjects,
        Budget::default(),
        fsl_replay::CertificationPolicy::AdmitAny,
        Some(&read),
    )
    .unwrap();
    assert_eq!(capped.wire["value"], "proved");
    assert_eq!(capped.wire["certification"], "uncertified");
}

/// The transfer result of `clause` in a `refinement_transfer` outcome.
fn transfer<'a>(value: &'a Value, clause: &str) -> &'a Value {
    value["refinement_transfer"]["transfers"]
        .as_array()
        .and_then(|transfers| transfers.iter().find(|entry| entry["clause"] == clause))
        .map(|entry| &entry["result"])
        .unwrap_or_else(|| panic!("a transfer of {clause}: {value}"))
}

/// A complete FR-492 premise result using the transfer record's slot identity.
fn transfer_premise(identity: &Value, result: &str) -> Value {
    let mut request = identity.clone();
    request["request_index"] = json!(0);
    let mut entry = json!({
        "request_index": 0,
        "backend": "verus",
        "kind": request["kind"],
        "result": result,
    });
    if result == "proved" {
        entry["basis"] = json!({"type": "inductive", "depth": 1});
        entry["certification"] = json!("certified");
    } else if result == "refuted" {
        entry["counterexample"] = json!(0);
    }
    json!({"request": request, "result": entry})
}

/// FR-1030-AC-1/AC-2, FR-1020-AC-1/AC-2, FSpec FR-380-AC-9, FSpec
/// FR-820-AC-1/AC-2: `once[1,1]` and `eventually[0,2]` clauses transfer
/// `proved` through the step-for-step `ThirdRefinesSpec`, and settle
/// `transfer-not-preserving` through `CasRefinesCounter`, whose step map
/// sends concrete operations to `stutter`; a fragment clause still transfers.
#[test]
#[trace("TC-2920", "FR-1030-AC-1")]
#[trace("TC-2870", "FR-1020-AC-1")]
#[trace("FSpec-TC-2000", "FSpec-FR-820-AC-1")]
fn a_step_for_step_refinement_transfers_previous_and_interval_clauses_proved() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "ThirdRefinesSpec",
                ("Spec", "Third"),
                &["PrevSafe", "SoonTwo"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["refinement_transfer"]["refinement"]["step_for_step"]["holds"], true,
        "{value}"
    );
    for clause in ["PrevSafe", "SoonTwo"] {
        let result = transfer(&value, clause);
        assert_eq!(result["value"], "proved", "{value}");
        assert_eq!(result["basis"], "decisive-witness", "{value}");
        assert_eq!(
            result["transfer"]["premises"].as_array().map(Vec::len),
            Some(2),
            "{value}"
        );
    }
}

/// FR-1030-AC-12: the transfer routes of AC-1 and AC-2 write the
/// `native-refinement-transfer-result/1` document, and the strict reader
/// returns the record each wrote, the command error of a refused request,
/// and refuses a transfer `result` that is not a `filament.planner-result/v1`.
#[test]
#[trace("TC-2920", "FR-1030-AC-12", "TC-2921", "FR-1031-AC-2", "FR-267-AC-36")]
fn a_refinement_transfer_result_is_written_and_strictly_read() {
    use crate::support::route_result::{assert_route_refusals, canonical, read_back};
    use fsl_command::command::{read_refinement_transfer_result, RefinementTransferDocument};
    use fsl_replay::spine::{NativeRunLimits, NativeRunReadError};

    // AC-1: step-for-step, exit 0.
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "ThirdRefinesSpec",
                ("Spec", "Third"),
                &["PrevSafe", "SoonTwo"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["format"], "native-refinement-transfer-result/1");
    let document = read_back::<RefinementTransferDocument>(&value, read_refinement_transfer_result);
    let record = &document.refinement_transfer;
    assert_eq!(record.refinement.name, "ThirdRefinesSpec");
    assert!(record.refinement.step_for_step.holds());
    let clauses: Vec<&str> = record.transfers.iter().map(|t| t.clause.as_str()).collect();
    assert_eq!(clauses, ["PrevSafe", "SoonTwo"]);
    assert_route_refusals::<RefinementTransferDocument>(
        &value,
        "native-refinement-transfer-result/1",
        "refinement_transfer",
        read_refinement_transfer_result,
    );
    crate::support::route_result::assert_array_refused::<RefinementTransferDocument>(
        &value,
        &["refinement_transfer", "refinement"],
        &["name", "node", "step_for_step"],
        read_refinement_transfer_result,
    );

    // A `result` that is not a `filament.planner-result/v1` is refused at it.
    let mut other = value.clone();
    other["refinement_transfer"]["transfers"][0]["result"]["format"] =
        json!("filament.planner-result/v2");
    let Err(NativeRunReadError::MalformedMember { member, .. }) =
        read_refinement_transfer_result(&canonical(&other), NativeRunLimits::UNBOUNDED)
    else {
        panic!("a v2 planner result is refused");
    };
    assert_eq!(member, "refinement_transfer.transfers[0].result");

    // AC-2: not step-for-step, exit 22.
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "CasRefinesCounter",
                ("Spec", "Impl"),
                &["PrevSafe", "SoonTwo"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let document = read_back::<RefinementTransferDocument>(&value, read_refinement_transfer_result);
    assert_eq!(
        serde_json::to_value(&document.refinement_transfer.refinement.step_for_step).unwrap(),
        json!({"holds": false, "row": {"operation": "Impl::Counter::beginA", "arm": "stutter"}})
    );

    // FR-1031-AC-2 and FR-267: a refinement naming no declaration refuses at
    // stage `select` with `details` naming the locus, and both readers read it
    // as a command error.
    let (exit, refused) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("NoSuchRefinement", ("Spec", "Impl"), &["PrevSafe"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 20, "{refused}");
    assert_eq!(refused["stage"], "select", "{refused}");
    assert_eq!(refused["code"], "missing_declaration", "{refused}");
    assert_eq!(
        refused["details"],
        json!({"path": "/refinement_transfer/refinement"}),
        "{refused}"
    );
    let bytes = canonical(&refused);
    assert!(
        fsl_replay::spine::read_native_run_result(&bytes).is_ok(),
        "the /2 reader reads {refused}"
    );
    assert!(
        matches!(
            read_refinement_transfer_result(&bytes, NativeRunLimits::UNBOUNDED),
            Ok(fsl_command::command::RouteResult::CommandError(_))
        ),
        "the route reader gives the command-error form of {refused}"
    );
}

/// FR-1030-AC-2, AC-5, FR-1020-AC-2: a step-for-step refinement decides its
/// transfers by the clause's premises, which the core certifies for the TP-3
/// past and interval clauses and the invariant alike, so each transfers
/// `proved`; the terminal-stutter clause is refuted at slot 1; and a
/// refinement whose step map has a `stutter` row names the first
/// position-counting operator.
#[test]
#[trace("TC-2920", "FR-1030-AC-2")]
#[trace("TC-2920", "FR-1030-AC-5")]
#[trace("TC-2870", "FR-1020-AC-2")]
#[trace("FSpec-TC-1042", "FSpec-FR-380-AC-9")]
#[trace("FSpec-TC-2000", "FSpec-FR-820-AC-2")]
fn previous_transfers_only_through_a_step_for_step_refinement() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "ThirdRefinesSpec",
                ("Spec", "Third"),
                &["PrevSafe", "SoonTwo", "AtMostTwo"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["refinement_transfer"]["refinement"]["step_for_step"]["holds"], true,
        "{value}"
    );
    for clause in ["PrevSafe", "SoonTwo", "AtMostTwo"] {
        let result = transfer(&value, clause);
        assert_eq!(result["value"], "proved", "{value}");
        assert_eq!(result["basis"], "decisive-witness", "{value}");
        assert_eq!(
            result["transfer"]["premises"].as_array().map(Vec::len),
            Some(2),
            "{value}"
        );
    }

    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevStutter"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "PrevStutter");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 1, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");
    assert_eq!(result["slots"][1]["value"], "refuted", "{value}");

    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "CasRefinesCounter",
                ("Spec", "Impl"),
                &["PrevSafe", "SoonTwo", "AtMostTwo", "PastTwo"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let step_for_step = &value["refinement_transfer"]["refinement"]["step_for_step"];
    assert_eq!(step_for_step["holds"], false, "{value}");
    assert_eq!(
        step_for_step["row"]["operation"], "Impl::Counter::beginA",
        "{value}"
    );
    assert_eq!(step_for_step["row"]["arm"], "stutter", "{value}");
    for (clause, operator) in [("PrevSafe", "once[1,1]"), ("SoonTwo", "eventually[0,2]")] {
        let result = transfer(&value, clause);
        assert_eq!(result["value"], "inconclusive", "{value}");
        assert_eq!(
            result["cause"]["type"], "transfer-not-preserving",
            "{value}"
        );
        assert_eq!(result["cause"]["reason"], "fragment", "{value}");
        assert_eq!(result["cause"]["operator"], operator, "{value}");
    }
    assert_eq!(transfer(&value, "AtMostTwo")["value"], "proved", "{value}");
    // An unbounded `once` is stuttering-invariant: it is never refused as
    // position-counting, whatever its premise settles.
    let past = transfer(&value, "PastTwo");
    assert_eq!(
        past["transfer"]["fragment"]["class"], "stutter-invariant",
        "{value}"
    );
    assert_ne!(past["cause"]["type"], "transfer-not-preserving", "{value}");
}

/// FR-1030-AC-8 (TC-2920 step 8): the `on each` clauses `PrevSafeEach`,
/// `SoonTwoEach` and the guarded `PrevSafeWhen`, whose activation at position
/// 1 reads position 0 as its previous position, transfer through the
/// step-for-step `ThirdRefinesSpec` with no `premises`: slot 1 settles
/// `proved`, `certified` by the core checker's acceptance of the closure
/// certificate, and each transfer is `proved`, `decisive-witness`, with both
/// premise identities.
#[test]
#[trace("TC-2920", "FR-1030-AC-8")]
fn an_on_each_previous_and_interval_clause_transfers_certified() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "ThirdRefinesSpec",
                ("Spec", "Third"),
                &["PrevSafeEach", "SoonTwoEach", "PrevSafeWhen"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 0, "{value}");
    // The refinement identity is the one the same refinement's plain-safety
    // transfer names in slot 0.
    let (_, seed_value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]),
        )],
        true,
        true,
    );
    let seed = &transfer(&seed_value, "PrevSafe")["transfer"]["premises"];
    let refinement_identity = seed[0]["identity"].clone();
    let seed_claim_identity = seed[1]["identity"].clone();
    let mut claim_identities = std::collections::BTreeSet::new();
    for clause in ["PrevSafeEach", "SoonTwoEach", "PrevSafeWhen"] {
        let result = transfer(&value, clause);
        assert_eq!(result["value"], "proved", "{value}");
        assert_eq!(result["basis"], "decisive-witness", "{value}");
        assert_eq!(result["slots"][1]["value"], "proved", "{value}");
        assert_eq!(result["slots"][1]["certification"], "certified", "{value}");
        let premises = &result["transfer"]["premises"];
        assert_eq!(premises.as_array().map(Vec::len), Some(2), "{value}");
        assert_eq!(premises[0]["slot"], 0, "{value}");
        assert_eq!(premises[1]["slot"], 1, "{value}");
        assert_eq!(premises[0]["identity"], refinement_identity, "{value}");
        assert_ne!(premises[1]["identity"], refinement_identity, "{value}");
        assert!(
            claim_identities.insert(premises[1]["identity"].to_string()),
            "each clause names its own claim identity: {value}"
        );
    }
    // The claim identity is the clause's, not the plain-safety seed's.
    assert!(
        !claim_identities.contains(&seed_claim_identity.to_string()),
        "{value}"
    );
}

/// FR-1030-AC-9 (TC-2920 step 9): `PrevJumpEach` is violated at position 2,
/// whose previous position holds 1; `PrevStutterEach` at the repeated terminal
/// state, as AC-5 reads it; `OlderDebtEach` by the position-0 activation, whose
/// earlier deadline passes at position 1 although the position-1 activation is
/// met at position 2. Each transfer through `ThirdRefinesSpec` settles
/// `inconclusive`, `premise-unproved` naming slot 1 with `result` `refuted`.
#[test]
#[trace("TC-2920", "FR-1030-AC-9")]
fn a_violated_on_each_clause_refutes_its_premise() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member(
                "ThirdRefinesSpec",
                ("Spec", "Third"),
                &["PrevJumpEach", "PrevStutterEach", "OlderDebtEach"],
            ),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    for clause in ["PrevJumpEach", "PrevStutterEach", "OlderDebtEach"] {
        let result = transfer(&value, clause);
        assert_eq!(result["value"], "inconclusive", "{value}");
        assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
        assert_eq!(result["cause"]["premise"], 1, "{value}");
        assert_eq!(result["cause"]["result"], "refuted", "{value}");
        assert_eq!(result["slots"][1]["value"], "refuted", "{value}");
    }
}

/// FR-1030-AC-10 (TC-2920 step 10): `PrevSafeEach` through `ThirdRefinesSpec`
/// with `abstract.initial` naming a snapshot whose `value` is 1 settles the
/// refinement premise `refuted` (`InitialNotAbstract`), not
/// `transfer-not-preserving`, which is the outcome of a refinement that is not
/// step-for-step: the transfer settles `inconclusive`, `premise-unproved`
/// naming slot 0 with `result` `refuted`, `step_for_step.holds` `true`.
#[test]
#[trace("TC-2920", "FR-1030-AC-10")]
fn a_broken_initial_mapping_refutes_the_refinement_premise_not_the_transfer() {
    let mut member = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafeEach"]);
    member["abstract"]["initial"] = json!(["spec-1"]);
    member["observations"]["spec-1"] = json!("spec-1.json");
    let (exit, value) = transfer_run_over(&[("refinement_transfer", member)], true, true);
    assert_eq!(exit, 22, "{value}");
    assert_eq!(
        value["refinement_transfer"]["refinement"]["step_for_step"]["holds"], true,
        "{value}"
    );
    let result = transfer(&value, "PrevSafeEach");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 0, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");
    // The transfer record carries each slot's label only; the refinement
    // item's failure kind is not part of that record.
    assert_eq!(
        result["slots"][0],
        json!({"slot": 0, "value": "refuted"}),
        "{value}"
    );
}

/// FR-1031-AC-5 (TC-2921 step 5): a request whose `refinement` declares a
/// protocol abstract subject (`abstract Spec::Twice`), with `abstract.model`
/// `Spec`, refuses at stage `select`, `invalid_runtime_input`/`invalid-value`
/// at `/refinement_transfer/abstract/model`, exit 20, with `details`
/// `{"declared": "Spec::Twice", "given": "Spec"}`, and settles no premise and no
/// transfer: it is never settled as an ordinary model subject.
#[test]
#[trace("TC-2921", "FR-1031-AC-5")]
fn a_protocol_abstract_subject_is_refused_not_settled_as_a_model() {
    let steps: String = [
        "beginA", "beginB", "commitA", "commitB", "retryA", "retryB", "peek",
    ]
    .iter()
    .map(|step| format!("step Impl::Counter::{step} -> stutter;\n"))
    .collect();
    let declarations = format!(
        "profile p = \"filament.protocol.finite-global/v1\";\n{}\
         protocol Twice using p over (c: Spec::Counter) on origin {{\n\
         role w on Spec::Counter; scheduling adversarial;\n\
         run sequence Main {{ }}\n\
         finish Done as (d: Boolean) {{ true }};\n\
         }}\n\
         refinement CasTwice using inf abstract Spec::Twice concrete Impl {{\n\
         population Spec::counters from Impl::counters;\n\
         object Spec::Counter from Impl::Counter {{ value = self.value; }}\n\
         {steps}}}\n",
        transfer_declarations(true)
    );
    let (exit, value) = transfer_run_declaring(
        &[(
            "refinement_transfer",
            transfer_member("CasTwice", ("Spec", "Impl"), &["PrevSafe"]),
        )],
        true,
        &declarations,
        &Default::default(),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "select");
    names(&value, "invalid-value");
    names(&value, "/refinement_transfer/abstract/model");
    assert_eq!(
        value["details"],
        json!({"declared": "Spec::Twice", "given": "Spec"}),
        "{value}"
    );
    assert!(value.get("refinement_transfer").is_none(), "{value}");
}

/// FR-1030-AC-3: complete certified premise results are consumed without
/// settling them again, while a refuted abstract claim makes slot 1 inconclusive.
#[test]
#[trace("TC-2920", "FR-1030-AC-3")]
fn supplied_refinement_transfer_premises_are_consumed_once() {
    let seed = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    let (_, seed_value) = transfer_run_over(&[("refinement_transfer", seed.clone())], true, true);
    let premises = &transfer(&seed_value, "PrevSafe")["transfer"]["premises"];
    let refinement = transfer_premise(&premises[0]["identity"], "proved");
    let claim = transfer_premise(&premises[1]["identity"], "proved");

    let mut supplied = seed;
    supplied["premises"] = json!({"refinement": refinement, "claims": {"PrevSafe": claim}});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", supplied.clone())], true, true);
    assert_eq!(exit, 0, "{value}");
    assert_eq!(transfer(&value, "PrevSafe")["value"], "proved", "{value}");
    assert_eq!(
        transfer(&value, "PrevSafe")["certification"],
        "uncertified",
        "{value}"
    );

    let refuted = transfer_premise(&premises[1]["identity"], "refuted");
    supplied["premises"]["claims"]["PrevSafe"] = refuted;
    let (exit, value) = transfer_run_over(&[("refinement_transfer", supplied)], true, true);
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "PrevSafe");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 1, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");

    // A supplied refinement premise is read, never settled again: the
    // in-process result of `ThirdRefinesSpec` is `proved`, so a `refuted`
    // slot 0 can only be the supplied one.
    let mut supplied = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    supplied["premises"] =
        json!({"refinement": transfer_premise(&premises[0]["identity"], "refuted")});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", supplied)], true, true);
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "PrevSafe");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 0, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");
}

#[test]
#[trace("FR-1030-AC-3", "FR-1052-AC-11")]
fn supplied_false_transfer_proof_is_uncertified_and_policy_withholds_it() {
    let mut member = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevJumpEach"]);
    let (exit, seed) = transfer_run_over(&[("refinement_transfer", member.clone())], true, true);
    assert_eq!(exit, 22, "the genuine false claim is not proved: {seed}");
    let genuine = transfer(&seed, "PrevJumpEach");
    assert_eq!(genuine["slots"][1]["value"], "refuted", "{seed}");
    let claim = transfer_premise(&genuine["transfer"]["premises"][1]["identity"], "proved");
    member["premises"] = json!({"claims": {"PrevJumpEach": claim}});
    let (exit, admitted) =
        transfer_run_over(&[("refinement_transfer", member.clone())], true, true);
    assert_eq!(
        exit, 0,
        "the supplied-premise contract admits proved: {admitted}"
    );
    let supplied = transfer(&admitted, "PrevJumpEach");
    assert_eq!(supplied["value"], "proved", "{admitted}");
    assert_eq!(
        supplied["certification"], "uncertified",
        "caller bytes confer no certification: {admitted}"
    );
    let (exit, withheld) = transfer_run_over(
        &[
            ("refinement_transfer", member),
            ("require_certified", json!(true)),
        ],
        true,
        true,
    );
    assert_eq!(exit, 22, "{withheld}");
    let result = transfer(&withheld, "PrevJumpEach");
    assert_eq!(result["value"], "inconclusive", "{withheld}");
    assert_eq!(
        result["cause"],
        json!({"type": "proof-not-certified", "certification": "uncertified"}),
        "{withheld}"
    );
}

#[test]
#[trace("FR-1030-AC-3", "FR-1030-AC-13", "FR-1031-AC-4")]
fn supplied_transfer_pairs_bind_result_index_and_kind_before_admission() {
    use fsl_replay::planner::{read_result_entry, ProviderParty};
    let seed = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    let (_, seed_value) = transfer_run_over(&[("refinement_transfer", seed.clone())], true, true);
    let premises = &transfer(&seed_value, "PrevSafe")["transfer"]["premises"];
    let refinement = transfer_premise(&premises[0]["identity"], "proved");
    let claim = transfer_premise(&premises[1]["identity"], "proved");
    let mut matching = seed;
    matching["premises"] = json!({"refinement": refinement, "claims": {"PrevSafe": claim}});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", matching.clone())], true, true);
    assert_eq!(exit, 0, "matching complete AC-3 pairs still admit: {value}");
    assert_eq!(
        transfer(&value, "PrevSafe")["certification"],
        "uncertified",
        "{value}"
    );
    for forbidden in ["origin", "record", "key"] {
        let mut request = matching.clone();
        request["premises"]["claims"]["PrevSafe"][forbidden] = json!(true);
        let (exit, value) = transfer_run_over(&[("refinement_transfer", request)], true, true);
        assert_eq!(
            exit, 20,
            "an unchecked {forbidden} cannot issue supplied origin: {value}"
        );
        names(&value, "admit");
        names(&value, "unknown-member");
        assert!(value.get("refinement_transfer").is_none(), "{value}");
    }
    for slot in ["/premises/refinement", "/premises/claims/PrevSafe"] {
        for (member, changed) in [
            ("request_index", json!(1)),
            ("kind", json!("value-validity")),
        ] {
            let mut request = matching.clone();
            let pair = request.pointer_mut(slot).unwrap();
            pair["result"][member] = changed;
            assert!(
                read_result_entry(&pair["result"], 0, ProviderParty::FirstParty).is_ok(),
                "the individual entry is valid; {member} targets the request/result join"
            );
            let (exit, value) = transfer_run_over(&[("refinement_transfer", request)], true, true);
            assert_eq!(exit, 20, "{slot}/{member}: {value}");
            names(&value, "admit");
            names(&value, "invalid-value");
            names(
                &value,
                &format!("/refinement_transfer{slot}/result/{member}"),
            );
            assert!(
                value.get("refinement_transfer").is_none(),
                "a mismatched complete pair writes no transfer: {value}"
            );
        }
    }
}

#[test]
#[trace("FR-529-AC-13")]
fn supplied_trusted_transfer_premise_is_refused_by_the_first_party_reader() {
    let mut member = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevJumpEach"]);
    let (_, seed) = transfer_run_over(&[("refinement_transfer", member.clone())], true, true);
    let identity = &transfer(&seed, "PrevJumpEach")["transfer"]["premises"][1]["identity"];
    let mut claim = transfer_premise(identity, "proved");
    claim["result"]["certification"] = json!("trusted");
    member["premises"] = json!({"claims": {"PrevJumpEach": claim}});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", member)], true, true);
    assert_eq!(
        exit, 20,
        "a first-party premise cannot claim plugin trust: {value}"
    );
    names(
        &value,
        "/refinement_transfer/premises/claims/PrevJumpEach/result/certification",
    );
    assert!(
        value.get("refinement_transfer").is_none(),
        "a refused premise settles no transfer: {value}"
    );
}

#[test]
#[trace("FR-1030-AC-13")]
fn checked_transfer_fairness_cannot_be_overridden_by_proved_premises() {
    let mut member = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["EventuallyTwo"]);
    let (_, seed) = transfer_run_over(&[("refinement_transfer", member.clone())], true, true);
    let premises = &transfer(&seed, "EventuallyTwo")["transfer"]["premises"];
    member["premises"] = json!({
        "refinement": transfer_premise(&premises[0]["identity"], "proved"),
        "claims": {"EventuallyTwo": transfer_premise(&premises[1]["identity"], "proved")},
    });
    let (exit, value) = transfer_run_over(&[("refinement_transfer", member)], true, true);
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "EventuallyTwo");
    assert_eq!(result["slots"][0]["value"], "proved", "{value}");
    assert_eq!(result["slots"][1]["value"], "proved", "{value}");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(
        result["cause"]["type"], "transfer-not-preserving",
        "{value}"
    );
    assert_eq!(result["cause"]["reason"], "fairness", "{value}");
    assert_eq!(result["transfer"]["fairness"]["implied"], false, "{value}");
}

#[test]
#[trace("FR-1030-AC-13")]
fn checked_transfer_refuses_certified_records_without_original_obligation_custody() {
    use crate::support::refinement_cas::{self, Variant};
    use fsl_replay::planner::{
        read_premise_item, read_result_entry, settle_transfer, Budget, ProviderParty,
        TransferClauseSelection,
    };
    let member = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    let (_, seed) = transfer_run_over(&[("refinement_transfer", member)], true, true);
    let identities = &transfer(&seed, "PrevSafe")["transfer"]["premises"];
    let supplied = [
        transfer_premise(&identities[0]["identity"], "proved"),
        transfer_premise(&identities[1]["identity"], "proved"),
    ];
    let keys = supplied
        .each_ref()
        .map(|entry| read_premise_item(&entry["request"]).expect("a complete slot key"));
    let records = supplied.each_ref().map(|entry| {
        read_result_entry(&entry["result"], 0, ProviderParty::FirstParty)
            .expect("the uncapped reader admits the certified spelling")
    });
    let packages = refinement_cas::packages(Variant::CAS);
    let unit = refinement_cas::unit_text(&packages, &transfer_declarations(true), Variant::CAS);
    let checked = crate::support::front_end::checked(
        fsl_foundation::SourceIdentity::new("agent-ix", "test:w21:unit.native"),
        "unit.native",
        unit.as_bytes(),
        &packages,
        &fsl_replay::spine::DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("the unit checks: {refusal}"));
    let graph = checked.package().checker_record();
    let refinement = graph
        .checked()
        .refinements()
        .iter()
        .find(|r| r.name() == "ThirdRefinesSpec")
        .expect("the refinement")
        .identity()
        .expect("the refinement node");
    assert_eq!(
        graph
            .refinement_emitting(refinement)
            .and_then(|(_, facts)| facts.requirement_occurrence()),
        Some(&keys[0].key.claim),
        "the forged record names the genuine checked refinement"
    );
    assert!(
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .any(|clause| clause.identity() == keys[1].key.claim.node()
                && clause.claim() == keys[1].key.claim.origin()),
        "the forged record names the genuine checked clause"
    );
    let observations = std::collections::BTreeMap::from([
        ("spec".to_owned(), "spec.json".to_owned()),
        ("third".to_owned(), "third.json".to_owned()),
    ]);
    let bytes = std::collections::BTreeMap::from([
        (
            "spec.json".to_owned(),
            serde_json::to_vec(&counter_snapshot(
                refinement_cas::SPEC,
                json!({"value":{"integer":"0"}}),
            ))
            .unwrap(),
        ),
        (
            "third.json".to_owned(),
            serde_json::to_vec(&counter_snapshot(
                refinement_cas::THIRD,
                json!({"value":{"integer":"0"}}),
            ))
            .unwrap(),
        ),
    ]);
    let subjects = fsl_analyze::transfer_adapter::admit_transfer_subjects(
        fsl_analyze::transfer_adapter::TransferSubjectsInput::new(
            &observations,
            &bytes,
            &["spec".to_owned()],
            &["third".to_owned()],
        ),
    )
    .unwrap_or_else(|_| panic!("subjects admit"));
    let concrete_binding = subjects
        .concrete_subject()
        .binding_with_source_packages(&packages, subjects.documents(), graph.source_packages())
        .unwrap();
    let abstract_binding = subjects
        .abstract_subject()
        .binding_with_source_packages(&packages, subjects.documents(), graph.source_packages())
        .unwrap();
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let admitted_subjects = fsl_replay::planner::admit_transfer_subjects(
        checked.package(),
        refinement,
        [&concrete_binding, &abstract_binding],
        limits.subject,
    )
    .unwrap();
    let refused = settle_transfer(
        checked.package(),
        TransferClauseSelection {
            refinement: refinement,
            clause: &keys[1].key.claim,
        },
        [
            (&keys[0].key, &records[0].record),
            (&keys[1].key, &records[1].record),
        ]
        .map(|(key, record)| fsl_replay::planner::TransferPremise::native(key, record)),
        &admitted_subjects,
        Budget::default(),
        fsl_replay::CertificationPolicy::RequireCertified,
        None,
    );
    assert!(
        refused.is_err(),
        "a parsed certification label without native custody must confer no proof"
    );
}

/// FR-1052 (TC-3240): under `require_certified` a supplied `uncertified`
/// transfer premise settles no `proved` transfer.
#[test]
#[trace("TC-3240", "FR-1052-AC-11")]
fn require_certified_withholds_an_uncertified_transfer() {
    let seed = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    let (_, seed_value) = transfer_run_over(&[("refinement_transfer", seed.clone())], true, true);
    let premises = &transfer(&seed_value, "PrevSafe")["transfer"]["premises"];
    let mut supplied = seed;
    supplied["premises"] = json!({
        "refinement": transfer_premise(&premises[0]["identity"], "proved"),
        "claims": {"PrevSafe": transfer_premise(&premises[1]["identity"], "proved")},
    });
    let (exit, value) = transfer_run_over(
        &[
            ("refinement_transfer", supplied),
            ("require_certified", json!(true)),
        ],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "PrevSafe");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(
        result["cause"],
        json!({"type": "proof-not-certified", "certification": "uncertified"}),
        "{value}"
    );
    assert!(result.get("certification").is_none(), "{value}");
}

/// FR-1030-AC-4: the liveness premise is analyzed over stutter closure before
/// its result transfers through the non-step-for-step CAS refinement.
#[test]
#[trace("TC-2920", "FR-1030-AC-4")]
fn a_liveness_clause_transfers_over_the_abstract_stutter_closure() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["EventuallyTwo"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["refinement_transfer"]["refinement"]["step_for_step"]["holds"], false,
        "{value}"
    );
    let result = transfer(&value, "EventuallyTwo");
    assert_eq!(result["value"], "proved", "{value}");
    assert_eq!(
        result["transfer"]["premise_form"], "stutter-closure",
        "{value}"
    );
    // The core's checker read the stutter closure, so the premise is certified.
    assert_eq!(result["slots"][1]["certification"], "certified", "{value}");
}

#[test]
#[trace("FSpec-FR-380-AC-3", "FSpec-FR-820-AC-4")]
fn weak_each_refinement_fairness_does_not_transfer_a_weak_whole_claim() {
    let declarations = transfer_declarations(true).replacen(
        "on origin { fair weak each Spec::Counter::inc;",
        "on origin { fair weak whole Spec::Counter::inc;",
        1,
    );
    let limits = std::collections::BTreeMap::from([(
        fsl_foundation::Setting::I2WorkUnits,
        fsl_bench::package::read_limits().work,
    )]);
    let (exit, value) = transfer_run_declaring(
        &[(
            "refinement_transfer",
            transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["EventuallyTwo"]),
        )],
        true,
        &declarations,
        &fsl_command::command::RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
    );
    let result = transfer(&value, "EventuallyTwo");
    assert_eq!(result["slots"][0]["value"], "proved", "{value}");
    assert_eq!(result["slots"][1]["value"], "proved", "{value}");
    assert_eq!(
        result["transfer"]["premise_form"], "stutter-closure",
        "{value}"
    );
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(
        result["cause"]["type"], "transfer-not-preserving",
        "{value}"
    );
    assert_eq!(result["cause"]["reason"], "fairness", "{value}");
    assert_eq!(result["cause"]["constraint"]["kind"], "weak", "{value}");
    assert_eq!(
        result["cause"]["constraint"]["operation"]["name"], "inc",
        "{value}"
    );
    assert_eq!(
        result["cause"]["constraint"]["granularity"], "whole",
        "{value}"
    );
    assert_eq!(result["transfer"]["fairness"]["implied"], false, "{value}");
    assert_eq!(exit, 22, "{value}");
}

/// FSpec FR-820 rule 2: a clause fairness constraint the refinement's
/// abstract side does not imply makes the transfer `transfer-not-preserving`
/// with the unimplied constraint, before any premise is read; `ThirdRefinesSpec`
/// declares no fairness and `EventuallyTwo` needs weak `each` fairness of `inc`.
#[test]
#[trace("FSpec-TC-2000", "FSpec-FR-820-AC-4")]
fn an_unimplied_clause_fairness_is_not_preserving() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["EventuallyTwo"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "EventuallyTwo");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(
        result["cause"]["type"], "transfer-not-preserving",
        "{value}"
    );
    assert_eq!(result["cause"]["reason"], "fairness", "{value}");
    assert_eq!(result["transfer"]["fairness"]["implied"], false, "{value}");
}

/// FSpec FR-820-AC-2: a step map with an `any` arm is not step-for-step, and
/// the fact names that row.
#[test]
#[trace("TC-2870", "FR-1020-AC-2")]
#[trace("FSpec-TC-2000", "FSpec-FR-820-AC-2")]
fn an_any_arm_refinement_is_not_step_for_step() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("ThirdAnyRefinesSpec", ("Spec", "Third"), &["PrevSafe"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let step_for_step = &value["refinement_transfer"]["refinement"]["step_for_step"];
    assert_eq!(step_for_step["holds"], false, "{value}");
    assert_eq!(
        step_for_step["row"]["operation"], "Third::Counter::inc",
        "{value}"
    );
    assert_eq!(step_for_step["row"]["arm"], "any", "{value}");
    let result = transfer(&value, "PrevSafe");
    assert_eq!(result["cause"]["reason"], "fragment", "{value}");
    assert_eq!(result["cause"]["operator"], "once[1,1]", "{value}");
}

/// FR-1030-AC-6: a liveness clause with no fairness is violated by the
/// abstract stutter closure's own self-loop at a nonterminal state. Slot 1
/// settles `refuted` through the closure lasso that FR-128 replays, and the
/// transfer is `inconclusive`, `premise-unproved` with that result, never
/// `unsupported`.
#[test]
#[trace("TC-2920", "FR-1030-AC-6")]
fn a_liveness_clause_that_the_stutter_closure_violates_refutes_its_premise() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["StuckTwo"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "StuckTwo");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 1, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");
    assert_eq!(result["slots"][1]["value"], "refuted", "{value}");
}

/// FR-1030-AC-7: `PendingTwo` is violated only by the closure stutter at
/// value 1, so its refutation needs a one-step real prefix; the transfer
/// settles as `StuckTwo`'s does.
#[test]
#[trace("TC-2920", "FR-1030-AC-7")]
fn a_closure_violation_after_a_real_step_refutes_its_premise() {
    let (exit, value) = transfer_run_over(
        &[(
            "refinement_transfer",
            transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["PendingTwo"]),
        )],
        true,
        true,
    );
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "PendingTwo");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(result["cause"]["type"], "premise-unproved", "{value}");
    assert_eq!(result["cause"]["premise"], 1, "{value}");
    assert_eq!(result["cause"]["result"], "refuted", "{value}");
    assert_eq!(result["slots"][1]["value"], "refuted", "{value}");
}

/// FSpec FR-820 slot 1 is keyed without `stutter_closure`, which the planner
/// reads from the supplied result: a liveness premise checked over the
/// maximal model settles `transfer-not-preserving` for the closure, never a
/// refusal.
#[test]
#[trace("TC-2920", "FR-1030-AC-4")]
#[trace("FSpec-TC-2000", "FSpec-FR-820-AC-4")]
fn a_supplied_maximal_liveness_premise_is_not_preserving() {
    let seed = transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["EventuallyTwo"]);
    let (_, seed_value) = transfer_run_over(&[("refinement_transfer", seed.clone())], true, true);
    let premises = &transfer(&seed_value, "EventuallyTwo")["transfer"]["premises"];
    let mut claim = transfer_premise(&premises[1]["identity"], "proved");
    claim["request"]["temporal"]
        .as_object_mut()
        .expect("a temporal member")
        .remove("stutter_closure");

    let mut supplied = seed;
    supplied["premises"] = json!({"claims": {"EventuallyTwo": claim}});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", supplied)], true, true);
    assert_eq!(exit, 22, "{value}");
    let result = transfer(&value, "EventuallyTwo");
    assert_eq!(result["value"], "inconclusive", "{value}");
    assert_eq!(
        result["cause"]["type"], "transfer-not-preserving",
        "{value}"
    );
    assert_eq!(result["cause"]["reason"], "stutter-closure", "{value}");
    assert_eq!(result["transfer"]["premise_form"], "maximal", "{value}");
}

/// FR-1031-AC-1 to AC-3: conflicting selection members, a duplicate clause,
/// a missing model, a subject that is not the refinement's and clauses
/// outside the transferable family each refuse at their stage and pointer.
#[test]
#[trace("TC-2921", "FR-1031-AC-1")]
#[trace("TC-2921", "FR-1031-AC-2")]
#[trace("TC-2921", "FR-1031-AC-3")]
fn a_refinement_transfer_request_is_refused_by_stage() {
    let member = |abstract_model: &str, concrete: &str, clauses: &[&str]| {
        transfer_member("ThirdRefinesSpec", (abstract_model, concrete), clauses)
    };
    let refused = |members: &[(&str, Value)], supply_spec: bool, stage: &str, code: &str| {
        let (exit, value) = transfer_run(members, supply_spec);
        assert_eq!(exit, 20, "{value}");
        names(&value, stage);
        names(&value, code);
        value
    };

    let call = json!({"function": "f", "arguments": []});
    let value = refused(
        &[
            (
                "refinement_transfer",
                member("Spec", "Third", &["PrevSafe"]),
            ),
            ("call", call),
        ],
        true,
        "request",
        "invalid-request",
    );
    names(&value, "refinement_transfer");
    names(&value, "call");
    let value = refused(
        &[
            (
                "refinement_transfer",
                member("Spec", "Third", &["PrevSafe"]),
            ),
            ("items", json!([])),
        ],
        true,
        "request",
        "invalid-request",
    );
    names(&value, "items");
    let value = refused(
        &[(
            "refinement_transfer",
            member("Spec", "Third", &["PrevSafe", "PrevSafe"]),
        )],
        true,
        "request",
        "invalid-request",
    );
    names(&value, "/refinement_transfer/clauses/1");

    let value = refused(
        &[(
            "refinement_transfer",
            member("Ghost", "Third", &["PrevSafe"]),
        )],
        true,
        "select",
        "missing-name",
    );
    names(&value, "/refinement_transfer/abstract/model");
    refused(
        &[(
            "refinement_transfer",
            member("Spec", "Third", &["PrevSafe"]),
        )],
        false,
        "compile",
        "missing-selection",
    );
    let value = refused(
        &[("refinement_transfer", member("Spec", "Impl", &["PrevSafe"]))],
        true,
        "select",
        "invalid-value",
    );
    names(&value, "/refinement_transfer/concrete/model");
    names(&value, "Third");
    let details = if value["details"].is_object() {
        &value["details"]
    } else {
        &value["error"]["details"]
    };
    assert_eq!(details["declared"], "Third", "{value}");
    assert_eq!(details["given"], "Impl", "{value}");

    // `CanInc` is a state precondition, not an infinite-trace clause.
    let value = refused(
        &[("refinement_transfer", member("Spec", "Third", &["CanInc"]))],
        true,
        "select",
        "type-mismatch",
    );
    names(&value, "/refinement_transfer/clauses/0");
    // A bounded-profile temporal clause is no infinite-trace clause.
    let value = refused(
        &[(
            "refinement_transfer",
            member("Spec", "Third", &["BoundedTwo"]),
        )],
        true,
        "select",
        "type-mismatch",
    );
    names(&value, "/refinement_transfer/clauses/0");
    names(&value, "event-position");
    let value = refused(
        &[(
            "refinement_transfer",
            member("Spec", "Third", &["OverThird"]),
        )],
        true,
        "select",
        "invalid-value",
    );
    names(&value, "/refinement_transfer/clauses/0");

    // FR-1031 row 1: an `export` beside a transfer is a selection conflict,
    // not a silently dropped transfer.
    let value = refused(
        &[
            (
                "refinement_transfer",
                member("Spec", "Third", &["PrevSafe"]),
            ),
            ("export", json!({"profile": "filament.output.lean4/v1"})),
        ],
        true,
        "request",
        "invalid-request",
    );
    names(&value, "export");
}

/// FR-1031-AC-4: an initial snapshot FR-106 does not admit for its model, and
/// a supplied claim premise of another slot, refuse at stage `admit` before
/// anything settles.
#[test]
#[trace("TC-2921", "FR-1031-AC-4")]
fn an_inadmissible_snapshot_or_supplied_premise_is_refused_at_admit() {
    let seed = transfer_member("ThirdRefinesSpec", ("Spec", "Third"), &["PrevSafe"]);
    let (_, seed_value) = transfer_run_over(&[("refinement_transfer", seed.clone())], true, true);
    let premises = &transfer(&seed_value, "PrevSafe")["transfer"]["premises"];

    // The refinement's identity is not the claim slot's.
    let mut supplied = seed.clone();
    supplied["premises"] =
        json!({"claims": {"PrevSafe": transfer_premise(&premises[0]["identity"], "proved")}});
    let (exit, value) = transfer_run_over(&[("refinement_transfer", supplied)], true, true);
    assert_eq!(exit, 20, "{value}");
    names(&value, "admit");
    names(&value, "invalid-value");
    names(&value, "/refinement_transfer/premises/claims/PrevSafe");
    assert!(value.get("refinement_transfer").is_none(), "{value}");

    // The abstract model's snapshot is the third model's.
    let mut wrong = seed;
    wrong["observations"]["spec-0"] = json!("third-0.json");
    let (exit, value) = transfer_run_over(&[("refinement_transfer", wrong)], true, true);
    assert_eq!(exit, 20, "{value}");
    names(&value, "admit");
    names(&value, "/refinement_transfer/abstract/initial/0");
    assert!(value.get("refinement_transfer").is_none(), "{value}");
}

// ---- QSL-1979: target results as trusted evidence -------------------------

/// FR-1022-AC-1, FSpec FR-815-AC-1: a real Lean proof of an exported
/// proposition enters as `trusted` evidence, never `certified`. The trivial
/// proposition keeps this case about the evidence path, not the mapper's
/// arithmetic proof obligations.
#[test]
#[trace("TC-2872", "FR-1022-AC-1")]
#[trace("FSpec-TC-1974", "FSpec-FR-815-AC-1")]
#[ignore = "QSL-4360: requires configured real Lean, matching lean4checker and a working namespace sandbox (FSL_TOOL_LEAN, FSL_TOOL_LEAN4CHECKER, FSL_TOOL_BWRAP)"]
fn a_lean_proof_enters_as_trusted_evidence() {
    for variable in ["FSL_TOOL_LEAN", "FSL_TOOL_LEAN4CHECKER", "FSL_TOOL_BWRAP"] {
        assert!(
            std::env::var_os(variable).is_some(),
            "this real-proof case requires {variable}"
        );
    }
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let unit = format!(
        "{MODEL_HEADER}invariant Low using v on Config::ConfigVersion at current {{ true }}\n"
    );
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let member = json!({"profile": "filament.output.lean4/v1", "obligations": ["Low"],
        "minimum_fidelity": "any"});
    let mut input = json!({"format": "native-run/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": source("spine-model.semantic-ir.json")}],
        "program": {"source": source("unit.native")}, "export": member}});
    let (export_exit, exported) = write_request(directory.path(), &input);
    assert_eq!(export_exit, 0, "{exported}");
    let package = exported["export"]["package"].clone();
    assert!(package.is_object(), "{exported}");
    let module = exported["export"]["target_text"]
        .as_str()
        .and_then(|text| text.lines().next())
        .and_then(|line| line.strip_prefix("namespace "))
        .expect("the Lean export names its module");
    let proof = format!(
        concat!(
            "import Init\n",
            "import {module}\n\n",
            "namespace FslArtifact\n\n",
            "theorem Pf_Low : {module}.Ob_Low := by\n",
            "  intro b j hj r hr\n",
            "  exact True.intro\n\n",
            "end FslArtifact\n",
        ),
        module = module,
    );
    std::fs::write(directory.path().join("low_proof.lean"), proof).unwrap();
    let request = input["request"].as_object_mut().unwrap();
    let export = request.remove("export").unwrap();
    request.insert(
        "export_evidence".to_owned(),
        json!({"package": package, "obligation": "Low", "tool": "lean",
            "artifact": "low_proof.lean", "export": export}),
    );
    let (exit, value) = write_request(directory.path(), &input);
    let result = &value["export_evidence"];
    assert_eq!(exit, 0, "{value}");
    assert_eq!(result["value"], "proved", "{value}");
    assert_eq!(result["certification"], "trusted", "{value}");
    assert_eq!(result["basis"], "decisive-witness", "{value}");
    assert_eq!(result["extent"], json!({"kind": "unbounded"}), "{value}");
}

/// FSpec FR-815-AC-3: evidence for an unrepresented record is refused at its
/// obligation member.
#[test]
#[trace("FSpec-TC-1974", "FSpec-FR-815-AC-3")]
#[trace("FR-1022-AC-6")]
fn evidence_for_an_unrepresented_record_is_refused() {
    let (exit, value) = run(
        BRAKING,
        false,
        (
            "export_evidence",
            json!({"package": {}, "obligation": "SlowEnough", "tool": "tlc",
                "artifact": "slow.cfg"}),
        ),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "/export_evidence/obligation");
}

/// Policy evaluation spends the request's accounting budget before a
/// trivial empty-plan goal can give a planning verdict.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-2")]
fn policy_accounting_exhaustion_is_an_incomplete_run() {
    let unit = plan_unit("Int[0, 0]", "", "true");
    let (unlimited_exit, unlimited) = plan(&unit, json!({"policy": ["SomeTime"]}));
    assert_eq!(unlimited_exit, 10, "{unlimited}");
    assert_eq!(
        unlimited["synthesis"]["status"], "infeasible",
        "{unlimited}"
    );
    let (exit, limited) = plan(
        &unit,
        json!({"policy": ["SomeTime"], "accounting": {"work_units": 1}}),
    );
    assert_eq!(exit, 22, "{limited}");
    assert_eq!(limited["synthesis"]["status"], "incomplete", "{limited}");
    assert_eq!(
        limited["synthesis"]["cause"]["setting"], "accounting.work_units",
        "{limited}"
    );
}

/// A finite one-object planning fixture for objective expressions over the
/// final state.
fn single_version_plan(directory: &Path) {
    crate::support::plan_model::write(directory);
    let path = directory.join("planning-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let population = snapshot["populations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["population"] == "ix://example/config-version/config_history")
        .expect("config_history population");
    let objects = population["objects"].as_array_mut().unwrap();
    let mut root = objects
        .iter()
        .find(|object| object["key"] == "root")
        .expect("root object")
        .clone();
    root["fields"]["versionNumber"] = json!({"integer":"0"});
    *objects = vec![root];
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
}

/// General float objectives exclude NaNs and undefined conversions, then use
/// the profile's IEEE totalOrder so negative zero ranks before positive zero.
#[test]
#[trace("FSpec-FR-802-AC-5")]
fn float_plan_objectives_exclude_nan_and_use_total_order() {
    let directory = tempfile::tempdir().unwrap();
    single_version_plan(directory.path());
    let header = PLAN_HEADER.replace(
        "model Config",
        "profile n = \"filament.value.complete/v1\";\nmodel Config",
    );
    let unit = format!(
        "{header}function Cost using n(x: Int[0,3]): Float64[nearest-even] pure {{ \
         if x = 0 then float64(bits:0x7ff8000000000001) \
         else if x = 1 then convert<Float64[nearest-even]>(\"not-a-number\") \
         else if x = 2 then float64(bits:0x0000000000000000) \
         else float64(bits:0x8000000000000000) }}\n\
         type Lengths = Int[0,3];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         minimize Cost(Reach.final.versionNumber) satisfies {{ true }};\n"
    );
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type":"float64","bits":"8000000000000000"}),
        "{value}"
    );
    assert_eq!(outcome["explored"]["states"], 10, "{value}");
    assert_eq!(outcome["explored"]["nan_objectives"], 4, "{value}");
    assert_eq!(outcome["explored"]["undefined_objectives"], 3, "{value}");
    assert_eq!(
        outcome["explored"]["nan_objectives"].as_u64().unwrap()
            + outcome["explored"]["undefined_objectives"]
                .as_u64()
                .unwrap()
            + 3,
        outcome["explored"]["states"],
        "all ten eligible nodes receive one objective evaluation: {value}"
    );
    assert_eq!(outcome["certificate"]["type"], "closure", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
}

/// Float sums evaluate in step order under their selected FloatProfile and
/// remain general objectives with closure certificates.
#[test]
#[trace("FSpec-FR-802-AC-5")]
fn float_step_sum_uses_profile_rounding_in_step_order_and_closure() {
    let directory = tempfile::tempdir().unwrap();
    single_version_plan(directory.path());
    let header = PLAN_HEADER.replace(
        "model Config",
        "profile n = \"filament.value.complete/v1\";\nmodel Config",
    );
    let unit = format!(
        "{header}type Lengths = Int[3,3];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         minimize Reach.steps.sum(s => if s.index = 0 then float64(bits:0x4341c37937e08000) \
         else if s.index = 1 then float64(bits:0xc341c37937e08000) \
         else float64(bits:0x3ff0000000000000)) satisfies {{ Reach.final.versionNumber = 3 }};\n"
    );
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type":"float64","bits":"3ff0000000000000"}),
        "{value}"
    );
    assert_eq!(outcome["certificate"]["type"], "closure", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// Supported objective families keep their exact typed outcome values and
/// produce a natively replayed, certified result.
#[test]
#[trace("FR-1010", "FSpec-FR-802-AC-3")]
fn supported_numeric_objectives_keep_their_exact_typed_values() {
    for (result_type, body, expected) in [
        ("Integer", "7", json!({"type": "integer", "value": "7"})),
        (
            "Rational[0, 3; 1, 4]",
            "rational(3,4)",
            json!({"type": "rational", "numerator": "3", "denominator": "4"}),
        ),
        (
            "Decimal[-100,100;2,2;exact]",
            "decimal(75,2)",
            json!({"type": "decimal", "coefficient": "75", "scale": "2"}),
        ),
        (
            "Quantity<s>",
            "1 s",
            json!({"type": "rational", "numerator": "1", "denominator": "1", "unit": "s"}),
        ),
    ] {
        let units = if result_type == "Quantity<s>" {
            "dimension Time;\nunit s : Time = rational(1, 1);\n"
        } else {
            ""
        };
        let header = PLAN_HEADER.replace(
            "model Config",
            "profile n = \"filament.value.complete/v1\";\nmodel Config",
        );
        let unit = format!(
            "{header}{units}function Cost using n(): {result_type} pure {{ {body} }}\n\
            type Lengths = Int[0,1];\n\
            synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
            minimize Cost() satisfies {{ Reach.length >= 1 }};\n"
        );
        let (exit, value) = plan(&unit, json!({}));
        assert_eq!(exit, 0, "{value}");
        assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
        assert_eq!(
            value["synthesis"]["objective"]["value"], expected,
            "{value}"
        );
        assert_eq!(
            value["synthesis"]["replay"]["outcome"], "reproduced",
            "{value}"
        );
        assert_eq!(value["synthesis"]["certification"], "certified", "{value}");
    }
}

/// The genuine spine model supports an optimal empty plan without enumerating
/// its broad mutable field domain.
#[test]
#[trace("TC-2860", "FR-1010-AC-1")]
fn a_genuine_spine_empty_plan_writes_the_complete_outcome() {
    let (exit, value) = spine_plan(&plan_unit("Int[0, 0]", "", "true"), json!({}));
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["format"], "filament.plan-outcome/v1", "{value}");
    assert_eq!(outcome["status"], "optimal", "{value}");
    for member in [
        "objective",
        "plan",
        "replay",
        "certificate",
        "certification",
        "explored",
        "limits",
    ] {
        assert!(outcome.get(member).is_some(), "{member}: {value}");
    }
    assert_eq!(outcome["plan"]["steps"], json!([]), "{value}");
    assert_eq!(
        outcome["plan"]["states"].as_array().map(Vec::len),
        Some(1),
        "{value}"
    );
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type":"integer", "value":"0"}),
        "{value}"
    );
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// A zero-step policy still reads the genuine spine's full initial state;
/// positive-length monitor construction has a separate explicit boundary.
#[test]
#[trace("TC-2862", "FR-1012-AC-1")]
fn a_genuine_spine_zero_step_policy_is_evaluated() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    for object in snapshot["populations"][0]["objects"]
        .as_array_mut()
        .expect("objects")
    {
        object["fields"]["versionNumber"] = json!({"integer": "3"});
    }
    std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit = plan_unit("Int[0, 0]", "", "true");
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["SomeTime"]}),
    );
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(outcome["plan"]["steps"], json!([]), "{value}");
    let states = outcome["plan"]["states"]
        .as_array()
        .expect("a reported plan");
    assert_eq!(states.len(), 1, "{value}");
    let objects = states[0]["populations"][0]["objects"]
        .as_array()
        .expect("the genuine spine population");
    assert_eq!(objects.len(), 2, "{value}");
    for object in objects {
        assert_eq!(
            object["fields"]["versionNumber"],
            json!({"type":"integer", "value":"3"}),
            "{value}"
        );
    }
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// A guarded on-each policy starts only at positions whose guard holds.
#[test]
#[trace("FSpec-TC-1953", "FSpec-FR-803-AC-1")]
fn guarded_on_each_policy_activates_only_when_its_guard_holds() {
    let unit = plan_unit("Int[1,1]", "", "true")
        .replace("temporal SomeTime", "temporal GuardedEach")
        .replace(
            "on origin { eventually holds(c.versionNumber = 3) }",
            "on each (q: Config::ConfigVersion) when (q.versionNumber > 0) { always holds(c.versionNumber > 0) }",
        );
    let (exit, value) = plan(&unit, json!({"policy":["GuardedEach"]}));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(
        value["synthesis"]["plan"]["steps"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
}

/// An unguarded on-each policy activates at the initial position, so a
/// violation there rules out every completion.
#[test]
#[trace("FSpec-TC-1953", "FSpec-FR-803-AC-1")]
fn unguarded_on_each_policy_creates_an_activation_at_each_position() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    let path = directory.path().join("planning-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let population = snapshot["populations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|population| population["population"] == "ix://example/config-version/config_history")
        .expect("config_history");
    for object in population["objects"].as_array_mut().unwrap() {
        object["fields"]["versionNumber"] = json!({"integer":"0"});
    }
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit = plan_unit("Int[0,0]", "", "true")
        .replace("temporal SomeTime", "temporal UnguardedEach")
        .replace(
            "on origin { eventually holds(c.versionNumber = 3) }",
            "on each (q: Config::ConfigVersion) { always holds(c.versionNumber > 0) }",
        );
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({"policy":["UnguardedEach"]}),
    );
    assert_eq!(exit, 10, "{value}");
    assert_eq!(value["synthesis"]["status"], "infeasible", "{value}");
    assert_eq!(
        value["synthesis"]["certificate"]["outcome"], "accepted",
        "{value}"
    );
}

/// Captures are reconstructed independently for every on-each activation and
/// every admitted instance in the snapshot order.
#[test]
#[trace("FSpec-TC-1953", "FSpec-FR-803-AC-2")]
fn on_each_captures_are_separate_by_activation_and_instance() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    let path = directory.path().join("planning-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let population = snapshot["populations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|population| population["population"] == "ix://example/config-version/config_history")
        .expect("config_history");
    let objects = population["objects"].as_array_mut().expect("objects");
    let mut first = objects[0].clone();
    let mut second = objects[1].clone();
    first["fields"]["versionNumber"] = json!({"integer":"1"});
    second["fields"]["versionNumber"] = json!({"integer":"0"});
    *objects = vec![first, second];
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();

    let unit = plan_unit("Int[1,1]", "", "true")
        .replace("temporal SomeTime", "temporal CapturedEach")
        .replace(
            "on origin { eventually holds(c.versionNumber = 3) }",
            "on each (q: Config::ConfigVersion) { capture start: Int[0,3] = c.versionNumber; eventually holds(c.versionNumber = start) }",
        );
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({"policy":["CapturedEach"]}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(
        value["synthesis"]["replay"]["outcome"], "reproduced",
        "{value}"
    );
    assert_eq!(value["synthesis"]["certification"], "certified", "{value}");
}

/// Bounded deadlines beyond the plan's last step are evaluated on terminal
/// stutter and retain the native replay and certificate.
#[test]
#[trace("FSpec-TC-1953", "FSpec-FR-803-AC-3")]
fn bounded_policy_deadline_reads_terminal_stutter() {
    let unit = plan_unit("Int[1,1]", "", "true")
        .replace("temporal SomeTime", "temporal TailDeadline")
        .replace(
            "on origin { eventually holds(c.versionNumber = 3) }",
            "on origin { always[0,4] holds(c.versionNumber >= 0) }",
        );
    let (exit, value) = plan(&unit, json!({"policy":["TailDeadline"]}));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(
        value["synthesis"]["replay"]["outcome"], "reproduced",
        "{value}"
    );
    assert_eq!(value["synthesis"]["certification"], "certified", "{value}");
}

/// One step exposes its exact argument values and adjacent states to the
/// checked goal, then reports the same invocation and states after replay.
#[test]
#[trace("FSpec-FR-800")]
fn a_plan_goal_reads_finite_arguments_and_step_before_and_after() {
    const MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "example/config-version";
type Amount = Int[0,3];
object ConfigVersion {
  versionNumber: Amount;
  parent: ConfigVersion?;
  operation assign(amount: Amount, accepted: Boolean): Boolean modifies self.versionNumber;
}
object Other { operation aardvark(): Boolean; }
population config_history: ConfigVersion;
"#;
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    std::fs::write(
        directory.path().join("argument-model.semantic-ir.json"),
        crate::support::plan_model::compile(MODEL),
    )
    .unwrap();
    let path = directory.path().join("planning-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"]
        .as_array_mut()
        .expect("objects")
        .truncate(1);
    std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
profile g = "filament.state.graph/v1";
model Config = "example/config-version";
post Assigned using g on Config::ConfigVersion::assign { self.versionNumber = amount }
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies {
  Reach.length = 1 and forall(s in Reach.steps:
    s.index = 0 and s.operation = Config::Op::assign
    and s.receiver = s.receiver
    and present(s.outcome_ordinal) and value(s.outcome_ordinal) = 0
    and present(s.arguments.amount) and value(s.arguments.amount) = 3
    and present(s.arguments.accepted) and value(s.arguments.accepted)
    and s.before.versionNumber = 1 and s.after.versionNumber = 3)
};
"#;
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "argument-model.semantic-ir.json",
        "planning-initial.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        outcome["plan"]["steps"],
        json!([{"index":0,"operation":"assign", "receiver":{"type":"reference", "identity":"726f6f74", "object_type":{"original":{"package":"example/config-version","node":"ix://example/config-version/ConfigVersion"},"owner_effective_type":null}, "universe":{"package":"example/config-version","path":["model","object_type","ix://example/config-version/ConfigVersion"],"ordinal":0}}, "outcome_ordinal":0, "arguments":[{"parameter":"amount","value":{"type":"integer","value":"3"}}, {"parameter":"accepted","value":{"type":"boolean","value":true}}]}]),
        "{value}"
    );
    let states = outcome["plan"]["states"].as_array().expect("plan states");
    assert_eq!(states.len(), 2, "{value}");
    for (state, version) in states.iter().zip(["1", "3"]) {
        assert_eq!(
            state["populations"][0]["objects"][0]["fields"]["versionNumber"],
            json!({"type":"integer", "value":version}),
            "{value}"
        );
    }
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// Strict member defects win over unreadable source, before the compiler runs.
#[test]
#[trace("FSpec-FR-823-AC-4")]
fn malformed_plan_members_refuse_before_source_compilation() {
    for (member, pointer, cause) in [
        (
            json!({"engines":[]}),
            "/request/synthesis/engines",
            "unknown-member",
        ),
        (
            json!({"limits":{"max_work":0}}),
            "/request/synthesis/limits/max_work",
            "invalid-value",
        ),
        (
            json!({"policy":7}),
            "/request/synthesis/policy",
            "wrong-value-kind",
        ),
    ] {
        let (exit, value) = plan("this is not an FSL unit", member);
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["code"], "invalid_runtime_input", "{value}");
        assert_eq!(value["cause"], cause, "{value}");
        names(&value, pointer);
    }
}

/// The selected model-object grammar requires its initial snapshot regardless
/// of whether other plan-only members are present.
#[test]
fn a_plan_without_initial_refuses_its_missing_snapshot() {
    let unit = plan_unit("Int[0,0]", "", "true");
    for synthesis in [
        json!({"declaration":"Reach"}),
        json!({"declaration":"Reach", "policy":[]}),
        json!({"declaration":"Reach", "limits":{"max_states":1}}),
    ] {
        let (exit, value) = run(&unit, true, ("synthesis", synthesis));
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["code"], "invalid_runtime_input", "{value}");
        assert_eq!(value["cause"], "missing-member", "{value}");
        names(&value, "/request/synthesis/initial");
    }
}

/// FR-1012 policy admission requires each overlapping population's initial
/// evidence before plan search, preserving the snapshot refusal at `initial`.
#[test]
#[trace(
    "TC-2860",
    "FR-1012-AC-12",
    "FR-1012-AC-13",
    "FR-1013-AC-3",
    "FSpec-FR-806-AC-7",
    "FSpec-FR-803-AC-11"
)]
fn a_policy_over_an_omitted_or_incomplete_population_refuses_at_initial() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let bytes = std::fs::read(&path).unwrap();
    let initial: Value = serde_json::from_slice(&bytes).unwrap();
    let population = format!("ix://{}/config_history", spine::PACKAGE_IDENTITY);

    let mut omitted: Value = initial.clone();
    omitted["populations"]
        .as_array_mut()
        .expect("population records")
        .retain(|row| row["population"] != population);

    let mut incomplete = initial;
    let row = incomplete["populations"]
        .as_array_mut()
        .expect("population records")
        .iter_mut()
        .find(|row| row["population"] == population)
        .expect("config_history row");
    row["complete"] = json!(false);

    let unit = plan_unit("Int[0,1]", "", "Reach.length >= 1").replace(
        "synthesis Reach",
        r#"temporal NeverFour using v over (c: Config::ConfigVersion) clock "model-steps" on origin { always holds(c.versionNumber != 4) }
synthesis Reach"#,
    );
    for (snapshot, cause) in [
        (omitted.clone(), "missing-required-artifact"),
        (incomplete.clone(), "incomplete-scope"),
    ] {
        std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        let (exit, value) = plan_in(
            directory.path(),
            &unit,
            "spine-model.semantic-ir.json",
            "spine-initial.json",
            json!({"policy":[if cause == "incomplete-scope" { "MissingPolicy" } else { "NeverFour" }], "limits":{"max_states":1}}),
        );
        assert_eq!(exit, 22, "{value}");
        assert_eq!(value["code"], "incomplete_population", "{value}");
        assert_eq!(value["cause"], cause, "{value}");
        assert_eq!(
            value["details"]["fields"]["population"], population,
            "{value}"
        );
        names(&value, "/request/synthesis/initial");
        assert!(value.get("synthesis").is_none(), "{value}");
    }

    std::fs::write(&path, serde_json::to_vec(&incomplete).unwrap()).unwrap();
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["NeverFour"], "limits":{"max_states":1}}),
    );
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["code"], "incomplete_population", "{value}");
    assert_eq!(value["cause"], "incomplete-scope", "{value}");
    assert_eq!(
        value["details"]["fields"]["population"], population,
        "{value}"
    );
    names(&value, "/request/synthesis/initial");
    assert!(value.get("synthesis").is_none(), "{value}");

    let braking = BRAKING
        .split_once("hybrid Braking")
        .expect("the hybrid declaration follows its profile")
        .1;
    let wrong_over_unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.temporal.infinite-trace/v1\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         model Config = \"example/config-version\";\n\
         type Lengths = Int[0,1];\n\
         hybrid Braking{braking}\n\
         temporal NeverFour using v over (c: Config::ConfigVersion) clock \"model-steps\" on origin {{ always holds(c.versionNumber != 4) }}\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies {{ true }};\n"
    );
    let (exit, value) = plan_in(
        directory.path(),
        &wrong_over_unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["SlowEnough"], "limits":{"max_states":1}}),
    );
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["code"], "incomplete_population", "{value}");
    assert_eq!(value["cause"], "incomplete-scope", "{value}");
    names(&value, "/request/synthesis/initial");
    assert!(value.get("synthesis").is_none(), "{value}");

    std::fs::write(&path, serde_json::to_vec(&omitted).unwrap()).unwrap();
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["NeverFour", "MissingPolicy"], "limits":{"max_states":1}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "missing_declaration", "{value}");
    assert_eq!(value["cause"], "missing-name", "{value}");
    names(&value, "/request/synthesis/policy/1");
    assert!(value.get("synthesis").is_none(), "{value}");
}

/// Two populations overlap the policy's type and their initial records hold
/// one key under two types: the request is refused, and no plan is written.
#[test]
#[trace("TC-2860", "FR-1012-AC-14", "FR-125-AC-13")]
fn a_policy_over_one_key_with_two_types_refuses_at_initial() {
    const MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "example/config-version";
type VersionNumber = Int[0, 3];
object ConfigVersion {
  versionNumber: VersionNumber;
  parent: ConfigVersion?;
  operation attemptUpdate(): Boolean modifies self.versionNumber;
}
object Draft extends ConfigVersion {}
population config_history: ConfigVersion;
population drafts: Draft;
"#;
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    std::fs::write(
        directory.path().join("planning-model.semantic-ir.json"),
        crate::support::plan_model::compile(MODEL),
    )
    .unwrap();
    let path = directory.path().join("planning-initial.json");
    let mut initial: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let history = format!("ix://{}/config_history", spine::PACKAGE_IDENTITY);
    let populations = initial["populations"].as_array_mut().expect("populations");
    let mut drafts = populations
        .iter()
        .find(|row| row["population"] == history)
        .expect("config_history row")
        .clone();
    drafts["population"] = json!(format!("ix://{}/drafts", spine::PACKAGE_IDENTITY));
    let mut draft = drafts["objects"][0].clone();
    let key = draft["key"].as_str().expect("a key").to_owned();
    let base = draft["type"].as_str().expect("a type").to_owned();
    draft["type"] = json!(base.replace("ConfigVersion", "Draft"));
    drafts["objects"] = json!([draft]);
    populations.push(drafts);
    std::fs::write(&path, serde_json::to_vec(&initial).unwrap()).unwrap();

    let unit = plan_unit("Int[0,1]", "", "Reach.length >= 0").replace(
        "synthesis Reach",
        r#"temporal NeverThree using v over (c: Config::ConfigVersion) clock "model-steps" on origin { always holds(c.versionNumber != 3) }
synthesis Reach"#,
    );
    let (exit, value) = plan_in(
        directory.path(),
        &unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({"policy":["NeverThree"]}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_runtime_input", "{value}");
    assert_eq!(value["cause"], "conflicting-identity", "{value}");
    assert_eq!(value["details"]["fields"]["key"], key, "{value}");
    let mut types = ["first_type", "second_type"].map(|field| {
        let node = value["details"]["fields"][field].as_str().unwrap_or("");
        node.rsplit('/').next().unwrap_or("").to_owned()
    });
    types.sort();
    assert_eq!(types, ["ConfigVersion", "Draft"], "{value}");
    names(&value, "/request/synthesis/initial");
    assert!(value.get("synthesis").is_none(), "{value}");
}

/// The genuine spine type domain stays intact. A single admitted receiver
/// and an authored unchanged postcondition make its one-step case finite
/// without raising any request budget.
#[test]
#[trace("TC-2860", "FR-1010-AC-3")]
fn genuine_spine_outcomes_preserve_status_members_and_typed_objective() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"]
        .as_array_mut()
        .expect("objects")
        .truncate(1);
    std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let header = PLAN_HEADER
        .split_once("post VersionAdvances")
        .expect("the header precedes its contract")
        .0;
    let unit = |domain: &str| {
        format!(
            "{header}post Unchanged using g on Config::ConfigVersion::attemptUpdate {{ self.versionNumber = pre(self.versionNumber) }}\n\
        type Lengths = {domain};\n\
        synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies {{ Reach.length >= 1 }};\n"
        )
    };
    let (exit, value) = plan_in(
        directory.path(),
        &unit("Int[0,0]"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({}),
    );
    assert_eq!(exit, 10, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "infeasible", "{value}");
    assert_eq!(
        outcome["objective"],
        json!({"direction":"minimize", "expression":"length", "value":null}),
        "{value}"
    );
    for member in ["plan", "replay", "bound"] {
        assert!(
            outcome.get(member).is_some_and(Value::is_null),
            "{member}: {value}"
        );
    }
    let (exit, value) = plan_in(
        directory.path(),
        &unit("Int[0,1]"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(
        value["synthesis"]["objective"]["value"],
        json!({"type":"integer", "value":"1"}),
        "{value}"
    );
    assert_eq!(
        value["synthesis"]["replay"]["outcome"], "reproduced",
        "{value}"
    );
    assert_eq!(value["synthesis"]["certification"], "certified", "{value}");
    let (exit, value) = plan_in(
        directory.path(),
        &unit("Int[0,1]"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"engines":[]}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_runtime_input", "{value}");
    assert_eq!(value["cause"], "unknown-member", "{value}");
    names(&value, "/request/synthesis/engines");
}

/// FR-1010 writes the whole no-instance plan document with zero exploration.
#[test]
#[trace("TC-2860", "FR-1010-AC-4", "FR-1012-AC-11", "FSpec-FR-803-AC-6")]
fn a_plan_policy_with_no_admitted_instance_is_inconclusive() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"] = json!([]);
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();

    let (exit, value) = plan_in(
        directory.path(),
        &plan_unit("Int[0,0]", "", "true"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["SomeTime"], "limits":{
            "max_states":1, "max_work":1, "max_certificate_entries":1,
            "max_check_work":1, "max_state_key_bytes":1
        }}),
    );

    assert_eq!(exit, 22, "{value}");
    assert_eq!(
        value["synthesis"],
        json!({
            "format":"filament.plan-outcome/v1",
            "package":"test:w21:unit.native",
            "declaration":"Reach",
            "status":"inconclusive",
            "objective":{"direction":"minimize", "expression":"length", "value":null},
            "plan":null,
            "replay":null,
            "certificate":null,
            "certification":null,
            "bound":null,
            "explored":{"states":0, "work":0, "nan_objectives":0, "undefined_objectives":0},
            "limits":{
                "plan_search.max_states":1,
                "plan_search.max_work":1,
                "plan_search.max_certificate_entries":1,
                "plan_search.max_check_work":1,
                "plan_search.max_state_key_bytes":1
            },
            "cause":{"type":"no-instance"}
        }),
        "the plan document and exit are the hand-written FR-805 no-instance result"
    );
}

/// FR-1012-AC-11: with no requested policy, an empty population is not the
/// no-instance condition; the goal `true` holds of the empty plan.
#[test]
#[trace("TC-2862", "FR-1012-AC-11", "FSpec-FR-803-AC-6")]
fn an_empty_policy_list_over_an_empty_population_is_not_no_instance() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"] = json!([]);
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();

    let (exit, value) = plan_in(
        directory.path(),
        &plan_unit("Int[0,0]", "", "true"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":[]}),
    );

    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(value["synthesis"]["cause"], Value::Null, "{value}");
}

/// Resolve every requested policy before deciding that an empty policy
/// population has no instance.
#[test]
#[trace("TC-2860", "FR-1013-AC-2", "FSpec-FR-803-AC-10")]
fn an_unknown_later_policy_refuses_before_no_instance() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    snapshot["populations"][0]["objects"] = json!([]);
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();

    let (exit, value) = plan_in(
        directory.path(),
        &plan_unit("Int[0,0]", "", "true"),
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["SomeTime", "MissingPolicy"]}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "missing_declaration", "{value}");
    assert_eq!(value["cause"], "missing-name", "{value}");
    names(&value, "/request/synthesis/policy/1");
    assert!(value.get("synthesis").is_none(), "{value}");
}

/// Policy instances follow the snapshot list order, and max_work is charged
/// once for the clause even when its second instance decides the result.
#[test]
#[trace("TC-2862", "FR-1012-AC-10", "FSpec-TC-1953", "FSpec-FR-803-AC-8")]
fn policy_metering_uses_clause_work_and_ordered_instance_visits() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    const MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "example/config-version";
type VersionNumber = Int[0,5];
object ConfigVersion {
  versionNumber: VersionNumber;
  operation attemptUpdate(): Boolean modifies self.versionNumber;
}
population config_history: ConfigVersion;
"#;
    std::fs::write(
        directory.path().join("spine-model.semantic-ir.json"),
        crate::support::plan_model::compile(MODEL),
    )
    .unwrap();
    crate::support::plan_model::write_initial(directory.path(), "spine-initial.json");
    let path = directory.path().join("spine-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let (first, second) = {
        let population = snapshot["populations"]
            .as_array_mut()
            .expect("population records")
            .iter_mut()
            .find(|row| {
                row["population"] == format!("ix://{}/config_history", spine::PACKAGE_IDENTITY)
            })
            .expect("config_history population");
        let objects = population["objects"].as_array_mut().expect("objects");
        assert!(objects.len() >= 2, "the fixture starts with two objects");
        let mut first = objects[0].clone();
        let mut second = objects[1].clone();
        first["fields"].as_object_mut().unwrap().remove("parent");
        second["fields"].as_object_mut().unwrap().remove("parent");
        first["key"] = json!("b");
        first["fields"]["versionNumber"] = json!({"integer":"0"});
        second["key"] = json!("a");
        second["fields"]["versionNumber"] = json!({"integer":"0"});
        *objects = vec![first.clone(), second.clone()];
        (first, second)
    };

    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
profile g = "filament.model.complete/v1";
model Config = "example/config-version";
post VersionAdvances using g on Config::ConfigVersion::attemptUpdate { result implies self.versionNumber = pre(self.versionNumber) }
type Lengths = Int[0,0];
pre NeverUpdate using v on Config::ConfigVersion::attemptUpdate { false }
temporal NeverFour using v over (c: Config::ConfigVersion) clock "model-steps" on origin { always holds(c.versionNumber < 4) }
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#;
    for (second_value, settings, status, exit_expected, states, work) in [
        (0, json!({"policy":["NeverFour"]}), "optimal", 0, 1, 3),
        (4, json!({"policy":["NeverFour"]}), "infeasible", 10, 1, 1),
        (
            0,
            json!({"policy":["NeverFour"], "limits":{"max_work":1}}),
            "incomplete",
            22,
            1,
            1,
        ),
    ] {
        let mut current = snapshot.clone();
        let population = current["populations"]
            .as_array_mut()
            .expect("population records")
            .iter_mut()
            .find(|row| {
                row["population"] == format!("ix://{}/config_history", spine::PACKAGE_IDENTITY)
            })
            .expect("config_history population");
        let mut current_second = second.clone();
        current_second["fields"]["versionNumber"] = json!({"integer":second_value.to_string()});
        population["objects"] = json!([first.clone(), current_second]);
        std::fs::write(&path, serde_json::to_vec(&current).unwrap()).unwrap();
        let (exit, value) = plan_in(
            directory.path(),
            unit,
            "spine-model.semantic-ir.json",
            "spine-initial.json",
            settings,
        );
        assert_eq!(exit, exit_expected, "{value}");
        assert_eq!(value["synthesis"]["status"], status, "{value}");
        assert_eq!(value["synthesis"]["explored"]["states"], states, "{value}");
        assert_eq!(value["synthesis"]["explored"]["work"], work, "{value}");
    }

    let mut limited = snapshot;
    let population = limited["populations"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["population"] == format!("ix://{}/config_history", spine::PACKAGE_IDENTITY))
        .expect("config_history population");
    let mut decisive = second;
    decisive["fields"]["versionNumber"] = json!({"integer":"4"});
    population["objects"] = json!([first, decisive]);
    std::fs::write(&path, serde_json::to_vec(&limited).unwrap()).unwrap();
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "spine-model.semantic-ir.json",
        "spine-initial.json",
        json!({"policy":["NeverFour"], "accounting":{"work_units":1}}),
    );
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
    assert_eq!(
        value["synthesis"]["cause"]["setting"], "accounting.work_units",
        "{value}"
    );
}

/// Operation contracts and state invariants consume the same accounting
/// session as goal evaluation, including before the first eligible goal.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-2")]
fn model_operations_and_invariants_share_the_request_accounting_meter() {
    for invariant in [
        "",
        "invariant Nonnegative using g on Config::ConfigVersion at current { self.versionNumber >= 0 }\n",
    ] {
        let unit = plan_unit("Int[1,1]", "", "true") + invariant;
        let (exit, value) = plan(&unit, json!({}));
        assert_eq!(exit, 0, "{value}");
        assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
        assert_eq!(
            value["synthesis"]["replay"]["outcome"], "reproduced",
            "{value}"
        );
        let (exit, value) = plan(&unit, json!({"accounting":{"work_units":1}}));
        assert_eq!(exit, 22, "{value}");
        assert_eq!(value["synthesis"]["status"], "incomplete", "{value}");
        assert_eq!(
            value["synthesis"]["cause"]["setting"], "accounting.work_units",
            "{value}"
        );
        assert!(value["synthesis"]["certificate"].is_null(), "{value}");
    }
}

/// An ambiguous multi-object inline projection is a capability refusal,
/// never a certified no-goal verdict caused by a fabricated undefined value.
#[test]
#[trace("FSpec-FR-800")]
fn ambiguous_multi_object_plan_projections_refuse_before_search() {
    for (objective, goal) in [
        ("", "Reach.final.versionNumber = 3"),
        ("minimize Reach.final.versionNumber", "true"),
    ] {
        let (exit, value) = plan(
            &plan_unit("Int[0,1]", objective, goal),
            json!({"limits":{"max_work":1}}),
        );
        assert_eq!(exit, 21, "{value}");
        assert_eq!(value["code"], "unsupported_construct", "{value}");
        assert_eq!(value["cause"], "not-yet-implemented", "{value}");
        names(&value, "ambiguous grammar-object state-field projection");
        assert!(value.get("synthesis").is_none(), "{value}");
    }
}

/// Unbounded domains retain their projection refusal and authored domain
/// locus; a negative finite domain remains a typing refusal.
#[test]
#[trace("FSpec-FR-806-AC-1")]
fn an_unbounded_plan_domain_names_its_unbounded_extent() {
    let unit = plan_unit("Integer", "", "true");
    let (exit, value) = plan(&unit, json!({}));
    assert_eq!(exit, 21, "{value}");
    assert_eq!(value["code"], "unsupported_projection", "{value}");
    assert_eq!(value["cause"], "unbounded-extent", "{value}");
    let at = unit.rfind("domain Lengths").expect("domain name") + "domain ".len();
    assert_eq!(value["details"]["span"]["start"]["byte"], at, "{value}");
    assert_eq!(
        value["details"]["span"]["end"]["byte"],
        at + "Lengths".len(),
        "{value}"
    );
}

/// A runtime's internal argument/frame enumeration cannot preempt the
/// canonical apply/admit/goal charge order or discard its admitted prefix.
#[test]
#[trace("FR-1011-AC-1", "FSpec-FR-801", "FSpec-FR-804-AC-4")]
fn source_step_expansion_preserves_the_canonical_work_prefix() {
    let unit = plan_unit("Int[1,1]", "", "true");
    for (work, states, expected_plan) in [(1, 2, false), (3, 3, true)] {
        let (exit, value) = plan(&unit, json!({"limits":{"max_work":work}}));
        let (repeat_exit, repeat) = plan(&unit, json!({"limits":{"max_work":work}}));
        assert_eq!(repeat_exit, exit, "{repeat}");
        assert_eq!(
            repeat.to_string(),
            value.to_string(),
            "canonical prefix outcomes are deterministic"
        );
        assert_eq!(exit, 22, "{value}");
        let outcome = &value["synthesis"];
        assert_eq!(outcome["status"], "incomplete", "{value}");
        assert_eq!(
            outcome["cause"]["setting"], "plan_search.max_work",
            "{value}"
        );
        assert_eq!(outcome["explored"]["work"], work, "{value}");
        assert_eq!(outcome["explored"]["states"], states, "{value}");
        assert_eq!(!outcome["plan"].is_null(), expected_plan, "{value}");
        if expected_plan {
            assert_eq!(
                outcome["objective"]["value"],
                json!({"type":"integer","value":"1"}),
                "{value}"
            );
            assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
        }
    }
}

/// The retained native outcome sequence has its own per-value size bound;
/// it is denied before a partial invocation can admit search nodes.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-2")]
fn a_native_outcome_collection_stop_names_its_evaluation_limit() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    let model = r#"language "ix:native" edition "1-draft";
domain "example/config-version";
object ConfigVersion {
  versionNumber: Int[0,1];
  operation choose(): Boolean modifies self.versionNumber;
}
population config_history: ConfigVersion;
"#;
    std::fs::write(
        directory
            .path()
            .join("retained-outcomes-model.semantic-ir.json"),
        crate::support::plan_model::compile(model),
    )
    .unwrap();
    let path = directory.path().join("planning-initial.json");
    let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let objects = snapshot["populations"][0]["objects"]
        .as_array_mut()
        .unwrap();
    objects.truncate(1);
    objects[0]["fields"] = json!({"versionNumber":{"integer":"0"}});
    std::fs::write(&path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#;
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "retained-outcomes-model.semantic-ir.json",
        "planning-initial.json",
        json!({"accounting":{"value_occurrences":6}}),
    );
    assert_eq!(exit, 22, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "incomplete", "{value}");
    assert_eq!(
        outcome["cause"],
        json!({"type":"limit-reached", "limit":"value_occurrences", "value":6, "setting":"accounting.value_occurrences"}),
        "{value}"
    );
    assert_eq!(outcome["explored"]["states"], 1, "{value}");
    assert_eq!(outcome["explored"]["work"], 1, "{value}");
    assert!(outcome["plan"].is_null(), "{value}");
}

/// An unbounded result constrained only by a lower bound is refused before
/// search, at the source predicate that cannot prove a finite candidate set.
#[test]
#[trace("FSpec-FR-806-AC-9")]
fn unsupported_unbounded_integer_result_without_finite_fragment_refuses_before_search() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../examples/config-version/model.semantic-ir.json"
    ))
    .unwrap();
    let owner = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
        .unwrap();
    owner["operations"][0]["returns"]["typeRef"] = json!("ix://filament/native/Integer");
    std::fs::write(
        directory
            .path()
            .join("numeric-result-model.semantic-ir.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
post Nonnegative using v on Config::ConfigVersion::attemptUpdate { result >= 0 }
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#;
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "numeric-result-model.semantic-ir.json",
        "planning-initial.json",
        json!({"limits":{"max_work":1}}),
    );
    assert_eq!(exit, 21, "{value}");
    assert_eq!(value["code"], "unsupported_construct", "{value}");
    assert_eq!(value["cause"], "not-yet-implemented", "{value}");
    assert_eq!(
        value["details"]["feature"],
        "finite native plan result-set generation for non-enumerable result types",
        "{value}"
    );
    assert_eq!(value["details"]["declaration"], "Reach", "{value}");
    assert_eq!(
        value["details"]["profile"], "filament.temporal.infinite-trace/v1",
        "{value}"
    );
    assert_eq!(value["details"]["path"], "unit.native", "{value}");
    assert_eq!(
        value["details"]["span"]["start"]["byte"],
        unit.find("result >= 0").unwrap(),
        "{value}"
    );
    assert!(value.get("synthesis").is_none(), "{value}");
}

fn numeric_result_model(family: &str) -> Value {
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../examples/config-version/model.semantic-ir.json"
    ))
    .unwrap();
    let result_ref = if family == "Float" {
        "ix://filament/native/Float32".to_owned()
    } else {
        let identity = "ix://example/config-version/Reply";
        let origin = json!({"generated":{"generatorIdentity":identity,"generatorVersion":"1.0.0","inputIdentities":[identity]}});
        let constraints = if family == "Rational" {
            [("minNumerator",0), ("maxNumerator",1), ("minDenominator",1), ("maxDenominator",2)].into_iter().map(|(keyword, value)| json!({
                    "identity":format!("{identity}/constraints/{keyword}"), "keyword":keyword,
                    "operands":{"value":value}, "appliesTo":identity, "diagnosticCode":format!("bound.{keyword}"), "origin":origin.clone()
                })).collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        let mut declaration = json!({"identity":identity,"displayName":"Reply", "kind":{"module":"example/config-version","name":"value_type"}, "roles":[], "origin":origin, "extensions":[], "unknownPolicy":"reject", "scalar":family.to_ascii_lowercase(), "constraints":constraints});
        if family == "Decimal" {
            declaration["decimal"] = json!({"precision":2,"scale":1});
        }
        model["types"].as_array_mut().unwrap().push(declaration);
        identity.to_owned()
    };
    let owner = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
        .unwrap();
    owner["operations"][0]["returns"]["typeRef"] = json!(result_ref);
    model
}

const NUMERIC_RESULT_PLAN: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies { true };
"#;

/// Native result-domain capability is checked before a search budget can
/// produce an incomplete or infeasible verdict for a non-enumerable family.
#[test]
fn unsupported_native_result_domains_refuse_before_plan_search() {
    for family in ["Float", "Decimal"] {
        let directory = tempfile::tempdir().unwrap();
        crate::support::plan_model::write(directory.path());
        let model = numeric_result_model(family);
        std::fs::write(
            directory
                .path()
                .join("numeric-result-model.semantic-ir.json"),
            serde_json::to_vec(&model).unwrap(),
        )
        .unwrap();
        let (exit, value) = plan_in(
            directory.path(),
            NUMERIC_RESULT_PLAN,
            "numeric-result-model.semantic-ir.json",
            "planning-initial.json",
            json!({"limits":{"max_work":1}}),
        );
        assert_eq!(exit, 21, "{value}");
        assert_eq!(value["code"], "unsupported_construct", "{value}");
        assert_eq!(value["cause"], "not-yet-implemented", "{value}");
        names(&value, "attemptUpdate");
        names(&value, family);
        names(&value, "result");
        assert_eq!(value["details"]["path"], "unit.native", "{value}");
        assert!(value.get("synthesis").is_none(), "{value}");
    }
}

#[trace("FR-056-AC-2", "FR-260-AC-6")]
#[test]
fn a_result_outside_the_producer_vocabulary_refuses_before_planning() {
    let directory = tempfile::tempdir().unwrap();
    crate::support::plan_model::write(directory.path());
    let admitted = serde_json::to_vec(&numeric_result_model("Rational")).unwrap();
    fsl_model_intake::parse_document(&admitted, fsl_foundation::IntakeLimits::default())
        .expect("the producer vocabulary admits the authored Rational declaration");
    let bytes = serde_json::to_vec(&numeric_result_model("Complex")).unwrap();
    let refused = fsl_model_intake::parse_document(&bytes, fsl_foundation::IntakeLimits::default())
        .expect_err("Complex is outside the producer's closed scalar vocabulary");
    assert_eq!(refused.code, fsl_foundation::Code::InvalidModelBinding);
    assert!(
        matches!(
            &refused.cause,
            fsl_semantics::model::refusal::ModelRefusalCause::IntakeMalformedDeclaration {
                node,
                member,
                artifact: None,
                span: None,
            } if node == "ix://example/config-version/Reply"
                && member.to_string() == "TypeDefinition.scalar"
        ),
        "{refused:?}"
    );
    assert!(refused.detail.contains("/ir/types/2/scalar"), "{refused:?}");
    assert!(
        refused.detail.contains("ix://example/config-version/Reply"),
        "{refused:?}"
    );
    std::fs::write(
        directory
            .path()
            .join("numeric-result-model.semantic-ir.json"),
        bytes,
    )
    .unwrap();
    let (exit, value) = plan_in(
        directory.path(),
        NUMERIC_RESULT_PLAN,
        "numeric-result-model.semantic-ir.json",
        "planning-initial.json",
        json!({"limits":{"max_work":1}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert!(
        value["message"]
            .as_str()
            .expect("host diagnostic")
            .contains("/ir/types/2/scalar"),
        "{value}"
    );
    assert!(value.get("synthesis").is_none(), "{value}");
}

/// An equality conjunct proves a complete finite result set; the full
/// postcondition, replay and closure checker all consume that candidate.
#[test]
#[trace("FSpec-FR-804-AC-7")]
fn non_enumerable_integer_result_uses_complete_finite_contract_candidate() {
    let directory = tempfile::tempdir().unwrap();
    single_version_plan(directory.path());
    let model_path = directory.path().join("planning-model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
    let owner = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
        .unwrap();
    owner["operations"][0]["returns"]["typeRef"] = json!("ix://filament/native/Integer");
    std::fs::write(&model_path, serde_json::to_vec(&model).unwrap()).unwrap();

    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
profile g = "filament.model.complete/v1";
model Config = "example/config-version";
post ResultTwo using g on Config::ConfigVersion::attemptUpdate {
  result = 2 and self.versionNumber = pre(self.versionNumber)
}
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths
  minimize Reach.length satisfies { Reach.final.versionNumber = 0 };
"#;
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({}),
    );
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type":"integer","value":"1"}),
        "{value}"
    );
    assert_eq!(
        outcome["plan"]["states"][1]["populations"][0]["objects"][0]["fields"]["versionNumber"]
            ["value"],
        "0",
        "{value}"
    );
    assert!(
        outcome["plan"]["steps"][0].get("outcome_ordinal").is_none(),
        "{value}"
    );
    assert_eq!(outcome["replay"]["outcome"], "reproduced", "{value}");
    assert_eq!(outcome["certificate"]["type"], "potential", "{value}");
    assert_eq!(outcome["certificate"]["outcome"], "accepted", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
}

/// Native Float operation arguments retain the model slot's scalar identity
/// in the emitted precondition capture.
#[test]
#[trace("FR-569-AC-12", "FSpec-FR-610-AC-5")]
fn float32_and_float64_operation_argument_slots_admit() {
    for width in ["Float32", "Float64"] {
        let directory = tempfile::tempdir().unwrap();
        single_version_plan(directory.path());
        let model = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             domain \"example/config-version\";\n\
             type VersionNumber = Int[0, 3];\n\
             object ConfigVersion {{\n\
               versionNumber: VersionNumber;\n\
               parent: ConfigVersion?;\n\
             operation attemptUpdate(amount: {width}): Boolean modifies self.versionNumber;\n\
             }}\n\
             population config_history: ConfigVersion;\n"
        );
        std::fs::write(
            directory.path().join("planning-model.semantic-ir.json"),
            crate::support::plan_model::compile(&model),
        )
        .unwrap();
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile g = \"filament.model.complete/v1\";\n\
             model Config = \"example/config-version\";\n\
             pre FloatArgument using g on Config::ConfigVersion::attemptUpdate {{ true }}\n"
        );
        std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
        let request = json!({"format":"native-compile/1","request":{
            "models":[{"format":"semantic-ir/2.0.0","source":source("planning-model.semantic-ir.json")}],
            "program":{"source":source("unit.native")}
        }});
        let request_path = directory.path().join("compile.json");
        std::fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        let compiled = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
            &request_path,
        ))
        .unwrap_or_else(|error| panic!("{width}: {}", error.value().unwrap()));
        let package: Value = serde_json::from_slice(compiled.package_bytes()).unwrap();
        let parameter = package["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| {
                node["node_tag"] == "value"
                    && node["semantic_form"] == "parameter"
                    && node["node_id"]["path"].to_string().contains("amount")
            })
            .unwrap_or_else(|| panic!("{width}: amount parameter node missing"));
        assert_eq!(
            parameter["semantic_type"]["path"],
            json!(["scalar_type", width.to_lowercase()]),
            "{width}: {parameter}"
        );
    }
}

/// Float result outcomes are admitted by bit identity and ordered before a
/// length objective can interpret any selected result as an objective value.
#[test]
#[trace("FSpec-FR-804-AC-6", "FSpec-FR-804-AC-9")]
fn float32_and_float64_native_result_order_uses_bit_identity() {
    for (result_type, literal, bit_patterns) in [
        (
            "Float32",
            "float32",
            vec!["80000000", "00000000", "7fc00001", "7fc00002"],
        ),
        (
            "Float64",
            "float64",
            vec![
                "8000000000000000",
                "0000000000000000",
                "7ff8000000000001",
                "7ff8000000000002",
            ],
        ),
    ] {
        let directory = tempfile::tempdir().unwrap();
        single_version_plan(directory.path());
        let model_path = directory.path().join("planning-model.semantic-ir.json");
        let mut model: Value =
            serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
        let owner = model["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
            .unwrap();
        owner["operations"][0]["returns"]["typeRef"] =
            json!(format!("ix://filament/native/{result_type}"));
        std::fs::write(&model_path, serde_json::to_vec(&model).unwrap()).unwrap();

        let finite_results = format!(
            "filament::value::ieee::bitIdentical(result, {literal}(bits: 0x{})) or \
             filament::value::ieee::bitIdentical(result, {literal}(bits: 0x{})) or \
             filament::value::ieee::bitIdentical(result, {literal}(bits: 0x{})) or \
             filament::value::ieee::bitIdentical(result, {literal}(bits: 0x{}))",
            bit_patterns[0], bit_patterns[1], bit_patterns[2], bit_patterns[3]
        );
        let mut observed_nan_ordinals = Vec::new();
        // Keep all four outcomes; only the selected NaN reaches the goal state.
        for (nan_index, expected_ordinal) in [(2, 2), (3, 3)] {
            let selected_nan = bit_patterns[nan_index];
            let unit = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.temporal.infinite-trace/v1\";\n\
                 profile g = \"filament.model.complete/v1\";\n\
                 profile n = \"filament.value.complete/v1\";\n\
                 model Config = \"example/config-version\";\n\
                 post FiniteResults using n on Config::ConfigVersion::attemptUpdate {{ {finite_results} }}\n\
                 post SelectNaN using g on Config::ConfigVersion::attemptUpdate {{ if filament::value::ieee::bitIdentical(result, {literal}(bits: 0x{selected_nan})) then self.versionNumber = 0 else self.versionNumber = 1 }}\n\
                 type Lengths = Int[1,1];\n\
                 synthesis Reach using v grammar Config::ConfigVersion domain Lengths\n\
                   minimize Reach.length satisfies {{ Reach.final.versionNumber = 0 }};\n"
            );
            let (exit, value) = plan_in(
                directory.path(),
                &unit,
                "planning-model.semantic-ir.json",
                "planning-initial.json",
                json!({}),
            );
            assert_eq!(exit, 0, "{result_type} NaN {selected_nan}: {value}");
            let outcome = &value["synthesis"];
            assert_eq!(
                outcome["status"], "optimal",
                "{result_type} NaN {selected_nan}: {value}"
            );
            assert_eq!(
                outcome["objective"]["value"],
                json!({"type":"integer", "value":"1"}),
                "{result_type} NaN {selected_nan}: {value}"
            );
            assert_eq!(
                outcome["explored"]["nan_objectives"], 0,
                "result NaNs are not objective NaNs: {result_type} {selected_nan}: {value}"
            );
            let outcome_ordinal = outcome["plan"]["steps"][0]["outcome_ordinal"]
                .as_u64()
                .expect("native result ordinal is an unsigned integer");
            assert_eq!(
                outcome_ordinal, expected_ordinal,
                "the exact NaN payload remains a distinct ordered candidate: {result_type} {selected_nan}: {value}"
            );
            observed_nan_ordinals.push(outcome_ordinal);
            assert_eq!(
                outcome["replay"]["outcome"], "reproduced",
                "{result_type} NaN {selected_nan}: {value}"
            );
        }
        assert_eq!(
            observed_nan_ordinals,
            [2, 3],
            "both distinct NaN payloads survive as separate ordered outcomes for {result_type}"
        );
    }
}

/// Exhaustion partway through a finite native result set exposes no partial
/// outcome ordinal, plan, or completeness certificate.
#[test]
#[trace("FSpec-FR-804-AC-8")]
fn finite_native_result_enumeration_exhaustion_exposes_no_partial_plan() {
    let directory = tempfile::tempdir().unwrap();
    single_version_plan(directory.path());
    let model_path = directory.path().join("planning-model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&model_path).unwrap()).unwrap();
    let owner = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == "ix://example/config-version/ConfigVersion")
        .unwrap();
    owner["operations"][0]["returns"]["typeRef"] = json!("ix://filament/native/Integer");
    std::fs::write(&model_path, serde_json::to_vec(&model).unwrap()).unwrap();

    let unit = r#"language "ix:native" edition "1-draft";
profile v = "filament.temporal.infinite-trace/v1";
profile g = "filament.model.complete/v1";
model Config = "example/config-version";
post TwoResults using g on Config::ConfigVersion::attemptUpdate {
  (result = 1 or result = 2) and self.versionNumber = pre(self.versionNumber)
}
type Lengths = Int[1,1];
synthesis Reach using v grammar Config::ConfigVersion domain Lengths
  minimize Reach.length satisfies { Reach.final.versionNumber = 0 };
"#;
    let (exit, value) = plan_in(
        directory.path(),
        unit,
        "planning-model.semantic-ir.json",
        "planning-initial.json",
        json!({"accounting":{"value_occurrences":6}}),
    );
    assert_eq!(exit, 22, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "incomplete", "{value}");
    assert_eq!(
        outcome["cause"],
        json!({
            "type":"limit-reached",
            "limit":"value_occurrences",
            "value":6,
            "setting":"accounting.value_occurrences"
        }),
        "{value}"
    );
    assert_eq!(outcome["explored"]["states"], 1, "{value}");
    assert_eq!(outcome["explored"]["work"], 1, "{value}");
    assert!(outcome["plan"].is_null(), "{value}");
    assert!(outcome["certificate"].is_null(), "{value}");
}

/// The real host request enables a canonical bounded policy at positive
/// lengths, reports actual replayed states and repeats its result bytes.
#[test]
#[trace("FSpec-FR-803")]
fn positive_bounded_source_policy_runs_through_the_host_request() {
    let unit = plan_unit("Int[1,1]", "", "Reach.length = 1").replace(
        "eventually holds(c.versionNumber = 3)",
        "always[0,4] holds(c.versionNumber >= 0)",
    );
    let first = plan(&unit, json!({"policy":["SomeTime"]}));
    let second = plan(&unit, json!({"policy":["SomeTime"]}));
    assert_eq!(first, second);
    assert_eq!(first.0, 0, "{}", first.1);
    assert_eq!(first.1["synthesis"]["status"], "optimal", "{}", first.1);
    assert!(!first.1["synthesis"]["plan"].is_null(), "{}", first.1);
}

/// A transfer unit that also holds `1 + 1 + 1`, five expression nodes.
fn transfer_run_overridden(overrides: &fsl_command::command::RequestOverrides<'_>) -> (u8, Value) {
    let declarations = format!(
        "{}function f using v(): Integer pure {{ 1 + 1 + 1 }}\n",
        transfer_declarations(false)
    );
    transfer_run_declaring(
        &[(
            "refinement_transfer",
            transfer_member("CasRefinesCounter", ("Spec", "Impl"), &["PrevSafe"]),
        )],
        true,
        &declarations,
        overrides,
    )
}

/// FR-255-AC-32: a `refinement_transfer` request whose checked source holds
/// `1 + 1 + 1`, run with the caller's `s3.nodes` at 4, returns
/// `stage_limit_exceeded` with bound 4, count 5 and setting `s3.nodes`.
#[test]
#[trace("FR-255-AC-32")]
fn a_refinement_transfer_applies_the_callers_stage_limit() {
    let limits = std::collections::BTreeMap::from([(fsl_foundation::Setting::S3Nodes, 4)]);
    let (exit, value) = transfer_run_overridden(&fsl_command::command::RequestOverrides {
        limits: Some(&limits),
        ..Default::default()
    });
    assert_eq!(exit, 22, "{value}");
    assert_eq!(value["code"], "stage_limit_exceeded", "{value}");
    names(&value, "S3 node limit 4 reached (5)");
}

/// FR-255 Behavior 15: a `refinement_transfer` run refuses an output override,
/// naming it.
#[test]
fn a_refinement_transfer_refuses_an_output_override() {
    let output = std::path::PathBuf::from("transfer-output.json");
    let (exit, value) = transfer_run_overridden(&fsl_command::command::RequestOverrides {
        output: Some(&output),
        ..Default::default()
    });
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    names(&value, "output override");
}

/// FSpec FR-800-AC-1 and FR-810-AC-6: a step's `arguments` field that every
/// operation takes reads at its own type, so O6's objective converts
/// `s.arguments.r`; the `if` over decimal literals types from context.
#[test]
#[trace("FSpec-TC-1965", "FSpec-FR-810-AC-6")]
#[trace("FSpec-TC-1950", "FSpec-FR-800-AC-1")]
fn autoscaling_reads_step_arguments_at_their_own_type() {
    let (exit, value) = fixture("o6-autoscaling", &|unit| unit, json!({}));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    // Exactly 0.80 at the declared `Cost` scale of 4.
    assert_eq!(
        value["synthesis"]["objective"]["value"],
        json!({"type": "decimal", "coefficient": "8000", "scale": "4"})
    );
}

/// FSpec FR-805-AC-13: O3's checked package needs just over the default I2
/// reader work, so its published request states `i2.work_units`. With a bound
/// above the need the package is read and the plan runs; below it the read
/// refuses `stage_limit_exceeded` at `package_read`; absent, the default applies.
#[test]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-13")]
fn the_i2_work_bound_governs_the_reader_of_o3() {
    let o3 = "o3-production-schedule";
    let (exit, value) = fixture(
        o3,
        &|unit| unit,
        json!({"accounting": {"work_units": 100_000_000_u64}, "i2": {"work_units": 2_000_000}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    let (exit, value) = fixture(
        o3,
        &|unit| unit,
        json!({"accounting": {"work_units": 100_000_000_u64}, "i2": {"work_units": 1}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "stage_limit_exceeded", "{value}");
    assert_eq!(value["cause"], "work-budget-exceeded", "{value}");
    assert_eq!(value["stage"], "package_read", "{value}");
    assert_eq!(value["details"]["kind"], "work-budget-exceeded", "{value}");
    assert_eq!(value["details"]["bound"], "1", "{value}");
    assert_eq!(value["details"]["setting"], "i2.work_units", "{value}");
    assert!(value["details"]["actual"].is_string(), "{value}");
    assert!(value.get("synthesis").is_none(), "no plan outcome: {value}");
    // Absent member: the published default (1,000,000, FSpec FR-461) bounds the
    // read and O3's package fits it, so O3 plans exactly as the run that
    // states the default.
    let (absent_exit, absent) = fixture(o3, &|unit| unit, json!({"i2": null}));
    let (stated_exit, stated) = fixture(o3, &|unit| unit, json!({"i2": {"work_units": 1_000_000}}));
    assert_eq!(absent_exit, 0, "{absent}");
    assert_eq!(absent["synthesis"]["status"], "optimal", "{absent}");
    assert_eq!(stated_exit, 0, "{stated}");
    assert_eq!(absent, stated);
}

/// FSpec FR-805-AC-13: a malformed `i2` member refuses at its pointer under
/// the host `synthesis` member, exit 20.
#[test]
#[trace("FSpec-TC-1955", "FSpec-FR-805-AC-13")]
fn a_malformed_i2_member_refuses_under_the_host_synthesis_member() {
    for (i2, pointer, cause) in [
        (
            json!({"nodes": 1}),
            "/request/synthesis/i2/nodes",
            "unknown-member",
        ),
        (
            json!({"work_units": 0}),
            "/request/synthesis/i2/work_units",
            "invalid-value",
        ),
        (
            json!({"work_units": "5"}),
            "/request/synthesis/i2/work_units",
            "wrong-value-kind",
        ),
    ] {
        let (exit, value) = fixture("o3-production-schedule", &|unit| unit, json!({"i2": i2}));
        assert_eq!(exit, 20, "{value}");
        names(&value, pointer);
        names(&value, cause);
    }
}

/// FSpec FR-810-AC-2 and FR-120-AC-43 (FR-120 "Directly solved assignments"): an operation
/// that assigns a decimal field (`self.soc = pre(self.soc) + 0.25`) has its
/// successor under plan search, so O2 plans `charge, idle, discharge,
/// discharge` at exactly 0.30 instead of idling through every hour; no plan state
/// holds `soc` above 1, the field's own type bound, because a charge past it
/// has no successor.
#[test]
#[trace("FSpec-TC-1961", "FSpec-FR-810-AC-2", "TC-1418", "FR-120-AC-43")]
fn plan_search_solves_a_decimal_assignment_to_a_field() {
    let (exit, value) = fixture("o2-battery-dispatch", &|unit| unit, json!({}));
    assert_eq!(exit, 0, "{value}");
    let outcome = &value["synthesis"];
    assert_eq!(outcome["status"], "optimal", "{value}");
    assert_eq!(
        operations(outcome),
        ["charge", "idle", "discharge", "discharge"],
        "{value}"
    );
    assert_eq!(
        outcome["objective"]["value"],
        json!({"type": "decimal", "coefficient": "3000", "scale": "4"}),
        "{value}"
    );
    for state in outcome["plan"]["states"].as_array().unwrap() {
        let soc = &state["populations"][0]["objects"][0]["fields"]["soc"];
        let coefficient: i64 = soc["coefficient"].as_str().unwrap().parse().unwrap();
        let scale: u32 = soc["scale"].as_str().unwrap().parse().unwrap();
        let one = 10_i64.pow(scale);
        // 0.25 <= soc <= 1: a charge past the type (soc above 1) never
        // becomes a plan state.
        assert!(4 * coefficient >= one, "soc below 0.25 in {soc}");
        assert!(coefficient <= one, "soc above 1 in {soc}");
    }
}

/// FR-120-AC-43: over the o2 `Battery` where only `charge` is available and
/// the plan must end at `hour` 1, from `soc` 0.50 the one `charge` successor
/// (`soc` 0.75) gives the plan `charge`; from `soc` 0.90 the charge to 1.15
/// cannot be formed in `Decimal[0, 1]`, so it has no successor and no
/// finding, and the search ends without a plan and without a stop.
#[test]
#[trace("TC-1418", "FR-120-AC-43")]
fn a_decimal_charge_past_the_field_type_has_no_successor_and_no_finding() {
    let only_charge = |unit: String| {
        unit.replace(
            "self.draw = 1 and self.previousDraw",
            "self.draw = 1 and self.draw = 0 and self.previousDraw",
        )
        .replace(
            "self.draw = 0 and self.previousDraw",
            "self.draw = 0 and self.draw = 1 and self.previousDraw",
        )
        .replace("Reach.final.hour = 4", "Reach.final.hour = 1")
    };
    let run = |coefficient: &str| {
        let (_directory, path) = fixture_request("o2-battery-dispatch", &only_charge, json!({}));
        let snapshot_path = path.parent().unwrap().join("snapshot.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        let soc = &mut snapshot["populations"][0]["objects"][0]["fields"]["soc"];
        assert_eq!(soc["coefficient"], "50");
        soc["coefficient"] = json!(coefficient);
        std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        run_plan_path(&path)
    };
    let (exit, value) = run("50");
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["status"], "optimal", "{value}");
    assert_eq!(operations(&value["synthesis"]), ["charge"], "{value}");
    let (exit, value) = run("90");
    let outcome = &value["synthesis"];
    assert_eq!(exit, 10, "{value}");
    assert_eq!(outcome["status"], "infeasible", "{value}");
    assert_eq!(outcome["certification"], "certified", "{value}");
    assert!(
        outcome["cause"].is_null() && outcome["plan"].is_null(),
        "{value}"
    );
    assert_eq!(outcome["explored"]["states"], 1, "{value}");
}
