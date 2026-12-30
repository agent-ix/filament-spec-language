// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source/package workflow parity over the same counter and checked claims.

use std::collections::BTreeMap;
use std::path::Path;

use fsl_command::command::{self, CompileRequest, RequestOverrides, RunRequest};
use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::{json, Value};

mod controls;
mod literal_bodies;
mod native_budget;
mod parameter_inputs;
mod preparation;

fn assert_json_equal(actual: &Value, expected: &Value) {
    fn mismatch(actual: &Value, expected: &Value, path: &str) -> Option<String> {
        match (actual, expected) {
            (Value::Object(actual), Value::Object(expected)) => {
                if actual.keys().ne(expected.keys()) {
                    return Some(format!("{path}: object members differ"));
                }
                actual.iter().find_map(|(key, value)| {
                    mismatch(value, &expected[key], &format!("{path}/{key}"))
                })
            }
            (Value::Array(actual), Value::Array(expected)) => {
                if actual.len() != expected.len() {
                    return Some(format!(
                        "{path}: array lengths {} != {}",
                        actual.len(),
                        expected.len()
                    ));
                }
                actual
                    .iter()
                    .zip(expected)
                    .enumerate()
                    .find_map(|(index, (a, b))| mismatch(a, b, &format!("{path}/{index}")))
            }
            _ if actual == expected => None,
            _ => Some(format!(
                "{path}: {} != {}",
                actual.to_string().chars().take(160).collect::<String>(),
                expected.to_string().chars().take(160).collect::<String>()
            )),
        }
    }
    let difference = mismatch(actual, expected, "");
    let settlements = actual
        .get("dispositions")
        .or_else(|| {
            actual
                .get("verification_plan")
                .and_then(|plan| plan.get("dispositions"))
        })
        .and_then(Value::as_object)
        .map(|steps| {
            steps
                .iter()
                .map(|(name, step)| {
                    format!(
                        "{name}: {}",
                        json!({"status":step["status"], "code":step["result"]["code"],
            "cause":step["result"]["cause"], "diagnostic":step["result"]["diagnostic"],
            "outcome":step["result"]["outcome"], "result":step["result"]["result"],
            "refusal":step["result"]["refusal"], "native_diagnostic":step["result"]["diagnostics"],
            "item_cause":step["result"]["items"][0]["cause"]})
                        .to_string()
                        .chars()
                        .take(1200)
                        .collect::<String>()
                    )
                })
                .collect::<Vec<_>>()
        });
    assert!(
        difference.is_none(),
        "{}; actual settlements: {settlements:?}",
        difference.unwrap_or_default()
    );
}

fn assert_run_equal(actual: &(u8, Value), expected: &(u8, Value)) {
    assert_json_equal(&actual.1, &expected.1);
    assert_eq!(
        actual.0, expected.0,
        "unexpected exit; actual code {}, cause {}",
        actual.1["code"], actual.1["cause"]
    );
}

const MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/workflows";
object Counter {
  n: Int[0, 5];
  operation inc(): Boolean modifies self.n;
}
population counters: Counter;
"#;

pub(crate) const PROGRAM: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.event-position.false-extension/v1";
model M = "test/workflows";
pre Enabled using v on M::Counter::inc { self.n < 5 }
post Increment using v on M::Counter::inc { self.n = pre(self.n) + 1 }
invariant Ready using v on M::Counter at current { self.n <= 5 }
invariant Small using v on M::Counter at current { self.n <= 3 }
temporal Safe using t over (c: M::Counter) clock "model-steps" on origin {
  always[0,5] holds(c.n <= 2)
}
verify Release using v {
  check safe claim Safe method model_check domain M::Counter bound 6;
  check tested claim Ready method model_based_test domain M::Counter bound 20;
  check timely claim Safe method model_check domain M::Counter depends [safe];
}
"#;

fn source(file: &str) -> Value {
    json!({"file":file,"authority":"agent-ix","identity":format!("test:workflows:{file}"),
        "document":"Workflows","formal_revision":1})
}

fn models() -> Value {
    json!([{"format":"native-model-unit/1","source":source("model.native")}])
}

fn fixture() -> tempfile::TempDir {
    fixture_with_program(PROGRAM)
}

pub(crate) fn fixture_with_program(program: &str) -> tempfile::TempDir {
    fixture_with_model_and_program(MODEL, program)
}

fn fixture_with_model_and_program(model: &str, program: &str) -> tempfile::TempDir {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path();
    std::fs::write(root.join("model.native"), model).unwrap();
    std::fs::write(root.join("program.native"), program).unwrap();
    std::fs::write(root.join("initial.json"), serde_json::to_vec(&json!({
        "format":"filament.state.snapshot/v1",
        "identity":{"authority":"agent-ix","identity":"test:workflows:initial"},
        "observation":"current","anchor":{"kind":"initialization","name":"start"},
        "model":{"identity":"test/workflows"},
        "populations":[{"population":"ix://test/workflows/counters","complete":true,
            "objects":[{"key":"c","type":"ix://test/workflows/Counter","fields":{"n":{"integer":"0"}}}]}]
    })).unwrap()).unwrap();
    let path = root.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-compile/1","request":{
            "models":models(),"program":{"source":source("program.native")},
            "output":{"package":"package.json"},
            "handoff":{"directory":"handoff","package_name":"test:workflows:program.native",
                "native_join":{"storage":1_u64 << 24}}
        }}))
        .unwrap(),
    )
    .unwrap();
    command::compile(&CompileRequest::new(&path)).expect("counter and plans compile");
    directory
}

pub(crate) fn run(
    root: &Path,
    package: bool,
    member: Value,
    limits: &BTreeMap<Setting, u64>,
) -> (u8, Value) {
    run_with_negotiation(
        root,
        package,
        member,
        limits,
        &mut crate::negotiation::Fr290,
    )
}

fn run_with_negotiation(
    root: &Path,
    package: bool,
    member: Value,
    limits: &BTreeMap<Setting, u64>,
    negotiation: &mut dyn fsl_analyze::analyze::document::Negotiate,
) -> (u8, Value) {
    let mut body = member;
    body["models"] = models();
    if package {
        body["package"] = json!({"directory":"handoff"});
    } else {
        body["program"] = json!({"source":source("program.native")});
    }
    let path = root.join("run.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-run/1","request":body})).unwrap(),
    )
    .unwrap();
    let mut request = RunRequest {
        overrides: RequestOverrides {
            limits: Some(limits),
            ..Default::default()
        },
        ..RunRequest::new(&path, negotiation)
    };
    match command::run(&mut request) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

pub(crate) fn model_test(clause: &str) -> Value {
    json!({"model_based_test":{"clause":clause,"seed":7,"max_cases":20,
        "max_trace_length":8,"initial":"initial.json"}})
}

fn plan_request() -> Value {
    json!({"verification_plan":{"plan":"Release","initial":"initial.json",
        "seed":7,"max_trace_length":8}, "requirements":{"backend":fsl_route::tie::EN1}})
}

/// Obtain the source emitter's actual document, not a hand-authored plan.
pub(crate) fn emitted_plan(root: &Path) -> Value {
    let (exit, result) = run(
        root,
        false,
        json!({"verification_plan":{
            "plan":"Release","emit":true,"execute":false
        }}),
        &BTreeMap::new(),
    );
    assert_eq!(exit, 0, "{result}");
    let plan = result["verification_plan"]["document"].clone();
    assert_eq!(plan["format"], "filament.verification-plan/v1", "{result}");
    std::fs::write(root.join("plan.json"), serde_json::to_vec(&plan).unwrap()).unwrap();
    plan
}

pub(crate) fn package_plan(mut request: Value) -> Value {
    request["verification_plan"]["document"] = json!({"file":"plan.json"});
    request
}

#[trace("FR-1038-AC-2", "FSpec-FR-824-AC-9", "FR-1039-AC-20")]
#[test]
fn a_model_check_plan_rejects_a_universe_before_reading_its_missing_file() {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let program = format!("{declarations}\nverify Only using v {{ check safe claim Safe method model_check domain M::Counter bound 6; }}\n");
    let directory = fixture_with_program(&program);
    let root = directory.path();
    let request = json!({"verification_plan":{"plan":"Only","universe_snapshot":"absent.json"}});
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 20, "{expected:?}");
    assert_eq!(expected.1["code"], "invalid_runtime_input");
    assert_eq!(expected.1["cause"], "unknown-member");
    assert!(expected
        .1
        .to_string()
        .contains("/request/verification_plan/universe_snapshot"));
    std::fs::copy(
        root.join("handoff/verification-plans/0.json"),
        root.join("plan.json"),
    )
    .unwrap();
    std::fs::remove_file(root.join("program.native")).unwrap();
    assert_eq!(
        run(root, true, package_plan(request), &BTreeMap::new()),
        expected
    );
}

#[trace("FR-1038-AC-2", "FSpec-FR-824-AC-9", "FR-752-AC-12", "FR-1039-AC-20")]
#[test]
fn state_tester_plans_share_complete_universes_and_exact_unbounded_roots_without_initial() {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let program = format!("{declarations}\nverify Universe using v {{ check tested claim Ready method model_based_test domain M::Counter bound 20; }}\n");
    for incomplete in [false, true] {
        let model = if incomplete {
            format!("{MODEL}\nobject UnboundedCell {{ n: Int[0, 1]; }}\npopulation unbounded_cells: UnboundedCell;\n")
        } else {
            MODEL.to_owned()
        };
        let directory = fixture_with_model_and_program(&model, &program);
        let root = directory.path();
        if incomplete {
            let mut snapshot: Value =
                serde_json::from_slice(&std::fs::read(root.join("initial.json")).unwrap()).unwrap();
            snapshot["populations"].as_array_mut().unwrap().push(json!({
                "population":"ix://test/workflows/unbounded_cells", "complete":false, "objects":[],
            }));
            std::fs::write(
                root.join("initial.json"),
                serde_json::to_vec(&snapshot).unwrap(),
            )
            .unwrap();
        }
        let request = json!({"verification_plan":{"plan":"Universe","universe_snapshot":"initial.json","seed":7,"max_trace_length":8}});
        let expected = run(root, false, request.clone(), &BTreeMap::new());
        let tested = &expected.1["verification_plan"]["dispositions"]["tested"];
        if incomplete {
            assert_eq!(expected.0, 20, "{expected:?}");
            assert_eq!(tested["status"], "declined");
            assert_eq!(tested["result"]["refusal"]["code"], "requires_bound");
            assert_eq!(
                tested["result"]["refusal"]["details"]["domains"],
                json!([{
                    "key":{"kind":"population","member_type":{"package":"test/workflows","path":["model","object_type","ix://test/workflows/UnboundedCell"],"ordinal":0},"ordinal":1},
                    "kind":"population",
                }])
            );
            assert!(tested["result"].get("cases").is_none());
        } else {
            assert_eq!(expected.0, 0, "{expected:?}");
            assert_eq!(tested["status"], "tested");
            assert_eq!(tested["result"]["cases"]["generated"], 20);
        }
        std::fs::copy(
            root.join("handoff/verification-plans/0.json"),
            root.join("plan.json"),
        )
        .unwrap();
        std::fs::remove_file(root.join("program.native")).unwrap();
        let actual = run(root, true, package_plan(request.clone()), &BTreeMap::new());
        assert_run_equal(&actual, &expected);
        assert_eq!(
            run(root, true, package_plan(request), &BTreeMap::new()),
            actual
        );
    }
}

#[trace("FR-753-AC-8", "FR-1039-AC-20")]
#[test]
fn package_plan_resolves_every_later_and_blocked_node_before_negotiation() {
    use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
    use fsl_route::{routing::RouteDisposition, CandidateOutcome};
    struct Count(std::cell::Cell<u64>);
    impl fsl_analyze::analyze::document::Negotiate for Count {
        fn negotiate(
            &mut self,
            _: &ClaimItem,
            _: &CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop>
        {
            self.0.set(self.0.get() + 1);
            Ok((RouteDisposition::Unsupported, None))
        }
    }
    let directory = fixture();
    let root = directory.path();
    let emitted = emitted_plan(root);
    std::fs::remove_file(root.join("program.native")).unwrap();
    for (index, suffix, replacement) in [
        (2, "/claim/node/package", json!("foreign-package")),
        (2, "/claim/node/path", json!(["absent-node"])),
        (2, "/claim/occurrence/role", json!("anchor")),
        (
            1,
            "/claim/occurrence/ordinal",
            json!(9_007_199_254_740_991_u64),
        ),
        (
            2,
            "/claim/occurrence/ordinal",
            json!(9_007_199_254_740_991_u64),
        ),
        (2, "/domain/package", json!("foreign-package")),
        (2, "/domain/node", json!("ix://absent/Counter")),
        (2, "/method/kind", json!("value-validity")),
        (2, "/bound", json!("0")),
    ] {
        let mut document = emitted.clone();
        let at = format!("/nodes/{index}{suffix}");
        if suffix == "/bound" {
            document["nodes"][index]["bound"] = replacement;
            document["nodes"][index]["method"]["extent"] = json!("bounded");
        } else {
            *document.pointer_mut(&at).unwrap() = replacement;
        }
        std::fs::write(
            root.join("plan.json"),
            serde_json::to_vec(&document).unwrap(),
        )
        .unwrap();
        let mut count = Count(std::cell::Cell::new(0));
        let actual = run_with_negotiation(
            root,
            true,
            package_plan(plan_request()),
            &BTreeMap::new(),
            &mut count,
        );
        assert_eq!(actual.0, 20, "{actual:?}");
        assert_eq!(actual.1["code"], "invalid_runtime_input");
        assert_eq!(actual.1["cause"], "invalid-value");
        let pointed = if suffix == "/claim/node/path" {
            "/claim/node"
        } else {
            suffix
        };
        assert_eq!(
            actual.1["details"]["path"],
            format!("/request/verification_plan/document/nodes/{index}{pointed}"),
            "{actual:?}"
        );
        assert_eq!(count.0.get(), 0);
    }
}

#[trace("FR-517-AC-36", "FR-1039-AC-20", "FR-1038-AC-1")]
#[test]
fn handoff_emits_zero_or_two_sidecars_and_document_alone_selects_the_second() {
    let no_plans = PROGRAM.split("verify Release").next().unwrap();
    let empty = fixture_with_program(no_plans);
    assert!(!empty.path().join("handoff/verification-plans").exists());
    let second = format!("{PROGRAM}\nverify Second using v {{\n  check ready claim Ready method model_based_test domain M::Counter bound 20;\n}}\n");
    let directory = fixture_with_program(&second);
    let root = directory.path();
    let bytes = std::fs::read(root.join("handoff/checked-package.json")).unwrap();
    assert_eq!(bytes, std::fs::read(root.join("package.json")).unwrap());
    let first: Value = serde_json::from_slice(
        &std::fs::read(root.join("handoff/verification-plans/0.json")).unwrap(),
    )
    .unwrap();
    let selected: Value = serde_json::from_slice(
        &std::fs::read(root.join("handoff/verification-plans/1.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(first["plan"]["name"], "Release");
    assert_eq!(selected["plan"]["name"], "Second");
    let mut source_request = plan_request();
    source_request["verification_plan"]["plan"] = json!("Second");
    let expected = run(root, false, source_request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 0, "{expected:?}");
    source_request["verification_plan"]
        .as_object_mut()
        .unwrap()
        .remove("plan");
    source_request["verification_plan"]["document"] =
        json!({"file":"handoff/verification-plans/1.json"});
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, source_request, &BTreeMap::new());
    assert_run_equal(&actual, &expected);
    assert_eq!(
        bytes,
        std::fs::read(root.join("handoff/checked-package.json")).unwrap()
    );
    let before = std::fs::read(root.join("handoff/verification-plans/1.json")).unwrap();
    std::fs::write(root.join("program.native"), second).unwrap();
    assert!(command::compile(&CompileRequest::new(&root.join("compile.json"))).is_err());
    assert_eq!(
        before,
        std::fs::read(root.join("handoff/verification-plans/1.json")).unwrap()
    );
}

#[trace("FR-1039-AC-20", "FSpec-FR-190-AC-10", "FR-1074-AC-6")]
#[test]
fn matching_model_test_retains_the_source_record_without_source() {
    let directory = fixture();
    let root = directory.path();
    let request = model_test("Ready");
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 0, "{expected:?}");
    assert_eq!(
        expected.1["model_based_test"]["result"], "tested",
        "{expected:?}"
    );
    assert_eq!(
        expected.1["model_based_test"]["guided"]["status"], "bounded",
        "{expected:?}"
    );
    let selected_ordinals = expected.1["model_based_test"]["guided"]["selected_ordinals"]
        .as_array()
        .expect("guided result carries selected ordinals");
    assert!(!selected_ordinals.is_empty(), "{expected:?}");
    assert_eq!(
        expected.1["model_based_test"]["cases"]["generated"],
        selected_ordinals.len(),
        "generated case count must follow selected guided ordinals: {expected:?}"
    );
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, request.clone(), &BTreeMap::new());
    assert_eq!(actual.0, expected.0, "{actual:?}");
    assert_eq!(
        actual.1["model_based_test"]["guided"]["status"], "bounded",
        "checked-package `fsl run` did not dispatch guided model testing: {actual:?}"
    );
    assert_json_equal(
        &actual.1["model_based_test"],
        &expected.1["model_based_test"],
    );
    let repeated = run(root, true, request, &BTreeMap::new());
    assert_eq!(repeated.1["model_based_test"], actual.1["model_based_test"]);
}

#[trace("FR-1074-AC-6")]
#[test]
fn guided_model_test_writes_its_result_through_the_ordinary_run_route() {
    let directory = fixture();
    let root = directory.path();
    let mut request = model_test("Ready");
    request["model_based_test"]["guided"] = json!({
        "window_cases": 3,
        "walk_horizon": 5,
        "coverage": {
            "horizon": 4,
            "max_path_steps": 5,
            "position_limit": 100,
            "max_contexts": 100,
            "max_transition_visits": 500,
            "max_suite_paths": 20,
            "max_suite_steps": 100,
            "max_report_bytes": 65536
        }
    });

    let actual = run(root, false, request, &BTreeMap::new());
    assert_eq!(actual.0, 0, "{actual:?}");
    assert_eq!(actual.1["model_based_test"]["result"], "tested");
    assert_eq!(
        actual.1["model_based_test"]["guided"]["status"], "bounded",
        "ordinary fsl run omitted the guided result: {}",
        actual.1
    );
    assert!(actual.1["model_based_test"]["guided"]["selected_ordinals"]
        .as_array()
        .is_some());
}

#[trace("FR-1074-AC-6", "FR-1074-AC-7")]
#[test]
fn finite_model_test_uses_guided_defaults_through_the_ordinary_run_route() {
    let directory = fixture();
    let root = directory.path();
    let mut request = model_test("Ready");
    request["model_based_test"]["guided"] = json!({});

    let actual = run(root, false, request, &BTreeMap::new());
    assert_eq!(actual.0, 0, "{actual:?}");
    assert_eq!(actual.1["model_based_test"]["result"], "tested");
    assert_eq!(
        actual.1["model_based_test"]["guided"]["status"], "bounded",
        "finite model request without guided limits did not use the ordinary guided route: {}",
        actual.1
    );
    assert!(actual.1["model_based_test"]["guided"]["selected_ordinals"]
        .as_array()
        .is_some());
}

#[trace("FR-1074-AC-6")]
#[test]
fn finite_model_test_defaults_to_guided_through_the_ordinary_run_route() {
    let directory = fixture();
    let root = directory.path();
    let request = model_test("Ready");

    let actual = run(root, false, request, &BTreeMap::new());
    assert_eq!(actual.0, 0, "{}", actual.1);
    assert_eq!(actual.1["model_based_test"]["result"], "tested");
    assert_eq!(
        actual.1["model_based_test"]["guided"]["status"], "bounded",
        "finite state model request without a guided member did not use the guided tester: {}",
        actual.1
    );
    assert!(actual.1["model_based_test"]["guided"]["selected_ordinals"]
        .as_array()
        .is_some());
}

#[trace("FR-1074-AC-6")]
#[test]
fn guided_model_test_refuses_optional_state_fields_before_candidate_execution() {
    let model = MODEL.replace("  n: Int[0, 5];", "  n: Int[0, 5];\n  note: Boolean?;");
    let directory = fixture_with_model_and_program(&model, PROGRAM);
    let initial_path = directory.path().join("initial.json");
    let mut initial: Value =
        serde_json::from_slice(&std::fs::read(&initial_path).unwrap()).unwrap();
    initial["populations"][0]["objects"][0]["fields"]["note"] = json!({"absent": {}});
    std::fs::write(&initial_path, serde_json::to_vec(&initial).unwrap()).unwrap();
    let mut request = model_test("Ready");
    request["model_based_test"]["max_value_bits"] = json!(8);
    let actual = run(directory.path(), false, request, &BTreeMap::new());

    assert_eq!(actual.0, 20, "{}", actual.1);
    assert_eq!(actual.1["code"], "invalid_runtime_input", "{}", actual.1);
    assert_eq!(actual.1["cause"], "unsupported-subject", "{}", actual.1);
    assert_eq!(
        actual.1["details"]["path"], "/model_based_test/guided",
        "{}",
        actual.1
    );
    assert!(
        actual.1.get("model_based_test").is_none(),
        "unsupported guided subject reached ordinary candidate execution: {}",
        actual.1
    );

    let mut explicit_request = model_test("Ready");
    explicit_request["model_based_test"]["guided"] = json!({});
    explicit_request["model_based_test"]["max_value_bits"] = json!(8);
    let explicit = run(directory.path(), false, explicit_request, &BTreeMap::new());
    assert_eq!(explicit.0, 20, "{}", explicit.1);
    assert_eq!(explicit.1["cause"], "unsupported-subject", "{}", explicit.1);
    assert_eq!(
        explicit.1["details"]["path"], "/model_based_test/guided",
        "{}",
        explicit.1
    );
}

#[trace("FR-1074-AC-8")]
#[test]
fn guided_catalog_is_rebuilt_when_program_source_changes() {
    let directory = fixture();
    let root = directory.path();
    let mut request = model_test("Ready");
    request["model_based_test"]["guided"] = json!({});
    let first = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(first.0, 0, "{first:?}");
    let first_edges = first.1["model_based_test"]["guided"]["coverage"]["feasible_edges"]
        .as_str()
        .unwrap()
        .parse::<u64>()
        .unwrap();

    let source = std::fs::read_to_string(root.join("program.native")).unwrap();
    let changed = source.replace("self.n < 5", "self.n < 4");
    assert_ne!(source, changed, "the fixture source mutation did not apply");
    std::fs::write(root.join("program.native"), changed).unwrap();
    let second = run(root, false, request, &BTreeMap::new());
    assert_eq!(second.0, 0, "{second:?}");
    let second_edges = second.1["model_based_test"]["guided"]["coverage"]["feasible_edges"]
        .as_str()
        .unwrap()
        .parse::<u64>()
        .unwrap();
    assert!(
        second_edges < first_edges,
        "changed program source reused stale prepared transitions: {first_edges} -> {second_edges}; second result {}",
        second.1
    );
}

#[trace("FR-1074-AC-5", "FR-1074-AC-6")]
#[test]
fn guided_model_test_reports_suite_step_limit_separately() {
    let directory = fixture();
    let root = directory.path();
    let mut request = model_test("Ready");
    request["model_based_test"]["guided"] = json!({
        "window_cases": 3,
        "walk_horizon": 5,
        "coverage": {
            "horizon": 4,
            "max_path_steps": 5,
            "position_limit": 100,
            "max_contexts": 100,
            "max_transition_visits": 500,
            "max_suite_paths": 20,
            "max_suite_steps": 99,
            "max_report_bytes": 65536
        }
    });

    for checked_package in [false, true] {
        let actual = run(root, checked_package, request.clone(), &BTreeMap::new());
        assert_eq!(
            actual.0,
            filament_semantic_value::catalog::Category::Incomplete.exit_code(),
            "an incomplete guided qualification must fail the command: {actual:?}"
        );
        assert_eq!(
            actual.1["model_based_test"]["guided"]["status"],
            "incomplete"
        );
        assert_eq!(
            actual.1["model_based_test"]["guided"]["cause"],
            "suite-step-limit"
        );
    }
}

#[trace("FR-1039-AC-20", "FR-940-AC-71", "FSpec-FR-190-AC-10")]
#[test]
fn value_model_tests_share_generation_shrinking_and_replayable_assignments() {
    let program =
        format!("{PROGRAM}\npredicate Bounded using v (x: Int[0, 5]): Boolean {{ x <= 3 }}\n");
    let directory = fixture_with_program(&program);
    let root = directory.path();
    let request = json!({"model_based_test":{"clause":"Bounded","seed":7,"max_cases":20}});
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 10, "{expected:?}");
    assert_eq!(expected.1["model_based_test"]["result"], "refuted");
    assert!(
        expected.1["model_based_test"]["counterexample"].is_object(),
        "{expected:?}"
    );
    assert_eq!(
        expected.1["model_based_test"]["counterexample"]["values"][0]["value"],
        json!({"type":"integer","value":"4"})
    );
    use fsl_package::AnalysisView;
    let admitted = fsl_command::checked_handoff::verify(&root.join("handoff")).unwrap();
    let view = fsl_package::BarePackage::new(&admitted);
    let function = view.value_function("Bounded").unwrap_or_else(|| {
        panic!(
            "Bounded must be a value function; named declarations: {:?}",
            view.declared_names()
                .iter()
                .map(|(name, _)| name)
                .collect::<Vec<_>>()
        )
    });
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    assert!(
        view.node_key(&function.node, fixture.bounds(), fixture.storage())
            .expect("the bounded structural key read succeeds")
            .is_some(),
        "the admitted callable has a structural key"
    );
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, request.clone(), &BTreeMap::new());
    assert_eq!(actual.0, expected.0, "{actual:?}");
    assert_json_equal(
        &actual.1["model_based_test"],
        &expected.1["model_based_test"],
    );
    assert_eq!(
        run(root, true, request, &BTreeMap::new()).1["model_based_test"],
        actual.1["model_based_test"]
    );
}

#[trace(
    "FR-1039-AC-20",
    "FSpec-FR-190-AC-5",
    "FSpec-FR-190-AC-10",
    "FSpec-FR-190-AC-32",
    "FR-1074-AC-3",
    "FR-1074-AC-6"
)]
#[test]
fn failing_model_test_reproduces_the_shrunk_trace_and_evidence() {
    let directory = fixture();
    let root = directory.path();
    let request = model_test("Small");
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 10, "{expected:?}");
    let record = &expected.1["model_based_test"];
    assert_eq!(record["result"], "refuted", "{record}");
    assert_eq!(record["guided"]["status"], "bounded", "{record}");
    assert_eq!(
        record["retained"],
        json!({"minimality":"1-minimal","replay":"reproduced","disposition":"invariant-violated"})
    );
    assert!(record["counterexample"].is_object(), "{record}");
    assert_eq!(
        record["counterexample"]["prefix"].as_array().unwrap().len(),
        4,
        "{record}"
    );
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, request.clone(), &BTreeMap::new());
    assert_eq!(actual.0, 10, "{actual:?}");
    assert_eq!(
        actual.1["model_based_test"]["guided"]["status"], "bounded",
        "checked-package guided run did not preserve the planted finding: {actual:?}"
    );
    assert_json_equal(&actual.1["model_based_test"], record);
    let repeated = run(root, true, request, &BTreeMap::new());
    assert_eq!(repeated.1["model_based_test"], *record);
}

#[trace("FR-1039-AC-20", "FR-1038-AC-1", "FR-753-AC-4")]
#[test]
fn multistep_plan_preserves_independent_evidence_and_blocking() {
    let directory = fixture();
    let root = directory.path();
    emitted_plan(root);
    let request = plan_request();
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    let outcome = &expected.1["verification_plan"];
    assert_eq!(expected.0, 22, "{expected:?}");
    assert_eq!(
        outcome["dispositions"]["safe"]["status"], "refuted",
        "{outcome}"
    );
    assert_eq!(
        outcome["dispositions"]["tested"]["evidence"], "tested",
        "{outcome}"
    );
    assert_eq!(
        outcome["dispositions"]["timely"]["blocked_by"], "safe",
        "{outcome}"
    );
    assert_eq!(outcome["failed_steps"], json!(["safe"]));
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, package_plan(request), &BTreeMap::new());
    assert_eq!(actual.0, expected.0, "{actual:?}");
    assert_json_equal(&actual.1["verification_plan"], outcome);
}

#[trace(
    "FR-1039-AC-20",
    "FR-753-AC-5",
    "FSpec-FR-824-AC-3",
    "FSpec-FR-192-AC-11"
)]
#[test]
fn wrong_package_plan_refuses_before_missing_step_inputs() {
    let directory = fixture();
    let root = directory.path();
    let mut document = emitted_plan(root);
    let expected = run(root, false, plan_request(), &BTreeMap::new());
    assert_eq!(
        expected.1["verification_plan"]["plan"], "Release",
        "{expected:?}"
    );
    document["package"] = json!("another-package");
    std::fs::write(
        root.join("plan.json"),
        serde_json::to_vec(&document).unwrap(),
    )
    .unwrap();
    std::fs::remove_file(root.join("program.native")).unwrap();
    for bound in [None, Some(8)] {
        let mut member = json!({"verification_plan":{"document":{"file":"plan.json"}}});
        if let Some(bound) = bound {
            member["verification_plan"]["max_trace_length"] = json!(bound);
        }
        let (exit, actual) = run(root, true, member, &BTreeMap::new());
        assert_eq!(exit, 20, "{actual}");
        assert_eq!(actual["code"], "invalid_runtime_input", "{actual}");
        assert_eq!(actual["cause"], "invalid-value", "{actual}");
        assert_eq!(
            actual["details"]["path"], "/request/verification_plan/document",
            "{actual}"
        );
        let message = actual["message"].as_str().unwrap();
        assert!(
            message.contains("another-package")
                && message.contains("test:workflows:program.native"),
            "{actual}"
        );
        assert!(actual.get("verification_plan").is_none());
    }
}

#[trace("FR-1039-AC-20", "FR-1038-AC-4")]
#[test]
fn missing_plan_bound_matches_source_and_names_first_consumer() {
    let directory = fixture();
    let root = directory.path();
    emitted_plan(root);
    let request = json!({"verification_plan":{"plan":"Release"}});
    let expected = run(root, false, request.clone(), &BTreeMap::new());
    assert_eq!(expected.0, 20, "{expected:?}");
    assert_eq!(expected.1["cause"], "missing-member", "{expected:?}");
    assert_eq!(
        expected.1["details"]["path"],
        "/request/verification_plan/max_trace_length"
    );
    assert!(expected.1["message"].as_str().unwrap().contains("tested"));
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, package_plan(request), &BTreeMap::new());
    assert_run_equal(&actual, &expected);
}

#[trace("FR-1039-AC-20")]
#[test]
fn exhausted_model_expansion_preserves_incomplete_cause_and_setting() {
    let directory = fixture();
    let root = directory.path();
    let limits = BTreeMap::from([(Setting::ExpansionMaxCandidates, 1)]);
    let request = model_test("Ready");
    let expected = run(root, false, request.clone(), &limits);
    assert_eq!(expected.0, 22, "{expected:?}");
    let record = &expected.1["model_based_test"];
    assert_eq!(record["result"], "incomplete", "{record}");
    assert_eq!(record["cause"]["limit"], "max_candidates", "{record}");
    assert_eq!(
        record["cause"]["setting"], "expansion.max_candidates",
        "{record}"
    );
    std::fs::remove_file(root.join("program.native")).unwrap();
    let actual = run(root, true, request, &limits);
    assert_eq!(actual.0, 22, "{actual:?}");
    assert_json_equal(&actual.1["model_based_test"], record);
}
