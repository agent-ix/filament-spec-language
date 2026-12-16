// SPDX-License-Identifier: AGPL-3.0-or-later
//! Body-free value signatures close request inputs before target execution.

use super::*;

#[path = "parameter_inputs/preflight.rs"]
mod preflight;

#[trace("FR-753-AC-11", "FR-1039-AC-20")]
#[test]
fn value_parameter_bounds_have_the_same_missing_and_supplied_inputs_on_both_routes() {
    let directory = fixture_with_program(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/workflows";
predicate Open using v(x: Integer): Boolean { x >= 0 }
verify Release using v {
 check tested claim Open method model_based_test domain M::Counter bound 20;
}
"#,
    );
    let root = directory.path();
    let document = emitted_plan(root);
    let identity = document["nodes"][0]["claim"]["node"].clone();
    let direct = json!({"model_based_test":{"clause":identity,"seed":7,"max_cases":20}});
    let plan = json!({"verification_plan":{"plan":"Release","seed":7}});
    let mut source = Vec::new();
    for request in [direct.clone(), plan.clone()] {
        let missing = run(root, false, request.clone(), &BTreeMap::new());
        assert_eq!(missing.0, 20);
        assert_eq!(missing.1["code"], "invalid_runtime_input");
        assert!(missing.1.to_string().contains("max_value_bits"));
        let mut supplied = request;
        let member = if supplied.get("model_based_test").is_some() {
            "model_based_test"
        } else {
            "verification_plan"
        };
        supplied[member]["max_value_bits"] = json!(7);
        let tested = run(root, false, supplied.clone(), &BTreeMap::new());
        assert_eq!(
            tested.0, 10,
            "the real unbounded integer reaches a negative witness"
        );
        source.push((missing, supplied, tested));
    }
    std::fs::remove_file(root.join("program.native")).unwrap();
    for (request, (missing, supplied, tested)) in [direct, plan].into_iter().zip(source) {
        let package_request = |request: Value| {
            if request.get("verification_plan").is_some() {
                package_plan(request)
            } else {
                request
            }
        };
        assert_run_equal(
            &run(root, true, package_request(request), &BTreeMap::new()),
            &missing,
        );
        assert_run_equal(
            &run(root, true, package_request(supplied), &BTreeMap::new()),
            &tested,
        );
    }
}

#[trace("FR-753-AC-11", "FR-1039-AC-20")]
#[test]
fn a_required_integer_bound_precedes_an_unsupported_callable_body() {
    let model = r#"language "ix:native" edition "1-draft";
domain "test/workflows";
object Node { rank: Int[0,9]; relationship next: Node [0,1]; }
population nodes: Node;
"#;
    let program = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/workflows";
function Connected using v(x: Integer, t: Text[0,4; nfc]): Boolean pure {
 x >= 0 and size(t) >= 0
}
verify Release using v {
 check tested claim Connected method model_based_test domain M::Node bound 20;
}
"#;
    let directory = fixture_with_model_and_program(model, program);
    let root = directory.path();
    let document = emitted_plan(root);
    let identity = document["nodes"][0]["claim"]["node"].clone();
    let direct = json!({"model_based_test":{"clause":identity,"seed":7,"max_cases":20}});
    let plan = json!({"verification_plan":{"plan":"Release","seed":7}});
    let expected: Vec<_> = [direct.clone(), plan.clone()]
        .into_iter()
        .map(|request| {
            let result = run(root, false, request, &BTreeMap::new());
            assert_eq!(
                result.0, 20,
                "the genuine source requires the integer generation bound first"
            );
            assert!(result.1.to_string().contains("max_value_bits"));
            result
        })
        .collect();
    std::fs::remove_file(root.join("program.native")).unwrap();
    for (request, expected) in [direct, package_plan(plan)].into_iter().zip(expected) {
        assert_run_equal(&run(root, true, request, &BTreeMap::new()), &expected);
    }
}

#[trace("FR-753-AC-11", "FR-1039-AC-20")]
#[test]
fn an_actual_unsupported_projection_keeps_direct_and_nonzero_plan_ownership() {
    let model = r#"language "ix:native" edition "1-draft";
domain "test/workflows";
object Node { rank: Int[0,9]; relationship next: Node [0,1]; }
population nodes: Node;
"#;
    let program = r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/workflows";
predicate Good using v(q: Int[0,2]): Boolean { q >= 0 }
function Connected using v(x: Integer, t: Text[0,4; nfc]): Boolean pure {
 x = 0 and size(t) >= 0
}
verify Release using v {
 check ready_step claim Good method model_based_test domain M::Node bound 4;
 check unsupported_step claim Connected method model_based_test domain M::Node bound 20;
 check blocked_step claim Good method model_based_test domain M::Node depends [unsupported_step] bound 1;
 check sibling_step claim Good method model_based_test domain M::Node bound 4;
}
"#;
    let directory = fixture_with_model_and_program(model, program);
    let root = directory.path();
    let document = emitted_plan(root);
    let identity = document["nodes"][1]["claim"]["node"].clone();
    std::fs::remove_file(root.join("program.native")).unwrap();
    let direct_request = json!({"model_based_test":{
        "clause":identity,"seed":7,"max_cases":20,"max_value_bits":7}});
    let control = run(root, true, direct_request.clone(), &BTreeMap::new());
    assert_eq!(control.0, 10, "{control:?}");
    assert!(control.1.get("model_based_test").is_some());
    // Admit the handoff without the witness needed by Connected's equality.
    let path = root.join("handoff/equality.json");
    let mut equality: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    assert_eq!(equality["applications"].as_array().unwrap().len(), 1);
    equality["applications"] = json!([]);
    equality["facts"] = json!([]);
    std::fs::write(path, serde_json::to_vec(&equality).unwrap()).unwrap();
    let direct = run(root, true, direct_request, &BTreeMap::new());
    assert_eq!(direct.0, 21, "{direct:?}");
    assert_eq!(direct.1["code"], "unknown_required_feature");
    assert_eq!(direct.1["cause"], "unsupported-feature");
    let plan = run(
        root,
        true,
        package_plan(json!({"verification_plan":{
        "plan":"Release","seed":7,"max_value_bits":7}})),
        &BTreeMap::new(),
    );
    assert_eq!(plan.0, 21, "{plan:?}");
    let dispositions = &plan.1["verification_plan"]["dispositions"];
    assert_eq!(dispositions["ready_step"]["status"], "tested");
    assert_eq!(dispositions["unsupported_step"]["status"], "unsupported");
    assert_eq!(dispositions["sibling_step"]["status"], "tested");
    assert_eq!(
        dispositions["unsupported_step"]["result"]["code"],
        direct.1["code"]
    );
    assert_eq!(
        dispositions["unsupported_step"]["result"]["cause"],
        direct.1["cause"]
    );
    assert_eq!(
        dispositions["unsupported_step"]["result"]["details"]["request_index"],
        1
    );
    assert_eq!(
        dispositions["blocked_step"]["blocked_by"],
        "unsupported_step"
    );
}
