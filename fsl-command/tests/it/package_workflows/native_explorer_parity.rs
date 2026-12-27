// SPDX-License-Identifier: AGPL-3.0-or-later
//! The command composition selects native only for the complete admitted
//! profile. A semantically equal model with an opaque checked call exercises
//! the reference route as an independent oracle.

use super::*;

fn plan_result(program: &str, limits: &BTreeMap<Setting, u64>) -> (u8, Value) {
    let directory = fixture_with_program(program);
    let result = run(directory.path(), true, package_plan(plan_request()), limits);
    let safe = result.1["verification_plan"]["dispositions"]["safe"]["result"].clone();
    assert!(
        safe.is_object(),
        "the plan carries the completed model-check record: {result:?}"
    );
    (result.0, safe)
}

fn model_check_item(value: &Value) -> Option<&Value> {
    if value.get("record").is_some() && value.get("exploration").is_some() {
        return Some(value);
    }
    match value {
        Value::Array(items) => items.iter().find_map(model_check_item),
        Value::Object(items) => items.values().find_map(model_check_item),
        _ => None,
    }
}

#[trace("FR-1070-AC-5", "FR-1070-AC-8", "FR-1070-AC-9")]
#[test]
fn native_complete_profile_matches_reference_route_for_search_and_replay() {
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let reference_declarations = declarations
        .replace(
            "model M =",
            "function IsSmall using v(x: Int[0, 5]): Boolean pure { x <= 3 }\nmodel M =",
        )
        .replace(
            "invariant Small using v on M::Counter at current { self.n <= 3 }",
            "invariant Small using v on M::Counter at current { IsSmall(self.n) }",
        );
    let reference_program = format!(
        "{reference_declarations}\nverify Release using v {{\n\
         check safe claim Safe method model_check domain M::Counter bound 6;\n\
         }}\n"
    );
    for limits in [
        BTreeMap::new(),
        BTreeMap::from([(Setting::ModelCheckMaxStates, 1)]),
    ] {
        let (native_exit, native) = plan_result(PROGRAM, &limits);
        let (reference_exit, reference) = plan_result(&reference_program, &limits);
        assert_eq!(native_exit, reference_exit);
        let native_item =
            model_check_item(&native).expect("native result includes the model check item");
        let reference_item =
            model_check_item(&reference).expect("reference result includes the model check item");
        for member in ["record", "accounting", "exploration", "counterexample"] {
            assert_eq!(
                native_item.get(member),
                reference_item.get(member),
                "{member} under limits {limits:?}"
            );
        }
    }
}
