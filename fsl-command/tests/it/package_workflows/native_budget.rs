// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cancellation and horizon stops remain typed on package execution.

use super::*;

#[trace("FR-753-AC-11", "FR-1039-AC-20")]
#[test]
fn actual_native_preparation_cancellation_keeps_direct_and_nonzero_plan_categories() {
    use fsl_analyze::analyze::document::Negotiate;
    use fsl_analyze::analyze::{ClaimItem, DispositionDiagnostic};
    use fsl_route::{routing::RouteDisposition, CandidateOutcome};
    struct CancelAfterNegotiation(filament_exact::Cancel);
    impl Negotiate for CancelAfterNegotiation {
        fn negotiate(
            &mut self,
            _: &ClaimItem,
            _: &CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop>
        {
            self.0.cancel(filament_exact::CancelCause::Requested);
            Ok((RouteDisposition::Unsupported, None))
        }
    }
    let declarations = PROGRAM.split("verify Release").next().unwrap();
    let directory = fixture_with_program(&format!("{declarations}\nverify Release using v {{\ncheck first_step claim Safe method model_based_test domain M::Counter bound 6;\ncheck second claim Ready method model_based_test domain M::Counter bound 1;\ncheck dependent claim Ready method model_based_test domain M::Counter depends [second] bound 1;\ncheck unbounded claim Ready method model_based_test domain M::Counter;\n}}\n"));
    let root = directory.path();
    emitted_plan(root);
    std::fs::remove_file(root.join("program.native")).unwrap();
    let run_cancelled =
        |member: Value, cancel: &filament_exact::Cancel, negotiate: &mut dyn Negotiate| {
            let mut member = member;
            member["models"] = models();
            member["package"] = json!({"directory":"handoff"});
            let path = root.join("cancelled.json");
            std::fs::write(
                &path,
                serde_json::to_vec(&json!({"format":"native-run/1","request":member})).unwrap(),
            )
            .unwrap();
            let mut request = RunRequest {
                cancel: Some(cancel),
                ..RunRequest::new(&path, negotiate)
            };
            match command::run(&mut request) {
                Ok(result) => (result.exit_code, result.value.as_value().clone()),
                Err(error) => (error.category().exit_code(), error.value().unwrap()),
            }
        };
    let direct_cancel = filament_exact::Cancel::new();
    direct_cancel.cancel(filament_exact::CancelCause::Requested);
    let direct = run_cancelled(
        model_test("Ready"),
        &direct_cancel,
        &mut crate::negotiation::Fr290,
    );
    assert_eq!(direct.0, 22);
    assert_eq!(direct.1["code"], "cancelled");
    let cancel = filament_exact::Cancel::new();
    let plan = run_cancelled(
        package_plan(plan_request()),
        &cancel,
        &mut CancelAfterNegotiation(cancel.clone()),
    );
    assert_eq!(
        plan.0, 21,
        "FR-285 preserves the unsupported first step in the mixed plan category"
    );
    let dispositions = &plan.1["verification_plan"]["dispositions"];
    assert_eq!(dispositions["second"]["status"], "incomplete");
    assert_eq!(dispositions["second"]["result"]["code"], direct.1["code"]);
    assert_eq!(dispositions["second"]["result"]["cause"], direct.1["cause"]);
    assert_eq!(
        dispositions["second"]["result"]["details"]["request_index"],
        1
    );
    assert_eq!(dispositions["dependent"]["blocked_by"], "second");
    assert_eq!(dispositions["unbounded"]["status"], "unsupported");
    assert_eq!(
        dispositions["unbounded"]["result"]["refusal"]["cause"],
        "unbounded-extent"
    );
}

#[trace("FR-753-AC-11", "FR-1039-AC-20")]
#[test]
fn an_actual_clause_construction_horizon_stop_is_incomplete_on_both_routes() {
    let declarations = PROGRAM
        .split("verify Release")
        .next()
        .unwrap()
        .replace("always[0,5]", "always[0,18446744073709551614] always[0,1]");
    let directory = fixture_with_program(&format!("{declarations}\nverify Release using v {{\ncheck first_step claim Ready method model_based_test domain M::Counter bound 1;\ncheck second claim Safe method model_based_test domain M::Counter bound 1;\ncheck blocked claim Ready method model_based_test domain M::Counter depends [second] bound 1;\ncheck sibling_step claim Ready method model_based_test domain M::Counter bound 1;\n}}\n"));
    let root = directory.path();
    emitted_plan(root);
    overflow_emitted_horizon(&root.join("handoff"));
    overflow_emitted_horizon(&root.join("plan.json"));
    fsl_command::checked_handoff::verify(&root.join("handoff"))
        .expect("the overflow changes a runtime horizon, not strict package admission");
    std::fs::remove_file(root.join("program.native")).unwrap();
    let direct = run(root, true, model_test("Safe"), &BTreeMap::new());
    assert_eq!(
        direct.0, 22,
        "code{},cause{}",
        direct.1["code"], direct.1["cause"]
    );
    assert_eq!(direct.1["code"], "stage_limit_exceeded");
    let plan = run(root, true, package_plan(plan_request()), &BTreeMap::new());
    assert_eq!(plan.0, 22);
    let dispositions = &plan.1["verification_plan"]["dispositions"];
    assert_eq!(dispositions["first_step"]["status"], "tested");
    assert_eq!(dispositions["second"]["status"], "incomplete");
    assert_eq!(dispositions["second"]["result"]["code"], direct.1["code"]);
    assert_eq!(dispositions["second"]["result"]["cause"], direct.1["cause"]);
    assert_eq!(
        dispositions["second"]["result"]["details"]["request_index"],
        1
    );
    assert_eq!(dispositions["blocked"]["blocked_by"], "second");
    assert_eq!(dispositions["sibling_step"]["status"], "tested");
}

fn overflow_emitted_horizon(path: &Path) {
    fn replace(value: &mut Value) {
        match value {
            Value::String(text) if text == "18446744073709551614" => {
                *text = "18446744073709551615".into();
            }
            Value::Number(number) if number.as_u64() == Some(u64::MAX - 1) => {
                *number = u64::MAX.into();
            }
            Value::Array(values) => values.iter_mut().for_each(replace),
            Value::Object(values) => values.values_mut().for_each(replace),
            _ => {}
        }
    }
    if path.is_dir() {
        for entry in std::fs::read_dir(path).unwrap() {
            overflow_emitted_horizon(&entry.unwrap().path());
        }
    } else if path
        .extension()
        .is_some_and(|extension| extension == "json")
    {
        let Ok(mut document) = serde_json::from_slice::<Value>(&std::fs::read(path).unwrap())
        else {
            // Model source provisions may have a .json path while holding native text.
            return;
        };
        replace(&mut document);
        std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
    }
}
