// SPDX-License-Identifier: AGPL-3.0-or-later
//! Execution identity is metadata beside the backend-neutral outcome.

use filament_eval::ExecutionBackendChoice;
use fsl_command::command::{self, RunExecution, RunRequest};
use fsl_eval::execution::{Interpreter, SuppliedBackends};
use ix_trace_rs::trace;
use serde_json::json;

#[trace("FR-100-AC-27", "FR-279-AC-7", "FR-296-AC-2", "FR-296-AC-6")]
#[test]
fn misplaced_interpreter_and_missing_supply_refuse_plain_and_requirement_calls() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function seven using v(): Integer pure { 7 }").unwrap();
    let path = directory.path().join("run.json");
    for requirements in [None, Some(json!({}))] {
        let mut call = json!({"function":"seven", "arguments":[]});
        if let Some(requirements) = requirements {
            call["requirements"] = requirements;
        }
        std::fs::write(&path, serde_json::to_vec(&json!({"format":"native-run/1", "request": {
            "models":[], "program":{"source":{"file":"unit.native", "authority":"backend-contract", "identity":"unit", "document":"Contract", "formal_revision":1}}, "call":call,
        }})).unwrap()).unwrap();
        for backends in [
            SuppliedBackends::default(),
            SuppliedBackends {
                jit: Some(&Interpreter),
                aot: Some(&Interpreter),
            },
        ] {
            for backend in [ExecutionBackendChoice::Jit, ExecutionBackendChoice::Aot] {
                let failure = command::run(&RunRequest {
                    execution: Some(RunExecution {
                        backend,
                        implementations: &backends,
                    }),
                    ..RunRequest::new(&path, &crate::negotiation::Fr290)
                })
                .expect_err("missing or misplaced implementation cannot execute");
                assert!(
                    matches!(failure.cause, command::RunCause::SpineRun(ref refusal)
                    if matches!(refusal.as_ref(), fsl_replay::spine::RunRefusal::Unsupported(entry)
                        if entry.backend == backend && matches!(entry.cause, filament_eval::UnsupportedCause::NotSupplied))),
                    "{failure:?}"
                );
            }
        }
    }
}

#[trace("FR-100-AC-27")]
#[test]
fn relationship_admission_carries_no_executed_backend() {
    let output = crate::workflow_relationship_navigation::run_selected_typed(
        "shipments",
        "o1",
        vec![],
        Some(crate::native_run_relationships::backend_contract_relationship_selection()),
    )
    .expect("admission produces its result document");
    assert!(output.value.as_value().get("backend").is_none());
    assert_eq!(output.value.as_value()["outcome"]["kind"], "incomplete");
}

#[trace("FR-100-AC-27")]
#[test]
fn evaluator_origin_refusal_retains_the_executed_backend() {
    let result =
        crate::workflow_relationship_navigation::run_selected_typed("refunds", "o1", vec![], None)
            .expect("the evaluator refuses the missing complete relationship extent");
    assert_eq!(result.value.as_value()["backend"], "interpreter");
    assert_eq!(result.value.as_value()["outcome"]["kind"], "refused");
    assert_eq!(
        result.value.as_value()["outcome"]["code"],
        "incomplete_population"
    );
    assert_eq!(
        result.value.as_value()["outcome"]["cause"],
        "incomplete-scope"
    );
}
