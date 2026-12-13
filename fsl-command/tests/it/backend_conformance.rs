// SPDX-License-Identifier: AGPL-3.0-or-later
//! Execution identity is metadata beside the backend-neutral outcome.

use filament_eval::ExecutionBackendChoice;
use fsl_command::command::{self, RunExecution, RunRequest};
use fsl_eval::execution::{Interpreter, SuppliedBackends};
use ix_trace_rs::trace;
use serde_json::json;

#[trace("FR-100-AC-27", "FR-279-AC-7", "FR-295-AC-4", "FR-296-AC-4")]
#[test]
fn supplied_backend_identity_survives_plain_and_requirement_calls() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function seven using v(): Integer pure { 7 }").unwrap();
    let path = directory.path().join("run.json");
    let backends = SuppliedBackends {
        jit: Some(&Interpreter),
        aot: None,
    };
    for requirements in [None, Some(json!({}))] {
        let mut call = json!({"function":"seven", "arguments":[]});
        if let Some(requirements) = requirements {
            call["requirements"] = requirements;
        }
        std::fs::write(&path, serde_json::to_vec(&json!({"format":"native-run/1", "request": {
            "models":[], "program":{"source":{"file":"unit.native", "authority":"backend-contract", "identity":"unit", "document":"Contract", "formal_revision":1}}, "call":call,
        }})).unwrap()).unwrap();
        let run = |backend| {
            command::run(&RunRequest {
                execution: Some(RunExecution {
                    backend,
                    implementations: &backends,
                }),
                ..RunRequest::new(&path, &crate::negotiation::Fr290)
            })
            .expect("the supplied backend runs")
        };
        let interpreted = run(ExecutionBackendChoice::Interpreter);
        let supplied = run(ExecutionBackendChoice::Jit);
        assert_eq!(
            interpreted.backend(),
            Some(ExecutionBackendChoice::Interpreter)
        );
        assert_eq!(supplied.backend(), Some(ExecutionBackendChoice::Jit));
        assert_eq!(interpreted.value.as_value()["backend"], "interpreter");
        assert_eq!(supplied.value.as_value()["backend"], "jit");
        assert_eq!(
            fsl_command::outcome_format::outcome_document_bytes(
                interpreted.outcome.as_ref().unwrap()
            )
            .unwrap(),
            fsl_command::outcome_format::outcome_document_bytes(supplied.outcome.as_ref().unwrap())
                .unwrap()
        );
        assert_eq!(
            interpreted.value.as_value()["outcome"],
            supplied.value.as_value()["outcome"]
        );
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
    assert_eq!(output.backend(), None);
    assert!(output.value.as_value().get("backend").is_none());
    assert_eq!(output.value.as_value()["outcome"]["kind"], "incomplete");
}

#[trace("FR-100-AC-27")]
#[test]
fn evaluator_origin_refusal_retains_the_executed_backend() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function narrow using v(x: Int[0,9]): Int[0,9] pure { x + x }").unwrap();
    let path = directory.path().join("run.json");
    std::fs::write(&path, serde_json::to_vec(&json!({"format":"native-run/1", "request": {
        "models":[], "program":{"source":{"file":"unit.native", "authority":"backend-contract", "identity":"refusal", "document":"Contract", "formal_revision":1}},
        "call":{"function":"narrow", "arguments":[{"parameter":"x", "value":{"type":"integer", "value":"9"}}]},
    }})).unwrap()).unwrap();
    let result = command::run(&RunRequest::new(&path, &crate::negotiation::Fr290))
        .expect("an evaluated refusal has a result");
    assert_eq!(result.backend(), Some(ExecutionBackendChoice::Interpreter));
    assert_eq!(result.value.as_value()["backend"], "interpreter");
    assert_eq!(result.value.as_value()["outcome"]["kind"], "refused");
}
