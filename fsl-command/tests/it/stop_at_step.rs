// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-277-AC-17: `command::run` stops a function call before a named
//! evaluator dispatch.

use std::num::NonZeroU64;
use std::path::Path;

use fsl_command::command::{self, RunRequest, RunResult};
use ix_trace_rs::trace;
use serde_json::json;

const RUN_FIXTURE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../tests/fixtures/spine-run.native"
);

fn run_lt(directory: &Path, step: Option<u64>) -> RunResult {
    std::fs::write(
        directory.join("program.native"),
        std::fs::read(RUN_FIXTURE).unwrap(),
    )
    .unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [],
        "program": {"source": {"file": "program.native", "authority": "agent-ix",
            "identity": "test:stop-at-step", "document": "SpineRun", "formal_revision": 1}},
        "call": {"function": "lt", "arguments": [
            {"parameter": "a", "value": {"type": "integer", "value": "2"}},
            {"parameter": "b", "value": {"type": "integer", "value": "5"}}]}}});
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    command::run(&mut RunRequest {
        stop_at_step: step.map(|step| filament_eval::StopAtStep {
            step: NonZeroU64::new(step).unwrap(),
            cause: filament_exact::CancelCause::Requested,
        }),
        ..RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap_or_else(|error| panic!("run refused: {error:?}"))
}

fn outcome_kind(result: &RunResult) -> String {
    result.value.as_value()["outcome"]["kind"]
        .as_str()
        .expect("an outcome kind")
        .to_owned()
}

#[test]
#[trace("FR-277-AC-17")]
fn a_set_step_stops_the_call_and_the_stop_repeats() {
    let directory = tempfile::tempdir().unwrap();
    let stopped = run_lt(directory.path(), Some(1));
    assert_eq!(outcome_kind(&stopped), "incomplete");
    assert_eq!(stopped.value.as_value()["outcome"]["limit"], "cancelled");
    assert_eq!(stopped.exit_code, 22);

    let again = run_lt(directory.path(), Some(1));
    assert_eq!(again.value.as_value(), stopped.value.as_value());
    assert_eq!(again.exit_code, stopped.exit_code);

    let past_last = run_lt(directory.path(), Some(u64::MAX));
    assert_eq!(outcome_kind(&past_last), "completed");
}

#[test]
#[trace("FR-277-AC-17")]
fn an_unset_step_runs_the_call_to_completion() {
    let directory = tempfile::tempdir().unwrap();
    let result = run_lt(directory.path(), None);
    assert_eq!(outcome_kind(&result), "completed");
    assert_eq!(result.exit_code, 0);
    assert_eq!(
        result.value.as_value()["outcome"]["value"],
        json!({"type": "boolean", "value": true})
    );
}
