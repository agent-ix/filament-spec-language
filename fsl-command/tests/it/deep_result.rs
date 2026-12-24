// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-650: a completed value is written at any depth, through the command and
//! on a small native stack.

use fsl_command::command::{self, RunRequest};
use ix_trace_rs::trace;
use serde_json::json;

const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    record Link { head: Int[0,9]; tail: Option<Link>; }\n\
    function chain using v(n: Int[0,100000]): Option<Link> pure decreases(n) \
    { if n = 0 then none else Some(Link { head: 7, tail: chain(n - 1) }) }\n";

/// The links of the chain: a form about four times as deep in JSON levels.
const LINKS: usize = 5_000;

#[test]
#[trace("FR-650-AC-13", "FR-356-AC-14")]
fn a_deep_completed_value_is_written_on_a_small_stack() {
    let directory = tempfile::tempdir().expect("a directory");
    std::fs::write(directory.path().join("chain.native"), PROGRAM).expect("the program");
    let request = json!({"format": "native-run/1", "request": {
        "models": [],
        "program": {"source": {"file": "chain.native", "authority": "agent-ix",
            "identity": "test:chain", "document": "Chain", "formal_revision": 1}},
        "call": {"function": "chain", "arguments": [
            {"parameter": "n", "value": {"type": "integer", "value": LINKS.to_string()}}]},
    }});
    let path = directory.path().join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).expect("the request"))
        .expect("the request file");
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let mut negotiation = crate::negotiation::Fr290;
            let result = command::run(&mut RunRequest::new(&path, &mut negotiation))
                .expect("the run completes");
            assert_eq!(result.exit_code, 0);
            let native = result.value.to_bytes().expect("the run result encodes");
            let document = result.outcome.as_ref().expect("a lifecycle outcome");
            let lifecycle = fsl_command::outcome_format::outcome_document_bytes(document)
                .expect("the outcome encodes");
            for bytes in [native, lifecycle] {
                let text = String::from_utf8(bytes).expect("canonical JSON is UTF-8");
                assert_eq!(text.matches("\"head\"").count(), LINKS);
            }
        })
        .expect("the thread starts")
        .join()
        .expect("the run, its documents and their disposal fit the small stack");
}
