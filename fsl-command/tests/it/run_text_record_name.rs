// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-865 rule 4: the text of a single-call run whose result is a record
//! names the record by its declared name, while the outcome JSON keeps the
//! value's FR-120 declaration identity text.

use fsl_command::command;
use fsl_inspect::{render_outcome, RenderForm};
use fsl_replay::RenderLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const PROGRAM: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
enum Color { Red, Green }
record Point { x: Int[0, 9]; }
record Shape { corners: Sequence<Point>[0, 3]; color: Color; }
function make_point using v(): Point pure { Point{x: 0} }
function make_shape using v(): Shape pure { Shape{corners: sequence[Point{x: 0}, Point{x: 2}], color: Color::Green} }
"#;

fn request(directory: &Path, function: &str) -> PathBuf {
    std::fs::write(directory.join("program.native"), PROGRAM).expect("program writes");
    let request = json!({"format": "native-run/1", "request": {
        "models": [],
        "program": {"source": {"file": "program.native", "authority": "agent-ix",
            "identity": "example:rec", "document": "Records", "formal_revision": 1}},
        "call": {"function": function, "arguments": []},
    }});
    let path = directory.join(format!("{function}.json"));
    std::fs::write(
        &path,
        serde_json::to_vec(&request).expect("request serializes"),
    )
    .expect("request writes");
    path
}

/// The text and JSON renderings of one call's outcome, and the outcome
/// document's own JSON bytes.
fn run(function: &str) -> (String, Vec<u8>, Vec<u8>) {
    let directory = tempfile::tempdir().expect("temporary directory");
    let path = request(directory.path(), function);
    let result = command::run(&mut command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the call completes");
    assert_eq!(result.exit_code, 0);
    let document = result.outcome.as_ref().expect("a call run has an outcome");
    let sources = crate::render_sources(result.sources());
    let render = |form| {
        let render_context = fsl_replay::test_support::FixtureContext::new();
        render_outcome(
            document,
            form,
            &sources,
            RenderLimits::default(),
            render_context.bounds(),
            render_context.storage(),
        )
        .expect("the outcome renders")
    };
    let text = render(RenderForm::Text).value().as_str().to_owned();
    let json = render(RenderForm::Json).value().bytes().to_vec();
    let bytes = fsl_command::outcome_format::outcome_document_bytes(document)
        .expect("outcome document serializes");
    (text, json, bytes)
}

/// FR-865-AC-2: a completed record result's text line spells the record by
/// its declared name; the JSON keeps the FR-120 `name` member (FR-120-AC-4's
/// declaration identity text).
#[test]
#[trace("FR-865-AC-2")]
fn run_text_mode_prints_declared_record_name() {
    let (text, json, bytes) = run("make_point");
    assert!(
        text.ends_with("\nresult: completed Point { x: 0 }\n"),
        "{text}"
    );
    assert!(!text.contains(r#"{"node":"#), "{text}");
    assert_eq!(json, bytes, "the JSON rendering is the outcome document");
    let document: Value = serde_json::from_slice(&bytes).expect("outcome JSON parses");
    assert_eq!(
        document["result"]["value"],
        json!({"type": "record", "name": r#"{"node":"Point","package":"example:rec"}"#,
            "fields": [{"name": "x", "value": {"type": "integer", "value": "0"}}]}),
        "{document}"
    );

    let (text, json, bytes) = run("make_shape");
    assert!(
        text.ends_with(
            "\nresult: completed Shape { corners: [Point { x: 0 }, Point { x: 2 }], color: Color::Green }\n"
        ),
        "{text}"
    );
    assert_eq!(json, bytes);
}
