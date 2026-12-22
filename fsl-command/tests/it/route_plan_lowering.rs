// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare public command documents and exit codes with independent cohort C captures.
//! These checks cover FR-350's command outputs. The qualification adapter tests
//! cover host selection, limits, cancellation and corpus comparison.

use std::fs;
use std::path::Path;

use crate::negotiation::Fr290;
use fsl_command::{command, outcome_format};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const FIXTURES: &str = "../fsl-qualification/tests/fixtures/corpus_subjects/cohort-c";

fn compare(path: &Path, expected_exit: u8) -> Value {
    let name = path.file_stem().unwrap().to_str().unwrap();
    let (exit, bytes) = match command::run(&mut command::RunRequest::new(path, &mut Fr290)) {
        Ok(result) => {
            assert!(
                result.outcome.is_none(),
                "{name} requires its native result"
            );
            (result.exit_code, result.value.to_bytes().unwrap())
        }
        Err(error) => {
            let outcome = error.outcome_document();
            (
                outcome.category().exit_code(),
                outcome_format::outcome_document_bytes(&outcome).unwrap(),
            )
        }
    };
    assert_eq!(exit, expected_exit, "{name}");
    let expected = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURES)
        .join(format!("stdout/qsl4331-{name}.out"));
    assert_eq!(
        format!("{}\n", std::str::from_utf8(&bytes).unwrap()),
        fs::read_to_string(expected).unwrap()
    );
    serde_json::from_slice(&bytes).unwrap()
}

#[trace("FR-350-AC-79")]
#[test]
fn run021_certified_policy_plan_and_missing_policy() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let inputs = root.join("inputs");
    let stage = tempfile::tempdir().unwrap();
    for file in ["run021.native", "run021-start.json"] {
        fs::copy(inputs.join(file), stage.path().join(file)).unwrap();
    }
    let model = "plan-counter.semantic-ir.json";
    fs::copy(root.join("external").join(model), stage.path().join(model)).unwrap();
    let run = |file: &str, policy: &str, exit| {
        // STAGING.md maps only the original external model path to the staged file.
        let mut request: Value =
            serde_json::from_slice(&fs::read(inputs.join(file)).unwrap()).unwrap();
        assert_eq!(request["request"]["synthesis"]["policy"], json!([policy]));
        let source = &mut request["request"]["models"][0]["source"]["file"];
        assert_eq!(
            Path::new(source.as_str().unwrap()).file_name().unwrap(),
            model
        );
        *source = json!(model);
        let path = stage.path().join(file);
        fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        compare(&path, exit)
    };

    let result = run("run021.json", "NotFour", 0);
    let synthesis = &result["synthesis"];
    assert_eq!(synthesis["status"], "optimal");
    assert_eq!(synthesis["certification"], "certified");
    assert_eq!(synthesis["certificate"]["type"], "potential");
    assert_eq!(synthesis["certificate"]["outcome"], "accepted");
    assert_eq!(
        synthesis["replay"],
        json!({"outcome":"reproduced","steps":5})
    );
    let states = synthesis["plan"]["states"].as_array().unwrap();
    let values: Vec<_> = states
        .iter()
        .map(|state| {
            state["populations"][0]["objects"][0]["fields"]["value"]["value"]
                .as_str()
                .unwrap()
        })
        .collect();
    assert_eq!(values, ["1", "2", "3", "6", "7", "8"]);

    let refusal = run("run021-refusal.json", "MissingPolicy", 20);
    assert_eq!(refusal["category"], "refusal");
    let diagnostic = &refusal["diagnostics"][0];
    assert_eq!(diagnostic["code"], "missing_declaration");
    assert_eq!(diagnostic["cause"], "missing-name");
    assert_eq!(diagnostic["details"]["path"], "/request/synthesis/policy/0");
}

#[trace("FR-350-AC-77")]
#[test]
fn temp019_closed_trace_and_unsupported_direction() {
    let inputs = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(FIXTURES)
        .join("inputs");
    let result = compare(&inputs.join("temp019.json"), 0);
    let supported = &result["tl_lowering"];
    assert_eq!(supported["disposition"], "supported");
    assert_eq!(
        supported["classification"]["correspondence"],
        "mltl.closed-trace/v1"
    );
    assert_eq!(supported["classification"]["fragment"], "bounded-future");
    assert_eq!(supported["formula"], "G[0,3] p0");
    assert_eq!(supported["atoms"]["p0"], "holds(c.level <= 2)");

    let result = compare(&inputs.join("temp019-unsupported.json"), 21);
    let unsupported = &result["tl_lowering"];
    assert_eq!(unsupported["disposition"], "unsupported");
    assert_eq!(
        unsupported["correspondence"],
        "mltl.origin-complete-history/v1"
    );
    assert_eq!(unsupported["classified"], "mltl.closed-trace/v1");
    assert_eq!(unsupported["dimensions"], json!(["direction"]));
    assert!(unsupported.get("formula").is_none());
    assert!(unsupported.get("atoms").is_none());
}
