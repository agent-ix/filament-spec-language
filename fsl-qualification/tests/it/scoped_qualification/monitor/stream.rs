// SPDX-License-Identifier: AGPL-3.0-or-later
//! Incremental monitor qualification against the two published stream captures.

use super::*;
use fsl_qualification::{qualification::Execution, Error};

const CAP: &str = "V1-RUN-004";
const POSITIVE: &str = "V1-RUN-004-positive";
const REFUSAL: &str = "V1-RUN-004-refusal";
const REQUEST: &str = "inputs/run-004-positive-stream.json";
const RECORDS: &str = "inputs/run-004-positive-records.jsonl";

/// Retain the published primary, both original vectors and only their listed files.
pub(super) fn stream_fixture() -> Fixture {
    let mut fixture = Fixture::new();
    let root = fixture
        .fspec
        .join("proposals/conformance-corpus-v1/fixtures");
    let mut corpus: Value =
        serde_json::from_slice(&std::fs::read(root.join("complete-v1.json")).unwrap()).unwrap();
    let pair = corpus["vectors"].as_array_mut().unwrap();
    pair.retain(|row| row["capability_id"] == CAP);
    pair.sort_by_key(|row| row["id"] != POSITIVE);
    assert_eq!(pair.len(), 2);
    assert_eq!(pair[0]["id"], POSITIVE);
    assert_eq!(pair[1]["id"], REFUSAL);
    for row in pair {
        for file in row["input"]["files"].as_array().unwrap() {
            let path = file["path"].as_str().unwrap();
            fixture.file(path, &std::fs::read(root.join(path)).unwrap());
        }
    }
    corpus["coverage"]["primary"]
        .as_array_mut()
        .unwrap()
        .retain(|row| row["capability_id"] == CAP);
    corpus["coverage"]["criteria_rollups"] = json!([]);
    corpus["coverage"]["consumer_rollups"] =
        json!([{"consumer_type":"runtime","capability_ids":[CAP]}]);
    corpus["results"] = json!([]);
    fixture.document = corpus;
    fixture.write();
    fixture
}

fn execute(fixture: &Fixture) -> Execution {
    let mut inputs = fixture.inputs(&[CAP]);
    inputs.parity_count = Some(1);
    qualify::execute_with_backends(
        &inputs,
        &[(ExecutionBackendChoice::Jit, &InterpreterBackedJit, None)],
    )
    .unwrap()
}

#[test]
#[trace("FR-350-AC-82")]
fn published_pair_keeps_the_exact_stream_and_record_local_refusal() {
    let fixture = stream_fixture();
    let execution = execute(&fixture);
    assert_eq!(execution.outcome.code, 0, "{}", execution.outcome.stdout);
    assert_eq!(execution.outputs.len(), 2);
    for (index, id, exit) in [(0, POSITIVE, 10), (1, REFUSAL, 0)] {
        let expected = &fixture.document["vectors"][index]["expected"]["value"];
        assert_eq!(expected["exit_code"], exit);
        let bytes = &execution.outputs[id];
        assert_eq!(bytes, expected["jsonl"].as_str().unwrap().as_bytes());
        let mut lines = bytes
            .strip_suffix(b"\n")
            .expect("final LF")
            .split(|b| *b == b'\n')
            .map(|line| serde_json::from_slice::<Value>(line).unwrap());
        let summary = lines.next_back().unwrap();
        assert_eq!(summary["format"], "filament.monitor-summary/1");
        assert_eq!(summary["records"], 5);
        let events: Vec<_> = lines.collect();
        if id == POSITIVE {
            assert_eq!(events.len(), 4);
            for (event, clause, truth) in
                [(&events[2], "Reaches", true), (&events[3], "Never", false)]
            {
                assert_eq!(event["clause"], clause);
                assert_eq!(event["settlement"]["step"], "3");
                assert_eq!(event["settled"], true);
                assert_eq!(event["disposition"]["truth"], truth);
            }
        } else {
            assert_eq!(events.len(), 2);
            assert_eq!(events[1]["record"], 4);
            assert_eq!(events[1]["category"], "refusal");
            assert_eq!(summary["refused"], 1);
            assert_eq!(
                summary["ledger"]["entries"][0]["covered"]
                    .as_array()
                    .unwrap()
                    .len(),
                2
            );
        }
    }
}

#[test]
#[trace("FR-350-AC-82")]
fn caller_token_limit_reaches_both_monitor_compilations() {
    let fixture = stream_fixture();
    let mut inputs = fixture.inputs(&[CAP]);
    inputs
        .operands
        .extend([OsString::from("--limit"), OsString::from("s1.tokens=1")]);
    let execution = qualify::execute(&inputs).unwrap();
    let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
    assert!(execution.outputs.is_empty());
    let vectors = report["capabilities"][0]["vectors"].as_array().unwrap();
    assert_eq!(vectors.len(), 2, "{report}");
    for vector in vectors {
        let actual = &vector["actual"];
        assert_eq!(actual["category"], "incomplete", "{actual}");
        let diagnostic = &actual["diagnostics"][0];
        assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{actual}");
        assert_eq!(diagnostic["cause"], "token-count-exceeded", "{actual}");
    }
}

fn schema_refusal(fixture: &Fixture, pointer: &str) {
    fixture.write();
    let error = qualify::execute(&fixture.inputs(&[CAP]))
        .err()
        .expect("no verdict");
    assert_eq!(error.exit_code(), 2);
    let Error::QualificationRefusal(message) = error else {
        panic!("expected a schema refusal")
    };
    assert!(
        message.contains(pointer) && message.contains("fails schema"),
        "{pointer}: {message}"
    );
}

#[test]
#[trace("FR-350-AC-83", "FR-353-AC-4")]
fn wrong_stream_file_roles_refuse_the_corpus() {
    let mut fixture = stream_fixture();
    let files = fixture.document["vectors"][0]["input"]["files"].clone();
    let mut missing = files.clone();
    missing.as_array_mut().unwrap().pop();
    let mut duplicate = files.clone();
    duplicate[2]["kind"] = duplicate[0]["kind"].clone();
    let mut extra = files;
    extra
        .as_array_mut()
        .unwrap()
        .push(json!({"kind":"model","path":"other.json"}));
    for roles in [missing, duplicate, extra] {
        fixture.document["vectors"][0]["input"]["files"] = roles;
        schema_refusal(&fixture, "/vectors/0/input/files");
    }
}

#[test]
#[trace("FR-350-AC-84", "FR-353-AC-4")]
fn malformed_stream_oracles_refuse_the_corpus() {
    let mut fixture = stream_fixture();
    let original = fixture.document["vectors"][0]["expected"].clone();
    let mut invalid = vec![
        json!({"disposition":"refusal","code":"invalid_runtime_input","cause":"invalid-value"}),
    ];
    for key in ["exit_code", "jsonl"] {
        let mut missing = original.clone();
        missing["value"].as_object_mut().unwrap().remove(key);
        invalid.push(missing);
    }
    let mut extra = original.clone();
    extra["value"]["other"] = json!(false);
    invalid.push(extra);
    for exit in [json!(0.5), json!(-1), json!(256), json!("10")] {
        let mut changed = original.clone();
        changed["value"]["exit_code"] = exit;
        invalid.push(changed);
    }
    let stream = original["value"]["jsonl"].as_str().unwrap();
    for text in [
        json!([]),
        json!(""),
        json!(stream.replace('\n', "\r\n")),
        json!(stream.strip_suffix('\n').unwrap()),
    ] {
        let mut changed = original.clone();
        changed["value"]["jsonl"] = text;
        invalid.push(changed);
    }
    for expected in invalid {
        fixture.document["vectors"][0]["expected"] = expected;
        schema_refusal(&fixture, "/vectors/0/expected");
    }
}

/// Only the altered positive fails. Its sibling still contributes genuine passed bytes.
fn failed_positive(fixture: &Fixture, status: &str) -> Value {
    let execution = execute(fixture);
    let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
    assert_eq!(execution.outcome.code, 1, "{report}");
    assert_eq!(execution.outputs.len(), 1, "{report}");
    assert_eq!(
        execution.outputs[REFUSAL],
        fixture.document["vectors"][1]["expected"]["value"]["jsonl"]
            .as_str()
            .unwrap()
            .as_bytes()
    );
    let capability = &report["capabilities"][0];
    assert_eq!(capability["outcome"], status, "{report}");
    let vector = &capability["vectors"][0];
    assert_eq!(vector["id"], POSITIVE);
    assert_eq!(vector["outcome"], status);
    vector["actual"].clone()
}

#[test]
#[trace("FR-350-AC-84")]
fn changed_exit_and_schema_valid_stream_mutations_fail_the_exact_comparison() {
    let mut fixture = stream_fixture();
    let original = fixture.document["vectors"][0]["expected"]["value"].clone();
    let text = original["jsonl"].as_str().unwrap();
    let lines: Vec<_> = text.split_inclusive('\n').collect();
    let mut swapped = lines.clone();
    swapped.swap(0, 1);
    for (exit, stream) in [
        (0, text.to_owned()),
        (10, lines[1..].concat()),
        (10, lines[..lines.len() - 1].concat()),
        (10, format!("{}{text}", lines[0])),
        (10, swapped.concat()),
        (10, text.replacen("pending", "changed", 1)),
        (10, text.replacen('{', "{ ", 1)),
    ] {
        fixture.document["vectors"][0]["expected"]["value"] =
            json!({"exit_code":exit,"jsonl":stream});
        fixture.write();
        assert_eq!(failed_positive(&fixture, "failed"), original);
    }
}

#[test]
#[trace("FR-350-AC-83")]
fn the_listed_bytes_supply_the_records_even_with_the_original_stream_on_disk() {
    let mut fixture = stream_fixture();
    let records = std::fs::read(fixture.corpus.join(RECORDS)).unwrap();
    let first = records.split_inclusive(|b| *b == b'\n').next().unwrap();
    fixture.file("inputs/short.jsonl", first);
    let files = fixture.document["vectors"][0]["input"]["files"]
        .as_array_mut()
        .unwrap();
    let stream = files
        .iter_mut()
        .find(|file| file["kind"] == "bytes")
        .unwrap();
    stream["path"] = json!("inputs/short.jsonl");
    fixture.write();
    let actual = failed_positive(&fixture, "failed");
    let summary = actual["jsonl"]
        .as_str()
        .unwrap()
        .lines()
        .next_back()
        .unwrap();
    let summary: Value = serde_json::from_str(summary).unwrap();
    assert_eq!(summary["format"], "filament.monitor-summary/1");
    assert_eq!(summary["records"], 1);
}

fn rejected(fixture: &Fixture, cause: &str, pointer: &str) {
    let actual = failed_positive(fixture, "tool-failure");
    assert_eq!(actual["cause"], cause, "{actual}");
    assert_eq!(actual["pointer"], pointer, "{actual}");
}

#[test]
#[trace("FR-350-AC-83")]
fn batch_target_and_provider_items_cannot_switch_the_stream_route() {
    let fixture = stream_fixture();
    let request: Value =
        serde_json::from_slice(&std::fs::read(fixture.corpus.join(REQUEST)).unwrap()).unwrap();
    // FR-644-AC-8's provider claim is declared in the source. The item and
    // the target are inline so neither can fail for an unlisted file.
    let target = json!({
        "counter":"tick","unit":"step","width_bits":16,
        "uncertainty":{"kind":"rational","numerator":"0","denominator":"1"},
        "max_event_rate":null,"max_reading_gap":1
    });
    let items =
        json!([{"claim":"Even","kind":"value-validity","backend":"fsl.test-recording-provider"}]);
    for (member, value) in [
        ("records", json!("run-004-positive-records.jsonl")),
        ("target", target),
        ("items", items),
    ] {
        if member == "items" {
            let path = "inputs/run-004-positive.native";
            let mut source = std::fs::read(fixture.corpus.join(path)).unwrap();
            source.extend_from_slice(
                b"\nfunction Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n",
            );
            fixture.file(path, &source);
        }
        let mut changed = request.clone();
        changed["request"][member] = value;
        fixture.file(REQUEST, &serde_json::to_vec(&changed).unwrap());
        rejected(&fixture, "corpus-decode", &format!("/request/{member}"));
    }
}

#[test]
#[trace("FR-350-AC-83")]
fn unlisted_dependencies_and_unreadable_input_fail_only_the_referring_vector() {
    let fixture = stream_fixture();
    // An exact copy exists on disk but is absent from the referring vector's list.
    let source = std::fs::read(fixture.corpus.join("inputs/run-004-positive.native")).unwrap();
    fixture.file("inputs/unlisted.native", &source);
    let request = std::fs::read(fixture.corpus.join(REQUEST)).unwrap();
    let mut changed: Value = serde_json::from_slice(&request).unwrap();
    changed["request"]["program"]["source"]["file"] = json!("unlisted.native");
    fixture.file(REQUEST, &serde_json::to_vec(&changed).unwrap());
    rejected(&fixture, "corpus-decode", "/request/program/source/file");
    fixture.file(REQUEST, &request);

    // Check every record, including references after a valid sample.
    let path = fixture.corpus.join(RECORDS);
    let records = std::fs::read(&path).unwrap();
    let mut stream = records
        .split_inclusive(|b| *b == b'\n')
        .next()
        .unwrap()
        .to_vec();
    stream.extend_from_slice(b"{\"checkpoint\":\"unlisted.state\"}\n");
    let unlisted = "inputs/unlisted.state";
    fixture.file(unlisted, b"unchanged");
    fixture.file(RECORDS, &stream);
    rejected(&fixture, "corpus-decode", "/records/1/checkpoint");
    assert_eq!(
        std::fs::read(fixture.corpus.join(unlisted)).unwrap(),
        b"unchanged"
    );
    std::fs::remove_file(path).unwrap();
    rejected(&fixture, "input-io", RECORDS);
}

#[test]
#[trace("FR-350-AC-83")]
fn monitor_only_applicability_stays_outside_default_qualification() {
    let mut fixture = stream_fixture();
    fixture.document["coverage"]["primary"][0]["applicability"]["consumer_types"] =
        json!(["monitor"]);
    fixture.document["coverage"]["consumer_rollups"][0]["consumer_type"] = json!("monitor");
    for row in fixture.document["vectors"].as_array_mut().unwrap() {
        row["subject"]["consumer_type"] = json!("monitor");
        row["applicability"]["consumer_types"] = json!(["monitor"]);
    }
    fixture.write();
    let error = qualify::execute(&fixture.inputs(&[]))
        .err()
        .expect("no default runtime scope");
    assert!(matches!(
        error,
        Error::QualificationScopeRefusal {
            cause: QualificationCause::EmptyScope,
            ..
        }
    ));
}
