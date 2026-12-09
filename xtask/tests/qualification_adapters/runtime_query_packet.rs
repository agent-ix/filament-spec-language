// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent full query packets; expected bytes/identity/usage are immutable.

use std::ffi::OsString;
use std::fs;
use std::path::PathBuf;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::Fixture;

fn packet_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../fsl-conformance/tests/fixtures/runtime_query_packet")
}

fn expected(case: &str) -> Value {
    serde_json::from_slice(
        &fs::read(packet_root().join(format!("{case}-query.expected.observation.json"))).unwrap(),
    )
    .unwrap()
}

fn packet(case: &str) -> Fixture {
    let mut fixture = Fixture::new(
        "runtime",
        "run",
        "",
        json!({"disposition":"value","value":expected(case)}),
    );
    fixture.value["vectors"][0]["id"] = json!(format!("V1-RUN-007-independent-{case}"));
    fixture.value["vectors"][0]["capability_id"] = json!("V1-RUN-007");
    fixture.value["coverage"]["primary"][0]["capability_id"] = json!("V1-RUN-007");
    fixture.value["vectors"][0]["input"]["files"] = json!([]);
    // Owner vectors run without a qualification verdict, so the formatter
    // refusal vector the fixture carries is not part of them.
    fixture.value["vectors"]
        .as_array_mut()
        .unwrap()
        .retain(|vector| vector["class"] != "refusal");
    let manifest: Value =
        serde_json::from_slice(&fs::read(packet_root().join("manifest.json")).unwrap()).unwrap();
    for entry in manifest["files"].as_array().unwrap() {
        let name = entry["file"].as_str().unwrap();
        let path = format!("inputs/{name}");
        if let Some(parent) = fixture.corpus.join(&path).parent() {
            fs::create_dir_all(parent).unwrap();
        }
        fixture.file(
            if name == format!("{case}-fixture.json") {
                "input"
            } else {
                "bytes"
            },
            &path,
            &fs::read(packet_root().join(name)).unwrap(),
        );
    }
    fixture.write();
    fixture
}

fn execute(fixture: &Fixture) -> Value {
    fixture.write();
    let mut reports =
        fsl_qualification::qualification::runtime_owner_test_fixture::execute_corpus_vectors(
            &fixture.fspec,
            &[
                OsString::from("--corpus"),
                fixture.corpus.clone().into_os_string(),
            ],
        )
        .unwrap();
    assert_eq!(reports.len(), 1);
    reports.pop().unwrap()
}

#[test]
#[trace("FR-1060-AC-3", "FR-1063-AC-1", "FR-1063-AC-2")]
fn independent_query_packets_preserve_full_native_bytes_external_identity_and_all_usage() {
    for (case, count, work, state) in [
        ("first-window", 2, 51, 1170),
        ("second-window", 1, 28, 592),
        ("snapshot", 2, 51, 1160),
    ] {
        let fixture = packet(case);
        let report = execute(&fixture);
        assert_eq!(report["outcome"], "passed", "{case}: {report}");
        assert_eq!(
            report["actual"],
            expected(case),
            "{case}: every independent expected member is compared"
        );
        let wire: Value = serde_json::from_str(
            report["actual"]["payload"]["native_bytes"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        assert_eq!(wire["outcome"]["value"]["value"], count);
        assert_eq!(report["actual"]["payload"]["usage"]["work"], work);
        assert_eq!(report["actual"]["payload"]["usage"]["state_bytes"], state);
        assert_eq!(
            report["actual"]["payload"]["usage"]
                .as_object()
                .unwrap()
                .len(),
            7
        );
        assert_eq!(wire["usage"].as_object().unwrap().len(), 6);
        assert!(
            wire.get("identity").is_none(),
            "external identity must not decorate native bytes"
        );
    }
}

#[test]
#[trace("FR-1060-AC-4", "FR-1063-AC-3")]
fn whole_query_expected_identity_usage_and_participation_mutations_fail_with_count_unchanged() {
    let mut fixture = packet("snapshot");
    let original = expected("snapshot");
    let mut changes = vec![(
        "/payload/identity".to_owned(),
        json!("foreign-external-identity"),
    )];
    for field in original["payload"]["usage"].as_object().unwrap().keys() {
        changes.push((format!("/payload/usage/{field}"), json!(999)));
    }
    for (pointer, replacement) in changes {
        let mut changed = original.clone();
        *changed.pointer_mut(&pointer).unwrap() = replacement;
        fixture.value["vectors"][0]["expected"]["value"] = changed;
        let report = execute(&fixture);
        assert_eq!(report["outcome"], "failed", "{pointer}: {report}");
        assert_eq!(
            report["actual"], original,
            "{pointer} must not decorate the actual owner result"
        );
    }
    let original_wire = original["payload"]["native_bytes"].as_str().unwrap();
    let mut native: Value = serde_json::from_str(original_wire).unwrap();
    let participation = native["outcome"]["participation"].as_array_mut().unwrap();
    assert_eq!(participation.len(), 2);
    participation.swap(0, 1);
    let start = original_wire.find("\"participation\":[").unwrap() + "\"participation\":[".len();
    let end = start + original_wire[start..].find("],\"value\":").unwrap();
    let original_members = &original_wire[start..end];
    let mut decoder = serde_json::Deserializer::from_str(original_members).into_iter::<Value>();
    decoder.next().unwrap().unwrap();
    let split = decoder.byte_offset();
    assert_eq!(&original_members[split..split + 1], ",");
    let changed_wire = format!(
        "{}{},{}{}",
        &original_wire[..start],
        &original_members[split + 1..],
        &original_members[..split],
        &original_wire[end..]
    );
    assert_eq!(
        serde_json::from_str::<Value>(&changed_wire).unwrap(),
        native
    );
    assert_eq!(&changed_wire[..start], &original_wire[..start]);
    assert_eq!(&changed_wire[end..], &original_wire[end..]);
    let mut changed = original.clone();
    changed["payload"]["native_bytes"] = json!(changed_wire);
    fixture.value["vectors"][0]["expected"]["value"] = changed;
    let report = execute(&fixture);
    assert_eq!(report["outcome"], "failed");
    assert_eq!(report["actual"], original);
}

#[test]
#[trace("FR-1060-AC-4", "FR-1060-AC-5", "FR-1063-AC-1", "FR-1063-AC-3")]
fn independently_changed_query_axes_and_removed_provisions_do_not_pass() {
    for axis in [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] {
        let fixture = packet("first-window");
        let path = fixture.corpus.join("inputs/first-window-fixture.json");
        let mut descriptor: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        descriptor["query"][axis] = json!("foreign-independent-selection");
        fs::write(path, serde_json::to_vec(&descriptor).unwrap()).unwrap();
        let report = execute(&fixture);
        assert_eq!(report["outcome"], "failed", "axis {axis}: {report}");
        assert_eq!(report["actual"]["variant"], "evaluated");
        let native: Value = serde_json::from_str(
            report["actual"]["payload"]["native_bytes"]
                .as_str()
                .unwrap(),
        )
        .unwrap();
        assert_eq!(
            native["outcome"]["status"], "refused",
            "axis {axis}: {native}"
        );
        assert_eq!(
            native["outcome"]["reason"],
            if axis == 13 {
                "foreign-relationship"
            } else {
                "foreign-authority"
            }
        );
        assert_eq!(
            report["actual"]["payload"]["usage"]
                .as_object()
                .unwrap()
                .len(),
            7
        );
    }
    let mut fixture = packet("first-window");
    fixture.value["vectors"][0]["input"]["files"]
        .as_array_mut()
        .unwrap()
        .retain(|file| file["path"] != "inputs/first-window-capture.native.json");
    let report = execute(&fixture);
    assert_eq!(
        report["outcome"], "tool-failure",
        "an unlisted byte provision is ingress, not a semantic query negative"
    );
}

#[test]
#[trace("FR-1063-AC-1")]
fn unmapped_native_context_payloads_remain_actionable_tool_failures() {
    for (case, diagnostic) in [
        ("producer", "producer admission:"),
        ("reference", "runtime reference has empty SubjectKind"),
        (
            "retention",
            "observation admission refused: observation retention limit Records exceeded",
        ),
        (
            "membership",
            "observation admission incomplete: missing membership",
        ),
    ] {
        let fixture = packet("first-window");
        if case == "producer" {
            fs::write(fixture.corpus.join("inputs/producer.original.json"), b"{}").unwrap();
        } else {
            let path = fixture.corpus.join("inputs/first-window-context.json");
            let mut context: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
            match case {
                "reference" => context["root"][0] = json!([]),
                "retention" => context["resource_limits"][0] = json!(0),
                "membership" => context["membership_complete"] = json!(false),
                _ => unreachable!("closed test cases"),
            }
            fs::write(path, serde_json::to_vec(&context).unwrap()).unwrap();
        }
        let report = execute(&fixture);
        assert_eq!(report["outcome"], "tool-failure", "{case}: {report}");
        assert_eq!(report["actual"]["pointer"], "/fixture/comparison");
        assert!(
            report["actual"]["message"]
                .as_str()
                .unwrap()
                .contains(diagnostic),
            "{case}: {report}"
        );
        assert!(
            report["actual"].get("owner").is_none(),
            "an unmapped context payload cannot become a native query observation"
        );
    }
}
