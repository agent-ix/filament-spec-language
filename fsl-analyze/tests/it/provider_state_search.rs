// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-331 BP-80 over the pinned provider schema and published vectors.

use crate::provider_schema_support::{assert_valid, provider_definition};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn document(vectors: &Value, name: &str) -> Value {
    vectors["positive"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["name"] == name)
        .unwrap_or_else(|| panic!("missing provider vector {name}"))["document"]
        .clone()
}

#[test]
#[trace("FSpec-FR-331-AC-75")]
fn global_search_options_require_a_protocol_and_exclude_recording_and_compensation() {
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    let schema = provider_definition("RequestItem");
    for name in [
        "global-conformance-search-request",
        "global-conformance-deadlock-request",
        "global-conformance-unconfigured-search-request",
    ] {
        let mut item = document(&vectors, name)["request"]["items"][0].clone();
        assert_valid(&schema, &item, name);
        item["options"] = json!({"recording":"review-history"});
        assert!(!schema.is_valid(&item));
        item.as_object_mut().unwrap().remove("options");
        item["temporal"]["subject"]
            .as_object_mut()
            .unwrap()
            .remove("protocol");
        assert!(!schema.is_valid(&item), "{name}");
    }
    let compensation = document(&vectors, "global-conformance-compensation-request");
    let search = document(&vectors, "global-conformance-search-request");
    let base = &compensation["request"]["items"][0];
    assert_valid(&schema, base, "lowered compensation limit");
    for option in ["fingerprint", "spill_memory_ceiling_bytes"] {
        let mut changed = base.clone();
        changed[option] = search["request"]["items"][0][option].clone();
        assert!(!schema.is_valid(&changed), "{option}");
    }
}

#[test]
#[trace("FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn global_search_causes_are_excluded_from_unrelated_result_kinds() {
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    let schema = provider_definition("Result");
    for (name, cause) in [
        (
            "global-conformance-fingerprint-clean",
            "fingerprint-collision-bound",
        ),
        ("global-conformance-spill-reached", "limit-reached"),
        ("global-conformance-spill-failed", "spill-storage-failed"),
    ] {
        let mut result = document(&vectors, name)["results"][0].clone();
        assert_eq!(result["cause"]["type"], cause);
        assert_eq!(result["kind"], "global-conformance");
        assert_valid(&schema, &result, name);
        result["kind"] = json!("value-validity");
        assert!(!schema.is_valid(&result), "{name}");
    }
}

#[test]
#[trace("FSpec-FR-331-AC-75", "FSpec-FR-331-AC-76", "FSpec-FR-331-AC-77")]
fn published_search_pairs_bind_options_to_the_protocol_and_its_cause() {
    use fsl_replay::planner::{read_result_entry, read_supplied_transfer_premise, ProviderParty};
    use fsl_replay_base::test_support::FixtureContext;
    let vectors = crate::published_fspec::json("proposals/backend-provider-v1/vectors.json");
    for (request, result, option) in [
        (
            "global-conformance-search-request",
            "global-conformance-fingerprint-clean",
            "fingerprint",
        ),
        (
            "global-conformance-deadlock-request",
            "global-conformance-spill-reached",
            "spill_memory_ceiling_bytes",
        ),
        (
            "global-conformance-search-request",
            "global-conformance-spill-failed",
            "spill_memory_ceiling_bytes",
        ),
    ] {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let request = &document(&vectors, request)["request"]["items"][0];
        let result = &document(&vectors, result)["results"][0];
        let pair = json!({"request":request,"result":result});
        let admitted = read_supplied_transfer_premise(&pair, &exec).expect("published search pair");
        assert!(admitted.key().temporal.is_some());
        let entry = read_result_entry(result, 0, ProviderParty::FirstParty, &exec)
            .expect("entry reading does not stop")
            .expect("the published result entry is valid");
        match entry.record.value().native_value() {
            fsl_replay::TerminalValue::Inconclusive(
                fsl_replay::InconclusiveCause::FingerprintCollisionBound {
                    fingerprint_bits,
                    fingerprint_key_inputs,
                    ..
                },
            ) => {
                assert_eq!((*fingerprint_bits, *fingerprint_key_inputs), (128, 14));
            }
            fsl_replay::TerminalValue::SpillStorageFailed(failure) => {
                assert_eq!(
                    (
                        failure.store,
                        failure.operation,
                        failure.category,
                        failure.segment
                    ),
                    ("seen-set", "write", "no-space", Some(0))
                );
            }
            fsl_replay::TerminalValue::Incomplete(_) => {
                assert_eq!(entry.limit_reached.as_ref().unwrap().value, 37);
            }
            other => panic!("unexpected search result {other:?}"),
        }
        let mut missing = pair.clone();
        missing["request"].as_object_mut().unwrap().remove(option);
        assert!(read_supplied_transfer_premise(&missing, &exec).is_err());
        let mut recording = pair.clone();
        recording["request"]["options"] = json!({"recording":"history"});
        assert!(read_supplied_transfer_premise(&recording, &exec).is_err());
        let mut other = pair.clone();
        other["request"] = document(&vectors, "global-conformance-compensation-request")["request"]
            ["items"][0]
            .clone();
        assert!(read_supplied_transfer_premise(&other, &exec).is_err());
        other["request"][option] = request[option].clone();
        assert!(read_supplied_transfer_premise(&other, &exec).is_err());
        let mut stale = pair;
        match result["cause"]["type"].as_str().unwrap() {
            "fingerprint-collision-bound" => {
                stale["result"]["cause"]["seed"] = json!("00".repeat(32))
            }
            "limit-reached" => stale["result"]["cause"]["value"] = json!(38),
            "spill-storage-failed" => stale["result"]["cause"]["segment"] = json!(0),
            _ => unreachable!(),
        }
        assert!(read_supplied_transfer_premise(&stale, &exec).is_err());
    }
}
