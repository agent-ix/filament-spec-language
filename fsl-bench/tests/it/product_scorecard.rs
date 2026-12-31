// SPDX-License-Identifier: AGPL-3.0-or-later
//! Process exit controls for release scorecard qualification.

use ix_trace_rs::trace;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;
use std::process::Command;

const BASELINE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const CANDIDATE: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

fn request(items: usize) -> Value {
    let items: Vec<_> = (0..items)
        .map(|index| json!({"claim": format!("Item{index}")}))
        .collect();
    json!({"format": "native-analyze/1", "request": {"items": items}})
}

fn request_sha256(items: usize) -> String {
    format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&request(items)).unwrap())
    )
}

fn required_row(row_id: &str, campaign: &str) -> Value {
    json!({
        "row_id": row_id,
        "campaign": campaign,
        "request": "request.json",
        "request_sha256": request_sha256(1),
        "baseline": {"executable_sha256": BASELINE, "backend": "en-1", "execution_class": "general"},
        "candidate": {"executable_sha256": CANDIDATE, "backend": "en-1", "execution_class": "compiled"},
        "expected_exit_code": 0,
        "minimum_pairs": 5,
        "maximum_noise_ppm": 80_000
    })
}

fn outcome(items: usize) -> Value {
    let items: Vec<_> = (0..items)
        .map(|index| {
            json!({
                "request_index": index,
                "claim_name": format!("Item{index}"),
                "category": "success",
                "record": {
                    "settled_by": "result", "backend": "en-1", "result": "proved",
                    "basis": {"type": "exhaustive"}, "certification": "uncertified"
                },
                "exploration": {"states": "27", "transitions": "78"}
            })
        })
        .collect();
    json!({
        "format": "filament-outcome/1",
        "operation": "analyze",
        "category": "success",
        "aggregate": {"status": "complete", "gaps": []},
        "items": items
    })
}

fn sidecar(execution_class: &str, items: usize) -> Value {
    let observations: Vec<_> = (0..items)
        .flat_map(|request_index| {
            [
                json!({
                    "request_index": request_index, "backend": "en-1",
                    "stage": "native_entry", "refused": null, "execution_class": null
                }),
                json!({
                    "request_index": request_index, "backend": "en-1",
                    "stage": "native_returned", "refused": false, "execution_class": execution_class
                }),
            ]
        })
        .collect();
    json!({"format": "fsl-analyze-route-observation/1", "observations": observations})
}

fn observation(side: &str, round: usize, wall_ns: u64) -> Value {
    let (digest, class) = match side {
        "baseline" => (BASELINE, "general"),
        "candidate" => (CANDIDATE, "compiled"),
        _ => panic!("unexpected test campaign arm"),
    };
    json!({
        "side": side,
        "round": round,
        "executable": "/fixture/fsl",
        "product_version": "fixture release",
        "executable_sha256": digest,
        "host_os": "linux",
        "host_cpu": "fixture host",
        "wall_ns": wall_ns,
        "sampled_peak_rss_lower_bound_bytes": 1_000_000,
        "exit_code": 0,
        "expected_exit_code": 0,
        "observed_backends": ["en-1"],
        "route_evidence": [{
            "request_index": 0,
            "requested_backend": "en-1",
            "requested_execution_class": class,
            "backend": "en-1",
            "exploration_method": "exploration",
            "execution_class": class,
            "discovered_states": 27,
            "transitions": 78
        }],
        "route_qualified": true,
        "outcome_present": true,
        "outcome_from_stderr": false,
        "complete_result": true,
        "settled_result": true,
        "expected_exit": true,
        "stdout": outcome(1).to_string(),
        "stderr": sidecar(class, 1).to_string()
    })
}

fn campaign() -> Value {
    let observations: Vec<_> = (0..5)
        .flat_map(|round| {
            [
                observation("baseline", round, 1_000_000_000),
                observation("candidate", round, 995_000_000),
            ]
        })
        .collect();
    json!({
        "row_id": "closure",
        "request_path": "request.json",
        "request_sha256": request_sha256(1),
        "requested_pairs": 5,
        "observations": observations,
        "faster_beyond_noise": true,
        "qualified": true,
        "failures": []
    })
}

fn write_json(path: &Path, value: &Value) {
    fs::write(path, serde_json::to_vec(value).unwrap()).unwrap();
}

fn gate(campaign: &Value, rows: &[Value]) -> (Option<i32>, Value) {
    gate_with_request(campaign, rows, &request(1))
}

fn gate_with_request(campaign: &Value, rows: &[Value], request: &Value) -> (Option<i32>, Value) {
    let temp = tempfile::tempdir().unwrap();
    let manifest = temp.path().join("release.json");
    write_json(&temp.path().join("campaign.json"), campaign);
    write_json(&temp.path().join("request.json"), request);
    write_json(
        &manifest,
        &json!({"format": "product-release-scorecard/1", "rows": rows}),
    );
    let output = Command::new(env!("CARGO_BIN_EXE_fsl-bench-product-runner"))
        .arg("gate")
        .arg(manifest)
        .output()
        .unwrap();
    let decision = serde_json::from_slice(&output.stdout)
        .unwrap_or_else(|error| panic!("{error}: {}", String::from_utf8_lossy(&output.stderr)));
    (output.status.code(), decision)
}

fn assert_rejected(campaign: &Value, reason: &str) {
    let (exit_code, decision) = gate(campaign, &[required_row("closure", "campaign.json")]);
    assert_eq!(exit_code, Some(1), "{decision}");
    assert_eq!(decision["qualified"], false);
    assert!(
        decision["rows"][0]["failures"]
            .as_array()
            .unwrap()
            .iter()
            .any(|failure| failure
                .as_str()
                .is_some_and(|message| message.contains(reason))),
        "{decision}"
    );
}

#[test]
#[trace("NFR-141-AC-33")]
fn complete_scorecard_passes_and_binds_evidence() {
    let (exit_code, decision) = gate(&campaign(), &[required_row("closure", "campaign.json")]);
    assert_eq!(exit_code, Some(0), "{decision}");
    assert_eq!(decision["qualified"], true);
    assert_eq!(decision["rows"][0]["candidate_median_ns"], 995_000_000);
    assert_eq!(decision["rows"][0]["failures"], json!([]));
    assert_eq!(decision["scorecard_sha256"].as_str().unwrap().len(), 64);
    assert_eq!(
        decision["rows"][0]["campaign_sha256"]
            .as_str()
            .unwrap()
            .len(),
        64
    );
}

#[test]
#[trace("NFR-141-AC-33")]
fn saved_runner_receipt_cannot_substitute_for_public_route() {
    let mut campaign = campaign();
    let mut outcome = outcome(1);
    outcome["items"][0]["route"] = json!({"execution_class": "compiled"});
    campaign["observations"][1]["stdout"] = json!(outcome.to_string());
    campaign["observations"][1]["stderr"] = json!("");
    assert_rejected(&campaign, "required route receipt is missing or incomplete");
}

#[test]
#[trace("NFR-141-AC-33")]
fn timing_ceiling_rejects_noise_even_when_candidate_median_is_lower() {
    let mut campaign = campaign();
    for (round, wall_ns) in [
        800_000_000,
        950_000_000,
        995_000_000,
        1_040_000_000,
        1_180_000_000,
    ]
    .into_iter()
    .enumerate()
    {
        campaign["observations"][round * 2 + 1]["wall_ns"] = json!(wall_ns);
    }
    let mut requirement = required_row("closure", "campaign.json");
    requirement["maximum_noise_ppm"] = json!(30_000);
    let (exit_code, decision) = gate(&campaign, &[requirement]);
    assert_eq!(exit_code, Some(1), "{decision}");
    assert_eq!(
        decision["rows"][0]["failures"],
        json!(["measured session noise exceeds the declared ceiling"])
    );
}

#[test]
#[trace("NFR-141-AC-33")]
fn planted_slowdown_blocks_release_despite_saved_passing_flag() {
    let mut campaign = campaign();
    for observation in campaign["observations"].as_array_mut().unwrap() {
        if observation["side"] == "candidate" {
            observation["wall_ns"] = json!(1_250_000_000);
        }
    }
    assert_rejected(&campaign, "candidate slowdown exceeds");
}

#[test]
#[trace("NFR-141-AC-33")]
fn partial_fallback_blocks_release() {
    let mut campaign = campaign();
    campaign["observations"][1]["stderr"] = json!(sidecar("general", 1).to_string());
    assert_rejected(&campaign, "fell back to a different executed route");
}

#[test]
#[trace("NFR-141-AC-33")]
fn missing_receipt_blocks_release_even_with_a_complete_verdict() {
    let mut campaign = campaign();
    campaign["observations"][1]["stderr"] = json!("");
    assert_rejected(&campaign, "required route receipt is missing or incomplete");
}

#[test]
#[trace("NFR-141-AC-33")]
fn misbound_or_duplicate_terminal_receipts_block_release() {
    let mut campaign = campaign();
    let mut receipt = sidecar("compiled", 1);
    receipt["observations"][1]["request_index"] = json!(1);
    campaign["observations"][1]["stderr"] = json!(receipt.to_string());
    assert_rejected(&campaign, "required route receipt is missing or incomplete");

    let mut receipt = sidecar("compiled", 1);
    let duplicate = receipt["observations"][1].clone();
    receipt["observations"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    campaign["observations"][1]["stderr"] = json!(receipt.to_string());
    assert_rejected(&campaign, "required route receipt is missing or incomplete");

    let mut receipt = sidecar("compiled", 1);
    receipt["observations"][1]["backend"] = json!("another-engine");
    campaign["observations"][1]["stderr"] = json!(receipt.to_string());
    assert_rejected(&campaign, "required route receipt is missing or incomplete");
}

#[test]
#[trace("NFR-141-AC-33")]
fn both_arms_must_cover_both_items_in_the_frozen_request() {
    let mut campaign = campaign();
    let mut row = required_row("closure", "campaign.json");
    row["request_sha256"] = json!(request_sha256(2));
    campaign["request_sha256"] = row["request_sha256"].clone();
    let (exit_code, decision) = gate_with_request(&campaign, &[row.clone()], &request(2));
    assert_eq!(exit_code, Some(1), "{decision}");
    let failures = decision["rows"][0]["failures"].as_array().unwrap();
    for side in ["baseline", "candidate"] {
        assert!(failures.contains(&json!(format!(
            "{side} round 0: public outcome does not cover all frozen request items"
        ))));
    }

    for observation in campaign["observations"].as_array_mut().unwrap() {
        let class = if observation["side"] == "baseline" {
            "general"
        } else {
            "compiled"
        };
        observation["stdout"] = json!(outcome(2).to_string());
        observation["stderr"] = json!(sidecar(class, 2).to_string());
    }
    let (exit_code, decision) = gate_with_request(&campaign, &[row], &request(2));
    assert_eq!(exit_code, Some(0), "{decision}");
}

#[test]
#[trace("NFR-141-AC-33")]
fn a_different_frozen_request_cannot_supply_item_coverage() {
    let (exit_code, decision) = gate_with_request(
        &campaign(),
        &[required_row("closure", "campaign.json")],
        &request(2),
    );
    assert_eq!(exit_code, Some(1), "{decision}");
    assert_eq!(
        decision["rows"][0]["failures"],
        json!(["invalid frozen request: request digest differs from the release declaration"])
    );
}

#[test]
#[trace("NFR-141-AC-33")]
fn missing_required_row_blocks_release_and_retains_other_decisions() {
    let (exit_code, decision) = gate(
        &campaign(),
        &[
            required_row("closure", "campaign.json"),
            required_row("another-closure", "absent.json"),
        ],
    );
    assert_eq!(exit_code, Some(1), "{decision}");
    assert_eq!(decision["qualified"], false);
    assert_eq!(decision["rows"][0]["failures"], json!([]));
    assert!(decision["rows"][1]["failures"][0]
        .as_str()
        .unwrap()
        .contains("required campaign is unavailable"));
}
