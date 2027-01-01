// SPDX-License-Identifier: AGPL-3.0-or-later
//! Check the shape and behavior of the field request fixtures.

use filament_exact::{Bounds, Cancel, Stop, StorageBudget};
use fsl_analyze::analyze::{document::Negotiate, ClaimItem, DispositionDiagnostic};
use fsl_command::command;
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

fn materialize() -> (tempfile::TempDir, PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    let root = directory.path().join("inputs");
    let status = Command::new(env!("CARGO_BIN_EXE_fsl-bench-field-inputs"))
        .arg(&root)
        .status()
        .unwrap();
    assert!(status.success());
    (directory, root)
}

fn read_json(path: &Path) -> Value {
    serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap()
}

#[test]
#[trace("NFR-141-AC-34")]
fn catalog_snapshot_preserves_the_wide_reference_topology() {
    let (_directory, root) = materialize();
    let path = root.join("warehouse-catalog/initial.json");
    let snapshot = read_json(&path);
    let populations = snapshot["populations"].as_array().unwrap();
    let bins: BTreeMap<_, _> = populations[0]["objects"]
        .as_array()
        .unwrap()
        .iter()
        .map(|bin| (bin["key"].as_str().unwrap(), &bin["fields"]))
        .collect();
    assert_eq!(bins.len(), 4048);
    assert_eq!(populations[1]["objects"].as_array().unwrap().len(), 1);
    for fields in bins.values() {
        for link in ["adjacent", "backup"] {
            let reference = &fields[link]["reference"];
            assert_eq!(reference["population"], populations[0]["population"]);
            let target = bins[reference["key"].as_str().unwrap()];
            assert_eq!(target["aisle"] == fields["aisle"], link == "adjacent");
        }
    }
}

#[test]
#[trace("NFR-141-AC-34")]
fn catalog_request_admits_the_wide_snapshot_at_the_default_limit() {
    let (_directory, root) = materialize();
    let request = root.join("warehouse-catalog/run.json");
    let run = command::run(&mut command::RunRequest::new(
        &request,
        &mut LinkedModelCheck,
    ))
    .unwrap_or_else(|error| panic!("warehouse catalog request refused: {error:?}"));
    let result = run.value.as_value();
    assert_eq!(run.exit_code, 0, "{result}");
    assert_eq!(
        result["disposition"]["outcome"]["value"],
        json!({"kind": "boolean", "value": true}),
        "{result}"
    );
}

struct LinkedModelCheck;

impl Negotiate for LinkedModelCheck {
    fn negotiate(
        &mut self,
        _: &ClaimItem,
        candidates: &CandidateOutcome,
        _: &Bounds,
        _: &StorageBudget,
        _: &Cancel,
    ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), Stop> {
        let CandidateOutcome::Candidates(set) = candidates else {
            panic!("the dispatch request must admit a linked model check");
        };
        let [candidate] = set.candidates() else {
            panic!("the dispatch request must admit one model check");
        };
        Ok((RouteDisposition::Supported(candidate.clone()), None))
    }
}

#[test]
#[trace("NFR-141-AC-34")]
fn dispatch_request_explores_the_heavy_root_and_skewed_frontier() {
    let (_directory, root) = materialize();
    let request = root.join("dispatch-frontier/analyze.json");
    let run = command::analyze(&request, &mut LinkedModelCheck, &Cancel::new())
        .unwrap_or_else(|error| panic!("dispatch request refused: {error:?}"));
    let result = run.value.as_value();
    assert_eq!(run.exit_code, 0, "{result}");
    assert_eq!(result["items"][0]["record"]["result"], "proved");
    assert_eq!(result["items"][0]["exploration"]["states"], "433");
    assert_eq!(result["items"][0]["exploration"]["transitions"], "864");
}

#[test]
#[trace("TC-1161", "FR-255-AC-83")]
fn resident_stop_for_each_field_preserves_its_capacity_and_unit_on_readback() {
    use fsl_foundation::native_execution_limits::{
        NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentUsage,
    };
    use fsl_foundation::stop_record::{StopCause, StopNeeded, StopUnit};
    use fsl_foundation::SettingLimits;
    use fsl_replay_spine::spine::native_result::read_result_entry_stop;

    let usage = ResidentUsage {
        candidate_tile_rows: 2,
        candidate_tile_bytes: std::mem::size_of::<[[u64; 4]; 2]>() as u128,
        staged_output_slots: 3,
        staged_output_bytes: std::mem::size_of::<[[u64; 6]; 3]>() as u128,
        merge_workspace_bytes: std::mem::size_of::<[usize; 10]>() as u128,
        parent_task_descriptors: 1,
    };
    for (resource, needed, cause, unit) in [
        (
            NativeExecutionLimit::CandidateTileRows,
            2,
            StopCause::SearchLimit,
            StopUnit::Count,
        ),
        (
            NativeExecutionLimit::CandidateTileBytes,
            std::mem::size_of::<[[u64; 4]; 2]>() as u64,
            StopCause::StorageLimit,
            StopUnit::Bytes,
        ),
        (
            NativeExecutionLimit::StagedOutputSlots,
            3,
            StopCause::SearchLimit,
            StopUnit::Count,
        ),
        (
            NativeExecutionLimit::StagedOutputBytes,
            std::mem::size_of::<[[u64; 6]; 3]>() as u64,
            StopCause::StorageLimit,
            StopUnit::Bytes,
        ),
        (
            NativeExecutionLimit::MergeWorkspaceBytes,
            std::mem::size_of::<[usize; 10]>() as u64,
            StopCause::StorageLimit,
            StopUnit::Bytes,
        ),
        (
            NativeExecutionLimit::ParentTaskDescriptors,
            1,
            StopCause::SearchLimit,
            StopUnit::Count,
        ),
    ] {
        let setting = resource.setting();
        let mut limits = NativeExecutionLimitsV1::default();
        assert!(limits.set_bound(setting, needed - 1));
        let budget = NativeExecutionBudget::new(limits);
        let Err(reported) = budget.reserve(usage) else {
            panic!("{setting} must stop one below the fixture capacity");
        };
        let wire = serde_json::to_value(reported.wire(|_| Value::Null)).unwrap();
        let stop = read_result_entry_stop(&wire)
            .unwrap_or_else(|_| panic!("the common stop must read strictly: {wire}"));
        assert_eq!(&stop, reported.as_ref());
        assert_eq!(stop.setting, Some(setting.name()));
        assert_eq!(stop.cause, cause);
        assert_eq!(stop.bound, Some(needed - 1));
        assert_eq!(
            stop.needed,
            Some(StopNeeded {
                amount: filament_exact::Needed::Exact(needed),
                unit
            })
        );
        assert_eq!(stop.position, None);

        for bound in [needed, needed + 1] {
            assert!(limits.set_bound(setting, bound));
            let budget = NativeExecutionBudget::new(limits);
            let _lease = budget.reserve(usage).unwrap();
        }
    }
}

#[test]
#[trace("NFR-141-AC-34")]
fn cold_chain_records_preserve_a_week_of_samples_and_the_partial_observations() {
    let (_directory, root) = materialize();
    let request = root.join("cold-chain/monitor.json");
    let request = read_json(&request);
    let records = root
        .join("cold-chain")
        .join(request["request"]["records"].as_str().unwrap());
    let records = std::fs::read_to_string(records).unwrap();
    let records: Vec<Value> = records
        .lines()
        .map(|line| serde_json::from_str(line).unwrap())
        .collect();
    let (samples, tail) = records.split_at(2016);
    let mut missing = Vec::new();
    let mut breaches = Vec::new();
    for (index, sample) in samples.iter().enumerate() {
        assert_eq!(sample["stamp"], index * 300_000);
        let temperature = sample["observation"]["sample"]["temperature"]["integer"]
            .as_str()
            .unwrap()
            .parse::<i64>()
            .unwrap();
        if temperature > 80 {
            breaches.push(index);
        }
        if let Some(entry) = sample.get("missing") {
            assert_eq!(*entry, json!([{"position": index, "atom": 1}]));
            missing.push(index);
        }
    }
    assert_eq!(missing, [383, 384, 981, 1620]);
    assert_eq!(breaches, [1548, 1549, 1550, 1551]);
    assert_eq!(tail.len(), 2);
    assert_eq!(
        tail[0]["progress"]["completeness"]["complete"]["through"],
        samples[2015]["stamp"]
    );
    assert_eq!(tail[1], json!({"end": true}));
}
