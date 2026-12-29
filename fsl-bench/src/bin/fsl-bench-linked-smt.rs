// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded commit requests through the published Driver linked SMT route.
//!
//! Reports Driver dispositions and checker/replay evidence verbatim. The
//! direct state-graph request is a separate admission control.

use fsl_bench::field_fixture::commit_possible;
use serde_json::{json, Value};
use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

const CVC5_SHA256: &str = "6aecddf466552b83bb5883756c7955e0c9d5ddcc6d7f45b48c2f6e06a741b102";
const WALL_LIMIT_S: u64 = 600;
const KILL_GRACE_S: u64 = 5;
const NO_COMMIT: &str = "NoCommit";
const POSSIBLE: &str = "CommitReachable";

fn main() -> ExitCode {
    match run() {
        Ok(report) => match serde_json::to_string_pretty(&report) {
            Ok(report) => {
                println!("{report}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("encode linked SMT report: {error}");
                ExitCode::FAILURE
            }
        },
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

fn run() -> Result<Value, String> {
    let [driver, solver]: [OsString; 2] = std::env::args_os()
        .skip(1)
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| "usage: fsl-bench-linked-smt <Driver fsl> <pinned cvc5>".to_owned())?;
    let driver = executable(&driver)?;
    let solver = executable(&solver)?;
    let driver_sha256 = executable_sha256(&driver)?;
    let solver_sha256 = executable_sha256(&solver)?;
    if solver_sha256 != CVC5_SHA256 {
        return Err(format!(
            "cvc5 binary sha256 {solver_sha256}, expected {CVC5_SHA256}"
        ));
    }
    let driver_version = version(&driver)?;
    let solver_version = version(&solver)?;
    let work = tempfile::tempdir().map_err(|error| format!("linked SMT directory: {error}"))?;
    let configuration = work.path().join("providers.json");
    write_json(
        &configuration,
        &json!({"format": "filament.provider-config/v1", "providers": [],
            "linked_smt": {"cvc5_path": solver}}),
    )?;
    let mut rows = Vec::with_capacity(6);
    let mut pairs = Vec::with_capacity(3);
    for size in [3, 5, 7] {
        let shorter = run_row(&driver, &configuration, work.path(), size, size + 1)?;
        let longer = run_row(&driver, &configuration, work.path(), size, size + 2)?;
        let first_hit = no_commit_qualification(&shorter) == "certified-no-commit-through-horizon"
            && no_commit_qualification(&longer) == "replayed-commit-at-expected-depth";
        pairs.push(json!({
            "participants": size,
            "qualified_first_hit_depth": first_hit.then_some(size + 2),
        }));
        rows.extend([shorter, longer]);
    }
    Ok(json!({
        "format": "fsl-bench.linked-smt-commit/v1",
        "driver": {"path": driver, "sha256": driver_sha256, "version": driver_version},
        "solver": {"path": solver, "sha256": solver_sha256, "version": solver_version},
        "clock": "parent-monotonic-driver-process-through-raw-output",
        "outer_wall_limit_s": WALL_LIMIT_S,
        "outer_kill_grace_s": KILL_GRACE_S,
        "pairs": pairs,
        "rows": rows,
    }))
}

fn no_commit_qualification(row: &Value) -> &str {
    row["observations"][1]["qualification"]
        .as_str()
        .unwrap_or_default()
}

fn executable(path: &OsString) -> Result<PathBuf, String> {
    std::fs::canonicalize(path).map_err(|error| format!("resolve executable {path:?}: {error}"))
}

fn executable_sha256(executable: &Path) -> Result<String, String> {
    let output = Command::new("sha256sum")
        .arg(executable)
        .output()
        .map_err(|error| format!("hash {}: {error}", executable.display()))?;
    if !output.status.success() {
        return Err(format!(
            "hash {} exited with {}",
            executable.display(),
            output.status
        ));
    }
    String::from_utf8_lossy(&output.stdout)
        .split_whitespace()
        .next()
        .map(str::to_owned)
        .ok_or_else(|| format!("empty SHA-256 output for {}", executable.display()))
}

fn version(executable: &Path) -> Result<String, String> {
    let output = Command::new("/usr/bin/timeout")
        .args(["--kill-after=2s", "10s"])
        .arg(executable)
        .arg("--version")
        .output()
        .map_err(|error| format!("probe {}: {error}", executable.display()))?;
    if !output.status.success() {
        return Err(format!(
            "probe {} exited with {}",
            executable.display(),
            output.status
        ));
    }
    Ok(String::from_utf8_lossy(&output.stdout).trim().to_owned())
}

fn run_row(
    driver: &Path,
    configuration: &Path,
    work: &Path,
    size: usize,
    depth: usize,
) -> Result<Value, String> {
    let mut model = commit_possible(size);
    model
        .profiles
        .push_str("profile t = \"filament.temporal.event-position.false-extension/v1\";\n");
    model.body.push_str(&format!(
        "temporal {NO_COMMIT} using t over (system: M::System) clock \"model-steps\" on origin {{ always[0,{depth}] holds(system.coordinator != 2) }}\n"
    ));
    write(&work.join("commit.fsl"), model.unit().as_bytes())?;
    write(&work.join("commit-model.json"), &model.document())?;
    write(&work.join("commit-start.json"), &model.snapshot())?;
    let request_path = work.join("analyze.json");
    let mut results = Vec::with_capacity(2);
    for claim in [POSSIBLE, NO_COMMIT] {
        write_json(&request_path, &request(size, claim, depth))?;
        results.push(measure(
            driver,
            configuration,
            &request_path,
            claim,
            size,
            depth,
        )?);
    }
    Ok(json!({"participants": size, "horizon": depth, "observations": results}))
}

fn request(size: usize, claim: &str, depth: usize) -> Value {
    json!({
        "format": "native-analyze/1",
        "request": {
            "program": {"source": {"file": "commit.fsl", "authority": "bench",
                "identity": source_identity(size, depth),
                "document": "CommitComparison", "formal_revision": 1}},
            "models": [{"format": "semantic-ir/2.0.0", "source": {
                "file": "commit-model.json", "authority": "bench",
                "identity": format!("qsl-5084-commit-model-{size}"),
                "document": "CommitDomain", "formal_revision": 1}}],
            "documents": [{"file": "commit-start.json"}],
            "items": [{"claim": claim, "kind": "temporal-satisfaction", "backend": "smt",
                "temporal": {"item_kind": "formula", "max_depth": depth}}],
        }
    })
}

fn source_identity(size: usize, depth: usize) -> String {
    format!("qsl-5084-commit-{size}-{depth}")
}

fn write(path: &Path, bytes: &[u8]) -> Result<(), String> {
    std::fs::write(path, bytes).map_err(|error| format!("write {}: {error}", path.display()))
}

fn write_json(path: &Path, value: &Value) -> Result<(), String> {
    let bytes = serde_json::to_vec(value).map_err(|error| format!("serialize JSON: {error}"))?;
    write(path, &bytes)
}

fn measure(
    driver: &Path,
    configuration: &Path,
    request: &Path,
    claim: &str,
    size: usize,
    depth: usize,
) -> Result<Value, String> {
    let rss_file = tempfile::NamedTempFile::new()
        .map_err(|error| format!("create Driver RSS receipt: {error}"))?;
    let mut command = Command::new("/usr/bin/time");
    command
        .args(["-q", "-f", "%M", "-o"])
        .arg(rss_file.path())
        .arg("/usr/bin/timeout")
        .arg(format!("--kill-after={KILL_GRACE_S}s"))
        .arg(format!("{WALL_LIMIT_S}s"))
        .arg(driver)
        .arg("analyze")
        .arg(request)
        .arg("--provider-config")
        .arg(configuration)
        .args(["--format", "json"]);
    let start = Instant::now();
    let output = command
        .output()
        .map_err(|error| format!("start Driver: {error}"))?;
    let wall_seconds = start.elapsed().as_secs_f64();
    let peak_rss_kib = std::fs::read_to_string(rss_file.path())
        .ok()
        .and_then(|value| value.trim().parse::<u64>().ok());
    let exit_code = output.status.code();
    let outcome = serde_json::from_slice::<Value>(&output.stdout).ok();
    let mut report = json!({
        "claim": claim,
        "driver_process_wall_s": wall_seconds,
        "driver_process_peak_rss_kib": peak_rss_kib,
        "exit_code": exit_code,
        "process_status": output.status.to_string(),
        "qualification": classify(exit_code, outcome.as_ref(), claim, size, depth),
        "outcome": outcome,
        "stderr": String::from_utf8_lossy(&output.stderr),
    });
    if outcome.is_none() {
        report["undecoded_stdout"] = json!(String::from_utf8_lossy(&output.stdout));
    }
    Ok(report)
}

fn classify(
    exit_code: Option<i32>,
    outcome: Option<&Value>,
    claim: &str,
    size: usize,
    depth: usize,
) -> &'static str {
    if exit_code == Some(124) {
        return "outer-wall-stop";
    }
    let Some(outcome) = outcome else {
        return "no-decodable-driver-outcome";
    };
    let Some([item]) = outcome["items"].as_array().map(Vec::as_slice) else {
        return "no-single-requested-item-outcome";
    };
    let record = &item["record"];
    let result = record["result"].as_str();
    let request = &item["request"];
    let checked_claim = &request["claim"];
    let expected_path = if claim == POSSIBLE {
        ["claim", "state_graph"]
    } else {
        ["temporal", "temporal_clause"]
    };
    let requested_smt = item["claim_name"] == claim
        && item["request_index"].as_u64() == Some(0)
        && request["request_index"].as_u64() == Some(0)
        && request["backend"] == "smt"
        && request["kind"] == "temporal-satisfaction"
        && request["temporal"]["item_kind"] == "formula"
        && request["temporal"]["max_depth"].as_u64() == Some(depth as u64)
        && checked_claim["node"]["package"] == source_identity(size, depth)
        && checked_claim["node"]["path"][0] == expected_path[0]
        && checked_claim["node"]["path"][1] == expected_path[1]
        && checked_claim["node"]["ordinal"].as_u64().is_some()
        && checked_claim["occurrence"]["role"] == "claim"
        && checked_claim["occurrence"]["ordinal"].as_u64().is_some();
    if !requested_smt {
        return "smt-request-identity-missing";
    }
    if claim == POSSIBLE {
        return match (exit_code, result, record["diagnostic"]["cause"].as_str()) {
            (Some(21), Some("unsupported"), Some("unsupported-requested-capability"))
                if record["backend"].is_null() || record["backend"] == "smt" =>
            {
                "direct-possible-unsupported"
            }
            _ => "direct-possible-provider-outcome-unqualified",
        };
    }
    if record["backend"] != "smt" {
        return "no-linked-smt-settlement";
    }
    match (result, exit_code) {
        (Some("proved"), Some(0))
            if depth == size + 1
                && record["certification"] == "certified"
                && record["basis"]["type"] == "bounded-complete"
                && record["basis"]["depth"].as_u64() == Some(depth as u64)
                && item["certificate"]["accepted"] == true =>
        {
            "certified-no-commit-through-horizon"
        }
        (Some("refuted"), Some(10))
            if depth == size + 2
                && item["replay"]["reproduced"] == true
                && item["replay"]["target"]["state_clause"] == NO_COMMIT
                && item["counterexample"]["trace"] == "model"
                && item["counterexample"]["kind"] == "formula"
                && item["counterexample"]["initial_state"].as_u64() == Some(0)
                && item["counterexample"]["trace_position"].as_u64() == Some(depth as u64)
                && item["counterexample"]["prefix"].as_array().map(Vec::len) == Some(depth)
                && item["counterexample"]["loop"]
                    .as_array()
                    .is_some_and(Vec::is_empty) =>
        {
            "replayed-commit-at-expected-depth"
        }
        _ => "linked-smt-outcome-unqualified",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-950-AC-6")]
    fn commit_credit_requires_the_exact_request_and_replayed_formula_trace() {
        let outcome = json!({"items": [{
            "claim_name": "NoCommit",
            "request_index": 0,
            "request": {
                "request_index": 0,
                "backend": "smt",
                "kind": "temporal-satisfaction",
                "temporal": {"item_kind": "formula", "max_depth": 5},
                "claim": {"node": {"package": "qsl-5084-commit-3-5", "ordinal": 0,
                    "path": ["temporal", "temporal_clause"]},
                    "occurrence": {"role": "claim", "ordinal": 0}}
            },
            "record": {"backend": "smt", "result": "refuted"},
            "replay": {"reproduced": true, "target": {"state_clause": "NoCommit"}},
            "counterexample": {"trace": "model", "kind": "formula", "initial_state": 0,
                "trace_position": 5, "prefix": [{}, {}, {}, {}, {}], "loop": []}
        }]});
        let credit = |row: &Value| {
            classify(Some(10), Some(row), NO_COMMIT, 3, 5) == "replayed-commit-at-expected-depth"
        };
        assert!(credit(&outcome));
        for (member, wrong) in [
            ("claim_name", json!("OtherFormula")),
            ("request_index", json!(1)),
            ("request/claim/node/package", json!("other-package")),
            ("request/claim/node/path/1", json!("state_graph")),
            ("record/backend", json!("explicit-state")),
            ("replay/reproduced", json!(false)),
            ("replay/target/state_clause", json!("OtherFormula")),
            ("counterexample/trace", json!("protocol")),
            ("counterexample/kind", json!("deadlock")),
            ("counterexample/initial_state", json!(1)),
            ("counterexample/trace_position", json!(4)),
            ("counterexample/trace_position", Value::Null),
        ] {
            let mut mutated = outcome.clone();
            *mutated
                .pointer_mut(&format!("/items/0/{member}"))
                .expect("the control targets an existing member") = wrong;
            assert!(!credit(&mutated), "{member}");
        }
    }
}
