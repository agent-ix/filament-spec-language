// SPDX-License-Identifier: AGPL-3.0-or-later

use std::path::{Path, PathBuf};

use fsl_bench::field_fixture::commit_possible;
use serde_json::{json, Value};

pub(super) fn prepare_request(
    directory: &Path,
    size: usize,
    horizon: usize,
    required_symbolic: bool,
) -> Result<PathBuf, String> {
    let model = commit_possible(size);
    write(directory, "commit.fsl", model.unit().as_bytes())?;
    write(directory, "commit-model.json", &model.document())?;
    write(directory, "commit-start.json", &model.snapshot())?;
    let mut item = json!({"claim": "CommitReachable", "temporal": {
        "max_depth": horizon, "witness_samples": 0
    }});
    if required_symbolic {
        item["options"] = json!({"method": "symbolic-possible"});
        item["backend"] = json!("en-1");
    }
    let request = json!({
        "format": "native-analyze/1",
        "request": {
            "program": {"source": {"file": "commit.fsl", "authority": "bench",
                "identity": source_identity(size, horizon),
                "document": "CommitComparison", "formal_revision": 1}},
            "models": [{"format": "semantic-ir/2.0.0", "source": {
                "file": "commit-model.json", "authority": "bench",
                "identity": format!("qsl-5084-commit-model-{size}"),
                "document": "CommitDomain", "formal_revision": 1}}],
            "documents": [{"file": "commit-start.json"}],
            "items": [item]
        }
    });
    let request_path = directory.join("analyze.json");
    let bytes =
        serde_json::to_vec(&request).map_err(|error| format!("serialize request: {error}"))?;
    write(directory, "analyze.json", &bytes)?;
    Ok(request_path)
}

fn source_identity(size: usize, horizon: usize) -> String {
    format!("qsl-5084-commit-{size}-{horizon}")
}

fn write(directory: &Path, name: &str, bytes: &[u8]) -> Result<(), String> {
    std::fs::write(directory.join(name), bytes).map_err(|error| format!("write {name}: {error}"))
}

pub(super) fn validate(
    exit: Option<i32>,
    outcome: &Value,
    size: usize,
    horizon: usize,
    required_symbolic: bool,
) -> Result<(), String> {
    let [item] = outcome["items"]
        .as_array()
        .map(Vec::as_slice)
        .ok_or("Driver result has no item array")?
    else {
        return Err("Driver did not return exactly one Possible item".into());
    };
    if item["claim_name"] != "CommitReachable"
        || item["request_index"].as_u64() != Some(0)
        || item["request"]["temporal"]["max_depth"].as_u64() != Some(horizon as u64)
    {
        return Err(
            "Driver result does not identify the requested Possible item and horizon".into(),
        );
    }
    let record = &item["record"];
    let method = item["accounting"]["tool"]["options"]["method"]
        .as_str()
        .or_else(|| item["accounting"]["method"].as_str())
        .unwrap_or("missing-method");
    let expected_method = if required_symbolic || size == 7 {
        "symbolic-possible"
    } else {
        "exploration"
    };
    if method != expected_method {
        return Err(format!(
            "Possible selected method {method}, expected {expected_method}"
        ));
    }
    if required_symbolic {
        if item["request"]["backend"] != "en-1" {
            return Err("required symbolic control lost its requested EN-1 backend".into());
        }
    } else if !item["request"]["options"]["method"].is_null()
        || !item["request"]["backend"].is_null()
    {
        return Err("automatic Possible request unexpectedly names a method or backend".into());
    }
    const DRIVER_INCONCLUSIVE_EXIT: i32 = 22;
    if exit != Some(DRIVER_INCONCLUSIVE_EXIT) || record["result"] != "inconclusive" {
        return Err(format!(
            "expected an inconclusive Driver result, received exit {exit:?}"
        ));
    }
    if horizon == size + 1 {
        if record["cause"]["kind"] != "bound-reached"
            || record["cause"]["depth"].as_u64() != u64::try_from(horizon).ok()
        {
            return Err("shorter Possible did not return the completed bounded-open result".into());
        }
        return Ok(());
    }
    if record["cause"]["kind"] != "well-definedness-unchecked" || !record["certification"].is_null()
    {
        return Err(
            "first-hit Possible lacks the required bounded unchecked-well-definedness result"
                .into(),
        );
    }
    if record["evidence"]["arm"] != "witness" {
        return Err("first-hit Possible did not return production witness evidence".into());
    }
    let paths = record["evidence"]["paths"]
        .as_array()
        .ok_or("production Possible result has no witness paths")?;
    if paths.len() != 1 || record["cause"]["sources"].as_array().map(Vec::len) != Some(paths.len())
    {
        return Err(
            "production Possible result did not retain one replayed witness per initial state"
                .into(),
        );
    }
    for (index, path) in paths.iter().enumerate() {
        let path = path.get("path").unwrap_or(path);
        let steps = path["steps"]
            .as_array()
            .ok_or("production witness path has no step array")?;
        let initial = path["initial"]
            .as_str()
            .and_then(|value| value.parse::<usize>().ok());
        if initial != Some(index) || steps.len() != horizon {
            return Err("production witness does not cover each initial at first-hit depth".into());
        }
    }
    Ok(())
}
