// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the ordinary native Possible route to pinned incremental Apalache.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use serde::Serialize;
use serde_json::{json, Value};

#[path = "fsl-bench-possible-compare/apalache.rs"]
mod apalache;
#[path = "fsl-bench-possible-compare/native.rs"]
mod native;

const PAIRS: usize = 5;
const CVC5_VERSION: &str = "1.4.2";
const CVC5_SHA256: &str = "6aecddf466552b83bb5883756c7955e0c9d5ddcc6d7f45b48c2f6e06a741b102";

fn verify_digest(path: &Path, expected: &str) -> Result<(), String> {
    let output = Command::new("/usr/bin/sha256sum")
        .arg(path)
        .output()
        .map_err(|error| format!("hash {}: {error}", path.display()))?;
    if !output.status.success()
        || String::from_utf8_lossy(&output.stdout)
            .split_whitespace()
            .next()
            != Some(expected)
    {
        return Err(format!(
            "expected {} to have SHA-256 {expected}",
            path.display()
        ));
    }
    Ok(())
}

fn verified_cvc5(path: &str) -> Result<PathBuf, String> {
    let path = std::fs::canonicalize(path).map_err(|error| format!("resolve cvc5: {error}"))?;
    verify_digest(&path, CVC5_SHA256)?;
    let output = Command::new("/usr/bin/timeout")
        .args(["--kill-after=2s", "10s"])
        .arg(&path)
        .arg("--version")
        .env_clear()
        .output()
        .map_err(|error| format!("probe pinned cvc5: {error}"))?;
    let version = String::from_utf8_lossy(&output.stdout);
    if !output.status.success()
        || version
            .split_whitespace()
            .take(2)
            .ne(["cvc5", CVC5_VERSION])
    {
        return Err(format!("expected cvc5 {CVC5_VERSION}, received: {version}"));
    }
    Ok(path)
}

fn cvc5_identity(path: &Path) -> Value {
    json!({"path": path, "version": CVC5_VERSION, "sha256": CVC5_SHA256})
}

#[derive(Serialize)]
struct Process {
    exit: Option<i32>,
    process_wall_s: f64,
    peak_rss_kib: Option<u64>,
    stdout: String,
    stop: Option<&'static str>,
    #[serde(skip)]
    trace: Option<Result<Vec<u8>, String>>,
}

fn bounded_command(directory: &Path, address_space_bytes: u64) -> Command {
    let mut command = Command::new("/usr/bin/time");
    command
        .args([
            "-o",
            "rss",
            "-f",
            "%M",
            "/usr/bin/timeout",
            "--kill-after=5s",
            "600s",
        ])
        .arg("/usr/bin/prlimit")
        .arg(format!("--as={address_space_bytes}:{address_space_bytes}"))
        .arg("--")
        .current_dir(directory);
    command
}

fn measure(mut command: Command, directory: &Path, apalache: bool) -> Result<Process, String> {
    let start = Instant::now();
    let output = command
        .output()
        .map_err(|error| format!("start measurement process: {error}"))?;
    let exit = output.status.code();
    let trace = (apalache && exit == Some(12)).then(|| {
        std::fs::read(directory.join("receipt/violation1.itf.json"))
            .map_err(|error| format!("Apalache ITF counterexample receipt: {error}"))
    });
    let process_wall_s = start.elapsed().as_secs_f64();
    let stop = match exit {
        Some(124) => Some("wall_timeout"),
        Some(137) | None => Some("hard_kill_unattributed"),
        _ => None,
    };
    let peak_rss_kib = std::fs::read_to_string(directory.join("rss"))
        .ok()
        .and_then(|text| text.lines().last()?.trim().parse::<u64>().ok());
    Ok(Process {
        exit,
        process_wall_s,
        peak_rss_kib,
        stdout: String::from_utf8_lossy(&output.stdout).into_owned(),
        stop,
        trace,
    })
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn median_of_target(pairs: &[Value], tool: &str) -> Option<f64> {
    pairs
        .iter()
        .map(|pair| pair[tool]["process"]["process_wall_s"].as_f64())
        .collect::<Option<Vec<_>>>()
        .map(median)
}

fn observed<T>(value: Result<T, String>, received: impl FnOnce(T) -> Value) -> (bool, Value) {
    match value {
        Ok(value) => (true, received(value)),
        Err(error) => (false, json!({"unmatched_reason": error})),
    }
}

fn row(
    tool: &apalache::Tool,
    root: &Path,
    driver: &Path,
    cvc5: &Path,
    address_space_bytes: u64,
    required_symbolic: bool,
    size: usize,
    horizon: usize,
    shorter_matched: Option<bool>,
) -> Result<Value, String> {
    let mut pairs = Vec::with_capacity(PAIRS);
    for pair in 0..PAIRS {
        let qsl_dir = root.join(format!("qsl-{size}-{horizon}-{pair}"));
        let apalache_dir = root.join(format!("apalache-{size}-{horizon}-{pair}"));
        std::fs::create_dir(&qsl_dir).map_err(|error| error.to_string())?;
        std::fs::create_dir(&apalache_dir).map_err(|error| error.to_string())?;
        let request = native::prepare_request(&qsl_dir, size, horizon, required_symbolic)?;
        let mut qsl = bounded_command(&qsl_dir, address_space_bytes);
        qsl.arg(driver)
            .arg("analyze")
            .arg(request)
            .env("FSL_CVC5", cvc5)
            .args(["--format", "json"]);
        let apalache = tool.prepare(size, horizon, &apalache_dir, address_space_bytes)?;
        let qsl_first = (size + horizon + pair) % 2 == 0;
        let (qsl, apalache) = if qsl_first {
            let qsl = measure(qsl, &qsl_dir, false);
            (qsl, measure(apalache, &apalache_dir, true))
        } else {
            let apalache = measure(apalache, &apalache_dir, true);
            (measure(qsl, &qsl_dir, false), apalache)
        };
        let result_check = Instant::now();
        let qsl_result = qsl.as_ref().map_err(Clone::clone).and_then(|process| {
            let outcome: Value = serde_json::from_str(&process.stdout)
                .map_err(|error| format!("QSL raw result: {error}"))?;
            let validation =
                native::validate(process.exit, &outcome, size, horizon, required_symbolic);
            Ok((outcome, validation))
        });
        let (qsl_passed, qsl_result) = match qsl_result {
            Ok((outcome, validation)) => (
                validation.is_ok(),
                json!({"outcome": outcome, "unmatched_reason": validation.err()}),
            ),
            Err(error) => (false, json!({"unmatched_reason": error})),
        };
        let qsl_result_check_s = result_check.elapsed().as_secs_f64();
        let apalache_result_check = Instant::now();
        let (apalache_passed, apalache_result) = observed(
            apalache
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|process| apalache::validate(process, size, horizon, &apalache_dir)),
            |value| value,
        );
        let apalache_result_check_s = apalache_result_check.elapsed().as_secs_f64();
        pairs.push(json!({
            "pair": pair + 1,
            "first": if qsl_first { "qsl" } else { "apalache" },
            "qsl": {"process": qsl.as_ref().ok(), "launch_error": qsl.as_ref().err(),
                "receipt": qsl_result, "result_check_s": qsl_result_check_s, "workers": 1},
            "apalache": {"process": apalache.as_ref().ok(), "launch_error": apalache.as_ref().err(),
                "receipt": apalache_result, "result_check_s": apalache_result_check_s, "workers": 1},
            "outcomes_agree": qsl_passed && apalache_passed,
        }));
    }
    let outcomes_agree = pairs.iter().all(|pair| pair["outcomes_agree"] == true);
    let is_shorter = horizon == size + 1;
    let matched = outcomes_agree && (is_shorter || shorter_matched == Some(true));
    let kind = match (is_shorter, outcomes_agree, matched) {
        (true, true, _) => "bounded_open/no_hit",
        (false, true, true) => "first_hit",
        (false, true, false) => "witness_replay_only",
        _ => "unmatched",
    };
    let qsl_median = median_of_target(&pairs, "qsl");
    let apalache_median = median_of_target(&pairs, "apalache");
    let ratio = if matched {
        qsl_median
            .zip(apalache_median)
            .map(|(qsl, apalache)| qsl / apalache)
    } else {
        None
    };
    Ok(json!({
        "participants": size, "horizon": horizon, "matched": matched, "kind": kind,
        "outcomes_agree": outcomes_agree, "shorter_horizon_matched": shorter_matched,
        "first_hit_depth": (!is_shorter && matched).then_some(horizon),
        "qsl_process_median_s": qsl_median, "apalache_process_median_s": apalache_median,
        "qsl_over_apalache": ratio, "target_met": ratio.map(|ratio| ratio <= 1.0),
        "pairs": pairs,
    }))
}

fn required_symbolic_control(
    root: &Path,
    driver: &Path,
    cvc5: &Path,
    address_space_bytes: u64,
) -> Result<bool, String> {
    let directory = root.join("qsl-required-symbolic-7-9");
    std::fs::create_dir(&directory).map_err(|error| error.to_string())?;
    let request = native::prepare_request(&directory, 7, 9, true)?;
    let mut command = bounded_command(&directory, address_space_bytes);
    command
        .arg(driver)
        .arg("analyze")
        .arg(request)
        .env("FSL_CVC5", cvc5)
        .args(["--format", "json"]);
    let process = measure(command, &directory, false)?;
    let result = serde_json::from_str::<Value>(&process.stdout)
        .map_err(|error| format!("symbolic control raw result: {error}"))
        .and_then(|outcome| native::validate(process.exit, &outcome, 7, 9, true).map(|()| outcome));
    let (matched, receipt) = match result {
        Ok(outcome) => (true, json!({"outcome": outcome})),
        Err(error) => (false, json!({"unmatched_reason": error})),
    };
    println!(
        "{}",
        json!({"format": "qsl.field.possible-control/v1",
            "control": "required-symbolic-possible", "participants": 7, "horizon": 9,
            "timing_credit": false, "matched": matched, "cvc5": cvc5_identity(cvc5),
            "process": process, "receipt": receipt})
    );
    Ok(matched)
}

fn axis(size: &str, horizon: &str) -> Result<(usize, usize), String> {
    let size = size.parse::<usize>().map_err(|error| error.to_string())?;
    let horizon = horizon
        .parse::<usize>()
        .map_err(|error| error.to_string())?;
    if !matches!(size, 3 | 5 | 7) || !matches!(horizon.checked_sub(size), Some(1 | 2)) {
        return Err("expected participants 3, 5, or 7, and horizon n+1 or n+2".into());
    }
    Ok((size, horizon))
}

fn execute(arguments: &[String]) -> Result<bool, String> {
    if let [control, driver, cvc5, address_space_bytes] = arguments {
        if control == "required-symbolic-control" {
            let driver = std::fs::canonicalize(driver)
                .map_err(|error| format!("resolve Driver executable: {error}"))?;
            let cvc5 = verified_cvc5(cvc5)?;
            let address_space_bytes = address_space_bytes
                .parse::<u64>()
                .map_err(|error| format!("invalid address-space cap: {error}"))?;
            if address_space_bytes == 0 {
                return Err("address-space cap must be positive".into());
            }
            let temporary = tempfile::tempdir().map_err(|error| error.to_string())?;
            return required_symbolic_control(
                temporary.path(),
                &driver,
                &cvc5,
                address_space_bytes,
            );
        }
    }
    let (axes, driver, cvc5, address_space_bytes) = match arguments {
        [matrix, driver, cvc5, address_space_bytes] if matrix == "matrix" => ([3, 5, 7]
            .into_iter()
            .flat_map(|size| [(size, size + 1), (size, size + 2)])
            .collect(), driver, cvc5, address_space_bytes),
        [case, size, horizon, driver, cvc5, address_space_bytes] if case == "case" =>
            (vec![axis(size, horizon)?], driver, cvc5, address_space_bytes),
        _ => return Err("usage: fsl-bench-possible-compare matrix <Driver fsl> <cvc5> <address-space-bytes> | case <size> <horizon> <Driver fsl> <cvc5> <address-space-bytes> | required-symbolic-control <Driver fsl> <cvc5> <address-space-bytes>".into()),
    };
    let driver = std::fs::canonicalize(driver)
        .map_err(|error| format!("resolve Driver executable: {error}"))?;
    let cvc5 = verified_cvc5(cvc5)?;
    let address_space_bytes = address_space_bytes
        .parse::<u64>()
        .map_err(|error| format!("invalid address-space cap: {error}"))?;
    if address_space_bytes == 0 {
        return Err("address-space cap must be positive".into());
    }
    let temporary = tempfile::tempdir().map_err(|error| error.to_string())?;
    let tool = apalache::Tool::verified(temporary.path())?;
    let standalone = axes.len() == 1;
    let mut shorter = None;
    let mut all_valid = true;
    for (size, horizon) in axes {
        let shorter_matched = shorter
            .filter(|(measured_size, _)| *measured_size == size)
            .map(|(_, matched)| matched);
        let value = row(
            &tool,
            temporary.path(),
            &driver,
            &cvc5,
            address_space_bytes,
            false,
            size,
            horizon,
            shorter_matched,
        )?;
        if horizon == size + 1 {
            shorter = Some((size, value["matched"] == true));
        }
        all_valid &=
            value["matched"] == true || (standalone && value["kind"] == "witness_replay_only");
        println!(
            "{}",
            json!({"format": "qsl.field.possible/v2", "reference": tool.identity(),
            "qsl": {"driver": driver.display().to_string(),
                "cvc5": cvc5_identity(&cvc5)},
            "caps": {"wall_seconds": 600, "kill_grace_seconds": 5,
                "qsl_address_space_bytes": address_space_bytes,
                "apalache_address_space_bytes": address_space_bytes}, "row": value})
        );
    }
    Ok(all_valid)
}

fn main() -> ExitCode {
    match execute(&std::env::args().skip(1).collect::<Vec<_>>()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
