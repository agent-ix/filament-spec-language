// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compare the ordinary native Possible route to pinned incremental Apalache.

use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Instant;

use serde::Serialize;
use serde_json::{json, Value};

use counterpart::Counterpart;
use workload::{Case, Workload};

#[path = "fsl-bench-possible-compare/apalache.rs"]
mod apalache;
#[path = "fsl-bench-possible-compare/counterpart.rs"]
mod counterpart;
#[path = "fsl-bench-possible-compare/native.rs"]
mod native;
#[path = "fsl-bench-possible-compare/workload.rs"]
mod workload;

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
    stderr: String,
    stop: Option<&'static str>,
    #[serde(skip_serializing_if = "Option::is_none")]
    trace: Option<Result<String, String>>,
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
    let process_wall_s = start.elapsed().as_secs_f64();
    let exit = output.status.code();
    let trace = (apalache && exit == Some(12)).then(|| {
        std::fs::read_to_string(directory.join("receipt/violation1.itf.json"))
            .map_err(|error| format!("Apalache ITF counterexample receipt: {error}"))
    });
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
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
        stop,
        trace,
    })
}

fn median(mut values: Vec<f64>) -> f64 {
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn wall_median(pairs: &[Value], tool: &str) -> Option<f64> {
    pairs
        .iter()
        .map(|pair| pair[tool]["process"]["process_wall_s"].as_f64())
        .collect::<Option<Vec<_>>>()
        .map(median)
}

fn rss_median(pairs: &[Value], tool: &str) -> Option<u64> {
    let mut values = pairs
        .iter()
        .map(|pair| pair[tool]["process"]["peak_rss_kib"].as_u64())
        .collect::<Option<Vec<_>>>()?;
    values.sort_unstable();
    values.get(values.len() / 2).copied()
}

fn observed<T>(value: Result<T, String>, received: impl FnOnce(T) -> Value) -> (bool, Value) {
    match value {
        Ok(value) => (true, received(value)),
        Err(error) => (false, json!({"unmatched_reason": error})),
    }
}

struct Comparison<'a> {
    tool: apalache::Tool,
    root: &'a Path,
    driver: &'a Path,
    cvc5: &'a Path,
    address_space_bytes: u64,
}

impl Comparison<'_> {
    fn row(&self, case: Case<'_>, shorter_matched: Option<bool>) -> Result<Value, String> {
        let horizon = case.horizon;
        let identity = case.workload.input_identity();
        let native_inputs = native::Inputs::new(case, false)?;
        let apalache_inputs = apalache::Inputs::new(case.workload);
        let mut pairs = Vec::with_capacity(PAIRS);
        let mut fallback = false;
        let mut all_symbolic = true;
        for pair in 0..PAIRS {
            let qsl_dir = self.root.join(format!("qsl-{identity}-{horizon}-{pair}"));
            let apalache_dir = self
                .root
                .join(format!("apalache-{identity}-{horizon}-{pair}"));
            std::fs::create_dir(&qsl_dir).map_err(|error| error.to_string())?;
            std::fs::create_dir(&apalache_dir).map_err(|error| error.to_string())?;
            let request = native_inputs.write_to(&qsl_dir)?;
            let qsl = driver_command(
                self.driver,
                self.cvc5,
                &qsl_dir,
                &request,
                self.address_space_bytes,
            );
            let apalache = self.tool.prepare(
                &apalache_inputs,
                horizon,
                &apalache_dir,
                self.address_space_bytes,
            )?;
            let row_offset = match case.workload {
                Workload::Commit(size) => size,
                Workload::Counterpart(_) => 0,
            };
            let qsl_first = (row_offset + horizon + pair) % 2 == 0;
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
                    native::validate(&native_inputs, process.exit, &outcome, case, false);
                let route = native::route(&outcome).ok();
                Ok((outcome, validation, route))
            });
            let (qsl_passed, qsl_result) = match qsl_result {
                Ok((outcome, validation, route)) => {
                    let used_fallback = route.map(|route| route.is_symbolic_fallback(horizon));
                    fallback |= used_fallback == Some(true);
                    all_symbolic &= route == Some(native::Route::SymbolicPossible);
                    (
                        validation.is_ok(),
                        json!({"outcome": outcome, "route": route,
                    "symbolic_fallback": used_fallback, "unmatched_reason": validation.err()}),
                    )
                }
                Err(error) => {
                    all_symbolic = false;
                    (false, json!({"unmatched_reason": error}))
                }
            };
            let qsl_result_check_s = result_check.elapsed().as_secs_f64();
            let apalache_result_check = Instant::now();
            let (apalache_passed, apalache_result) = observed(
                apalache
                    .as_ref()
                    .map_err(Clone::clone)
                    .and_then(|process| apalache::validate(process, case, &apalache_dir)),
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
        let is_shorter = case.is_pre_hit();
        let matched = outcomes_agree && (is_shorter || shorter_matched == Some(true));
        let kind = match (is_shorter, outcomes_agree, matched) {
            (true, true, _) => "bounded_open/no_hit",
            (false, true, true) => "first_hit",
            (false, true, false) => "witness_replay_only",
            _ => "unmatched",
        };
        let qsl_median = wall_median(&pairs, "qsl");
        let apalache_median = wall_median(&pairs, "apalache");
        let timing_credit = matched && !fallback;
        let ratio = if timing_credit {
            qsl_median
                .zip(apalache_median)
                .map(|(qsl, apalache)| qsl / apalache)
        } else {
            None
        };
        let mut row = json!({
            "model": case.workload.label(), "parameters": case.workload.parameters(),
            "horizon": horizon, "matched": matched, "kind": kind,
            "outcomes_agree": outcomes_agree, "shorter_horizon_matched": shorter_matched,
            "first_hit_depth": (!is_shorter && matched).then_some(horizon),
            "symbolic_fallback": fallback, "symbolic_qualified": matched && all_symbolic,
            "timing_credit": timing_credit,
            "qsl_process_median_s": qsl_median, "apalache_process_median_s": apalache_median,
            "qsl_peak_rss_median_kib": rss_median(&pairs, "qsl"),
            "apalache_peak_rss_median_kib": rss_median(&pairs, "apalache"),
            "qsl_over_apalache": ratio, "target_met": ratio.map(|ratio| ratio <= 1.0),
            "pairs": pairs,
        });
        let format = match case.workload {
            Workload::Commit(size) => {
                row["participants"] = json!(size);
                "qsl.field.possible/v2"
            }
            Workload::Counterpart(_) => "qsl.field.possible-counterpart/v1",
        };
        println!(
            "{}",
            json!({"format": format, "reference": self.tool.identity(&apalache_inputs),
            "qsl": {"driver": self.driver, "cvc5": cvc5_identity(self.cvc5)},
            "caps": {"wall_seconds": 600, "kill_grace_seconds": 5,
                "qsl_address_space_bytes": self.address_space_bytes,
                "apalache_address_space_bytes": self.address_space_bytes},
            "inputs": {"qsl": native_inputs, "apalache": apalache_inputs}, "row": row})
        );
        Ok(row)
    }

    fn paired(&self, mut case: Case<'_>) -> Result<bool, String> {
        let shorter = self.row(case, None)?["matched"] == true;
        case.horizon = case.first_hit;
        Ok(self.row(case, Some(shorter))?["matched"] == true)
    }
}

fn driver_command(
    driver: &Path,
    cvc5: &Path,
    directory: &Path,
    request: &Path,
    cap: u64,
) -> Command {
    let mut command = bounded_command(directory, cap);
    command
        .arg(driver)
        .arg("analyze")
        .arg(request)
        .env("FSL_CVC5", cvc5)
        .args(["--format", "json"]);
    command
}

fn required_symbolic_control(
    root: &Path,
    driver: &Path,
    cvc5: &Path,
    address_space_bytes: u64,
) -> Result<bool, String> {
    let directory = root.join("qsl-required-symbolic-7-9");
    std::fs::create_dir(&directory).map_err(|error| error.to_string())?;
    let case = Case::commit(7, 9);
    let inputs = native::Inputs::new(case, true)?;
    let request = inputs.write_to(&directory)?;
    let command = driver_command(driver, cvc5, &directory, &request, address_space_bytes);
    let process = measure(command, &directory, false)?;
    let result = serde_json::from_str::<Value>(&process.stdout)
        .map_err(|error| format!("symbolic control raw result: {error}"))
        .map(|outcome| {
            let validation = native::validate(&inputs, process.exit, &outcome, case, true);
            (outcome, validation)
        });
    let (matched, receipt) = match result {
        Ok((outcome, validation)) => (
            validation.is_ok(),
            json!({"route": native::route(&outcome).ok(),
            "outcome": outcome, "unmatched_reason": validation.err()}),
        ),
        Err(error) => (false, json!({"unmatched_reason": error})),
    };
    println!(
        "{}",
        json!({"format": "qsl.field.possible-control/v1",
            "control": "required-symbolic-possible", "participants": 7, "horizon": 9,
            "timing_credit": false, "matched": matched, "cvc5": cvc5_identity(cvc5),
            "inputs": inputs, "process": process, "receipt": receipt})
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

enum Mode {
    Matrix,
    Counterparts,
    Case(usize, usize),
    RequiredSymbolicControl,
}

fn execute(arguments: &[String]) -> Result<bool, String> {
    let invalid = || {
        "usage: fsl-bench-possible-compare \
        <matrix | counterparts | case <size> <horizon> | required-symbolic-control> \
        <Driver fsl> <cvc5> <address-space-bytes>"
            .to_owned()
    };
    let (mode, driver, cvc5, address_space_bytes) = match arguments {
        [mode, driver, cvc5, cap] => {
            let mode = match mode.as_str() {
                "matrix" => Mode::Matrix,
                "counterparts" => Mode::Counterparts,
                "required-symbolic-control" => Mode::RequiredSymbolicControl,
                _ => return Err(invalid()),
            };
            (mode, driver, cvc5, cap)
        }
        [mode, size, horizon, driver, cvc5, cap] if mode == "case" => {
            let (size, horizon) = axis(size, horizon)?;
            (Mode::Case(size, horizon), driver, cvc5, cap)
        }
        _ => return Err(invalid()),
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
    if matches!(mode, Mode::RequiredSymbolicControl) {
        return required_symbolic_control(temporary.path(), &driver, &cvc5, address_space_bytes);
    }
    let comparison = Comparison {
        tool: apalache::Tool::verified(temporary.path())?,
        root: temporary.path(),
        driver: &driver,
        cvc5: &cvc5,
        address_space_bytes,
    };
    let mut all_valid = true;
    match mode {
        Mode::Matrix => {
            for size in [3, 5, 7] {
                all_valid &= comparison.paired(Case::commit(size, size + 1))?;
            }
        }
        Mode::Counterparts => {
            for model in Counterpart::ALL {
                let expectation = model.expectation()?;
                let first_hit = expectation.actions.len();
                let horizon = first_hit.checked_sub(1).ok_or_else(|| {
                    format!("{} oracle found a hit in the initial state", model.label())
                })?;
                if !expectation.is_open(horizon) || !expectation.is_open(first_hit) {
                    return Err(format!(
                        "{} oracle found no live frontier at both bounds",
                        model.label()
                    ));
                }
                all_valid &= comparison.paired(Case {
                    workload: Workload::Counterpart(model),
                    horizon,
                    first_hit,
                    canonical_actions: Some(&expectation.actions),
                })?;
            }
        }
        Mode::Case(size, horizon) => {
            let row = comparison.row(Case::commit(size, horizon), None)?;
            all_valid = row["matched"] == true || row["kind"] == "witness_replay_only";
        }
        Mode::RequiredSymbolicControl => unreachable!("handled before Apalache setup"),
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
