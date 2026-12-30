// SPDX-License-Identifier: AGPL-3.0-or-later

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;
use serde_json::{json, Value};

use super::workload::{Case, Workload};
use super::Process;

const COMMIT_SOURCE: &str = include_str!("../../../models/qsl-5084/CommitPossible.tla");
const JAR_SHA256: &str = "f2d43f2e279a657be50b2ecec3a013ba2915266008a2562b38412c3269347dc9";
const VERSION: &str = "0.63.0";
const VM_OPTIONS: &[&str] = &["-Xms64m", "-Xmx4g", "-XX:ActiveProcessorCount=1"];
const CHECK_OPTIONS: &[&str] = &[
    "check",
    "--algo=incremental",
    "--smt-solver=z3",
    "--smt-encoding=oopsla19",
    "--init=Init",
    "--next=Next",
    "--no-deadlock=true",
];

#[derive(Serialize)]
pub(super) struct Inputs {
    module_name: &'static str,
    source: &'static str,
    config: String,
    options: Vec<String>,
}

impl Inputs {
    pub(super) fn new(workload: Workload) -> Self {
        let (module_name, source, constants, invariant) = match workload {
            Workload::Commit(size) => (
                "CommitPossible",
                COMMIT_SOURCE,
                format!("CONSTANT N = {size}\n"),
                "NoCommit",
            ),
            Workload::Counterpart(model) => (
                model.module_name(),
                model.module_source(),
                model.constants(),
                "NoGoal",
            ),
        };
        let mut options: Vec<_> = CHECK_OPTIONS
            .iter()
            .map(|option| (*option).to_owned())
            .collect();
        options.extend([
            format!("--config={module_name}.cfg"),
            format!("--inv={invariant}"),
        ]);
        Self {
            module_name,
            source,
            config: format!("{constants}INIT Init\nNEXT Next\nINVARIANT {invariant}\n"),
            options,
        }
    }
}

pub(super) struct Tool {
    java: PathBuf,
    jar: PathBuf,
    runtime: String,
}

fn path(variable: &str) -> Result<PathBuf, String> {
    fs::canonicalize(std::env::var_os(variable).ok_or_else(|| format!("set {variable}"))?)
        .map_err(|error| format!("resolve {variable}: {error}"))
}

fn java_home(directory: &Path) -> OsString {
    let mut option = OsString::from("-Duser.home=");
    option.push(directory);
    option
}

impl Tool {
    pub(super) fn verified(home: &Path) -> Result<Self, String> {
        let java = path("QSL_APALACHE_JAVA")?;
        let jar = path("QSL_APALACHE_JAR")?;
        super::verify_digest(&jar, JAR_SHA256)?;
        let output = Command::new("/usr/bin/timeout")
            .args(["--kill-after=2s", "10s"])
            .arg(&java)
            .arg("-version")
            .env_clear()
            .env("LC_ALL", "C")
            .output()
            .map_err(|error| format!("probe pinned Java: {error}"))?;
        let runtime = String::from_utf8_lossy(&output.stderr).trim().to_owned();
        if !output.status.success() || !runtime.contains("Temurin-21.0.9+10") {
            return Err(format!("expected Temurin 21.0.9+10, received: {runtime}"));
        }
        let tool = Self { java, jar, runtime };
        let version = tool
            .java_command("/usr/bin/timeout", home)
            .arg("version")
            .output()
            .map_err(|error| error.to_string())?;
        if !version.status.success() || String::from_utf8_lossy(&version.stdout).trim() != VERSION {
            return Err(format!(
                "Apalache version probe failed: {}",
                String::from_utf8_lossy(&version.stdout)
            ));
        }
        Ok(tool)
    }

    // Prepare HOME/outside artifacts before any child process clock starts.
    fn java_command(&self, timeout: &str, home: &Path) -> Command {
        let mut command = Command::new(timeout);
        command
            .args(["--kill-after=2s", "10s"])
            .arg(&self.java)
            .args(VM_OPTIONS)
            .arg(java_home(home))
            .arg("-jar")
            .arg(&self.jar)
            .current_dir(home)
            .env_clear()
            .env("LC_ALL", "C")
            .env("HOME", home);
        command
    }

    pub(super) fn prepare(
        &self,
        inputs: &Inputs,
        horizon: usize,
        directory: &Path,
        address_space_bytes: u64,
    ) -> Result<Command, String> {
        let module = format!("{}.tla", inputs.module_name);
        fs::write(directory.join(&module), inputs.source).map_err(|error| error.to_string())?;
        fs::write(
            directory.join(format!("{}.cfg", inputs.module_name)),
            &inputs.config,
        )
        .map_err(|error| error.to_string())?;
        let mut command = super::bounded_command(directory, address_space_bytes);
        command
            .arg(&self.java)
            .args(VM_OPTIONS)
            .arg(java_home(directory))
            .arg("-jar")
            .arg(&self.jar)
            .args(["--out-dir=out", "--run-dir=receipt"])
            .args(&inputs.options)
            .arg(format!("--length={horizon}"))
            .arg(module)
            .env_clear()
            .env("LC_ALL", "C")
            .env("HOME", directory);
        Ok(command)
    }

    pub(super) fn identity(&self, inputs: &Inputs) -> Value {
        json!({"version": VERSION, "jar_sha256": JAR_SHA256, "java_version": self.runtime,
            "java_options": VM_OPTIONS, "options": inputs.options,
            "configuration_home": "fresh HOME and JVM user.home for each process",
            "tool": "apalache", "workers": 1})
    }
}

pub(super) fn validate(
    process: &Process,
    case: Case<'_>,
    directory: &Path,
) -> Result<Value, String> {
    let horizon = case.horizon;
    if case.is_pre_hit() && process.exit == Some(0) {
        let marker = format!("Checker reports no error up to computation length {horizon}");
        if process.stdout.lines().any(|line| line.contains(&marker))
            && process
                .stdout
                .lines()
                .any(|line| line.contains("The outcome is: NoError"))
            && !directory.join("receipt/violation1.itf.json").exists()
        {
            return Ok(json!({"outcome": "NoError", "bound": horizon,
                "proof_strength": "bounded_invariant_only"}));
        }
    }
    if !case.is_pre_hit()
        && process.exit == Some(12)
        && process
            .stdout
            .lines()
            .any(|line| line.contains("The outcome is: Error"))
    {
        let trace = process
            .trace
            .as_ref()
            .ok_or("missing Apalache receipt")?
            .as_ref()
            .map_err(Clone::clone)?;
        let trace: Value = serde_json::from_str(trace).map_err(|error| error.to_string())?;
        replay_trace(&trace, case)?;
        return Ok(
            json!({"outcome": "Counterexample", "witness_depth": horizon,
            "proof_strength": "finite_counterexample", "trace": trace}),
        );
    }
    Err("Apalache did not return the required bounded result".into())
}

fn replay_trace(trace: &Value, case: Case<'_>) -> Result<(), String> {
    if trace["#meta"]["format"] != "ITF" {
        return Err("Apalache counterexample is not an ITF trace".into());
    }
    let states = trace["states"]
        .as_array()
        .ok_or("Apalache trace has no states")?;
    if states.len() != case.first_hit + 1 {
        return Err("Apalache trace does not end at the exact first-hit depth".into());
    }
    for (index, row) in states.iter().enumerate() {
        if row["#meta"]["index"]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            != Some(index)
        {
            return Err("Apalache trace has wrong state index".into());
        }
    }
    match case.workload {
        Workload::Commit(size) => replay_commit(states, size, case.first_hit),
        Workload::Counterpart(model) => model.replay_itf(states),
    }
}

fn replay_commit(states: &[Value], size: usize, horizon: usize) -> Result<(), String> {
    let mut previous = vec![false; size];
    for (index, row) in states.iter().enumerate() {
        if integer(&row["N"]) != Some(size) {
            return Err("Apalache trace has wrong population size".into());
        }
        let expected = if index == 0 {
            "init"
        } else if index == horizon {
            "committed"
        } else {
            "prepared"
        };
        if row["coordinator"] != expected {
            return Err("Apalache trace has an unexpected coordinator phase".into());
        }
        let entries = row["participants"]["#map"]
            .as_array()
            .ok_or("ITF participants is not a map")?;
        let mut flags = vec![None; size];
        for entry in entries {
            let [key, value] = entry
                .as_array()
                .map(Vec::as_slice)
                .ok_or("invalid ITF map entry")?
            else {
                return Err("invalid ITF map entry cardinality".into());
            };
            let key = integer(key)
                .and_then(|key| key.checked_sub(1))
                .and_then(|key| flags.get_mut(key))
                .ok_or("ITF participant is out of range")?;
            let flag = match value.as_str() {
                Some("init") => false,
                Some("ready") => true,
                _ => return Err("unexpected participant phase before first commit".into()),
            };
            if key.replace(flag).is_some() {
                return Err("duplicate ITF participant".into());
            }
        }
        let flags: Vec<_> = flags
            .into_iter()
            .collect::<Option<_>>()
            .ok_or("incomplete ITF participant map")?;
        if (2..horizon).contains(&index) {
            let mut changes = flags.iter().zip(&previous).filter(|(new, old)| new != old);
            if changes.next() != Some((&true, &false)) || changes.next().is_some() {
                return Err(
                    "participant-ready step does not change exactly one fresh participant".into(),
                );
            }
        } else if flags != previous || (index == horizon && flags.contains(&false)) {
            return Err(
                "prepare/commit step changes participants or commits before all are ready".into(),
            );
        }
        previous = flags;
    }
    Ok(())
}

fn integer(value: &Value) -> Option<usize> {
    value["#bigint"].as_str()?.parse().ok()
}
