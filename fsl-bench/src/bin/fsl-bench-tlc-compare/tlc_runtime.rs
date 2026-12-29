// SPDX-License-Identifier: AGPL-3.0-or-later

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

use super::TlcTier;

const TLC_JAR_SHA256: &str = "660e7b331afbf57249801377f8352d12d953c838bf94e1dedd6b4c42bc6766c8";
const TLC_JAR_URL: &str =
    "https://github.com/tlaplus/tlaplus/releases/download/v1.8.0/tla2tools.jar";
const JAVA_ARGS: &[&str] = &["-Xms64m", "-Xmx4g", "-XX:ActiveProcessorCount=1"];
const TLC_ARGS: &[&str] = &[
    "-workers",
    "1",
    "-fp",
    "0",
    "-deadlock",
    "-metadir",
    "states",
    "-cleanup",
    "-noGenerateSpecTE",
];
const C1: &str = "-XX:TieredStopAtLevel=1";
const VERSION_TIMEOUT: &str = "10s";
const VERSION_KILL_GRACE: &str = "2s";
pub(super) const CASE_TIMEOUT: &str = "600s";
const TIMEOUT_KILL_GRACE: &str = "5s";

struct Java {
    executable: OsString,
    version: String,
}

fn java_environment(command: &mut Command) -> &mut Command {
    command
        .env("LC_ALL", "C")
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
}

fn java() -> Result<&'static Java, String> {
    static JAVA: OnceLock<Result<Java, String>> = OnceLock::new();

    JAVA.get_or_init(|| {
        let executable = match std::env::var_os("QSL_TLC_JAVA") {
            Some(path) => fs::canonicalize(path)
                .map_err(|error| format!("resolve QSL_TLC_JAVA: {error}"))?
                .into_os_string(),
            None => OsString::from("java"),
        };
        let output = java_environment(&mut Command::new("/usr/bin/timeout"))
            .args(["--kill-after", VERSION_KILL_GRACE, VERSION_TIMEOUT])
            .arg(&executable)
            .arg("-version")
            .output()
            .map_err(|error| format!("start Java for version reporting: {error}"))?;
        let stderr = String::from_utf8_lossy(&output.stderr);
        if !output.status.success() {
            return Err(format!(
                "Java version probe exited with {} (wall limit {VERSION_TIMEOUT}, kill grace {VERSION_KILL_GRACE}): {stderr}",
                output.status
            ));
        }
        let version = stderr
            .lines()
            .find(|line| line.contains("Runtime Environment"))
            .ok_or_else(|| format!("Java did not report its runtime version: {stderr}"))?
            .trim()
            .to_owned();
        Ok(Java {
            executable,
            version,
        })
    })
    .as_ref()
    .map_err(Clone::clone)
}

pub(super) fn tlc_jvm_version() -> Result<&'static str, String> {
    Ok(&java()?.version)
}

pub(super) fn tlc_options(tier: TlcTier) -> String {
    let mut options = JAVA_ARGS.to_vec();
    if tier == TlcTier::C1 {
        options.push(C1);
    }
    options.extend(TLC_ARGS);
    options.join(";")
}

pub(super) fn run_tlc_config(
    module_name: &str,
    module_source: &str,
    config: &str,
    jar: &Path,
    tier: TlcTier,
) -> Result<Output, String> {
    run_tlc_command(module_name, module_source, config, jar, tier, false).map(|(output, _)| output)
}

pub(super) fn run_tlc_with_trace(
    module_name: &str,
    module_source: &str,
    config: &str,
    jar: &Path,
    tier: TlcTier,
) -> Result<(Output, Option<serde_json::Value>), String> {
    run_tlc_command(module_name, module_source, config, jar, tier, true)
}

fn run_tlc_command(
    module_name: &str,
    module_source: &str,
    config: &str,
    jar: &Path,
    tier: TlcTier,
    trace: bool,
) -> Result<(Output, Option<serde_json::Value>), String> {
    let mut name = module_name.bytes();
    if !name.next().is_some_and(|byte| byte.is_ascii_alphabetic())
        || !name.all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
    {
        return Err(format!("invalid TLC module name: {module_name:?}"));
    }
    let jar = fs::canonicalize(jar).map_err(|error| format!("resolve TLC jar: {error}"))?;
    let directory =
        tempfile::tempdir().map_err(|error| format!("create TLC work directory: {error}"))?;
    let module_name = format!("{module_name}.tla");
    let config_name = "case.cfg";
    fs::write(directory.path().join(&module_name), module_source)
        .map_err(|error| format!("write TLA module: {error}"))?;
    fs::write(directory.path().join(config_name), config)
        .map_err(|error| format!("write TLC config: {error}"))?;

    let mut command = Command::new("/usr/bin/timeout");
    java_environment(&mut command)
        // The outer timeout supervises the whole child group. GNU time
        // measures Java itself, including startup and model loading.
        .args(["--kill-after", TIMEOUT_KILL_GRACE, CASE_TIMEOUT])
        .args(["/usr/bin/time", "-f", "peak_rss_kib=%M elapsed_s=%e"])
        .arg(&java()?.executable)
        .args(JAVA_ARGS)
        .current_dir(directory.path());
    if tier == TlcTier::C1 {
        command.arg(C1);
    }
    command.arg("-jar").arg(jar).args(TLC_ARGS);
    let trace_name = "witness.json";
    if trace {
        command.args(["-dumpTrace", "json", trace_name]);
    }
    let output = command
        .args(["-config", config_name, &module_name])
        .output()
        .map_err(|error| format!("start user-space TLC under GNU timeout and time: {error}"))?;
    let witness = if trace && output.status.code() == Some(12) {
        let bytes = fs::read(directory.path().join(trace_name))
            .map_err(|error| format!("read TLC structured invariant witness: {error}"))?;
        Some(
            serde_json::from_slice(&bytes)
                .map_err(|error| format!("decode TLC structured invariant witness: {error}"))?,
        )
    } else {
        None
    };
    Ok((output, witness))
}

// Keep the temporary directory alive for callers that obtain the jar from
// the release. A supplied, checked user-space jar needs no temporary owner.
pub(super) fn download_tlc_jar() -> Result<(Option<tempfile::TempDir>, PathBuf), String> {
    // Resolve and validate the shared Java executable before timing any arm.
    java()?;
    if let Some(path) = std::env::var_os("QSL_TLC_JAR") {
        let jar = PathBuf::from(path);
        verify_jar(&jar)?;
        return Ok((None, jar));
    }
    let directory =
        tempfile::tempdir().map_err(|error| format!("create TLC jar directory: {error}"))?;
    let jar = directory.path().join("tla2tools.jar");
    let output = Command::new("curl")
        .args([
            "--fail",
            "--location",
            "--silent",
            "--show-error",
            "--max-time",
            "60",
            "--output",
        ])
        .arg(&jar)
        .arg(TLC_JAR_URL)
        .output()
        .map_err(|error| format!("start curl for official TLC jar: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "download official TLC jar failed with {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    verify_jar(&jar)?;
    Ok((Some(directory), jar))
}

fn verify_jar(jar: &Path) -> Result<(), String> {
    let output = Command::new("sha256sum")
        .arg("--")
        .arg(jar)
        .output()
        .map_err(|error| format!("start sha256sum for TLC jar: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "TLC jar verification failed: {}",
            String::from_utf8_lossy(&output.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&output.stdout);
    let digest = stdout.split_whitespace().next().unwrap_or_default();
    if digest != TLC_JAR_SHA256 {
        return Err(format!(
            "TLC jar SHA256 mismatch: expected {TLC_JAR_SHA256}, got {digest}"
        ));
    }
    Ok(())
}
