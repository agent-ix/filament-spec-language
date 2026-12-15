// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rule selection for the consolidated architecture guards.

use std::{path::PathBuf, process::Command};

use ix_trace_rs::trace;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("the workspace root canonicalizes")
}

#[cfg(unix)]
fn path_sentinel() -> (tempfile::TempDir, PathBuf) {
    use std::os::unix::fs::symlink;

    let directory = tempfile::tempdir().expect("create the PATH sentinel directory");
    symlink(
        env!("CARGO_BIN_EXE_cargo-sentinel"),
        directory.path().join("cargo"),
    )
    .expect("install the Cargo sentinel on PATH");
    let log = directory.path().join("path-invocations.log");
    (directory, log)
}

#[cfg(unix)]
fn cargo_invocations(path: &PathBuf) -> Vec<String> {
    std::fs::read_to_string(path)
        .unwrap_or_default()
        .lines()
        .map(str::to_owned)
        .collect()
}

#[cfg(unix)]
fn run_guard(mode: &str, rules: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args([
            mode,
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            rules,
        ])
        .output()
        .expect("run the selected guard rules")
}

#[cfg(unix)]
fn output_text(output: &std::process::Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

#[trace("FR-064-AC-16")]
#[test]
fn package_default_run_names_the_architecture_cli() {
    let manifest_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let manifest = std::fs::read_to_string(&manifest_path).expect("read arch-lint manifest");
    let manifest: toml::Value = toml::from_str(&manifest).expect("parse arch-lint manifest");
    assert_eq!(
        manifest["package"]["default-run"].as_str(),
        Some("arch-lint")
    );
}

#[trace("FR-064-AC-16")]
#[test]
#[cfg(unix)]
fn fast_static_selection_runs_without_path_or_cargo_invocations() {
    let (path_sentinel, path_log) = path_sentinel();
    let cargo_log = path_sentinel.path().join("cargo-env-invocations.log");
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("PATH", path_sentinel.path())
        .env("CARGO", env!("CARGO_BIN_EXE_cargo-sentinel"))
        .env("ARCH_LINT_PATH_SENTINEL_LOG", &path_log)
        .env("ARCH_LINT_CARGO_SENTINEL_LOG", &cargo_log)
        .args([
            "guards",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "static",
        ])
        .output()
        .expect("run the complete fast static guard selection");
    let text = output_text(&output);
    assert!(
        cargo_invocations(&path_log).is_empty(),
        "the fast static selection launched Cargo found through PATH: {text}"
    );
    assert!(
        cargo_invocations(&cargo_log).is_empty(),
        "the fast static selection launched the CARGO override: {text}"
    );
    for rule in ["string-edge", "import-graph", "checker-wire-imports"] {
        assert!(text.contains(&format!("GUARD-TIME {rule}")), "{text}");
    }
}

#[trace("FR-064-AC-16")]
#[test]
#[cfg(unix)]
fn slow_static_selection_runs_without_path_or_cargo_invocations() {
    let (path_sentinel, path_log) = path_sentinel();
    let cargo_log = path_sentinel.path().join("cargo-env-invocations.log");
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("PATH", path_sentinel.path())
        .env("CARGO", env!("CARGO_BIN_EXE_cargo-sentinel"))
        .env("ARCH_LINT_PATH_SENTINEL_LOG", &path_log)
        .env("ARCH_LINT_CARGO_SENTINEL_LOG", &cargo_log)
        .args([
            "guards-slow",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "static",
        ])
        .output()
        .expect("run the complete slow static guard selection");
    let text = output_text(&output);
    assert!(
        cargo_invocations(&path_log).is_empty(),
        "the slow static selection launched Cargo found through PATH: {text}"
    );
    assert!(
        cargo_invocations(&cargo_log).is_empty(),
        "the slow static selection launched the CARGO override: {text}"
    );
    for rule in ["api-surface", "size-ratchet", "public-surface"] {
        assert!(text.contains(&format!("GUARD-TIME {rule}")), "{text}");
    }
    for excluded in [
        "test-binary-size",
        "trusted-base",
        "discarded-error-ratchet",
    ] {
        assert!(!text.contains(&format!("GUARD-TIME {excluded}")), "{text}");
    }
}

#[trace("FR-064-AC-16")]
#[test]
#[cfg(unix)]
fn metadata_rules_reach_path_and_cargo_sentinels() {
    let (path_sentinel, path_log) = path_sentinel();
    let path_output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("PATH", path_sentinel.path())
        .env_remove("CARGO")
        .env("ARCH_LINT_PATH_SENTINEL_LOG", &path_log)
        .args([
            "guards",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "layering",
        ])
        .output()
        .expect("run the known PATH-backed Cargo metadata rule");
    let path_text = output_text(&path_output);
    assert!(path_text.contains("GUARD-TIME layering"), "{path_text}");
    let path_calls = cargo_invocations(&path_log);
    assert!(!path_calls.is_empty(), "PATH sentinel was not invoked");
    assert!(path_calls.iter().any(|call| call.starts_with("metadata")));

    let cargo_log = path_sentinel.path().join("cargo-env-invocations.log");
    let previous_count = cargo_invocations(&cargo_log).len();
    let cargo_output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("CARGO", env!("CARGO_BIN_EXE_cargo-sentinel"))
        .env("ARCH_LINT_CARGO_SENTINEL_LOG", &cargo_log)
        .args([
            "guards-slow",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "test-binary-size",
        ])
        .output()
        .expect("run the known CARGO-override metadata rule");
    let cargo_text = output_text(&cargo_output);
    assert!(
        cargo_text.contains("GUARD-TIME test-binary-size"),
        "{cargo_text}"
    );
    let cargo_calls = cargo_invocations(&cargo_log);
    assert!(
        cargo_calls.len() > previous_count,
        "CARGO override sentinel was not invoked: {cargo_calls:?}"
    );
    assert!(cargo_calls[previous_count..]
        .iter()
        .any(|call| call.starts_with("metadata")));
}

#[trace("FR-064-AC-16")]
#[test]
#[cfg(unix)]
fn guards_accepts_a_named_rule_selection() {
    let output = run_guard("guards", "import-graph");
    let text = output_text(&output);
    assert!(output.status.success(), "{text}");
    assert!(text.contains("GUARD-TIME import-graph"), "{text}");
    assert!(!text.contains("GUARD-TIME layering"), "{text}");
    assert!(!text.contains("GUARD-TIME default-feature-lib"), "{text}");
}

#[trace("FR-064-AC-16")]
#[test]
#[cfg(unix)]
fn guards_rejects_compile_rule_selection_with_separate_command_hint() {
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args([
            "guards",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "default-feature-lib",
        ])
        .output()
        .expect("reject the compile rule as a guard selection");
    let text = output_text(&output);
    assert!(!output.status.success(), "{text}");
    assert!(text.contains("separate compile command"), "{text}");
}
