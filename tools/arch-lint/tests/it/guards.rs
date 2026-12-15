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
fn cargo_sentinel() -> tempfile::TempDir {
    use std::os::unix::fs::symlink;

    let directory = tempfile::tempdir().expect("create the Cargo sentinel directory");
    symlink(
        env!("CARGO_BIN_EXE_arch-lint"),
        directory.path().join("cargo"),
    )
    .expect("install the Cargo sentinel");
    directory
}

#[trace("FR-064-AC-6")]
#[test]
#[cfg(unix)]
fn static_selection_runs_without_starting_cargo() {
    let sentinel = cargo_sentinel();
    let sentinel_probe = Command::new("cargo")
        .env("PATH", sentinel.path())
        .arg("metadata")
        .output()
        .expect("the Cargo sentinel is executable");
    assert_ne!(sentinel_probe.status.code(), Some(0));
    assert!(
        String::from_utf8_lossy(&sentinel_probe.stderr).contains("usage: arch-lint"),
        "the sentinel must identify an unexpected Cargo spawn"
    );

    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("PATH", sentinel.path())
        .args([
            "guards",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "static",
        ])
        .output()
        .expect("run the complete static guard selection");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        !text.contains("usage: arch-lint"),
        "the static selection attempted to start Cargo: {text}"
    );
    for rule in ["string-edge", "import-graph", "checker-wire-imports"] {
        assert!(text.contains(&format!("GUARD-TIME {rule}")), "{text}");
    }
}

#[trace("FR-064-AC-6")]
#[test]
#[cfg(unix)]
fn guards_accepts_a_named_rule_selection() {
    let sentinel = cargo_sentinel();
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .env("PATH", sentinel.path())
        .args([
            "guards",
            "--fsl",
            workspace_root().to_str().expect("workspace path is UTF-8"),
            "--rules",
            "import-graph",
        ])
        .output()
        .expect("run the named guard selection");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(output.status.success(), "{text}");
    assert!(text.contains("GUARD-TIME import-graph"), "{text}");
    assert!(!text.contains("GUARD-TIME layering"), "{text}");
    assert!(!text.contains("GUARD-TIME default-feature-lib"), "{text}");
}

#[trace("FR-064-AC-6")]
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
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!output.status.success(), "{text}");
    assert!(text.contains("separate compile command"), "{text}");
}
