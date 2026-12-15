// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059-AC-22: a library that needs a feature only another member enables.

use std::{fs, path::Path, process::Command};

use ix_trace_rs::trace;

fn write(root: &Path, path: &str, contents: &str) {
    let path = root.join(path);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

fn package(root: &Path, name: &str, extra: &str, source: &str) {
    write(
        root,
        &format!("{name}/Cargo.toml"),
        &format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2021\"\n{extra}"),
    );
    write(root, &format!("{name}/src/lib.rs"), source);
}

/// `provider` gates `exported` behind `test-support`. `consumer` calls it with
/// the feature off. `enabler` turns the feature on, so a workspace build passes.
fn workspace(consumer_source: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "Cargo.toml",
        "[workspace]\nmembers = [\"provider\", \"consumer\", \"enabler\"]\nresolver = \"2\"\n",
    );
    package(
        dir.path(),
        "provider",
        "[features]\ntest-support = []\n",
        "#[cfg(feature = \"test-support\")]\npub fn exported() {}\npub fn always() {}\n",
    );
    package(
        dir.path(),
        "consumer",
        "[dependencies]\nprovider = { path = \"../provider\" }\n",
        consumer_source,
    );
    package(
        dir.path(),
        "enabler",
        "[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\nconsumer = { path = \"../consumer\" }\n",
        "",
    );
    dir
}

fn run(root: &Path) -> (Option<i32>, String) {
    run_with(Command::new(env!("CARGO_BIN_EXE_arch-lint")), root)
}

/// Runs the guard with `CARGO_TARGET_DIR` set to `target`, as a host-wide
/// or build-tool target directory shared between workspaces sets it.
fn run_in_shared_target(root: &Path, target: &Path) -> (Option<i32>, String) {
    let mut command = Command::new(env!("CARGO_BIN_EXE_arch-lint"));
    command.env("CARGO_TARGET_DIR", target);
    run_with(command, root)
}

fn run_with(mut command: Command, root: &Path) -> (Option<i32>, String) {
    let output = command
        .args(["default-feature-lib", "--fsl"])
        .arg(root)
        .args(["-j", "4"])
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    (output.status.code(), text)
}

#[trace("FR-059-AC-22")]
#[test]
fn a_library_that_needs_a_feature_only_a_sibling_enables_fails_naming_it() {
    let dir = workspace("pub fn call() { provider::exported() }\n");
    let workspace_build = Command::new("cargo")
        .args(["check", "--workspace", "--offline", "--manifest-path"])
        .arg(dir.path().join("Cargo.toml"))
        .args(["-j", "4"])
        .output()
        .unwrap();
    assert!(
        workspace_build.status.success(),
        "the workspace build hides the leak: {}",
        String::from_utf8_lossy(&workspace_build.stderr)
    );
    let (code, text) = run(dir.path());
    assert_ne!(code, Some(0), "{text}");
    assert!(text.contains("FAIL consumer"), "{text}");
    assert!(!text.contains("FAIL provider"), "{text}");
    assert!(!text.contains("FAIL enabler"), "{text}");
}

#[trace("FR-059-AC-22")]
#[test]
fn libraries_that_compile_alone_pass() {
    let dir = workspace("pub fn call() { provider::always() }\n");
    let (code, text) = run(dir.path());
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("3 packages"), "{text}");
    assert!(text.contains("PASS"), "{text}");
}

/// The valid independent library: `consumer` enables the feature it calls
/// itself, so it compiles alone.
#[trace("FR-059-AC-22")]
#[test]
fn a_library_that_enables_the_feature_it_needs_passes() {
    let dir = tempfile::tempdir().unwrap();
    write(
        dir.path(),
        "Cargo.toml",
        "[workspace]\nmembers = [\"provider\", \"consumer\"]\nresolver = \"2\"\n",
    );
    package(
        dir.path(),
        "provider",
        "[features]\ntest-support = []\n",
        "#[cfg(feature = \"test-support\")]\npub fn exported() {}\n",
    );
    package(
        dir.path(),
        "consumer",
        "[dependencies]\nprovider = { path = \"../provider\", features = [\"test-support\"] }\n",
        "pub fn call() { provider::exported() }\n",
    );
    let (code, text) = run(dir.path());
    assert_eq!(code, Some(0), "{text}");
    assert!(text.contains("2 packages"), "{text}");
    assert!(text.contains("PASS"), "{text}");
}

/// A target directory shared with another workspace holds a same-named
/// `consumer` that compiles, built after the leaking workspace's sources were
/// written. The guard still compiles the leaking workspace's own `consumer`.
#[trace("FR-059-AC-22")]
#[test]
fn a_shared_target_directory_does_not_hide_the_leak() {
    let shared = tempfile::tempdir().unwrap();
    let leaking = workspace("pub fn call() { provider::exported() }\n");
    let independent = workspace("pub fn call() { provider::always() }\n");
    let (code, text) = run_in_shared_target(independent.path(), shared.path());
    assert_eq!(code, Some(0), "{text}");
    let (code, text) = run_in_shared_target(leaking.path(), shared.path());
    assert_ne!(code, Some(0), "{text}");
    assert!(text.contains("FAIL consumer"), "{text}");
}
