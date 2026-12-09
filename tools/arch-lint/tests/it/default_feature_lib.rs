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
    let output = Command::new(env!("CARGO_BIN_EXE_arch-lint"))
        .args(["default-feature-lib", "--fsl"])
        .arg(root)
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
