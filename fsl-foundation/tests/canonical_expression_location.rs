// SPDX-License-Identifier: AGPL-3.0-or-later

//! FR-273-AC-51 compile-resolution assertion for the shared evaluation interface.
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use ix_trace_rs::trace;
use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
#[trace("TC-748", "FR-273-AC-51")]
fn evaluation_location_interface_resolves_from_semantic_value_owner() {
    fn resolved_types(_: Option<ExpressionLocation>, _: Option<ExpressionOwner>) {}

    resolved_types(None, None);

    let dependency_dirs = dependency_dirs();
    let semantic_value_rlib = semantic_value_rlib(&dependency_dirs);
    let temp_dir = std::env::temp_dir().join(format!("fsl-fr273-ac51-{}", std::process::id()));
    std::fs::create_dir_all(&temp_dir).expect("temporary compile-fail directory");

    for old_type in ["Location", "Origin"] {
        let source = temp_dir.join(format!("missing_{old_type}.rs"));
        std::fs::write(
            &source,
            format!("use filament_semantic_value::location::{old_type};\npub fn unresolved(_: {old_type}) {{}}\n"),
        )
        .expect("compile-fail source");
        let output = Command::new("rustc")
            .arg("--edition=2021")
            .arg("--crate-type=lib")
            .arg("--crate-name")
            .arg(format!("missing_{old_type}"))
            .arg(&source)
            .arg("--extern")
            .arg(format!(
                "filament_semantic_value={}",
                semantic_value_rlib.display()
            ))
            .args(
                dependency_dirs
                    .iter()
                    .flat_map(|dir| ["-L".to_owned(), format!("dependency={}", dir.display())]),
            )
            .arg("--out-dir")
            .arg(&temp_dir)
            .output()
            .expect("rustc compile-fail invocation");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success(),
            "old type path {old_type} resolved"
        );
        assert!(
            stderr.contains("E0432") && stderr.contains(old_type),
            "expected unresolved import of {old_type}, got: {stderr}",
        );
    }

    std::fs::remove_dir_all(temp_dir).expect("remove temporary compile-fail directory");
}

/// Every directory of the profile this test was built under that holds
/// compiled dependencies: `deps/`, and each `build/<package>/<hash>/out/` of
/// Cargo's per-unit build-directory layout.
fn dependency_dirs() -> Vec<PathBuf> {
    let exe = std::env::current_exe().expect("test executable path");
    let profile = exe
        .ancestors()
        .find(|dir| dir.join("build").is_dir() || dir.join("deps").is_dir())
        .expect("the test executable lies under a Cargo profile directory")
        .to_owned();
    let mut dirs = Vec::new();
    let deps = profile.join("deps");
    if deps.is_dir() {
        dirs.push(deps);
    }
    for package in read_dirs(&profile.join("build")) {
        for unit in read_dirs(&package) {
            let out = unit.join("out");
            if out.is_dir() {
                dirs.push(out);
            }
        }
    }
    dirs
}

fn read_dirs(dir: &Path) -> Vec<PathBuf> {
    std::fs::read_dir(dir)
        .map(|entries| {
            entries
                .filter_map(Result::ok)
                .map(|entry| entry.path())
                .filter(|path| path.is_dir())
                .collect()
        })
        .unwrap_or_default()
}

/// The most recently built `filament-semantic-value` rlib among `dirs`.
fn semantic_value_rlib(dirs: &[PathBuf]) -> PathBuf {
    dirs.iter()
        .flat_map(|dir| std::fs::read_dir(dir).into_iter().flatten())
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| {
                    name.starts_with("libfilament_semantic_value-") && name.ends_with(".rlib")
                })
        })
        .max_by_key(|path| {
            std::fs::metadata(path)
                .and_then(|meta| meta.modified())
                .ok()
        })
        .expect("compiled filament-semantic-value rlib")
}
