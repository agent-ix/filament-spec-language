// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-403-AC-1's FSL-consumer check of the pinned evaluator dependency graph.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use ix_trace_rs::trace;

fn cargo_output(manifest: &Path, args: &[&str]) -> Output {
    let cargo = std::env::var_os("CARGO").expect("Cargo supplies its executable path");
    Command::new(cargo)
        .current_dir(manifest.parent().expect("the manifest has a parent"))
        .arg(args[0])
        .arg("--manifest-path")
        .arg(manifest)
        .args(&args[1..])
        .output()
        .expect("the Cargo metadata/tree command starts")
}

fn output_text(output: Output, command: &str) -> String {
    assert!(
        output.status.success(),
        "{command} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("Cargo emits UTF-8 output")
}

#[test]
#[trace("FR-401-AC-1", "FR-403-AC-1")]
fn the_pinned_evaluator_has_only_leaf_normal_dependencies() {
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let metadata = output_text(
        cargo_output(
            &manifest,
            &["metadata", "--locked", "--format-version", "1"],
        ),
        "cargo metadata",
    );
    let metadata: serde_json::Value =
        serde_json::from_str(&metadata).expect("Cargo metadata is JSON");
    let package = metadata["packages"]
        .as_array()
        .expect("metadata contains packages")
        .iter()
        .find(|package| package["name"] == "filament-eval")
        .expect("the pinned provider package is in the resolved graph");
    let provider_manifest = PathBuf::from(
        package["manifest_path"]
            .as_str()
            .expect("the provider package has a manifest path"),
    );
    assert!(
        package["source"]
            .as_str()
            .is_some_and(|source| source.ends_with("#be061573c726ef3da385549ebf7501fc2f4adc38")),
        "the provider resolves to the revision this FSL branch consumes"
    );

    let allowed: BTreeSet<&str> = [
        "filament-checked",
        "filament-semantic-value",
        "filament-exact",
        "filament-walk",
        "filament-canonical",
        "thiserror",
        "ix-trace-rs",
    ]
    .into_iter()
    .collect();
    let normal_dependencies = package["dependencies"]
        .as_array()
        .expect("provider dependencies are listed")
        .iter()
        .filter(|dependency| dependency["kind"].is_null())
        .collect::<Vec<_>>();
    let normal: BTreeSet<&str> = normal_dependencies
        .iter()
        .map(|dependency| dependency["name"].as_str().expect("dependency has a name"))
        .collect();
    assert!(!normal.is_empty());
    assert!(
        normal.is_subset(&allowed),
        "unexpected normal dependencies: {normal:?}"
    );
    for dependency in normal_dependencies {
        assert!(
            !dependency["uses_default_features"]
                .as_bool()
                .expect("dependency metadata reports default-feature use"),
            "normal dependency {} must disable default features",
            dependency["name"]
        );
    }
    let features = package["features"]
        .as_object()
        .expect("provider feature declarations are listed");
    assert!(
        features.is_empty()
            || (features.keys().all(|feature| feature == "default")
                && features
                    .get("default")
                    .is_some_and(|values| values.as_array().is_some_and(Vec::is_empty))),
        "the provider must declare no evaluator-changing feature: {features:?}"
    );

    let tree = output_text(
        cargo_output(
            &provider_manifest,
            &[
                "tree",
                "--locked",
                "--package",
                "filament-eval",
                "--edges",
                "normal,features",
                "--invert",
                "filament-checked",
            ],
        ),
        "cargo tree",
    );
    assert!(
        tree.contains("filament-checked"),
        "the tree includes its checked dependency"
    );
    assert!(
        !tree.contains("feature \"construct\""),
        "the normal consumer graph must not enable the construct feature:\n{tree}"
    );
}
