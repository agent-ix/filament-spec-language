// SPDX-License-Identifier: AGPL-3.0-or-later
//! Keep policy exceptions for optional dependencies confined to their features.

use std::{fs, path::PathBuf};

use ix_trace_rs::trace;
use toml::Value;

#[derive(Clone, Copy)]
struct FeatureRestriction {
    manifest: &'static str,
    dependency: &'static str,
    feature: &'static str,
}

const RESTRICTIONS: [FeatureRestriction; 3] = [
    FeatureRestriction {
        manifest: "fsl-bench/Cargo.toml",
        dependency: "fsl-engine-explicit",
        feature: "engine-probe",
    },
    FeatureRestriction {
        manifest: "fsl-package-read/Cargo.toml",
        dependency: "filament-specification",
        feature: "test-support",
    },
    FeatureRestriction {
        manifest: "fsl-package-read/Cargo.toml",
        dependency: "tempfile",
        feature: "test-support",
    },
];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn manifest(path: &str) -> Value {
    let source = fs::read_to_string(workspace_root().join(path))
        .unwrap_or_else(|error| panic!("read {path}: {error}"));
    toml::from_str(&source).unwrap_or_else(|error| panic!("parse {path}: {error}"))
}

fn dependency_is_activated(manifest: &Value, root_feature: &str, dependency: &str) -> bool {
    let Some(features) = manifest.get("features").and_then(Value::as_table) else {
        return false;
    };
    let explicit_dep_reference = format!("dep:{dependency}");
    let implicit_feature_suppressed = features.values().any(|value| {
        value
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(Value::as_str)
            .any(|feature| feature == explicit_dep_reference)
    });

    let mut pending = vec![root_feature.to_owned()];
    let mut visited = std::collections::BTreeSet::new();
    while let Some(feature) = pending.pop() {
        if !visited.insert(feature.clone()) {
            continue;
        }
        let Some(values) = features.get(&feature).and_then(Value::as_array) else {
            continue;
        };
        for value in values.iter().filter_map(Value::as_str) {
            if value == explicit_dep_reference {
                return true;
            }
            if let Some((target, _)) = value.split_once('/') {
                if target.strip_suffix('?').unwrap_or(target) == dependency
                    && !target.ends_with('?')
                {
                    return true;
                }
                continue;
            }
            if features.contains_key(value) {
                pending.push(value.to_owned());
            } else if value == dependency && !implicit_feature_suppressed {
                return true;
            }
        }
    }
    false
}

fn check_restriction(manifest: &Value, restriction: FeatureRestriction) -> Result<(), String> {
    let dependency = manifest
        .get("dependencies")
        .and_then(|dependencies| dependencies.get(restriction.dependency))
        .and_then(Value::as_table)
        .ok_or_else(|| format!("{} is not a dependency table entry", restriction.dependency))?;
    if dependency.get("optional").and_then(Value::as_bool) != Some(true) {
        return Err(format!("{} must remain optional", restriction.dependency));
    }

    let features = manifest
        .get("features")
        .and_then(Value::as_table)
        .ok_or_else(|| "manifest has no feature table".to_owned())?;
    if restriction.feature == "default" || !features.contains_key(restriction.feature) {
        return Err(format!(
            "{} must be a declared non-default feature",
            restriction.feature
        ));
    }
    if !dependency_is_activated(manifest, restriction.feature, restriction.dependency) {
        return Err(format!(
            "{} does not activate {}",
            restriction.feature, restriction.dependency
        ));
    }
    for feature in features
        .keys()
        .filter(|feature| feature.as_str() != restriction.feature)
    {
        if dependency_is_activated(manifest, feature, restriction.dependency) {
            return Err(format!(
                "feature {feature} activates {} outside {}",
                restriction.dependency, restriction.feature
            ));
        }
    }
    Ok(())
}

fn enable_default_feature(manifest: &mut Value, feature: &str) {
    let features = manifest
        .get_mut("features")
        .and_then(Value::as_table_mut)
        .expect("manifest has a feature table");
    let defaults = features
        .entry("default".to_owned())
        .or_insert_with(|| Value::Array(Vec::new()))
        .as_array_mut()
        .expect("default is a feature list");
    defaults.push(Value::String(feature.to_owned()));
}

#[trace("QSL-4517", "FR-059-AC-15")]
#[test]
fn optional_policy_edges_are_confined_to_their_non_default_features() {
    for restriction in RESTRICTIONS {
        let parsed = manifest(restriction.manifest);
        check_restriction(&parsed, restriction)
            .unwrap_or_else(|error| panic!("{}: {error}", restriction.manifest));
    }
}

#[trace("QSL-4517", "FR-059-AC-15")]
#[test]
fn default_feature_negative_controls_reject_restricted_edges() {
    for restriction in RESTRICTIONS {
        let mut mutated = manifest(restriction.manifest);
        enable_default_feature(&mut mutated, restriction.feature);
        let error = check_restriction(&mutated, restriction)
            .expect_err("default must not activate a feature-restricted dependency");
        assert!(
            error.contains("feature default activates"),
            "{}: unexpected negative-control failure: {error}",
            restriction.manifest
        );
    }
}
