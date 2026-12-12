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

fn feature_references(manifest: &Value, root_feature: &str, reference: &str) -> bool {
    let Some(features) = manifest.get("features").and_then(Value::as_table) else {
        return false;
    };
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
            if value == reference {
                return true;
            }
            if features.contains_key(value) {
                pending.push(value.to_owned());
            }
        }
    }
    false
}

fn has_nonoptional_target_dependency(manifest: &Value, dependency: &str) -> bool {
    manifest
        .get("target")
        .and_then(Value::as_table)
        .into_iter()
        .flat_map(|targets| targets.values())
        .filter_map(|target| target.get("dependencies").and_then(Value::as_table))
        .filter_map(|dependencies| dependencies.get(dependency))
        .any(|declaration| {
            declaration
                .as_table()
                .and_then(|table| table.get("optional"))
                .and_then(Value::as_bool)
                != Some(true)
        })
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
    if has_nonoptional_target_dependency(manifest, restriction.dependency) {
        return Err(format!(
            "{} has a nonoptional target-specific declaration",
            restriction.dependency
        ));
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
    let explicit_dependency = format!("dep:{}", restriction.dependency);
    if !feature_references(manifest, restriction.feature, &explicit_dependency) {
        return Err(format!(
            "{} must explicitly use `{explicit_dependency}` to suppress Cargo's implicit dependency feature",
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

fn add_nonoptional_target_dependency(manifest: &mut Value, dependency: &str) {
    let targets = manifest
        .as_table_mut()
        .expect("manifest is a table")
        .entry("target".to_owned())
        .or_insert_with(|| Value::Table(Default::default()))
        .as_table_mut()
        .expect("target is a table");
    let target = targets
        .entry("cfg(unix)".to_owned())
        .or_insert_with(|| Value::Table(Default::default()))
        .as_table_mut()
        .expect("target entry is a table");
    let dependencies = target
        .entry("dependencies".to_owned())
        .or_insert_with(|| Value::Table(Default::default()))
        .as_table_mut()
        .expect("target dependencies is a table");
    dependencies.insert(
        dependency.to_owned(),
        Value::Table(toml::map::Map::from_iter([
            ("version".to_owned(), Value::String("3.27.0".to_owned())),
            ("optional".to_owned(), Value::Boolean(false)),
        ])),
    );
}

fn remove_explicit_dep_reference(manifest: &mut Value, feature: &str, dependency: &str) {
    let values = manifest["features"][feature]
        .as_array_mut()
        .expect("feature is an array");
    let explicit_dependency = format!("dep:{dependency}");
    values.retain(|value| value.as_str() != Some(explicit_dependency.as_str()));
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

#[trace("QSL-4517", "FR-059-AC-15")]
#[test]
fn nonoptional_target_specific_negative_control_is_rejected() {
    let restriction = RESTRICTIONS[2];
    let mut mutated = manifest(restriction.manifest);
    add_nonoptional_target_dependency(&mut mutated, restriction.dependency);
    let error = check_restriction(&mutated, restriction)
        .expect_err("a target-specific nonoptional dependency bypasses feature gating");
    assert!(
        error.contains("nonoptional target-specific declaration"),
        "{error}"
    );
}

#[trace("QSL-4517", "FR-059-AC-15")]
#[test]
fn implicit_dependency_feature_negative_control_is_rejected() {
    let restriction = RESTRICTIONS[0];
    let mut mutated = manifest(restriction.manifest);
    remove_explicit_dep_reference(&mut mutated, restriction.feature, restriction.dependency);
    let error = check_restriction(&mutated, restriction)
        .expect_err("Cargo must not expose the dependency-named implicit feature");
    assert!(
        error.contains("suppress Cargo's implicit dependency feature"),
        "{error}"
    );
}
