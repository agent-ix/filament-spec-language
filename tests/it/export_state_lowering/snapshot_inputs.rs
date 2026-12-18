// SPDX-License-Identifier: AGPL-3.0-or-later
//! Initial snapshot values retain the model type and population of enum and
//! object-reference fields.

use super::*;

fn run_initial(models: Models<'_>, unit: &str, snapshot: &Value, profile: &str) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let mut entries = Vec::new();
    for (file, identity, bytes) in models {
        std::fs::write(directory.path().join(file), bytes).unwrap();
        entries.push(json!({"format": "semantic-ir/2.0.0", "source": source(file, identity)}));
    }
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    std::fs::write(directory.path().join("initial.json"), snapshot.to_string()).unwrap();
    let request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": entries,
        "program": {"source": source("unit.native", "test:lowering:snapshot")},
        "export": {"profile": profile, "obligations": ["Low"],
            "minimum_fidelity": "any", "initial": "initial.json"}
    }});
    let path = directory.path().join("request.json");
    std::fs::write(&path, request.to_string()).unwrap();
    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .expect("an initial-snapshot export result");
    (
        result.exit_code,
        serde_json::from_str(&result.value.to_string()).unwrap(),
    )
}

fn assert_snapshot_refusal(value: &Value) {
    assert_eq!(value["export"]["status"], "refused", "{value}");
    let refusal = refusal_of(value);
    assert_eq!(refusal["construct"], "state/snapshot", "{value}");
}

fn enum_snapshot(variant: Value) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "example/counter-spec/start"},
        "observation": "current",
        "model": {"identity": "example/counter-spec"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://example/counter-spec/counters", "complete": true,
            "objects": [{"key": "c", "type": "ix://example/counter-spec/Counter",
                "fields": {"id": {"integer": "0"}, "value": {"integer": "0"}, "tier": variant}}]}]
    })
}

#[test]
#[trace("FSpec-FR-812-AC-7")]
fn an_initial_snapshot_lowers_typed_enum_values_in_both_targets() {
    let unit = format!(
        "{}model Spec = \"example/counter-spec\";\n\
        invariant Low using m on Spec::Counter at current {{ self.value <= 2 }}\n",
        HEADER
    );
    let snapshot = enum_snapshot(json!({"variant": {
        "type": "ix://example/counter-spec/Tier", "case": "Gold"
    }}));
    for profile in ["filament.output.tla2/v1", "filament.output.lean4/v1"] {
        let (exit, value) = run_initial(&enum_spec_models(), &unit, &snapshot, profile);
        assert_eq!(exit, 0, "{profile}: {value}");
        assert_eq!(value["export"]["status"], "assembled", "{value}");
        let target = text(&value);
        assert!(target.contains("Gold"), "{target}");
    }
}

#[test]
#[trace("FSpec-FR-812-AC-7")]
fn an_initial_snapshot_refuses_mistyped_enum_values_in_both_targets() {
    let unit = format!(
        "{}model Spec = \"example/counter-spec\";\n\
        model Other = \"example/other-spec\";\n\
        invariant Low using m on Spec::Counter at current {{ self.value <= 2 }}\n",
        HEADER
    );
    let wrong_identity_same_case = json!({"variant": {
        "type": "ix://example/other-spec/Tier", "case": "Gold"
    }});
    let undeclared_case = json!({"variant": {
        "type": "ix://example/counter-spec/Tier", "case": "Platinum"
    }});
    let missing_type = json!({"variant": {"case": "Gold"}});
    for bad_value in [wrong_identity_same_case, undeclared_case, missing_type] {
        for profile in ["filament.output.tla2/v1", "filament.output.lean4/v1"] {
            let (exit, value) = run_initial(
                &enum_collision_models(),
                &unit,
                &enum_snapshot(bad_value.clone()),
                profile,
            );
            assert_eq!(exit, 21, "{profile}: {value}");
            assert_snapshot_refusal(&value);
        }
    }
}

fn reference_snapshot(reference: Value) -> Value {
    let directory = tempfile::tempdir().unwrap();
    crate::support::config_version_spine::spine::write(
        directory.path(),
        crate::support::config_version_spine::Case::Healthy,
    )
    .unwrap();
    let mut snapshot: Value = serde_json::from_slice(
        &std::fs::read(directory.path().join("spine-snapshot.json")).unwrap(),
    )
    .unwrap();
    let child = snapshot["populations"][0]["objects"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|object| object["key"] == "child")
        .expect("the healthy spine has a child object");
    child["fields"]["parent"] = reference;
    snapshot
}

fn run_spine_initial(snapshot: &Value, profile: &str) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    crate::support::config_version_spine::spine::write(
        directory.path(),
        crate::support::config_version_spine::Case::Healthy,
    )
    .unwrap();
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model Config = \"example/config-version\";\n\
        invariant Low using v on Config::ConfigVersion at current { self.versionNumber >= 0 }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    std::fs::write(directory.path().join("initial.json"), snapshot.to_string()).unwrap();
    let request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": source(
            "spine-model.semantic-ir.json", "test:w53:spine"
        )}],
        "program": {"source": source("unit.native", "test:lowering:spine-snapshot")},
        "export": {"profile": profile, "obligations": ["Low"],
            "minimum_fidelity": "any", "initial": "initial.json"}
    }});
    let path = directory.path().join("request.json");
    std::fs::write(&path, request.to_string()).unwrap();
    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .expect("a ConfigVersion initial-snapshot export result");
    (
        result.exit_code,
        serde_json::from_str(&result.value.to_string()).unwrap(),
    )
}

#[test]
#[trace("FSpec-FR-812-AC-7")]
fn an_initial_snapshot_lowers_self_references_in_both_targets() {
    let snapshot = reference_snapshot(json!({"present": {"reference": {
        "population": "ix://example/config-version/config_history", "key": "root"
    }}}));
    for profile in ["filament.output.tla2/v1", "filament.output.lean4/v1"] {
        let (exit, value) = run_spine_initial(&snapshot, profile);
        assert_eq!(exit, 0, "{profile}: {value}");
        assert_eq!(value["export"]["status"], "assembled", "{value}");
    }
}

#[test]
#[trace("FSpec-FR-812-AC-7")]
fn an_initial_snapshot_refuses_invalid_self_references_in_both_targets() {
    let wrong_population_same_key = json!({"present": {"reference": {
        "population": "ix://example/config-version/other", "key": "root"
    }}});
    let unknown_key = json!({"present": {"reference": {
        "population": "ix://example/config-version/config_history", "key": "missing"
    }}});
    let missing_population = json!({"present": {"reference": {"key": "root"}}});
    for bad_value in [wrong_population_same_key, unknown_key, missing_population] {
        let snapshot = reference_snapshot(bad_value);
        for profile in ["filament.output.tla2/v1", "filament.output.lean4/v1"] {
            let (exit, value) = run_spine_initial(&snapshot, profile);
            assert_eq!(exit, 21, "{profile}: {value}");
            assert_snapshot_refusal(&value);
        }
    }
}
