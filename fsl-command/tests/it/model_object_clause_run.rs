// SPDX-License-Identifier: AGPL-3.0-or-later
//! Regression for a public run of a clause over a selected model object.

use crate::command_harness::{analyze_file, run_file};
use ix_trace_rs::trace;
use serde_json::json;

const MODEL: &str = include_str!(
    "../fixtures/internal-failure-routes/architecture/model/architecture.semantic-ir.json"
);

#[test]
#[trace("FR-109-AC-1")]
fn public_run_evaluates_a_clause_on_a_model_object() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("model.semantic-ir.json"), MODEL).unwrap();
    std::fs::write(
        directory.path().join("program.fsl"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Arch = \"example/architecture\";\n\
         invariant EveryServiceOwned using v on Arch::Service at current { present(self.owner) }\n",
    )
    .unwrap();
    std::fs::write(
        directory.path().join("snapshot.json"),
        json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "example", "identity": "ix://example/architecture/data/qsl-4857"},
            "model": {"identity": "example/architecture"},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "populations": [
                {
                    "population": "ix://example/architecture/teams",
                    "complete": true,
                    "objects": [{
                        "key": "storefront",
                        "type": "ix://example/architecture/Team",
                        "fields": {"size": {"integer": "6"}}
                    }]
                },
                {
                    "population": "ix://example/architecture/services",
                    "complete": true,
                    "objects": [{
                        "key": "checkout",
                        "type": "ix://example/architecture/Service",
                        "fields": {
                            "tier": {"variant": {"type": "ix://example/architecture/Tier", "case": "Core"}},
                            "owner": {"present": {"reference": {"population": "ix://example/architecture/teams", "key": "storefront"}}},
                            "dependsOn": {"sequence": []},
                            "reads": {"set": []},
                            "handlesPersonalData": {"boolean": false},
                            "minServing": {"integer": "1"},
                            "instances": {"set": []},
                            "up": {"boolean": true}
                        }
                    }]
                }
            ]
        })
        .to_string(),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("request.json"),
        json!({
            "format": "native-run/1",
            "request": {
                "models": [{
                    "format": "semantic-ir/2.0.0",
                    "source": {
                        "file": "model.semantic-ir.json",
                        "authority": "example",
                        "identity": "example:architecture/model",
                        "document": "model",
                        "formal_revision": 1
                    }
                }],
                "program": {"source": {
                    "file": "program.fsl",
                    "authority": "example",
                    "identity": "example:architecture/architecture",
                    "document": "architecture",
                    "formal_revision": 1
                }},
                "clause": {
                    "selection": {"clause": {
                        "name": "EveryServiceOwned",
                        "observation": "current",
                        "self": {"population": "ix://example/architecture/services", "key": "checkout"},
                        "anchor": {"kind": "handler", "name": "validate"}
                    }},
                    "observations": {"current": "snapshot.json"}
                }
            }
        })
        .to_string(),
    )
    .unwrap();

    std::fs::write(
        directory.path().join("compile.json"),
        json!({
            "format": "native-compile/1",
            "request": {
                "models": [{
                    "format": "semantic-ir/2.0.0",
                    "source": {
                        "file": "model.semantic-ir.json",
                        "authority": "example",
                        "identity": "example:architecture/model",
                        "document": "model",
                        "formal_revision": 1
                    }
                }],
                "program": {"source": {
                    "file": "program.fsl",
                    "authority": "example",
                    "identity": "example:architecture/architecture",
                    "document": "architecture",
                    "formal_revision": 1
                }}
            }
        })
        .to_string(),
    )
    .unwrap();
    let compile = crate::command_harness::compile(&directory.path());

    let output = run_file(&directory.path().join("request.json"));
    assert_eq!(
        output.status.code(),
        Some(0),
        "stdout: {}\nstderr: {}\ncompile stderr (source-locus detail): {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
        String::from_utf8_lossy(&compile.stderr)
    );
}

#[test]
#[trace("FR-620-AC-18")]
fn rover_state_graph_queries_have_classified_results() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        include_str!("../fixtures/qsl-4857/rover/model.semantic-ir.json"),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("mode-machine.fsl"),
        include_str!("../fixtures/qsl-4857/rover/mode-machine.fsl"),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("start-driving.json"),
        include_str!("../fixtures/qsl-4857/rover/start-driving.json"),
    )
    .unwrap();
    let mut request = json!({
        "format": "native-analyze/1",
        "request": {
            "models": [{
                "format": "semantic-ir/2.0.0",
                "source": {
                    "file": "model.semantic-ir.json",
                    "authority": "example",
                    "identity": "example:rover/model",
                    "document": "model",
                    "formal_revision": 1
                }
            }],
            "program": {"source": {
                "file": "mode-machine.fsl",
                "authority": "example",
                "identity": "example:rover/mode-machine",
                "document": "modemachine",
                "formal_revision": 1
            }},
            "documents": [{"file": "start-driving.json"}],
            "items": [
                {"claim": "FailsafeReachable"},
                {"claim": "DegradedCanStop"}
            ]
        }
    });
    std::fs::write(directory.path().join("request.json"), request.to_string()).unwrap();

    let output = analyze_file(&directory.path().join("request.json"));
    let value: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(
        output.status.code(),
        Some(0),
        "Rover state-graph results must not be internal failures; stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    for item in value["items"].as_array().expect("analyze items") {
        assert_ne!(
            item["record"]["result"],
            serde_json::Value::Null,
            "item result is present: {item}"
        );
        if item["result"] == "failed" || item["record"]["result"] == "failed" {
            let cause = item
                .get("cause")
                .filter(|cause| !cause.is_null())
                .or_else(|| item["record"].get("cause").filter(|cause| !cause.is_null()));
            assert!(cause.is_some(), "failed item has a cause: {item}");
        }
    }

    request["request"]["items"] = json!([{"claim": "OneRouteToFailsafe"}]);
    std::fs::write(directory.path().join("request.json"), request.to_string()).unwrap();
    let unique_path_output = analyze_file(&directory.path().join("request.json"));
    assert_eq!(
        unique_path_output.status.code(),
        Some(10),
        "Rover's unique-path query must retain its expected violation rather than an internal failure; stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&unique_path_output.stdout),
        String::from_utf8_lossy(&unique_path_output.stderr)
    );
    let unique_path_value: serde_json::Value =
        serde_json::from_slice(&unique_path_output.stdout).unwrap();
    assert_ne!(
        unique_path_value["items"][0]["record"]["result"],
        serde_json::Value::Null,
        "unique-path result is present: {}",
        unique_path_value["items"][0]
    );
}

#[test]
#[trace("FR-056-AC-9")]
fn public_compile_retains_external_object_member_shapes() {
    let mut model: serde_json::Value = serde_json::from_str(MODEL).unwrap();
    let generated_origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity]
        }})
    };
    let field = |owner: &str, name: &str, type_ref: &str| {
        let identity = format!("{owner}/{name}");
        json!({
            "identity": identity,
            "name": name,
            "typeRef": type_ref,
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {
                "lower": 1, "upper": 1, "ordered": false, "unique": true
            },
            "origin": generated_origin(&identity)
        })
    };
    let type_identity = |name: &str| format!("ix://example/architecture/{name}");

    model["constructs"].as_array_mut().unwrap().extend([
        json!({
            "kind": {"module": "example/architecture", "name": "record_value_type"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "record",
                "members": {"identityFields": "optional"},
                "meaning": "filament.meaning.model.record-value-type/v1"
            }
        }),
        json!({
            "kind": {"module": "example/architecture", "name": "tuple_value_type"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "tuple",
                "members": {"positions": "required"},
                "meaning": "filament.meaning.model.tuple-value-type/v1"
            }
        }),
    ]);

    let record_id = type_identity("ExternalRecord");
    let tuple_id = type_identity("ExternalTuple");
    let record_field_id = format!("{record_id}/enabled");
    let tuple_position_id = format!("{tuple_id}/p0");
    model["types"].as_array_mut().unwrap().extend([
        json!({
            "identity": record_id,
            "displayName": "ExternalRecord",
            "kind": {"module": "example/architecture", "name": "record_value_type"},
            "roles": [],
            "origin": generated_origin(&record_id),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "fields": [{
                "identity": record_field_id,
                "name": "enabled",
                "typeRef": "ix://filament/native/Boolean",
                "presence": "required", "nullable": false, "defaultKind": "none",
                "multiplicity": {
                    "lower": 1, "upper": 1, "ordered": false, "unique": true
                },
                "origin": generated_origin(&record_field_id)
            }]
        }),
        json!({
            "identity": tuple_id,
            "displayName": "ExternalTuple",
            "kind": {"module": "example/architecture", "name": "tuple_value_type"},
            "roles": [],
            "origin": generated_origin(&tuple_id),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "positions": [{
                "identity": tuple_position_id,
                "typeRef": "ix://filament/native/Boolean",
                "origin": generated_origin(&tuple_position_id)
            }]
        }),
    ]);
    let service = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/architecture/Service")
        .expect("fixture Service object type");
    service["fields"].as_array_mut().unwrap().push(field(
        "ix://example/architecture/Service",
        "externalRecord",
        &record_id,
    ));
    service["fields"].as_array_mut().unwrap().push(field(
        "ix://example/architecture/Service",
        "externalTuple",
        &tuple_id,
    ));

    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("program.fsl"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Arch = \"example/architecture\";\n\
         invariant EveryServiceOwned using v on Arch::Service at current { present(self.owner) }\n",
    )
    .unwrap();
    std::fs::write(
        directory.path().join("compile.json"),
        json!({
            "format": "native-compile/1",
            "request": {
                "models": [{
                    "format": "semantic-ir/2.0.0",
                    "source": {
                        "file": "model.semantic-ir.json",
                        "authority": "example",
                        "identity": "example:architecture/model",
                        "document": "model",
                        "formal_revision": 1
                    }
                }],
                "program": {"source": {
                    "file": "program.fsl",
                    "authority": "example",
                    "identity": "example:architecture/architecture",
                    "document": "architecture",
                    "formal_revision": 1
                }}
            }
        })
        .to_string(),
    )
    .unwrap();

    let output = crate::command_harness::compile(&directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "public compile must retain record and tuple fields, references to another object, self-reference, and operation parameter/result types; stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}


/// FR-093-AC-80: the package of a unit whose selected `Service` has a
/// many-valued bounded-text member and bounded-integer members, and whose
/// program names neither, emits with every node placed at a region.
#[test]
#[trace("FR-093-AC-80")]
fn public_compile_places_leaves_reached_only_through_selected_member_types() {
    let mut model: serde_json::Value = serde_json::from_str(MODEL).unwrap();
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity,
            "generatorVersion": "1.0.0",
            "inputIdentities": [identity]
        }})
    };
    let label = "ix://example/architecture/Label";
    let constraint = |keyword: &str, operands: serde_json::Value, code: &str| {
        let identity = format!("{label}/constraints/{keyword}");
        json!({
            "identity": identity,
            "keyword": keyword,
            "operands": operands,
            "appliesTo": label,
            "diagnosticCode": code,
            "origin": origin(&identity)
        })
    };
    model["types"].as_array_mut().unwrap().push(json!({
        "identity": label,
        "displayName": "Label",
        "kind": {"module": "example/architecture", "name": "value_type"},
        "roles": [],
        "origin": origin(label),
        "constraints": [
            constraint("minLength", json!({"value": 0}), "text.minLength"),
            constraint("maxLength", json!({"value": 16}), "text.maxLength"),
            constraint("format", json!({"name": "text-profile:nfc"}), "text.format")
        ],
        "extensions": [],
        "unknownPolicy": "reject",
        "scalar": "string"
    }));
    let service = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/architecture/Service")
        .expect("fixture Service object type");
    let tags = "ix://example/architecture/Service/tags";
    service["fields"].as_array_mut().unwrap().push(json!({
        "identity": tags,
        "name": "tags",
        "typeRef": label,
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 0, "upper": 8, "ordered": false, "unique": true},
        "origin": origin(tags)
    }));

    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("program.fsl"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Arch = \"example/architecture\";\n\
         invariant EveryServiceOwned using v on Arch::Service at current { present(self.owner) }\n",
    )
    .unwrap();
    std::fs::write(
        directory.path().join("compile.json"),
        json!({
            "format": "native-compile/1",
            "request": {
                "models": [{
                    "format": "semantic-ir/2.0.0",
                    "source": {
                        "file": "model.semantic-ir.json",
                        "authority": "example",
                        "identity": "example:architecture/model",
                        "document": "model",
                        "formal_revision": 1
                    }
                }],
                "program": {"source": {
                    "file": "program.fsl",
                    "authority": "example",
                    "identity": "example:architecture/architecture",
                    "document": "architecture",
                    "formal_revision": 1
                }}
            }
        })
        .to_string(),
    )
    .unwrap();

    let output = crate::command_harness::compile(&directory.path());
    assert_eq!(
        output.status.code(),
        Some(0),
        "public compile must place the text set and bounded integer leaves; stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}
#[test]
#[trace("FR-287-AC-15")]
fn public_run_error_text_names_an_unlocated_occurrence_and_node() {
    use filament_exact::PathSegment;
    use fsl_foundation::identity_text::{node_text, WireLimits};
    use fsl_replay::spine::{CompileRefusal, EmitRefusal, RunRefusal};
    use fsl_replay_base::test_support::{fixture_key, FixtureContext};

    let node = fixture_key(
        "example/architecture",
        vec![PathSegment::Text("Service".to_owned())],
        0,
    );
    let error = fsl_command::command::RunError::new(
        fsl_replay::Operation::Execute,
        fsl_command::command::RunCause::SpineRun(Box::new(RunRefusal::Compile(Box::new(
            CompileRefusal::Emit(
                EmitRefusal::UnlocatedOccurrence {
                    node: node.clone(),
                    role: filament_contract_model::CheckedOccurrenceRole::Generated,
                    ordinal: 0,
                },
                None,
            ),
        )))),
        fsl_command::Sources::default(),
    );
    assert_eq!(
        error.outcome_document().operation(),
        fsl_replay::Operation::Execute
    );

    let value = error.value().expect("the public run refusal serializes");
    let message = value["message"]
        .as_str()
        .expect("the public refusal carries a message");
    assert!(message.contains("has no source region"), "{message}");
    let context = FixtureContext::new();
    let spelling = node_text(&node, &WireLimits::new(context.bounds(), context.storage()))
        .expect("the test node has a canonical spelling");
    assert!(message.contains(&spelling), "{message}");
}
