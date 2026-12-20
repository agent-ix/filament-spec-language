// SPDX-License-Identifier: AGPL-3.0-or-later
//! Writer/read boundary checks restored after the package reader extraction.

use filament_contract_model::{
    CheckedArtifactRef, CheckedExtensionDefinition, CheckedPackageEvidence,
    CheckedPackageRefusalCause,
};
use fsl_foundation::node_wire::node_key_from_json;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

use crate::read::{Read, V2ReadRefusal};
use crate::V2ReadLimits;

const TIMED_MODEL_NODES: &str = "fixtures/positive-timed-model-nodes.json";
const TICK_TIMED_MODEL_NODES: &str = "fixtures/positive-tick-timed-model-nodes.json";

#[test]
#[trace("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
fn guard_families_typed_writer_round_trips_nested_and_predicate_only_scopes() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_package_read::internal::test_support::reader_fixtures::{
        admitted_fixture_bytes, apply_json_patch,
    };
    let (_fspec, directory) = fspec_v2_fixtures();
    let mut base = read_fixture(&directory.join("positive-guard-families.json"));
    let population_carrier = serde_json::from_str(include_str!(
        "../../../tests/fixtures/guard-families-base-bound-carrier-patch.json"
    ))
    .unwrap();
    apply_json_patch(&mut base, &population_carrier).unwrap();
    let vectors = read_fixture(
        &directory
            .parent()
            .unwrap()
            .join("guard-family-vectors.json"),
    );
    let mut qualified = 0;
    let mut child_zero_keys = std::collections::BTreeSet::new();
    for case in vectors["reader_cases"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|case| case["expected"] == "admitted" && case["subject"] != "each")
    {
        let mut raw = base.clone();
        apply_json_patch(&mut raw, &case["patch"]).unwrap();
        let admitted = admitted_fixture_bytes(
            "fixtures/positive-guard-families.json",
            &serde_json::to_vec(&raw).unwrap(),
        )
        .unwrap();
        let models = crate::read::TimedModelNodes::from_admitted(&admitted, &bounds, &storage).unwrap();
        let written =
            crate::emit::emit_timed_models(&admitted, &models, crate::EmitLimits::fixture())
                .unwrap();
        let reread = admitted_fixture_bytes(
            "fixtures/positive-guard-families.json",
            written.package().bytes(),
        )
        .unwrap();
        assert_timed_reference_correspondence(&admitted, &reread);
        if matches!(
            case["id"].as_str(),
            Some("GF-R18" | "GF-R19" | "GF-R20" | "GF-R21")
        ) {
            let key = crate::wire_id::WireGraph::new(
                reread
                    .resolved_graph()
                    .nodes
                    .iter()
                    .map(|node| &node.node_id),
             &bounds, &storage)
            .unwrap()
            .key(&reread.resolved_graph().nodes[94].node_id, &bounds, &storage)
            .unwrap();
            assert!(
                child_zero_keys.insert(key),
                "each family's nested child-zero quantifier changes the complete key"
            );
        }
        qualified += 1;
    }
    assert_eq!(qualified, 9);
    assert_eq!(child_zero_keys.len(), 4);
}

#[test]
#[trace("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
fn guard_families_typed_writer_retains_domains_alternatives_and_legacy_bytes() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_package_read::internal::test_support::reader_fixtures::{
        admitted_fixture_bytes, admitted_guard_family_witness,
    };
    let original = admitted_guard_family_witness().unwrap();
    let models = crate::read::TimedModelNodes::from_admitted(&original, &bounds, &storage).unwrap();
    let written =
        crate::emit::emit_timed_models(&original, &models, crate::EmitLimits::fixture()).unwrap();
    let reread = admitted_fixture_bytes(
        "fixtures/positive-guard-families.json",
        written.package().bytes(),
    )
    .unwrap();
    let written_wire: Value = serde_json::from_slice(written.package().bytes()).unwrap();
    assert_timed_reference_correspondence(&original, &reread);
    let before: Vec<_> = original
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| node.node_tag.as_ref() == "timed_model")
        .collect();
    let guard = models
        .iter()
        .flat_map(|model| &model.guards)
        .find(|guard| !guard.parts[0].families.is_empty())
        .unwrap();
    assert_eq!(
        guard.parts[0].families[0].parts.len(),
        2,
        "both alternatives of [3ms,9ms] survive"
    );
    let mut legacy = 0;
    for guard in models
        .iter()
        .flat_map(|model| &model.guards)
        .filter(|guard| guard.parts[0].families.is_empty())
    {
        let source = before
            .iter()
            .find(|node| node.node_id == guard.metadata.node_id)
            .unwrap();
        let source_index = original
            .resolved_graph()
            .nodes
            .iter()
            .position(|node| node.node_id == guard.metadata.node_id)
            .unwrap();
        let output_index = source_index;
        let mut old_layout = serde_json::to_value(&source.node_id).unwrap();
        match source_index {
            47 => old_layout["path"]
                .as_array_mut()
                .unwrap()
                .insert(9, json!("predicate")),
            86 => (),
            _ => panic!("unnamed legacy guard layout {source_index}"),
        }
        assert_eq!(
            serde_json::to_value(&reread.resolved_graph().nodes[output_index].node_id).unwrap(),
            old_layout,
            "the existing flat writer's explicit legacy key layout"
        );
        let mut expected = (*source).clone();
        expected.map_node_ids(|id| {
            original
                .resolved_graph()
                .nodes
                .iter()
                .position(|node| node.node_id == *id)
                .map(|index| reread.resolved_graph().nodes[index].node_id.clone())
        });
        let mut expected_wire = written_wire.clone();
        fsl_package_base::wire_id::resolve_operand_slots(
            &mut expected_wire,
            &filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX),
            Default::default(),
            &filament_exact::Cancel::new(),
        ).unwrap();
        expected_wire["semantic_graph"]["nodes"][output_index]["body"] =
            serde_json::to_value(&expected.body).unwrap();
        expected_wire["semantic_graph"]["nodes"][output_index]["node_id"] = old_layout;
        fsl_package_base::wire_id::write_operand_rows(&mut expected_wire);
        for field in ["body", "node_id"] {
            assert_eq!(
                serde_json::to_vec(&expected_wire["semantic_graph"]["nodes"][output_index][field])
                    .unwrap(),
                serde_json::to_vec(&written_wire["semantic_graph"]["nodes"][output_index][field])
                    .unwrap(),
                "legacy wire {field} bytes unchanged"
            );
        }
        assert_eq!(
            expected_wire["semantic_graph"]["operand_rows"][output_index],
            written_wire["semantic_graph"]["operand_rows"][output_index]
        );
        legacy += 1;
    }
    assert_eq!(legacy, 2, "both published legacy guard rows were compared");
}

fn assert_timed_reference_correspondence(
    before: &filament_contract_model::CheckedPackageV2,
    after: &filament_contract_model::CheckedPackageV2,
) {
    let (bounds, storage) = crate::emit::tests::execution();
    let original = &before.resolved_graph().nodes;
    let written = &after.resolved_graph().nodes;
    assert_eq!(original.len(), written.len());
    let renames: std::collections::BTreeMap<_, _> = original
        .iter()
        .zip(written)
        .map(|(old, new)| (old.node_id.clone(), new.node_id.clone()))
        .collect();
    let keys = crate::wire_id::WireGraph::new(written.iter().map(|node| &node.node_id), &bounds, &storage).unwrap();
    for (index, (old, new)) in original.iter().zip(written).enumerate() {
        if old.semantic_form.as_ref() == "clock_guard"
            && old.node_id.path.iter().any(|segment| matches!(segment,
                filament_contract_model::CheckedNodePathSegment::Name(name) if name.as_ref() == "families"))
        {
            // The publisher's complete key is the independent oracle. Only
            // operand references may follow the writer's node rekeying.
            let mut expected_key = old.node_id.clone();
            for segment in &mut expected_key.path {
                if let filament_contract_model::CheckedNodePathSegment::Node(operand) = segment {
                    *operand = std::sync::Arc::new(renames.get(operand.as_ref()).unwrap().clone());
                }
            }
            assert_eq!(expected_key, new.node_id, "complete authored scoped key at node {index}");
        }
        assert_eq!(
            (&old.node_tag, &old.semantic_form),
            (&new.node_tag, &new.semantic_form)
        );
        let mut expected = old.clone();
        expected.map_node_ids(|id| renames.get(id).cloned());
        expected
            .dependencies
            .sort_by_key(|id| keys.key(id, &bounds, &storage).unwrap());
        let mut expected_meta = serde_json::to_value(&expected).unwrap();
        let mut actual_meta = serde_json::to_value(new).unwrap();
        expected_meta.as_object_mut().unwrap().remove("body");
        actual_meta.as_object_mut().unwrap().remove("body");
        assert_eq!(
            expected_meta, actual_meta,
            "complete metadata correspondence at node {index}"
        );
        assert_literal_and_reference_layout(
            &serde_json::to_value(&expected.body).unwrap(),
            &serde_json::to_value(&new.body).unwrap(),
            index,
        );
    }
}

fn assert_literal_and_reference_layout(expected: &Value, actual: &Value, node: usize) {
    let mut pending = vec![(String::new(), expected, actual)];
    while let Some((path, left, right)) = pending.pop() {
        match (left, right) {
            (Value::Object(left), Value::Object(right)) => {
                assert!(
                    left.keys().eq(right.keys()),
                    "node {node}{path}: complete member set"
                );
                let numeric = left.get("term").and_then(Value::as_str) == Some("literal")
                    && matches!(
                        left.get("value_kind").and_then(Value::as_str),
                        Some("integer" | "rational" | "quantity")
                    );
                if numeric {
                    let text = |value: &Value| {
                        value
                            .as_str()
                            .map(str::to_owned)
                            .unwrap_or_else(|| value.to_string())
                    };
                    let left_number = text(&left["value"]);
                    let right_number = text(&right["value"]);
                    let exact = |text: &str| {
                        let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
                        let (bounds, storage) = crate::emit::tests::execution();
                        let parse = |digits: &str| {
                            filament_exact::Integer::parse_canonical(digits, &bounds, &storage)
                                .expect("canonical integer digits")
                        };
                        filament_exact::Rational::from_parts(
                            &parse(numerator),
                            &parse(denominator),
                            &bounds,
                            &storage,
                        )
                        .expect("a nonzero denominator")
                    };
                    assert_eq!(
                        exact(&left_number),
                        exact(&right_number),
                        "node {node}{path}: exact numeric meaning"
                    );
                }
                for (name, value) in left {
                    if !(numeric && name == "value") {
                        pending.push((format!("{path}/{name}"), value, &right[name]));
                    }
                }
            }
            (Value::Array(left), Value::Array(right)) => {
                assert_eq!(
                    left.len(),
                    right.len(),
                    "node {node}{path}: ordered members"
                );
                pending.extend(
                    left.iter()
                        .zip(right)
                        .enumerate()
                        .map(|(index, (left, right))| (format!("{path}/{index}"), left, right)),
                );
            }
            _ => assert_eq!(left, right, "node {node}{path}: exact field/reference"),
        }
    }
}

fn fspec_v2_fixtures() -> (tempfile::TempDir, PathBuf) {
    let fspec = crate::test_support::fspec_directory();
    let directory = fspec.path().join("proposals/checked-package-v2/fixtures");
    (fspec, directory)
}

fn read_fixture(path: &Path) -> Value {
    let bytes =
        std::fs::read(path).unwrap_or_else(|error| panic!("reading {}: {error}", path.display()));
    serde_json::from_slice(&bytes)
        .unwrap_or_else(|error| panic!("parsing {}: {error}", path.display()))
}

fn resolved_fixture(value: &Value) -> Value {
    let mut resolved = value.clone();
    fsl_package_base::wire_id::resolve_operand_slots(
            &mut resolved,
            &filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX),
            Default::default(),
            &filament_exact::Cancel::new(),
        )
        .expect("valid fixture operand rows resolve in their holders");
    resolved
}

fn read_fixture_wire(fixture: &str, envelope: &Value) -> (String, Read) {
    let (fspec, _) = fspec_v2_fixtures();
    let proposals = fspec.path().join("proposals/checked-package-v2");
    let mut evidence = CheckedPackageEvidence::new();
    if let Some(features) = envelope["lock"]["required_features"].as_array() {
        for feature in features.iter().filter_map(Value::as_str) {
            evidence.support_feature(feature);
        }
    }

    // Supply the exact published extension definitions selected by this fixture.
    #[derive(serde::Deserialize)]
    struct PublishedDefinition {
        reference: CheckedArtifactRef,
        definition: CheckedExtensionDefinition,
    }
    #[derive(serde::Deserialize)]
    struct Definitions {
        definitions: Vec<PublishedDefinition>,
    }
    let definition_path = proposals.join("extension-definitions.json");
    if let Ok(bytes) = std::fs::read(&definition_path) {
        let published: Definitions =
            serde_json::from_slice(&bytes).expect("published extension definitions parse");
        if let Some(selections) = envelope["lock"]["definition_selections"].as_array() {
            for row in published.definitions {
                let selected = selections.iter().any(|selection| {
                    selection["authority"].as_str() == Some(&*row.reference.authority)
                        && selection["identity"].as_str() == Some(&*row.reference.identity)
                });
                if selected {
                    evidence
                        .insert_extension_definition(row.reference, row.definition)
                        .expect("selected extension definition is unique");
                }
            }
        }
    }

    // Supply the selected domain document only when the fixture owns a model root.
    let pairing_path = proposals.join("selected-documents.json");
    if let Ok(bytes) = std::fs::read(pairing_path) {
        let pairing: Value = serde_json::from_slice(&bytes).expect("selected document map parses");
        if let Some(document) = pairing["selected_documents"][fixture].as_str() {
            let document_path = proposals.join(document);
            let document_bytes = std::fs::read(&document_path)
                .unwrap_or_else(|error| panic!("reading {}: {error}", document_path.display()));
            let parsed: Value =
                serde_json::from_slice(&document_bytes).expect("selected domain document parses");
            let identity = parsed["package"]["identity"]
                .as_str()
                .expect("selected document identity");
            let selected = envelope["semantic_graph"]["nodes"]
                .as_array()
                .is_some_and(|nodes| {
                    nodes.iter().any(|node| {
                        node["semantic_form"] == "model_root"
                            && node["owner"]["identity"] == identity
                    })
                });
            if selected {
                evidence
                    .insert_domain_package_document(identity, document_bytes)
                    .expect("unique selected domain document");
            }
        }
    }

    let name = envelope["name"]
        .as_str()
        .expect("fixture package name")
        .to_owned();
    let mut wire = envelope.clone();
    fsl_package_base::wire_id::write_operand_rows(&mut wire);
    let bytes = serde_json::to_vec(&wire).expect("fixture wire serializes");
    let outcome = crate::read::read_v2(
        &bytes,
        LibraryName::new(&name).expect("fixture library name"),
        V2ReadLimits::fixture(),
        &evidence,
    );
    (name, outcome)
}

/// FSpec-FR-415-AC-17 / FSpec-FR-322-AC-122: the typed timed-model writer
/// re-emits all eight structural forms and the resulting package is admitted by I2.
#[trace("FSpec-TC-367", "FSpec-FR-415-AC-17", "FSpec-FR-322-AC-122")]
#[test]
fn conformance_typed_timed_model_writer_emits_an_admitted_package() {
    let (_fspec, directory) = fspec_v2_fixtures();
    let original = read_fixture(&directory.join("positive-timed-model-nodes.json"));
    let (_, read_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &original);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = read_outcome
    else {
        panic!("timed fixture must pass the real IR reader: {read_outcome:?}");
    };
    assert_eq!(
        timed_models.len(),
        1,
        "one typed timed model is reconstructed"
    );

    let emission =
        crate::emit::emit_timed_models(&admitted, &timed_models, crate::EmitLimits::fixture())
            .expect("FSL writes the checked timed model into a complete package");
    let emitted_package: Value =
        serde_json::from_slice(emission.package().bytes()).expect("writer emits a v2 package");
    let emitted_nodes = emitted_package["semantic_graph"]["nodes"]
        .as_array()
        .expect("writer emits semantic graph nodes")
        .iter()
        .filter(|node| node["node_tag"] == "timed_model")
        .collect::<Vec<_>>();
    assert_eq!(emitted_nodes.len(), 9);
    assert_eq!(
        emitted_nodes
            .iter()
            .map(|node| node["semantic_form"].as_str().expect("timed node form"))
            .collect::<Vec<_>>(),
        [
            "time_source",
            "clock_place",
            "clock_reset",
            "clock_guard",
            "time_invariant",
            "urgency",
            "urgency",
            "clock_constraint",
            "timed_model",
        ]
    );
    assert_eq!(emission.package().name(), emitted_package["name"]);
    assert_eq!(
        emitted_package["temporal_bindings"], original["temporal_bindings"],
        "rewriting timed model nodes preserves the admitted temporal selections"
    );
    let (_, writer_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &emitted_package);
    assert!(
        matches!(writer_outcome, Read::Verified { .. }),
        "FSL typed timed-model writer output is admitted as a complete package: {writer_outcome:?}"
    );
}

/// FR-415-AC-17: changes to each typed time-source, clock-place and
/// constraint input change the relevant node key and survive I2 read-back.
/// Part of FR-230-AC-30 (TC-685 step 26) at the writer: changing only the
/// source unit, a tick period, a clock place's path, a constraint's bound or
/// comparator, or a reset's value changes the emitted typed nodes and
/// survives read-back. Not covered: the S3-to-S4 emission of a checked
/// model's clocks, guards, invariants and urgency, which S4 does not write
/// yet (`TimedModelNotEmitted`), and occurrence reordering.
#[trace("FSpec-TC-367", "FSpec-FR-415-AC-17")]
#[trace("TC-685")]
#[test]
fn changed_timed_inputs_rekey_and_read_back_the_mutated_model() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (_fspec, directory) = fspec_v2_fixtures();
    let mut base_wire = resolved_fixture(&read_fixture(
        &directory.join("positive-timed-model-nodes.json"),
    ));

    // Add a second unit with the same time dimension so the unit mutation is
    // a valid selected-time-unit change, not a deliberately ill-typed edge.
    let alternate_unit = {
        let nodes = base_wire["semantic_graph"]["nodes"].as_array_mut().unwrap();
        let unit_index = nodes
            .iter()
            .position(|node| node["semantic_form"] == "unit")
            .expect("time unit");
        let original = nodes[unit_index].clone();
        let mut alternate = original.clone();
        let original_id = original["node_id"].clone();
        alternate["declaration"]["qualified_name"][1] = json!("ms");
        alternate["node_id"]["path"][1] = json!("ms");
        alternate["body"]["target_unit_node_id"] = original_id.clone();
        alternate["body"]["scale"] = json!({
            "numerator": "1",
            "denominator": "1000"
        });
        alternate["dependencies"] =
            json!([original["dependencies"][0].clone(), original_id.clone()]);
        alternate["dependencies"]
            .as_array_mut()
            .unwrap()
            .sort_by_key(|value| node_key_from_json(value, &bounds, &storage).expect("dependency identity"));
        alternate["occurrences"][0]["ordinal"] = json!(1);
        let alternate_id = alternate["node_id"].clone();
        nodes.push(alternate);
        let map = base_wire["source_map"].as_array_mut().unwrap();
        let mut alternate_map = map
            .iter()
            .find(|entry| entry["node_id"] == original_id)
            .expect("unit source-map entry")
            .clone();
        alternate_map["node_id"] = alternate_id.clone();
        alternate_map["ordinal"] = json!(1);
        map.push(alternate_map);
        alternate_id
    };
    let (_, base_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &base_wire);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = base_outcome
    else {
        panic!("fixture with another same-dimension time unit admits: {base_outcome:?}");
    };
    let [original] = timed_models.as_slice() else {
        panic!("one timed model reconstructs");
    };

    let mut cases = Vec::new();
    let mut changed_unit = original.clone();
    changed_unit.source.unit = serde_json::from_value(alternate_unit.clone()).unwrap();
    for reset in &mut changed_unit.resets {
        reset.value_type = changed_unit.source.unit.clone();
    }
    for constraint in &mut changed_unit.constraints {
        constraint.bound_type = changed_unit.source.unit.clone();
    }
    cases.push(("unit", changed_unit));

    let mut changed_path = original.clone();
    let audit_key = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.node_tag.as_ref() == "value"
                && node.semantic_form.as_ref() == "literal"
                && serde_json::to_string(&node.body)
                    .expect("the checked body serializes")
                    .contains("audit")
        })
        .expect("fixture text key value")
        .node_id
        .clone();
    let fsl_package_read::ClockPathStep::Slot { selector, .. } =
        &mut changed_path.clock_places[0].path[1]
    else {
        panic!("fixture clock path has a map key selector");
    };
    *selector = audit_key;
    cases.push(("path", changed_path));

    let mut changed_bound = original.clone();
    changed_bound.constraints[0].bound = "7/2".to_owned();
    cases.push(("bound", changed_bound));

    let mut changed_comparison = original.clone();
    changed_comparison.constraints[0].comparison = fsl_package_read::ClockComparison::Lt;
    cases.push(("comparison", changed_comparison));

    let mut changed_reset = original.clone();
    changed_reset.resets[0].value = "5/2".to_owned();
    cases.push(("reset", changed_reset));

    let id_for = |package: &filament_contract_model::CheckedPackageV2, form: &str| {
        package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| {
                node.node_tag.as_ref() == "timed_model" && node.semantic_form.as_ref() == form
            })
            .expect("timed node form")
            .node_id
            .clone()
    };
    for (case, mut expected) in cases {
        let emission = crate::emit::emit_timed_models(
            &admitted,
            &[expected.clone()],
            crate::EmitLimits::fixture(),
        )
        .unwrap_or_else(|error| panic!("{case} mutation emits: {error}"));
        let wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        assert_eq!(wire["name"], base_wire["name"], "{case} keeps package name");
        let (_, outcome) = read_fixture_wire(TIMED_MODEL_NODES, &wire);
        if case == "path" {
            // FR-322-AC-148: a slot selector is the symbolic type node of its
            // domain. The fixture's map admits only the one `Text` type node,
            // so a literal-key path has no valid read-back: it rekeys the
            // place and I2 refuses it as a malformed clock place.
            assert!(
                matches!(
                    &outcome,
                    Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                        if refusal.cause == Some(CheckedPackageRefusalCause::MalformedClockPlace)
                ),
                "a literal slot selector is refused as a malformed clock place: {outcome:?}"
            );
            continue;
        }
        let Read::Verified {
            timed_models: reread,
            ..
        } = outcome
        else {
            panic!("{case} mutation is read back by I2: {outcome:?}");
        };
        let [actual] = reread.as_slice() else {
            panic!("{case} mutation leaves one timed model");
        };
        expected.metadata = actual.metadata.clone();
        expected.source.metadata = actual.source.metadata.clone();
        for (expected, actual) in expected.clock_places.iter_mut().zip(&actual.clock_places) {
            expected.metadata = actual.metadata.clone();
        }
        // The referenced timed nodes are rekeyed; each reference is
        // taken from the read-back model.
        for (expected, actual) in expected.resets.iter_mut().zip(&actual.resets) {
            expected.metadata = actual.metadata.clone();
            expected.target = actual.target.clone();
        }
        for (expected, actual) in expected.guards.iter_mut().zip(&actual.guards) {
            expected.metadata = actual.metadata.clone();
            expected.parts = actual.parts.clone();
        }
        for (expected, actual) in expected.invariants.iter_mut().zip(&actual.invariants) {
            expected.metadata = actual.metadata.clone();
            expected.bounds = actual.bounds.clone();
        }
        for (expected, actual) in expected.urgencies.iter_mut().zip(&actual.urgencies) {
            match (expected, actual) {
                (
                    fsl_package_read::UrgencyNode::When { metadata, .. },
                    fsl_package_read::UrgencyNode::When {
                        metadata: actual, ..
                    },
                )
                | (
                    fsl_package_read::UrgencyNode::Operation { metadata, .. },
                    fsl_package_read::UrgencyNode::Operation {
                        metadata: actual, ..
                    },
                ) => *metadata = actual.clone(),
                _ => panic!("urgency form is unchanged"),
            }
        }
        for (expected, actual) in expected.constraints.iter_mut().zip(&actual.constraints) {
            expected.metadata = actual.metadata.clone();
            expected.target = actual.target.clone();
        }
        assert_eq!(actual, &expected, "{case} typed content reads back exactly");
    }

    let tick_wire = read_fixture(&directory.join("positive-tick-timed-model-nodes.json"));
    let (_, tick_outcome) = read_fixture_wire(TICK_TIMED_MODEL_NODES, &tick_wire);
    let Read::Verified {
        admitted: tick_admitted,
        timed_models: tick_models,
        ..
    } = tick_outcome
    else {
        panic!("tick fixture admits before its period mutation: {tick_outcome:?}");
    };
    let mut tick_models = tick_models;
    assert_eq!(tick_models.len(), 1, "tick fixture reconstructs one model");
    let mut changed_tick = tick_models.remove(0);
    let original_tick_source = id_for(&tick_admitted, "time_source");
    changed_tick.source.period = Some("3/2".to_owned());
    let tick_emission = crate::emit::emit_timed_models(
        &tick_admitted,
        std::slice::from_ref(&changed_tick),
        crate::EmitLimits::fixture(),
    )
    .expect("changed tick period emits");
    let changed_tick_wire: Value = serde_json::from_slice(tick_emission.package().bytes()).unwrap();
    assert_eq!(changed_tick_wire["name"], tick_wire["name"]);
    let (_, changed_tick_outcome) = read_fixture_wire(
        "fixtures/positive-tick-timed-model-nodes.json",
        &changed_tick_wire,
    );
    let Read::Verified {
        admitted: reread_tick,
        timed_models: reread_tick_models,
        ..
    } = changed_tick_outcome
    else {
        panic!("changed tick period reads back: {changed_tick_outcome:?}");
    };
    assert_ne!(id_for(&reread_tick, "time_source"), original_tick_source);
    assert_eq!(reread_tick_models[0].source.period.as_deref(), Some("3/2"));
}
