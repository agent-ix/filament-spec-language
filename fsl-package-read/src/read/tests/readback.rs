// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

/// FR-322-AC-120 and AC-124: positive hybrid and timed graph references all
/// close over their own documents, and a unit node's nominal dimension is
/// exactly the timed root's explicit `time_dimension` authority.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_hybrid_and_timed_positive_references_close_and_units_match_dimensions() {
    let (bounds, storage) = crate::term_scan::deep::limits();
    let (_fspec, directory, _) = fspec_v2_fixtures();
    for name in [
        "positive-all-families.json",
        "positive-timed-model-nodes.json",
    ] {
        let envelope = read_fixture(&directory.join(name));
        let nodes = envelope["semantic_graph"]["nodes"].as_array().unwrap();
        let graph =
            WireGraph::of_package_value(&envelope, &bounds, &storage).expect("fixture node ids");
        let ids = graph
            .keys()
            .iter()
            .cloned()
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(ids.len(), nodes.len(), "{name}: node ids are unique");
        fn visit(
            value: &Value,
            graph: &WireGraph,
            ids: &std::collections::BTreeSet<NodeKey>,
            name: &str,
            package: &str,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
        ) {
            match value {
                Value::Object(object) => {
                    if object.contains_key("package")
                        && object.contains_key("path")
                        && object.contains_key("ordinal")
                    {
                        let key = graph
                            .key_of_value(value, bounds, storage)
                            .expect("structural reference");
                        if object.get("package").and_then(Value::as_str) == Some(package) {
                            assert!(ids.contains(&key), "{name}: dangling NodeRef {key:?}");
                        }
                    }
                    for child in object.values() {
                        visit(child, graph, ids, name, package, bounds, storage);
                    }
                }
                Value::Array(values) => {
                    for child in values {
                        visit(child, graph, ids, name, package, bounds, storage);
                    }
                }
                _ => {}
            }
        }
        let inspection = resolved_fixture(&envelope);
        let inspection_graph = WireGraph::of_package_value(&inspection, &bounds, &storage)
            .expect("resolved fixture graph");
        visit(
            &inspection["semantic_graph"],
            &inspection_graph,
            &ids,
            name,
            envelope["name"].as_str().unwrap(),
            &bounds,
            &storage,
        );
        let (_, outcome) = read_fixture_wire(&format!("fixtures/{name}"), &envelope);
        let Read::Verified { admitted, .. } = outcome else {
            panic!("{name}: complete positive read expected, got {outcome:?}");
        };
        for node in &admitted.resolved_graph().nodes {
            if node.node_tag.as_ref() == "scalar_type" && node.semantic_form.as_ref() == "unit" {
                let value = serde_json::to_value(node).expect("admitted node serializes");
                assert_eq!(
                    value["semantic_type"], value["body"]["dimension_node_id"],
                    "{name}: unit is dimension-typed"
                );
            }
        }
    }
}

/// The published TM schema and semantic refusal vectors reach the real I2
/// reader. The body order is supplied by IR's FR-322 reader: hybrid,
/// timed-model, then protocol; FSpec pins that order in TC-233.
/// FR-230-AC-31 and FR-230-AC-34 (TC-685 steps 26 and 27): I2 refuses a
/// missing root (`missing-timed-model`), a dangling or wrong-kind edge
/// (`timed-node-reference`), a second place of one path whose forged row
/// refuses `malformed-clock-place`, a repeated place reference (`invalid_semantic_graph`, no cause, FSpec
/// FR-322-AC-260's order refusal, TM-30), a
/// noncanonical path (`malformed-clock-place`) and a non-time unit or
/// malformed quantity (`invalid-time-quantity`), each at the first failing
/// timed node's locus; a `resolved_path` row missing, extra or mismatched in
/// its declaring type, member identity, member type or collection metadata
/// refuses `malformed-clock-place`; FR-230-AC-35 to AC-37's vectors refuse as
/// those criteria state.
#[trace("TC-1187", "FR-447-AC-13")]
#[trace("TC-685", "FR-230-AC-31", "FR-230-AC-34")]
#[trace("FSpec-FR-322-AC-260")]
#[test]
fn conformance_timed_model_vectors_keep_their_published_refusal_loci() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let base = resolved_fixture(&read_fixture(
        &directory.join("positive-timed-model-nodes.json"),
    ));
    let tick_base = resolved_fixture(&read_fixture(
        &directory.join("positive-tick-timed-model-nodes.json"),
    ));
    let vectors = read_fixture(&directory.join("../timed-model-node-vectors.json"));
    let indexes = &vectors["node_indexes"];
    for row in vectors["schema_refusals"].as_array().unwrap() {
        let mut candidate = base.clone();
        let node_index = indexes[row["node"].as_str().unwrap()].as_u64().unwrap() as usize;
        let body = &mut candidate["semantic_graph"]["nodes"][node_index]["body"]["members"];
        match row["mutate"].as_str().unwrap() {
            "remove-unit" => {
                body.as_array_mut().unwrap().remove(1);
            }
            "extra-binding" => body.as_array_mut().unwrap().push(
                json!({"term":"binding","name":"extra","value":{"term":"aggregate","members":[]}}),
            ),
            "invalid-path-step-kind" => {
                body[1]["value"]["members"][0]["members"][0]["value"]["value"] = json!("slot")
            }
            "swap-model-source" => body.as_array_mut().unwrap().swap(0, 1),
            "empty-path" => body[1]["value"]["members"] = json!([]),
            other => panic!("{}: unknown schema vector {other}", row["id"]),
        }
        let expected_locus = row["locus"].as_str().unwrap().replace(
            &format!("/nodes/{}", row["node"].as_str().unwrap()),
            &format!("/nodes/{node_index}"),
        );
        let (_, outcome) = read_fixture_wire(TIMED_MODEL_NODES, &candidate);
        assert_timed_refusal(
            &outcome,
            "malformed_wire",
            None,
            &expected_locus,
            &row["id"],
        );
    }

    let semantic_rows = vectors["semantic_refusals"].as_array().unwrap();
    for row in semantic_rows
        .iter()
        .filter(|row| row["id"] != "TM-23")
        .chain(semantic_rows.iter().filter(|row| row["id"] == "TM-23"))
    {
        let is_tick = row["fixture"] == "tick";
        let mut candidate = if is_tick {
            tick_base.clone()
        } else {
            base.clone()
        };
        match row["mutation"].as_str().unwrap() {
            "remove-timed-root" => {
                candidate["semantic_graph"]["nodes"]
                    .as_array_mut()
                    .unwrap()
                    .remove(if is_tick { 45 } else { 52 });
            }
            "dangling-tick-operation" => {
                let source = &mut candidate["semantic_graph"]["nodes"][44];
                let target = &mut source["body"]["members"][3]["value"]["target"];
                let old = target.clone();
                target["path"] = json!(["missing-operation"]);
                let replacement = target.clone();
                replace_dependency(&mut candidate, 44, &old, &replacement);
            }
            "function-as-tick-operation" => {
                let target = candidate["semantic_graph"]["nodes"][5]["node_id"].clone();
                let source = &mut candidate["semantic_graph"]["nodes"][44];
                let old = source["body"]["members"][3]["value"]["target"].clone();
                source["body"]["members"][3]["value"]["target"] = target.clone();
                replace_dependency(&mut candidate, 44, &old, &target);
            }
            "second-place-forged-row" => {
                // FSpec TM-12 (STD-559): a distinct second place of the same
                // path, listed after the first and located after every
                // published place, so the root is in declared order. Only its
                // derived `resolved_path` can differ, so its last row names a
                // member the selected declaration lacks, and the row join,
                // which precedes the root's aggregates, refuses it there. A
                // repeated reference would repeat its order key and refuse as
                // an order defect first (TM-30). The second place receives
                // a distinct producer-selected ordinal on the same path.
                let mut second = candidate["semantic_graph"]["nodes"][45].clone();
                let original = second["node_id"].clone();
                let rows = second["body"]["members"][2]["value"]["members"]
                    .as_array_mut()
                    .unwrap();
                let identity = &mut rows.last_mut().unwrap()["members"][2]["value"]["value"];
                *identity = json!(format!("{}#again", identity.as_str().unwrap()));
                let mut placeholder = original.clone();
                placeholder["ordinal"] = json!(1);
                second["node_id"] = placeholder.clone();
                second["semantic_type"] = placeholder.clone();
                let mut entry = candidate["source_map"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|entry| entry["node_id"] == original)
                    .unwrap()
                    .clone();
                entry["node_id"] = placeholder.clone();
                entry["regions"][0]["start"] = json!(9000);
                entry["regions"][0]["end"] = json!(9001);
                candidate["source_map"].as_array_mut().unwrap().push(entry);
                let at = candidate["semantic_graph"]["nodes"]
                    .as_array()
                    .unwrap()
                    .len()
                    - 1;
                insert_node(&mut candidate, at, second);
                let root = &mut candidate["semantic_graph"]["nodes"][52];
                root["body"]["members"][3]["value"]["members"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"term": "reference", "target": placeholder.clone()}));
                // The root's dependencies stay in node-id order, so the
                // forged row, not an order defect, is the first refusal.
                let dependencies = root["dependencies"].as_array_mut().unwrap();
                dependencies.push(placeholder);
                sort_dependencies(&mut candidate, 52);
            }
            "repeated-clock-place-reference" => {
                // FSpec FR-322-AC-260, TM-30: the first place's reference
                // listed again repeats its predecessor's order key, the
                // order refusal with no cause at the repeated member.
                let places = candidate["semantic_graph"]["nodes"][52]["body"]["members"][3]
                    ["value"]["members"]
                    .as_array_mut()
                    .unwrap();
                let first = places[0].clone();
                places.push(first);
            }
            "noncanonical-place-path" => {
                candidate["semantic_graph"]["nodes"][45]["body"]["members"][1]["value"]["members"]
                    [0]["members"][1]["value"]["value"] = json!("not-clock")
            }
            "zero-tick-period" => {
                candidate["semantic_graph"]["nodes"][44]["body"]["members"][4]["value"]["value"] =
                    json!("0")
            }
            "missing-clock-resolution-row" => {
                let steps = candidate["semantic_graph"]["nodes"][45]["body"]["members"][1]["value"]
                    ["members"]
                    .as_array_mut()
                    .unwrap();
                let duplicate = steps[0].clone();
                steps.push(duplicate);
            }
            "mismatched-clock-path-step" => {
                candidate["semantic_graph"]["nodes"][45]["body"]["members"][2]["value"]["members"]
                    [0]["members"][0]["value"]["value"] = json!(1)
            }
            "wrong-clock-collection-metadata" => {
                candidate["semantic_graph"]["nodes"][45]["body"]["members"][2]["value"]["members"]
                    [0]["members"][4]["value"]["value"] = json!("sequence")
            }
            "undeclared-clock-member" => {
                candidate["semantic_graph"]["nodes"][45]["body"]["members"][2]["value"]["members"]
                    [0]["members"][2]["value"]["value"] = json!("ix://acme/orders/Order/unknown")
            }
            "wrong-terminal-clock-type" => {
                candidate["semantic_graph"]["nodes"][45]["body"]["members"][2]["value"]["members"]
                    [0]["members"][3]["value"]["value"] = json!("ix://filament/native/Integer")
            }
            "coherent-forged-selected-chain" => {
                let place = &mut candidate["semantic_graph"]["nodes"][45]["body"]["members"];
                place[1]["value"]["members"][1]["members"][1]["value"]["value"] = json!("sequence");
                let rows = &mut place[2]["value"]["members"];
                rows[0]["members"][3]["value"]["value"] = json!("Sequence<Evil>");
                rows[0]["members"][4]["value"]["value"] = json!("sequence");
                rows[1]["members"][1]["value"]["value"] = json!("Evil");
                rows[1]["members"][2]["value"]["value"] = json!("Sequence<Evil>[slot]");
            }
            "tick-model-context-mismatch" => {
                let target = candidate["semantic_graph"]["nodes"][14]["node_id"].clone();
                let source = &mut candidate["semantic_graph"]["nodes"][44];
                let old = source["body"]["members"][2]["value"]["target"].clone();
                source["body"]["members"][2]["value"]["target"] = target.clone();
                replace_dependency(&mut candidate, 44, &old, &target);
            }
            "unresolved-tick-operation" => {
                candidate["semantic_graph"]["nodes"][46]["body"]["members"][1]["value"]["value"] =
                    json!("missing")
            }
            "tick-source-with-clock-place" => {
                let mut place = base["semantic_graph"]["nodes"][45].clone();
                rebase_index_segments(&mut place, &base, &candidate);
                candidate["semantic_graph"]["nodes"]
                    .as_array_mut()
                    .unwrap()
                    .push(place.clone());
                let root = &mut candidate["semantic_graph"]["nodes"][45];
                root["body"]["members"][3]["value"]["members"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"term":"reference", "target":place["node_id"].clone()}));
                root["dependencies"]
                    .as_array_mut()
                    .unwrap()
                    .push(place["node_id"].clone());
                sort_dependencies(&mut candidate, 45);
            }
            "source-unit-length" | "source-unit-derived-non-time" | "source-unit-derived-time" => {
                let mutation = row["mutation"].as_str().unwrap();
                let dimension_name = match mutation {
                    "source-unit-length" => "Length",
                    "source-unit-derived-non-time" => "Area",
                    _ => "Duration",
                };
                let time_id = candidate["semantic_graph"]["nodes"][42]["node_id"].clone();
                let mut dimension = candidate["semantic_graph"]["nodes"][42].clone();
                dimension["declaration"]["qualified_name"] = json!(["Example", dimension_name]);
                dimension["node_id"]["path"] = json!(["Example", dimension_name]);
                if dimension_name == "Area" || dimension_name == "Duration" {
                    let base_id = if dimension_name == "Area" {
                        let mut length = dimension.clone();
                        length["declaration"]["qualified_name"] = json!(["Example", "Length"]);
                        length["node_id"]["path"] = json!(["Example", "Length"]);
                        let length_id = length["node_id"].clone();
                        length["semantic_type"] = length_id.clone();
                        candidate["semantic_graph"]["nodes"]
                            .as_array_mut()
                            .unwrap()
                            .push(length);
                        length_id
                    } else {
                        time_id.clone()
                    };
                    dimension["body"]["terms"] = json!([{
                        "dimension_node_id": base_id.clone(),
                        "exponent": if dimension_name == "Area" { "2" } else { "1" }
                    }]);
                    dimension["dependencies"] = json!([base_id]);
                    // FSpec FR-322-AC-387: a dimension with terms is derived.
                    dimension["body"]["base"] = json!(false);
                }
                let dimension_id = dimension["node_id"].clone();
                dimension["semantic_type"] = dimension_id.clone();
                candidate["semantic_graph"]["nodes"]
                    .as_array_mut()
                    .unwrap()
                    .push(dimension);
                let mut unit = candidate["semantic_graph"]["nodes"][43].clone();
                unit["declaration"]["qualified_name"] = json!(["Example", "u"]);
                unit["node_id"]["path"] = json!(["Example", "u"]);
                unit["body"]["dimension_node_id"] = dimension_id.clone();
                let unit_id = unit["node_id"].clone();
                unit["semantic_type"] = dimension_id.clone();
                unit["dependencies"] = json!([dimension_id]);
                candidate["semantic_graph"]["nodes"]
                    .as_array_mut()
                    .unwrap()
                    .push(unit);
                let source = &mut candidate["semantic_graph"]["nodes"][44];
                let old = source["body"]["members"][1]["value"]["target"].clone();
                source["body"]["members"][1]["value"]["target"] = unit_id.clone();
                replace_dependency(&mut candidate, 44, &old, &unit_id);
            }
            other => panic!("{}: unknown semantic vector {other}", row["id"]),
        }
        let expected_cause = row["expected_cause"].as_str().map(|cause| {
            serde_json::from_value::<CheckedPackageRefusalCause>(json!(cause))
                .unwrap_or_else(|_| panic!("{}: unrecognized cause {cause}", row["id"]))
        });
        assert_timed_refusal(
            &read_fixture_wire(
                if is_tick {
                    "fixtures/positive-tick-timed-model-nodes.json"
                } else {
                    "fixtures/positive-timed-model-nodes.json"
                },
                &candidate,
            )
            .1,
            row["expected_code"].as_str().unwrap(),
            expected_cause,
            row["locus"].as_str().unwrap(),
            &row["id"],
        );
    }
}

fn assert_timed_refusal(
    outcome: &Read,
    expected_code: &str,
    expected_cause: Option<CheckedPackageRefusalCause>,
    expected_pointer: &str,
    id: &Value,
) {
    let Read::Refused(V2ReadRefusal::Envelope { refusal, locus }) = outcome else {
        panic!("{id}: expected IR refusal at {expected_pointer}, got {outcome:?}");
    };
    let code = serde_json::to_value(refusal.code).unwrap();
    assert_eq!(code, expected_code, "{id}: refusal code");
    assert_eq!(refusal.cause, expected_cause, "{id}: refusal cause");
    assert!(
        matches!(
            locus.as_deref(),
            Some(Locus::Artifact { pointer, .. }) if pointer.as_str() == expected_pointer
        ),
        "{id}: refusal locus, got {locus:?}"
    );
}

fn binder_groups(
    term: &filament_contract_model::CheckedTerm,
) -> Vec<Vec<filament_contract_model::CheckedNodeId>> {
    use filament_contract_model::{CheckedNodeId, CheckedTerm};

    match term {
        CheckedTerm::Aggregate { members, .. } => members.iter().flat_map(binder_groups).collect(),
        CheckedTerm::Binding { name, value, .. } if name.as_ref() == "binders" => {
            let CheckedTerm::Aggregate { members, .. } = value.as_ref() else {
                panic!("a binder binding contains an aggregate");
            };
            let binders = members
                .iter()
                .map(|member| {
                    let CheckedTerm::Reference { target } = member else {
                        panic!("each binder is a typed reference");
                    };
                    target.clone()
                })
                .collect::<Vec<CheckedNodeId>>();
            vec![binders]
        }
        CheckedTerm::Binding { value, .. } => binder_groups(value),
        _ => Vec::new(),
    }
}

fn assert_admitted_binder_round_trip(
    case: &Value,
    package: &Value,
    admitted: &filament_contract_model::CheckedPackageV2,
) {
    let (bounds, storage) = crate::term_scan::deep::limits();
    use filament_contract_model::CheckedNodeId;

    let id = case["id"].as_str().expect("a vector id");
    let patch_path = case["patch"][0]["path"]
        .as_str()
        .expect("the binder vector patches a node");
    let node_index = patch_path
        .split('/')
        .nth(3)
        .expect("the patched graph node index")
        .parse::<usize>()
        .expect("the patched graph node index is numeric");
    let inspection = resolved_fixture(package);
    let node = &inspection["semantic_graph"]["nodes"][node_index];
    let node_id = serde_json::from_value::<CheckedNodeId>(node["node_id"].clone())
        .expect("the timed clause node has an identity");
    let graph =
        WireGraph::of_package_value(package, &bounds, &storage).expect("admitted fixture graph");
    let native = filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX)
        .with_execution(&bounds, &storage);
    let patched_binding = graph
        .document_value_in_row(
            node_index,
            &case["patch"][0]["value"],
            &native,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            bounds.cancel(),
        )
        .expect("binder references resolve in the patched clause holder");
    let expected_binders = patched_binding["value"]["members"]
        .as_array()
        .expect("the vector publishes its binder references")
        .iter()
        .map(|member| {
            serde_json::from_value::<CheckedNodeId>(member["target"].clone())
                .expect("a published binder target is a checked node id")
        })
        .collect::<Vec<_>>();
    assert!(!expected_binders.is_empty(), "{id} publishes binders");

    let projected =
        crate::read::timed_model::TimedModelNodes::from_admitted(admitted, &bounds, &storage)
            .unwrap_or_else(|failure| panic!("{id}: typed timed model projects: {failure}"));
    let model = match id {
        "CL-57" | "CL-65" | "CL-66" => projected
            .iter()
            .find(|model| {
                model
                    .guards
                    .iter()
                    .any(|guard| guard.metadata.node_id == node_id)
            })
            .unwrap_or_else(|| panic!("{id}: typed model contains its guard")),
        "CL-59" => projected
            .iter()
            .find(|model| {
                model
                    .invariants
                    .iter()
                    .any(|invariant| invariant.metadata.node_id == node_id)
            })
            .unwrap_or_else(|| panic!("{id}: typed model contains its invariant")),
        other => panic!("{other}: no admitted binder round-trip assertion"),
    };
    let projected_binders = match id {
        "CL-57" | "CL-65" | "CL-66" => model
            .guards
            .iter()
            .find(|guard| guard.metadata.node_id == node_id)
            .expect("the CL-57 guard is projected")
            .parts[0]
            .binders
            .clone(),
        "CL-59" => model
            .invariants
            .iter()
            .find(|invariant| invariant.metadata.node_id == node_id)
            .expect("the CL-59 invariant is projected")
            .binders
            .clone(),
        _ => unreachable!(),
    };
    assert_eq!(
        projected_binders, expected_binders,
        "{id} projected binder order"
    );
    if matches!(id, "CL-65" | "CL-66") {
        let guard = model
            .guards
            .iter()
            .find(|guard| guard.metadata.node_id == node_id)
            .expect("the family guard is projected");
        assert_eq!(
            guard.parts[0].quantifier,
            Some(if id == "CL-65" {
                crate::read::timed_model::CheckedGuardQuantifier::Each
            } else {
                crate::read::timed_model::CheckedGuardQuantifier::Some
            }),
            "{id} typed guard quantifier"
        );
    }

    let timed_nodes = admitted
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| node.node_tag.as_ref() == "timed_model")
        .cloned()
        .collect::<Vec<_>>();
    let clause_node = timed_nodes
        .iter()
        .find(|node| node.node_id == node_id)
        .unwrap_or_else(|| panic!("{id}: admitted clause node remains available"));
    assert_eq!(
        binder_groups(&clause_node.body),
        vec![expected_binders.clone()],
        "{id} reader preserves the exact ordered binders"
    );
    if matches!(id, "CL-65" | "CL-66") {
        assert_family_guard_refuses_missing_binders_or_constraints(&timed_nodes, id);
    }
}

fn assert_family_guard_refuses_missing_binders_or_constraints(
    nodes: &[filament_contract_model::CheckedSemanticNodeV2],
    id: &str,
) {
    use filament_contract_model::CheckedTerm;

    fn part_members(
        nodes: &mut [filament_contract_model::CheckedSemanticNodeV2],
    ) -> &mut Vec<CheckedTerm> {
        let guard = nodes
            .iter_mut()
            .find(|node| node.semantic_form.as_ref() == "clock_guard")
            .expect("a family guard node");
        let CheckedTerm::Aggregate { members: body, .. } = &mut guard.body else {
            panic!("the guard body is aggregate");
        };
        let parts = body
            .iter_mut()
            .find_map(|member| match member {
                CheckedTerm::Binding { name, value, .. } if name.as_ref() == "parts" => {
                    Some(value.as_mut())
                }
                _ => None,
            })
            .expect("the guard has parts");
        let CheckedTerm::Aggregate { members: parts, .. } = parts else {
            panic!("guard parts are aggregate");
        };
        let Some(CheckedTerm::Aggregate { members, .. }) = parts.first_mut() else {
            panic!("the family part is aggregate");
        };
        members
    }

    let mut missing_binders = nodes.to_vec();
    part_members(&mut missing_binders).retain(
        |member| !matches!(member, CheckedTerm::Binding { name, .. } if name.as_ref() == "binders"),
    );
    assert!(
        crate::read::timed_model::TimedModelNodes::from_nodes(&missing_binders).is_err(),
        "{id}: a quantified family part without binders is refused"
    );

    let mut missing_constraints = nodes.to_vec();
    part_members(&mut missing_constraints).truncate(3);
    assert!(
        crate::read::timed_model::TimedModelNodes::from_nodes(&missing_constraints).is_err(),
        "{id}: a quantified family part without constraints is refused"
    );
}

/// FSpec FR-322 "Clause nodes" (TC-367 CK-36): each clause vector of
/// `timed-clause-node-vectors.json`, its RFC 6902 patch applied to the
/// published clause package, reaches FSL's I2 read with its published
/// outcome: an admitted case is verified, a schema case refuses
/// `malformed_wire` within its node, and each other case refuses with its
/// code and cause at its locus. `CL-25` (STD-558) is a reset naming the
/// anchor of another model whose frame is that model's, refused by the
/// timed-model join; `CL-54` is the same reset whose frame stays on the
/// first model, refused `invalid_model_binding` in the state step first.
/// `CL-57` and `CL-59` admit typed guard/invariant binders; `CL-58`, `CL-60`
/// and `CL-62` refuse typed binder violations. `CL-63` refuses an unknown
/// family quantifier; `CL-65` and `CL-66` project the family guard quantifiers
/// after applying their selected-document patches.
#[trace("TC-685", "FR-230-AC-34")]
#[trace("FSpec-FR-322-AC-261", "FSpec-FR-322-AC-262", "FSpec-FR-322-AC-263")]
#[trace("FSpec-FR-322-AC-295", "FSpec-TC-367")]
#[trace("FSpec-FR-322-AC-484", "FSpec-TC-2063")]
#[test]
fn conformance_timed_clause_vectors_keep_their_published_outcomes() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let proposals = directory.parent().expect("the proposal directory");
    let vectors = read_fixture(&proposals.join("timed-clause-node-vectors.json"));
    let mut replayed = 0_usize;
    for case in vectors["cases"].as_array().expect("CL cases") {
        let id = &case["id"];
        let fixture = case["fixture"]
            .as_str()
            .unwrap_or("fixtures/positive-timed-clause-nodes.json");
        let mut package = read_fixture(&proposals.join(fixture));
        if let Some(patch) = case.get("patch") {
            apply_json_patch(&mut package, patch);
        }
        let document_patch = case.get("document_patch").and_then(Value::as_array);
        let (_, outcome) = match document_patch {
            Some(patch) => {
                let (document_identity, selected_bytes) = selected_domain_document(fixture)
                    .unwrap_or_else(|| panic!("{id}: selected document exists"));
                let mut selected_document: Value = serde_json::from_slice(&selected_bytes)
                    .expect("selected domain document is JSON");
                apply_json_patch(&mut selected_document, &Value::Array(patch.clone()));
                assert_eq!(
                    selected_document["package"]["identity"], document_identity,
                    "{id}: document patch retains selected identity"
                );
                let patched_bytes = serde_json::to_vec(&selected_document)
                    .expect("patched selected document serializes");
                read_fixture_wire_with_document_patch(fixture, &package, &patched_bytes)
            }
            None => read_fixture_wire(fixture, &package),
        };
        let locus = case["locus"].as_str().unwrap_or_default();
        if case["schema"] == "invalid" && case.get("expected").is_none() {
            let Read::Refused(V2ReadRefusal::Envelope { refusal, locus }) = &outcome else {
                panic!("{id}: expected a typed refusal, got {outcome:?}");
            };
            assert_eq!(
                refusal.code,
                CheckedPackageRefusalCode::InvalidSemanticGraph,
                "{id}"
            );
            assert!(
                matches!(
                    locus.as_deref(),
                    Some(Locus::Artifact { pointer, .. })
                        if pointer.as_str().starts_with("/semantic_graph/nodes/70")
                ),
                "{id}: schema-invalid execution point locus, got {locus:?}"
            );
            replayed += 1;
            continue;
        }
        match case["expected"].as_str().expect("an outcome") {
            "admitted" => {
                let Read::Verified { admitted, .. } = &outcome else {
                    panic!("{id}: expected admitted, got {outcome:?}");
                };
                if matches!(id.as_str(), Some("CL-57" | "CL-59" | "CL-65" | "CL-66")) {
                    assert_admitted_binder_round_trip(case, &package, admitted);
                }
            }
            "refused-by-schema" => {
                let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = &outcome else {
                    panic!("{id}: expected malformed_wire, got {outcome:?}");
                };
                assert_eq!(
                    refusal.code,
                    CheckedPackageRefusalCode::MalformedWire,
                    "{id}"
                );
                let pointer = locus_pointer(refusal).unwrap_or_default();
                assert!(pointer.starts_with(locus), "{id}: {pointer} within {locus}");
            }
            "refused" => {
                let cause = case["expected_cause"].as_str().map(|cause| {
                    serde_json::from_value::<CheckedPackageRefusalCause>(json!(cause))
                        .unwrap_or_else(|_| panic!("{id}: unrecognized cause {cause}"))
                });
                assert_timed_refusal(
                    &outcome,
                    case["expected_code"].as_str().expect("a code"),
                    cause,
                    locus,
                    id,
                );
            }
            other => panic!("{id}: unknown outcome {other}"),
        }
        replayed += 1;
    }
    assert!(replayed > 0, "the clause vectors replay");
}

/// The token of a JSON pointer step.
fn unescape(step: &str) -> String {
    step.replace("~1", "/").replace("~0", "~")
}

/// Apply the RFC 6902 `add`, `remove` and `replace` operations of
/// `patch` to `document`.
pub(crate) fn apply_json_patch(document: &mut Value, patch: &Value) {
    for operation in patch.as_array().expect("a patch") {
        let path = operation["path"].as_str().expect("a path");
        let (parent, last) = path.rsplit_once('/').expect("a nonroot path");
        let last = unescape(last);
        let container = document
            .pointer_mut(parent)
            .unwrap_or_else(|| panic!("{parent} resolves"));
        let value = operation["value"].clone();
        match (operation["op"].as_str().expect("an op"), container) {
            ("add", Value::Array(items)) if last == "-" => items.push(value),
            ("add", Value::Array(items)) => items.insert(last.parse().unwrap(), value),
            ("add" | "replace", Value::Object(fields)) => {
                fields.insert(last, value);
            }
            ("replace", Value::Array(items)) => items[last.parse::<usize>().unwrap()] = value,
            ("remove", Value::Array(items)) => {
                items.remove(last.parse().unwrap());
            }
            ("remove", Value::Object(fields)) => {
                fields.remove(&last);
            }
            (op, _) => panic!("unsupported patch operation {op} at {path}"),
        }
    }
}

/// Keep the graph nodes `keep` admits, renumbering every index segment the
/// envelope holds to its node's new graph index (FR-322 "Operand index
/// segments"). A retained id that names a removed node is a fixture defect.
pub(crate) fn retain_nodes(envelope: &mut Value, keep: impl Fn(&Value) -> bool) {
    let nodes = envelope["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let mut renumbered = Vec::with_capacity(nodes.len());
    let mut next = 0_u64;
    for node in nodes.iter() {
        renumbered.push(keep(node).then(|| {
            next += 1;
            next - 1
        }));
    }
    let mut position = 0;
    nodes.retain(|_| {
        position += 1;
        renumbered[position - 1].is_some()
    });
    let mut pending = vec![&mut *envelope];
    while let Some(value) = pending.pop() {
        match value {
            Value::Object(object) => {
                let is_id = object.len() == 3
                    && object.contains_key("package")
                    && object.contains_key("ordinal");
                for (name, member) in object.iter_mut() {
                    if is_id && name == "path" {
                        for segment in member.as_array_mut().into_iter().flatten() {
                            if let Some(index) = segment.get("node").and_then(Value::as_u64) {
                                let moved = renumbered[usize::try_from(index).unwrap()]
                                    .expect("a retained id names a retained node");
                                *segment = json!({"node": moved});
                            }
                        }
                    } else {
                        pending.push(member);
                    }
                }
            }
            Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
}

/// Replace `old` by `replacement` in node `position`'s dependencies, kept in
/// ascending structural-key order.
fn replace_dependency(envelope: &mut Value, position: usize, old: &Value, replacement: &Value) {
    let entry = envelope["semantic_graph"]["nodes"][position]["dependencies"]
        .as_array_mut()
        .expect("node dependencies")
        .iter_mut()
        .find(|entry| *entry == old)
        .expect("body reference has a matching dependency");
    *entry = replacement.clone();
    sort_dependencies(envelope, position);
}

/// Insert `node` into the envelope's graph at index `at`, moving every operand
/// index segment (FR-322) that names a node at or past `at` up by one so each
/// still names the node it named before the insert.
fn insert_node(envelope: &mut Value, at: usize, mut node: Value) {
    shift_index_segments(envelope, at);
    shift_index_segments(&mut node, at);
    envelope["semantic_graph"]["nodes"]
        .as_array_mut()
        .expect("graph nodes")
        .insert(at, node);
}

/// Rewrite every operand index segment (FR-322) in `value`, which names a node
/// of `from`'s graph, to the index of the node with the same key in `to`'s.
fn rebase_index_segments(value: &mut Value, from: &Value, to: &Value) {
    let (bounds, storage) = crate::term_scan::deep::limits();
    let from = WireGraph::of_package_value(from, &bounds, &storage).expect("the source graph");
    let to = WireGraph::of_package_value(to, &bounds, &storage).expect("the target graph");
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::Object(members) => {
                if let Some(Value::Array(path)) = members.get_mut("path") {
                    for segment in path.iter_mut() {
                        if let Some(index) = segment.get("node").and_then(Value::as_u64) {
                            let key = &from.keys()[index as usize];
                            let rebased = to.index_of(key).expect("the operand is in both graphs");
                            segment["node"] = json!(rebased);
                        }
                    }
                }
                pending.extend(members.values_mut());
            }
            Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
}

/// Move every operand index segment in `value` that names a node at or past
/// `at` up by one.
fn shift_index_segments(value: &mut Value, at: usize) {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::Object(members) => {
                if let Some(Value::Array(path)) = members.get_mut("path") {
                    for segment in path.iter_mut() {
                        if let Some(index) = segment.get("node").and_then(Value::as_u64) {
                            if index as usize >= at {
                                segment["node"] = json!(index + 1);
                            }
                        }
                    }
                }
                pending.extend(members.values_mut());
            }
            Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
}

/// Sort node `position`'s dependencies by structural key, each id resolved
/// against the envelope's graph.
fn sort_dependencies(envelope: &mut Value, position: usize) {
    let (bounds, storage) = crate::term_scan::deep::limits();
    let graph = WireGraph::of_package_value(envelope, &bounds, &storage).expect("the graph");
    envelope["semantic_graph"]["nodes"][position]["dependencies"]
        .as_array_mut()
        .expect("node dependencies")
        .sort_by_key(|value| {
            graph
                .key_of_value(value, &bounds, &storage)
                .expect("dependency identity")
        });
}

/// FR-250's five temporal profiles are the only identities a temporal
/// application's `temporal_profile` law may name. Changing the law in the
/// checked package is refused as `unknown_profile` at that definition.
pub(crate) fn unknown_temporal_profile_is_unknown_profile(base: &Value) {
    let clause = base["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .position(|node| {
            node["node_tag"] == "temporal" && node["semantic_form"] == "temporal_clause"
        })
        .expect("the all-families fixture holds a temporal clause");
    let mut package = resolved_fixture(base);
    let profile = package["semantic_graph"]["nodes"][clause]["body"]["operation"]["laws"][0]
        ["definition"]["identity"]
        .as_str()
        .expect("the temporal clause names its profile")
        .to_owned();
    let unknown_profile = "filament.fixture.temporal-profile/v1";
    package["semantic_graph"]["nodes"][clause]["body"]["operation"]["laws"][0]["definition"]
        ["identity"] = json!(unknown_profile);
    let original_node_id = package["semantic_graph"]["nodes"][clause]["node_id"].clone();
    let node_id = &mut package["semantic_graph"]["nodes"][clause]["node_id"];
    let identity_path = node_id["path"]
        .as_array_mut()
        .expect("temporal node identity");
    let profile_segment = identity_path
        .iter_mut()
        .find(|segment| segment.as_str() == Some(&profile))
        .expect("temporal node identity contains its profile");
    *profile_segment = json!(unknown_profile);
    let changed_node_id = node_id.clone();
    let bindings_empty = {
        let bindings = package["temporal_bindings"]
            .as_array_mut()
            .expect("the fixture carries temporal bindings");
        assert_eq!(
            bindings
                .iter()
                .filter(|binding| binding["declaration"] == original_node_id)
                .count(),
            1,
            "the fixture has one clock binding for the temporal clause"
        );
        let binding = bindings
            .iter_mut()
            .find(|binding| binding["declaration"] == original_node_id)
            .expect("the fixture binds this temporal clause");
        binding["declaration"] = changed_node_id.clone();
        bindings.retain(|binding| binding["declaration"] != changed_node_id);
        bindings.is_empty()
    };
    if bindings_empty {
        package
            .as_object_mut()
            .expect("checked package is an object")
            .remove("temporal_bindings");
    }
    // FR-322-AC-343: a name row is keyed by the clause node, so it follows
    // the node to its changed identity.
    for row in package["temporal_clause_names"]
        .as_array_mut()
        .expect("the fixture carries temporal clause names")
        .iter_mut()
        .filter(|row| row["declaration"] == original_node_id)
    {
        row["declaration"] = changed_node_id.clone();
    }
    let (_, outcome) = read_fixture_wire(ALL_FAMILIES, &package);
    let Read::Refused(refusal @ V2ReadRefusal::Envelope { refusal: ir, .. }) = &outcome else {
        panic!("expected an unknown_profile refusal, got {outcome:?}");
    };
    assert_eq!(ir.code, CheckedPackageRefusalCode::UnknownProfile, "{ir:?}");
    assert_eq!(refusal.code(), Code::UnknownProfile);
    assert!(
        matches!(refusal.locus(), Some(Locus::Artifact { pointer, .. })
            if pointer.as_str()
                == format!("/semantic_graph/nodes/{clause}/body/operation/laws/0/definition")),
        "{refusal:?}"
    );
}

/// FSpec FR-322-AC-35: read the authored dependency selection mutations
/// and ordering vectors through I2. A well-shaped but unsupplied entry
/// reaches binding and refuses `missing_import` at its first selection.
#[trace("TC-253", "TC-416", "FR-087-AC-3", "FR-093-AC-16")]
#[test]
fn conformance_dependency_selection_vectors() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let vectors = read_fixture(&directory.join("../dependency-selection-vectors.json"));
    let fixture = vectors["base"].as_str().unwrap();
    let base = read_fixture(&directory.join("..").join(fixture));
    let with = |entries: &Value| {
        let mut package = base.clone();
        package["lock"]["dependency_selections"] = entries.clone();
        package
    };
    let refused_at = |outcome: &Read| -> (
        CheckedPackageRefusalCode,
        Option<CheckedPackageRefusalCause>,
        String,
    ) {
        let Read::Refused(refusal @ V2ReadRefusal::Envelope { refusal: ir, .. }) = outcome else {
            panic!("expected an envelope refusal, got {outcome:?}");
        };
        let Some(Locus::Artifact { pointer, .. }) = refusal.locus() else {
            panic!("entry refusal must be located: {refusal:?}");
        };
        (ir.code, ir.cause, pointer.as_str().to_owned())
    };
    let selections = &vectors["dependency_selections"];
    let normal = with(selections);
    let (code, _, pointer) = refused_at(&read_fixture_wire(fixture, &normal).1);
    assert_eq!(code, CheckedPackageRefusalCode::MissingImport);
    assert_eq!(pointer, "/lock/dependency_selections/0");

    let entry_mutations = vectors["entry_mutations"].as_array().unwrap();
    for mutation in entry_mutations {
        let id = mutation["id"].as_str().unwrap();
        let mut entries = selections.clone();
        entries[0] = mutation["entry"].clone();
        let (code, _, pointer) = refused_at(&read_fixture_wire(fixture, &with(&entries)).1);
        let expected = match mutation["outcome"].as_str().unwrap() {
            "refused:malformed_wire" => CheckedPackageRefusalCode::MalformedWire,
            "refused:unknown_member" => CheckedPackageRefusalCode::UnknownMember,
            other => panic!("{id}: unknown outcome {other}"),
        };
        assert_eq!(code, expected, "{id}");
        assert!(
            pointer.starts_with("/lock/dependency_selections/0"),
            "{id}: {pointer}"
        );
    }

    let order_vectors = vectors["order_vectors"].as_array().unwrap();
    for vector in order_vectors {
        let id = vector["id"].as_str().unwrap();
        let outcome = read_fixture_wire(fixture, &with(&vector["dependency_selections"])).1;
        let expected = vector["outcome"].as_str().unwrap();
        if expected == "admitted" {
            let (code, _, pointer) = refused_at(&outcome);
            assert_eq!(code, CheckedPackageRefusalCode::MissingImport, "{id}");
            assert_eq!(pointer, "/lock/dependency_selections/0", "{id}");
            continue;
        }
        let (code, cause, pointer) = refused_at(&outcome);
        assert_eq!(code, CheckedPackageRefusalCode::InvalidPackage, "{id}");
        let expected_cause = match expected {
            "refused:invalid_package/conflicting-definition" => {
                CheckedPackageRefusalCause::ConflictingDefinition
            }
            "refused:invalid_package/invalid-value" => CheckedPackageRefusalCause::InvalidValue,
            other => panic!("{id}: unknown outcome {other}"),
        };
        assert_eq!(cause, Some(expected_cause), "{id}");
        let Read::Refused(V2ReadRefusal::Envelope { refusal: ir, .. }) = &outcome else {
            unreachable!("{id}: refused_at matched an envelope refusal");
        };
        let loci: Vec<&str> = ir
            .loci
            .iter()
            .filter_map(|location| location.path.as_ref())
            .map(|path| path.as_str())
            .collect();
        let expected_loci: Vec<&str> = vector["loci"]
            .as_array()
            .unwrap()
            .iter()
            .map(|locus| locus.as_str().unwrap())
            .collect();
        assert_eq!(loci, expected_loci, "{id}");
        assert_eq!(Some(&pointer.as_str()), expected_loci.first(), "{id}");
    }
    println!(
        "conformance: {} dependency-selection entry mutations and {} order vectors",
        entry_mutations.len(),
        order_vectors.len()
    );
}

/// `Locus::Artifact` at a JSON pointer into the offered bytes.
fn artifact_locus(pointer: &str) -> Locus {
    Locus::Artifact {
        identity: fixture_artifact_identity().expect("static test identity"),
        pointer: pointer.parse().unwrap(),
    }
}

/// FR-096-AC-9: IR's refusal of the contract version is
/// `unknown_wire`/`unsupported-wire`, naming the version the bytes carry and
/// the one this reader admits, located at `/contract_version`. Bytes that are not JSON refuse with no locus.
#[trace("TC-429", "FR-096-AC-9", "FR-054-AC-3", "FR-513-AC-11")]
#[test]
fn an_unknown_contract_version_is_unsupported_wire_at_contract_version() {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock);
    envelope["contract_version"] = json!("filament.checked-package/v3");
    let bytes = jcs(&envelope);
    let Read::Refused(refusal) = read(&bytes) else {
        panic!("an unknown contract version must refuse");
    };
    let expected_locus = artifact_locus("/contract_version");
    assert_eq!(refusal.locus(), Some(&expected_locus));
    let record = refusal
        .unsupported_wire_record()
        .expect("an unknown contract version is unsupported-wire");
    assert_eq!(
        record.code(),
        CatalogCode::new("unknown_wire", "unsupported-wire")
    );
    assert_eq!(record.category(), Category::Refusal);
    assert_eq!(record.locus(), Some(&expected_locus));
    assert_eq!(
        record.fields(),
        &BTreeMap::from([
            ("actual", "filament.checked-package/v3".to_owned()),
            ("expected", "filament.checked-package/v2".to_owned()),
        ])
    );

    for legacy_version in [
        "filament.compiled-protocol/1",
        "filament.compiled-protocol/2",
        "filament.compiled-protocol/3",
    ] {
        envelope["contract_version"] = json!(legacy_version);
        let Read::Refused(refusal) = read(&jcs(&envelope)) else {
            panic!("the checked-package reader must refuse {legacy_version}");
        };
        assert_eq!(refusal.locus(), Some(&expected_locus));
        let record = refusal
            .unsupported_wire_record()
            .expect("an incompatible protocol envelope is unsupported-wire");
        assert_eq!(
            record.fields(),
            &BTreeMap::from([
                ("actual", legacy_version.to_owned()),
                ("expected", "filament.checked-package/v2".to_owned()),
            ])
        );
    }

    let not_json = b"not json";
    match read(not_json) {
        Read::Refused(refusal @ V2ReadRefusal::Envelope { .. }) => {
            assert_eq!(refusal.locus(), None);
            assert_eq!(refusal.unsupported_wire_record(), None);
        }
        other => panic!("bytes that are not JSON must refuse, got {other:?}"),
    }
}

/// FR-096 "The I2 reader locates its refusals in the artifact": an IR
/// refusal at a value is located at the pointer of that value -- here an
/// out-of-range structural node ordinal and a
/// graph node's tag. A repeated dependency identity is located at the
/// repeating entry, `/lock/dependency_selections/1` (FR-322).
#[trace("TC-429", "FR-096-AC-9")]
#[test]
fn a_refusal_at_a_value_is_located_at_its_pointer() {
    let lock = base_lock(vec![]);
    let mut ordinal = valid_envelope(&lock);
    ordinal["semantic_graph"]["nodes"][0]["node_id"]["ordinal"] = json!(9_007_199_254_740_992_u64);
    let mut tag = valid_envelope(&lock);
    tag["semantic_graph"]["nodes"][0]["node_tag"] = json!("nonsense");
    for (envelope, code, pointer) in [
        (
            ordinal,
            CheckedPackageRefusalCode::MalformedWire,
            "/semantic_graph/nodes/0/node_id/ordinal",
        ),
        (
            tag,
            CheckedPackageRefusalCode::UnsupportedNodeTag,
            "/semantic_graph/nodes/0/node_tag",
        ),
    ] {
        let bytes = jcs(&envelope);
        match read(&bytes) {
            Read::Refused(refused @ V2ReadRefusal::Envelope { .. }) => {
                let V2ReadRefusal::Envelope { refusal, .. } = &refused else {
                    unreachable!("matched above");
                };
                assert_eq!(refusal.code, code);
                assert_eq!(refused.locus(), Some(&artifact_locus(pointer)));
            }
            other => panic!("expected an envelope refusal at {pointer}, got {other:?}"),
        }
    }

    let lock = base_lock(vec![
        dependency_selection("geometry", "geometry-pkg"),
        dependency_selection("geometry", "geometry-pkg-2"),
    ]);
    let bytes = jcs(&valid_envelope(&lock));
    match read(&bytes) {
        Read::Refused(refusal @ V2ReadRefusal::Envelope { .. }) => {
            let V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
                unreachable!("matched above");
            };
            assert_eq!(ir.code, CheckedPackageRefusalCode::InvalidPackage);
            assert_eq!(
                refusal.locus(),
                Some(&artifact_locus("/lock/dependency_selections/0"))
            );
        }
        other => panic!("expected a repeated identity to refuse, got {other:?}"),
    }
}

/// FR-096-AC-10: each of IR's reader limits
/// the reader can reach, lowered below a real fixture, stops the read with
/// its own kind, the configured bound, IR's counter as actual, and
/// `Locus::Artifact` at the pointer IR reports. The reader's own artifact byte ceiling reports input bytes with
/// no locus.
#[trace("TC-429", "FR-096-AC-10")]
#[trace("TC-720", "FR-255-AC-1")]
#[trace("TC-721", "FR-255-AC-4")]
#[trace("TC-739", "FR-264-AC-4")]
#[test]
fn each_reader_limit_names_its_kind_bound_actual_and_locus() {
    let defaults = V2ReadLimits::fixture();
    let lock = base_lock(vec![]);
    let base = valid_envelope(&lock);
    let (_, two_nodes) = envelope_declaring(&[("pkg::A", "A"), ("pkg::B", "B")]);
    let mut diagnosed = base.clone();
    diagnosed["diagnostics"]["entries"] = json!([{
        "stage": "type_checking",
        "code": "invalid_syntax",
        "cause_tag": "malformed-json",
        "details": [],
        "loci": [],
    }]);
    let mut edged = valid_envelope(&lock);
    let node_id = edged["semantic_graph"]["nodes"][0]["node_id"].clone();
    edged["semantic_graph"]["nodes"][0]["dependencies"] = json!([node_id]);

    let cases = [
        (
            &two_nodes,
            V2ReadLimits {
                nodes: 1,
                ..defaults
            },
            Setting::I2Nodes,
            1,
            2,
            "/semantic_graph/nodes/1",
        ),
        (
            &edged,
            V2ReadLimits {
                edges: 0,
                ..defaults
            },
            Setting::I2Edges,
            0,
            1,
            "/semantic_graph/nodes/0/dependencies/0",
        ),
        (
            &base,
            V2ReadLimits {
                occurrences: 0,
                ..defaults
            },
            Setting::I2Occurrences,
            0,
            1,
            "/source_map/0",
        ),
        (
            &diagnosed,
            V2ReadLimits {
                diagnostics: 0,
                ..defaults
            },
            Setting::I2Diagnostics,
            0,
            1,
            "/diagnostics/entries/0",
        ),
        (
            &base,
            V2ReadLimits {
                work: 0,
                ..defaults
            },
            Setting::I2WorkUnits,
            0,
            1,
            "/semantic_graph/nodes/0/node_id",
        ),
    ];
    for (envelope, limits, setting, bound, actual, pointer) in cases {
        let bytes = fixture_wire_bytes(envelope);
        let outcome = read_v2(
            &bytes,
            identity("pkg"),
            limits,
            &CheckedPackageEvidence::new(),
        );
        let expected = LimitExceeded::new(setting, bound, actual).at(Some(artifact_locus(pointer)));
        assert_eq!(outcome, Read::Limit(expected.clone()), "{setting}");
        assert_eq!(expected.setting(), setting);
        assert_eq!(
            expected.catalog_code(),
            CatalogCode::new("stage_limit_exceeded", setting.kind().catalog_cause())
        );
        // The setting named in the outcome raises that limit, by name.
        let mut raised = limits;
        assert!(fsl_foundation::SettingLimits::set_bound(
            &mut raised,
            setting,
            bound + 1_000_000
        ));
        let rerun = read_v2(
            &bytes,
            identity("pkg"),
            raised,
            &CheckedPackageEvidence::new(),
        );
        assert!(!matches!(rerun, Read::Limit(_)), "{setting}: {rerun:?}");
    }

    let bytes = jcs(&base);
    let outcome = read_v2(
        &bytes,
        identity("pkg"),
        V2ReadLimits {
            artifact_bytes: bytes.len() - 1,
            ..defaults
        },
        &CheckedPackageEvidence::new(),
    );
    let Read::Limit(exceeded) = outcome else {
        panic!("the artifact byte ceiling must stop the read, got {outcome:?}");
    };
    assert_eq!(exceeded.kind(), LimitKind::InputBytes);
    assert_eq!(exceeded.locus(), None);
}

/// FR-255-AC-16 (TC-721): the native storage setting changes only the
/// caller-owned identity-join storage ceiling.
#[trace("FR-255-AC-16", "TC-721")]
#[test]
fn native_join_storage_setting_changes_only_storage() {
    let mut limits = V2ReadLimits::bounded(11);
    let bounds = fsl_foundation::SettingLimits::bounds(&limits);
    let work = bounds
        .iter()
        .find(|(setting, _)| *setting == Setting::I2WorkUnits)
        .expect("work setting is present")
        .1;
    assert!(bounds.contains(&(Setting::I2NativeJoinStorage, 11)));

    assert!(fsl_foundation::SettingLimits::set_bound(
        &mut limits,
        Setting::I2NativeJoinStorage,
        23
    ));
    assert_eq!(limits.storage, 23);
    assert_eq!(limits.work, work);
}

/// FR-255-AC-51: setting strict-read bytes leaves the logical join budget alone.
#[trace("FR-255-AC-51", "TC-721")]
#[test]
fn strict_read_storage_setting_changes_only_read_storage_bytes() {
    let mut limits = V2ReadLimits::bounded(11);
    assert_eq!(
        limits.read_storage_bytes,
        fsl_foundation::DEFAULT_I2_READ_STORAGE_BYTES
    );
    assert!(fsl_foundation::SettingLimits::set_bound(
        &mut limits,
        Setting::I2ReadStorageBytes,
        23
    ));
    assert_eq!(limits.storage, 11);
    assert_eq!(limits.read_storage_bytes, 23);
    let raised = limits.with_read_storage_bytes(0);
    assert_eq!(raised.storage, 11);
    assert_eq!(raised.read_storage_bytes, 0);
}

/// The single `state`/`frame` node of an FSpec `checked-package/v2` fixture.
/// Asserts there is exactly one, rather than silently taking the first of
/// several.
fn frame_node_index(package: &Value) -> usize {
    let mut frames = package["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .enumerate()
        .filter(|(_, node)| node["node_tag"] == "state" && node["semantic_form"] == "frame");
    let (index, _) = frames
        .next()
        .expect("fixture carries exactly one frame node");
    assert!(
        frames.next().is_none(),
        "fixture carries exactly one frame node"
    );
    index
}

/// FR-340: FSL's whole I2 read admits or refuses a `state`/`frame`
/// node's `modifies`/`creates`/`deletes` membership exactly as FSpec's
/// `node-identity-vectors.json` `frame_mutations` record: the closed
/// per-member node-kind eligibility table, the
/// `missing_declaration`/`missing-name` vs
/// `invalid_model_binding`/`malformed-declaration` refusal split, and their
/// precedence over each other and over a canonical-order defect (a
/// meaning-join defect always wins; the lower-keyed of two defective frames
/// is reported over a higher-keyed frame's stronger defect). Each vector
/// replaces `positive-all-families.json`'s own frame node's `dependencies`
/// and body members with its own, adds its `second_frame` node where one is
/// given, and recomputes the envelope's identity the way FR-322's own
/// emitter would. The check runs entirely through the existing I2 dispatch
/// (`read_checked_package_v2` delegates frame-body admission to IR's
/// `frame_defect`, already mapped by `map_refusal_code`); no new admission
/// path is added for it.
///
/// Read at run time from the FSpec checkout. Nothing of FSpec is
/// copied into this repository. Like this file's other FSpec conformance checks,
/// the vectors this covers (including FR-340-AC-1, AC-4 and AC-9: an
/// all-empty frame body, a misordered member array, and the lower-id
/// frame of two defective ones winning) run only when `make conformance` is
/// part of the gate, not under a plain `cargo test`/`make ci`.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn conformance_fr340_frame_mutations_match_fspec_vectors() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let vectors = read_fixture(&directory.join("../node-identity-vectors.json"));
    let mutations = vectors["frame_mutations"]
        .as_array()
        .expect("frame_mutations");
    assert!(
        !mutations.is_empty(),
        "node-identity-vectors.json holds no frame_mutations vector"
    );
    let base = read_fixture(&directory.join("positive-all-families.json"));
    let index = frame_node_index(&base);

    for mutation in mutations {
        let name = mutation["name"].as_str().expect("name");
        let mut candidate = base.clone();
        {
            let node = &mut candidate["semantic_graph"]["nodes"][index];
            node["dependencies"] = mutation["dependencies"].clone();
            node["body"]["modifies"] = mutation["modifies"].clone();
            node["body"]["creates"] = mutation["creates"].clone();
            node["body"]["deletes"] = mutation["deletes"].clone();
            // Vectors that do not exercise the scoped deletes carry none.
            node["body"]["deletes_scoped"] = mutation
                .get("deletes_scoped")
                .cloned()
                .unwrap_or_else(|| json!([]));
        }
        if let Some(second_frame) = mutation.get("second_frame") {
            candidate["semantic_graph"]["nodes"]
                .as_array_mut()
                .expect("nodes")
                .push(second_frame.clone());
            candidate["semantic_graph"]["operand_rows"]
                .as_array_mut()
                .expect("operand rows")
                .push(mutation["second_frame_operand_row"].clone());
        }
        let expected_code = match mutation["expected_code"].as_str().expect("expected_code") {
            "missing_declaration" => CheckedPackageRefusalCode::MissingDeclaration,
            "invalid_model_binding" => CheckedPackageRefusalCode::InvalidModelBinding,
            "invalid_semantic_graph" => CheckedPackageRefusalCode::InvalidSemanticGraph,
            "malformed_wire" => CheckedPackageRefusalCode::MalformedWire,
            other => panic!("{name}: unmapped expected_code {other}"),
        };
        let expected_cause = match mutation["expected_cause"].as_str() {
            Some("missing-name") => Some(CheckedPackageRefusalCause::MissingName),
            Some("malformed-declaration") => Some(CheckedPackageRefusalCause::MalformedDeclaration),
            Some("conflicting-binding") => Some(CheckedPackageRefusalCause::ConflictingBinding),
            None => None,
            Some(other) => panic!("{name}: unmapped expected_cause {other}"),
        };
        let expected_locus = mutation
            .get("expected_locus_node_id")
            .or_else(|| mutation.get("expected_locus"))
            .expect("published structural locus");

        let (_, outcome) = read_fixture_wire(ALL_FAMILIES, &candidate);
        match outcome {
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => {
                assert_eq!(refusal.code, expected_code, "{name}: code ({refusal:?})");
                assert_eq!(refusal.cause, expected_cause, "{name}: cause");
                assert_eq!(
                    refusal
                        .locus
                        .as_ref()
                        .map(|node| serde_json::to_value(node).unwrap()),
                    Some(expected_locus.clone()),
                    "{name}: locus"
                );
            }
            other => panic!("{name}: expected a refusal, got {other:?}"),
        }
    }
    println!(
        "conformance: {} frame-body mutation vectors matched",
        mutations.len()
    );
}

/// FSpec FR-322 "Operand index segments" (TC-233 NI-01..NI-12): each
/// `node-index-vectors.json` case applies its RFC 6902 patch to the raw base.
/// Malformed cases retain their whole-I2 refusal and locus; the published
/// partial-stage controls also check holder-dependent keys, duplicate identity,
/// and insertion preserving original bytes and keys. A schema-invalid
/// operand (a nested `node_id` object, a negative, string or fractional
/// index, an extra or missing member, an index segment in a
/// `dependency_reference` node) is refused within the patched member; an
/// index past the graph, a self-naming node and two nodes naming each other
/// are refused with no cause at the published `node` member.
#[trace(
    "FSpec-TC-233",
    "FSpec-FR-322-AC-278",
    "FSpec-FR-322-AC-279",
    "FSpec-FR-322-AC-280"
)]
#[test]
fn conformance_node_index_vectors_refuse_malformed_wire() {
    let (bounds, storage) = crate::term_scan::deep::limits();
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let proposals = directory.parent().expect("the proposal directory");
    let vectors = read_fixture(&proposals.join("node-index-vectors.json"));
    let fixture = vectors["base"].as_str().expect("a base fixture");
    let base = read_fixture(&proposals.join(fixture));
    let library_fixture = "fixtures/positive-dependency-library.json";
    let library = read_fixture(&proposals.join(library_fixture));
    let admitted_library = admitted_fixture(library_fixture, &library);
    let cases = vectors["cases"].as_array().expect("NI cases");
    assert!(!cases.is_empty(), "node-index-vectors.json holds no case");
    for case in cases {
        let id = &case["id"];
        let expected = case["expected"].as_str().expect("published outcome");
        let mut package = base.clone();
        apply_json_patch(&mut package, &case["patch"]);
        let mut evidence = CheckedPackageEvidence::new();
        supply_fspec_extension_definitions(&mut evidence, &package, &[]);
        for feature in package["lock"]["required_features"].as_array().unwrap() {
            evidence.support_feature(feature.as_str().unwrap());
        }
        evidence
            .insert_dependency_package("test/predicates", admitted_library.clone())
            .expect("the published direct dependency");
        if let Some(supplied) = case["supplied"].as_array() {
            for identity in supplied {
                let identity = identity.as_str().expect("supplied identity");
                if identity != "test/predicates" {
                    evidence
                        .insert_dependency_package(identity, admitted_library.clone())
                        .expect("the additional published supply");
                }
            }
        }
        let outcome = read_v2(
            &fixture_wire_bytes(&package),
            identity(package["name"].as_str().expect("package name")),
            V2ReadLimits::fixture(),
            &evidence,
        );
        if expected == "passes_operand_checks_with_dependency_position" {
            let dependency_node =
                usize::try_from(case["dependency_node"].as_u64().expect("dependency node"))
                    .expect("dependency node position");
            assert!(dependency_node < admitted_library.resolved_graph().nodes.len());
            assert!(
                matches!(&outcome, Read::Verified { .. })
                    || matches!(&outcome, Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) if refusal.code != CheckedPackageRefusalCode::MalformedWire),
                "{id}: dependency operand checks reach semantic admission: {outcome:?}"
            );
            continue;
        }
        if expected == "passes_operand_and_duplicate_checks" || expected == "passes_operand_checks"
        {
            let graph = WireGraph::of_package_value(&package, &bounds, &storage)
                .expect("published operand checks pass");
            let nodes = package["semantic_graph"]["nodes"].as_array().unwrap();
            if expected == "passes_operand_and_duplicate_checks" {
                assert_eq!(nodes[4], nodes[2], "{id}: equal node bytes");
                assert_ne!(
                    graph.keys()[4],
                    graph.keys()[2],
                    "{id}: different held keys"
                );
                assert_eq!(
                    graph
                        .keys()
                        .iter()
                        .collect::<std::collections::BTreeSet<_>>()
                        .len(),
                    nodes.len(),
                    "{id}: no duplicate structural key"
                );
            } else {
                let before =
                    WireGraph::of_package_value(&base, &bounds, &storage).expect("base graph");
                for (old, node) in base["semantic_graph"]["nodes"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .enumerate()
                {
                    assert_eq!(nodes[old + 1], *node, "{id}: original node bytes");
                    assert_eq!(
                        graph.keys()[old + 1],
                        before.keys()[old],
                        "{id}: original structural key"
                    );
                }
                assert_eq!(nodes.len(), before.keys().len() + 2);
            }
            assert!(
                !matches!(&outcome, Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) if refusal.code == CheckedPackageRefusalCode::MalformedWire),
                "{id}: operand checks reach semantic admission: {outcome:?}"
            );
            continue;
        }
        let locus = case["locus"].as_str().expect("a refusal locus");
        if expected == "invalid_semantic_graph" {
            let graph = WireGraph::of_package_value(&package, &bounds, &storage)
                .expect("duplicate keys pass operand checks");
            let duplicate = (1..graph.keys().len())
                .find(|at| graph.keys()[..*at].contains(&graph.keys()[*at]))
                .expect("duplicate structural key");
            assert_eq!(locus, format!("/semantic_graph/nodes/{duplicate}/node_id"));
            assert_timed_refusal(&outcome, expected, None, locus, id);
            continue;
        }
        assert_eq!(expected, "malformed_wire", "{id}: published refusal");
        match case["schema"].as_str().expect("a schema outcome") {
            "invalid" => {
                let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = &outcome else {
                    panic!("{id}: expected malformed_wire, got {outcome:?}");
                };
                assert_eq!(
                    refusal.code,
                    CheckedPackageRefusalCode::MalformedWire,
                    "{id}"
                );
                let pointer = locus_pointer(refusal).unwrap_or_default();
                assert!(pointer.starts_with(locus), "{id}: {pointer} within {locus}");
            }
            "valid" => assert_timed_refusal(&outcome, "malformed_wire", None, locus, id),
            other => panic!("{id}: unknown schema outcome {other}"),
        }
    }
    println!(
        "conformance: {} node-index vector outcomes matched",
        cases.len()
    );
}

/// A `model`/`object_type` node (FR-340's `creates`/`deletes`-eligible, and
/// -- as a `modifies` field entry's `declaration` -- `modifies`-eligible,
/// model member kind), typed by `type_ref`, with the minimal valid
/// empty-`aggregate` body real fixtures use.
fn model_node(label: &str, form: &str, qualified_name: &str, type_ref: &Value) -> Value {
    json!({
        "node_id": node_ref(label),
        "schema_version": "filament.checked-semantic-graph/v2",
        "node_tag": "model",
        "semantic_form": form,
        "semantic_type": type_ref,
        "declaration": {"qualified_name": [qualified_name]},
        "owner": declared_owner(),
        "dependencies": [],
        "body": {"term": "aggregate", "members": []},
    })
}

/// [`graph_node`] with the empty `aggregate` body FSpec's own self-typed
/// scalar types carry: the usual literal body names the node's own id, so the
/// node's derived key would depend on itself and never settle.
fn keyable_type_node(label: &str, export: &str) -> Value {
    let mut node = graph_node(label, export);
    node["semantic_form"] = json!("text");
    node["body"] = json!({"term": "aggregate", "members": []});
    node
}

fn model_graph_node(label: &str, form: &str, qualified_name: &str, type_ref: &Value) -> Value {
    let mut node = model_node(label, form, qualified_name, type_ref);
    node["occurrences"] = json!([{"role": "declaration", "ordinal": 0}]);
    node
}

/// A `state`/`frame` `modifies` entry naming a `relation`/`relationship`
/// node (STD-111's `{kind: "relationship", declaration}` shape).
fn modifies_relationship(declaration: &Value) -> Value {
    json!({"kind": "relationship", "declaration": declaration})
}

/// A `state`/`frame` `modifies` entry naming a field of `declaration`, a
/// `model`/`object_type` or `model`/`record_value_type` node (STD-111's
/// `{kind: "field", declaration, name}` shape).
fn modifies_field(declaration: &Value, name: &str) -> Value {
    json!({"kind": "field", "declaration": declaration, "name": name, "scope": "every-object"})
}

/// A `state`/`frame` node whose `dependencies` and body members are given
/// verbatim.
fn frame_node(
    label: &str,
    type_ref: &Value,
    dependencies: Vec<Value>,
    modifies: Vec<Value>,
    creates: Vec<Value>,
    deletes: Vec<Value>,
) -> Value {
    json!({
        "node_id": node_ref(label),
        "schema_version": "filament.checked-semantic-graph/v2",
        "node_tag": "state",
        "semantic_form": "frame",
        "semantic_type": type_ref,
        "dependencies": dependencies,
        // A `state`/`frame` node's own closed occurrence vocabulary is
        // `generated` (`structural.rs`'s `Frame => CheckedOccurrenceRole::
        // Generated`), not `declaration`.
        "occurrences": [{"role": "generated", "ordinal": 0}],
        "body": {
            "term": "frame",
            "modifies": modifies,
            "creates": creates,
            "deletes": deletes,
            "deletes_scoped": [],
        },
    })
}

/// A source-map entry for a node's own occurrence.
fn source_map_entry_for_node(node_id: &Value, role: &str) -> Value {
    json!({
        "node_id": node_id,
        "role": role,
        "ordinal": 0,
        "regions": [{"source": source_ref("src"), "start": 0, "end": 1}],
    })
}

/// A complete minimal envelope over the supplied nodes.
fn valid_envelope_over(nodes: Vec<Value>) -> Value {
    let mut envelope = valid_envelope(&base_lock(vec![]));
    envelope["source_map"] = nodes_source_map(&nodes);
    envelope["semantic_graph"]["nodes"] = Value::Array(nodes);
    envelope
}

fn nodes_source_map(nodes: &[Value]) -> Value {
    Value::Array(
        nodes
            .iter()
            .map(|node| {
                let role = node["occurrences"][0]["role"].as_str().unwrap();
                source_map_entry_for_node(&node["node_id"], role)
            })
            .collect(),
    )
}

/// A minimal always-run FR-340 frame package with one type, object and frame.
/// Locally constructed; this stands in for the missing FR-340 fixture.
fn frame_fixture(frame_body: impl FnOnce(&Value) -> (Vec<Value>, Vec<Value>, Vec<Value>)) -> Value {
    let type_node = keyable_type_node("pkg::T", "T");
    let type_ref = type_node["node_id"].clone();
    let object_ref = node_ref("pkg::O");
    let (modifies, creates, deletes) = frame_body(&object_ref);
    let object_node = model_graph_node("pkg::O", "object_type", "O", &type_ref);
    let frame = frame_node(
        "pkg::Frame",
        &object_ref,
        vec![object_ref.clone()],
        modifies,
        creates,
        deletes,
    );
    valid_envelope_over(vec![type_node, object_node, frame])
}

fn read_frame_fixture(envelope: &Value) -> Read {
    let (_, outcome) = read_fixture_wire_holding(None, envelope, envelope, &[]);
    outcome
}

/// FR-340: a `state`/`frame` node whose `modifies`/`creates`/`deletes`
/// entries are eligible members of their own declared `dependencies` (a
/// `field` entry naming an `object_type` in `modifies`, and the same
/// `object_type` in `creates`) is admitted through FSL's whole I2 read.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn frame_body_membership_against_dependencies_is_admitted() {
    let envelope = frame_fixture(|object| {
        (
            vec![modifies_field(object, "value")],
            vec![object.clone()],
            vec![],
        )
    });
    let outcome = read_frame_fixture(&envelope);
    assert!(
        matches!(outcome, Read::Verified { .. }),
        "a frame whose modifies/creates entries are both declared dependencies of \
         their own eligible kind must be admitted, got {outcome:?}"
    );
}

/// FR-340: an entry naming a node that no dependency of the frame declares
/// -- here, a node absent from the whole graph -- refuses
/// `missing_declaration`/`missing-name`, located at the offending entry, and
/// this crate's own `V2ReadRefusal::code()` maps that to `Code::
/// MissingDeclaration`. The other half of FR-340-AC-13 (a real node elsewhere
/// in the graph that is simply never declared to this frame) is covered by
/// the `undeclared-entry` vector in
/// `conformance_fr340_frame_mutations_match_fspec_vectors`, not repeated here.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn frame_entry_outside_dependencies_refuses_as_missing_declaration() {
    let field_id = node_ref("pkg::F");
    let type_node = keyable_type_node("pkg::T", "T");
    let type_ref = type_node["node_id"].clone();
    let object_ref = node_ref("pkg::O");
    let object_node = model_graph_node("pkg::O", "object_type", "O", &type_ref);
    // `F` is never declared as a dependency of this frame, only named in
    // `modifies`.
    let frame = frame_node(
        "pkg::Frame",
        &object_ref,
        vec![object_ref.clone()],
        vec![modifies_field(&node_ref("pkg::F"), "value")],
        vec![],
        vec![],
    );
    let envelope = valid_envelope_over(vec![type_node, object_node, frame]);
    let outcome = read_frame_fixture(&envelope);
    match &outcome {
        Read::Refused(outer @ V2ReadRefusal::Envelope { refusal, .. }) => {
            assert_eq!(refusal.code, CheckedPackageRefusalCode::MissingDeclaration);
            assert_eq!(refusal.cause, Some(CheckedPackageRefusalCause::MissingName));
            assert_eq!(
                refusal
                    .locus
                    .as_ref()
                    .map(|node| serde_json::to_value(node).unwrap()),
                Some(field_id.clone())
            );
            assert_eq!(outer.code(), Code::MissingDeclaration);
        }
        other => panic!("expected a missing_declaration refusal, got {other:?}"),
    }
}

/// FR-340: a `modifies` entry claiming the `relationship` kind for a
/// declared dependency whose node kind that kind does not admit (a
/// `model`/`object_type` node, which `relationship` never admits -- only a
/// `relation`/`relationship` node) refuses
/// `invalid_model_binding`/`malformed-declaration`, located at the offending
/// entry, and this crate's own `V2ReadRefusal::code()` maps that to
/// `Code::InvalidModelBinding`.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn frame_entry_of_an_ineligible_kind_refuses_as_invalid_model_binding() {
    let envelope = frame_fixture(|object| {
        // `object` (`model`/`object_type`) is declared, but a `relationship`
        // kind entry admits only a `relation`/`relationship` node, never
        // `model`/`object_type`.
        (vec![modifies_relationship(object)], vec![], vec![])
    });
    let object_id = node_ref("pkg::O");
    let outcome = read_frame_fixture(&envelope);
    match &outcome {
        Read::Refused(outer @ V2ReadRefusal::Envelope { refusal, .. }) => {
            assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidModelBinding);
            assert_eq!(
                refusal.cause,
                Some(CheckedPackageRefusalCause::MalformedDeclaration)
            );
            assert_eq!(
                refusal
                    .locus
                    .as_ref()
                    .map(|node| serde_json::to_value(node).unwrap()),
                Some(object_id.clone())
            );
            assert_eq!(outer.code(), Code::InvalidModelBinding);
        }
        other => panic!("expected an invalid_model_binding refusal, got {other:?}"),
    }
}

/// Runs one vector of `extension-definition-vectors.json`, asserting its
/// `expected` result: admitted, or `unknown_required_capability` with the
/// vector's code, no cause, `locus` and `document_pointer`.
fn assert_extension_vector(directory: &std::path::Path, vector: &Value) {
    let id = vector["id"].as_str().unwrap();
    let fixture = vector["fixture"].as_str().unwrap();
    let envelope = read_fixture(&directory.join(fixture));
    let withheld: Vec<CheckedArtifactRef> =
        serde_json::from_value(vector["withheld"].clone()).expect("withheld refs");
    let outcome = read_fixture_wire_withholding(fixture, &envelope, &withheld).1;
    let expected = &vector["expected"];
    match (expected["result"].as_str().unwrap(), outcome) {
        ("admitted", Read::Verified { .. }) => {}
        ("refused", Read::Refused(V2ReadRefusal::Envelope { refusal, locus })) => {
            assert_eq!(
                serde_json::to_value(&refusal.code).unwrap(),
                expected["code"],
                "{id}"
            );
            assert_eq!(refusal.cause, None, "{id}");
            let node = refusal
                .locus
                .as_ref()
                .unwrap_or_else(|| panic!("{id}: no locus"));
            assert_eq!(
                serde_json::to_value(node).unwrap(),
                expected["locus"],
                "{id}"
            );
            let pointer = expected["document_pointer"].as_str().unwrap();
            assert_eq!(
                refusal.document_pointer.as_ref().map(|p| p.as_str()),
                Some(pointer),
                "{id}"
            );
            assert!(
                matches!(locus.as_deref(), Some(Locus::Artifact { pointer: at, .. })
                    if at.as_str() == pointer),
                "{id}: {locus:?}"
            );
        }
        (_, other) => panic!("{id}: expected {expected}, got {other:?}"),
    }
}

/// FSpec's `extension-definition-vectors.json` (XD-01..04, TC-951 X19):
/// the published extension fixtures read with every published definition
/// held are admitted, and read with the `retention` definition withheld
/// refuse `unknown_required_capability` with no cause, at the vector's node
/// `locus` and `document_pointer`. A refusal returns no package, so the
/// lock, source map and node are unchanged by construction (X05).
///
/// Read from the FSpec checkout.
#[trace("FSpec-FR-469-AC-10", "FSpec-FR-469-AC-3", "FSpec-TC-951")]
#[test]
fn extension_definition_vectors_xd_01_to_04() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let package_dir = directory.join("..");
    let file = read_fixture(&package_dir.join("extension-definition-vectors.json"));
    assert_eq!(
        file["definitions"], "extension-definitions.json",
        "the vectors name the definitions file the loader reads"
    );
    let vectors = file["vectors"].as_array().expect("vectors");
    assert!(!vectors.is_empty());
    for vector in vectors {
        assert_extension_vector(&package_dir, vector);
    }
}

/// TC-951 X06: with the `retention` entry removed from
/// `lock.definition_selections`, a reader that holds the definition and one
/// that does not both refuse `missing_declaration`/`missing-selection` at
/// `/semantic_graph/nodes/{i}/body/definition`, before the held check.
///
/// Read from the FSpec checkout.
#[trace("FSpec-FR-469-AC-3", "FSpec-TC-951")]
#[test]
fn extension_definition_absent_from_selections_refuses_missing_selection() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let fixture = "fixtures/positive-extension-nodes.json";
    let original = read_fixture(&directory.join("positive-extension-nodes.json"));
    let mut mutated = original.clone();
    {
        let pointer = "/lock/definition_selections";
        let rows = mutated
            .pointer_mut(pointer)
            .and_then(Value::as_array_mut)
            .expect("definition_selections");
        let before = rows.len();
        rows.retain(|row| row["identity"] != "retention");
        assert_eq!(rows.len(), before - 1, "the fixture selects retention once");
    }
    let index = mutated["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["node_tag"] == "extension")
        .expect("the fixture carries an extension node");
    let held = CheckedArtifactRef {
        authority: "example".into(),
        identity: "retention".into(),
    };
    // The first reader holds `retention` (its selection source is the
    // original lock); the second holds nothing of it.
    for (holds, outcome) in [
        (
            true,
            read_fixture_wire_holding(Some(fixture), &mutated, &original, &[]).1,
        ),
        (
            false,
            read_fixture_wire_withholding(fixture, &mutated, &[held]).1,
        ),
    ] {
        let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = outcome else {
            panic!("holds={holds}: expected a refusal, got {outcome:?}");
        };
        assert_eq!(refusal.code, CheckedPackageRefusalCode::MissingDeclaration);
        assert_eq!(
            refusal.cause,
            Some(CheckedPackageRefusalCause::MissingSelection),
            "holds={holds}"
        );
        assert_eq!(
            locus_pointer(&refusal),
            Some(format!("/semantic_graph/nodes/{index}/body/definition")),
            "holds={holds}"
        );
    }
}

/// TC-951 X18: `extension-definitions.json` meets its schema, holds one
/// entry per reference in reference (UTF-8 byte) order, and pairs each
/// grammar production with a typed-node entry of the same keyword whose
/// clause names are the production's clauses.
///
/// Read from the FSpec checkout.
#[trace("FSpec-FR-469-AC-9", "FSpec-TC-951")]
#[test]
fn published_extension_definitions_conform_to_their_schema_and_pairing() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let package_dir = directory.join("..");
    let file = read_fixture(&package_dir.join("extension-definitions.json"));
    let schema = read_fixture(&package_dir.join("extension-definitions.schema.json"));
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the schema compiles");
    if let Err(errors) = compiled.validate(&file) {
        let errors: Vec<_> = errors.map(|error| error.to_string()).collect();
        panic!("extension-definitions.json violates its schema: {errors:?}");
    }
    let entries = file["definitions"].as_array().unwrap();
    assert!(!entries.is_empty());
    let references: Vec<(&str, &str)> = entries
        .iter()
        .map(|entry| {
            (
                entry["reference"]["authority"].as_str().unwrap(),
                entry["reference"]["identity"].as_str().unwrap(),
            )
        })
        .collect();
    assert!(
        references.windows(2).all(|pair| pair[0] < pair[1]),
        "one entry per reference, in reference order: {references:?}"
    );
    for entry in entries {
        let productions = entry["definition"]["grammar_schema"]["productions"]
            .as_array()
            .unwrap();
        let nodes = entry["definition"]["typed_node_schema"]["nodes"]
            .as_array()
            .unwrap();
        for production in productions {
            let node = nodes
                .iter()
                .find(|node| node["keyword"] == production["keyword"])
                .unwrap_or_else(|| panic!("no node entry for {}", production["keyword"]));
            let names: Vec<_> = node["clauses"]
                .as_array()
                .unwrap()
                .iter()
                .map(|clause| clause["name"].clone())
                .collect();
            assert_eq!(
                &names,
                production["clauses"].as_array().unwrap(),
                "{}",
                production["keyword"]
            );
        }
    }
}

/// IR FR-038-AC-292: a `wrong_snapshot` envelope (a `choice`/`repeat` decision
/// reading a fact outside its role's visible set) reaches FSL as the typed
/// `wrong_snapshot` code, not as a generic invalid package.
#[test]
fn an_ir_wrong_snapshot_refusal_maps_to_the_wrong_snapshot_code() {
    use filament_contract_model::CheckedPackageRefusalCode as Ir;
    for (ir, fsl) in [
        (Ir::WrongSnapshot, Code::WrongSnapshot),
        (Ir::IllTyped, Code::IllTyped),
        (Ir::InvalidPackage, Code::InvalidPackage),
    ] {
        assert_eq!(crate::checked_package_refusal_code(ir), fsl);
    }
}

/// Write the published proposal files into a temporary directory for reader tests.
pub(crate) fn fspec_directory() -> tempfile::TempDir {
    let directory = tempfile::tempdir().expect("a temporary FSpec view is available");
    for (path, bytes) in filament_specification::published_files("proposals/") {
        let target = directory.path().join(path);
        std::fs::create_dir_all(target.parent().expect("published file has a parent"))
            .expect("temporary FSpec directories are writable");
        std::fs::write(target, bytes).expect("temporary FSpec files are writable");
    }
    directory
}

/// The primary location's pointer of an IR refusal, if it has one.
pub(super) fn locus_pointer(
    refusal: &filament_contract_model::CheckedPackageRefusal,
) -> Option<String> {
    refusal
        .loci
        .first()
        .and_then(|location| location.path.as_ref())
        .map(|path| path.as_str().to_owned())
}
