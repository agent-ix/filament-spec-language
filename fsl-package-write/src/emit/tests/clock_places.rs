// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230-AC-49/AC-50 (TC-685 step 33), FSpec FR-322-AC-148..150: a dense
//! model's clock places reach S4 as template `clock_place` nodes, one for
//! each path, whose slot steps carry the symbolic element selector.

use super::admission_corpus::config_version_unit;
use super::*;
use crate::emit::timed_models_of;
use crate::read::{read_checked_package_v2, TimedModelNodes};
use filament_contract_model::CheckedPackageEvidence;
use filament_semantic_value::checking::CheckMode;

/// ConfigVersion with the clock `x: Clock` and the clock collection `s:
/// Sequence<Clock>[0, 3]`.
fn clocked_document() -> Vec<u8> {
    clocked_document_with(true)
}

/// ConfigVersion with the clock `x: Clock`, and `s: Sequence<Clock>[0, 3]`
/// when `collection` holds.
pub(super) fn clocked_document_with(collection: bool) -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(config_version_unit::DOMAIN_PACKAGE.as_bytes())
            .expect("the fixture is JSON");
    let config = &mut document["types"][1];
    let template = config["fields"][0].clone();
    let field = |name: &str, lower: u64, upper: u64, ordered: bool, unique: bool| {
        let identity = format!("ix://example/config-version/ConfigVersion/{name}");
        let mut field = template.clone();
        field["identity"] = json!(identity);
        field["name"] = json!(name);
        field["typeRef"] = json!("ix://filament/native/Clock");
        field["multiplicity"] =
            json!({"lower": lower, "upper": upper, "ordered": ordered, "unique": unique});
        field["origin"]["generated"]["generatorIdentity"] = json!(identity);
        field["origin"]["generated"]["inputIdentities"] = json!([identity]);
        field
    };
    let fields = config["fields"].as_array_mut().expect("fields");
    fields.push(field("x", 1, 1, false, true));
    if collection {
        fields.push(field("s", 0, 3, true, false));
    }
    crate::emit::tests::wire_bytes(&document).expect("the fixture stays JSON")
}

/// FR-088-AC-13 / TC-2360: a source record type reached from a timed source
/// object keeps one structural identity across the clock place, record row,
/// and next declaring type.
#[trace("FR-088-AC-13", "TC-2360")]
#[test]
fn emitted_source_place_member_type_matches_its_target_node_identity() {
    let (bounds, storage) = crate::emit::tests::execution();
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile P = \"filament.temporal.complete/v1\";\n\
        dimension Time; unit ms : Time = rational(1, 1); time Order dense unit ms;\n\
        record W { c: Clock; }\n\
        record Wrapper { w: W; }\n\
        object Order { nested: Wrapper; }\n";
    let packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>())
        .expect("the package input is empty");
    let declarations = assemble_with_models(source.as_bytes(), &packages)
        .expect("the source clock place assembles");
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the source checks: {refusals:?}"));
    let normalization =
        fsl_semantics::check::source_declarations_from_graph(&graph, &bounds, &storage)
            .unwrap()
            .expect("checked declaration provenance");
    let source_clock = graph
        .checked()
        .timed_models()
        .first()
        .expect("source timed model")
        .clocks()
        .first()
        .expect("nested clock");
    let source_clock_facts = graph
        .timed_model_facts()
        .first()
        .and_then(|facts| facts.clock(0))
        .expect("nested clock facts");
    let source_rows: Vec<_> = source_clock_facts
        .resolved_path()
        .iter()
        .map(|row| {
            (
                normalization.text(&row.declaring_type),
                normalization
                    .member(&row.declaring_type, &row.member_identity)
                    .expect("member resolved in its declaring row"),
                normalization.text(&row.member_type),
            )
        })
        .collect();
    let source_template = normalization
        .clock_template_rows(
            source_clock.path(),
            source_clock_facts.resolved_path(),
            &bounds,
            &storage,
        )
        .expect("actual source path retains original declaration scopes");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the source emits");
    let wire = wire(&emission);
    let order = nodes(&wire)
        .iter()
        .find(|node| {
            node["node_tag"] == "model"
                && node["semantic_form"] == "object_type"
                && node["declaration"]["qualified_name"] == json!(["Order"])
        })
        .expect("the source Order node");
    assert_eq!(order["owner"]["kind"], "source");
    let source_owner = order["owner"]["identity"]
        .as_str()
        .expect("the SourceOwner identity");
    let wrapper_w_identity = format!("ix://{source_owner}/Wrapper/w");

    let wrapper = emission
        .selected_source_record_rows()
        .iter()
        .find(|row| {
            row.qualified_declaration.len() == 1
                && row.qualified_declaration[0].as_ref() == "Wrapper"
        })
        .expect("the source record row for Wrapper");
    let wrapper_w = wrapper
        .members
        .iter()
        .find(|member| member.original_member_identity.as_ref() == "w")
        .expect("Wrapper.w's record field row");
    let target_node = serde_json::to_value(&wrapper_w.type_node).expect("the type node serializes");
    let package_name = target_node["package"].as_str().expect("node package");
    let path = target_node["path"]
        .as_array()
        .expect("node path")
        .iter()
        .map(|segment| serde_json::to_string(segment).expect("a path segment serializes"))
        .collect::<Vec<_>>()
        .join(",");
    let ordinal = target_node["ordinal"].as_u64().expect("node ordinal");
    let checked_target_identity = format!("{package_name}:[{path},]:{ordinal}");
    assert_eq!(checked_target_identity, "pkg:[\"W\",]:0");
    let target_identity = format!("ix://{source_owner}/W");
    assert_eq!(source_rows.last().expect("W.c row").0, target_identity);
    assert_eq!(
        source_rows.last().expect("W.c row").1,
        format!("{target_identity}/c")
    );
    assert_eq!(
        source_rows.last().expect("W.c row").2,
        "ix://filament/native/Clock"
    );

    let place = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "clock_place")
        .find(|place| {
            steps(member(&place["body"], "resolved_path"))
                .iter()
                .any(|step| {
                    step.iter().any(|(name, value)| {
                        name == "member_identity" && value == &wrapper_w_identity
                    })
                })
        })
        .expect("the clock place through Order.nested.Wrapper.w");
    let rows = steps(member(&place["body"], "resolved_path"));
    let row_value = |row: &[(String, String)], name: &str| {
        row.iter()
            .find_map(|(member, value)| (member == name).then_some(value.clone()))
            .expect("resolved path member")
    };
    let place_wrapper_field = rows
        .iter()
        .find(|row| row_value(row, "member_identity") == wrapper_w_identity)
        .expect("Wrapper.w timed path row");
    let next_type = rows
        .iter()
        .find(|row| row_value(row, "declaring_type") == target_identity)
        .expect("the next row declares W");
    assert_eq!(
        row_value(place_wrapper_field, "member_type"),
        target_identity
    );
    assert_eq!(
        row_value(place_wrapper_field, "member_type"),
        row_value(next_type, "declaring_type")
    );
    assert!(!target_identity.contains("resolved:"));
    assert!(!target_identity.contains("Composite("));
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = super::read_back(&emission)
    else {
        panic!("the actual emitted source declarations admit");
    };
    let bare = crate::BarePackage::new(&admitted);
    let declarations = bare
        .clock_declarations(&bounds, &storage)
        .expect("sealed declaration context");
    let [timed] = timed_models.as_slice() else {
        panic!("one admitted timed model");
    };
    let [place] = timed.clock_places.as_slice() else {
        panic!("one admitted nested clock path");
    };
    assert_eq!(
        declarations
            .clock_template(place, &bounds, &storage)
            .expect("admitted path normalizes"),
        source_template,
        "source and bare typed paths retain exactly the same declaration scopes",
    );
    let original = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.declaration.as_ref().is_some_and(|declaration| {
                declaration
                    .qualified_name
                    .iter()
                    .map(|part| part.as_ref())
                    .eq(["W"])
            })
        })
        .expect("the admitted original W declaration");
    let key = bare
        .node_key(&original.node_id, &bounds, &storage)
        .unwrap()
        .expect("actual admitted key");
    let Some(fsl_semantics::model::clock_reference::identity::DeclarationScope::Source {
        authority,
        identity,
        declaration,
    }) = declarations.scope(&key)
    else {
        panic!("the bare route retains SourceOwner rather than model scope");
    };
    assert_eq!(identity, source_owner);
    assert_eq!(declaration, &target_identity);
    assert_eq!(
        authority,
        order["owner"]["authority"]
            .as_str()
            .expect("source authority")
    );
}

/// The actual checked and read-back declarations preserve optional Clocks,
/// positional bounds, tuple positions and union tags in the same full path.
#[trace("FR-230-AC-49", "TC-3084")]
#[test]
fn source_and_bare_clock_templates_preserve_optional_indexed_tuple_and_case_paths() {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::model::clock_reference::identity::{
        CarrierLayer, CollectionKind, PathEntry,
    };

    // Optional Clock fields use the admitted Model definition, whose
    // presence/multiplicity are authoritative. Source-owned aggregate
    // paths exercise the independently admitted record/tuple/union shapes.
    let mut document: Value = serde_json::from_slice(&clocked_document_with(false))
        .expect("the checked Model fixture is JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let optional = fields
        .iter_mut()
        .find(|field| field["name"] == "x")
        .expect("x");
    optional["presence"] = json!("optional");
    let mut sequence = optional.clone();
    sequence["identity"] = json!("ix://example/config-version/ConfigVersion/q");
    sequence["name"] = json!("q");
    sequence["origin"]["generated"]["generatorIdentity"] = sequence["identity"].clone();
    sequence["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    fields.push(sequence);
    let document = serde_json::to_vec(&document).expect("JSON");
    let packages =
        crate::emit::tests::model_input([document.as_slice()]).expect("actual Model input");
    let source_only = "language \"ix:native\" edition \"1-draft\";\n\
         profile T = \"filament.temporal.complete/v1\";\n\
         dimension Time; unit ms : Time = rational(1, 1);\n\
         record W { c: Clock; }\n\
         type AW = W; tuple Pair(AW, Clock);\n\
         union U { armed(Clock), idle }\n\
         object Order { pair: Pair; u: U; }\n\
         time Order dense unit ms;\n";
    let source_packages = crate::emit::tests::model_input(std::iter::empty::<&[u8]>())
        .expect("actual source-only input");
    // QSL-2768 separately owns convergence of two time-source declarations.
    // Each route/path oracle here uses its own complete admitted package.
    let cases = [
        (clocked_unit(""), packages),
        (source_only.to_owned(), source_packages),
    ];
    let mut all_templates = Vec::new();
    for (source, packages) in cases {
        let graph = assemble_with_models(source.as_bytes(), &packages)
            .expect("Model and source declarations assemble")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("declarations check: {refusals:?}"));
        let declarations =
            fsl_semantics::check::source_declarations_from_graph(&graph, &bounds, &storage)
                .unwrap()
                .expect("actual source provenance");
        let mut source_templates = graph
            .checked()
            .timed_models()
            .iter()
            .zip(graph.timed_model_facts())
            .flat_map(|(timed, facts)| timed.clocks().iter().zip(facts.clocks()))
            .map(|(clock, facts)| {
                declarations
                    .clock_template_rows(clock.path(), facts.resolved_path(), &bounds, &storage)
                    .expect("source clock normalizes")
            })
            .collect::<Vec<_>>();

        let source_table = graph.clock_declaration_table().clone();
        let emission = emit_checked(&CheckedPackage::link(graph)).expect("source emits");
        let mut evidence = super::read_evidence(&emission);
        for (identity, document) in packages.iter() {
            evidence
                .insert_domain_package_document(identity.clone(), document.to_json_bytes())
                .expect("the actual selected Model document is supplied once");
        }
        let admitted = read_checked_package_v2(
            emission.package().bytes(),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        )
        .unwrap_or_else(|refusal| panic!("actual emitted package admits: {refusal:?}"))
        .into_value()
        .admitted;
        let timed_models = TimedModelNodes::from_admitted(&admitted, &bounds, &storage)
            .expect("actual admitted timed declarations");
        let declarations = crate::BarePackage::new(&admitted)
            .clock_declarations(&bounds, &storage)
            .expect("admitted declaration provenance");
        let bare_table = declarations
            .table(&timed_models, &bounds, &storage)
            .expect("atomic admitted place table");
        assert_eq!(
            source_table.entries().collect::<Vec<_>>(),
            bare_table.entries().collect::<Vec<_>>(),
            "both routes retain the same complete original member chains"
        );
        let mut bare_templates = timed_models
            .iter()
            .flat_map(|timed| timed.clock_places.iter())
            .map(|place| {
                declarations
                    .clock_template(place, &bounds, &storage)
                    .expect("bare clock normalizes")
            })
            .collect::<Vec<_>>();
        source_templates.sort();
        bare_templates.sort();
        assert_eq!(bare_templates, source_templates);
        all_templates.extend(source_templates);
    }
    assert_eq!(all_templates.len(), 5);
    assert!(all_templates.iter().any(|template| matches!(template.path.as_slice(), [PathEntry::Field { carrier, .. }, PathEntry::Option] if carrier.layers == [CarrierLayer::Option])));
    assert!(all_templates.iter().any(|template| matches!(template.path.as_slice(), [PathEntry::Field { .. }, PathEntry::Collection { shape, .. }, PathEntry::Option] if shape.kind == CollectionKind::Sequence && shape.minimum.as_str() == "0" && shape.maximum.as_ref().map(|bound| bound.as_str()) == Some("2"))));
    assert!(all_templates.iter().any(|template| matches!(template.path.as_slice(), [PathEntry::Field { .. }, PathEntry::Tuple { position, .. }, PathEntry::Field { .. }] if position.as_str() == "0")));
    assert!(all_templates.iter().any(|template| matches!(template.path.as_slice(), [PathEntry::Field { .. }, PathEntry::Tuple { position, .. }] if position.as_str() == "1")));
    assert!(all_templates.iter().any(|template| matches!(template.path.as_slice(), [PathEntry::Field { .. }, PathEntry::Case { name, .. }] if name == "armed")));
}

/// The unit selecting [`clocked_document`] under a dense time source, with
/// `body` after it.
pub(super) fn clocked_unit(body: &str) -> String {
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n",
    );
    format!(
        "{unit}dimension Time;\nunit ms : Time = rational(1, 1);\ntime Config dense unit ms;\n{body}"
    )
}

/// The member `name` of the aggregate body `node`.
pub(super) fn member<'v>(node: &'v Value, name: &str) -> &'v Value {
    &node["members"]
        .as_array()
        .expect("an aggregate")
        .iter()
        .find(|member| member["name"] == name)
        .unwrap_or_else(|| panic!("member {name}"))["value"]
}

/// Each step of an aggregate path, its literal members by name and a
/// reference member as `ref:<node id>`.
fn steps(path: &Value) -> Vec<Vec<(String, String)>> {
    path["members"]
        .as_array()
        .expect("a path")
        .iter()
        .map(|step| {
            step["members"]
                .as_array()
                .expect("a step")
                .iter()
                .map(|member| {
                    let value = &member["value"];
                    let shown = match value["term"].as_str() {
                        Some("reference") => format!("ref:{}", value["target"]),
                        _ => match &value["value"] {
                            Value::String(text) => text.clone(),
                            other => other.to_string(),
                        },
                    };
                    (
                        member["name"].as_str().unwrap_or_default().to_owned(),
                        shown,
                    )
                })
                .collect()
        })
        .collect()
}

/// FR-230-AC-49 (TC-685 step 33), FSpec FR-322-AC-148/149: `x: Clock` and
/// `s: Sequence<Clock>[0, 3]` emit one `clock_place` each. The place of `s`
/// is the template of every slot: its path is `field(s)`, `slot(sequence,
/// <Integer type node>, 0, 3)`, with the symbolic selector a reference to
/// the emitted Integer scalar node and no index. Each `resolved_path` row
/// names its declaring type, member and type, the collection row its kind
/// and bounds, the slot row `Sequence<ix://filament/native/Clock>[slot]`. A
/// place is exactly `model`, `path` and `resolved_path` (FSpec
/// FR-322-AC-261), and the root lists both places.
#[trace("TC-685")]
#[test]
fn a_clock_collection_emits_one_template_place() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = clocked_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let graph = assemble_with_models(clocked_unit("").as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("a model of clocks alone checks: {refusals:?}"));
    let integer = fsl_semantics::check::builtin_integer_type_key(
        graph.checked().package_name(),
        &bounds,
        &storage,
    )
    .expect("the built-in integer key");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    assert!(
        nodes(&wire)
            .iter()
            .any(|node| fsl_foundation::node_wire::node_key_from_json(
                &node["node_id"],
                &bounds,
                &storage
            )
            .as_ref()
                == Ok(&integer)
                && node["node_tag"] == "scalar_type"
                && node["semantic_form"] == "integer"),
        "the selector's Integer type node is in the graph"
    );
    let places: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "clock_place")
        .collect();
    let path_of = |place: &Value| steps(member(&place["body"], "path"));
    let field = |name: &str| {
        vec![
            ("kind".to_owned(), "field".to_owned()),
            ("name".to_owned(), name.to_owned()),
        ]
    };
    let collection = places
        .iter()
        .copied()
        .find(|place| path_of(place).len() == 2)
        .expect("the place of s");
    assert_eq!(
        path_of(collection),
        [
            field("s"),
            vec![
                ("kind".to_owned(), "slot".to_owned()),
                ("collection".to_owned(), "sequence".to_owned()),
                (
                    "selector".to_owned(),
                    format!(
                        "ref:{}",
                        fsl_foundation::node_wire::node_key_to_json(&integer, &bounds, &storage)
                            .expect("a structural key")
                    )
                ),
                ("minimum".to_owned(), "0".to_owned()),
                ("maximum".to_owned(), "3".to_owned()),
            ],
        ]
    );
    let rows = steps(member(&collection["body"], "resolved_path"));
    let row = |values: [&str; 7]| {
        [
            "path_step",
            "declaring_type",
            "member_identity",
            "member_type",
            "collection_kind",
            "minimum",
            "maximum",
        ]
        .into_iter()
        .zip(values)
        .map(|(name, value)| (name.to_owned(), value.to_owned()))
        .collect::<Vec<_>>()
    };
    assert_eq!(
        rows,
        [
            row([
                "0",
                "ix://example/config-version/ConfigVersion",
                "ix://example/config-version/ConfigVersion/s",
                "Sequence<ix://filament/native/Clock>",
                "sequence",
                "0",
                "3",
            ]),
            row([
                "1",
                "ix://filament/native/Clock",
                "Sequence<ix://filament/native/Clock>[slot]",
                "ix://filament/native/Clock",
                "none",
                "",
                "",
            ]),
        ]
    );
    let single = places
        .iter()
        .copied()
        .find(|place| path_of(place).len() == 1)
        .expect("the place of x");
    assert_eq!(path_of(single), [field("x")]);
    for place in &places {
        assert_eq!(
            place["body"]["members"]
                .as_array()
                .expect("a place body")
                .iter()
                .map(|member| member["name"].as_str().unwrap_or_default())
                .collect::<Vec<_>>(),
            ["model", "path", "resolved_path"]
        );
    }
    let [root] = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one emitted timed root");
    };
    let mut listed: Vec<&Value> = member(&root["body"], "clock_places")["members"]
        .as_array()
        .expect("clock_places")
        .iter()
        .map(|reference| &reference["target"])
        .collect();
    let mut emitted: Vec<&Value> = places.iter().map(|place| &place["node_id"]).collect();
    listed.sort_by_key(|digest| digest.to_string());
    emitted.sort_by_key(|digest| digest.to_string());
    assert_eq!(listed, emitted);
    assert_eq!(listed.len(), 2);
}

/// The emitted package over `document` with no further unit text, read back
/// through I2 into its typed timed models.
fn read_back(document: &[u8]) -> Result<Vec<TimedModelNodes>, String> {
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let graph = assemble_with_models(clocked_unit("").as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("a model of clocks alone checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document), document.to_vec())
        .expect("a fresh evidence key");
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .map_err(|failure| format!("{failure:?}"))?;
    TimedModelNodes::from_admitted(&read.into_value().admitted, &bounds, &storage)
        .map_err(|error| error.to_string())
}

/// FSpec FR-322 "Timed-model nodes" read-back: the template place of `x:
/// Clock`, with its `resolved_path` row and empty `guards`, is admitted by
/// I2 and reconstructed.
#[trace("TC-685")]
#[test]
fn a_clock_place_reads_back() {
    let typed = read_back(&clocked_document_with(false))
        .unwrap_or_else(|failure| panic!("the I2 read admits the place: {failure}"));
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    let [place] = timed.clock_places.as_slice() else {
        panic!("one place reads back");
    };
    assert_eq!(
        place.path,
        [crate::read::ClockPathStep::Field("x".to_owned())]
    );
}

/// Canonical reference fields and their data reads/writes retain the one
/// clock_reference scalar, including ordinary presence and sequence wrappers.
#[trace("TC-3084", "FR-1040-AC-8", "FSpec-FR-154-AC-53")]
#[test]
fn clock_reference_fields_emit_and_read_back_as_data() {
    let (package, document) = clock_reference_field_package();
    let emission = emit_checked(&package).expect("emits");
    let wire = wire(&emission);
    assert!(!emission.equality_producer_identity_rows().is_empty());
    for row in emission.equality_producer_identity_rows() {
        assert!(nodes(&wire)
            .iter()
            .any(|node| node["node_id"]
                == serde_json::to_value(row.checked_node()).expect("node id")));
        assert_eq!(row.source_map_entry().node_id, *row.checked_node());
        assert!(wire["checked_term_data"]["equality_decisions"]
            .as_array()
            .expect("equality decisions")
            .iter()
            .any(|decision| decision["application"]
                == serde_json::to_value(row.checked_node()).expect("application id")));
    }
    clock_reference_field_readback(document, emission, &wire);
}

fn clock_reference_field_package() -> (CheckedPackage, Vec<u8>) {
    let mut document: Value = serde_json::from_slice(&clocked_document_with(false)).expect("JSON");
    let identity = "ix://example/config-version/ClockRef";
    document["types"].as_array_mut().expect("types").push(json!({
        "identity": identity, "displayName": "ClockRef", "kind": "reference",
        "target": "ix://filament/native/Clock", "roles": [], "constraints": [],
        "extensions": [], "unknownPolicy": "reject", "origin": {"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0", "inputIdentities": [identity],
        }},
    }));
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let template = fields[0].clone();
    for (name, optional, sequence) in [
        ("r", false, false),
        ("optional", true, false),
        ("refs", false, true),
    ] {
        let mut field = template.clone();
        let key = format!("ix://example/config-version/ConfigVersion/{name}");
        field["identity"] = json!(key);
        field["name"] = json!(name);
        field["typeRef"] = json!(identity);
        field["presence"] = json!(if optional { "optional" } else { "required" });
        field["multiplicity"] = if sequence {
            json!({"lower": 0, "upper": 3, "ordered": true, "unique": false})
        } else {
            json!({"lower": 1, "upper": 1, "ordered": false, "unique": true})
        };
        field["origin"]["generated"]["generatorIdentity"] = json!(key);
        field["origin"]["generated"]["inputIdentities"] = json!([key]);
        fields.push(field);
    }
    document["types"][1]["operations"][0]["frame"]["modifies"]
        .as_array_mut()
        .expect("frame")
        .push(json!("ix://example/config-version/ConfigVersion/r"));
    let document = wire_bytes(&document).expect("JSON");
    let packages = crate::emit::tests::model_input([document.as_slice()]).expect("input");
    let unit = clocked_unit(
        "post Point using v on Config::ConfigVersion::attemptUpdate { self.r = ref(self.x) }\n\
        invariant Read using v on Config::ConfigVersion at current { present(self.optional) implies value(self.optional) = self.r }\n\
        invariant Size using v on Config::ConfigVersion at current { size(self.refs) <= 3 }\n",
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("data fields check: {refusals:?}"));
    (CheckedPackage::link(graph), document)
}

/// A timed substitution authorizes only its exact original producer key.
#[trace("TC-3084", "FR-1040-AC-8")]
#[test]
fn a_rekeyed_clock_equality_still_requires_its_exact_producer_identity() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (package, _) = clock_reference_field_package();
    let emission = emit_checked(&package).expect("timed equality emits after rekeying");
    let rows = emission.equality_producer_identity_rows();
    assert!(!rows.is_empty(), "the source records equality producers");
    let wire = wire(&emission);
    let written = WireGraph::of_package_value(&wire, &bounds, &storage).expect("written graph");
    let final_ids: HashMap<_, _> = rows
        .iter()
        .map(|row| {
            let value = serde_json::to_value(row.checked_node()).expect("node id");
            (
                written
                    .key_of_value(&value, &bounds, &storage)
                    .expect("final key"),
                row.checked_node().clone(),
            )
        })
        .collect();
    assert!(
        rows.iter()
            .any(|row| !final_ids.contains_key(row.application())),
        "a timed equality's original key was replaced"
    );
    let mut ids: HashMap<_, _> = rows
        .iter()
        .map(|row| (row.application().clone(), row.checked_node().clone()))
        .collect();
    let source_map: Vec<_> = rows
        .iter()
        .map(|row| row.source_map_entry().clone())
        .collect();
    assert!(matches!(
        equality_producer_emission_rows(
            package.checker_record(),
            &final_ids,
            &source_map,
            &bounds,
            &storage
        ),
        Err(EmitRefusal::MissingEqualityIdentityContext { .. })
    ));
    assert!(equality_producer_emission_rows(
        package.checker_record(),
        &ids,
        &source_map,
        &bounds,
        &storage
    )
    .is_ok());
    ids.remove(rows[0].application());
    assert!(matches!(
        equality_producer_emission_rows(
            package.checker_record(),
            &ids,
            &source_map,
            &bounds,
            &storage
        ),
        Err(EmitRefusal::MissingEqualityIdentityContext { .. })
    ));
}

fn clock_reference_field_readback(document: Vec<u8>, emission: Emission, wire: &Value) {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::{CheckedCollectionKind, CheckedMemberType};
    let scalars: Vec<_> = nodes(wire)
        .iter()
        .filter(|node| {
            node["node_tag"] == "scalar_type" && node["semantic_form"] == "clock_reference"
        })
        .collect();
    let [scalar] = scalars.as_slice() else {
        panic!("one clock_reference scalar: {scalars:?}")
    };
    let refs: Vec<_> = nodes(wire)
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.clock_reference.ref")
        .collect();
    let [reference] = refs.as_slice() else {
        panic!("one data write reference: {refs:?}")
    };
    assert_eq!(reference["semantic_type"], scalar["node_id"]);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"]
        .as_array()
        .expect("features")
    {
        evidence.support_feature(feature.as_str().expect("feature"));
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("evidence");
    let admitted = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("IR admits the actual emitted field types: {failure:?}"))
    .into_value()
    .admitted;
    let object = admitted
        .graph()
        .nodes()
        .find(|node| node.semantic_form().as_ref() == "object_type")
        .expect("object node");
    let fields = admitted
        .model_object_fields(&object.node_id())
        .expect("typed fields");
    assert_eq!(
        fields.field("r").expect("r").member_type(),
        Some(&CheckedMemberType::ClockReference)
    );
    assert_eq!(
        fields.field("optional").expect("optional").member_type(),
        Some(&CheckedMemberType::Option(Box::new(
            CheckedMemberType::ClockReference
        )))
    );
    assert_eq!(
        fields.field("refs").expect("refs").member_type(),
        Some(&CheckedMemberType::Collection {
            kind: CheckedCollectionKind::Sequence,
            element: Box::new(CheckedMemberType::ClockReference),
            bounds: Some((0, 3)),
        })
    );
    assert_eq!(
        TimedModelNodes::from_admitted(&admitted, &bounds, &storage).expect("timed readback")[0]
            .clock_places
            .len(),
        1
    );
}

/// Clock tuple positions and union payloads retain their checked resolved rows.
#[trace(
    "TC-1860",
    "FR-230-AC-63",
    "TC-3321",
    "FR-940-AC-29",
    "FSpec-FR-322-AC-399",
    "FSpec-FR-322-AC-475"
)]
#[test]
fn model_tuple_and_union_clock_places_keep_resolved_rows() {
    use filament_checked::model::timed::ClockPlaceStep as PlaceStep;
    let mut document: Value = serde_json::from_slice(&clocked_document_with(false)).expect("JSON");
    let identity = |name: &str| format!("ix://example/config-version/{name}");
    let origin = |_name: &str| {
        json!({"source": {"sourceIdentity": "ix://example/config-version/spec",
        "path": "model.fspec", "startLine": 1, "startColumn": 1}})
    };
    let typed = |name: &str, kind: &str, extra: Value| {
        let mut ty = json!({"identity": identity(name), "displayName": name,
            "kind": {"module": "test/clock-members", "name": kind},
            "roles": [], "origin": origin(name), "constraints": [],
            "extensions": [], "unknownPolicy": "reject"});
        for (key, value) in extra.as_object().expect("type members") {
            ty[key] = value.clone();
        }
        ty
    };
    let types = document["types"].as_array_mut().expect("types");
    types.push(typed("Slot", "tuple", json!({"positions": [
        {"identity": identity("Slot/p0"), "typeRef": "ix://filament/native/Clock", "origin": origin("Slot/p0")},
        {"identity": identity("Slot/p1"), "typeRef": "ix://filament/native/Integer", "origin": origin("Slot/p1")}
    ]})));
    types.push(typed("Phase", "union", json!({"variants": [
        {"identity": identity("variant/Phase-Armed"), "name": "Armed", "payloadType": "ix://filament/native/Clock", "origin": origin("variant/Phase-Armed")},
        {"identity": identity("variant/Phase-Idle"), "name": "Idle", "origin": origin("variant/Phase-Idle")}
    ]})));
    let fields = types[1]["fields"].as_array_mut().expect("fields");
    let template = fields[0].clone();
    for (name, ty) in [("s", "Slot"), ("p", "Phase")] {
        let mut field = template.clone();
        field["identity"] = json!(identity(&format!("ConfigVersion/{name}")));
        field["name"] = json!(name);
        field["typeRef"] = json!(identity(ty));
        field["origin"] = origin(&format!("ConfigVersion/{name}"));
        fields.push(field);
    }
    for (name, shape, meaning) in [
        (
            "tuple",
            "tuple",
            fsl_semantics::model::intake::meaning::TUPLE_VALUE_TYPE,
        ),
        (
            "union",
            "enumeration",
            fsl_semantics::model::intake::meaning::VARIANT_TYPE,
        ),
    ] {
        let members = if name == "tuple" {
            json!({"positions": "required"})
        } else {
            json!({"variants": "required"})
        };
        document["constructs"].as_array_mut().expect("constructs").push(json!({
            "kind": {"module": "test/clock-members", "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "value", "shape": shape, "members": members, "meaning": meaning}
        }));
    }
    document["types"][1]["operations"][0]["frame"]["modifies"]
        .as_array_mut()
        .expect("operation frame")
        .push(json!(identity("ConfigVersion/p")));
    let wire_document = crate::emit::tests::wire_bytes(&document).expect("wire document");
    let packages = crate::emit::tests::model_input([wire_document.as_slice()])
        .expect("tuple and union package input");
    let source = clocked_unit(
        "post Alpha using v on Config::ConfigVersion::attemptUpdate { \
         self.p = Config::Phase::Armed(0 ms) }\n",
    );
    let graph = assemble_with_models(source.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("tuple and union clock places check");
    let model = graph.timed_model("Config").expect("the timed Config model");
    let model_facts = &graph.timed_model_facts()[graph
        .checked()
        .timed_models()
        .iter()
        .position(|timed| std::ptr::eq(timed, model))
        .expect("the model is in the graph")];
    let paths: Vec<_> = model
        .clocks()
        .iter()
        .map(|place| place.path().to_vec())
        .collect();
    assert_eq!(paths.len(), 3, "x, s.0 and p.Armed");
    assert!(
        paths.contains(&vec![
            PlaceStep::Field("s".to_owned()),
            PlaceStep::Field("0".to_owned())
        ]),
        "{paths:?}"
    );
    assert!(
        paths.contains(&vec![
            PlaceStep::Field("p".to_owned()),
            PlaceStep::Union("Armed".to_owned())
        ]),
        "{paths:?}"
    );
    for (root, member, declaring) in [
        ("s", "Slot/tuple/0", "Slot"),
        ("p", "variant/Phase-Armed", "Phase"),
    ] {
        let place_index = model
            .clocks()
            .iter()
            .position(|place| place.path().first() == Some(&PlaceStep::Field(root.to_owned())))
            .expect("the aggregate clock place");
        let place = &model.clocks()[place_index];
        let [field, terminal] = model_facts
            .clock(place_index)
            .expect("the clock place facts")
            .resolved_path()
        else {
            panic!("one row per path step");
        };
        assert_eq!(
            field.member_identity,
            identity(&format!("ConfigVersion/{root}"))
        );
        assert_eq!(terminal.declaring_type, identity(declaring));
        assert_eq!(terminal.member_identity, identity(member));
        assert_eq!(terminal.member_type, "ix://filament/native/Clock");
        let source_member = if root == "s" {
            document["types"]
                .as_array()
                .unwrap()
                .iter()
                .find(|ty| ty["identity"] == identity("Slot"))
                .unwrap()["positions"][0]["identity"]
                .as_str()
                .unwrap()
        } else {
            document["types"]
                .as_array()
                .unwrap()
                .iter()
                .find(|ty| ty["identity"] == identity("Phase"))
                .unwrap()["variants"][0]["identity"]
                .as_str()
                .unwrap()
        };
        if root == "s" {
            assert_eq!(source_member, identity("Slot/p0"));
            assert_eq!(
                place.path(),
                [
                    PlaceStep::Field("s".to_owned()),
                    PlaceStep::Field("0".to_owned())
                ]
            );
        } else {
            assert_eq!(source_member, identity("variant/Phase-Armed"));
        }
        assert_eq!(terminal.member_type, "ix://filament/native/Clock");
    }

    let package = CheckedPackage::link(graph);
    let (emission, index_events) = emit_checked_with_reset_region_index(&package, true, false);
    let (without_ties, _) = emit_checked_with_reset_region_index(&package, false, false);
    assert_eq!(
        emission.package().bytes(),
        without_ties.package().bytes(),
        "duplicated source-region ties preserve canonical package bytes"
    );
    assert!(
        index_events
            .iter()
            .any(|(ordered, source, merged)| { *ordered && *source >= 2 && *source > *merged }),
        "the real emitter streams ordered rows and merges duplicate region ties"
    );
    let wire = wire(&emission);
    let reset_expressions = ["self.p = Config::Phase::Armed(0 ms)"];
    let reset_ranges = reset_expressions
        .iter()
        .map(|expression| {
            let start = u64::try_from(source.find(expression).expect("reset source span"))
                .expect("source offset fits the wire range");
            let end = start
                .checked_add(u64::try_from(expression.len()).expect("length fits"))
                .expect("source range fits");
            (start, end)
        })
        .collect::<Vec<_>>();
    let source_ref = wire["source_map"]
        .as_array()
        .expect("the canonical source map")
        .iter()
        .flat_map(|entry| entry["regions"].as_array().into_iter().flatten())
        .find(|region| {
            reset_ranges.iter().any(|(reset_start, reset_end)| {
                region["start"]
                    .as_u64()
                    .is_some_and(|start| start <= *reset_start)
                    && region["end"].as_u64().is_some_and(|end| *reset_end <= end)
            })
        })
        .map(|region| region["source"].clone())
        .expect("the reset expression has an emitted source-map owner");
    let uses = wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("the real writer emits consuming-use rows");
    assert!(
        uses.iter().all(|row| {
            if row["region"]["source"] != source_ref {
                return true;
            }
            let start = row["region"]["start"].as_u64().expect("region start");
            let end = row["region"]["end"].as_u64().expect("region end");
            reset_ranges
                .iter()
                .all(|(reset_start, reset_end)| !(start < *reset_end && *reset_start < end))
        }),
        "the real clock-union reset projection removes its source region from canonical use rows"
    );
    assert!(
        uses.iter().any(|row| {
            if row["region"]["source"] != source_ref {
                return false;
            }
            let start = row["region"]["start"].as_u64().expect("region start");
            let end = row["region"]["end"].as_u64().expect("region end");
            reset_ranges
                .iter()
                .all(|(reset_start, reset_end)| !(start < *reset_end && *reset_start < end))
        }),
        "an unaffected use in the reset source remains in the canonical output"
    );

    let (unordered_tied, unordered_events) =
        emit_checked_with_reset_region_index(&package, true, true);
    let (unordered_untied, _) = emit_checked_with_reset_region_index(&package, false, true);
    assert_eq!(
        unordered_tied.package().bytes(),
        unordered_untied.package().bytes(),
        "unordered source-region ties preserve canonical package bytes"
    );
    assert_eq!(
        unordered_tied.package().bytes(),
        emission.package().bytes(),
        "ordered and unordered reset-index paths preserve canonical package bytes"
    );
    assert!(
        unordered_events
            .iter()
            .any(|(ordered, source, _)| !ordered && *source >= 2),
        "the real emitter sorts unordered source-region rows and preserves tie output"
    );
}

/// FSpec FR-322-AC-148 read-back of a template slot step: the place of `s:
/// Sequence<Clock>[0, 3]`, whose first row's member type is the rendered
/// collection `Sequence<ix://filament/native/Clock>`.
#[trace("TC-685")]
#[test]
fn a_template_slot_place_reads_back() {
    let typed = read_back(&clocked_document())
        .unwrap_or_else(|failure| panic!("the I2 read admits the template places: {failure}"));
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    assert_eq!(timed.clock_places.len(), 2);
}

/// ConfigVersion with the record `Timer { x: Clock; n: VersionNumber }`, the
/// package sequence type `Ticks` of `Clock`, and the fields of FSpec's
/// timed-slot-selector vectors: `ts: Sequence<Timer>[0, 3]` (SL-01), `g:
/// Sequence<Ticks>` unbounded, the `Sequence<Sequence<Clock>>` of SL-05,
/// `s: Sequence<Clock>` unbounded (SL-07), and the presence places `v:
/// Option<Clock>` and `q: Sequence<Option<Clock>>[0, 2]`.
pub(super) fn vector_document() -> Vec<u8> {
    const PREFIX: &str = "ix://example/config-version";
    let mut document: Value =
        serde_json::from_slice(config_version_unit::DOMAIN_PACKAGE.as_bytes())
            .expect("the fixture is JSON");
    let generated = |identity: &str| {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    };
    let field = |owner: &str, name: &str, type_ref: &str, multiplicity: Value| {
        let identity = format!("{PREFIX}/{owner}/{name}");
        json!({"identity": identity, "name": name, "typeRef": type_ref,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": multiplicity, "origin": generated(&identity)})
    };
    let single = json!({"lower": 1, "upper": 1, "ordered": false, "unique": false});
    let declared_type = |name: &str, kind: Value, extra: Value| {
        let identity = format!("{PREFIX}/{name}");
        let mut node = json!({"identity": identity, "displayName": identity, "kind": kind,
            "roles": [], "origin": generated(&identity), "constraints": [], "extensions": [],
            "unknownPolicy": "reject"});
        for (key, value) in extra.as_object().expect("members") {
            node[key] = value.clone();
        }
        node
    };
    let constructs = document["constructs"].as_array_mut().expect("constructs");
    let mut record = constructs[0].clone();
    record["kind"]["name"] = json!("value_record");
    record["construct"]["meaning"] =
        json!(fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE);
    constructs.push(record);
    let types = document["types"].as_array_mut().expect("types");
    types.push(declared_type(
        "Timer",
        json!({"module": "example/config-version", "name": "value_record"}),
        json!({"fields": [
            field("Timer", "x", "ix://filament/native/Clock", single.clone()),
            field("Timer", "n", &format!("{PREFIX}/VersionNumber"),
                json!({"lower": 1, "upper": 1, "ordered": false, "unique": true})),
        ]}),
    ));
    types.push(declared_type(
        "Ticks",
        json!("sequence"),
        json!({"items": "ix://filament/native/Clock"}),
    ));
    let fields = types[1]["fields"].as_array_mut().expect("fields");
    let unbounded = json!({"lower": 0, "ordered": true, "unique": false});
    fields.push(field(
        "ConfigVersion",
        "ts",
        &format!("{PREFIX}/Timer"),
        json!({"lower": 0, "upper": 3, "ordered": true, "unique": false}),
    ));
    fields.push(field(
        "ConfigVersion",
        "g",
        &format!("{PREFIX}/Ticks"),
        unbounded.clone(),
    ));
    fields.push(field(
        "ConfigVersion",
        "s",
        "ix://filament/native/Clock",
        unbounded,
    ));
    for (name, multiplicity) in [
        (
            "v",
            json!({"lower": 1, "upper": 1, "ordered": false, "unique": true}),
        ),
        (
            "q",
            json!({"lower": 0, "upper": 2, "ordered": true, "unique": false}),
        ),
    ] {
        let mut held = field(
            "ConfigVersion",
            name,
            "ix://filament/native/Clock",
            multiplicity,
        );
        held["presence"] = json!("optional");
        fields.push(held);
    }
    crate::emit::tests::wire_bytes(&document).expect("the fixture stays JSON")
}

/// [`read_back`] of the unit with `body` after [`clocked_unit`]'s text.
fn read_back_with(document: &[u8], body: &str) -> Result<Vec<TimedModelNodes>, String> {
    let (bounds, storage) = crate::emit::tests::execution();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let graph = assemble_with_models(clocked_unit(body).as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document), document.to_vec())
        .expect("a fresh evidence key");
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .map_err(|failure| format!("{failure:?}"))?;
    TimedModelNodes::from_admitted(&read.into_value().admitted, &bounds, &storage)
        .map_err(|error| error.to_string())
}

/// FR-230-AC-53 (TC-685 step 36), FSpec FR-322 "Timed-model nodes": a
/// model whose only timed members are its clock and two `urgent`
/// declarations emits, in declared order, an `urgency` of kind `when` whose
/// predicate is the checked expression node of `self.versionNumber > 0`
/// (reading `self` through a `parameter` node), and one of kind `operation`
/// naming the model node and `attemptUpdate`; I2 admits both and reads them
/// back.
#[trace("TC-685", "FR-230-AC-53")]
#[test]
fn urgency_declarations_emit_and_read_back() {
    let typed = read_back_with(
        &clocked_document_with(false),
        "urgent Busy when { self.versionNumber > 0 };\n\
         urgent Prompt Config::ConfigVersion::attemptUpdate;\n",
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the urgency: {failure}"));
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    let [when, operation] = timed.urgencies.as_slice() else {
        panic!("two urgencies: {:?}", timed.urgencies);
    };
    let crate::read::UrgencyNode::When { .. } = when else {
        panic!("the first is `when`: {when:?}");
    };
    let crate::read::UrgencyNode::Operation {
        model,
        operation_name,
        ..
    } = operation
    else {
        panic!("the second is `operation`: {operation:?}");
    };
    assert_eq!(operation_name, "attemptUpdate");
    assert_eq!(model, &timed.model);
}

/// FR-230-AC-53 (TC-685 step 36): the emitted `when` urgency references the
/// expression node of its predicate, a Boolean `>` application whose
/// operand reads `self` through a level-0 `parameter` node, and both
/// urgency nodes are located at their own declarations, in ascending
/// order in the root's `urgencies`.
#[trace("TC-685", "FR-230-AC-53")]
#[test]
fn an_urgency_predicate_is_a_located_expression_node() {
    let document = clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let body = "urgent Prompt Config::ConfigVersion::attemptUpdate;\n\
                urgent Busy when { self.versionNumber > 0 };\n";
    let unit = clocked_unit(body);
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let by_id = |digest: &Value| {
        nodes(&wire)
            .iter()
            .find(|node| &node["node_id"] == digest)
            .unwrap_or_else(|| panic!("node {digest}"))
    };
    let [root] = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one timed root");
    };
    let listed: Vec<&Value> = member(&root["body"], "urgencies")["members"]
        .as_array()
        .expect("urgencies")
        .iter()
        .map(|reference| by_id(&reference["target"]))
        .collect();
    let starts: Vec<u64> = listed
        .iter()
        .map(|node| {
            wire["source_map"]
                .as_array()
                .expect("source map")
                .iter()
                .find(|entry| entry["node_id"] == node["node_id"])
                .and_then(|entry| entry["regions"][0]["start"].as_u64())
                .expect("a located urgency")
        })
        .collect();
    let at = |text: &str| unit.find(text).expect("declared") as u64;
    assert_eq!(starts, [at("urgent Prompt"), at("urgent Busy")]);
    let kinds: Vec<&Value> = listed
        .iter()
        .map(|node| &member(&node["body"], "kind")["value"])
        .collect();
    assert_eq!(kinds, [&json!("operation"), &json!("when")]);
    let predicate = by_id(&member(&listed[1]["body"], "predicate")["target"]);
    assert_eq!(predicate["node_tag"], "expression");
    let located = wire["source_map"]
        .as_array()
        .expect("source map")
        .iter()
        .find(|entry| entry["node_id"] == predicate["node_id"])
        .and_then(|entry| entry["regions"][0]["start"].as_u64())
        .expect("a located predicate");
    assert!(
        located >= at("self.versionNumber > 0") && located < at("self.versionNumber > 0") + 22,
        "{located}"
    );
    let reads_self = reached(&wire, predicate).iter().any(|node| {
        node["semantic_form"] == "parameter"
            && member(&node["body"], "name")["value"] == "self"
            && member(&node["body"], "level")["value"] == "0"
    });
    assert!(
        reads_self,
        "the predicate reads self, a level-0 parameter node"
    );
}

/// Every node `from` reaches through its dependencies, `from` included.
fn reached<'w>(wire: &'w Value, from: &'w Value) -> Vec<&'w Value> {
    let mut seen: Vec<&Value> = Vec::new();
    let mut pending = vec![from];
    while let Some(node) = pending.pop() {
        if seen.iter().any(|known| known["node_id"] == node["node_id"]) {
            continue;
        }
        for dependency in node["dependencies"].as_array().into_iter().flatten() {
            if let Some(next) = nodes(wire)
                .iter()
                .find(|candidate| &candidate["node_id"] == dependency)
            {
                pending.push(next);
            }
        }
        seen.push(node);
    }
    seen
}

/// The predicate quantifies the live slots of `q` and reads each bound
/// element's presence from that same place and owner.
pub(super) fn assert_element_presence(wire: &Value, predicate: &Value) {
    let quantifiers: Vec<_> = reached(wire, predicate)
        .into_iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.collection.forall")
        .collect();
    let [quantifier] = quantifiers.as_slice() else {
        panic!("one universal presence predicate: {quantifiers:?}");
    };
    let resolve = |reference: &Value| {
        nodes(wire)
            .iter()
            .find(|node| node["node_id"] == reference["target"])
            .unwrap_or_else(|| panic!("a predicate node: {reference}"))
    };
    let [domain, binding] = quantifier["body"]["arguments"]
        .as_array()
        .expect("quantifier arguments")
        .as_slice()
    else {
        panic!("a domain and binding: {quantifier}");
    };
    assert_eq!(binding["term"], "binding");
    let domain = resolve(domain);
    assert_eq!(
        domain["body"]["operation"]["identity"],
        "filament.op.option.slots"
    );
    let presence = resolve(&binding["value"]);
    assert_eq!(presence["semantic_form"], "presence_read");
    assert_eq!(
        presence["body"]["operation"]["identity"],
        "filament.op.option.present"
    );
    let [domain_place, domain_owner] = domain["body"]["arguments"]
        .as_array()
        .expect("slot domain arguments")
        .as_slice()
    else {
        panic!("the domain's place and owner: {domain}");
    };
    let [place, owner, slot] = presence["body"]["arguments"]
        .as_array()
        .expect("presence arguments")
        .as_slice()
    else {
        panic!("the presence's place, owner and bound slot: {presence}");
    };
    assert_eq!(place, domain_place);
    assert_eq!(owner, domain_owner);
    let slot = resolve(slot);
    assert_eq!(slot["semantic_form"], "parameter");
    assert_eq!(member(&slot["body"], "name")["value"], binding["name"]);
    assert_eq!(member(&slot["body"], "level")["value"], "1");
    let place = resolve(place);
    assert_eq!(place["semantic_form"], "clock_place");
    let path = member(&place["body"], "path")["members"]
        .as_array()
        .expect("a place path");
    assert_eq!(path.len(), 2);
    assert_eq!(member(&path[0], "name")["value"], "q");
    assert_eq!(member(&path[1], "kind")["value"], "slot");
}

/// The emitted wire of [`clocked_unit`] over `document` with `body`.
fn emitted(document: &[u8], body: &str) -> (String, Value) {
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = clocked_unit(body);
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    (unit, wire(&emission))
}

/// The `urgency` nodes the timed root lists, in order.
fn listed_urgencies(wire: &Value) -> Vec<&Value> {
    let [root] = nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one timed root");
    };
    member(&root["body"], "urgencies")["members"]
        .as_array()
        .expect("urgencies")
        .iter()
        .map(|reference| {
            nodes(wire)
                .iter()
                .find(|node| node["node_id"] == reference["target"])
                .expect("a listed urgency")
        })
        .collect()
}

/// SR-1770001 FND-001, SR-1770002 FND-001 (TC-685, FR-230-AC-53): two
/// `urgent` declarations of equal content, `when` over one predicate or
/// `operation` over one operation, are one `urgency` node (its key is its
/// content) listed once by the root, with one `expression` occurrence at
/// each declaration (FSpec FR-322: a node has one or more source
/// occurrences); I2 admits the package and reads the node back once.
#[trace("TC-685", "FR-230-AC-53")]
#[test]
fn equal_urgencies_are_one_node_located_at_each_declaration() {
    for body in [
        "urgent A when { self.versionNumber > 0 };
urgent B when { self.versionNumber > 0 };
",
        "urgent A Config::ConfigVersion::attemptUpdate;
         urgent B Config::ConfigVersion::attemptUpdate;
",
    ] {
        let document = clocked_document_with(false);
        let (unit, wire) = emitted(&document, body);
        let [urgency] = listed_urgencies(&wire)[..] else {
            panic!("{body}: one listed urgency");
        };
        let mut starts: Vec<(u64, u64)> = wire["source_map"]
            .as_array()
            .expect("source map")
            .iter()
            .filter(|entry| entry["node_id"] == urgency["node_id"])
            .map(|entry| {
                (
                    entry["ordinal"].as_u64().expect("an ordinal"),
                    entry["regions"][0]["start"].as_u64().expect("a start"),
                )
            })
            .collect();
        starts.sort_unstable();
        let at = |text: &str| unit.find(text).expect("declared") as u64;
        assert_eq!(starts, [(0, at("urgent A")), (1, at("urgent B"))], "{body}");
        let typed = read_back_with(&document, body)
            .unwrap_or_else(|failure| panic!("{body}: the I2 read admits it: {failure}"));
        assert_eq!(typed[0].urgencies.len(), 1, "{body}");
    }
}

/// SR-1770002 FND-002 (TC-685, FR-230-AC-53): a predicate that reads no
/// `self` (`1 > 0`) writes no `parameter` node: its expression node reaches
/// none.
#[trace("TC-685", "FR-230-AC-53")]
#[test]
fn a_self_free_urgency_predicate_writes_no_parameter() {
    let (_, wire) = emitted(
        &clocked_document_with(false),
        "urgent Now when { 1 > 0 };
",
    );
    let [urgency] = listed_urgencies(&wire)[..] else {
        panic!("one listed urgency");
    };
    let predicate = nodes(&wire)
        .iter()
        .find(|node| node["node_id"] == member(&urgency["body"], "predicate")["target"])
        .expect("the predicate node");
    assert!(
        reached(&wire, predicate)
            .iter()
            .all(|node| node["semantic_form"] != "parameter"),
        "no parameter node"
    );
}

/// FR-230-AC-53/66: an urgency reads the presence of each live clock slot,
/// retaining its universal binder in the complete emitted timed model.
#[trace("TC-685")]
#[test]
fn an_urgency_reading_element_presences_is_not_emitted() {
    let mut document: Value = serde_json::from_slice(&clocked_document_with(false)).expect("JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let mut q = fields.last().expect("x").clone();
    let identity = "ix://example/config-version/ConfigVersion/q";
    q["identity"] = json!(identity);
    q["name"] = json!("q");
    q["presence"] = json!("optional");
    q["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    q["origin"]["generated"]["generatorIdentity"] = json!(identity);
    q["origin"]["generated"]["inputIdentities"] = json!([identity]);
    fields.push(q);
    let document = crate::emit::tests::wire_bytes(&document).expect("JSON");
    let source = "urgent All when { forall(e in self.q : present(e)) };\n";
    let (_, wire) = emitted(&document, source);
    let urgencies = listed_urgencies(&wire);
    let [urgency] = urgencies.as_slice() else {
        panic!("one listed urgency: {urgencies:?}");
    };
    let predicate = nodes(&wire)
        .iter()
        .find(|node| node["node_id"] == member(&urgency["body"], "predicate")["target"])
        .expect("the urgency predicate");
    assert_element_presence(&wire, predicate);
    // Strict reader qualification for this quantified predicate remains separate.
}

/// `units`, each a source identity and its text, assembled as one package
/// over `documents`, as spine `compile` runs several source units.
pub(super) fn assemble_units_with_models(
    units: &[(&str, &str)],
    documents: &[&[u8]],
) -> Result<PackageDeclarations, String> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let units: Vec<_> = units
        .iter()
        .map(|(identity, text)| {
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                fsl_foundation::SourceIdentity::new("agent-ix", *identity),
                "program.native",
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("S1 admits the unit");
            assert_eq!(parsed.diagnostics(), []);
            let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
            (parsed.source().reference().clone(), unit)
        })
        .collect();
    let packages = crate::emit::tests::model_input(documents.iter().copied()).unwrap();
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let (bounds, storage) = super::execution();
    let models = fsl_semantics::model::intake::admit_units(
        &selections,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .map_err(|refusal| format!("intake: {refusal:?}"))?;
    PackageDeclarations::assemble_units(
        "pkg".to_owned(),
        units,
        models,
        Vec::new(),
        fsl_semantics::check::AssemblyLimits::default(),
        &bounds,
        &storage,
    )
    .map_err(|refusal| format!("{refusal:?}"))
}

/// FR-480 "Selections and imports" (QSL-1638), FR-322 "Timed-model nodes":
/// two units each write `time Config` with `Config` bound to a different
/// package. The emitter reads each source's timed models, and so its clock
/// places, urgencies and clauses, through the model node: a source reads its
/// own package's timed model only.
#[trace("FR-480")]
#[test]
fn two_units_timing_two_packages_under_one_alias_emit_their_own_clock_places() {
    const OTHER: &str = "example/other-config-version";
    let first = clocked_document();
    // The second package keeps the clock `x` only.
    let second = String::from_utf8(clocked_document_with(false))
        .expect("the document is UTF-8")
        .replace("example/config-version", OTHER);
    // The sources differ in their unit: two content-equal sources are one
    // node (its key is its content), which a source map cannot yet locate
    // twice.
    let a = clocked_unit("unit s : Time = rational(1000, 1) * ms;\n");
    let b = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n"
        .to_owned()
        + &format!("model Config = {OTHER:?};\ntime Config dense unit s;\n");
    let graph = assemble_units_with_models(
        &[("a", &a), ("b", &b)],
        &[first.as_slice(), second.as_bytes()],
    )
    .expect("the units assemble")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("each unit times its own package: {refusals:?}"));
    // Each source's timed models are its own package's: one model, with that
    // package's clock places only.
    let mut places: Vec<usize> = graph
        .time_sources()
        .iter()
        .map(|source| {
            let [timed] = timed_models_of(&graph, source).collect::<Vec<_>>()[..] else {
                panic!("one timed model for each source");
            };
            timed.place_nodes().len()
        })
        .collect();
    places.sort_unstable();
    assert_eq!(places, [1, 2]);
}

/// FR-480-AC-22 (QSL-1638), FR-322 "Timed-model nodes": AC-22's two units
/// each time `Config` bound to a different package, and the package emits.
/// Each package's timed model has its own name and clock places.
#[trace("FR-480-AC-22")]
#[test]
fn two_packages_timed_under_one_alias_emit_two_timed_roots() {
    let graph = two_packages_timed_under_one_alias();
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("both timed models emit");
    let wire = wire(&emission);
    let mut places: Vec<usize> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .map(|node| {
            nodes(&wire)
                .iter()
                .filter(|place| place["semantic_form"] == "clock_place")
                .filter(|place| {
                    reached(&wire, node)
                        .iter()
                        .any(|reached| reached["node_id"] == place["node_id"])
                })
                .count()
        })
        .collect();
    places.sort_unstable();
    assert_eq!(places, [1, 2], "two timed roots, one per package");
}

const OTHER: &str = "example/other-config-version";

fn two_packages_timed_documents() -> [Vec<u8>; 2] {
    let first = clocked_document();
    let second = String::from_utf8(clocked_document_with(false))
        .expect("the document is UTF-8")
        .replace("example/config-version", OTHER)
        .into_bytes();
    [first, second]
}

fn two_packages_timed_under_one_alias() -> fsl_semantics::check::SourceCheckedGraph {
    let [first, second] = two_packages_timed_documents();
    let a = clocked_unit("unit s : Time = rational(1000, 1) * ms;\n");
    let b = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n"
        .to_owned()
        + &format!("model Config = {OTHER:?};\ntime Config dense unit s;\n");
    assemble_units_with_models(
        &[("a", &a), ("b", &b)],
        &[first.as_slice(), second.as_slice()],
    )
    .expect("the units assemble")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap_or_else(|refusals| panic!("each unit times its own package: {refusals:?}"))
}

#[trace("FR-093-CON-2", "FR-480-AC-22")]
#[test]
fn shared_alias_preserves_checked_owner_bytes() {
    mod old {
        include!("checked_owner_bytes/shared_alias.rs");
    }
    let graph = two_packages_timed_under_one_alias();
    for (index, source) in graph.time_sources().iter().enumerate() {
        let key = graph.time_source_root_key(index).unwrap().unwrap();
        assert_eq!(key.ordinal(), 0);
        assert_eq!(
            key.view()
                .path()
                .map(|segment| match segment {
                    filament_exact::PathSegmentView::Text(text) => text.to_owned(),
                    filament_exact::PathSegmentView::Node(_) => panic!("a text segment"),
                })
                .collect::<Vec<_>>(),
            [
                fsl_foundation::identifier_mangling::module_name(source.model_node.package()),
                "Timed".to_owned()
            ]
        );
    }
    super::emission::assert_checked_owner_bytes(&CheckedPackage::link(graph), old::BYTES);
}

#[trace("FSpec-FR-322-AC-21")]
#[test]
fn the_strict_reader_still_refuses_two_timed_roots_with_the_same_declared_name() {
    let graph = two_packages_timed_under_one_alias();
    let package = CheckedPackage::link(graph);
    let emission = emit_checked(&package).expect("both timed models emit");
    let mut wire = wire(&emission);
    let mut evidence = read_evidence(&emission);
    for document in two_packages_timed_documents() {
        evidence
            .insert_domain_package_document(package_identity(&document), document)
            .expect("the distinct selected domain packages");
    }
    read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the owner-named package admits");
    let roots: Vec<_> = nodes(&wire)
        .iter()
        .enumerate()
        .filter(|(_, node)| node["semantic_form"] == "timed_model")
        .map(|(index, node)| (index, node["node_id"].clone()))
        .collect();
    let [(_, first), (second_index, second)] = roots.as_slice() else {
        panic!("two timed roots");
    };
    let mut duplicate = first.clone();
    duplicate["ordinal"] = json!(1);
    wire["semantic_graph"]["nodes"][*second_index]["declaration"]["qualified_name"] =
        duplicate["path"].clone();
    let wire = serde_json::to_string(&wire).expect("the structural fixture serializes");
    let wire = wire.replace(
        &serde_json::to_string(second).unwrap(),
        &serde_json::to_string(&duplicate).unwrap(),
    );
    let wire: Value = serde_json::from_str(&wire).expect("the replaced references decode");
    let result = filament_contract_model::read_checked_package(
        &wire_bytes(&wire).expect("canonical duplicate fixture bytes"),
        V2ReadLimits::fixture().for_ir(),
        &evidence,
    );
    let filament_contract_model::CheckedPackageDispatchResult::Refused(failure) = result else {
        panic!("the repeated declaration name remains ambiguous");
    };
    assert_eq!(
        failure.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::AmbiguousName)
    );
}

/// FR-230-AC-60 (TC-1334), FSpec FR-322 "Population references": a time
/// invariant, two `urgent when` declarations and a precondition that name
/// the one population `config_history` reference one `relation`/`population`
/// node; `CallsExist` writes no `self` parameter node and `Known` writes
/// one; I2 admits the package and reads the same predicates back.
#[trace("TC-1334", "FR-230-AC-60")]
#[test]
fn a_timed_predicate_population_is_the_one_shared_reference_node() {
    let document = clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let body = "time invariant HasCalls when { \
                forall(c in Config::config_history : c.versionNumber > 0) } { self.x <= 1 ms }\n\
                urgent CallsExist when { exists(c in Config::config_history : c.versionNumber > 0) };\n\
                urgent Known when { present(lookup<Config::ConfigVersion>(\
                Config::config_history, self) absent empty) };\n\
                pre UsesCalls using v on Config::ConfigVersion::attemptUpdate { \
                forall(c in Config::config_history : true) }\n";
    let graph = assemble_with_models(clocked_unit(body).as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    let [population] = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "relation" && node["semantic_form"] == "population")
        .collect::<Vec<_>>()[..]
    else {
        panic!("exactly one population reference node");
    };
    let by_id = |digest: &Value| {
        nodes(&wire)
            .iter()
            .find(|node| &node["node_id"] == digest)
            .unwrap_or_else(|| panic!("node {digest}"))
    };
    let reads_population = |node: &Value| {
        reached(&wire, node)
            .iter()
            .any(|reached| reached["node_id"] == population["node_id"])
    };
    let reads_self = |node: &Value| {
        reached(&wire, node).iter().any(|node| {
            node["semantic_form"] == "parameter" && member(&node["body"], "name")["value"] == "self"
        })
    };
    let [invariant] = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "time_invariant")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one time invariant");
    };
    assert!(reads_population(by_id(
        &member(&invariant["body"], "predicate")["target"]
    )));
    let urgencies: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "urgency")
        .collect();
    let [exists, known] = urgencies[..] else {
        panic!("two urgencies");
    };
    let exists = by_id(&member(&exists["body"], "predicate")["target"]);
    let known = by_id(&member(&known["body"], "predicate")["target"]);
    assert!(reads_population(exists) && reads_population(known));
    assert!(!reads_self(exists), "`CallsExist` writes no self parameter");
    assert!(reads_self(known), "`Known` writes a self parameter");
    let clauses: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "state_clause" && reads_population(node))
        .collect();
    assert_eq!(clauses.len(), 1, "the precondition references the node");

    let typed = read_back_with(&document, body)
        .unwrap_or_else(|failure| panic!("the I2 read admits the package: {failure}"));
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    assert_eq!((timed.invariants.len(), timed.urgencies.len()), (1, 2));
}

/// The package over the model document `Config` and the source object
/// `Order`, each under `time <name> dense unit ms`, with `body` after them.
fn two_time_package(body: &str) -> (Vec<u8>, String, CheckedPackage) {
    let document = clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = clocked_unit(&format!(
        "object Order {{ n: Integer; operation step() modifies self.n; }}\n\
         time Order dense unit ms;\n{body}"
    ));
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("two time declarations check: {refusals:?}"));
    assert_eq!(graph.time_sources().len(), 2);
    (document, unit, CheckedPackage::link(graph))
}

/// The source text of `entry`'s first region.
fn entry_text<'u>(unit: &'u str, entry: &Value) -> &'u str {
    let region = &entry["regions"][0];
    &unit[region["start"].as_u64().unwrap() as usize..region["end"].as_u64().unwrap() as usize]
}

/// QSL-2768, FSpec FR-322 "Timed-model nodes": a model-document `time Config
/// dense unit ms` and a source `time Order dense unit ms` have one content
/// (`kind`, `unit`), so they are ONE `time_source` node with one `expression`
/// occurrence at each declaration, both roots reference it, each root keeps
/// its own declaration region, and the one package emits, strictly reads and
/// re-emits.
#[trace("TC-685")]
#[test]
fn two_time_declarations_of_equal_content_are_one_source_with_two_occurrences() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (document, unit, package) = two_time_package("");
    let emission = emit_checked(&package).expect("the package emits");
    let wire = wire(&emission);
    let sources: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "time_source")
        .collect();
    assert_eq!(sources.len(), 1, "equal content is one node");
    let id = &sources[0]["node_id"];
    let entries_of = |id: &Value, role: &str| -> Vec<&Value> {
        wire["source_map"]
            .as_array()
            .expect("source_map")
            .iter()
            .filter(|entry| &entry["node_id"] == id && entry["role"] == role)
            .collect()
    };
    let mut occurrences = entries_of(id, "expression");
    occurrences.sort_by_key(|entry| entry["ordinal"].as_u64().unwrap());
    assert_eq!(
        occurrences
            .iter()
            .map(|entry| entry["ordinal"].as_u64().unwrap())
            .collect::<Vec<_>>(),
        [0, 1]
    );
    // Ordinal 0 is the declaration that starts first (FR-322 order key).
    let starts: Vec<u64> = occurrences
        .iter()
        .map(|entry| entry["regions"][0]["start"].as_u64().unwrap())
        .collect();
    assert!(starts[0] < starts[1], "{starts:?}");
    assert!(entry_text(&unit, occurrences[0]).starts_with("time Config"));
    assert!(entry_text(&unit, occurrences[1]).starts_with("time Order"));
    // Each root's `source` is the one node and its declaration region is its
    // own `time` declaration.
    let roots: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .collect();
    assert_eq!(roots.len(), 2);
    let mut declared = Vec::new();
    for root in &roots {
        assert_eq!(&member(&root["body"], "source")["target"], id);
        let entries = entries_of(&root["node_id"], "declaration");
        assert_eq!(entries.len(), 1, "{entries:?}");
        declared.push(entry_text(&unit, entries[0]).to_owned());
    }
    declared.sort();
    assert!(declared[0].starts_with("time Config"), "{declared:?}");
    assert!(declared[1].starts_with("time Order"), "{declared:?}");

    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.clone())
        .expect("a fresh evidence key");
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the strict read admits the package: {failure:?}"));
    let admitted = read.into_value().admitted;
    let typed = TimedModelNodes::from_admitted(&admitted, &bounds, &storage).expect("read back");
    assert_eq!(typed.len(), 2);
    let re_emitted =
        crate::emit::emit_timed_models(&admitted, &typed, crate::EmitLimits::fixture())
            .expect("the typed models re-emit with the shared source");
    let again: Value = serde_json::from_slice(re_emitted.package().bytes()).expect("JSON");
    assert_eq!(
        nodes(&again)
            .iter()
            .filter(|node| node["semantic_form"] == "time_source")
            .count(),
        1
    );
}

/// The merge numbers three equal declarations 0..2 in region order, keeps a
/// node with another id separate, and refuses an unequal or a declared node
/// that shares an id.
#[trace("TC-685")]
#[test]
fn equal_timed_nodes_merge_by_region_and_unequal_ones_are_refused() {
    let (_, _, package) = two_time_package("");
    let (_, (nodes, map)) = emit_checked_with_typed_graph(&package);
    let source = nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "time_source")
        .expect("the source")
        .clone();
    let entry = map
        .iter()
        .find(|entry| entry.node_id == source.node_id)
        .expect("its entry")
        .clone();
    let at = |start: u64| {
        let mut entry = entry.clone();
        entry.regions[0].start = start;
        entry.regions[0].end = start + 1;
        entry
    };
    // Written out of region order; the later start is pushed first.
    let mut three = vec![source.clone(), source.clone(), source.clone()];
    let mut entries = vec![at(30), at(10), at(20)];
    crate::emit::merge_equal_timed_nodes(&mut three, &mut entries).expect("equal nodes merge");
    assert_eq!(three.len(), 1);
    let ordinals: Vec<(u64, u64)> = entries
        .iter()
        .map(|entry| (entry.regions[0].start, entry.ordinal))
        .collect();
    assert_eq!(ordinals, [(30, 2), (10, 0), (20, 1)]);
    assert_eq!(three[0].occurrences.len(), 3);

    // A node with another id (a different unit or kind) stays separate.
    let mut odd = source.clone();
    odd.node_id = nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "timed_model")
        .expect("a root")
        .node_id
        .clone();
    let mut mixed = vec![source.clone(), odd, source.clone()];
    let mut entries = vec![at(10), at(20)];
    crate::emit::merge_equal_timed_nodes(&mut mixed, &mut entries).expect("merge");
    assert_eq!(mixed.len(), 2);

    // Same id, different body: refused, not merged.
    let mut unequal = source.clone();
    unequal.semantic_form = "time_invariant".into();
    let mut pair = vec![source.clone(), unequal];
    assert!(matches!(
        crate::emit::merge_equal_timed_nodes(&mut pair, &mut []),
        Err(EmitRefusal::TimedModelWriterInvariant(_))
    ));

    // Two declared roots of one id (one alias over two packages): refused.
    let root = nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "timed_model")
        .expect("a root")
        .clone();
    assert!(root.declaration.is_some());
    let mut roots = vec![root.clone(), root];
    assert!(matches!(
        crate::emit::merge_equal_timed_nodes(&mut roots, &mut []),
        Err(EmitRefusal::TimedModelWriterInvariant(_))
    ));
}

/// FSpec FR-322 "Dependencies": a node's `dependencies` ascend by the
/// structural keys of the nodes they name. The timed-model writer renames the
/// timed nodes it re-encodes, so a node holding two renamed timed nodes has
/// its list sorted again by the final keys, by the one function the monitor
/// writer also uses. Of the two timed roots of one package, the one whose key
/// is first is renamed to a key after the other's: a holder naming both reads
/// `[renamed, other]` after the rename and `[other, renamed]` once sorted.
#[trace("TC-685")]
#[test]
fn renamed_timed_nodes_are_sorted_again_in_the_dependencies_of_a_holder() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let (document, _unit, package) = two_time_package("");
    let emission = emit_checked(&package).expect("the package emits");
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.clone())
        .expect("a fresh evidence key");
    let admitted = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the strict read admits the package: {failure:?}"))
    .into_value()
    .admitted;
    let mut graph = admitted.resolved_graph().nodes.to_vec();
    let key = |graph: &[CheckedSemanticNodeV2], id: &CheckedNodeId| {
        WireGraph::new(graph.iter().map(|node| &node.node_id), &bounds, &storage)
            .expect("the graph ids resolve")
            .key(id, &bounds, &storage)
            .expect("the id is a node of the graph")
    };
    let mut roots: Vec<CheckedNodeId> = graph
        .iter()
        .filter(|node| node.semantic_form.as_ref() == "timed_model")
        .map(|node| node.node_id.clone())
        .collect();
    assert_eq!(roots.len(), 2, "two timed roots");
    roots.sort_by_key(|id| key(&graph, id));
    let [first, second] = [roots[0].clone(), roots[1].clone()];
    let holder = graph
        .iter()
        .position(|node| node.semantic_form.as_ref() == "object_type")
        .expect("a node that is not timed");
    graph[holder].dependencies = vec![first.clone(), second.clone()];

    let renamed = CheckedNodeId {
        package: first.package.clone(),
        path: vec![Segment::Name("zz-renamed".into())],
        ordinal: 0,
    };
    for node in &mut graph {
        node.replace_node_id(&first, &renamed);
    }
    assert_eq!(
        graph[holder].dependencies,
        [renamed.clone(), second.clone()]
    );
    assert!(
        key(&graph, &second) < key(&graph, &renamed),
        "the order flips"
    );

    crate::emit::order_dependencies(
        &mut graph,
        EmitRefusal::TimedModelWriterInvariant,
        &bounds,
        &storage,
    )
    .expect("the dependencies order");
    assert_eq!(graph[holder].dependencies, [second, renamed]);
}
