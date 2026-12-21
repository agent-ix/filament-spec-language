// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230-AC-32/AC-38: a checked time source reaches S4 as typed timed nodes,
//! preserves its resolved model/unit identities, and passes I2 read-back.

use super::admission_corpus::config_version_unit;
use super::*;
use crate::read::{read_checked_package_v2, TimedModelNodes};
use filament_contract_model::CheckedPackageEvidence;
use filament_semantic_value::checking::CheckMode;

pub(super) fn package_units_document() -> Vec<u8> {
    let mut document: Value =
        serde_json::from_slice(config_version_unit::DOMAIN_PACKAGE.as_bytes())
            .expect("the fixture is JSON");
    let origin = document["types"][0]["origin"].clone();
    let time = "ix://example/config-version/dimension/Time";
    let second = "ix://example/config-version/unit/s";
    document["dimensions"] = json!([{
        "identity": time,
        "name": "Time",
        "base": true,
        "terms": [],
        "origin": origin,
    }]);
    document["units"] = json!([
        {
            "identity": second,
            "name": "s",
            "dimension": time,
            "scale": "1",
            "offset": "0",
            "origin": origin,
        },
        {
            "identity": "ix://example/config-version/unit/ms",
            "name": "ms",
            "dimension": time,
            "target": second,
            "scale": "1/1000",
            "offset": "0",
            "origin": origin,
        },
    ]);
    crate::emit::tests::wire_bytes(&document).expect("the fixture stays JSON")
}

fn admitted_timed_root_fixture() -> (
    std::sync::Arc<filament_contract_model::CheckedPackageV2>,
    Vec<TimedModelNodes>,
    CheckedPackageEvidence,
) {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = super::clock_places::clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = super::clock_places::clocked_unit("");
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the timed root fixture assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the timed root fixture checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the fixture emits");
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("the fixture supplies its selected model document");
    let base = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the fixture is admitted")
    .into_value()
    .admitted;
    let typed = TimedModelNodes::from_admitted(&base, &bounds, &storage)
        .expect("the admitted timed root projects");
    assert_eq!(typed.len(), 1);
    (base, typed, evidence)
}

#[trace("FR-093-CON-2", "FSpec-FR-322-AC-21", "FSpec-FR-322-AC-120")]
#[test]
fn public_timed_root_rejects_a_changed_declaration_under_the_admitted_id() {
    let (base, mut typed, _) = admitted_timed_root_fixture();
    let root = &mut typed[0];
    let admitted_id = root.metadata.node_id.clone();
    let declaration = root.metadata.declaration.as_mut().expect("a declared root");
    assert_eq!(
        declaration
            .qualified_name
            .iter()
            .map(|part| part.as_ref())
            .collect::<Vec<_>>(),
        ["M_example_u2F_config_u2D_version", "Timed"]
    );
    declaration.qualified_name[0] = "Other".into();
    assert_eq!(root.metadata.node_id, admitted_id);
    match crate::emit::emit_timed_models(&base, &typed, crate::EmitLimits::fixture()) {
        Err(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch) => {}
        Err(other) => {
            panic!("a changed nominal root must have the typed mismatch refusal: {other:?}")
        }
        Ok(_) => panic!("a changed declaration under an admitted root ID must be refused"),
    }
}

#[trace("FR-850-AC-18")]
#[test]
fn public_timed_writer_refuses_a_repeated_root_key() {
    let (base, mut typed, _) = admitted_timed_root_fixture();
    let original = typed[0].model.clone();
    let mut conflicting = typed[0].clone();
    conflicting.model.ordinal += 1;
    let different_ordinal = conflicting.model.clone();
    typed.push(conflicting);
    let refusal = crate::emit::emit_timed_models(&base, &typed, crate::EmitLimits::fixture())
        .expect_err("both checked bindings request the same timed root key");
    let fsl_package_base::EmitRefusal::DuplicateTimedRoot { first, second } = refusal else {
        panic!("a repeated root key must refuse with both bindings: {refusal:?}");
    };
    assert_eq!(*first, original);
    assert_eq!(*second, different_ordinal);
}

#[trace("FR-850-AC-18")]
#[test]
fn a_source_model_and_a_selected_model_keep_distinct_timed_roots() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = super::clock_places::clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = super::clock_places::clocked_unit(
        "object Local { n: Integer; }\n\
         unit s : Time = rational(1000, 1) * ms;\n\
         time Local dense unit s;\n",
    );
    let graph = assemble_with_models_as(unit.as_bytes(), &packages, "example/config-version")
        .expect("both models assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("both time declarations check: {refusals:?}"));
    let checked = CheckedPackage::link(graph);
    let emission = emit_checked(&checked).expect("both timed roots emit");
    let mut evidence = read_evidence(&emission);
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("the selected model document is available");
    let admitted = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the strict reader admits both timed roots")
    .into_value()
    .admitted;
    let roots =
        TimedModelNodes::from_admitted(&admitted, &bounds, &storage).expect("both roots project");
    assert_eq!(roots.len(), 2);
    let module = "M_example_u2F_config_u2D_version";
    let source_path = ["M_agent_u2D_ix", module, "Timed"];
    let selected_path = [module, "Timed"];
    let graph = checked.checker_record();
    for (index, source) in graph.time_sources().iter().enumerate() {
        let model = crate::wire_id::structural_id(&source.model_node);
        let root = roots
            .iter()
            .find(|root| root.model == model)
            .expect("the exact model root");
        let key = graph.time_source_root_key(index).unwrap().unwrap();
        assert_eq!(root.metadata.node_id, crate::wire_id::structural_id(key));
        assert_eq!(
            root.source.unit,
            crate::wire_id::structural_id(&source.unit_node)
        );
        assert_eq!(root.metadata.node_id.ordinal, 0);
        let (expected_path, expected_unit): (&[&str], _) = match source.model.as_str() {
            "Local" => (&source_path, "s"),
            "Config" => (&selected_path, "ms"),
            other => panic!("unexpected time subject {other}"),
        };
        assert_eq!(source.unit, expected_unit);
        let actual = &root
            .metadata
            .declaration
            .as_ref()
            .expect("a declared root")
            .qualified_name;
        assert!(actual
            .iter()
            .map(|name| &**name)
            .eq(expected_path.iter().copied()));
    }
}

#[trace("FR-850-AC-9")]
#[test]
fn changing_only_the_source_alias_preserves_the_timed_package_bytes() {
    let document = super::clock_places::clocked_document_with(false);
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = super::clock_places::clocked_unit("");
    let renamed = unit
        .replace("model Config ", "model Sensor ")
        .replace("Config::", "Sensor::")
        .replace("time Config ", "time Sensor ");
    let emit = |source: &str, alias: &str| {
        let graph = assemble_with_models(source.as_bytes(), &packages)
            .expect("the source assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the timed source checks");
        let [timed] = graph.time_sources() else {
            panic!("one timed model");
        };
        assert_eq!(timed.model, alias);
        emit_checked(&CheckedPackage::link(graph)).expect("the package emits")
    };
    let renamed = emit(&renamed, "Sensor");
    let original = emit(&unit, "Config");
    assert_eq!(renamed.package().bytes(), original.package().bytes());
    let wire = wire(&original);
    let root = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "timed_model")
        .expect("the timed root is emitted");
    let expected = json!(["M_example_u2F_config_u2D_version", "Timed"]);
    assert_eq!(root["declaration"]["qualified_name"], expected);
    assert_eq!(root["node_id"]["path"], expected);
}

#[trace("FR-093-CON-2", "FSpec-FR-322-AC-21", "FSpec-FR-322-AC-120")]
#[test]
fn public_timed_root_preserves_an_unchanged_admitted_typed_round_trip() {
    let (bounds, storage) = crate::emit::tests::execution();
    let (base, typed, evidence) = admitted_timed_root_fixture();
    let emission = crate::emit::emit_timed_models(&base, &typed, crate::EmitLimits::fixture())
        .expect("the unchanged admitted timed model emits");
    let reread = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .expect("the unchanged timed model is admitted again")
    .into_value()
    .admitted;
    assert_eq!(
        TimedModelNodes::from_admitted(&reread, &bounds, &storage).unwrap(),
        typed
    );
}

#[trace("FR-230-AC-32", "FR-230-AC-38")]
#[test]
fn a_checked_time_source_emits_and_reads_back_its_resolved_nodes() {
    let (bounds, storage) = crate::emit::tests::execution();
    let mut document: Value =
        serde_json::from_slice(config_version_unit::DOMAIN_PACKAGE.as_bytes())
            .expect("the fixture is JSON");
    document["types"][1]["operations"] = json!([]);
    let document = crate::emit::tests::wire_bytes(&document).expect("the fixture remains JSON");
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n\
         model Config = {:?};\n\
         invariant ParentOrder using v on Config::ConfigVersion at current {{ \
         present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }}\n\
         dimension Time;\nunit ms : Time = rational(1, 1);\n\
         time Config dense unit ms;\n",
        config_version_unit::PACKAGE_IDENTITY,
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the time source checks: {refusals:?}"));
    let [checked_source] = graph.time_sources() else {
        panic!("one checked time source");
    };
    let raw_source = graph.source().clone();
    let model_node = checked_source.model_node.clone();
    let unit_node = checked_source.unit_node.clone();
    let checked = CheckedPackage::link(graph);
    let emission = emit_checked(&checked).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let [unit_row] = emission.selected_source_unit_rows() else {
        panic!("one emitted source-owned unit identity row");
    };
    assert_eq!(
        unit_row
            .qualified_declaration
            .iter()
            .map(|segment| segment.as_ref())
            .collect::<Vec<_>>(),
        ["ms"]
    );
    assert_eq!(unit_row.source_authority.as_ref(), raw_source.authority());
    assert_eq!(unit_row.source_identity.as_ref(), raw_source.identity());
    assert_eq!(
        unit_row.unit_id,
        filament_exact::UnitId::Declared(unit_node.clone())
    );

    let wire = wire(&emission);
    let unit_structural_node = serde_json::to_value(&unit_row.structural_node)
        .expect("the selected unit row has a wire structural id");
    assert!(nodes(&wire)
        .iter()
        .any(|node| node["node_id"] == unit_structural_node));
    assert!(
        nodes(&wire)
            .iter()
            .any(|node| node["node_tag"] == "scalar_type" && node["semantic_form"] == "text"),
        "the timed source metadata's Text type is in the graph"
    );
    let [root] = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "timed_model")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one emitted timed root");
    };
    let time_dimension = root["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "time_dimension")
        .unwrap()["value"]["target"]
        .clone();
    assert!(
        nodes(&wire)
            .iter()
            .any(|node| node["node_id"] == time_dimension),
        "the time dimension node {time_dimension} is in the emitted graph"
    );
    let model = root["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "model")
        .unwrap();
    assert_eq!(
        fsl_foundation::node_wire::node_key_from_json(&model["value"]["target"], &bounds, &storage)
            .unwrap(),
        model_node
    );
    let source_id = root["body"]["members"]
        .as_array()
        .unwrap()
        .iter()
        .find(|member| member["name"] == "source")
        .unwrap()["value"]["target"]
        .clone();
    let source_node = nodes(&wire)
        .iter()
        .find(|node| node["node_id"] == source_id)
        .expect("the root references its typed source");
    assert_eq!(source_node["semantic_form"], "time_source");
    assert_eq!(
        source_node["body"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .find(|member| member["name"] == "unit")
            .unwrap()["value"]["target"],
        fsl_foundation::node_wire::node_key_to_json(&unit_node, &bounds, &storage).unwrap()
    );

    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document.to_vec())
        .expect("a fresh evidence key");
    let read = read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the emitted timed model: {failure:?}"));
    let admitted = read.into_value().admitted;
    let identities = checked
        .selected_rows()
        .exact_identities(
            &admitted,
            &mut filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000),
        )
        .expect("the model declaration and field rows join admission");
    let projected = admitted
        .project_selected_type_declarations(
            &identities,
            emission.selected_tuple_declaration_rows(),
            emission.selected_source_unit_rows(),
            &mut filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000),
        )
        .expect("the source-owned unit row joins the admitted type view");
    assert_eq!(projected.units().len(), 1);
    assert_eq!(projected.units()[0].unit_id, unit_row.unit_id);
    assert_eq!(
        projected.units()[0].source_authority.as_ref(),
        raw_source.authority()
    );
    assert_eq!(
        projected.units()[0].source_identity.as_ref(),
        raw_source.identity()
    );
    assert_eq!(
        admitted
            .project_selected_type_declarations(
                &identities,
                emission.selected_tuple_declaration_rows(),
                &[],
                &mut filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000)
            )
            .expect_err("a missing source-unit row refuses the whole projection")
            .code,
        filament_contract_model::ExactTypeProjectionErrorCode::UnavailableIdentityWitness
    );
    let typed = TimedModelNodes::from_admitted(&admitted, &bounds, &storage)
        .expect("I2 reconstructs the typed timed model");
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    assert_eq!(
        serde_json::to_value(&timed.model).unwrap(),
        fsl_foundation::node_wire::node_key_to_json(&model_node, &bounds, &storage).unwrap()
    );
    assert_eq!(timed.source.kind, crate::read::CheckedTimeSourceKind::Dense);
    assert!(timed.clock_places.is_empty());
    assert!(timed.resets.is_empty());
    assert!(timed.guards.is_empty());
    assert!(timed.invariants.is_empty());
    assert!(timed.urgencies.is_empty());
    assert!(timed.constraints.is_empty());
}

/// FSpec FR-322 "Nominal nodes": a source dimension or unit a timed source
/// names is located at its own declaration, not at the `time` declaration.
#[trace("FSpec-FR-322-AC-1")]
#[test]
fn a_source_time_nominal_is_located_at_its_own_declaration() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n",
    );
    let unit = format!(
        "{unit}dimension Time;\nunit ms : Time = rational(1, 1);\ntime Config dense unit ms;\n"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the time source checks: {refusals:?}"));
    let [checked_source] = graph.time_sources() else {
        panic!("one checked time source");
    };
    let nominals = [
        (checked_source.time_dimension.clone(), "Time"),
        (checked_source.unit_node.clone(), "ms"),
    ];
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    let wire = wire(&emission);
    for (key, declaration) in nominals {
        let id = fsl_foundation::node_wire::node_key_to_json(&key, &bounds, &storage).unwrap();
        let entry = wire["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .find(|entry| entry["node_id"] == id && entry["role"] == "declaration")
            .unwrap_or_else(|| panic!("a declaration occurrence of {declaration}"));
        let region = &entry["regions"][0];
        let (start, end) = (
            region["start"].as_u64().unwrap() as usize,
            region["end"].as_u64().unwrap() as usize,
        );
        assert_eq!(&unit[start..end], declaration);
    }
}

/// FSpec FR-322 "Nominal nodes", AC-51 and AC-81: a dimension an admitted
/// domain package declares and a source unit's function names is written
/// with its `ModelOwner`, no `declaration`, a `generated` occurrence and the
/// path `["scalar_type", "dimension", <FCD identity>]`; the unit over it and
/// the function using the unit are written too, and the I2 read admits them.
#[trace("FSpec-FR-322-AC-51", "FSpec-FR-322-AC-81")]
#[test]
fn a_package_dimension_a_function_names_is_written_model_owned() {
    let document = package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = config_version_unit::unit_text();
    let unit = format!(
        "{unit}dimension Dur = Config::Time;\nunit dsec : Dur = rational(1, 1);\n\
         function f using v(d: Quantity<dsec>): Boolean pure {{ true }}\n"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let wire_nodes = nodes(&wire);
    let of_form = |form: &str| -> Vec<&Value> {
        wire_nodes
            .iter()
            .filter(|node| node["semantic_form"] == form)
            .collect()
    };
    let time = "ix://example/config-version/dimension/Time";
    let [dimension] = of_form("dimension")
        .into_iter()
        .filter(|node| node["owner"]["kind"] == "model")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one model-owned dimension node");
    };
    assert_eq!(dimension["owner"]["node"], time);
    assert!(dimension.get("declaration").is_none_or(Value::is_null));
    assert_eq!(
        dimension["node_id"]["path"],
        json!(["scalar_type", "dimension", time])
    );
    let occurrences: Vec<_> = wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["node_id"] == dimension["node_id"])
        .collect();
    let [occurrence] = occurrences[..] else {
        panic!("one occurrence: {occurrences:?}");
    };
    assert_eq!(occurrence["role"], "generated");
    assert!(
        of_form("unit")
            .iter()
            .any(|node| node["declaration"]["qualified_name"] == json!(["dsec"])),
        "the source unit over it is written"
    );
    assert!(
        of_form("pure_function")
            .iter()
            .any(|node| node["declaration"]["qualified_name"] == json!(["f"])),
        "the function using the unit is written"
    );

    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("a fresh evidence key");
    read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits the model-owned dimension: {failure:?}"));
}

#[trace("FR-230-AC-5", "FR-230-AC-32", "FR-230-AC-38")]
#[test]
fn a_package_owned_time_unit_emits_its_model_owned_nominal_nodes() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n",
    );
    let unit = format!("{unit}time Config dense unit Config::ms;\n");
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the package time source checks: {refusals:?}"));
    let [checked_source] = graph.time_sources() else {
        panic!("one checked time source");
    };
    let dimension_node = checked_source.time_dimension.clone();
    let unit_node = checked_source.unit_node.clone();
    let emission =
        emit_checked(&CheckedPackage::link(graph)).expect("the package-owned timed model emits");
    let wire = wire(&emission);
    for key in [&dimension_node, &unit_node] {
        assert!(
            nodes(&wire)
                .iter()
                .any(|node| fsl_foundation::node_wire::node_key_from_json(
                    &node["node_id"],
                    &bounds,
                    &storage
                )
                .ok()
                .as_ref()
                    == Some(key)),
            "the model-owned nominal node {key:?} is emitted"
        );
    }
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .expect("a fresh evidence key");
    read_checked_package_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the I2 read admits package-owned time nodes: {failure:?}"));
}

#[trace("TC-1331", "FR-531-AC-13")]
#[test]
fn an_authentic_selected_model_unit_round_trips_in_required_identity_handoff() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\nprofile t = \"filament.temporal.complete/v1\";\n",
    );
    let unit = format!("{unit}time Config dense unit Config::ms;\n");
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    let emission = emit_checked(&CheckedPackage::link(graph)).unwrap();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .unwrap();
    let filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) =
        filament_contract_model::CheckedPackageV2::read(
            emission.package().bytes(),
            filament_contract_model::CheckedPackageReadLimits::bounded(),
            &evidence,
        )
    else {
        panic!("the genuine unit package admits");
    };
    let rows = crate::emit::identity_rows::identity_rows(
        &emission,
        &package,
        &mut filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000),
    )
    .unwrap();
    let unit_index = rows
        .declarations()
        .iter()
        .position(|row| {
            row.form == filament_contract_model::SelectedExactDeclarationForm::DeclaredUnit
        })
        .expect("an actual producer-issued declared unit row");
    let bytes = rows.to_bytes(&package, &bounds, &storage).unwrap();
    assert_eq!(
        crate::ReadIdentityRows::read(
            &bytes,
            &package,
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        )
        .unwrap(),
        rows
    );
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    let mut kind = original.clone();
    kind["declarations"][unit_index]["exact_identity"]["value"]["kind"] = json!("compound");
    assert_eq!(
        crate::ReadIdentityRows::read(
            &crate::emit::tests::wire_bytes(&kind).unwrap(),
            &package,
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        ),
        Err(crate::IdentityFileRefusal::Malformed {
            member: crate::IdentityMember::ExactIdentity
        })
    );
    let mut foreign = original.clone();
    foreign["declarations"][unit_index]["exact_identity"]["value"]["node"]["package"] =
        json!("foreign-package");
    assert_eq!(
        crate::ReadIdentityRows::read(
            &crate::emit::tests::wire_bytes(&foreign).unwrap(),
            &package,
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        ),
        Err(crate::IdentityFileRefusal::Unjoined {
            member: crate::IdentityMember::Declarations,
            index: unit_index
        })
    );
    let mut wrong = original;
    wrong["declarations"][unit_index]["exact_identity"]["kind"] = json!("record");
    assert_eq!(
        crate::ReadIdentityRows::read(
            &crate::emit::tests::wire_bytes(&wrong).unwrap(),
            &package,
            &mut crate::V2ReadLimits::fixture().native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        ),
        Err(crate::IdentityFileRefusal::Unjoined {
            member: crate::IdentityMember::Declarations,
            index: unit_index
        })
    );
}

#[trace("FR-230-AC-32", "FR-230-AC-35")]
#[test]
fn a_tick_time_source_emits_its_exact_period_and_operation_anchor() {
    let (bounds, storage) = crate::emit::tests::execution();
    let document = config_version_unit::DOMAIN_PACKAGE.as_bytes();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n",
    );
    let unit = format!(
        "{unit}dimension Time;\nunit ms : Time = rational(1, 1);\ntime Config tick ConfigVersion::attemptUpdate period 1 ms unit ms;\n"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the tick source checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the tick model emits");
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
    .unwrap_or_else(|failure| panic!("the I2 read admits the tick model: {failure:?}"));
    let typed = TimedModelNodes::from_admitted(&read.into_value().admitted, &bounds, &storage)
        .expect("I2 reconstructs the tick model");
    let [timed] = typed.as_slice() else {
        panic!("one timed model reads back");
    };
    assert_eq!(timed.source.kind, crate::read::CheckedTimeSourceKind::Tick);
    assert_eq!(timed.source.period.as_deref(), Some("1/1"));
    assert!(timed.source.operation.is_some());
}

/// FR-230-AC-18's identity half (TC-685 step 7): with `example/config-version`
/// (`R`: `Time`, `s`, `ms`) and the same package as `example/flow` (`F`:
/// `Time`, `sec`) both selected and a source `Time` with `s`, the time
/// members `time R dense unit R::ms`, `time R dense unit F::sec` and `time
/// R dense unit s` each emit a timed root whose `time_dimension` is their
/// own `Time` node, three different structural nodes. The S3 refusals of mixed
/// dimensions are `fsl-semantics`' `time_dimensions_of_different_owners_do_not_mix`.
#[trace("TC-685", "FR-230-AC-18")]
#[test]
fn three_time_dimensions_have_distinct_structural_keys() {
    let (bounds, storage) = crate::emit::tests::execution();
    let rpc = package_units_document();
    let mut flow: Value = serde_json::from_str(
        &config_version_unit::DOMAIN_PACKAGE.replace("example/config-version", "example/flow"),
    )
    .expect("the renamed fixture is JSON");
    let origin = flow["types"][0]["origin"].clone();
    let time = "ix://example/flow/dimension/Time";
    flow["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    flow["units"] = json!([{
        "identity": "ix://example/flow/unit/sec", "name": "sec", "dimension": time,
        "scale": "1", "offset": "0", "origin": origin,
    }]);
    let flow = crate::emit::tests::wire_bytes(&flow).expect("JSON");
    let packages = crate::emit::tests::model_input([rpc.as_slice(), flow.as_slice()]).unwrap();
    let identity = |unit: &str| {
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n\
             model R = \"example/config-version\";\n\
             model F = \"example/flow\";\n\
             dimension Time;\nunit s : Time = rational(1, 1);\n\
             function noop using v(): Boolean pure {{ true }}\n\
             time R dense unit {unit};\n"
        );
        let graph = assemble_with_models(text.as_bytes(), &packages)
            .expect("the unit assembles")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap_or_else(|refusals| panic!("{unit}: {refusals:?}"));
        let dimension = graph.time_sources()[0].time_dimension.clone();
        let emission = emit_checked(&CheckedPackage::link(graph))
            .unwrap_or_else(|refusal| panic!("{unit} emits: {refusal:?}"));
        // The emitted timed root references the checked time dimension.
        let wire = wire(&emission);
        let [root] = nodes(&wire)
            .iter()
            .filter(|node| node["semantic_form"] == "timed_model")
            .collect::<Vec<_>>()[..]
        else {
            panic!("{unit}: one emitted timed root");
        };
        let emitted = root["body"]["members"]
            .as_array()
            .and_then(|members| {
                members
                    .iter()
                    .find(|member| member["name"] == "time_dimension")
            })
            .map(|member| member["value"]["target"].clone())
            .expect("the root's time dimension");
        assert_eq!(
            fsl_foundation::node_wire::node_key_from_json(&emitted, &bounds, &storage).unwrap(),
            dimension,
            "{unit}"
        );
        dimension
    };
    let rpc = identity("R::ms");
    let flow = identity("F::sec");
    let own = identity("s");
    // The three selected time dimensions remain distinct.
    for (left, right) in [(&rpc, &flow), (&rpc, &own), (&flow, &own)] {
        assert_ne!(left, right);
    }
}

/// FSpec FR-825: the timed-model writer re-encodes an admitted base package
/// whose scalar function carries `claim`/`value_validity` records, with a
/// changed tick period that renames the timed nodes. No record or row names a
/// timed node, so the rows are carried unchanged: the strict reader admits
/// the result, each record keeps its `generated` source-map entry, and
/// removing `requirement_items` from it is refused at `/requirement_items`.
/// Re-pointing renamed ids is covered by the monitor final-writer tests.
#[trace("FR-230-AC-32")]
#[test]
fn the_timed_model_writer_carries_value_validity_rows_through_a_rename() {
    let (bounds, storage) = crate::emit::tests::execution();
    // `ConfigVersion` carries a type invariant, so the reseal has a non-empty
    // table to carry beside its timed model.
    let mut domain: serde_json::Value =
        serde_json::from_str(config_version_unit::DOMAIN_PACKAGE).expect("the domain package");
    let owner = "ix://example/config-version/ConfigVersion";
    domain["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|declared| declared["identity"] == owner)
        .expect("ConfigVersion")["clauses"] = serde_json::json!([{
        "identity": format!("{owner}/NonNegative"), "language": "filament",
        "clauseId": "NonNegative", "text": "self.versionNumber >= 0",
        "origin": {"generated": {"generatorIdentity": format!("{owner}/NonNegative"),
            "generatorVersion": "1.0.0",
            "inputIdentities": [format!("{owner}/NonNegative")]}},
    }]);
    let document = super::wire_bytes(&domain).expect("the domain package serializes");
    let document = document.as_slice();
    let packages = crate::emit::tests::model_input([document]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n",
    );
    // contract-ir reader defect A (QSL-2776 chain): the else branch holds a
    // scalar operation (`x * 1`, not `x`) until the reader accepts a branch
    // frame no record cites.
    let unit = format!(
        "{unit}dimension Time;\nunit ms : Time = rational(1, 1);\ntime Config tick ConfigVersion::attemptUpdate period 1 ms unit ms;\n\
         function f using v(x: Int[0, 9], p: Boolean): Int[0, 10] pure {{ if p then x + 1 else x * 1 }}\n"
    );
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the tick source checks: {refusals:?}"));
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the tick model emits");
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(package_identity(document), document.to_vec())
        .expect("a fresh evidence key");
    let limits = V2ReadLimits::fixture().for_ir();
    let read =
        |bytes: &[u8]| filament_contract_model::read_checked_package(bytes, limits, &evidence);
    let base = match read(emission.package().bytes()) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(base) => base,
        other => panic!("the base reads: {other:?}"),
    };
    assert!(
        base.requirement_items()
            .iter()
            .any(|row| row.record.is_some()),
        "the scalar function carries value-validity records"
    );
    let mut typed = TimedModelNodes::from_admitted(&base, &bounds, &storage)
        .expect("the tick model reads back");
    let [timed] = typed.as_mut_slice() else {
        panic!("one timed model reads back");
    };
    timed.source.period = Some("3/2".to_owned());
    let re_emitted = crate::emit::emit_timed_models(&base, &typed, crate::EmitLimits::fixture())
        .expect("the changed tick model re-emits");
    let reread = match read(re_emitted.package().bytes()) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(reread) => reread,
        other => panic!("the re-emitted value-validity rows read: {other:?}"),
    };
    // The reseal of a package with a timed selection carries the base's
    // non-empty invariant table unchanged.
    let carried = wire["type_invariant_forms"]
        .as_array()
        .expect("a complete table");
    assert_eq!(carried.len(), 1, "the original clause is carried");
    assert_eq!(
        super::wire(&re_emitted)["type_invariant_forms"],
        wire["type_invariant_forms"]
    );
    let source_id = |package: &filament_contract_model::CheckedPackageV2| {
        package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.semantic_form.as_ref() == "time_source")
            .map(|node| node.node_id.clone())
            .expect("one time source")
    };
    assert_ne!(
        source_id(&reread),
        source_id(&base),
        "the timed nodes are renamed"
    );
    assert_eq!(reread.requirement_items(), base.requirement_items());
    for record in reread
        .requirement_items()
        .iter()
        .filter_map(crate::emit::value_validity_requirements::value_record)
    {
        assert_eq!(
            reread
                .source_map()
                .iter()
                .filter(|entry| entry.node_id == record.node
                    && entry.role == filament_contract_model::CheckedOccurrenceRole::Generated)
                .count(),
            1,
            "each record keeps its generated source-map entry"
        );
    }

    let mut stripped: Value = serde_json::from_slice(re_emitted.package().bytes()).unwrap();
    stripped
        .as_object_mut()
        .unwrap()
        .remove("requirement_items")
        .expect("the re-emitted package carries requirement_items");
    let stripped = serde_json::to_vec(&stripped).unwrap();
    let refusal = match read(&stripped) {
        filament_contract_model::CheckedPackageDispatchResult::Refused(refusal) => refusal,
        other => panic!("record nodes without rows are refused: {other:?}"),
    };
    assert_eq!(
        refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidPackage
    );
    assert_eq!(
        refusal.cause,
        Some(filament_contract_model::CheckedPackageRefusalCause::InvalidValue)
    );
    assert_eq!(
        refusal
            .loci
            .first()
            .and_then(|locus| locus.path.as_ref())
            .map(|path| path.as_str()),
        Some("/requirement_items"),
        "{refusal:?}"
    );
}

/// Design 10c, `declared_unit_of` and the T5 unit literal (F7): a declared
/// unit node reads as the quantity of its producer-issued `DeclaredUnit`
/// identity row on the reader route and the literal route alike, and, with no
/// row to select, as the unit its own structural key declares, which is the
/// same unit.
#[test]
fn a_declared_unit_reads_alike_on_the_reader_and_literal_routes() {
    use crate::reader_protocol_projection::route_types_of;
    use filament_exact::ValueType;

    let document = package_units_document();
    let packages = crate::emit::tests::model_input([document.as_slice()]).unwrap();
    let unit = config_version_unit::unit_text().replace(
        "profile v = \"filament.model.complete/v1\";\n",
        "profile v = \"filament.model.complete/v1\";\nprofile t = \"filament.temporal.complete/v1\";\n",
    );
    let unit = format!("{unit}time Config dense unit Config::ms;\n");
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .unwrap()
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap();
    let emission = emit_checked(&CheckedPackage::link(graph)).unwrap();
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(package_identity(&document), document)
        .unwrap();
    let filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) =
        filament_contract_model::CheckedPackageV2::read(
            emission.package().bytes(),
            filament_contract_model::CheckedPackageReadLimits::bounded(),
            &evidence,
        )
    else {
        panic!("the genuine unit package admits");
    };
    let mut budget = filament_contract_model::NativeJoinBudget::new(10_000_000, 10_000_000);
    let rows = crate::emit::identity_rows::identity_rows(&emission, &package, &mut budget).unwrap();
    let (declaration, declared) = rows
        .declarations()
        .iter()
        .find_map(|row| match &row.exact_identity {
            filament_contract_model::SelectedExactIdentity::DeclaredUnit(unit) => {
                Some((row.structural_node.clone(), unit.clone()))
            }
            _ => None,
        })
        .expect("a producer-issued declared unit row");
    let selected = rows.selected(&package, &mut budget).unwrap();
    let expected = ValueType::Quantity(declared);

    let read = route_types_of(&package, &emission, selected, &declaration)
        .expect("the admitted package has a projection index");
    assert_eq!(read.declared.as_ref(), Some(&expected));
    assert_eq!(read.literal.as_ref(), Some(&expected));
    let read = route_types_of(&package, &emission, Default::default(), &declaration)
        .expect("the admitted package has a projection index");
    assert_eq!(read.declared.as_ref(), Some(&expected));
    assert_eq!(read.literal.as_ref(), Some(&expected));
}
