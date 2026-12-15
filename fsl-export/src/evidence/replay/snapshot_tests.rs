// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reference conversion stays behind the private native replay boundary.

use super::*;
use ix_trace_rs::trace;

#[test]
#[trace("FR-1022-AC-18")]
fn reference_snapshot_values_reuse_the_source_population_identity() {
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
        SubjectRunLimits,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let packages = fsl_model_intake::package_input([include_bytes!(
        "../../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
    )
    .as_slice()])
    .expect("the same counter model document admits");
    let source = b"language \"ix:native\" edition \"1-draft\";
profile v = \"filament.value.complete/v1\";
profile m = \"filament.model.complete/v1\";
model Queue = \"test/counter\";
pre SpaceAvailable using v on Queue::Counter::inc { self.value < 2 }
post AppendOne using v on Queue::Counter::inc { pre(self.value) < 2 and self.value = pre(self.value) + 1 }
invariant Bounded using m on Queue::Counter at current { self.value <= 2 }
";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("export-contracts", "reference-conversion"),
        "reference-conversion.native",
        source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the original counter program parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap();
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "reference-conversion".to_owned(),
        unit,
        models,
        Vec::new(),
    )
    .unwrap()
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the same counter contracts check");
    let package = fsl_package::CheckedPackage::link(graph);
    let original = json!({"format": "filament.state.snapshot/v1",
        "identity": {"authority": "contracts", "identity": "queue-start"},
        "observation": "current", "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "queue-start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": "0"}}}]}]});
    let reference = fsl_semantics::model::observation::DocumentRef {
        authority: "contracts".to_owned(),
        identity: "queue-start".to_owned(),
    };
    let snapshots = std::collections::BTreeMap::from([(
        reference.clone(),
        serde_json::to_vec(&original).unwrap(),
    )]);
    let system = ModelSystem::new(ModelSimulationRequest {
        input: ModelCheckInput::source(&package),
        packages: &packages,
        snapshots: &snapshots,
        initial: vec![reference],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: "test/counter".to_owned(),
                node: "ix://test/counter/counters".to_owned(),
            },
            keys: vec!["queue-east".to_owned()],
        }],
        limits: SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            meter: fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
            emit: fsl_package::EmitLimits::fixture(),
        },
    })
    .expect("the checked counter model admits");
    let target_key = system
        .populations()
        .first()
        .and_then(|p| p.member_types.first())
        .unwrap();
    let target = system.reference_model().type_identity(target_key).unwrap();
    let converted = snapshot_value(
        &json!("queue-east"),
        &ValueType::Reference(target),
        false,
        "unused-owner",
        &system,
        &[],
    )
    .unwrap();
    assert_eq!(
        converted["present"]["reference"]["population"],
        original["populations"][0]["population"]
    );
    assert_eq!(converted["present"]["reference"]["key"], "queue-east");
}

#[test]
#[trace("FR-1022-AC-18")]
fn tlc_enum_case_with_underscore_reproduces_from_export_name_map() {
    let fixture = enum_replay_fixture();
    assert_eq!(
        reproduces(&fixture.assembled, &fixture.trace, "Bounded")
            .expect("model expansion is admitted"),
        Ok(()),
        "the native replay reproduces the false temporal clause over B_A"
    );
}

#[test]
#[trace("FSpec-FR-814")]
fn enum_export_name_map_binds_each_case_to_its_variant_type() {
    let fixture = enum_replay_fixture();
    let type_node = fsl_semantics::model::key::model_declaration_key(
        "test/counter",
        "model",
        "variant_type",
        "ix://test/counter/State",
    )
    .expect("the enum type has a model declaration key");
    let type_node = fsl_foundation::node_wire::node_key_to_text(&type_node)
        .expect("the enum type node has wire text");
    let actual = fixture.assembled.export()["name_map"]
        .as_array()
        .expect("the export has a name map")
        .iter()
        .filter_map(|entry| {
            let name = entry["name"].as_str()?;
            name.starts_with("e_").then(|| {
                (
                    name.to_owned(),
                    entry["binding"].as_str().unwrap_or_default().to_owned(),
                )
            })
        })
        .collect::<Vec<_>>();

    assert_eq!(
        actual,
        vec![
            ("e_A".to_owned(), type_node.clone()),
            ("e_B__A".to_owned(), type_node),
        ],
        "enum names are ordered and bound to their variant type declaration"
    );
}

struct EnumReplayFixture {
    assembled: Assembled,
    trace: tlc::Trace,
}

fn enum_replay_fixture() -> EnumReplayFixture {
    use crate::evidence::{InitialSnapshot, ReplayDerivation};
    use fsl_replay::spine::{
        check, package_with_temporal_selections, parse, select, DependencyInput, ParseRequest,
        SpineLimits, SuppliedObservation, UnitCheckOptions,
    };
    use std::collections::BTreeMap;

    let source = "language \"ix:native\" edition \"1-draft\";\
profile paths = \"filament.temporal.infinite-trace/v1\";\
model Queue = \"test/counter\";\
temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin { always holds(false) }\n";
    let source_identity = fsl_foundation::SourceIdentity::new("test", "enum-replay");
    let cancel = filament_exact::Cancel::new();
    let limits = SpineLimits::default();

    let mut model: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
    ))
    .expect("counter model fixture is JSON");
    model["constructs"][2] = json!({
        "kind": {"module": "test/counter", "name": "variant_type"},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none",
            "shape": "enumeration",
            "members": {"variants": "required"},
            "meaning": "filament.meaning.model.variant-type/v1"
        }
    });
    model["types"][0] = json!({
        "identity": "ix://test/counter/State",
        "displayName": "State",
        "kind": {"module": "test/counter", "name": "variant_type"},
        "roles": [],
        "origin": {"generated": {"generatorIdentity": "ix://test/counter/State", "generatorVersion": "1.0.0", "inputIdentities": ["ix://test/counter/State"]}},
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "variants": [
            {"identity": "ix://test/counter/variant/State-A", "name": "A", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}},
            {"identity": "ix://test/counter/variant/State-B-A", "name": "B_A", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}}
        ]
    });
    model["types"][1]["fields"][0]["typeRef"] = json!("ix://test/counter/State");
    model["types"][1]["operations"] = json!([]);
    let model_bytes = serde_json::to_vec(&model).expect("modified model serializes");
    let packages = fsl_model_intake::package_input([model_bytes.as_slice()])
        .expect("the enum model document admits");

    let parsed = parse(
        &ParseRequest {
            source: &source_identity,
            path: "enum-replay.native",
            bytes: source.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("the temporal source parses")
    .into_value();
    let selected = select(&parsed, &packages, limits.model, &cancel)
        .expect("the enum model is selected")
        .into_value();
    let checked = check(
        &parsed,
        UnitCheckOptions::new(
            "enum-replay".to_owned(),
            &selected,
            &DependencyInput::default(),
            limits,
            &cancel,
        ),
    )
    .expect("the temporal source checks")
    .into_value();

    let initial_document = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "enum-replay-start"},
        "observation": "current",
        "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                "fields": {"value": {"variant": {"type": "ix://test/counter/State", "case": "B_A"}}}}]}]
    });
    let supplied = SuppliedObservation::from_document(
        "enum-replay-start",
        serde_json::to_vec(&initial_document).unwrap(),
    )
    .expect("the initial observation admits");
    let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
        supplied.reference.clone(),
        supplied.bytes,
    )]);
    let initial = InitialSnapshot::new(initial_document.clone(), supplied.reference, snapshots);

    let emitted = package_with_temporal_selections(&checked, &[], limits.package, &cancel)
        .expect("the checked package emits")
        .into_value();
    let evidence = fsl_package::checked_package_evidence(&packages, &BTreeMap::new())
        .expect("the source model evidence admits");
    let mut budget = limits.imports.native_join_budget();
    let admitted = fsl_package::admit_checked_package_with_evidence(
        emitted.package().bytes(),
        &evidence,
        limits.imports,
        &mut budget,
    )
    .expect("the checked package admits");
    let obligation = ["Bounded".to_owned()];
    let protocols = [];
    let mapped = crate::map_compiled_package(
        &checked,
        &admitted,
        (source, "test", "enum-replay"),
        &[model_bytes],
        Some(&initial_document),
        &crate::MapSelection::new(crate::Target::Tla, &obligation, &protocols, false),
        &crate::ExportRequestLimits::default().effective(),
    )
    .expect("the real exporter maps the checked package");
    let crate::Mapped::Assembled {
        name_map, records, ..
    } = mapped
    else {
        panic!("the TLA export assembles");
    };

    let replay = ReplayDerivation::new(
        cancel,
        checked,
        packages,
        Some(initial),
        limits,
        "test/counter".to_owned(),
    );
    let system = replay
        .model_system()
        .expect("the typed initial model admits");
    let type_key = system
        .populations()
        .first()
        .and_then(|population| population.member_types.first())
        .expect("the counter population has one object type");
    let type_node = fsl_semantics::model::key::declaring_node_key(type_key, "test/counter")
        .expect("the object type has a declaring node");
    let type_node = fsl_foundation::node_wire::node_key_to_text(&type_node)
        .expect("the object type node has wire text");
    let variable = name_map
        .iter()
        .find(|entry| {
            entry["node"].as_str() == Some(type_node.as_str())
                && entry["name"]
                    .as_str()
                    .is_some_and(|name| name.starts_with("v_"))
        })
        .and_then(|entry| entry["name"].as_str())
        .expect("the export name map contains the object variable")
        .to_owned();
    let enum_token = name_map
        .iter()
        .find_map(|entry| entry["name"].as_str().filter(|name| name.ends_with("B__A")))
        .expect("the exporter emits the B_A enum token")
        .to_owned();
    let assembled = Assembled::new(json!({"name_map": name_map}), records, replay);
    let trace = tlc::Trace {
        variables: vec![variable.clone()],
        states: vec![tlc::TraceState {
            number: 1,
            variables: BTreeMap::from([(
                variable,
                json!({"queue-east": {"fld_value": enum_token}}),
            )]),
        }],
        actions: Vec::new(),
    };

    EnumReplayFixture { assembled, trace }
}
