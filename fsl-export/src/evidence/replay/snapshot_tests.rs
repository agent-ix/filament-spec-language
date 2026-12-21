// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reference conversion stays behind the private native replay boundary.

use super::*;
use ix_trace_rs::trace;

#[test]
#[trace("FR-1022-AC-18")]
fn reference_snapshot_values_reuse_the_source_population_identity() {
    use filament_exact::{Cancel, StorageBudget, StorageClass, ValueLimits};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
        SubjectRunLimits,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(ValueLimits::default(), &cancel);
    let storage = StorageBudget::new(StorageClass::Builder, 64 * 1024 * 1024);
    let packages = fsl_model_intake::package_input(
        [include_bytes!(
            "../../../../fsl-command/tests/fixtures/cli-contract/counter.semantic-ir.json"
        )
        .as_slice()],
        &bounds,
        &storage,
    )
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
        &bounds,
        &storage,
    )
    .unwrap();
    let graph = fsl_semantics::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "reference-conversion".to_owned(),
        unit,
        models,
        Vec::new(),
        &bounds,
        &storage,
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
    let bounds = fsl_replay_spine::route::test_bounds();
    let mut ctx = test_ctx(&bounds);
    let system = ModelSystem::new(
        ModelSimulationRequest {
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
                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        &mut ctx,
    )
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
        &system,
        &[],
        &ctx,
    )
    .expect("the route admits reference decoding")
    .expect("the reference decodes");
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
#[trace("FR-1022-AC-18")]
fn a_tlc_enum_with_wrong_binding_is_not_decoded() {
    let mut fixture = enum_replay_fixture();
    let name_map = fixture.assembled.export["name_map"]
        .as_array_mut()
        .expect("the export has a name map");
    let row = name_map
        .iter_mut()
        .find(|entry| entry["name"] == "e_B__A")
        .expect("the export includes B_A");
    row["binding"] = json!("ix://foreign/enum-type");

    assert_eq!(
        reproduces(&fixture.assembled, &fixture.trace, "Bounded")
            .expect("model expansion is admitted"),
        Err(ReplayMismatch::StateNotDecoded)
    );
}

#[test]
#[trace("FR-1022-AC-18")]
fn a_tlc_enum_with_foreign_or_unexported_token_is_not_decoded() {
    for token in ["e_B", "e_foreign"] {
        let mut fixture = enum_replay_fixture();
        fixture.trace.states[0]
            .variables
            .values_mut()
            .next()
            .unwrap()["queue-east"]["fld_value"] = json!(token);

        assert_eq!(
            reproduces(&fixture.assembled, &fixture.trace, "Bounded")
                .expect("model expansion is admitted"),
            Err(ReplayMismatch::StateNotDecoded),
            "{token} cannot stand for State::B_A"
        );
    }
}

#[test]
#[trace("FSpec-FR-814")]
fn enum_export_name_map_binds_each_case_to_its_variant_type() {
    let fixture = enum_replay_fixture();
    let bounds = fsl_replay_spine::route::test_bounds();
    let ctx = test_ctx(&bounds);
    let type_node = fsl_semantics::model::key::model_declaration_key(
        "test/counter",
        "model",
        "variant_type",
        "ix://test/counter/State",
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("the enum type has a model declaration key");
    let type_node =
        fsl_foundation::node_wire::node_key_to_text(&type_node, ctx.bounds(), ctx.builder())
            .expect("the enum type node has wire text")
            .as_str()
            .to_owned();
    let actual = fixture.assembled.export()["name_map"]
        .as_array()
        .expect("the export has a name map")
        .iter()
        .filter_map(|entry| {
            (entry["binding"].as_str() == Some(type_node.as_str())).then_some(())?;
            let name = entry["name"].as_str()?;
            name.starts_with("e_")
                .then(|| (name.to_owned(), type_node.clone()))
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

#[test]
#[trace("FSpec-FR-814")]
fn enum_snapshot_values_require_exact_token_and_variant_type_binding() {
    let fixture = enum_replay_fixture();
    let bounds = fixture.assembled.replay.bounds();
    let mut ctx = test_ctx(&bounds);
    let system = fixture
        .assembled
        .replay
        .model_system(&mut ctx)
        .expect("the route is not stopped")
        .expect("the typed initial model admits");
    let type_key = system
        .populations()
        .first()
        .and_then(|population| population.member_types.first())
        .expect("the counter population has one object type");
    let fields = system
        .reference_model()
        .fields(type_key, ctx.bounds(), ctx.builder())
        .expect("the counter fields read")
        .expect("the counter type exists");
    let name_map = fixture.assembled.export()["name_map"]
        .as_array()
        .expect("the export has a name map");
    let value_field = fields
        .iter()
        .find(|field| field.name == "value")
        .expect("the State field exists");
    let underscore_field = fields
        .iter()
        .find(|field| field.name == "enumUnder")
        .expect("the E_ field exists");
    let plain_field = fields
        .iter()
        .find(|field| field.name == "enumPlain")
        .expect("the E field exists");

    let cases = [
        (value_field, "e_A", "ix://test/counter/State", "A"),
        (value_field, "e_B__A", "ix://test/counter/State", "B_A"),
        (underscore_field, "e_B", "ix://test/counter/E_", "B"),
        (plain_field, "e___B", "ix://test/counter/E", "_B"),
        (
            underscore_field,
            "e_Shared",
            "ix://test/counter/E_",
            "Shared",
        ),
        (plain_field, "e_Shared", "ix://test/counter/E", "Shared"),
    ];
    for (field, token, enum_type, case) in cases {
        assert_eq!(
            snapshot_value(
                &json!(token),
                &field.value_type,
                field.optional,
                &system,
                name_map,
                &ctx,
            )
            .expect("the route admits enum decoding"),
            Some(json!({"variant":{"type":enum_type,"case":case}})),
            "{enum_type}::{case} decodes from its exact emitted token and binding"
        );
    }
    assert_eq!(
        snapshot_value(
            &json!("e_B"),
            &value_field.value_type,
            value_field.optional,
            &system,
            name_map,
            &ctx,
        )
        .expect("the route admits enum decoding"),
        None,
        "e_B is foreign to State even though E_ exports it"
    );
    assert_eq!(
        snapshot_value(
            &json!("e_foreign"),
            &value_field.value_type,
            value_field.optional,
            &system,
            name_map,
            &ctx,
        )
        .expect("the route admits enum decoding"),
        None,
        "a token the exporter did not emit is refused"
    );
    let mut duplicate_name = name_map.to_vec();
    let b_a = duplicate_name
        .iter()
        .find(|entry| entry["name"] == "e_B__A")
        .expect("the exporter emits B_A")
        .clone();
    duplicate_name.push(b_a);
    assert_eq!(
        snapshot_value(
            &json!("e_B__A"),
            &value_field.value_type,
            value_field.optional,
            &system,
            &duplicate_name,
            &ctx,
        )
        .expect("the route admits enum decoding"),
        None,
        "duplicate exported bindings fail closed"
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

    let source_identity = fsl_foundation::SourceIdentity::new("test", "enum-replay");
    let cancel = filament_exact::Cancel::new();
    let bounds =
        fsl_replay_spine::route::route_bounds(filament_exact::ValueLimits::default(), &cancel);
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 64 * 1024 * 1024);
    let source = "language \"ix:native\" edition \"1-draft\";\
profile paths = \"filament.temporal.infinite-trace/v1\";\
model Queue = \"test/counter\";\
temporal Bounded using paths over (q: Queue::Counter) clock \"model-steps\" on origin { always holds(false) }\n";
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
    let enum_type = model["types"][0].clone();
    let mut underscore_enum = enum_type.clone();
    underscore_enum["identity"] = json!("ix://test/counter/E_");
    underscore_enum["displayName"] = json!("E_");
    underscore_enum["origin"]["generated"]["generatorIdentity"] = json!("ix://test/counter/E_");
    underscore_enum["origin"]["generated"]["inputIdentities"] = json!(["ix://test/counter/E_"]);
    underscore_enum["variants"] = json!([
        {"identity": "ix://test/counter/variant/E_-B", "name": "B", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}},
        {"identity": "ix://test/counter/variant/E_-Shared", "name": "Shared", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}}
    ]);
    let mut plain_enum = enum_type;
    plain_enum["identity"] = json!("ix://test/counter/E");
    plain_enum["displayName"] = json!("E");
    plain_enum["origin"]["generated"]["generatorIdentity"] = json!("ix://test/counter/E");
    plain_enum["origin"]["generated"]["inputIdentities"] = json!(["ix://test/counter/E"]);
    plain_enum["variants"] = json!([
        {"identity": "ix://test/counter/variant/E-B", "name": "_B", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}},
        {"identity": "ix://test/counter/variant/E-Shared", "name": "Shared", "origin": {"source": {"sourceIdentity": "ix://test/counter/spec", "path": "spec.qspec", "startLine": 1, "startColumn": 1}}}
    ]);
    model["types"]
        .as_array_mut()
        .unwrap()
        .extend([underscore_enum, plain_enum]);
    let mut enum_under_field = model["types"][1]["fields"][0].clone();
    enum_under_field["identity"] = json!("ix://test/counter/Counter/enumUnder");
    enum_under_field["name"] = json!("enumUnder");
    enum_under_field["typeRef"] = json!("ix://test/counter/E_");
    let mut enum_plain_field = enum_under_field.clone();
    enum_plain_field["identity"] = json!("ix://test/counter/Counter/enumPlain");
    enum_plain_field["name"] = json!("enumPlain");
    enum_plain_field["typeRef"] = json!("ix://test/counter/E");
    model["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .extend([enum_under_field, enum_plain_field]);
    let model_bytes = serde_json::to_vec(&model).expect("modified model serializes");
    let packages = fsl_model_intake::package_input([model_bytes.as_slice()], &bounds, &storage)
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
    let selected = select(&parsed, &packages, limits.model, &bounds, &storage)
        .expect("the enum model is selected")
        .into_value();
    let checked = check(
        &parsed,
        UnitCheckOptions::new(
            "enum-replay".to_owned(),
            &selected,
            &DependencyInput::default(),
            limits,
            &bounds,
            &storage,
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
                "fields": {
                    "value": {"variant": {"type": "ix://test/counter/State", "case": "B_A"}},
                    "enumUnder": {"variant": {"type": "ix://test/counter/E_", "case": "B"}},
                    "enumPlain": {"variant": {"type": "ix://test/counter/E", "case": "_B"}}
                }}]}]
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
    let map_bounds = fsl_replay_spine::route::test_bounds();
    let map_context = test_ctx(&map_bounds);
    let mapped = crate::map_compiled_package(
        &checked,
        &admitted,
        (source, "test", "enum-replay"),
        &[model_bytes],
        Some(&initial_document),
        &crate::MapSelection::new(crate::Target::Tla, &obligation, &protocols, false),
        &crate::ExportRequestLimits::default().effective(),
        &map_bounds,
        map_context.builder(),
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
        fsl_replay_spine::route::test_limits(),
        checked,
        packages,
        Some(initial),
        limits,
        "test/counter".to_owned(),
    );
    let bounds = replay.bounds();
    let mut ctx = test_ctx(&bounds);
    let system = replay
        .model_system(&mut ctx)
        .expect("the route is not stopped")
        .expect("the typed initial model admits");
    let type_key = system
        .populations()
        .first()
        .and_then(|population| population.member_types.first())
        .expect("the counter population has one object type");
    let Some(type_node) = fsl_semantics::model::key::declaring_node_key(
        type_key,
        "test/counter",
        ctx.bounds(),
        ctx.builder(),
    )
    .expect("the object type declaration lookup is admitted") else {
        panic!("the object type has a declaring node");
    };
    let type_node =
        fsl_foundation::node_wire::node_key_to_text(&type_node, ctx.bounds(), ctx.builder())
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
    let enum_token = "e_B__A";
    let assembled = Assembled::new(json!({"name_map": name_map}), records, replay);
    let trace = tlc::Trace {
        variables: vec![variable.clone()],
        states: vec![tlc::TraceState {
            number: 1,
            variables: BTreeMap::from([(
                variable,
                json!({
                    "queue-east": {
                        "fld_value": enum_token,
                        "fld_enumUnder": "e_B",
                        "fld_enumPlain": "e___B"
                    }
                }),
            )]),
        }],
        actions: Vec::new(),
    };

    EnumReplayFixture { assembled, trace }
}

fn test_ctx(bounds: &filament_exact::Bounds) -> EvalContext<'_> {
    fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default())
}
