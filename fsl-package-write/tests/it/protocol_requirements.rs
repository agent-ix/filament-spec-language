// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer conformance and strict admission of authored temporal requirements.

use filament_contract_model::{
    read_checked_package, CheckedPackageDispatchResult, CheckedPackageReadLimits,
    CheckedPackageRefusalCause as Cause, CheckedPackageRefusalCode as Code,
};
use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_foundation::SourceIdentity;
use fsl_package_base::Emission;
use fsl_package_write::{emit, CheckedPackage, EmitLimits, EmitRequest};
use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::admit_units;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const MODEL: &[u8] = include_bytes!("../../../tests/fixtures/spine-model.semantic-ir.json");
const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n";
const MODEL_SELECTION: &str = "model M = \"acme/orders\";\n";
const TEMPORAL: &str = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";
const CARRIER: &str = "protocol_requirement_occurrences";

fn checked(name: &str, order: [usize; 3]) -> CheckedPackage {
    let predicate = format!(
        "{HEADER}{TEMPORAL}profile v = \"filament.value.complete/v1\";\n{MODEL_SELECTION}\
         predicate Positive using v(amount: Boolean): Boolean {{ amount }}\n\
         temporal Earlier using inf over (view: M::Widget) clock \"model-steps\" \
         on origin {{ always holds(Positive(true)) }}\n"
    );
    let temporal = |name| {
        format!(
            "temporal {name} using inf over (view: M::Widget) clock \"model-steps\" \
         on each (started: M::Widget) when (Positive(true)) {{ always holds(Positive(true)) }}\n"
        )
    };
    let claims = format!(
        "{HEADER}{TEMPORAL}{MODEL_SELECTION}{}{}",
        temporal("Due"),
        temporal("Twin")
    );
    let protocol = |name, requirements| {
        format!(
        "protocol {name} using p over (view: M::Widget) on origin {{\n\
         role Service on M::Widget;\n{requirements}\n\
         run sequence Main {{ event Happened by Service as (happened: Boolean) {{ Positive(happened) }}; }}\n\
         finish Closed as (closed: Boolean) {{ Positive(closed) }};\n}}\n"
    )
    };
    let controls = format!(
        "{HEADER}profile p = \"filament.protocol.finite-global/v1\";\n{MODEL_SELECTION}{}{}",
        protocol(
            "Flow",
            "requires temporal Due;\nrequires temporal Due;\nrequires temporal Twin;"
        ),
        protocol(
            "Other",
            "requires temporal Earlier;\nrequires temporal Due;"
        ),
    );
    let sources = [("a", predicate), ("b", claims), ("c", controls)];
    let parser = fsl_cst::ParserContext::new();
    let units = order.map(|index| {
        let (identity, text) = &sources[index];
        let parsed = fsl_cst::parse(
            &parser,
            SourceIdentity::new("repo", *identity),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:#?}", parsed.diagnostics());
        (
            parsed.source().reference().clone(),
            fsl_forms::build_unit(&parsed).unwrap(),
        )
    });
    let limit = 1 << 32;
    let bounds = Bounds::new(
        ValueLimits {
            integer_bits: limit,
            decimal_digits: limit,
            scale_expansion: limit,
            text_input_bytes: limit,
            text_scalars: limit,
            normalized_scalars: limit,
            unit_edges: limit,
            value_occurrences: limit,
        },
        Cancel::new(),
    );
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 32);
    let models = fsl_model_intake::package_input([MODEL], &bounds, &storage).unwrap();
    let selected = admit_units(
        &units
            .iter()
            .map(|(_, unit)| unit.selections().models.as_slice())
            .collect::<Vec<_>>(),
        &models,
        ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let graph = PackageDeclarations::assemble_units(
        name.to_owned(),
        units.into(),
        selected,
        Vec::new(),
        AssemblyLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap()
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .unwrap();
    assert_eq!(
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .map(|clause| clause.clause().name())
            .collect::<Vec<_>>(),
        ["Earlier", "Due", "Twin"],
    );
    CheckedPackage::link(graph)
}

fn read(emission: &Emission, bytes: &[u8]) -> CheckedPackageDispatchResult {
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document("acme/orders", MODEL)
        .unwrap();
    read_checked_package(bytes, CheckedPackageReadLimits::bounded(), &evidence)
}

#[test]
#[trace(
    "FR-218-AC-38",
    "FSpec-FR-464-AC-29",
    "FSpec-FR-464-AC-30"
)]
fn sibling_requirements_preserve_occurrences_and_both_positions() {
    let forward = checked("temporal-requirements", [0, 1, 2]);
    let reverse = checked("temporal-requirements", [2, 1, 0]);
    let foreign = checked("foreign-requirements", [0, 1, 2]);
    let request = EmitRequest::new(EmitLimits::fixture());
    let forward = emit(&forward, &request).unwrap();
    let reverse = emit(&reverse, &request).unwrap();
    let foreign = emit(&foreign, &request).unwrap();
    let bytes = forward.package().bytes();
    assert_eq!(bytes, reverse.package().bytes());
    let admitted = match read(&forward, bytes) {
        CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the producer's full package must admit: {other:?}"),
    };
    let bindings = admitted
        .protocol_requirement_occurrences()
        .unwrap()
        .collect::<Vec<_>>();
    let authored = bindings
        .iter()
        .map(|binding| {
            (
                binding.temporal_name.name.as_ref(),
                binding.row.requirement_position,
                binding.row.temporal_declaration_position,
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        authored,
        [
            ("Due", 0, 1),
            ("Twin", 2, 2),
            ("Earlier", 0, 0),
            ("Due", 1, 1)
        ]
    );
    assert_eq!(
        bindings[0].row.required_temporal,
        bindings[1].row.required_temporal
    );
    assert_ne!(
        bindings[0].row.temporal_occurrence,
        bindings[1].row.temporal_occurrence
    );
    assert_eq!(
        bindings[0].row.temporal_occurrence,
        bindings[3].row.temporal_occurrence
    );
    assert_ne!(bindings[0].row.protocol, bindings[3].row.protocol);
    for binding in &bindings {
        assert_eq!(
            binding.protocol_source.ordinal,
            binding.row.protocol_occurrence.ordinal
        );
        assert_eq!(
            binding.temporal_source.ordinal,
            binding.temporal_name.occurrence
        );
        let decl = &binding.temporal_name.declaration_region;
        assert!(binding
            .temporal_source
            .regions
            .iter()
            .any(|region| region.source == decl.source
                && decl.start <= region.start
                && decl.end >= region.end));
    }
    assert_ne!(
        bindings[0].protocol_source.regions[0].source,
        bindings[0].temporal_name.declaration_region.source
    );

    let wire: Value = serde_json::from_slice(bytes).unwrap();
    let foreign_wire: Value = serde_json::from_slice(foreign.package().bytes()).unwrap();
    assert!(matches!(
        read(&foreign, foreign.package().bytes()),
        CheckedPackageDispatchResult::AdmittedV2(_)
    ));
    let mut legacy = wire.clone();
    legacy.as_object_mut().unwrap().remove(CARRIER);
    match read(&forward, &serde_json::to_vec(&legacy).unwrap()) {
        CheckedPackageDispatchResult::AdmittedV2(legacy) => {
            assert_eq!(
                legacy.protocol_requirement_occurrences().err(),
                Some(filament_contract_model::UnavailableProtocolRequirementProvenance)
            );
            assert_eq!(
                legacy.protocol_activation_relation(),
                admitted.protocol_activation_relation()
            );
        }
        other => panic!("the legacy package keeps its structural activation: {other:?}"),
    }
    let rows = &wire[CARRIER];
    let role = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["semantic_form"] == "role")
        .expect("the package contains a protocol role")["node_id"]
        .clone();
    let mut unknown = rows[0]["required_temporal"].clone();
    unknown["ordinal"] = json!(999);
    let invalid = Cause::InvalidValue;
    let conflict = Cause::ConflictingDefinition;
    for (index, member, value, code, cause) in [
        (
            0,
            "required_temporal",
            role,
            Code::IllTyped,
            Cause::OperatorIneligible,
        ),
        (
            0,
            "required_temporal",
            unknown,
            Code::InvalidPackage,
            invalid,
        ),
        (
            0,
            "required_temporal",
            foreign_wire[CARRIER][0]["required_temporal"].clone(),
            Code::InvalidPackage,
            invalid,
        ),
        (
            0,
            "required_temporal",
            rows[2]["required_temporal"].clone(),
            Code::InvalidPackage,
            invalid,
        ),
        (
            2,
            "protocol",
            rows[0]["protocol"].clone(),
            Code::InvalidPackage,
            invalid,
        ),
        (
            0,
            "temporal_occurrence",
            json!({"role":"claim","ordinal":999}),
            Code::InvalidPackage,
            invalid,
        ),
        (
            3,
            "temporal_declaration_position",
            json!(3),
            Code::InvalidPackage,
            conflict,
        ),
    ] {
        let mut edited = wire.clone();
        edited[CARRIER][index][member] = value;
        let pointer_member = if member == "protocol" {
            "required_temporal"
        } else {
            member
        };
        let path = format!("/{CARRIER}/{index}/{pointer_member}");
        match read(&forward, &serde_json::to_vec(&edited).unwrap()) {
            CheckedPackageDispatchResult::Refused(refusal) => {
                assert_eq!(refusal.code, code, "{path}: {refusal:?}");
                assert_eq!(refusal.cause, Some(cause), "{path}: {refusal:?}");
                assert_eq!(refusal.loci[0].path.as_ref().unwrap().as_str(), path);
            }
            other => panic!("mutation at {path} must refuse: {other:?}"),
        }
    }
    let mut missing = wire.clone();
    missing[CARRIER].as_array_mut().unwrap().drain(..2);
    let mut duplicate = wire.clone();
    duplicate[CARRIER]
        .as_array_mut()
        .unwrap()
        .insert(1, rows[0].clone());
    for (wire, cause, path) in [
        (missing, invalid, format!("/{CARRIER}")),
        (duplicate, conflict, format!("/{CARRIER}/1")),
    ] {
        match read(&forward, &serde_json::to_vec(&wire).unwrap()) {
            CheckedPackageDispatchResult::Refused(refusal) => {
                assert_eq!(refusal.code, Code::InvalidPackage, "{refusal:?}");
                assert_eq!(refusal.cause, Some(cause), "{refusal:?}");
                assert_eq!(refusal.loci[0].path.as_ref().unwrap().as_str(), path);
            }
            other => panic!("mutation at {path} must refuse: {other:?}"),
        }
    }
}
