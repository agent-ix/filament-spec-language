// SPDX-License-Identifier: AGPL-3.0-or-later
//! The dispatch model over `test/orders`: its document, effective view,
//! simulation package and objects. The protocol binary loads this file as
//! `crate::state_model_family`; the binary that holds the state-model family
//! tests (`it/state_model_family.rs`) re-exports it.

use crate::support::route;
use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_exact::{EffectiveId, FieldValue, ObjectId, ObjectReference, Value, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    checked_dispatch_operation, DispatchRoot, OperationClauses, PackageDeclarations,
};
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationMeter};
use fsl_semantics::model::dispatch::GeneralizationClosure;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord};
use fsl_semantics::model::intake::SelectedModel;
use fsl_semantics::model::normalize::{normalize, EffectiveView, NormalizeOutcome};
use fsl_semantics::model::object_environment::ObjectEnvironment;

pub(crate) const A: &str = "ix://test/orders/A";
pub(crate) const C: &str = "ix://test/orders/C";
pub(crate) const READY: &str = "ix://test/orders/A/ready";
pub(crate) const POPULATION: &str = "ix://test/orders/pop";

pub(crate) fn key(name: &str) -> DeclarationKey {
    DeclarationKey::fixture(name)
}

pub(crate) fn model_document() -> Vec<u8> {
    model_document_over(false)
}

/// The dispatch model's document; with `wobble`, `A` also declares an
/// operation `wobble()` that writes `flag` and has no contract.
pub(crate) fn model_document_over(wobble: bool) -> Vec<u8> {
    let source = include_str!("../../../examples/config-version/model.semantic-ir.json")
        .replace("example/config-version", "test/orders")
        .replace("ConfigVersion", "A")
        .replace("config_history", "pop")
        .replace("attemptUpdate", "ready")
        .replace("versionNumber", "flag")
        .replace("parent", "next");
    let mut document: serde_json::Value = serde_json::from_str(&source).unwrap();
    document["constructs"]
        .as_array_mut()
        .unwrap()
        .retain(|node| node["kind"]["name"] != "value_type");
    document["types"]
        .as_array_mut()
        .unwrap()
        .retain(|node| node["kind"]["name"] == "object_type");
    let a = &mut document["types"][0];
    a["fields"][0]["typeRef"] = serde_json::json!("ix://filament/native/Boolean");
    a["fields"][1]["presence"] = serde_json::json!("required");
    a["operations"][0]["frame"]["modifies"] = serde_json::json!([]);
    let mut c = a.clone();
    c["fields"] = serde_json::json!([]);
    c["operations"] = serde_json::json!([]);
    let c: serde_json::Value = serde_json::from_str(&c.to_string().replace(A, C)).unwrap();
    document["types"].as_array_mut().unwrap().push(c);
    if wobble {
        let ready = document["types"][0]["operations"][0].clone();
        let mut wobble = ready;
        wobble["identity"] = serde_json::json!(format!("{A}/wobble"));
        wobble["name"] = serde_json::json!("wobble");
        wobble.as_object_mut().unwrap().remove("returns");
        wobble["frame"]["modifies"] = serde_json::json!([format!("{A}/flag")]);
        document["types"][0]["operations"]
            .as_array_mut()
            .unwrap()
            .push(wobble);
    }
    document["populations"][0]["members"] = serde_json::json!([A]);
    serde_json::to_vec(&document).unwrap()
}

pub(crate) fn view() -> EffectiveView {
    view_over(false)
}

pub(crate) fn view_over(wobble: bool) -> EffectiveView {
    let bytes = model_document_over(wobble);
    let document = fsl_model_intake::parse_document(
        &bytes,
        fsl_foundation::IntakeLimits::default()
            .with_input_bytes(u64::MAX)
            .with_sequence_maximum(u32::MAX),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the existing Semantic IR fixture parses");
    let selection = DomainPackageRef {
        identity: "test/orders".to_owned(),
    };
    let mut records = fsl_semantics::model::intake::read_records(
        &selection.identity,
        &document,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the route bounds admit the model document")
    .expect("the actual model document is admitted");
    // Main's published bridge consumes a supplied source body. Intake
    // intentionally does not parse operation bodies; this fixture attaches
    // the source Body declaration below, without automatic AR1 linking.
    for record in &mut records {
        if let DomainPackageRecord::OperationMember(operation) = record {
            operation.has_body = true;
        }
    }
    match normalize(
        &DomainPackage::new(selection, records),
        ModelNormalizationLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("normalization must succeed: {other:?}"),
    }
}

pub(crate) fn object_type(view: &EffectiveView) -> EffectiveId {
    view.type_identities()[&key(A)].clone()
}

pub(crate) fn declarations_over(
    body: &str,
    guard: bool,
    wobble: bool,
) -> (PackageDeclarations, EffectiveView, String) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let view = view_over(wobble);
    let selection = view.model_selection();
    let source = format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nprofile p = \"filament.protocol.finite-global/v1\";\nmodel M = {:?};\nfunction Guard using v(): Boolean pure {{ {guard} }}\nfunction Body using v(): Boolean pure {{ true }}\n{body}\n", selection.identity);
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "sm1"),
        "sm1.native",
        source.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses source");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds source");
    let model_span = unit.selections().models[0].span;
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![SelectedModel {
            alias: "M".to_owned(),
            span: model_span,
            view: view.clone(),
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        }],
        vec![],
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("assembly succeeds before any S3 assertion");
    let a = object_type(&view);
    let mut clauses = OperationClauses::default();
    clauses.member.insert(key(READY), "ready".to_owned());
    clauses.parameters.insert(
        key(READY),
        vec![("self".to_owned(), ValueType::Reference(a.clone()))],
    );
    clauses.result.insert(key(READY), ValueType::Boolean);
    clauses.own_body.insert(
        key(READY),
        declarations
            .functions
            .iter()
            .find(|function| function.name == "Body")
            .unwrap()
            .body
            .clone(),
    );
    clauses.own_precondition.insert(
        key(READY),
        declarations
            .functions
            .iter()
            .find(|function| function.name == "Guard")
            .unwrap()
            .body
            .clone(),
    );
    let bridge = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &DispatchRoot {
            key: key(READY),
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        declarations.source.clone(),
        "fixture".to_owned(),
        &mut NormalizationMeter::new(ModelNormalizationLimits::default()),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("main's dispatch bridge links the declared query");
    let offset = declarations.functions.len();
    for mut function in bridge.functions {
        // The bridge normally supplies opaque forms plus resolved signatures.
        // These fixture declarations instead use the actual source model name.
        function.parameters = vec![(
            "self".to_owned(),
            fsl_forms::TypeForm::name("M::A", model_span),
        )];
        function.result = fsl_forms::TypeForm::builtin(fsl_forms::BuiltinType::Boolean, model_span);
        declarations.functions.push(function);
    }
    declarations.model_clauses.extend(
        bridge
            .model_clauses
            .into_iter()
            .map(|(index, clause)| (index + offset, clause)),
    );
    declarations.dispatch_operations = bridge.dispatch_operations;
    declarations.dispatch_tables = bridge
        .dispatch_tables
        .into_iter()
        .map(|table| {
            let original = table.linked_for(&a).expect("one concrete model type");
            let candidate = filament_checked::construct::dispatch_candidate(
                original.body() + offset,
                original.precondition().map(|index| index + offset),
                original
                    .precondition_clauses()
                    .iter()
                    .map(|index| index + offset)
                    .collect(),
            );
            filament_checked::construct::dispatch_table(
                vec![(a.clone(), candidate)],
                table.candidate_count(),
            )
        })
        .collect();
    (declarations, view, source)
}

/// FR-120-AC-9's fixture: the checked package of `body` over this dispatch
/// model, and the domain package bytes it was checked against.
/// With `wobble`, as [`model_document_over`] takes it.
pub(crate) fn simulation_package_over(
    body: &str,
    guard: bool,
    wobble: bool,
) -> (
    fsl_package::CheckedPackage,
    fsl_semantics::model::intake::ModelPackageInput,
) {
    let (declarations, _, _) = declarations_over(body, guard, wobble);
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("S3 checks source");
    let document = model_document_over(wobble);
    (
        fsl_package::CheckedPackage::link(graph),
        fsl_model_intake::package_input(
            [document.as_slice()],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    )
}

pub(crate) fn objects(
    graph: &SourceCheckedGraph,
    view: &EffectiveView,
) -> (ObjectEnvironment, ObjectReference, ObjectReference) {
    let a = object_type(view);
    let universe = view
        .object_universe_of(&key(A))
        .unwrap()
        .identity(&route::bounds(), &route::builder(route::STORAGE_BYTES))
        .expect("the universe has an identity");
    let present = crate::object_reference(universe.clone(), a.clone(), crate::object_id("present"));
    let absent = crate::object_reference(universe, a, crate::object_id("absent"));
    let world = [present.clone(), absent.clone()]
        .into_iter()
        .map(|reference| {
            (
                reference.clone(),
                vec![
                    ("flag", FieldValue::Present(Value::Boolean(true))),
                    ("next", FieldValue::Present(Value::Reference(reference))),
                ],
            )
        });
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            graph.scope().types(),
            world,
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );
    (objects, present, absent)
}
