// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-300/301: source-compiled model forms and enclosing-family outcomes.

use filament_checked::node::NodeKind;
use filament_semantic_value::checking::CheckMode;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_eval::{
    CallFailure, ExecutionBackendChoice, FamilyOutcome, FamilyResult, SessionLimits,
};
use filament_exact::{
    CollectionKind, EffectiveId, FieldValue, IllTypedCause, Meter, ObjectId, ObjectReference,
    Outcome, Value, ValueType,
};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::FieldRef;
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::execution::{ExecuteLimits, ExecuteRequest, ExecuteSelection, SuppliedBackends};
use fsl_eval::value::{CheckedPackageEvaluation, QualifiedName};
use fsl_foundation::diagnostic::category_of;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    checked_dispatch_operation, CheckCause, DispatchRoot, DispatchTable, OperationClauses,
    PackageDeclarations,
};
use fsl_semantics::family::FamilyKind;
use fsl_semantics::model::accounting::{ModelNormalizationLimits, NormalizationMeter};
use fsl_semantics::model::dispatch::GeneralizationClosure;
use fsl_semantics::model::domain_package::{DomainPackage, DomainPackageRecord};
use fsl_semantics::model::intake::SelectedModel;
use fsl_semantics::model::normalize::{normalize, EffectiveView, NormalizeOutcome};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{AdmittedObservations, DocumentRef};
use fsl_semantics::model::population::{
    admit_binding, AdmissionMeter, AdmissionOutcome, PopulationAdmissionLimits, PopulationDocument,
    PopulationMember,
};
use fsl_semantics::CheckedGraph;
use ix_trace_rs::trace;

const A: &str = "ix://test/orders/A";
const C: &str = "ix://test/orders/C";
const READY: &str = "ix://test/orders/A/ready";
const POPULATION: &str = "ix://test/orders/pop";

fn key(name: &str) -> DeclarationKey {
    DeclarationKey::fixture(name)
}

pub(crate) fn model_document() -> Vec<u8> {
    model_document_over(false)
}

/// The dispatch model's document; with `wobble`, `A` also declares an
/// operation `wobble()` that writes `flag` and has no contract.
fn model_document_over(wobble: bool) -> Vec<u8> {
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

fn view_over(wobble: bool) -> EffectiveView {
    let bytes = model_document_over(wobble);
    let document = fsl_semantics::model::intake::PackageDocument::parse(
        &bytes,
        fsl_foundation::IntakeLimits::default()
            .with_input_bytes(u64::MAX)
            .with_sequence_maximum(u32::MAX),
    )
    .expect("the existing Semantic IR fixture parses");
    let selection = DomainPackageRef {
        identity: "test/orders".to_owned(),
    };
    let mut records = fsl_semantics::model::intake::read_records(&selection.identity, &document)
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
    ) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("normalization must succeed: {other:?}"),
    }
}

fn object_type(view: &EffectiveView) -> EffectiveId {
    view.type_identities()[&key(A)].clone()
}

/// Compile real source into declarations against an existing admitted model
/// interface. Supplying a linked dispatch table is the published bridge path;
/// linking dispatch automatically during unit compilation belongs to FR-302.
fn declarations(body: &str, guard: bool) -> (PackageDeclarations, EffectiveView, String) {
    declarations_over(body, guard, false)
}

fn declarations_over(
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
        fsl_cst::Limits::default(),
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
        fsl_semantics::check::model_type_environment("fixture", &view).unwrap(),
        &DispatchRoot {
            key: key(READY),
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        declarations.source.clone(),
        "fixture".to_owned(),
        &mut NormalizationMeter::new(ModelNormalizationLimits::default()),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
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
            let mut candidate = table
                .linked_for(&a)
                .expect("one concrete model type")
                .clone();
            candidate.body += offset;
            candidate.precondition = candidate.precondition.map(|index| index + offset);
            for index in &mut candidate.precondition_clauses {
                *index += offset;
            }
            DispatchTable::new(vec![(a.clone(), candidate)], table.candidate_count())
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
    fsl_semantics::model::intake::PackageInput,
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
        fsl_semantics::model::intake::package_input([document.as_slice()]).unwrap(),
    )
}

fn graph(body: &str, guard: bool) -> (CheckedGraph, EffectiveView) {
    graph_with_mode(body, guard, CheckMode::Linked)
}

fn graph_with_mode(body: &str, guard: bool, mode: CheckMode) -> (CheckedGraph, EffectiveView) {
    let (declarations, view, _) = declarations(body, guard);
    (
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("S3 checks source"),
        view,
    )
}

fn function<'a>(graph: &'a CheckedGraph, name: &str) -> fsl_semantics::check::CheckedNode<'a> {
    graph
        .function_by_identity(graph.function_identity(name).unwrap())
        .unwrap()
        .body
}

#[trace("TC-790", "FR-300-AC-1")]
#[test]
fn five_source_model_forms_have_the_declared_nodes_and_types() {
    let (attribute, view) = graph(
        "function F using v(r: M::A): Boolean pure { deref(r).flag }",
        true,
    );
    let root = function(&attribute, "F");
    assert_eq!(root.value_type(), &ValueType::Boolean);
    assert!(
        matches!(root.kind(), NodeKind::Attribute { field, .. } if field == &FieldRef::new(object_type(&view), "flag"))
    );

    let (instances, view) = graph(
        "function F using v(p: Population<M::A>[3]): Set<M::A>[0,3] pure { allInstances<M::A>(p) }",
        true,
    );
    let root = function(&instances, "F");
    assert!(matches!(root.kind(), NodeKind::AllInstances { .. }));
    let ValueType::Collection(result) = root.value_type() else {
        panic!("Set result");
    };
    assert_eq!(result.kind(), CollectionKind::Set);
    assert_eq!(result.element(), &ValueType::Reference(object_type(&view)));
    assert_eq!(
        (
            result.bound().unwrap().minimum(),
            result.bound().unwrap().maximum()
        ),
        (0, 3)
    );

    let (lookup, view) = graph("function F using v(p: Population<M::A>[3], r: M::A): M::A pure { lookup<M::A>(p,r) absent refused }", true);
    let root = function(&lookup, "F");
    assert!(matches!(root.kind(), NodeKind::Lookup { .. }));
    assert_eq!(root.value_type(), &ValueType::Reference(object_type(&view)));

    let (reaches, view) = graph(
        "invariant F using v on M::A at current { reaches(self,self,next) }",
        true,
    );
    let root = reaches.state_clause("F").unwrap().body();
    assert_eq!(root.value_type(), &ValueType::Boolean);
    assert!(
        matches!(root.kind(), NodeKind::Reaches { edge, .. } if edge == &FieldRef::new(object_type(&view), "next"))
    );

    let (dispatch, view) = graph("pre F using v on M::A::ready { self.ready() }", true);
    let root = dispatch.state_clause("F").unwrap().body();
    assert_eq!(root.value_type(), &ValueType::Boolean);
    let NodeKind::Dispatch {
        operation, table, ..
    } = root.kind()
    else {
        panic!("dispatch node");
    };
    let selected = &dispatch.scope().dispatch_operations()[*operation];
    assert_eq!(selected.receiver_type, object_type(&view));
    assert_eq!(selected.member, "ready");
    assert_eq!(selected.table, *table);
    let table = &dispatch.dispatch_tables()[*table];
    assert_eq!(table.candidate_count(), 1);
    let candidate = table.linked_for(&object_type(&view)).unwrap();
    assert_eq!(dispatch.function_state(candidate.body).unwrap().name, READY);
}

#[trace("TC-790", "FR-300-AC-2", "FR-363-AC-9")]
#[test]
fn five_negative_source_units_refuse_at_s3_with_owned_raw_catalog_pairs_and_loci() {
    for (body, raw_code, raw_cause, authored) in [
        ("function F using v(r: M::A): Boolean pure { deref(r).missing }", "missing_declaration", "missing-name", "missing"),
        // The undeclared target remains covered by
        // `tc790_all_instances_missing_target_type_refuses_during_assembly` at S2;
        // this row is TC-790's distinct admitted non-population S3 control.
        ("function F using v(r: M::A): Set<M::A>[0,3] pure { allInstances<M::A>(r) }", "ill_typed", "operator-ineligible", "r"),
        ("function F using v(p: Population<M::A>[3], r: M::C): M::A pure { lookup<M::A>(p,r) absent refused }", "ill_typed", "type-mismatch", "r"),
        ("invariant F using v on M::A at current { reaches(self,self,missing) }", "missing_declaration", "missing-name", "missing"),
        ("pre F using v on M::A::ready { self.missing() }", "missing_declaration", "missing-name", "missing"),
    ] {
        let (declarations, _, source) = declarations(body, true);
        let regions = declarations.regions();
        let refusals = declarations.check(CheckMode::Linked, CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator).expect_err("S3 must refuse, after successful assembly");
        let [refusal] = refusals.as_slice() else { panic!("one refusal: {refusals:?}"); };
        let CheckCause::StateModel(cause) = &*refusal.cause else { panic!("StateModel ownership: {refusal:?}"); };
        assert_eq!(cause.family(), FamilyKind::StateModel);
        let catalog = cause.catalog_code().unwrap();
        assert_eq!((catalog.code(), catalog.cause()), (raw_code, raw_cause));
        assert_eq!(catalog.prefix(), Some("state-model"));
        assert!(refusal.to_string().starts_with("state-model/"));
        let region = regions.refusal_region(refusal).expect("authored locus");
        let locus = &source[usize::try_from(region.start()).unwrap()..usize::try_from(region.end()).unwrap()];
        assert!(locus.contains(authored), "{authored}: {locus:?}");
    }
}

#[trace("FR-300-AC-1")]
#[test]
fn record_field_stays_a_value_and_standalone_deref_is_not_a_value() {
    let (record, _) = graph(
        "record R { flag: Boolean; } function F using v(r: R): Boolean pure { r.flag }",
        true,
    );
    assert!(matches!(
        function(&record, "F").kind(),
        NodeKind::Field { .. }
    ));
    let (declarations, _, _) =
        declarations("function F using v(r: M::A): M::A pure { deref(r) }", true);
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("deref needs a member read");
    assert!(!matches!(
        refusals[0].cause.as_ref(),
        CheckCause::StateModel(_)
    ));
}

/// Available native source producers; this does not qualify the five-form obligation.
#[test]
fn available_source_attribute_and_reaches_have_declared_nodes_and_types() {
    let (attribute, view) = graph(
        "function F using v(r: M::A): Boolean pure { deref(r).flag }",
        true,
    );
    let root = function(&attribute, "F");
    assert_eq!(root.value_type(), &ValueType::Boolean);
    assert!(matches!(root.kind(), NodeKind::Attribute { field, .. }
        if field == &FieldRef::new(object_type(&view), "flag")));
    let (reaches, view) = graph(
        "invariant F using v on M::A at current { reaches(self,self,next) }",
        true,
    );
    let root = reaches.state_clause("F").unwrap().body();
    assert_eq!(root.value_type(), &ValueType::Boolean);
    assert!(matches!(root.kind(), NodeKind::Reaches { edge, .. }
        if edge == &FieldRef::new(object_type(&view), "next")));
}

/// Successful native source assembly followed by an owned S3 refusal.
#[trace("TC-790", "FR-300-AC-2", "FR-363-AC-9")]
#[test]
fn available_source_attribute_and_reaches_negatives_have_owned_raw_pairs_and_loci() {
    for (body, authored, mut expected_cause, expected_code) in [
        (
            // FR-056-AC-9, FR-363-AC-9: an absent model field after `deref`
            // is a missing_declaration check refusal keeping its qualified
            // owner, spelling and token span. The span is the token's place
            // in the compiled source, set below.
            "function F using v(r: M::A): Boolean pure { deref(r).missing }",
            "missing",
            CheckCause::UnknownField {
                owner: "M::A".into(),
                field: "missing".into(),
                span: None,
            },
            ("missing_declaration", "missing-name"),
        ),
        (
            // FR-104-AC-4: `flag` is a declared Boolean field, so it is
            // ineligible as a reference edge.
            "invariant F using v on M::A at current { reaches(self,self,flag) }",
            "reaches",
            CheckCause::IllTyped(IllTypedCause::OperatorIneligible),
            ("ill_typed", "operator-ineligible"),
        ),
        (
            // FR-300-AC-2: an edge absent from the admitted model is an
            // unresolved declaration, not a declared but ineligible edge.
            "invariant F using v on M::A at current { reaches(self,self,missing) }",
            "missing",
            CheckCause::MissingName("missing".to_owned()),
            ("missing_declaration", "missing-name"),
        ),
        (
            // FR-153-AC-4: a declared target with a non-population operand
            // reaches S3 and is refused as an ineligible operator use.
            "function F using v(r: M::A): Set<M::A>[0,3] pure { allInstances<M::A>(r) }",
            "r",
            CheckCause::IllTyped(IllTypedCause::OperatorIneligible),
            ("ill_typed", "operator-ineligible"),
        ),
        (
            // FR-153-AC-8: lookup's key type does not conform to its target.
            "function F using v(p: Population<M::A>[3], r: M::C): M::A pure { lookup<M::A>(p,r) absent refused }",
            "r",
            CheckCause::IllTyped(IllTypedCause::TypeMismatch),
            ("ill_typed", "type-mismatch"),
        ),
        (
            // FR-151-AC-2: a dispatched operation absent from the model.
            "pre F using v on M::A::ready { self.missing() }",
            "missing",
            CheckCause::MissingName("missing".to_owned()),
            ("missing_declaration", "missing-name"),
        ),
    ] {
        let (declarations, _, source) = declarations(body, true);
        if let CheckCause::UnknownField { span, .. } = &mut expected_cause {
            let start = source.find("deref(r).missing").unwrap() + "deref(r).".len();
            *span = Some(fsl_foundation::Span {
                start,
                end: start + "missing".len(),
            });
        }
        let regions = declarations.regions();
        let refusals = declarations
            .check(CheckMode::Linked, CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator)
            .expect_err("S3 refusal");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal: {refusals:?}");
        };
        let CheckCause::StateModel(cause) = &*refusal.cause else {
            panic!("StateModel ownership: {refusal:?}");
        };
        assert_eq!(cause.family(), FamilyKind::StateModel);
        assert_eq!(cause.cause, expected_cause);
        let code = cause.catalog_code().unwrap();
        assert_eq!((code.code(), code.cause()), expected_code);
        assert_eq!(code.prefix(), Some("state-model"));
        assert!(refusal.to_string().starts_with("state-model/"));
        let region = regions.refusal_region(refusal).expect("authored locus");
        let locus = &source
            [usize::try_from(region.start()).unwrap()..usize::try_from(region.end()).unwrap()];
        assert!(locus.contains(authored), "{authored}: {locus:?}");
    }
}

/// FR-091-AC-8: an allInstances target naming no admitted type is refused
/// during assembly, before the StateModel S3 check.
#[trace("TC-790", "FR-091-AC-8")]
#[test]
fn tc790_all_instances_missing_target_type_refuses_during_assembly() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let view = view();
    let selection = view.model_selection();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = {:?};\nfunction F using v(p: Population<M::A>[3]): Set<M::A>[0,3] pure {{ allInstances<M::Missing>(p) }}\n",
        selection.identity,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "sm1"),
        "sm1.native",
        source.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 parses source");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds source");
    let model_span = unit.selections().models[0].span;
    let refusal = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![SelectedModel {
            alias: "M".to_owned(),
            span: model_span,
            view,
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        }],
        vec![],
    )
    .expect_err("the unresolved allInstances target refuses at assembly");
    let [error] = refusal.errors.as_slice() else {
        panic!("one assembly error: {refusal:?}");
    };
    assert!(matches!(
        &error.cause,
        fsl_semantics::check::AssemblyCause::UnresolvedTypeName { name }
            if name == "M::Missing"
    ));
    assert_eq!(error.cause.code().as_str(), "missing_declaration");
    assert_eq!(error.cause.catalog_code().cause(), "missing-name");
    let authored = &source[error.span.start..error.span.end];
    assert_eq!(authored, "M::Missing");
}

pub(crate) fn objects(
    graph: &CheckedGraph,
    view: &EffectiveView,
) -> (ObjectEnvironment, ObjectReference, ObjectReference) {
    let a = object_type(view);
    let universe = view
        .object_universe_of(&key(A))
        .unwrap()
        .identity()
        .expect("the universe has an identity");
    let present = ObjectReference::new(
        universe.clone(),
        a.clone(),
        ObjectId::new("present").unwrap(),
    );
    let absent = ObjectReference::new(universe, a, ObjectId::new("absent").unwrap());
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
    let objects =
        ObjectEnvironment::new(ObjectClosure::new(graph.scope().types(), world, &[]).unwrap());
    (objects, present, absent)
}

/// TC-1121 FR-403-AC-11: raise an absent-key state-model result through the
/// explicit no_std entry so the aggregate can inspect its catalog prefix and
/// identity fields.
pub(super) fn no_std_absent_state_model_lookup() -> Result<(), CallFailure> {
    let (graph, view) = graph(
        "function F using v(p: Population<M::A>[3], r: M::A): M::A pure { lookup<M::A>(p,r) absent undefined }",
        true,
    );
    let (objects, _present, absent) = objects(&graph, &view);
    let document = PopulationDocument {
        model_identity: view.model_selection().identity.clone(),
        members: vec![PopulationMember {
            object: "present".to_owned(),
            type_identity: key(A),
            field_values: Vec::new(),
        }],
    };
    let binding = match admit_binding(
        &view,
        &document,
        &key(POPULATION),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("population admission: {other:?}"),
    };
    let objects = objects.with_population(binding.clone()).unwrap();
    let package = CheckedPackage::link(graph);
    let request = ExecuteRequest {
        selection: ExecuteSelection::Function {
            name: QualifiedName::unqualified("F").expect("function name"),
            arguments: vec![
                Value::Population(binding.population_id()),
                Value::Reference(absent),
            ],
            environment: objects,
        },
        backend: ExecutionBackendChoice::Interpreter,
    };
    let limits = ExecuteLimits {
        accounting: fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        prepare: fsl_eval::execution::PrepareLimits::default(),
        session: SessionLimits::default(),
    };
    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        filament_exact::Cancel::new(),
    )
    .expect("supplied run initializes");
    let evaluation = fsl_eval::execution::execute(
        &package,
        &request,
        &SuppliedBackends::default(),
        &limits,
        &mut run,
        &filament_exact::Cancel::new(),
    )?;
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) = evaluation.outcome else {
        panic!(
            "expected state-model Undefined, got {:?}",
            evaluation.outcome
        );
    };
    let record = cause.undefined_record();
    assert_eq!(record.reason.as_str(), "absent-key");
    assert_eq!(record.fields.get("key").map(String::as_str), Some("absent"));
    let binding_identity = binding.population_id().node().to_string();
    assert_eq!(
        record.fields.get("binding").map(String::as_str),
        Some(binding_identity.as_str())
    );
    assert_eq!(cause.catalog_prefix(), Some("state-model"));
    assert_eq!(
        fsl_semantics::family::FamilyKind::StateModel.catalog_code_prefix(),
        "state-model"
    );
    Ok(())
}

#[trace("TC-792", "FR-301-AC-1")]
#[test]
fn source_lookup_function_carries_model_refusal_and_present_control_completes() {
    let (graph, view) = graph("function F using v(p: Population<M::A>[3], r: M::A): M::A pure { lookup<M::A>(p,r) absent refused }", true);
    let (objects, present, absent) = objects(&graph, &view);
    let document = PopulationDocument {
        model_identity: view.model_selection().identity.clone(),
        members: vec![PopulationMember {
            object: "present".to_owned(),
            type_identity: key(A),
            field_values: vec![],
        }],
    };
    let binding = match admit_binding(
        &view,
        &document,
        &key(POPULATION),
        GeneralizationClosure::Closed,
        Some(3),
        &mut AdmissionMeter::new(PopulationAdmissionLimits::UNLIMITED),
    ) {
        AdmissionOutcome::Admitted(binding) => binding,
        other => panic!("population admission: {other:?}"),
    };
    let population = Value::Population(binding.population_id());
    let objects = objects.with_population(binding).unwrap();
    let package = CheckedPackage::link(graph);
    let name = QualifiedName::unqualified("F").unwrap();
    let evaluation = package
        .call(
            &name,
            vec![population.clone(), Value::Reference(absent)],
            &objects,
            &mut Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED),
        )
        .unwrap();
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = evaluation.outcome else {
        panic!("lookup must refuse: {:?}", evaluation.outcome);
    };
    let code = cause.catalog_code();
    assert_eq!(
        (code.code(), code.cause()),
        ("invalid_runtime_input", "absent-key")
    );
    assert_eq!(
        code.to_string(),
        "state-model/invalid_runtime_input/absent-key"
    );
    assert_eq!(category_of(&code), Some(Category::Refusal));
    assert_eq!(
        fsl_foundation::diagnostic::refusal_record(cause.as_ref(), None)
            .unwrap()
            .category(),
        Category::Refusal
    );
    let control = package
        .call(
            &name,
            vec![population, Value::Reference(present.clone())],
            &objects,
            &mut Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED),
        )
        .unwrap();
    assert!(
        matches!(control.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Reference(reference))) if reference == present)
    );
}

#[trace("TC-792", "FR-301-AC-2")]
#[test]
fn source_state_clause_retains_false_selected_precondition_as_model_undefined() {
    for guard in [false, true] {
        let (graph, view) = graph("pre F using v on M::A::ready { self.ready() }", guard);
        let observations = observations(&graph, &view);
        let package = CheckedPackage::link(graph);
        let report = package
            .evaluate_clause(
                &QualifiedName::unqualified("F").unwrap(),
                &observations,
                &mut Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED),
            )
            .unwrap();
        let rendered = format!("{:?}", report.evaluation.outcome);
        if guard {
            assert!(matches!(
                report.evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
            ));
        } else {
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) =
                report.evaluation.outcome
            else {
                panic!(
                    "false effective precondition is undefined: {:?}",
                    report.evaluation.outcome
                );
            };
            assert_eq!(
                cause.undefined_record().reason.as_str(),
                "precondition-false"
            );
            assert!(
                rendered.contains("state-model/precondition-false"),
                "{rendered}"
            );
            assert_eq!(cause.catalog_prefix(), Some("state-model"));
            assert_eq!(cause.catalog_code(), "state-model/precondition-false");
            assert_eq!(cause.undefined_record().fields["operation"], "ready");
        }
    }
}

/// FR-107-AC-19/-20: the first precondition that is not `Completed(true)`,
/// an undefined one included, ends the preconditions, so a later one has no
/// entry; postconditions are skipped unless every precondition completes
/// true.
#[trace(
    "TC-1039",
    "FR-107-AC-15",
    "FR-107-AC-16",
    "FR-107-AC-19",
    "FR-107-AC-20"
)]
#[test]
fn clause_sets_stop_at_a_non_true_precondition_and_skip_postconditions() {
    use fsl_eval::value::ClauseSetOutcome;
    use fsl_semantics::model::observation::{
        document_reference, ClauseSelectionInput, SelectedObject,
    };

    let clauses = "pre F using v on M::A::ready { self.ready() }\n\
        pre G using v on M::A::ready { true }\n\
        pre E using v on M::A::ready { false }\n\
        post H using v on M::A::ready { true }\n";
    let (checked, view) = graph(clauses, false);
    let model = view.model_selection();
    let pre = DocumentRef {
        authority: "test".to_owned(),
        identity: "set-pre".to_owned(),
    };
    let post = DocumentRef {
        authority: "test".to_owned(),
        identity: "set-post".to_owned(),
    };
    let pre_bytes = snapshot_bytes(&view, &pre.identity, "pre");
    let post_bytes = snapshot_bytes(&view, &post.identity, "post");
    let snapshots = BTreeMap::from([
        (
            document_reference(&pre_bytes).expect("pre snapshot names itself"),
            pre_bytes,
        ),
        (
            document_reference(&post_bytes).expect("post snapshot names itself"),
            post_bytes,
        ),
    ]);
    let invocation_bytes = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {"authority": "test", "identity": "set-call"},
        "model": {"identity": model.identity},
        "context": A,
        "operation": "ready",
        "self": {"population": POPULATION, "key": "present"},
        "pre": {"identity": {"authority": "test", "identity": pre.identity}},
        "post": {"identity": {"authority": "test", "identity": post.identity}},
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    }))
    .expect("invocation serializes");
    let invocation = document_reference(&invocation_bytes).expect("invocation names itself");
    let invocations = BTreeMap::from([(invocation.clone(), invocation_bytes)]);
    let selected = Some(SelectedObject {
        population: POPULATION.to_owned(),
        key: "present".to_owned(),
    });
    let admit = |graph: &CheckedGraph, name: &str, postcondition: bool| {
        observations_for(
            graph,
            name,
            if postcondition {
                ClauseSelectionInput::Invocation {
                    invocation: invocation.clone(),
                }
            } else {
                ClauseSelectionInput::PreCall {
                    snapshot: pre.clone(),
                    self_object: selected.clone(),
                    parameters: BTreeMap::new(),
                }
            },
            &snapshots,
            &invocations,
        )
    };
    let f = admit(&checked, "F", false);
    let g = admit(&checked, "G", false);
    let e = admit(&checked, "E", false);
    let h = admit(&checked, "H", true);
    let package = CheckedPackage::link(checked);
    let f_name = QualifiedName::unqualified("F").unwrap();
    let g_name = QualifiedName::unqualified("G").unwrap();
    let h_name = QualifiedName::unqualified("H").unwrap();
    let e_name = QualifiedName::unqualified("E").unwrap();

    let no_work = filament_exact::ScalarLimits {
        work_units: 0,
        ..fsl_semantics::check::SCALAR_LIMITS_UNLIMITED
    };
    let mismatch = package.evaluate_clause_set(&[(f_name.clone(), &g)], no_work);
    assert!(matches!(
        mismatch,
        Err(filament_eval::CallFailure::Input(
            filament_semantic_value::call::InputRefusal::ObservationsMismatch
        ))
    ));
    let unknown = package.evaluate_clause_set(
        &[(QualifiedName::unqualified("missing").unwrap(), &f)],
        no_work,
    );
    assert!(matches!(
        unknown,
        Err(filament_eval::CallFailure::Input(
            filament_semantic_value::call::InputRefusal::UnknownClause(_)
        ))
    ));
    let duplicate =
        package.evaluate_clause_set(&[(f_name.clone(), &g), (f_name.clone(), &f)], no_work);
    assert!(matches!(
        duplicate,
        Err(filament_eval::CallFailure::Input(
            filament_semantic_value::call::InputRefusal::DuplicateClause(_)
        ))
    ));
    let singleton_incomplete = package
        .evaluate_clause_set(&[(f_name.clone(), &f)], no_work)
        .expect("valid singleton observations reach the exhausted meter");
    assert_eq!(singleton_incomplete.outcome, ClauseSetOutcome::Incomplete);
    assert_eq!(singleton_incomplete.results.len(), 1);

    let single = package
        .evaluate_clause_set(
            &[(f_name.clone(), &f)],
            fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        )
        .expect("one admitted precondition evaluates");
    assert_eq!(single.outcome, ClauseSetOutcome::Undecided);
    assert_eq!(single.results.len(), 1);
    assert_eq!(single.results[0].name.to_string(), "F");
    assert!(matches!(
        &single.results[0].evaluation.evaluation.outcome,
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))
            if cause.undefined_record().reason.as_str() == "precondition-false"
    ));

    let together = package
        .evaluate_clause_set(
            &[(g_name.clone(), &g), (f_name.clone(), &f)],
            fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        )
        .expect("the two admitted preconditions are accepted");
    assert_eq!(
        together
            .results
            .iter()
            .map(|entry| entry.name.to_string())
            .collect::<Vec<_>>(),
        ["F"]
    );
    assert!(matches!(
        &together.results[0].evaluation.evaluation.outcome,
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))
            if cause.undefined_record().reason.as_str() == "precondition-false"
    ));
    assert_eq!(together.outcome, ClauseSetOutcome::Undecided);

    let post_skipped = package
        .evaluate_clause_set(
            &[(h_name, &h), (f_name.clone(), &f)],
            fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        )
        .expect("admitted precondition and postcondition evaluate");
    assert_eq!(post_skipped.results.len(), 1);
    assert_eq!(post_skipped.results[0].name.to_string(), "F");
    assert_eq!(post_skipped.outcome, ClauseSetOutcome::Undecided);

    let false_stops = package
        .evaluate_clause_set(
            &[(e_name, &e), (g_name.clone(), &g)],
            fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        )
        .expect("the false precondition is admitted");
    assert_eq!(false_stops.outcome, ClauseSetOutcome::False);
    assert_eq!(false_stops.results.len(), 1);
    assert_eq!(false_stops.results[0].name.to_string(), "E");
    assert!(matches!(
        &false_stops.results[0].evaluation.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
    ));

    let incomplete_stops = package
        .evaluate_clause_set(
            &[(f_name.clone(), &f), (g_name, &g)],
            filament_exact::ScalarLimits {
                work_units: 0,
                ..fsl_semantics::check::SCALAR_LIMITS_UNLIMITED
            },
        )
        .expect("the exhausted precondition is admitted");
    assert_eq!(incomplete_stops.outcome, ClauseSetOutcome::Incomplete);
    assert_eq!(incomplete_stops.results.len(), 1);
    assert_eq!(incomplete_stops.results[0].name.to_string(), "F");
    assert!(matches!(
        &incomplete_stops.results[0].evaluation.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Incomplete(_))
    ));

    let (true_graph, true_view) = graph(clauses, true);
    let true_pre = DocumentRef {
        authority: "test".to_owned(),
        identity: "set-true-pre".to_owned(),
    };
    let true_bytes = snapshot_bytes(&true_view, &true_pre.identity, "pre");
    let true_snapshots = BTreeMap::from([(
        document_reference(&true_bytes).expect("true pre snapshot names itself"),
        true_bytes,
    )]);
    let true_observations = observations_for(
        &true_graph,
        "F",
        ClauseSelectionInput::PreCall {
            snapshot: true_pre,
            self_object: selected,
            parameters: BTreeMap::new(),
        },
        &true_snapshots,
        &BTreeMap::new(),
    );
    let true_package = CheckedPackage::link(true_graph);
    let true_result = true_package
        .evaluate_clause_set(
            &[(f_name, &true_observations)],
            fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
        )
        .expect("the true effective precondition evaluates");
    assert_eq!(true_result.outcome, ClauseSetOutcome::True);
    assert!(matches!(
        &true_result.results[0].evaluation.evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
}

/// FR-107-AC-18: public clause-set evaluation combines literal true/false
/// entries, kernel undefined/refused entries, and an incomplete entry by the
/// specified precedence.
#[trace("TC-1039", "FR-107-AC-18")]
#[test]
fn clause_set_combines_kernel_undefined_refused_and_incomplete_verdicts() {
    use fsl_eval::value::ClauseSetOutcome;
    use fsl_semantics::model::observation::{document_reference, ClauseSelectionInput};

    let body = "\
        function kernelUndefined using v(): Boolean pure { 1 mod 0 = 0 }\n\
        function kernelRefused using v(): Boolean pure { convert<Integer>(convert<Int[0, 1]>(2)) = 1 }\n\
        function kernelExpensive using v(): Boolean pure { 1 + 1 + 1 + 1 + 1 + 1 = 6 }\n\
        post T using v on M::A::ready { true }\n\
        post T2 using v on M::A::ready { true }\n\
        post F using v on M::A::ready { false }\n\
        post U using v on M::A::ready { kernelUndefined() }\n\
        post U2 using v on M::A::ready { kernelUndefined() }\n\
        post R using v on M::A::ready { kernelRefused() }\n\
        post R2 using v on M::A::ready { kernelRefused() }\n\
        post ZIncomplete using v on M::A::ready { kernelExpensive() }\n";
    let (checked, view) = graph_with_mode(body, true, CheckMode::Kernel);
    let pre = DocumentRef {
        authority: "test".to_owned(),
        identity: "set-kernel-pre".to_owned(),
    };
    let post = DocumentRef {
        authority: "test".to_owned(),
        identity: "set-kernel-post".to_owned(),
    };
    let pre_bytes = snapshot_bytes(&view, &pre.identity, "pre");
    let post_bytes = snapshot_bytes(&view, &post.identity, "post");
    let snapshots = BTreeMap::from([
        (
            document_reference(&pre_bytes).expect("pre snapshot names itself"),
            pre_bytes,
        ),
        (
            document_reference(&post_bytes).expect("post snapshot names itself"),
            post_bytes,
        ),
    ]);
    let invocation_bytes = serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {"authority": "test", "identity": "set-kernel-invocation"},
        "model": {"identity": view.model_selection().identity},
        "context": A,
        "operation": "ready",
        "self": {"population": POPULATION, "key": "present"},
        "pre": {"identity": {"authority": "test", "identity": pre.identity}},
        "post": {"identity": {"authority": "test", "identity": post.identity}},
        "parameters": {},
        "result": {"boolean": true},
        "created": [],
        "deleted": [],
    }))
    .expect("invocation serializes");
    let invocation = document_reference(&invocation_bytes).expect("invocation names itself");
    let invocations = BTreeMap::from([(invocation.clone(), invocation_bytes)]);
    let mut observations = BTreeMap::new();
    for name in ["T", "T2", "F", "U", "U2", "R", "R2", "ZIncomplete"] {
        observations.insert(
            name,
            observations_for(
                &checked,
                name,
                ClauseSelectionInput::Invocation {
                    invocation: invocation.clone(),
                },
                &snapshots,
                &invocations,
            ),
        );
    }
    let package = CheckedPackage::link(checked);
    let evaluate = |names: &[&str], limits: filament_exact::ScalarLimits| {
        let entries: Vec<_> = names
            .iter()
            .map(|name| {
                (
                    QualifiedName::unqualified(*name).expect("clause name is an identifier"),
                    observations.get(name).expect("admitted observation"),
                )
            })
            .collect();
        package
            .evaluate_clause_set(&entries, limits)
            .expect("the admitted clause set evaluates")
    };
    let unlimited = fsl_semantics::check::SCALAR_LIMITS_UNLIMITED;

    assert_eq!(evaluate(&[], unlimited).outcome, ClauseSetOutcome::True);
    assert_eq!(
        evaluate(&["T", "T2"], unlimited).outcome,
        ClauseSetOutcome::True
    );
    assert_eq!(
        evaluate(&["T", "F"], unlimited).outcome,
        ClauseSetOutcome::False
    );
    for x in ["U", "R"] {
        let one = evaluate(&[x], unlimited);
        assert_eq!(one.outcome, ClauseSetOutcome::Undecided, "{x}");
        assert_eq!(one.results.len(), 1, "{x}");
        match x {
            "U" => assert!(matches!(
                one.results[0].evaluation.evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Undefined(_))
            )),
            "R" => assert!(matches!(
                one.results[0].evaluation.evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Refused(_))
            )),
            _ => unreachable!(),
        }
        assert_eq!(
            evaluate(&["T", x], unlimited).outcome,
            ClauseSetOutcome::Undecided,
            "true and {x}"
        );
        assert_eq!(
            evaluate(&["F", x], unlimited).outcome,
            ClauseSetOutcome::False,
            "false and {x}"
        );
        assert_eq!(
            evaluate(&[x, if x == "U" { "U2" } else { "R2" }], unlimited).outcome,
            ClauseSetOutcome::Undecided,
            "two {x} entries"
        );
    }
    assert_eq!(
        evaluate(&["U", "R"], unlimited).outcome,
        ClauseSetOutcome::Undecided
    );

    let tight = filament_exact::ScalarLimits {
        work_units: 4,
        ..unlimited
    };
    for name in ["T", "F", "U", "R"] {
        let combination = evaluate(&[name, "ZIncomplete"], tight);
        assert_eq!(
            combination.outcome,
            ClauseSetOutcome::Incomplete,
            "{name} and incomplete"
        );
        assert_eq!(
            combination
                .results
                .last()
                .map(|entry| entry.name.to_string()),
            Some("ZIncomplete".to_owned())
        );
        assert!(matches!(
            combination
                .results
                .last()
                .unwrap()
                .evaluation
                .evaluation
                .outcome,
            FamilyOutcome::Evaluated(Outcome::Incomplete(_))
        ));
    }
}

fn observations(graph: &CheckedGraph, view: &EffectiveView) -> AdmittedObservations {
    use fsl_semantics::model::observation::ClauseSelectionInput;
    let snapshot = DocumentRef {
        authority: "test".to_owned(),
        identity: "sm1-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(view, &snapshot.identity, "pre");
    let snapshots = BTreeMap::from([(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    )]);
    observations_for(
        graph,
        "F",
        ClauseSelectionInput::PreCall {
            snapshot,
            self_object: Some(fsl_semantics::model::observation::SelectedObject {
                population: POPULATION.to_owned(),
                key: "present".to_owned(),
            }),
            parameters: BTreeMap::new(),
        },
        &snapshots,
        &BTreeMap::new(),
    )
}

fn snapshot_bytes(view: &EffectiveView, identity: &str, observation: &str) -> Vec<u8> {
    let model = view.model_selection();
    serde_json::to_vec(&serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": identity},
        "observation": observation,
        "model": {"identity": model.identity},
        "populations": [{"population": POPULATION, "complete": true,
            "objects": [{"key": "present", "type": A,
                "fields": {"flag": {"boolean": true},
                    "next": {"reference": {"population": POPULATION, "key": "present"}}}}]}]
    }))
    .expect("the snapshot serializes")
}

fn observations_for(
    graph: &CheckedGraph,
    name: &str,
    input: fsl_semantics::model::observation::ClauseSelectionInput,
    snapshots: &fsl_semantics::model::observation::DocumentProvision,
    invocations: &fsl_semantics::model::observation::DocumentProvision,
) -> AdmittedObservations {
    use fsl_semantics::model::observation::{
        admit_observations, ClauseFacts, ClauseSelection, ObservationLimits, OperationFacts,
        Provisions,
    };
    let model_bytes = model_document();
    let packages = fsl_semantics::model::intake::package_input([model_bytes.as_slice()]).unwrap();
    let clause = graph
        .state_clause(name)
        .unwrap_or_else(|| panic!("the graph declares {name}"));
    let facts = ClauseFacts {
        identity: clause.identity(),
        kind: clause.kind(),
        context: clause.context(),
        operation: clause.operation().map(|operation| OperationFacts {
            declaring: operation.declaring.clone(),
            declaration: operation.declaration.clone(),
        }),
        operations: Default::default(),
        named_populations: clause.named_reads(),
    };
    let selection = ClauseSelection {
        name: name.to_owned(),
        input,
    };
    admit_observations(
        graph.model_selections(),
        graph.scope().types(),
        &facts,
        &packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots,
            invocations,
        },
        &selection,
        ObservationLimits::default(),
    )
    .unwrap_or_else(|failure| panic!("{name}: snapshot admission: {failure:?}"))
}

#[trace("FR-300-AC-2")]
#[test]
fn source_reaches_context_refuses_before_operand_name_resolution() {
    let (declarations, _, _) = declarations(
        "function F using v(): Boolean pure { reaches(missing,missing,next) }",
        true,
    );
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("S3 refuses context");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    let CheckCause::StateModel(cause) = &*refusal.cause else {
        panic!("model ownership: {refusal:?}");
    };
    let code = cause.catalog_code().unwrap();
    assert_eq!(
        (code.code(), code.cause()),
        ("ill_typed", "operator-ineligible")
    );
    assert_eq!(code.prefix(), Some("state-model"));
}

/// FR-153-AC-8, result typing: `allInstances<T>(p)` over `Population<T>[N]`
/// is `Set<Reference<T>>[0,N]`, including `N = 0`, and `lookup`'s present
/// result is `Reference<T>` under `undefined` and `refused` but
/// `Option<Reference<T>>` under `empty`, always typed to the queried `T`. The
/// source grammar spells every population type with its `[N]`, so the
/// unbounded binding of FR-153-AC-9 is reached through the checked-type API
/// and covered in `model_reference_queries.rs`, not here.
///
/// Mutation used (derived by reading, not executed): treating a zero maximum
/// as absent, widening the lookup result to `Option` in every mode, or typing
/// the result to the declared type of `r` instead of the queried `T` each
/// fails one assertion below.
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-8")]
#[test]
fn population_queries_are_typed_to_the_queried_type_and_the_declared_maximum() {
    let (bounded, view) = graph(
        "function F using v(p: Population<M::A>[0]): Set<M::A>[0,0] pure { allInstances<M::A>(p) }",
        true,
    );
    let ValueType::Collection(result) = function(&bounded, "F").value_type() else {
        panic!("Set result");
    };
    assert_eq!(result.element(), &ValueType::Reference(object_type(&view)));
    assert_eq!(
        (
            result.bound().unwrap().minimum(),
            result.bound().unwrap().maximum()
        ),
        (0, 0),
        "a zero maximum is a declared maximum"
    );

    for mode in ["undefined", "refused"] {
        let (lookup, view) = graph(
            &format!("function F using v(p: Population<M::A>[3], r: M::A): M::A pure {{ lookup<M::A>(p,r) absent {mode} }}"),
            true,
        );
        assert_eq!(
            function(&lookup, "F").value_type(),
            &ValueType::Reference(object_type(&view)),
            "{mode}"
        );
    }
    let (empty, view) = graph(
        "function F using v(p: Population<M::A>[3], r: M::A): Option<M::A> pure { lookup<M::A>(p,r) absent empty }",
        true,
    );
    assert_eq!(
        function(&empty, "F").value_type(),
        &ValueType::Option(std::sync::Arc::new(ValueType::Reference(object_type(
            &view
        )))),
        "empty mode"
    );
}

/// FR-153-AC-8, binding admission: a `Population<T>[N]` whose `T` is not a
/// model object type refuses `ill_typed`/`type-mismatch`.
///
/// Mutation used (derived by reading, not executed): admitting any resolvable
/// type as the population target (dropping the `ValueType::Reference` match in
/// `population_target`) lets the record through and fails the refusal match.
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-8")]
#[test]
fn a_population_binding_over_a_non_object_target_refuses_type_mismatch() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let view = view();
    let selection = view.model_selection();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel M = {:?};\nrecord R {{ flag: Boolean; }}\nfunction F using v(p: Population<R>[3]): Boolean pure {{ true }}\n",
        selection.identity,
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "sm1"),
        "sm1.native",
        source.as_bytes(),
        fsl_cst::Limits::default(),
    )
    .expect("S1 parses source");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds source");
    let model_span = unit.selections().models[0].span;
    let assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![SelectedModel {
            alias: "M".to_owned(),
            span: model_span,
            view,
            operation_clauses: Vec::new(),
            type_invariants: Vec::new(),
        }],
        vec![],
    );
    let declarations = assembled.expect("a record target assembles; S3 decides the binding");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("S3 must refuse a population over a non-object target");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert!(
        matches!(
            refusal.cause.as_ref(),
            CheckCause::IllTyped(IllTypedCause::TypeMismatch)
        ),
        "{refusal:?}"
    );
}

/// The type node of the one parameter of function `F`.
fn parameter_type_node(graph: &CheckedGraph) -> filament_exact::NodeKey {
    let semantic = graph.semantic_graph();
    let parameters = semantic
        .node(graph.function_identity("F").expect("F is declared"))
        .and_then(|function| function.function_parameters())
        .expect("F's function node");
    semantic
        .node(parameters[0].clone())
        .and_then(|parameter| parameter.semantic_type())
        .expect("a typed parameter")
}

/// FR-333-AC-2, FR-334-AC-2, FR-097-AC-8: `Population<T>` resolves to
/// `Population(None)` and lowers to its own population node with no maximum,
/// distinct from `Population<T>[4]` and from an unbounded `Set<Reference<T>>`
/// (here `Set<M::A>`), with no refusal; `allInstances` over it is the
/// unbounded set.
#[trace(
    "TC-843",
    "FR-333-AC-2",
    "TC-844",
    "FR-334-AC-2",
    "TC-441",
    "FR-097-AC-8"
)]
#[test]
fn an_unbounded_population_has_its_own_node_and_no_maximum() {
    let parameter = |spelling: &str| {
        let (graph, _) = graph(
            &format!("function F using v(p: {spelling}): Boolean pure {{ true }}"),
            true,
        );
        graph
    };
    let unbounded = parameter("Population<M::A>");
    let bounded = parameter("Population<M::A>[4]");
    let set = parameter("Set<M::A>");
    let unbounded_key = parameter_type_node(&unbounded);
    let bounded_key = parameter_type_node(&bounded);
    let set_key = parameter_type_node(&set);
    assert_ne!(
        unbounded_key, bounded_key,
        "the population maximum enters its key"
    );
    assert_ne!(
        unbounded_key, set_key,
        "an unbounded population is not a set"
    );
    assert_ne!(bounded_key, set_key, "a bounded population is not a set");

    let node = |graph: &CheckedGraph| {
        let node = graph
            .semantic_graph()
            .node(parameter_type_node(graph))
            .expect("the type node");
        (node.semantic_form(), format!("{:?}", node.body()))
    };
    let (form, body) = node(&unbounded);
    assert_eq!(form, "model_population");
    assert!(!body.contains("max"), "{body}");
    let (form, body) = node(&bounded);
    assert_eq!(form, "model_population");
    assert!(body.contains("max"), "{body}");

    let (all, view) = graph(
        "function F using v(p: Population<M::A>): Set<M::A> pure { allInstances<M::A>(p) }",
        true,
    );
    let ValueType::Collection(result) = function(&all, "F").value_type() else {
        panic!("a Set result");
    };
    assert_eq!(result.element(), &ValueType::Reference(object_type(&view)));
    assert_eq!(result.bound(), None);
}
