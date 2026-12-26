// SPDX-License-Identifier: AGPL-3.0-or-later
//! Behavioural tests of the S4 v2 emission arm (TC-416, FR-093; FR-065-AC-2
//! through FSL's full I2 read). Every emitted package is read back through
//! `read_checked_package_v2`, which runs IR's v2 reader, and the checks
//! below are made on the bytes it admitted.

use filament_checked::model::domain_package::OperationEffect;
use filament_semantic_value::checking::CheckMode;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::wire_id::WireGraph;
use filament_contract_model::CheckedPackageEvidence;
use filament_exact::{
    CardinalityBound, CollectionKind, CollectionType, NodeKey, PathSegment, Presence, Role,
    ValueType,
};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{
    BinaryOperator, BuiltinType, DeclarationSpans, Expression, ExpressionSpans,
    FunctionDeclaration, TypeForm,
};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::library::LibraryName;

mod checked_package;
mod package_source_scan;
use fsl_semantics::value::{always_roles, native_diagnostics_catalog, DefinitionRole};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;

#[path = "../../../fsl-semantics/tests/support/tc235_k2.rs"]
#[expect(
    dead_code,
    reason = "the shared K2 builder is used by multiple emitter test modules"
)]
mod tc235_k2;

/// The node key `(package, path, ordinal)`, admitted under [`execution`].
pub(crate) fn node_key(
    package: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> filament_exact::NodeKey {
    let (bounds, storage) = execution();
    filament_exact::NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage)
        .expect("an admissible fixture node key")
}

/// The closed type environment of `composites` and `object_types`.
pub(crate) fn type_environment(
    composites: impl IntoIterator<Item = filament_semantic_value::declaration::CompositeDeclaration>,
    object_types: impl IntoIterator<Item = filament_semantic_value::declaration::ObjectTypeDeclaration>,
) -> filament_semantic_value::declaration::TypeEnvironment {
    let (bounds, storage) = execution();
    filament_semantic_value::declaration::TypeEnvironment::bounded(
        composites,
        object_types,
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        &storage,
    )
    .expect("an admissible fixture type environment")
}

/// Generous value bounds and a live storage owner for one test request.
pub(crate) fn execution() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
    let limit = 1 << 32;
    let limits = filament_exact::ValueLimits {
        integer_bits: limit,
        decimal_digits: limit,
        scale_expansion: limit,
        text_input_bytes: limit,
        text_scalars: limit,
        normalized_scalars: limit,
        unit_edges: limit,
        value_occurrences: limit,
    };
    (
        filament_exact::Bounds::new(limits, filament_exact::Cancel::new()),
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 32),
    )
}
/// The model input of `documents`, read under [`execution`].
pub(crate) fn model_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<
    fsl_semantics::model::intake::ModelPackageInput,
    Box<fsl_model_intake::ReadFailure<fsl_semantics::model::normalize::ModelRefusal>>,
> {
    let (bounds, storage) = execution();
    fsl_model_intake::package_input(documents, &bounds, &storage).map_err(Box::new)
}

/// Assemble real authored units while preserving their explicit source references.
fn assemble_units_with_models(
    sources: &[(&str, &str)],
    filename: &str,
    inputs: &fsl_semantics::model::intake::ModelPackageInput,
) -> PackageDeclarations {
    let units = sources
        .iter()
        .map(|(identity, text)| {
            let parsed = fsl_cst::parse(
                &fsl_cst::ParserContext::new(),
                fsl_foundation::SourceIdentity::new("agent-ix", *identity),
                filename,
                text.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("original unit parses");
            assert!(parsed.diagnostics().is_empty());
            (
                parsed.source().reference().clone(),
                fsl_forms::build_unit(&parsed).unwrap(),
            )
        })
        .collect::<Vec<_>>();
    let selections = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect::<Vec<_>>();
    let (bounds, storage) = execution();
    let selected = fsl_semantics::model::intake::admit_units(
        &selections,
        inputs,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    PackageDeclarations::assemble_units(
        "pkg".into(),
        units,
        selected,
        Vec::new(),
        fsl_semantics::check::AssemblyLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap()
}

/// The source span of one checked temporal clause, read from the facts the
/// checker keeps beside it, which are index-aligned in the graph.
pub(crate) fn temporal_span(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    clause: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> fsl_foundation::Span {
    let index = graph
        .checked()
        .temporal_clauses()
        .iter()
        .position(|candidate| std::ptr::eq(candidate, clause))
        .expect("the clause belongs to the graph");
    graph.temporal_clause_facts()[index].span()
}

/// [`super::node_id`] for a test's one id.
fn node_id(key: impl std::borrow::Borrow<NodeKey>) -> CheckedNodeId {
    crate::wire_id::structural_id(key.borrow())
}
use crate::read::{read_v2, Read};
use crate::V2ReadLimits;

mod abstraction;
use emission::{
    emit_checked, emit_checked_with_limits, emit_checked_with_typed_graph, emit_package,
    emit_package_with_limits, protocol_results,
};
mod admission_corpus;
mod bare_world;
mod body_location_walk;
mod bytes_operations;
mod carried_quantity_paths;
mod check_mode;
mod checked_views;
mod child_composite;
mod class_c;
mod clock_places;
mod collection_if;
mod composition;
mod control_node;
mod converted_equality;
mod decimal_constructors;
mod deep_bodies;
mod diamond_root_scale;
mod dimension_base;
mod emission;
mod envelope_adoption;
mod equality_budget;
mod golden;
mod guarantee;
mod hybrid;
mod hyper_clause;
mod identity_budget;
mod imported_operation_clauses;
mod index_identity;
mod inventory_ceilings;
mod large_cycle;
mod let_binder;
mod lock_profile_selection;
mod mapping_support;
mod native_row_budget;
mod navigation;
mod node_lookup_growth;
mod one_occurrence;
mod operation_bodies;
mod operation_effects;
mod operation_member_form;
mod option_nesting;
mod option_value;
mod output_limit;
mod owner_model;
mod owners;
mod plan_subject_selection;
mod population_bound;
mod population_field_edge;
mod population_reference;
mod probabilistic;
mod protocol_captures;
mod protocol_compensation;
mod protocol_controls;
mod protocol_function_bodies;
mod protocol_graph;
mod protocol_locations;
mod protocol_observe;
mod protocol_occurrence;
mod protocol_recursion;
mod protocol_reference;
mod protocol_requirements;
mod protocol_terminal;
mod protocol_view;
mod reachability;
mod receiver_frames;
mod reference_sets;
mod refinement_rows;
mod refused_package;
mod reserved_slot;
mod retained_rows;
mod schedulability_claims;
mod selected_model_rows;
mod source_enum_carrier;
mod source_enum_rows;
mod source_map_debug;
pub(in crate::emit) mod source_objects;
mod source_record_rows;
mod source_tuple_rows;
mod source_union_rows;
mod stack_safe_walks;
mod state_graph_claim;
mod state_transition;
mod step_identity_equality;
mod step_relation;
mod temporal_aggregate;
mod temporal_clause;
mod temporal_interval_sources;
mod temporal_package_route;
mod terminal;
mod timed_clauses;
mod timed_no_row;
mod timed_source;
mod union_nodes;
mod variant_types;

/// The unit the fixture packages are read from; every occurrence's region is
/// the whole of it.
const TEXT: &[u8] = b"function t using v(): Boolean pure { if true then true else true }";

const SPAN: fsl_foundation::Span = fsl_foundation::Span { start: 0, end: 0 };

/// The fixture unit admitted as (`a`, `u`, `git`, `1`): its owner `(a, u)`
/// is the one FR-092's golden vectors are keyed under.
pub(super) fn source() -> RawSourceRef {
    fsl_semantics::check::admitted_source(fsl_foundation::SourceIdentity::new("a", "u"), TEXT)
}

/// Places every occurrence at the whole fixture unit.
pub(super) fn whole_unit(_: &Location) -> Option<SourceRegion> {
    Some(SourceRegion::new(source(), 0, TEXT.len() as u64).unwrap())
}

/// The identity the domain package `document` declares.
mod helpers;
use helpers::package_identity;

fn boolean() -> TypeForm {
    TypeForm::builtin(BuiltinType::Boolean, SPAN)
}

fn function(name: &str, parameters: &[&str], body: Expression) -> FunctionDeclaration {
    FunctionDeclaration::new(
        name,
        parameters
            .iter()
            .map(|parameter| ((*parameter).to_owned(), boolean()))
            .collect(),
        boolean(),
        None,
        body,
    )
}

fn name(name: &str) -> Expression {
    Expression::name(name.to_owned())
}

/// FR-093-AC-1's `t`: `if true then true else true`.
fn t() -> FunctionDeclaration {
    function(
        "t",
        &[],
        Expression::if_then_else(
            Expression::boolean(true),
            Expression::boolean(true),
            Expression::boolean(true),
        ),
    )
}

/// FR-092's `f`: `true`.
fn f() -> FunctionDeclaration {
    function("f", &[], Expression::boolean(true))
}

/// FR-092's `both(a, b)`: `a and b`.
fn both() -> FunctionDeclaration {
    function(
        "both",
        &["a", "b"],
        Expression::binary(BinaryOperator::And, name("a"), name("b")),
    )
}

/// FR-093's `nb(a)`: `both(a, true)`.
fn nb() -> FunctionDeclaration {
    function(
        "nb",
        &["a"],
        Expression::call(
            "both".to_owned(),
            vec![name("a"), Expression::boolean(true)],
        ),
    )
}

/// FR-093's `h(a)`: `let y = a in y`.
fn h() -> FunctionDeclaration {
    function(
        "h",
        &["a"],
        Expression::let_in("y".to_owned(), name("a"), name("y")),
    )
}

fn graph_of(functions: Vec<FunctionDeclaration>) -> fsl_semantics::check::SourceCheckedGraph {
    graph_of_named("pkg", functions)
}

fn graph_of_named(
    package_name: &str,
    functions: Vec<FunctionDeclaration>,
) -> fsl_semantics::check::SourceCheckedGraph {
    let mut declarations = PackageDeclarations::new(
        source(),
        package_name,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions = functions;
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the fixture functions check")
}

fn package(functions: Vec<FunctionDeclaration>) -> CheckedPackage {
    CheckedPackage::link(graph_of(functions))
}

/// `record Tree { kids: Sequence<Tree>[0, 3]; }`, FR-092's G7 to G9.
fn tree() -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    let tree = fixture_type_key("Tree");
    let kids = ValueType::collection(
        CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Composite(tree.clone()),
            Some(CardinalityBound::new(0, 3).unwrap()),
        ),
        &bounds,
        &storage,
    )
    .expect("within the limits");
    let types = crate::emit::tests::type_environment(
        [CompositeDeclaration::new(
            tree,
            "Tree",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "kids",
                kids,
                Presence::Required,
            )]),
        )],
        [],
    );
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("Tree checks"),
    )
}

/// A finite storage bound for a test whose own size exceeds the published
/// default, which stays as it is.
const LARGE_STORAGE: u64 = 1 << 32;

/// [`ceiling`] with consuming-use storage funded for a large package.
fn large_ceiling() -> crate::EmitLimits {
    let limits = ceiling();
    limits.with_use_location_limits(limits.use_location_steps, LARGE_STORAGE)
}

/// The explicit finite emit ceiling every fixture emission runs under.
fn ceiling() -> crate::EmitLimits {
    crate::EmitLimits::fixture()
}

/// The fixture route for a source check: the checked graph and the original
/// source-use owner that prepared it (FSpec FR-322-AC-666). A package linked
/// from them emits through its explicit original operation.
pub(crate) fn check_prepared(
    declarations: PackageDeclarations,
    mode: CheckMode,
    limits: CheckingLimits,
) -> Result<
    (
        fsl_semantics::check::SourceCheckedGraph,
        crate::UseEmissionBudget,
    ),
    Vec<fsl_semantics::check::SemanticCheckRefusal>,
> {
    let mut owner = crate::UseEmissionBudget::new(ceiling(), &filament_exact::Cancel::new());
    match owner.check_source(
        declarations,
        mode,
        limits,
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        false,
    ) {
        Ok(graph) => Ok((graph, owner)),
        Err(fsl_semantics::check::SourcePreparedCheckRefusal::Check(refusals)) => Err(refusals),
        Err(fsl_semantics::check::SourcePreparedCheckRefusal::Source(refusal)) => {
            panic!("the fixture source preparation is admitted: {refusal:?}")
        }
    }
}

/// [`check_prepared`], linked to its original prepared owner.
pub(crate) fn check_linked_prepared(
    declarations: PackageDeclarations,
) -> Result<CheckedPackage, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let (graph, owner) =
        check_prepared(declarations, CheckMode::Linked, CheckingLimits::default())?;
    Ok(crate::link_prepared(graph, owner).expect("the original source owner links"))
}

/// `package` emitted with every occurrence placed at the whole of the unit it
/// was checked from, so each declared node's regions name its owner's source.
fn emit(package: &CheckedPackage) -> Emission {
    emit_under(package, package.checker_record().source())
}

/// `package` emitted with every occurrence placed at the whole of `source`.
fn emit_under(package: &CheckedPackage, source: &RawSourceRef) -> Emission {
    let source = source.clone();
    emit_package(package, move |_| {
        Some(SourceRegion::new(source.clone(), 0, TEXT.len() as u64).unwrap())
    })
    .expect("the package emits")
}

/// The emitted package in its resolved form: each operand slot of a node is
/// the index segment of the node its row names, so a node's ids name graph
/// positions. [`raw_wire`] is the bytes' own JSON.
pub(super) fn wire(emission: &Emission) -> Value {
    let (bounds, storage) = execution();
    let mut wire = raw_wire(emission);
    crate::wire_id::resolve_operand_slots_bounded(&mut wire, &bounds, &storage)
        .expect("every operand slot names a row entry");
    wire
}

/// The `operation_bodies` member read from the emitted package bytes, so a
/// row the encoder was not given is absent here.
pub(super) fn body_rows(
    emission: &Emission,
) -> Option<Vec<filament_contract_model::OperationBodyRow>> {
    let wire = raw_wire(emission);
    let member = wire.get("operation_bodies")?;
    Some(serde_json::from_value(member.clone()).expect("the member is a list of body rows"))
}

/// The emitted package's own JSON, operand slots and rows as written.
pub(super) fn raw_wire(emission: &Emission) -> Value {
    serde_json::from_slice(emission.package().bytes()).expect("the wire is JSON")
}

/// The emitted graph's typed nodes as IR's reader admits them from the bytes,
/// each node-held operand resolved to its document index: the nodes the bytes
/// were encoded from (an emission does not retain them).
pub(crate) fn typed_nodes(emission: &Emission) -> Vec<CheckedSemanticNodeV2> {
    match filament_contract_model::CheckedPackageV2::read(
        emission.package().bytes(),
        filament_contract_model::CheckedPackageReadLimits::bounded(),
        emission.evidence(),
    ) {
        filament_contract_model::CheckedPackageV2ReadResult::Admitted(package) => {
            package.resolved_graph().nodes.clone()
        }
        other => panic!("IR admits the emitted package: {other:?}"),
    }
}

/// The id of every node the emitted bytes write, in graph order, each operand
/// slot resolved to its document index. It reads only the ids, so it serves a
/// writer fixture whose bytes IR refuses.
pub(crate) fn typed_node_ids(emission: &Emission) -> Vec<CheckedNodeId> {
    nodes(&wire(emission))
        .iter()
        .map(|node| serde_json::from_value(node["node_id"].clone()).expect("a node id"))
        .collect()
}

#[trace("FSpec-TC-233", "FSpec-FR-322-AC-280", "TC-416", "FR-093-AC-9")]
#[test]
fn operand_slot_rows_preserve_the_retained_document_graph() {
    let (_, package) =
        package_from_text("function add using v(x: Integer): Integer pure { (x + 1) + 2 }\n");
    let emission = emit_checked(&package).expect("the package emits");
    let mut graph: CheckedSemanticGraphV2 =
        serde_json::from_value(raw_wire(&emission)["semantic_graph"].clone()).unwrap();
    assert_eq!(graph.nodes.len(), graph.operand_rows.len());
    assert!(graph.operand_rows.iter().any(|row| !row.is_empty()));
    for node in &mut graph.nodes {
        for id in reachable_ids(node) {
            assert!(id.path.iter().all(|segment| !matches!(
                segment,
                filament_contract_model::CheckedNodePathSegment::Index(_)
            )));
        }
    }
    let graph_regions = package.checker_record();
    let typed = emitted_document_nodes(
        &package,
        |location| graph_regions.region(location),
        ceiling(),
    )
    .expect("the package emits");
    assert_eq!(document_nodes(graph, &mut NoopEmitProbe).unwrap(), typed);
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
}

#[trace("TC-3242", "FR-869-AC-9", "FSpec-FR-322-AC-280")]
#[test]
fn one_pass_operand_rewrite_preserves_package_bytes() {
    let values = (0..1_000)
        .map(|value| value.to_string())
        .collect::<Vec<_>>()
        .join(",");
    let (_, package) = package_from_text(&format!(
        "function allValues using v(): Sequence<Integer>[0, 1000] pure {{ sequence[{values}] }}\n"
    ));

    let one_pass = emit_checked(&package).expect("the package emits with one-pass rewrites");
    let mut events = |_: crate::test_support::EmitProbeEvent<'_>| {};
    let mut probe = crate::test_support::EmissionProbe::new(&mut events);
    probe.force_repeated_operand_rewrite();
    let probe = std::cell::RefCell::new(probe);
    let repeated = crate::emit(&package, &crate::EmitRequest::new(ceiling()).probe(&probe))
        .expect("the package emits with repeated rewrites");

    assert_eq!(one_pass.package().bytes(), repeated.package().bytes());
}

#[trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
#[test]
fn operand_slot_numbering_visits_only_identity_paths_in_canonical_order() {
    let value = json!({
        "a_data": {"node": 99},
        "b_text": "{\"node\":88}",
        "c_id": {"package": "p", "ordinal": 0, "path": ["derived", {"node": 7}, {"node": 2}]},
        "d_id": {"package": "p", "ordinal": 0, "path": ["derived", {"node": 7}]},
        "e_external": {"package": "dependency", "node": {
            "package": "dependency", "ordinal": 0, "path": ["derived", {"node": 99}]
        }}
    });
    let bytes = filament_canonical::to_vec(
        &value,
        fsl_package_base::internal::canonical_limits(ceiling()),
    )
    .unwrap();
    assert_eq!(
        operand_entries(&bytes, ceiling()).unwrap(),
        [7, 2, 7].map(CheckedOperandEntry::Node)
    );
    let (_, emission) = emit_from_text("function f using v(): Integer pure { 1 }\n");
    let (bounds, storage) = execution();
    let graph = WireGraph::read_package_bytes_with_identity_bounds(
        emission.package().bytes(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let mut nodes = typed_nodes(&emission);
    let foreign = CheckedTerm::DependencyReference {
        package: "dependency".into(),
        node: serde_json::from_value(value["e_external"]["node"].clone()).unwrap(),
    };
    nodes[0].body = foreign.clone();
    let foreign_value = serde_json::to_value(&foreign).unwrap();
    let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(&bounds, &storage);
    assert_eq!(
        graph
            .document_value_in_row(
                0,
                &foreign_value,
                &traversal,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                bounds.cancel(),
            )
            .unwrap(),
        foreign_value
    );
    let rows = write_operand_slots(&mut nodes, ceiling()).unwrap();
    let expected_rows = rows.clone();
    assert_eq!(nodes[0].body, foreign);
    assert!(!rows[0].contains(&CheckedOperandEntry::Node(99)));
    let restored = document_nodes(
        CheckedSemanticGraphV2 {
            graph_version: GRAPH_V2.into(),
            nodes,
            operand_rows: rows,
        },
        &mut NoopEmitProbe,
    )
    .unwrap();
    assert_eq!(restored[0].body, foreign);
    let mut authored = json!({"semantic_graph": {"nodes": restored}});
    let original = authored.clone();
    crate::wire_id::write_operand_rows(&mut authored);
    assert_eq!(
        authored["semantic_graph"]["operand_rows"],
        serde_json::to_value(expected_rows).unwrap()
    );
    assert!(!authored["semantic_graph"]["operand_rows"][0]
        .as_array()
        .unwrap()
        .contains(&json!(99)));
    crate::wire_id::resolve_operand_slots_bounded(&mut authored, &bounds, &storage).unwrap();
    assert_eq!(authored, original);
}

#[trace("TC-416", "FR-093-AC-3", "FR-093-AC-13")]
#[test]
fn fold_with_both_authored_binders_reads_back() {
    let (_, emission) = emit_from_text(
        "type Total = Integer;\n\
         function accumulate using v(xs: Sequence<Integer>): Integer pure { \
         fold<Total>(acc, x in xs: acc + x, identity: 0) }\n",
    );
    let document = wire(&emission);
    let fold = nodes(&document)
        .iter()
        .find(|node| node["body"]["operation"]["identity"] == "filament.op.collection.fold")
        .expect("the authored fold");
    let step = &fold["body"]["arguments"][1];
    assert_eq!(step["term"], "binding");
    assert_eq!(step["name"], "acc");
    assert_eq!(step["value"]["term"], "aggregate");
    assert_eq!(step["value"]["members"][0]["name"], "x");
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
}

/// The bytes of a document authored or edited in resolved form (index
/// segments inside nodes, no `operand_rows`): FR-322 operand slots and rows
/// are written for it. Any other value serializes as it is.
pub(crate) fn wire_bytes<T: serde::Serialize>(value: &T) -> Result<Vec<u8>, serde_json::Error> {
    let mut value = serde_json::to_value(value)?;
    crate::wire_id::write_operand_rows(&mut value);
    serde_json::to_vec(&value)
}

fn jcs(value: &Value) -> Vec<u8> {
    crate::emit::tests::wire_bytes(value).unwrap()
}

fn library() -> LibraryName {
    LibraryName::new("pkg").unwrap()
}

/// A declared fixture type under this test package.
fn fixture_type_key(name: &str) -> NodeKey {
    crate::emit::tests::node_key("pkg", vec![PathSegment::Text(name.to_owned())], 0)
}

/// FSL's full I2 read of `emission` with the emitted lock's required
/// features as evidence.
pub(super) fn read_back(emission: &Emission) -> Read {
    read_with(emission, &read_evidence(emission))
}

/// The emitted lock's required features as evidence.
fn read_evidence(emission: &Emission) -> CheckedPackageEvidence {
    let wire = wire(emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
}

/// FSL's full I2 read of `emission` against `evidence`.
fn read_with(emission: &Emission, evidence: &CheckedPackageEvidence) -> Read {
    read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        evidence,
    )
}

/// Reads each emitted equality through IR's admitted-equality accessor using
/// the exact producer application, occurrence, and stage rows retained by the
/// emitter. Fact rows for nodes outside the emitted package are omitted because
/// the typed reader admits only package-local structural facts.
fn assert_equality_reader_outcomes(emission: &Emission, read: Read) {
    let wire = wire(emission);
    let Some(decisions) = wire["checked_term_data"]["equality_decisions"].as_array() else {
        assert!(matches!(read, Read::Verified { .. }));
        return;
    };
    if decisions.is_empty() {
        assert!(matches!(read, Read::Verified { .. }));
        return;
    }

    let admitted = match read {
        Read::Verified { admitted, .. } => admitted,
        other => panic!("expected IR package admission for equality sidecars, got {other:?}"),
    };
    let mut wire = wire;
    wire["semantic_graph"] = serde_json::to_value(admitted.resolved_graph()).unwrap();
    let decisions = wire["checked_term_data"]["equality_decisions"]
        .as_array()
        .unwrap();

    let selected_rows = emission
        .equality_producer_identity_rows()
        .iter()
        .map(|row| {
            filament_contract_model::SelectedEqualityApplicationRow::new(
                row.checked_node().clone(),
                row.occurrence().clone(),
                row.source_map_entry().clone(),
                row.application().clone(),
                row.location().clone(),
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(selected_rows.len(), decisions.len());
    let selected_fact_rows = emission
        .equality_fact_witness_rows()
        .iter()
        .filter(|row| row.checked_application().package == row.structural_node().package)
        .filter(|row| {
            wire["semantic_graph"]["nodes"]
                .as_array()
                .is_some_and(|nodes| {
                    nodes.iter().any(|node| {
                        node["node_id"] == serde_json::to_value(row.structural_node()).unwrap()
                    })
                })
        })
        .map(|row| {
            use filament_contract_model::{
                EqualityFactWitness as IrFact, EqualityOperandTypeRole as IrOperandRole,
                EqualityUnitRole as IrUnitRole,
            };

            let fact = match row.fact() {
                EqualityFactWitness::OperandType { position, role } => IrFact::OperandType {
                    position: *position,
                    role: match role {
                        EqualityOperandTypeRole::Source => IrOperandRole::Source,
                        EqualityOperandTypeRole::ConversionTarget => {
                            IrOperandRole::ConversionTarget
                        }
                    },
                },
                EqualityFactWitness::Unit {
                    unit_id,
                    quantity_type,
                    operand_position,
                    role,
                } => IrFact::Unit {
                    unit_id: unit_id.clone(),
                    quantity_type: quantity_type.clone(),
                    operand_position: *operand_position,
                    role: match role {
                        EqualityUnitRole::Source => IrUnitRole::Source,
                        EqualityUnitRole::ConversionTarget => IrUnitRole::ConversionTarget,
                    },
                },
                EqualityFactWitness::DimensionDeclaration {
                    unit_id,
                    operand_position,
                    role,
                    ordinal,
                } => IrFact::DimensionDeclaration {
                    unit_id: unit_id.clone(),
                    operand_position: *operand_position,
                    role: match role {
                        fsl_semantics::check::EqualityDimensionRole::UnitDimension => {
                            filament_contract_model::EqualityDimensionRole::UnitDimension
                        }
                        fsl_semantics::check::EqualityDimensionRole::ConversionDimension => {
                            filament_contract_model::EqualityDimensionRole::ConversionDimension
                        }
                        fsl_semantics::check::EqualityDimensionRole::CompoundBase => {
                            filament_contract_model::EqualityDimensionRole::CompoundBase
                        }
                        fsl_semantics::check::EqualityDimensionRole::BaseDimension => {
                            filament_contract_model::EqualityDimensionRole::BaseDimension
                        }
                    },
                    ordinal: *ordinal,
                },
                EqualityFactWitness::DimensionTerm {
                    unit_id,
                    operand_position,
                    ordinal,
                    base,
                    base_node,
                    exponent,
                } => IrFact::DimensionTerm {
                    unit_id: unit_id.clone(),
                    operand_position: *operand_position,
                    ordinal: *ordinal,
                    base: base.clone(),
                    base_node: base_node.clone(),
                    exponent: exponent.clone(),
                },
                EqualityFactWitness::ConversionEdge {
                    unit_id,
                    operand_position,
                    ordinal,
                    target,
                    target_node,
                    scale,
                    offset,
                } => IrFact::ConversionEdge {
                    unit_id: unit_id.clone(),
                    operand_position: *operand_position,
                    ordinal: *ordinal,
                    target: target.clone(),
                    target_node: target_node.clone(),
                    scale: scale.clone(),
                    offset: offset.clone(),
                },
                EqualityFactWitness::TextPlanType { position, role } => IrFact::TextPlanType {
                    position: *position,
                    role: match role {
                        EqualityOperandTypeRole::Source => IrOperandRole::Source,
                        EqualityOperandTypeRole::ConversionTarget => {
                            IrOperandRole::ConversionTarget
                        }
                    },
                },
                EqualityFactWitness::EnumMember {
                    source_declaration,
                    source_declaration_node,
                    declaration,
                    declaration_node,
                    member,
                    member_node,
                    case,
                    ordinal,
                    ordered,
                } => IrFact::EnumMember {
                    source_declaration: source_declaration.clone(),
                    source_declaration_node: source_declaration_node.clone(),
                    declaration: declaration.clone(),
                    declaration_node: declaration_node.clone(),
                    member: member.clone(),
                    member_node: member_node.clone(),
                    case: case.clone(),
                    ordinal: *ordinal,
                    ordered: *ordered,
                },
            };
            filament_contract_model::SelectedEqualityFactRow {
                application: row.application().clone(),
                checked_application: row.checked_application().clone(),
                occurrence: row.occurrence().clone(),
                source_map_entry: row.source_map_entry().clone(),
                structural_key: row.structural_key().clone(),
                structural_node: row.structural_node().clone(),
                owner: row.owner().cloned(),
                value_type: row.value_type().map(|value_type| {
                    let (bounds, storage) = crate::emit::tests::execution();
                    Arc::new(
                        value_type
                            .checked_copy(&bounds, &storage)
                            .expect("the value type copies"),
                    )
                }),
                fact,
            }
        })
        .collect::<Vec<_>>();

    let (bounds, _) = execution();
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1_000_000);
    for (index, decision) in decisions.iter().enumerate() {
        let row = emission
            .equality_producer_identity_rows()
            .iter()
            .find(|row| {
                serde_json::to_value(row.checked_node()).unwrap() == decision["application"]
                    && serde_json::to_value(row.occurrence()).unwrap() == decision["occurrence"]
            })
            .expect("each serialized equality joins to its exact producer occurrence");
        match admitted.admitted_equality_bounded(
            row.checked_node(),
            row.occurrence(),
            &selected_rows,
            &selected_fact_rows,
            emission.selected_source_unit_rows(),
            &bounds,
            &storage,
        ) {
            Ok(equality) => {
                let expected_schedule = match decision["schedule"].as_str() {
                    Some("plan") => filament_semantic_value::declaration::EqualitySchedule::Plan,
                    Some("text") => filament_semantic_value::declaration::EqualitySchedule::Text,
                    Some("float") => filament_semantic_value::declaration::EqualitySchedule::Float,
                    Some("enum") => filament_semantic_value::declaration::EqualitySchedule::Enum,
                    Some("quantity") => {
                        filament_semantic_value::declaration::EqualitySchedule::Quantity
                    }
                    other => panic!("unexpected equality schedule: {other:?}"),
                };
                assert_eq!(equality.schedule(), expected_schedule);
                if expected_schedule == filament_semantic_value::declaration::EqualitySchedule::Plan
                {
                    assert!(decision["units"].as_array().unwrap().is_empty());
                    assert!(decision["enum_members"].as_array().unwrap().is_empty());
                }
            }
            Err(filament_contract_model::AdmittedEqualityBoundedReadError::Refused(error)) => {
                assert_eq!(
                    error.code,
                    filament_contract_model::AdmittedEqualityReadErrorCode::UnavailableEqualityWitness,
                    "decision {index}: {error:?}"
                );
                let (expected_witness, expected_at) = match decision["schedule"].as_str() {
                    Some("float") => panic!(
                        "the selected Float schedule must admit same-type, unconverted operands; decision {index}: {error:?}"
                    ),
                    // IR currently reports its typed Text witness refusal;
                    // preserve the exact TextBounds node until IR-1209 lifts
                    // the Text equality schedule.
                    Some("text") => {
                        let source_type = &decision["left"]["source_type"];
                        let text_node = wire["semantic_graph"]["nodes"]
                            .as_array()
                            .unwrap()
                            .iter()
                            .find(|node| &node["node_id"] == source_type)
                            .expect("the Text source type has an emitted structural node");
                        assert_eq!(text_node["semantic_form"], "text_bounds");
                        (
                            filament_contract_model::EqualityWitnessKind::TextType,
                            source_type.clone(),
                        )
                    }
                    Some("enum") if !decision["enum_members"].as_array().unwrap().is_empty() => {
                        let source_type = &decision["left"]["source_type"];
                        (
                            filament_contract_model::EqualityWitnessKind::EnumDeclaration,
                            source_type.clone(),
                        )
                    }
                    Some("enum") => (
                        filament_contract_model::EqualityWitnessKind::EnumDeclaration,
                        decision["left"]["source_type"].clone(),
                    ),
                    Some("quantity") => {
                        let mut candidates = Vec::new();
                        for unit in decision["units"].as_array().unwrap() {
                            candidates.push((
                                filament_contract_model::EqualityWitnessKind::SourceUnit,
                                unit["unit"].clone(),
                            ));
                            if unit["form"]["kind"] == "declared" {
                                candidates.push((
                                    filament_contract_model::EqualityWitnessKind::DimensionDeclaration,
                                    unit["form"]["dimension_node"].clone(),
                                ));
                                for term in unit["form"]["dimension_terms"].as_array().unwrap() {
                                    candidates.push((
                                        filament_contract_model::EqualityWitnessKind::BaseDimensionTerm,
                                        term["dimension"].clone(),
                                    ));
                                }
                                for edge in unit["form"]["path"].as_array().unwrap() {
                                    candidates.push((
                                        filament_contract_model::EqualityWitnessKind::ConversionEdgeTarget,
                                        edge["target"].clone(),
                                    ));
                                }
                            } else {
                                for term in unit["form"]["dimension_terms"].as_array().unwrap() {
                                    candidates.push((
                                        filament_contract_model::EqualityWitnessKind::BaseDimensionTerm,
                                        term["dimension"].clone(),
                                    ));
                                }
                                for term in unit["form"]["terms"].as_array().unwrap() {
                                    candidates.push((
                                        filament_contract_model::EqualityWitnessKind::CompoundUnit,
                                        term["root_unit"].clone(),
                                    ));
                                }
                                if unit["form"]["terms"].as_array().unwrap().is_empty() {
                                    candidates.push((
                                        filament_contract_model::EqualityWitnessKind::CompoundUnit,
                                        unit["unit"].clone(),
                                    ));
                                }
                            }
                        }
                        let error_at = serde_json::to_value(error.at.as_deref()).unwrap();
                        candidates
                            .into_iter()
                            .find(|(witness, at)| {
                                Some(*witness) == error.witness && *at == error_at
                            })
                            .unwrap_or_else(|| {
                                panic!(
                                    "quantity equality must keep a typed refusal at one of its producer identities; decision {index}: {error:?}"
                                )
                            })
                    }
                    Some("plan") => {
                        let type_node = |type_id: &Value| {
                            wire["semantic_graph"]["nodes"]
                                .as_array()
                                .unwrap()
                                .iter()
                                .find(|node| &node["node_id"] == type_id)
                                .expect("the Plan comparison type has an emitted structural node")
                        };
                        let supported_plan_type = |type_id: &Value| {
                            let node = type_node(type_id);
                            matches!(
                                (node["node_tag"].as_str(), node["semantic_form"].as_str()),
                                (
                                    Some("scalar_type"),
                                    Some("boolean" | "integer" | "string" | "uuid" | "timestamp")
                                ) | (Some("bounded_domain"), Some("integer_range"))
                            )
                        };
                        let mut unsupported = Vec::new();
                        for side in ["left", "right"] {
                            let operand = &decision[side];
                            unsupported.push(operand["source_type"].clone());
                            if !operand["conversion_target"].is_null() {
                                unsupported.push(operand["conversion_target"].clone());
                            }
                        }
                        unsupported.retain(|type_id| !supported_plan_type(type_id));
                        assert!(
                            !unsupported.is_empty(),
                            "IR must verify this supported Plan type; decision {index}: {error:?}"
                        );
                        let error_at = serde_json::to_value(error.at.as_deref()).unwrap();
                        let missing_type = unsupported
                            .into_iter()
                            .find(|type_id| *type_id == error_at)
                            .unwrap_or_else(|| {
                                panic!(
                                    "Plan refusal must identify its unsupported source or target type; decision {index}: {error:?}"
                                )
                            });
                        (
                            filament_contract_model::EqualityWitnessKind::PlanType,
                            missing_type,
                        )
                    }
                    other => panic!("unexpected equality schedule {other:?}"),
                };
                assert_eq!(error.witness, Some(expected_witness), "decision {index}");
                assert_eq!(
                    serde_json::to_value(error.at.as_deref()).unwrap(),
                    expected_at,
                    "decision {index}: exact missing structural witness"
                );
            }
            Err(filament_contract_model::AdmittedEqualityBoundedReadError::Stopped(stop)) => {
                panic!("decision {index} stopped under the fixture's bounds: {stop:?}")
            }
        }
    }
}

/// The whole structural spelling of a node key. Outside the kernel its `Debug`
/// names only the ordinal and the segment count.
fn key_text(key: &filament_exact::NodeKey) -> String {
    let (bounds, storage) = execution();
    key.to_debug_text(&bounds, &storage)
        .expect("the roomy test limits stop nothing")
        .as_str()
        .to_owned()
}

/// The verified package's exports: declared name to structural node identity.
fn verified_exports(emission: &Emission) -> BTreeMap<String, String> {
    match read_back(emission) {
        Read::Verified { package, .. } => package
            .exports()
            .map(|(name, key)| (name.to_owned(), key_text(key)))
            .collect(),
        other => panic!("expected Verified, got {other:?}"),
    }
}

/// The small checked producer's envelope is canonical, carries the identity
/// the emitter minted, is deterministic, and is admitted by the independent
/// V2 reader.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn emitted_package_envelope_is_canonical_deterministic_and_self_identifying() {
    let emission = emit(&package(vec![f()]));
    let bytes = emission.package().bytes();
    // Canonical: re-encoding the parsed envelope reproduces the bytes.
    let wire: Value = serde_json::from_slice(bytes).expect("the envelope is JSON");
    assert_eq!(
        crate::emit::tests::wire_bytes(&wire).expect("a Value serializes"),
        bytes
    );
    assert_eq!(emission.package().name(), "pkg");
    // Deterministic bytes and independently admitted structure.
    assert_eq!(emit(&package(vec![f()])).package().bytes(), bytes);
    let other = emit(&package(vec![f(), t()]));
    assert_ne!(other.package().bytes(), emission.package().bytes());
    assert!(
        matches!(read_back(&emission), Read::Verified { .. }),
        "the golden envelope must be reader-admitted"
    );
}

pub(super) fn nodes(wire: &Value) -> &[Value] {
    wire["semantic_graph"]["nodes"].as_array().unwrap()
}

/// FR-065-AC-2 (TC-163): a function's checked identity is one value right
/// after `check`, after S4 linking, and after FSL's full I2 read of the
/// emitted v2 bytes (IR's reader included), which returns Verified.
/// Reordering the package's other declaration leaves it unchanged at all
/// three points.
#[trace("FR-065-AC-2", "TC-163")]
#[test]
fn a_function_identity_survives_emission_and_the_i2_read() {
    let checked = |functions| {
        let mut declarations = PackageDeclarations::new(
            source(),
            "pkg",
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = functions;
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("t and f check")
    };
    let mut identities = BTreeSet::new();
    for functions in [vec![t(), f()], vec![f(), t()]] {
        let graph = checked(functions);
        let after_check = graph.function_identity("t").expect("t is declared");
        let package = CheckedPackage::link(graph);
        let after_link = package
            .checker_record()
            .function_identity("t")
            .expect("t is declared");
        let emission = emit(&package);
        assert_eq!(emission.omitted(), []);
        let after_read = verified_exports(&emission)["t"].clone();
        assert_eq!(after_check, after_link);
        assert_eq!(after_read, key_text(&after_check));
        identities.insert(after_read);
    }
    assert_eq!(identities.len(), 1, "reordering changed t's identity");
}

/// The wire lock's edition and definition selections are resolved directly
/// from closed role enums, each exactly `{authority, identity}`;
/// the diagnostics catalog is FSpec's native diagnostics `DefinitionRef`,
/// `{agent-ix, filament.native.diagnostics/v1}` and no other member; each
/// source row and each source-map region keep the caller's source reference;
/// and IR's reader admits the package.
#[trace("TC-416", "FR-093-AC-7", "FR-093-AC-17", "FR-093-AC-20")]
#[test]
fn the_lock_selects_the_catalog_definitions() {
    let emission = emit(&package(vec![t()]));
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
    let wire = wire(&emission);
    let row = |role: DefinitionRole| {
        let reference = role.reference();
        json!({"authority": reference.authority, "identity": reference.identity})
    };
    assert_eq!(
        wire["lock"]["edition"],
        json!({"role": "edition", "definition": row(DefinitionRole::Edition)})
    );
    let expected: Vec<Value> = always_roles()
        .iter()
        .filter(|role| **role != DefinitionRole::Edition)
        .map(|role| row(*role))
        .collect();
    assert_eq!(wire["lock"]["definition_selections"], json!(expected));
    assert_eq!(wire["lock"]["profile_selections"], json!([]));
    assert_eq!(wire["lock"]["dependency_selections"], json!([]));
    let source = json!({
        "authority": "a",
        "identity": "u",
    });
    assert_eq!(wire["lock"]["sources"], json!([source]));
    for entry in wire["source_map"].as_array().unwrap() {
        for region in entry["regions"].as_array().unwrap() {
            assert_eq!(region["source"], source);
        }
    }
    let diagnostics = native_diagnostics_catalog();
    assert_eq!(
        wire["diagnostics"]["catalog"],
        json!({"authority": diagnostics.authority, "identity": diagnostics.identity})
    );
    assert_eq!(
        wire["diagnostics"]["catalog"],
        json!({"authority": "agent-ix", "identity": "filament.native.diagnostics/v1"})
    );
}

/// An operation law's `definition` is the catalog row of its role, exactly
/// `{authority, identity}`, and is one of the lock's `definition_selections`
/// rows; IR's reader admits the package (IR FR-038's law join).
#[trace("TC-416", "FR-093-AC-20")]
#[test]
fn a_law_names_its_definition_by_authority_and_identity() {
    let emission = emit(&golden::float_add_of(BuiltinType::Float64, "nearest-even"));
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
    let wire = wire(&emission);
    let ieee = DefinitionRole::IeeeProfile.reference();
    let ieee = json!({"authority": ieee.authority, "identity": ieee.identity});
    let laws: Vec<&Value> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["body"]["term"] == "application")
        .flat_map(|node| node["body"]["operation"]["laws"].as_array().unwrap())
        .collect();
    assert!(!laws.is_empty(), "the float addition carries its IEEE law");
    for law in laws {
        assert_eq!(law["role"], json!("ieee_profile"));
        assert_eq!(law["definition"], ieee);
    }
    assert!(wire["lock"]["definition_selections"]
        .as_array()
        .unwrap()
        .contains(&ieee));
}

/// FR-517-AC-20: `sum<F>` over `Float64[nearest-even]` with the IEEE profile
/// selected lowers to `filament.op.collection.sum.float64` carrying the
/// `ieee_profile` law and the `nearest-even` rounding mode, and IR's reader
/// admits the package.
#[trace("FR-517-AC-20", "FR-093-AC-20", "TC-416")]
#[test]
fn a_float_sum_carries_the_ieee_law_and_its_rounding_mode() {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        type F = Float64[nearest-even];\n\
        function total using v(s: Sequence<F>[0, 4]): F pure { sum<F>(x in s: x) }\n";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let mut declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the assembler builds the declarations");
    declarations.ieee_profile = Some(
        fsl_semantics::value::admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[])
            .unwrap(),
    );
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the float sum checks"),
    );
    let emission = emit(&package);
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let wire = wire(&emission);
    let sums: Vec<&Value> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| {
            node["body"]["operation"]["identity"] == json!("filament.op.collection.sum.float64")
        })
        .collect();
    assert_eq!(sums.len(), 1, "{sums:?}");
    let operation = &sums[0]["body"]["operation"];
    assert_eq!(
        operation["mode"],
        json!({"kind": "rounding", "value": "nearest-even"})
    );
    let ieee = DefinitionRole::IeeeProfile.reference();
    assert_eq!(
        operation["laws"],
        json!([{"role": "ieee_profile",
                "definition": {"authority": ieee.authority, "identity": ieee.identity}}])
    );
}

/// FR-517-AC-20, FR-093-AC-20: `sum<N>` over a carried quantity lowers to
/// `filament.op.collection.sum.carried_quantity` carrying the carrier's rounding
/// mode and no law (FSpec FR-322 "Carried-quantity sum"). IR's reader does not
/// yet read the identity's `carried_member` constraint, so the wire is
/// inspected without a read-back.
#[trace("FR-517-AC-20", "FR-093-AC-20", "TC-416")]
#[test]
fn a_carried_sum_lowers_to_its_identity_with_the_carriers_rounding_mode() {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        dimension Length;\nunit m : Length = rational(1, 1);\n\
        type Li = Quantity<m, Int[-5, 5]>;\n\
        type Ld = Quantity<m, Decimal[-500, 500; 2, 2; nearest-even]>;\n\
        type Lr = Quantity<m, Rational[-3, 7; 1, 12]>;\n\
        function li using v(s: Sequence<Li>[0, 1]): Li pure { sum<Li>(x in s: x) }\n\
        function ld using v(s: Sequence<Ld>[0, 1]): Ld pure { sum<Ld>(x in s: x) }\n\
        function lr using v(s: Sequence<Lr>[0, 1]): Lr pure { sum<Lr>(x in s: x) }\n";
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the assembler builds the declarations");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the carried sums check"),
    );
    let wire = wire(&emit(&package));
    let mut modes: Vec<String> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| {
            node["body"]["operation"]["identity"]
                == json!("filament.op.collection.sum.carried_quantity")
        })
        .map(|node| {
            let operation = &node["body"]["operation"];
            assert_eq!(operation["laws"], json!([]));
            operation["mode"].to_string()
        })
        .collect();
    modes.sort();
    assert_eq!(
        modes,
        [
            json!({"kind": "rounding", "value": "exact"}).to_string(),
            json!({"kind": "rounding", "value": "exact"}).to_string(),
            json!({"kind": "rounding", "value": "nearest-even"}).to_string(),
        ]
    );
}

/// An emitted v2 artifact identical except that one `application` argument is
/// an inline `application` term is refused as `malformed_wire`, and no limit
/// is reported.
#[trace("TC-739", "FR-264-AC-3")]
#[test]
fn an_inline_nested_application_argument_is_a_malformed_wire() {
    let emission = emit(&golden::float_add_of(BuiltinType::Float64, "nearest-even"));
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
    let mut tampered = wire(&emission);
    let nodes = tampered["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let node = nodes
        .iter_mut()
        .find(|node| node["body"]["term"] == "application")
        .expect("the float addition is an application node");
    let inline = node["body"].clone();
    node["body"]["arguments"][0] = inline;
    let outcome = read_v2(
        &jcs(&tampered),
        library(),
        V2ReadLimits::fixture(),
        &read_evidence(&emission),
    );
    match outcome {
        Read::Refused(crate::read::V2ReadRefusal::Envelope { refusal, .. }) => {
            assert_eq!(
                refusal.code,
                filament_contract_model::CheckedPackageRefusalCode::MalformedWire
            );
        }
        other => panic!("expected Refused(Envelope(MalformedWire)), got {other:?}"),
    }
}

/// `f(x: Int[0, 9])`, FR-092's self-recursive G4 to G6.
fn recursive_f() -> CheckedPackage {
    let recursive = FunctionDeclaration::new(
        "f",
        vec![(
            "x".to_owned(),
            TypeForm::builtin(BuiltinType::Int, SPAN)
                .with_bounds(vec!["0".to_owned(), "9".to_owned()]),
        )],
        boolean(),
        Some(name("x")),
        Expression::if_then_else(
            Expression::binary(
                BinaryOperator::Greater,
                name("x"),
                Expression::integer(0_i64),
            ),
            Expression::call(
                "f".to_owned(),
                vec![Expression::binary(
                    BinaryOperator::Subtract,
                    name("x"),
                    Expression::integer(1_i64),
                )],
            ),
            Expression::boolean(true),
        ),
    );
    package(vec![recursive])
}

/// Every node of `package` as the emission arm writes it, in graph order,
/// including any node the emitter would omit.
fn written_nodes(package: &CheckedPackage) -> Vec<Value> {
    let (bounds, storage) = crate::emit::tests::execution();
    let graph = package.checker_record();
    let mut recorded =
        recorded_occurrences(graph, &bounds, &storage).expect("every role is FR-322's");
    let candidates: Vec<Candidate<'_>> = graph
        .semantic_graph()
        .nodes()
        .map(|node| {
            Candidate::of(
                &StructuralIds::default(),
                &ForeignNodes::default(),
                &HashSet::new(),
                node,
                recorded.remove(&node.key()).unwrap_or_default(),
            )
            .expect("a candidate")
        })
        .collect();
    let all: Vec<&Candidate<'_>> = candidates.iter().collect();
    let mut nodes: Vec<_> = graph_order(&all)
        .into_iter()
        .map(|candidate| {
            candidate
                .wire_node(
                    &StructuralIds::default(),
                    &BTreeSet::new(),
                    &|_, _| Some(CheckMode::Linked),
                    &bounds,
                    &storage,
                )
                .unwrap()
        })
        .collect();
    write_index_segments(
        IndexSegmentInput {
            ids: &StructuralIds::default(),
            nodes: &mut nodes,
            source_map: &mut [],
            step_rows: &mut [],
            schedulability_rows: &mut [],
            interned_aliases: &std::collections::HashMap::new(),
            foreign: &ForeignNodes::default(),
        },
        &mut NoopEmitProbe,
        None,
        &bounds,
        &storage,
    )
    .expect("every operand is written");
    nodes
        .iter()
        .map(|node| {
            let bytes = filament_canonical::to_vec(
                node,
                fsl_package_base::internal::canonical_limits(ceiling()),
            )
            .unwrap();
            serde_json::from_slice::<serde_json::Value>(&bytes).unwrap()
        })
        .collect()
}

/// The packages of TC-416 steps 1, 5 and 6.
fn tc_416_packages() -> [CheckedPackage; 3] {
    [
        package(vec![both(), nb(), h(), f(), t()]),
        recursive_f(),
        tree(),
    ]
}

/// TC-416 step 5 (FR-093-AC-7): a recursion group's members carry the group
/// digest as their label and are written together in ascending node-id
/// order (FR-880-AC-13): the
/// recursive `f`'s three members under FR-092's label, and `Tree`'s three.
#[trace("FR-093-AC-7", "TC-416")]
#[test]
fn recursion_group_members_are_written_in_ascending_node_id_order() {
    let (bounds, storage) = crate::emit::tests::execution();
    for (package, label) in [(recursive_f(), None::<String>), (tree(), None)] {
        let nodes = written_nodes(&package);
        let graph = WireGraph::of_node_values(&nodes, &bounds, &storage).unwrap();
        let members: Vec<(usize, &Value)> = nodes
            .iter()
            .enumerate()
            .filter(|(_, node)| node.get("recursion_group").is_some())
            .collect();
        assert_eq!(members.len(), 3);
        assert_eq!(members[2].0 - members[0].0, 2, "the members are contiguous");
        let keys: Vec<NodeKey> = members
            .iter()
            .map(|(_, member)| {
                graph
                    .key_of_value(&member["node_id"], &bounds, &storage)
                    .expect("a structural recursion member id")
            })
            .collect();
        assert!(
            keys.windows(2).all(|pair| pair[0] < pair[1]),
            "the members are written in ascending node-id order"
        );
        for (_, member) in &members {
            assert_eq!(member["recursion_group"], members[0].1["recursion_group"]);
        }
        if let Some(label) = label {
            assert_eq!(members[0].1["recursion_group"], json!(label));
        }
    }
}

/// FR-093 "Node dependencies" rules 1 to 3, rebuilt from a written node by a
/// test-side walker: body reference targets, operation member declarations and populations,
/// and a `bounded_domain` node's semantic type.
fn rebuilt_dependencies(graph: &WireGraph, node: &Value) -> Vec<Value> {
    fn walk(graph: &WireGraph, term: &Value, found: &mut BTreeSet<NodeKey>) {
        let (bounds, storage) = crate::emit::tests::execution();
        match term {
            Value::Object(members) => {
                if members.get("term") == Some(&json!("reference")) {
                    found.insert(
                        graph
                            .key_of_value(&members["target"], &bounds, &storage)
                            .expect("a structural reference target"),
                    );
                }
                for key in ["declaration", "population"] {
                    if let Some(named) = members
                        .get("operation")
                        .and_then(|operation| operation.get("member"))
                        .and_then(|member| member.get(key))
                    {
                        found.insert(
                            graph
                                .key_of_value(named, &bounds, &storage)
                                .expect("a structural member key"),
                        );
                    }
                }
                members.values().for_each(|value| walk(graph, value, found));
            }
            Value::Array(items) => items.iter().for_each(|item| walk(graph, item, found)),
            _ => {}
        }
    }
    let mut found = BTreeSet::new();
    walk(graph, &node["body"], &mut found);
    let (bounds, storage) = crate::emit::tests::execution();
    if node["node_tag"] == "bounded_domain" {
        found.insert(
            graph
                .key_of_value(&node["semantic_type"], &bounds, &storage)
                .expect("a structural semantic type"),
        );
    }
    found
        .into_iter()
        .map(|key| graph.wire_value(&key).expect("a graph node"))
        .collect()
}

/// TC-416 step 6 (FR-093-AC-12): every written node's `dependencies` equal
/// the list the rules rebuild from the node as written. `Tree`'s three group
/// members each list exactly one other member, and together form one
/// cycle (G7 lists G9, G8 lists G7, G9 lists G8).
#[trace("FR-093-AC-12", "TC-416")]
#[test]
fn dependencies_are_the_lists_the_rules_rebuild() {
    let (bounds, storage) = crate::emit::tests::execution();
    for package in tc_416_packages() {
        let nodes = written_nodes(&package);
        let graph = WireGraph::of_node_values(&nodes, &bounds, &storage).unwrap();
        for node in nodes.iter() {
            assert_eq!(
                node["dependencies"],
                json!(rebuilt_dependencies(&graph, node)),
                "{node}"
            );
        }
    }
    let nodes = written_nodes(&tree());
    let members: Vec<&Value> = nodes
        .iter()
        .filter(|node| node.get("recursion_group").is_some())
        .collect();
    let graph = WireGraph::of_node_values(&nodes, &bounds, &storage).unwrap();
    let key = |id: &Value| {
        graph
            .key_of_value(id, &bounds, &storage)
            .expect("a structural key")
    };
    let ids: BTreeSet<NodeKey> = members.iter().map(|node| key(&node["node_id"])).collect();
    let mut next = BTreeMap::new();
    for member in &members {
        let dependencies = member["dependencies"].as_array().unwrap();
        assert_eq!(dependencies.len(), 1, "{member}");
        assert!(ids.contains(&key(&dependencies[0])));
        next.insert(key(&member["node_id"]), key(&dependencies[0]));
    }
    let start = key(&members[0]["node_id"]);
    let mut at = start.clone();
    for _ in 0..3 {
        at = next[&at].clone();
    }
    assert_eq!(at, start, "the group's dependencies form one cycle");
}

/// TC-416 step 4 (FR-093-AC-9): every emitted node has at least one
/// occurrence, each is exactly an occurrence `check` recorded, and each
/// maps to its region. `t`'s literal `true` has three `expression`
/// occurrences.
#[trace("FR-093-AC-9", "TC-416")]
#[test]
fn every_emitted_node_has_its_recorded_occurrences() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = package(vec![t(), f()]);
    let emission = emit(&package);
    let wire = wire(&emission);
    let recorded: BTreeSet<(String, String, u64)> = package
        .checker_record()
        .occurrences(&bounds, &storage)
        .expect("the occurrences copy")
        .map(|(key, origin, _)| (key_text(&key), origin.role().to_string(), origin.ordinal()))
        .collect();
    let mut literal_expressions = 0;
    let graph = crate::wire_id::WireGraph::of_package_value(&wire, &bounds, &storage).unwrap();
    for node in nodes(&wire) {
        let occurrences = node["occurrences"].as_array().unwrap();
        assert!(!occurrences.is_empty(), "{node}");
        for occurrence in occurrences {
            let node_key = graph
                .key_of_value(&node["node_id"], &bounds, &storage)
                .expect("an emitted node id");
            let key = (
                key_text(&node_key),
                occurrence["role"].as_str().unwrap().to_owned(),
                occurrence["ordinal"].as_u64().unwrap(),
            );
            assert!(recorded.contains(&key), "{key:?}");
        }
        if node["semantic_form"] == "literal" && node["body"]["value"] == json!(true) {
            literal_expressions += occurrences
                .iter()
                .filter(|occurrence| occurrence["role"] == "expression")
                .count();
        }
    }
    assert_eq!(literal_expressions, 4, "three in t, one in f");
    let entries = wire["source_map"].as_array().unwrap();
    let occurrences: usize = nodes(&wire)
        .iter()
        .map(|node| node["occurrences"].as_array().unwrap().len())
        .sum();
    assert_eq!(entries.len(), occurrences);
    for entry in entries {
        assert_eq!(
            entry["regions"],
            json!([{
                "source": wire["lock"]["sources"][0],
                "start": 0,
                "end": TEXT.len(),
            }])
        );
    }
}

/// IR-280: IR's v2 vocabulary holds `value`/`parameter` (FR-092). A
/// package holding `both(a, b)` and `t` is written with nothing omitted,
/// `both`'s two parameter nodes included, and reads back Verified with both
/// functions exported.
#[trace("FR-093-AC-7", "TC-416")]
#[test]
fn a_function_with_parameters_is_written_whole() {
    let package = package(vec![both(), t()]);
    let both_key = package.checker_record().function_identity("both").unwrap();
    let emission = emit(&package);
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let parameters = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "value" && node["semantic_form"] == "parameter")
        .count();
    assert_eq!(parameters, 2, "a and b");
    let exports = verified_exports(&emission);
    assert_eq!(exports.get("both"), Some(&key_text(&both_key)));
    assert!(exports.contains_key("t"));
}

/// `Int[0, 9]`.
fn int_0_9() -> ValueType {
    let (bounds, storage) = crate::emit::tests::execution();
    ValueType::Int(
        filament_exact::IntegerInterval::construct(0_i64.into(), 9_i64.into(), &bounds, &storage)
            .unwrap(),
    )
}

/// `record Point { x: Int[0, 9]; y: Int[0, 9]; }` and
/// `tuple Pair(Int[0, 9], Int[0, 9]);`, FR-092's D1 and D5.
fn point_and_pair_types() -> TypeEnvironment {
    crate::emit::tests::type_environment(
        [
            CompositeDeclaration::new(
                fixture_type_key("Point"),
                "Point",
                CompositeShape::Record(vec![
                    FieldDeclaration::new("x", int_0_9(), Presence::Required),
                    FieldDeclaration::new("y", int_0_9(), Presence::Required),
                ]),
            ),
            CompositeDeclaration::new(
                fixture_type_key("Pair"),
                "Pair",
                CompositeShape::Tuple(vec![int_0_9(), int_0_9()]),
            ),
        ],
        [],
    )
}

/// A package declaring [`point_and_pair_types`], `enums` and `functions`.
fn declared_types(
    enums: Vec<fsl_semantics::check::EnumBinding>,
    functions: Vec<FunctionDeclaration>,
) -> CheckedPackage {
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = point_and_pair_types();
    declarations.enums = enums;
    declarations.functions = functions;
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the declared types check"),
    )
}

/// The written node declaring `name`.
fn declared<'w>(wire: &'w Value, name: &str) -> &'w Value {
    nodes(wire)
        .iter()
        .find(|node| node["declaration"]["qualified_name"] == json!([name]))
        .unwrap_or_else(|| panic!("{name} is written"))
}

/// FR-322: `check` records a `declaration`
/// occurrence for a declared record and tuple, located at the declared
/// name, so both are written with their `declaration` and read back
/// Verified: D1 and D5, exported under their declared names.
#[trace("FR-092-AC-9", "TC-416")]
#[test]
fn a_record_and_a_tuple_are_written_with_their_declarations() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = declared_types(Vec::new(), Vec::new());
    for name in ["Point", "Pair"] {
        let site = Location::root(
            filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                name: name.to_owned(),
            },
        );
        assert!(
            package
                .checker_record()
                .occurrences(&bounds, &storage)
                .expect("the occurrences copy")
                .any(
                    |(_, origin, location)| origin.role().as_str() == "declaration"
                        && *location == site
                ),
            "{name} has a declaration occurrence at its name"
        );
    }
    let emission = emit(&package);
    assert_eq!(emission.omitted(), []);
    let exports = verified_exports(&emission);
    let wire = wire(&emission);
    for (name, form) in [("Point", "record"), ("Pair", "tuple")] {
        let node = declared(&wire, name);
        assert_eq!(node["semantic_form"], form);
        let key =
            fsl_foundation::node_wire::node_key_from_json(&node["node_id"], &bounds, &storage)
                .expect("the structural node id is written");
        assert_eq!(
            node["occurrences"],
            json!([{"role": "declaration", "ordinal": 0}]),
            "{name}"
        );
        assert_eq!(exports.get(name), Some(&key_text(&key)));
    }
}

/// FR-322's declaration rule, as the emitter applies it: a record that
/// carries `declaration` with no `declaration` occurrence is omitted with
/// `DeclarationOccurrenceMismatch`, and the tuple is still written. `check`
/// always records the occurrence, so the test drops it from the recorded
/// set the emitter reads.
#[trace("TC-416")]
#[test]
fn a_declaration_without_its_occurrence_is_omitted() {
    let (bounds, storage) = crate::emit::tests::execution();
    let package = declared_types(Vec::new(), Vec::new());
    let graph = package.checker_record();
    let mut recorded =
        recorded_occurrences(graph, &bounds, &storage).expect("every role is FR-322's");
    let point = graph
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "record")
        .expect("Point's node");
    let tuple = graph
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "tuple")
        .expect("Pair's node");
    let candidates = Candidates::new(
        graph
            .semantic_graph()
            .nodes()
            .map(|node| {
                let mut occurrences = recorded.remove(&node.key()).unwrap_or_default();
                if node.key() == point.key() {
                    occurrences.retain(|(occurrence, _)| {
                        occurrence.role != CheckedOccurrenceRole::Declaration
                    });
                }
                Candidate::of(
                    &StructuralIds::default(),
                    &ForeignNodes::default(),
                    &HashSet::new(),
                    node,
                    occurrences,
                )
                .expect("a candidate")
            })
            .collect(),
    );
    let omitted: Vec<OmittedNode> = omissions(
        &StructuralIds::default(),
        &candidates,
        graph.source(),
        &ir_decodes,
        &HashSet::new(),
        &BTreeSet::new(),
        &|| Ok((Vec::new(), Default::default())),
    )
    .expect("the omissions compute")
    .into_iter()
    .map(|(_, omission)| omission)
    .collect();
    assert_eq!(
        omitted,
        [OmittedNode {
            node: node_id(point.key()),
            cause: OmissionCause::DeclarationOccurrenceMismatch,
        }]
    );
    assert!(!omitted
        .iter()
        .any(|omission| omission.node == node_id(tuple.key())));
}

/// A type declared by hand carries no span of its name (only the FR-091
/// assembler records one), so `emit_checked` cannot place its
/// `declaration` occurrence and refuses a package declaring one.
#[trace("TC-426")]
#[test]
fn emit_checked_cannot_place_a_type_declaration() {
    assert!(matches!(
        emit_checked(&declared_types(Vec::new(), Vec::new())),
        Err(EmitRefusal::UnlocatedOccurrence { .. })
    ));
}

/// A declared name segment that is not an identifier refuses naming that
/// segment, not an empty qualified name.
#[trace("TC-416")]
#[test]
fn a_declared_name_segment_that_is_no_identifier_refuses_by_that_segment() {
    let types = crate::emit::tests::type_environment(
        [CompositeDeclaration::new(
            fixture_type_key("Geo::1Point"),
            "Geo::1Point",
            CompositeShape::Tuple(vec![int_0_9()]),
        )],
        [],
    );
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = types;
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect_err("the name has no identifier segments");
    assert!(
        refusals.iter().any(|refusal| matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::NodePreimage(
                fsl_semantics::check::NodeKeyRefusal::InvalidQualifiedNameSegment { segment }
            ) if segment == "1Point"
        )),
        "{refusals:?}"
    );
}

/// Two enum bindings of one admitted declaration are one node with one
/// `declaration` occurrence.
#[trace("TC-416")]
#[test]
fn one_enum_declaration_bound_twice_is_declared_once() {
    let (bounds, storage) = crate::emit::tests::execution();
    let owner =
        || json!({"kind": "source", "authority": "a", "identity": "u", "package_name": "pkg"});
    let first = status_enum(owner(), "Status");
    let second = status_enum(owner(), "Status");
    let key = first.declaration.key();
    assert_eq!(key, second.declaration.key());
    let package = declared_types(vec![first, second], Vec::new());
    let declarations = package
        .checker_record()
        .occurrences(&bounds, &storage)
        .expect("the occurrences copy")
        .filter(|(node, origin, _)| *node == key && origin.role().as_str() == "declaration")
        .count();
    assert_eq!(declarations, 1);
}

/// `record Tree { kids: Sequence<Tree>[0, 3]; }`'s recursion group
/// is written whole: the record with its `declaration` and occurrence, its
/// sequence and its bound, and the package reads back Verified.
#[trace("TC-416")]
#[test]
fn a_recursive_record_is_written_with_its_declaration() {
    let package = tree();
    let emission = emit(&package);
    assert_eq!(emission.omitted(), []);
    assert!(verified_exports(&emission).contains_key("Tree"));
    let wire = wire(&emission);
    let record = declared(&wire, "Tree");
    assert_eq!(
        record["occurrences"],
        json!([{"role": "declaration", "ordinal": 0}])
    );
    let members = nodes(&wire)
        .iter()
        .filter(|node| node.get("recursion_group").is_some())
        .count();
    assert_eq!(members, 3);
}

/// An enum declaration preimage under `owner`, and its admitted
/// declaration and members, bound as `name`.
fn status_enum(owner: Value, name: &str) -> fsl_semantics::check::EnumBinding {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::value::enumeration::{
        AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
    };
    use fsl_semantics::value::{NodeOwner, OwnerSelection};

    let preimage = EnumDeclarationPreimage::from_json(
        json!({
            "version": "filament.enum-declaration-node/v1",
            "owner": owner,
            "qualified_declaration": [name],
            "ordered": true,
            "members": ["Ready", "Done"],
        }),
        &bounds,
        &storage,
    )
    .expect("a schema-valid preimage");
    let owners = OwnerSelection::new([NodeOwner::clone(preimage.owner())]);
    let key = preimage
        .key(&bounds, &storage)
        .expect("the enum has a structural key");
    let declaration =
        AdmittedEnumDeclaration::admit(preimage, key.clone(), &owners, &bounds, &storage)
            .expect("admitted");
    let members = ["Ready", "Done"]
        .into_iter()
        .map(|case| {
            let member = EnumMemberPreimage::from_json(json!({
                "version": "filament.enum-member-node/v1",
                "declaration_node_id": fsl_foundation::node_wire::node_key_to_json(&key, &bounds, &storage)
                    .expect("a structural enum declaration key"),
                "case": case,
            }), &bounds, &storage)
            .unwrap();
            let member_key = member.key(&bounds, &storage).expect("the member has a structural key");
            declaration.admit_member(&member, member_key, &bounds, &storage).unwrap()
        })
        .collect();
    fsl_semantics::check::EnumBinding::new(name.to_owned(), declaration, members, &bounds, &storage)
        .expect("the enum shape admits")
}

/// QSL-238 (FR-092 rule 1): lowering builds the enum declaration and member
/// nodes it names by key. A package with a record, a tuple, an enum
/// `Status` owned by the checked unit, `ready(): Status { Status::Ready }`
/// (an enum literal) and `keep(s: Status): Status { s }` (an enum-typed
/// parameter) reads back Verified. Each member depends on the
/// declaration, and no node names an absent one. `keep` and its parameter
/// are written (IR-280). An enum owned by a definition the lock does not
/// select is omitted, and the rest is still written.
#[trace("TC-416")]
#[test]
fn enum_declaration_and_member_nodes_are_written() {
    let (bounds, storage) = crate::emit::tests::execution();
    let local = status_enum(
        json!({"kind": "source", "authority": "a", "identity": "u", "package_name": "pkg"}),
        "Status",
    );
    let foreign = status_enum(
        json!({"kind": "definition", "authority": "agent-ix", "identity": "example-model", "package_name": "example-model"}),
        "Foreign",
    );
    let status = local.declaration.key();
    let foreign_key = foreign.declaration.key();
    let status_type = || TypeForm::name("Status", SPAN);
    let ready = FunctionDeclaration::new(
        "ready",
        Vec::new(),
        status_type(),
        None,
        name("Status::Ready"),
    );
    let keep = FunctionDeclaration::new(
        "keep",
        vec![("s".to_owned(), status_type())],
        status_type(),
        None,
        name("s"),
    );
    let package = declared_types(vec![local, foreign], vec![ready, keep]);
    let parameter = package
        .checker_record()
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "parameter")
        .expect("keep's parameter node");
    assert_eq!(parameter.semantic_type(), Some(status.clone()));
    let keep_key = package.checker_record().function_identity("keep").unwrap();
    let emission = emit(&package);
    let omitted: BTreeMap<NodeKey, &OmissionCause> = emission
        .omitted()
        .iter()
        .map(|omission| {
            let wire = serde_json::to_value(&omission.node).expect("an omitted node id encodes");
            (
                fsl_foundation::node_wire::node_key_from_json(&wire, &bounds, &storage)
                    .expect("an omitted structural key"),
                &omission.cause,
            )
        })
        .collect();
    assert_eq!(
        omitted.get(&foreign_key),
        Some(&&OmissionCause::UnlockedOwner)
    );
    assert!(
        !omitted
            .values()
            .any(|cause| matches!(cause, OmissionCause::NamesAbsentNode(_))),
        "{omitted:?}"
    );
    assert!(!omitted.contains_key(&parameter.key()));
    // The foreign enum's two members name its declaration.
    assert_eq!(omitted.len(), 3, "{omitted:?}");
    let exports = verified_exports(&emission);
    for name in ["Point", "Pair", "Status", "ready"] {
        assert!(exports.contains_key(name), "{name}: {exports:?}");
    }
    assert_eq!(exports.get("keep"), Some(&key_text(&keep_key)));
    let wire = wire(&emission);
    let declaration = declared(&wire, "Status");
    assert_eq!(declaration["node_id"], node_id_of(&wire, &status));
    assert_eq!(declaration["node_tag"], "scalar_type");
    assert_eq!(declaration["semantic_form"], "enum");
    assert_eq!(declaration["semantic_type"], declaration["node_id"]);
    assert_eq!(declaration["dependencies"], json!([]));
    let members: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "enum_value")
        .collect();
    let cases: BTreeSet<&str> = members
        .iter()
        .map(|node| node["body"]["value"].as_str().unwrap())
        .collect();
    assert_eq!(cases, BTreeSet::from(["Ready", "Done"]));
    let ready_node = declared(&wire, "ready");
    let ready_member = members
        .iter()
        .find(|node| node["body"]["value"] == "Ready")
        .unwrap();
    assert_eq!(
        ready_node["body"]["members"][1]["value"]["target"], ready_member["node_id"],
        "ready's body is the Ready member node"
    );
    assert!(ready_member["occurrences"]
        .as_array()
        .unwrap()
        .contains(&json!({"role": "expression", "ordinal": 0})));
    for member in members {
        assert_eq!(member["semantic_type"], declaration["node_id"]);
        assert_eq!(member["dependencies"], json!([declaration["node_id"]]));
        assert!(member.get("declaration").is_none());
    }
}

/// IR-242: IR keys an application node in a recursion group by FR-322's
/// `{size, ordinal}` in graph order, as `check` keys it. `g(): Boolean { if
/// true then true else g() }` puts two application nodes in `g`'s group, and
/// the recursive `f(x: Int[0, 9])` puts three nodes in its group: each
/// package is written with nothing omitted and reads back Verified.
#[trace("FR-093-AC-7", "TC-416")]
#[test]
fn a_recursion_group_holding_an_application_is_written() {
    let g = function(
        "g",
        &[],
        Expression::if_then_else(
            Expression::boolean(true),
            Expression::boolean(true),
            Expression::call("g".to_owned(), Vec::new()),
        ),
    );
    for (package, function) in [(package(vec![g, t()]), "g"), (recursive_f(), "f")] {
        let members: Vec<&SemanticNode> = package
            .checker_record()
            .semantic_graph()
            .nodes()
            .filter(|node| node.recursion().is_some())
            .collect();
        let key = package
            .checker_record()
            .function_identity(function)
            .unwrap();
        assert!(
            members.iter().any(|node| node.key() == key),
            "{function} is in its own group"
        );
        assert!(
            members
                .iter()
                .filter(|node| matches!(
                    node.body(),
                    fsl_semantics::check::BodyTerm::Application(_)
                ))
                .count()
                >= 2,
            "{function}'s group holds application nodes"
        );
        let emission = emit(&package);
        assert_eq!(emission.omitted(), [], "{function}");
        let wire = wire(&emission);
        let written = nodes(&wire)
            .iter()
            .filter(|node| node.get("recursion_group").is_some())
            .count();
        assert_eq!(
            written,
            members.len(),
            "{function}'s whole group is written"
        );
        let exports = verified_exports(&emission);
        assert_eq!(exports.get(function), Some(&key_text(&key)));
    }
}

/// FR-746 refuses an empty checked graph before emission.
#[trace("FR-093-AC-7", "TC-416")]
#[test]
fn an_empty_package_refuses_during_check() {
    let refusals = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    )
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .expect_err("an empty package has no graph to emit");
    assert!(matches!(
        refusals.as_slice(),
        [SemanticCheckRefusal { cause, .. }]
            if matches!(cause.as_ref(), fsl_semantics::check::CheckCause::EmptyPackage { .. })
    ));
}

/// An occurrence the caller's region conversion cannot place refuses the
/// emission, naming the occurrence.
#[trace("FR-093-AC-9", "TC-416")]
#[test]
fn an_unplaced_occurrence_refuses() {
    let refusal = emit_package(&package(vec![t()]), |_| None).unwrap_err();
    assert!(
        matches!(refusal, EmitRefusal::UnlocatedOccurrence { .. }),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), Code::UnsupportedProjection);
    // IR refuses an empty region (`start >= end`), so it places nothing.
    let empty = emit_package(&package(vec![t()]), |_| {
        Some(SourceRegion::new(source(), 3, 3).unwrap())
    })
    .unwrap_err();
    assert!(
        matches!(empty, EmitRefusal::UnlocatedOccurrence { .. }),
        "{empty:?}"
    );
}

/// FR-062-AC-5 third clause, S4 emitter half (TC-160 step 6):
/// `emit_checked` returns an emission or an `EmitRefusal`, never
/// `Incomplete`, across a fixture set of a package that writes every node and
/// three whose occurrences it cannot
/// place (`t` and `q`/`t` built without spans, and a declared type). `classify` matches `Result<Emission, EmitRefusal>` and
/// every `EmitRefusal` variant with no wildcard arm, so a variant added to the
/// refusal type, such as an `Incomplete`, stops this test compiling until it
/// says what the emitter does with it; the exact classification per fixture
/// fails if `emit_checked` answered any of them differently.
#[trace("TC-160", "FR-062-AC-5")]
#[test]
fn emit_checked_never_returns_incomplete_across_the_fixture_set() {
    #[derive(Debug, Eq, PartialEq)]
    enum Seen {
        Written { omitting: bool },
        UnlocatedOccurrence,
        UnknownOccurrenceRole,
        Encoding,
        TimedModelNodeSetMismatch,
        TimedModelWriterInvariant,
        MonitorPlanInvariant,
        MonitorPlanAmbiguous,
        MonitorBaseRefused,
        RefinementSubjectNotEmitted,
        RefinementIdentityEncoding,
        LiteralEncoding,
        RefinementNotEmitted,
        UnlocatedRefinementDeclaration,
        MissingTemporalClockSelection,
        SurplusTemporalClockSelection,
        DuplicateTemporalClockSelection,
        TemporalClockProfileMismatch,
        ProtocolResultInvariant,
        ProtocolResultsRequired,
        RequirementNotEmitted(&'static str, &'static str),
    }
    fn classify(result: Result<Emission, EmitRefusal>) -> Seen {
        match result {
            Ok(emission) => Seen::Written {
                omitting: !emission.omitted().is_empty(),
            },
            Err(EmitRefusal::NothingToEmit { .. }) => {
                panic!("the fixture is a checked package with nodes to emit")
            }
            Err(EmitRefusal::UnlocatedOccurrence { .. }) => Seen::UnlocatedOccurrence,
            Err(EmitRefusal::UnknownOccurrenceRole { .. }) => Seen::UnknownOccurrenceRole,
            Err(EmitRefusal::Encoding { .. }) => Seen::Encoding,
            Err(EmitRefusal::TimedModelNodeSetMismatch) => Seen::TimedModelNodeSetMismatch,
            Err(EmitRefusal::UnkeyedProbabilisticClaim { .. }) => {
                panic!("lowering keys every probabilistic claim")
            }
            Err(EmitRefusal::UnresolvedClaimWorkload { .. }) => {
                panic!("emission emits every recorded workload a claim is stated under")
            }
            Err(EmitRefusal::UnresolvedClaimReward { .. }) => {
                panic!("emission emits every recorded reward a claim reads")
            }
            Err(
                EmitRefusal::TimedModelWriterInvariant(_) | EmitRefusal::DuplicateTimedRoot { .. },
            ) => Seen::TimedModelWriterInvariant,
            Err(EmitRefusal::MonitorPlanInvariant(_)) => Seen::MonitorPlanInvariant,
            Err(EmitRefusal::RequirementRowCarry(_)) => {
                panic!(
                    "emit_checked writes its own requirement rows; only a re-encoder carries them"
                )
            }
            Err(EmitRefusal::TypeInvariantCarry(_)) => {
                panic!("emit_checked builds its own invariant rows; only a re-encoder carries them")
            }
            Err(EmitRefusal::MonitorPlanAmbiguous { .. }) => Seen::MonitorPlanAmbiguous,
            Err(EmitRefusal::MonitorBaseRefused(_)) => Seen::MonitorBaseRefused,
            Err(EmitRefusal::RefinementSubjectNotEmitted) => Seen::RefinementSubjectNotEmitted,
            Err(EmitRefusal::RefinementIdentityEncoding) => Seen::RefinementIdentityEncoding,
            Err(EmitRefusal::LiteralEncoding) => Seen::LiteralEncoding,
            Err(EmitRefusal::RefinementNotEmitted) => Seen::RefinementNotEmitted,
            Err(EmitRefusal::UnlocatedRefinementDeclaration) => {
                Seen::UnlocatedRefinementDeclaration
            }
            Err(EmitRefusal::MissingTemporalClockSelection { .. }) => {
                Seen::MissingTemporalClockSelection
            }
            Err(EmitRefusal::SurplusTemporalClockSelection { .. }) => {
                Seen::SurplusTemporalClockSelection
            }
            Err(EmitRefusal::DuplicateTemporalClockSelection { .. }) => {
                Seen::DuplicateTemporalClockSelection
            }
            Err(EmitRefusal::TemporalClockProfileMismatch { .. }) => {
                Seen::TemporalClockProfileMismatch
            }
            Err(EmitRefusal::InvalidTemporalClockValue { .. }) => {
                panic!("the fixture set selects only valid temporal clock values")
            }
            Err(EmitRefusal::ClockSelection(_)) => {
                panic!("the emitter never resolves clock names")
            }
            Err(EmitRefusal::PerTraceClockConfigurations { .. }) => {
                panic!("the emitter never derives clock configurations")
            }
            Err(EmitRefusal::ProtocolResultInvariant) => Seen::ProtocolResultInvariant,
            Err(EmitRefusal::ProtocolResultsRequired) => Seen::ProtocolResultsRequired,
            Err(EmitRefusal::RequirementNotEmitted { kind, shape }) => {
                Seen::RequirementNotEmitted(kind, shape)
            }
            Err(EmitRefusal::SourcePopulationBoundNotEmitted { .. }) => {
                panic!("the fixture set bounds no source population")
            }
            Err(EmitRefusal::OutputLimit(_)) => {
                panic!("the fixture set emits under a ceiling no fixture reaches")
            }
            Err(EmitRefusal::SourceMapInvariant | EmitRefusal::UnresolvedNodeReference) => {
                panic!("the typed inspection source map matches the emitted entries")
            }
            Err(EmitRefusal::OperandNotInGraph { .. }) => {
                panic!("every operand of a written node is a graph node")
            }
            Err(EmitRefusal::MissingEqualityIdentityContext { .. }) => {
                panic!("every emitted equality retains its exact producer occurrence")
            }
            Err(EmitRefusal::MissingDispatchIdentityContext { .. }) => {
                panic!("every dispatched call retains its exact producer decision")
            }
            Err(
                EmitRefusal::MissingProtocolLocationContext { .. }
                | EmitRefusal::UnrecordedProtocolTerm { .. },
            ) => {
                panic!("every protocol slot term has one recorded application occurrence")
            }
            Err(EmitRefusal::ForeignDimensionOperand { .. }) => {
                panic!("the fixture set declares no cross-package dimension equivalence")
            }
            Err(
                EmitRefusal::UseLocationLimit { .. }
                | EmitRefusal::UseLocationAllocation { .. }
                | EmitRefusal::UseLocationEntryAllocation { .. }
                | EmitRefusal::UseLocationSizeOverflow { .. }
                | EmitRefusal::SourceUseOwnerRequired
                | EmitRefusal::SourceUseContextChanged
                | EmitRefusal::SourceUseOwnerPoisoned
                | EmitRefusal::UseLocationInvariant { .. },
            ) => panic!("the fixture's consuming-use producer must remain available"),
            Err(EmitRefusal::Cancelled { .. }) => panic!("no handle was cancelled"),
            Err(EmitRefusal::Stopped(_)) => panic!("no owner stopped the emitter"),
            Err(EmitRefusal::StaleProtocolReference { .. }) => {
                panic!("the fixture set holds no protocol reference")
            }
            Err(EmitRefusal::Abstraction(_)) => {
                panic!("the fixture set binds no abstraction relation")
            }
            Err(EmitRefusal::ProbabilisticModelNotEmitted { .. }) => {
                panic!("the fixture set declares no random parameter, reward or workload")
            }
            Err(EmitRefusal::TimedOrder(_)) => {
                panic!("the fixture set declares no timed model")
            }
        }
    }
    assert_eq!(
        classify(emit_checked(&package(vec![t_read_from_text()]))),
        Seen::Written { omitting: false }
    );
    assert_eq!(
        classify(emit_checked(&q_and_t_package())),
        Seen::UnlocatedOccurrence
    );
    assert_eq!(
        classify(emit_checked(&package(vec![t()]))),
        Seen::UnlocatedOccurrence
    );
    assert_eq!(
        classify(emit_checked(&declared_types(Vec::new(), Vec::new()))),
        Seen::UnlocatedOccurrence
    );
}

/// FR-276: a handle cancelled before the call stops the emitter at its first
/// charge, and it writes no bytes.
#[test]
fn a_cancelled_handle_stops_the_emitter_before_it_writes_a_node() {
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Deadline);
    match crate::emit(
        &package(vec![t_read_from_text()]),
        &crate::EmitRequest {
            cancel: Some(&cancel),
            ..crate::EmitRequest::new(ceiling())
        },
    ) {
        Err(EmitRefusal::Cancelled { cause }) => {
            assert_eq!(cause, filament_exact::CancelCause::Deadline);
        }
        Err(other) => panic!("expected a cancellation, got {other:?}"),
        Ok(_) => panic!("a cancelled emitter wrote bytes"),
    }
}
/// TC-416 step 3 (FR-093-CON-2): the `package` crate's non-test code calls
/// no node body term constructor, no node key function and no `NodeKey`
/// constructor. A source scan: the property is the absence of a call.
#[trace("FR-093-CON-2", "TC-416")]
#[test]
fn the_package_crate_builds_no_term_and_mints_no_key() {
    let package_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let writer_root = package_root.join("src");
    let reader_source_root = package_root
        .parent()
        .expect("the package manifest is inside the workspace")
        .join("fsl-package-read/src");
    let reader_root = reader_source_root.join("read/mod.rs");
    let forbidden = [
        "LeafTerm::reference(",
        "LeafTerm::literal(",
        "MemberTerm::binding(",
        "MemberTerm::bound(",
        "BodyTerm::literal(",
        "BodyTerm::application(",
        "node_key(",
        "group_keys(",
        "NodeKey::from_digest(",
        "NodeKey::from(",
    ];
    let writer_calls = package_source_scan::find_forbidden_calls(&writer_root, &forbidden)
        .expect("the shipped writer source module tree can be scanned");
    let reader_calls = package_source_scan::find_forbidden_calls_from_file(
        &reader_source_root,
        &reader_root,
        &reader_source_root.join("read"),
        &forbidden,
    )
    .expect("the shipped reader module tree can be scanned");
    assert!(
        writer_calls.is_empty() && reader_calls.is_empty(),
        "writer findings:\n{}\nreader findings:\n{}",
        writer_calls.join("\n"),
        reader_calls.join("\n"),
    );
}

/// `t` read from [`TEXT`]: its form carries the span of its declaration and
/// of every body node (FR-091-AC-10).
fn t_read_from_text() -> FunctionDeclaration {
    let text = std::str::from_utf8(TEXT).unwrap();
    let find = |needle: &str, from: usize| {
        let start = from + text[from..].find(needle).unwrap();
        fsl_foundation::Span {
            start,
            end: start + needle.len(),
        }
    };
    let whole = find("if true then true else true", 0);
    let mut body = ExpressionSpans::new(whole).unwrap();
    let mut from = whole.start + "if".len();
    for _ in 0..3 {
        let literal = find("true", from);
        body.push_child(body.root(), literal).unwrap();
        from = literal.end;
    }
    t().with_spans(DeclarationSpans {
        declaration: fsl_foundation::Span {
            start: 0,
            end: TEXT.len(),
        },
        body,
        measure: None,
    })
    .expect("the spans fit t")
}

/// FR-096, ADR-013 O-12: `emit_checked` places every occurrence
/// through the checked unit's own form spans, with no caller conversion.
/// The package reads back Verified, and each region's bytes are the source
/// text of an expression of `t`: its whole body, or one `true` literal.
#[trace("FR-096-AC-1", "FR-091-AC-10", "TC-426")]
#[test]
fn emit_checked_places_occurrences_at_the_form_spans() {
    let emission = emit_checked(&package(vec![t_read_from_text()])).expect("t emits");
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
    let wire = wire(&emission);
    let entries = wire["source_map"].as_array().unwrap();
    assert!(!entries.is_empty());
    let mut texts = BTreeSet::new();
    for entry in entries {
        for region in entry["regions"].as_array().unwrap() {
            assert_eq!(region["source"], wire["lock"]["sources"][0]);
            let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
            let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
            texts.insert(std::str::from_utf8(&TEXT[start..end]).unwrap().to_owned());
        }
    }
    assert!(texts.contains("if true then true else true"), "{texts:?}");
    assert!(texts.contains("true"), "{texts:?}");
    for text in &texts {
        assert!(
            ["if true then true else true", "true"].contains(&text.as_str()),
            "{text:?} is no expression of t"
        );
    }
    // A package whose form carries no spans has no region to place.
    assert!(matches!(
        emit_checked(&package(vec![t()])),
        Err(EmitRefusal::UnlocatedOccurrence { .. })
    ));
}
/// A unit whose function `f` calls another, `g` -- FR-065-AC-3's own
/// scenario: a call's own source occurrence, not a declaration's.
const CALL_TEXT: &[u8] =
    b"function g using v(): Boolean pure { true }\nfunction f using v(): Boolean pure { g() }\n";
/// The unique "g()" span in [`CALL_TEXT`].
fn call_span() -> fsl_foundation::Span {
    let text = std::str::from_utf8(CALL_TEXT).unwrap();
    let start = text.rfind("g()").expect("the call is in the fixture");
    fsl_foundation::Span {
        start,
        end: start + "g()".len(),
    }
}
/// `f`'s own declaration span in [`CALL_TEXT`]: from `function f` to the
/// unit's end.
fn f_declaration_span() -> fsl_foundation::Span {
    let text = std::str::from_utf8(CALL_TEXT).unwrap();
    let start = text
        .rfind("function f")
        .expect("f's declaration is in the fixture");
    fsl_foundation::Span {
        start,
        end: text.len(),
    }
}
/// `g`, with real spans: every occurrence `emit_checked` walks must resolve
/// a region (`emit_checked_places_occurrences_at_the_form_spans`'s own
/// "a package whose form carries no spans has no region to place" case,
/// above), so `g` needs its own spans just as much as `f` does, even though
/// this test's assertions are all about `f`'s call.
fn g_with_spans() -> FunctionDeclaration {
    let text = std::str::from_utf8(CALL_TEXT).unwrap();
    let declaration_end = text
        .find("function f")
        .expect("f's declaration is in the fixture");
    let body_start = text.find("true").expect("g's body is in the fixture");
    let body = fsl_foundation::Span {
        start: body_start,
        end: body_start + "true".len(),
    };
    function("g", &[], Expression::boolean(true))
        .with_spans(DeclarationSpans {
            declaration: fsl_foundation::Span {
                start: 0,
                end: declaration_end,
            },
            body: ExpressionSpans::new(body).expect("g's body span admits a root"),
            measure: None,
        })
        .expect("g's body is its own root, with no children")
}

/// `g` (`true`) and `f` (`g()`), with `f`'s call span set to `call` -- the
/// unit's own "g()" text for the real fixture, or a one-byte-wider
/// corruption of it for the alternate-package control.
fn f_calls_g(call: fsl_foundation::Span) -> (FunctionDeclaration, FunctionDeclaration) {
    let g = g_with_spans();
    let spans = DeclarationSpans {
        declaration: f_declaration_span(),
        body: ExpressionSpans::new(call).expect("a call span admits a root"),
        measure: None,
    };
    let f = FunctionDeclaration::new(
        "f",
        Vec::new(),
        boolean(),
        None,
        Expression::call("g".to_owned(), Vec::new()),
    )
    .with_spans(spans)
    .expect("the call is the body's own root, with no children");
    (g, f)
}

/// `g`/`f`'s own source, distinct from [`source`]'s [`TEXT`] fixture.
fn call_source() -> RawSourceRef {
    fsl_semantics::check::admitted_source(
        fsl_foundation::SourceIdentity::new("a", "call-occurrence"),
        CALL_TEXT,
    )
}

/// `functions`, checked (not yet linked) against [`call_source`].
fn checked_call_package(
    functions: Vec<FunctionDeclaration>,
) -> fsl_semantics::check::SourceCheckedGraph {
    let mut declarations = PackageDeclarations::new(
        call_source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions = functions;
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("g and f check cleanly")
}

/// The call node's own key and (identity, role, ordinal) occurrence,
/// resolved against `checked`.
fn call_identity_and_location(
    checked: &fsl_semantics::check::SourceCheckedGraph,
) -> (NodeKey, Origin, Location) {
    let identity = checked
        .semantic_graph()
        .nodes()
        .find(|node| node.semantic_form() == "call")
        .map(|node| node.key())
        .expect("the call node was lowered");
    let origin = {
        let (bounds, storage) = crate::emit::tests::execution();
        let role = Role::construct("expression".into(), &bounds, &storage).expect("a role");
        Origin::construct(role, 0, &bounds, &storage).expect("an origin")
    };
    let location = checked
        .checked()
        .occurrences()
        .resolve(&identity.clone(), &origin)
        .expect("check records the call's own occurrence")
        .clone();
    (identity, origin, location)
}

/// FR-065-AC-3: the call's own source occurrence resolves to the
/// same byte span through a real `filament.checked-package/v2` emit/decode
/// round trip -- a leg `fsl-eval`'s own minimal `filament.checked-function-
/// package/v2` encoding (deleted with fsl-eval's second v2 producer) never
/// could exercise, since that encoding carried no source map at all (only a declared function's
/// own name and identity). `emit_checked`'s real source map does, so this
/// is where FR-065-AC-3's v2 checkpoint actually lives.
#[trace("FR-065-AC-3", "TC-163")]
#[test]
fn emit_checked_places_the_calls_occurrence_at_its_own_source_span() {
    let call = call_span();
    let (g, f) = f_calls_g(call);
    let checked = checked_call_package(vec![g, f]);
    let (identity, origin, location) = call_identity_and_location(&checked);
    let pre_link = checked
        .region(&location)
        .expect("the call's region resolves before linking");
    assert_eq!(
        fsl_foundation::Span {
            start: usize::try_from(pre_link.start()).unwrap(),
            end: usize::try_from(pre_link.end()).unwrap(),
        },
        call,
        "the resolved region must be the call's own source span"
    );

    let linked = CheckedPackage::link(checked);
    let after_linking = linked
        .checker_record()
        .region(&location)
        .expect("the call's region resolves after S4 linking");
    assert_eq!(
        after_linking, pre_link,
        "S4 linking must not move or drop the call's own source region"
    );
    let emission = emit_checked(&linked).expect("g and f emit");
    let outcome = read_back(&emission);
    let Read::Verified { source_map, .. } = outcome else {
        panic!("expected Verified, got {outcome:?}");
    };
    let key = OccurrenceKey::new(identity.clone(), origin.clone());
    let regions = source_map
        .regions(&key)
        .expect("the decoded source map carries the call's own occurrence");
    assert_eq!(
        regions.len(),
        1,
        "the call has exactly one recorded occurrence"
    );
    assert_eq!(
        regions[0], pre_link,
        "the call's region must survive a real v2 emit/decode round trip unchanged"
    );

    // A hand-built alternate package whose `DeclarationSpans` is one byte
    // wider, fed through the same real `check` -> `region()` pipeline as
    // the fixture above.
    let corrupted_call = fsl_foundation::Span {
        start: call.start,
        end: call.end + 1,
    };
    let (alternate_g, alternate_f) = f_calls_g(corrupted_call);
    let alternate = checked_call_package(vec![alternate_g, alternate_f]);
    let (alternate_identity, alternate_origin, alternate_location) =
        call_identity_and_location(&alternate);
    let alternate_region = alternate
        .region(&alternate_location)
        .expect("the corrupted alternate's call region resolves");
    assert_ne!(
        alternate_region, pre_link,
        "a one-byte-wider span must resolve to a genuinely different region"
    );
    // Sanity: the corrupted alternate still records the call under the same
    // (identity, role, ordinal) key -- content, not the occurrence key
    // shape, is what differs.
    assert_eq!(alternate_identity, identity);
    assert_eq!(alternate_origin, origin);
}

/// A unit whose function takes and returns bounded integers.
const INT_TEXT: &[u8] = b"function inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }";

/// `inc` read from [`INT_TEXT`], with the span of its declaration and of
/// every body node (FR-091-AC-10).
fn inc_read_from_text() -> FunctionDeclaration {
    let text = std::str::from_utf8(INT_TEXT).unwrap();
    // The last occurrence: every body text sits after the signature.
    let find = |needle: &str| {
        let start = text.rfind(needle).unwrap();
        fsl_foundation::Span {
            start,
            end: start + needle.len(),
        }
    };
    let int = |low: &str, high: &str| {
        TypeForm::builtin(BuiltinType::Int, SPAN).with_bounds(vec![low.into(), high.into()])
    };
    let mut body = ExpressionSpans::new(find("x + 1")).unwrap();
    body.push_child(body.root(), find("x")).unwrap();
    body.push_child(body.root(), find("1")).unwrap();
    FunctionDeclaration::new(
        "inc",
        vec![("x".to_owned(), int("0", "9"))],
        int("0", "10"),
        None,
        Expression::binary(BinaryOperator::Add, name("x"), Expression::integer(1_i64)),
    )
    .with_spans(DeclarationSpans {
        declaration: fsl_foundation::Span {
            start: 0,
            end: INT_TEXT.len(),
        },
        body,
        measure: None,
    })
    .expect("the spans fit inc")
}

/// FR-096: the checker's `generated` nodes (the `Int` scalar type
/// under each bounded domain) are placed at the body of the declaration
/// that names them, so a package using an integer emits through
/// `emit_checked` and reads back Verified.
#[trace("FR-096-AC-1", "TC-426")]
#[test]
fn generated_nodes_are_placed_at_their_enclosing_declaration() {
    let source = fsl_semantics::check::admitted_source(
        fsl_foundation::SourceIdentity::new("a", "u"),
        INT_TEXT,
    );
    let mut declarations = PackageDeclarations::new(
        source,
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.functions = vec![inc_read_from_text()];
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("inc checks"),
    );
    let emission = emit_checked(&package).expect("inc emits");
    assert!(
        matches!(read_back(&emission), Read::Verified { .. }),
        "{:?}",
        read_back(&emission)
    );
    let wire = wire(&emission);
    let generated: Vec<&Value> = wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["role"] == "generated")
        .collect();
    assert!(!generated.is_empty(), "{}", wire["source_map"]);
    for entry in generated {
        for region in entry["regions"].as_array().unwrap() {
            let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
            let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
            assert_eq!(&INT_TEXT[start..end], b"x + 1");
        }
    }
}

/// A unit with a declared record, an `Integer` function and a function with
/// parameters, the FR-091 round trip's source.
const SPINE_TEXT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.model.complete/v1\";\n\
    record Point { x: Integer; y: Integer; }\n\
    function one using v(): Integer pure { 1 + 0 }\n\
    function both using v(a: Boolean, b: Boolean): Boolean pure { a and b }\n";

/// FR-091 end to end: source text goes through S1 (`fsl_cst::parse`), S2
/// (`fsl_forms::build_unit`), the E3 assembler, S3 `check`, S4 `link` and
/// `emit_checked`, and I2 reads the bytes back Verified with nothing
/// omitted: `both`'s `value`/`parameter` nodes are written (IR-280). The
/// record's `declaration` occurrence is placed at its declared name, each
/// parameter's occurrences at regions of `both`, every occurrence at a
/// region of the unit, and (FR-341-AC-10) every occurrence of a
/// `value`/`parameter` node has role `expression`.
#[trace(
    "FR-091-AC-10",
    "FR-096-AC-1",
    "FSpec-FR-341-AC-10",
    "TC-426",
    "TC-1111",
    "NFR-015-AC-6"
)]
#[test]
fn source_text_compiles_through_the_spine_and_reads_back_verified() {
    let (bounds, storage) = crate::emit::tests::execution();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        SPINE_TEXT.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the assembler builds the package declarations");
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the package checks"),
    );
    let emission = emit_checked(&package).expect("the package emits with its source map");
    assert_eq!(emission.omitted(), []);
    let exports = verified_exports(&emission);
    assert!(exports.contains_key("Point"), "{exports:?}");
    assert!(exports.contains_key("one"), "{exports:?}");
    assert!(exports.contains_key("both"), "{exports:?}");

    let wire = wire(&emission);
    let point = declared(&wire, "Point");
    let entries: Vec<&Value> = wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["node_id"] == point["node_id"] && entry["role"] == "declaration")
        .collect();
    let [entry] = entries.as_slice() else {
        panic!("Point has one declaration entry: {}", wire["source_map"]);
    };
    let region = &entry["regions"][0];
    let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
    let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
    assert_eq!(&SPINE_TEXT[start..end], "Point");
    let both_start = SPINE_TEXT.find("function both").unwrap();
    let both_end = both_start + SPINE_TEXT[both_start..].find('}').unwrap() + 1;
    let both = both_start..both_end;
    let parameters: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "value" && node["semantic_form"] == "parameter")
        .collect();
    assert_eq!(parameters.len(), 2, "a and b");
    for parameter in parameters {
        let mut placed = 0;
        for entry in wire["source_map"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|entry| entry["node_id"] == parameter["node_id"])
        {
            assert_eq!(
                entry["role"], "expression",
                "FR-341-AC-10: {parameter}'s occurrence has role expression: {entry}"
            );
            for region in entry["regions"].as_array().unwrap() {
                let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
                let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
                assert!(
                    both.start <= start && end <= both.end,
                    "{entry} lies in both ({both:?})"
                );
                placed += 1;
            }
        }
        assert!(placed > 0, "{parameter} has a placed occurrence");
    }
    for entry in wire["source_map"].as_array().unwrap() {
        for region in entry["regions"].as_array().unwrap() {
            let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
            assert!(end <= SPINE_TEXT.len(), "{entry}");
        }
    }
}

/// The `metre` unit of dimension `Length`, declared by the fixture unit's
/// own source, whose owner the emitted lock selects; and its unit id.
pub(super) fn source_metre_units() -> (
    filament_semantic_value::quantity::UnitTable,
    filament_exact::UnitId,
) {
    let owner = json!({"kind": "source", "authority": "a", "identity": "u", "package_name": "pkg"});
    let (table, metre) = metre_units_owned_by(owner);
    (table, filament_exact::UnitId::Declared(metre))
}

/// The root unit `metre` of the base dimension `Length` under `owner`,
/// admitted under their recomputed keys, and the `metre` key.
fn metre_units_owned_by(owner: Value) -> (filament_semantic_value::quantity::UnitTable, NodeKey) {
    let (bounds, storage) = crate::emit::tests::execution();
    use fsl_semantics::value::{
        admit_unit_graph, DimensionPreimage, NodeOwner, OwnerSelection, UnitPreimage,
    };
    let length = DimensionPreimage::from_json(
        json!({
            "version": "filament.dimension-node/v1",
            "owner": owner,
            "qualified_declaration": ["Example", "Length"],
            "terms": [],
        }),
        &bounds,
        &storage,
    )
    .expect("a base dimension");
    let length_key = length
        .key(&bounds, &storage)
        .expect("the dimension has a structural key");
    let metre = UnitPreimage::from_json(json!({
        "version": "filament.unit-node/v1",
        "owner": owner,
        "qualified_declaration": ["Example", "metre"],
        "dimension_node_id": fsl_foundation::node_wire::node_key_to_json(&length_key, &bounds, &storage).expect("a dimension key"),
        "target_unit_node_id": null,
        "scale": {"numerator": "1", "denominator": "1"},
        "offset": {"numerator": "0", "denominator": "1"},
    }), &bounds, &storage)
    .expect("a root unit");
    let metre_key = metre
        .key(&bounds, &storage)
        .expect("the unit has a structural key");
    let selection: NodeOwner = serde_json::from_value(owner).expect("an owner");
    let graph = admit_unit_graph(
        [(length, length_key)],
        [(metre, metre_key.clone())],
        &OwnerSelection::new([selection]),
        &bounds,
        &storage,
    )
    .expect("the unit graph admits");
    (
        filament_semantic_value::quantity::UnitTable::declared(&graph, &bounds, &storage)
            .expect("the unit table admits"),
        metre_key,
    )
}

/// `q(a: Length): Boolean { a * a == a * a }` over the source-owned `metre`,
/// beside `t`.
fn q_and_t_package() -> CheckedPackage {
    let (units, metre) = source_metre_units();
    q_and_t_package_over(units, metre)
}

/// The `q` and `t` fixture, with `Length` the quantity of `metre` in `units`.
pub(super) fn q_and_t_package_over(
    units: filament_semantic_value::quantity::UnitTable,
    metre: filament_exact::UnitId,
) -> CheckedPackage {
    let square = || Expression::binary(BinaryOperator::Multiply, name("a"), name("a"));
    let q = FunctionDeclaration::new(
        "q",
        vec![("a".to_owned(), TypeForm::name("Length", SPAN))],
        boolean(),
        None,
        Expression::binary(BinaryOperator::Equal, square(), square()),
    );
    let mut declarations = PackageDeclarations::new(
        source(),
        "pkg",
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    declarations.types = TypeEnvironment::default().with_units(units);
    declarations.aliases = vec![("Length".to_owned(), ValueType::Quantity(metre))];
    declarations.functions = vec![q, t()];
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("q checks"),
    )
}

/// A checked quantity package with an occurrence the region conversion
/// cannot place refuses with `EmitRefusal::UnlocatedOccurrence` and no bytes.
#[test]
fn a_package_with_an_unplaced_occurrence_refuses() {
    let package = q_and_t_package();
    assert!(emit_package(&package, whole_unit).is_ok());
    let refusal = emit_package(&package, |_| None).unwrap_err();
    assert!(
        matches!(refusal, EmitRefusal::UnlocatedOccurrence { .. }),
        "{refusal:?}"
    );
    assert_eq!(refusal.code(), Code::UnsupportedProjection);
}

/// FR-105-AC-6: the injectable failure point AC-6 needs, proven
/// generically over `emit_package`'s own node-emission loop -- the same loop
/// FR-105's `state`/`frame` node goes through once a clause names one. This
/// test's fixture holds three plain function nodes and no `state`/`frame`
/// node, so it proves the mechanism, not AC-6's own frame-node claim; the
/// frame-node case (a fault on the `frame` node of a ConfigVersion
/// state-clause package) is `fsl-replay-clause`'s
/// `a_fault_on_the_frame_node_refuses_the_whole_config_version_package`
/// (`fsl-replay-clause/src/spine/clause/tests.rs`), which reuses this same seam
/// through `fsl_package::emit_checked_with_fault`.
///
/// When the fault fires on a node partway through the graph-order node
/// list, the whole emission refuses and no later node is even attempted:
/// `collect` on a `Result` iterator (`emit_package_inner`'s `nodes` step)
/// stops at the first `Err`, so there is no `Emission` left half-built for a
/// caller to read a partial node list out of.
#[trace("TC-463", "FR-105-AC-6")]
#[test]
fn a_fault_injected_partway_through_node_emission_writes_nothing() {
    let package = package(vec![both(), nb(), h()]);
    let clean = emit(&package);
    let total = nodes(&wire(&clean)).len();
    assert!(
        total >= 3,
        "the fixture needs several nodes to prove a *partial* set is never \
         written, not just an empty one; got {total}"
    );

    // Fault the node in the middle of the canonical graph order (never the
    // first or the last): a node before it must never appear in a written
    // package, and a node after it must never even be attempted.
    let target = total / 2;
    let attempts = std::cell::Cell::new(0usize);
    let fault_reason = "fault injection (test): forced encoding failure";
    let refusal = crate::emit(
        &package,
        &crate::EmitRequest::new(crate::EmitLimits::fixture())
            .regions(&whole_unit)
            .fault(&|_id| {
                let seen = attempts.get();
                attempts.set(seen + 1);
                if seen == target {
                    Some(EmitRefusal::Encoding {
                        reason: fault_reason.to_owned(),
                    })
                } else {
                    None
                }
            }),
    )
    .expect_err("a mid-emission fault refuses the whole package");

    // The fault actually fired: this is its own refusal, not some earlier,
    // unrelated one the fixture happened to trip.
    assert!(
        matches!(&refusal, EmitRefusal::Encoding { reason } if reason == fault_reason),
        "{refusal:?}"
    );
    // Nothing past the faulted node was even considered.
    assert_eq!(
        attempts.get(),
        target + 1,
        "node emission must stop at the fault, not run past it"
    );
    // `EmitRefusal::Encoding` carries no package, and every path from here
    // to a built `Emission` (the lock, the identity preimage, the wire
    // bytes) runs only after all of `nodes` has already written -- a step
    // this fault never lets the function reach. There is no partial
    // `Emission` and no partial bytes for a caller to observe: the
    // all-or-nothing violation this AC guards against is unrepresentable by
    // this function's own return type, not merely untested.
}

/// FR-027-AC-5 (TC-435 step 1): the complete-V1 compile fixture, a record,
/// an Integer function and a function with parameters, goes S1 to S4 as
/// spine `compile` runs it, is written with nothing omitted and reads back
/// Verified, exporting all three declarations.
#[trace("TC-435", "FR-027-AC-5")]
#[test]
fn the_spine_compile_fixture_reads_back_verified_with_nothing_omitted() {
    let emission = emit_checked(&spine_compile_package()).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let exports = verified_exports(&emission);
    for name in ["Point", "seven", "px"] {
        assert!(
            exports.contains_key(name),
            "{name} is not exported: {exports:?}"
        );
    }
}

/// FR-093-AC-50, TC-1052: an explicit Text literal retains the value selected
/// by its expected type and the checked-package v2 reader admits the emitted
/// literal with that Text bounds type.
#[trace("FR-093-AC-50", "TC-1052")]
#[test]
fn explicit_text_literal_emits_and_reads_back_as_a_typed_text_value() {
    let (_, package) = package_from_text(
        "function retained using v(): Text[1, 1; nfc] pure { Text(\"e\\u0301\") }",
    );
    let emission = emit_checked(&package).expect("the package emits");
    let wire = wire(&emission);
    let literal = nodes(&wire)
        .iter()
        .find(|node| {
            node["node_tag"] == "value"
                && node["semantic_form"] == "literal"
                && node["body"]["value_kind"] == "text"
        })
        .expect("the explicit constructor emits a Text literal node");
    assert_eq!(literal["body"]["value"], "é");
    let type_id = literal["body"]["type"].clone();
    assert!(nodes(&wire).iter().any(|node| {
        node["node_id"] == type_id
            && node["node_tag"] == "bounded_domain"
            && node["semantic_form"] == "text_bounds"
    }));
    assert!(matches!(read_back(&emission), Read::Verified { .. }));
}

/// The FSpec checked-package v2 Text-literal vectors (FR-322-AC-304,
/// TX-01..TX-14), read from the specification checkout.
fn text_literal_vectors() -> Value {
    serde_json::from_slice(
        filament_specification::published_file(
            "proposals/checked-package-v2/text-literal-vectors.json",
        )
        .expect("pinned FSpec publishes Text-literal vectors"),
    )
    .expect("the vectors are JSON")
}

/// `Text[min, max; profile]` for one vector type.
fn vector_text_type(spec: &Value) -> String {
    format!(
        "Text[{}, {}; {}]",
        spec["min"],
        spec["max"],
        spec["text_profile"].as_str().unwrap()
    )
}

/// `value` as a source string body: every non-ASCII scalar as `\uXXXX`.
fn source_escaped(value: &str) -> String {
    value
        .chars()
        .map(|c| {
            if c.is_ascii() {
                c.to_string()
            } else {
                format!("\\u{:04x}", u32::from(c))
            }
        })
        .collect()
}

/// The source of a function returning `literal` at `text_type`.
fn text_function(text_type: &str, literal: &str) -> String {
    format!(
        "function f using v(): {text_type} pure {{ Text(\"{}\") }}",
        source_escaped(literal)
    )
}

/// The checked package for `declarations`, or the checker's refusals.
fn try_package_from_text(declarations: &str) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .map(CheckedPackage::link)
}

/// The number of cases in the FSpec text-literal vector file (TX-01..TX-14
/// and TX-13s).
const TEXT_VECTOR_CASES: usize = 15;

/// What emitting a vector's value as a source `Text(...)` literal yields.
enum Emitted {
    /// Admitted, retaining this sequence.
    Retained(String),
    /// Refused with `TextLiteralOutsideBounds`.
    Refused,
}

/// FR-056-AC-51/52, FR-093-AC-50, FSpec FR-322-AC-304 (TX-01..TX-14): every
/// vector's value, written as a source `Text(...)` literal, is normalized
/// under the vector's profile at the checker, refused with
/// `TextLiteralOutsideBounds` when its retained length leaves the bounds, and
/// otherwise emits and reads back Verified with the retained sequence. A
/// vector marked `normalized` is retained unchanged and decides as its
/// `expected` says; the three not-normalized ones carry the sequence the
/// profile must produce, written out here.
#[trace("FR-056-AC-51", "FR-056-AC-52", "FR-093-AC-50", "TC-1052")]
#[test]
fn every_text_literal_vector_emits_normalized_or_is_refused_at_the_call() {
    let vectors = text_literal_vectors();
    let cases = vectors["cases"].as_array().unwrap();
    assert_eq!(cases.len(), TEXT_VECTOR_CASES);
    for case in cases {
        let id = case["id"].as_str().unwrap();
        let spec = &vectors["types"][case["type"].as_str().unwrap()];
        let text_type = vector_text_type(spec);
        let value = case["value"].as_str().unwrap();
        let profile = spec["text_profile"].as_str().unwrap();
        let raw_length = if profile == "binary-utf8" {
            value.len()
        } else {
            value.chars().count()
        } as u64;
        let normalized = case["normalized"].as_bool().unwrap();
        if normalized {
            assert_eq!(raw_length, case["length"].as_u64().unwrap(), "{id}: length");
        }
        let expected = match (id, normalized) {
            ("TX-06", false) => Emitted::Retained("\u{e9}b".to_owned()),
            ("TX-07", false) => Emitted::Refused,
            ("TX-09", false) => Emitted::Retained("e\u{301}".to_owned()),
            (_, true) if case["expected"] == "admitted" => Emitted::Retained(value.to_owned()),
            (_, true) => Emitted::Refused,
            _ => panic!("{id}: a not-normalized vector with no written expectation"),
        };
        match (
            try_package_from_text(&text_function(&text_type, value)),
            expected,
        ) {
            (Err(refusals), Emitted::Refused) => {
                assert_eq!(refusals.len(), 1, "{id}: {refusals:?}");
                let fsl_semantics::check::CheckCause::TextLiteralOutsideBounds {
                    argument,
                    min,
                    max,
                    retained_length,
                    ..
                } = &*refusals[0].cause
                else {
                    panic!("{id}: {:?}", refusals[0].cause);
                };
                assert_eq!(argument, value, "{id}");
                assert_eq!(*min, spec["min"].as_u64().unwrap(), "{id}");
                assert_eq!(*max, spec["max"].as_u64().unwrap(), "{id}");
                assert!(!(*min..=*max).contains(retained_length), "{id}");
                if normalized {
                    assert_eq!(*retained_length, case["length"].as_u64().unwrap(), "{id}");
                }
            }
            (Ok(package), Emitted::Retained(retained)) => {
                let emission = emit_checked(&package).expect("the package emits");
                let wire = wire(&emission);
                let literal = nodes(&wire)
                    .iter()
                    .find(|node| {
                        node["semantic_form"] == "literal" && node["body"]["value_kind"] == "text"
                    })
                    .unwrap_or_else(|| panic!("{id}: no text literal node"));
                assert_eq!(literal["body"]["value"], retained.as_str(), "{id}");
                assert!(
                    matches!(read_back(&emission), Read::Verified { .. }),
                    "{id}: the strict reader did not verify"
                );
            }
            (Ok(_), Emitted::Refused) => panic!("{id}: an out-of-bounds value was admitted"),
            (Err(refusals), Emitted::Retained(_)) => {
                panic!("{id}: an in-bounds value was refused: {refusals:?}")
            }
        }
    }
}

/// FSpec FR-322-AC-304: the strict reader's verdict on each vector's literal
/// value placed in an emitted `Text[min, max; profile]` literal node, which
/// never normalizes it.
#[trace("FR-093-AC-50", "TC-1052")]
#[test]
fn the_strict_reader_decides_every_text_literal_vector_as_specified() {
    let vectors = text_literal_vectors();
    let cases = vectors["cases"].as_array().unwrap();
    assert_eq!(cases.len(), TEXT_VECTOR_CASES);
    for case in cases {
        let id = case["id"].as_str().unwrap();
        let spec = &vectors["types"][case["type"].as_str().unwrap()];
        let (_, package) = package_from_text(&text_function(&vector_text_type(spec), "ab"));
        let emission = emit_checked(&package).expect("the package emits");
        let mut tampered = wire(&emission);
        let nodes = tampered["semantic_graph"]["nodes"].as_array_mut().unwrap();
        let (index, node) = nodes
            .iter_mut()
            .enumerate()
            .find(|(_, node)| {
                node["semantic_form"] == "literal" && node["body"]["value_kind"] == "text"
            })
            .unwrap_or_else(|| panic!("{id}: no text literal node"));
        node["body"]["value"] = case["value"].clone();
        let outcome = read_v2(
            &jcs(&tampered),
            library(),
            V2ReadLimits::fixture(),
            &read_evidence(&emission),
        );
        match case["expected"].as_str().unwrap() {
            "admitted" => assert!(
                matches!(outcome, Read::Verified { .. }),
                "{id}: expected Verified, got {outcome:?}"
            ),
            _ => match outcome {
                Read::Refused(crate::read::V2ReadRefusal::Envelope { refusal, .. }) => {
                    assert_eq!(
                        serde_json::to_value(refusal.code).unwrap(),
                        case["code"],
                        "{id}"
                    );
                    assert_eq!(
                        serde_json::to_value(refusal.cause).unwrap(),
                        case["cause"],
                        "{id}"
                    );
                    let pointer = case["pointer"]
                        .as_str()
                        .unwrap()
                        .replace("{n}", &index.to_string());
                    let path = refusal.loci[0].path.as_ref().map(ToString::to_string);
                    assert_eq!(path.as_deref(), Some(pointer.as_str()), "{id}");
                }
                other => panic!("{id}: expected an ill_typed refusal, got {other:?}"),
            },
        }
    }
}

/// `tests/fixtures/spine-compile.native` through S1, S2, the assembler,
/// check and link, as spine `compile` runs it.
fn spine_compile_package() -> CheckedPackage {
    let (bounds, storage) = crate::emit::tests::execution();
    const FIXTURE: &[u8] = include_bytes!("../../../tests/fixtures/spine-compile.native");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine"),
        "program.native",
        FIXTURE,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the fixture");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .expect("the package checks");
    CheckedPackage::link(graph)
}

#[path = "../../../tests/support/spine_model.rs"]
mod spine_model;

/// The domain package document `spine-model.native`'s `model M` selects.
const SPINE_MODEL_DOCUMENT: &[u8] = spine_model::DOCUMENT;

/// `unit` run S1, S2, I1 (against `packages`) and the assembler, as spine
/// `compile` runs it.
fn assemble_with_models(
    unit: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Result<PackageDeclarations, String> {
    assemble_with_models_as(unit, packages, "test:spine-model")
}

/// Assemble the spine-model fixture with a caller-selected source identity.
fn assemble_with_models_as(
    unit: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    source_identity: &str,
) -> Result<PackageDeclarations, String> {
    assemble_with_models_in(unit, packages, source_identity, "pkg")
}

/// [`assemble_with_models_as`] under the package name `package_name`.
fn assemble_with_models_in(
    unit: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    source_identity: &str,
    package_name: &str,
) -> Result<PackageDeclarations, String> {
    let (bounds, storage) = crate::emit::tests::execution();
    // S1's size and work limits are raised to fit a unit past their defaults.
    let mut limits = fsl_cst::SyntaxLimits::default();
    limits.source_bytes = limits.source_bytes.max(unit.len());
    limits.tokens = limits.tokens.max(unit.len());
    limits.nodes = limits.nodes.max(unit.len().saturating_mul(16));
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", source_identity),
        "program.native",
        unit,
        limits,
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .map_err(|refusal| format!("intake: {refusal:?}"))?;
    let clause_context = fsl_cst::ParserContext::new();
    let models = models
        .with_parsed_type_invariants(|text| {
            fsl_forms::parse_clause_text(&clause_context, text, fsl_cst::SyntaxLimits::default())
        })
        .map_err(|failure| format!("type invariant: {failure:?}"))?;
    PackageDeclarations::assemble(
        raw,
        package_name.to_owned(),
        unit,
        models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .map_err(|refusal| format!("{refusal:?}"))
}

/// The spine-model fixture's inherited field access, which FSL's I2 read
/// admits (see [`inherited_field_access_is_accepted_by_the_i2_read`]).
const FIELD_ACCESS: &str = "function code using v(g: M::Gadget): Integer pure { deref(g).code }\n";

/// The spine-model fixture's equality over conforming references, which
/// FSL's I2 read admits (see
/// [`conforming_reference_equality_is_accepted_by_the_i2_read`]).
const CONFORMING_EQUALITY: &str =
    "function same using v(g: M::Gadget, w: M::Widget): Boolean pure { g = w }\n";

/// The spine-model fixture with `removed` taken out, each of which the
/// fixture holds.
fn spine_model_without(removed: &[&str]) -> String {
    removed.iter().fold(spine_model::unit(), |unit, line| {
        assert!(unit.contains(line), "the fixture holds {line:?}");
        unit.replace(line, "")
    })
}

/// `unit` through S1, S2, I1, the assembler, check, link and the v2
/// emitter against the spine-model document, with nothing omitted, and a
/// read of the bytes through FSL's I2 reader under the document's
/// identity as domain package evidence (or `evidence_identity`, when
/// given). Returns the emission, its wire and the read.
fn emit_model_unit(unit: &str, evidence_identity: Option<&str>) -> (Emission, Value, Read) {
    let packages = crate::emit::tests::model_input([SPINE_MODEL_DOCUMENT]).unwrap();
    let graph = assemble_with_models(unit.as_bytes(), &packages)
        .expect("the unit assembles")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the package checks");
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let mut evidence = CheckedPackageEvidence::new();
    for feature in wire["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    evidence
        .insert_domain_package_document(
            evidence_identity.map_or_else(|| package_identity(SPINE_MODEL_DOCUMENT), str::to_owned),
            SPINE_MODEL_DOCUMENT,
        )
        .expect("a fresh evidence key");
    let read = read_v2(
        emission.package().bytes(),
        library(),
        V2ReadLimits::fixture(),
        &evidence,
    );
    (emission, wire, read)
}

/// FR-027-AC-9, FR-056-AC-9 (TC-442 step 1): the spine-model fixture
/// without its field access (`FIELD_ACCESS`) and its conforming reference
/// equality (`CONFORMING_EQUALITY`) goes
/// S1, S2, I1, the assembler, check, link and the v2 emitter with nothing
/// omitted. The assembler declares `M::Gadget` and `M::Widget` in the
/// package's `TypeEnvironment`, `Gadget` conforming to `Widget` through its
/// declared supertype. The lock and the identity preimage select the domain
/// package by identity alone, with no version, while the emitted model nodes are keyed by the
/// content-only `ModelOwner`, which carries no version. FSL's I2 read, given the package
/// as domain package evidence, returns Verified exporting `keep` and `held`.
#[trace("TC-442", "FR-027-AC-9", "FR-056-AC-9", "FSpec-FR-322-AC-137")]
#[test]
fn a_model_bearing_unit_emits_its_model_selection_and_reads_back_verified() {
    let (bounds, storage) = crate::emit::tests::execution();
    let unit = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY]);
    let packages = crate::emit::tests::model_input([SPINE_MODEL_DOCUMENT]).unwrap();
    let declarations =
        assemble_with_models(unit.as_bytes(), &packages).expect("the unit assembles");
    assert_eq!(declarations.models.len(), 1);
    let views = fsl_semantics::model::intake::admit_unit(
        &unit_selections(&unit),
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the package admits");
    let object = |artifact: &str| {
        let key = filament_checked::key::DeclarationKey {
            package: "acme/orders".to_owned(),
            node: format!("ix://acme/orders/{artifact}"),
        };
        let id = views[0].view.type_identities()[&key].clone();
        let declared = declarations
            .types
            .object_type(id.clone())
            .unwrap_or_else(|| panic!("{artifact} is declared"));
        assert_eq!(declared.name(), format!("M::{artifact}"));
        id
    };
    let (gadget, widget) = (object("Gadget"), object("Widget"));
    assert!(declarations
        .types
        .conforms(&gadget, &widget, &bounds, &storage)
        .expect("conformance"));
    assert!(!declarations
        .types
        .conforms(&widget, &gadget, &bounds, &storage)
        .expect("conformance"));

    let (_emission, wire, read) = emit_model_unit(&unit, None);
    assert!(wire["lock"].get("model_selections").is_none());
    assert!(wire["lock"].get("model_selections").is_none());
    assert!(
        nodes(&wire).iter().any(|node| node["node_tag"] == "model"),
        "a model node is emitted"
    );
    // FR-094-AC-1 (FSpec FR-322-AC-28): each emitted model node is keyed by
    // the content-only `ModelOwner`, `{kind, identity, node}` with no
    // version, the key IR's reader recomputes from the lock selection.
    let model_key = |artifact: &str| {
        crate::emit::tests::node_key(
            "acme/orders",
            vec![
                PathSegment::Text("model".to_owned()),
                PathSegment::Text("object_type".to_owned()),
                PathSegment::Text(format!("ix://acme/orders/{artifact}")),
            ],
            0,
        )
    };
    let emitted: BTreeSet<NodeKey> = nodes(&wire)
        .iter()
        .filter(|node| node["node_tag"] == "model" && node["semantic_form"] != "model_root")
        .map(|node| {
            fsl_foundation::node_wire::node_key_from_json(&node["node_id"], &bounds, &storage)
                .expect("a structural model key")
        })
        .collect();
    assert_eq!(
        emitted,
        BTreeSet::from([model_key("Gadget"), model_key("Rock"), model_key("Widget")])
    );
    // FSL FR-094 "Model declaration nodes": every ordinary object of the selected
    // document is rooted, including the unused `Rock`.
    // FSpec FR-322-AC-132/134/136: exactly one self-typed `model_root` for
    // the selected identity. FR-322-AC-137 requires it and its generated
    // source-map entry to be last.
    let graph = nodes(&wire);
    assert_eq!(
        graph
            .iter()
            .filter(|node| node["semantic_form"] == "model_root")
            .count(),
        1
    );
    let root = graph.last().expect("a graph");
    assert_eq!(root["semantic_form"], "model_root");
    assert_eq!(root["semantic_type"], root["node_id"]);
    assert_eq!(
        root["owner"],
        json!({"kind": "model_root", "identity": "acme/orders"})
    );
    assert_eq!(root["dependencies"], json!([]));
    assert_eq!(
        root["occurrences"],
        json!([{"role": "generated", "ordinal": 0}])
    );
    let last_entry = wire["source_map"].as_array().unwrap().last().unwrap();
    assert_eq!(last_entry["node_id"], root["node_id"]);
    assert_eq!(last_entry["role"], "generated");
    assert_eq!(last_entry["ordinal"], 0);
    match read {
        Read::Verified { package, .. } => {
            let exports: BTreeSet<String> =
                package.exports().map(|(name, _)| name.to_owned()).collect();
            for name in ["keep", "held"] {
                assert!(exports.contains(name), "{name}: {exports:?}");
            }
        }
        other => panic!("expected Verified, got {other:?}"),
    }
    // Adverse: evidence naming another document refuses the read.
    let (.., other) = emit_model_unit(&unit, Some("acme/other"));
    assert!(matches!(other, Read::Refused(_)));
}

/// FR-027-AC-9, FR-056-AC-9 (TC-442 step 1): the whole spine-model fixture,
/// `deref(g).code` included, assembles, checks and emits with nothing
/// omitted, and FSL's I2 read, given the domain package document as
/// evidence, resolves the field member through the lock-selected domain
/// package (FR-322 "Model-owned members", IR-285) and returns Verified
/// exporting `code`.
#[trace("TC-442", "FR-027-AC-9", "FR-056-AC-9")]
#[test]
fn inherited_field_access_is_accepted_by_the_i2_read() {
    let unit = spine_model_without(&[CONFORMING_EQUALITY]);
    let (_emission, .., read) = emit_model_unit(&unit, None);
    match read {
        Read::Verified { package, .. } => {
            let exports: BTreeSet<String> =
                package.exports().map(|(name, _)| name.to_owned()).collect();
            assert!(exports.contains("code"), "{exports:?}");
        }
        other => panic!("expected Verified, got {other:?}"),
    }
}

/// A `deref` whose reference is a call back into the function, so the `deref`
/// application is itself a recursion-group member.
const RECURSIVE_DEREF: &str = "function walk using v(g: M::Gadget, n: Int[0, 9]): M::Gadget pure \
    decreases(n) { if n > 0 then (if deref(walk(g, n - 1)).code > 0 then g \
    else walk(g, n - 1)) else g }\n";

/// FSpec FR-322-AC-274: a recursion-group member is keyed under its group's
/// declaration path. A `deref` in a group still gets its body-location row, and
/// both FSL's I2 read and the strict reader admit the package.
#[trace("FSpec-FR-146-AC-1", "FSpec-FR-322-AC-274")]
#[test]
fn a_recursion_group_deref_keeps_its_body_location_row() {
    let unit = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY]) + RECURSIVE_DEREF;
    let (emission, wire, read) = emit_model_unit(&unit, None);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let derefs: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["body"]["operator"] == "deref")
        .collect();
    let [deref] = derefs.as_slice() else {
        panic!("one deref application: {derefs:?}");
    };
    assert!(
        deref.get("recursion_group").is_some(),
        "the deref is a group member: {deref}"
    );
    assert_eq!(deref["node_id"]["path"], json!(["walk"]));

    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(
            package_identity(SPINE_MODEL_DOCUMENT),
            SPINE_MODEL_DOCUMENT,
        )
        .expect("a fresh evidence key");
    let admitted = match filament_contract_model::read_checked_package(
        emission.package().bytes(),
        V2ReadLimits::fixture().for_ir(),
        &evidence,
    ) {
        filament_contract_model::CheckedPackageDispatchResult::AdmittedV2(package) => package,
        other => panic!("the strict reader admits the package: {other:?}"),
    };
    let rows = &admitted
        .checked_term_data()
        .expect("the function has body-location rows")
        .body_locations;
    assert!(
        rows.iter()
            .any(|row| serde_json::to_value(&row.application).unwrap() == deref["node_id"]),
        "no body-location row for {}",
        deref["body"]
    );
}

/// FR-027-AC-9, FR-056-AC-9 (TC-442 step 1): `g = w` over a `Gadget` and the
/// `Widget` it conforms to checks (FSpec FR-153-AC-6, TC-198 L08: two
/// conforming references compare by identity) and emits as
/// `filament.op.reference.eq`. IR-285's QVC checked-operation catalog
/// (STD-101/102) admits conforming operands for that operation, so FSL's I2
/// package read returns Verified exporting `same`; its admitted-equality
/// accessor names the missing declaration-backed Plan witness.
#[trace("TC-442", "FR-027-AC-9", "FR-056-AC-9")]
#[test]
fn conforming_reference_equality_is_accepted_by_the_i2_read() {
    let unit = spine_model_without(&[FIELD_ACCESS]);
    let (emission, .., read) = emit_model_unit(&unit, None);
    assert!(
        wire(&emission)["checked_term_data"]["equality_decisions"]
            .as_array()
            .is_some_and(|rows| !rows.is_empty()),
        "the producer must retain the checked equality row"
    );
    assert_equality_reader_outcomes(&emission, read);
}

/// Reference comparisons use the retained equality authority and refuse a
/// missing witness before producing a reader projection.
#[trace("TC-1331", "FR-531-AC-16", "FR-940-AC-6")]
#[test]
fn reference_equalities_require_the_admitted_witness_for_projection() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_semantic_value::declaration::EqualityOperator;

    for (comparison, expected) in [
        ("=", EqualityOperator::Equal),
        ("!=", EqualityOperator::NotEqual),
    ] {
        let unit = spine_model_without(&[FIELD_ACCESS, CONFORMING_EQUALITY])
            + &format!(
                "function same using v(a: M::Widget, b: M::Widget): Boolean pure {{ a {comparison} b }}\n"
            );
        let (emission, _, read) = emit_model_unit(&unit, None);
        let Read::Verified { admitted, .. } = read else {
            panic!("the emitted reference comparison is admitted");
        };
        let identities =
            crate::emit::identity_rows::identity_rows(&emission, &admitted, &bounds, &storage)
                .expect("the original identity rows");
        let equality =
            crate::emit::equality_reader::equality_witness(&emission, &admitted, &bounds, &storage)
                .expect("the retained producer equality witness");
        let bytes = equality
            .to_bytes(&admitted, &bounds, &storage)
            .expect("the equality handoff");
        let equality = crate::ReadEqualityRows::read(&bytes, &admitted, &bounds, &storage)
            .expect("the admitted equality handoff rows");
        let bare = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &bounds,
                &storage,
            )
            .expect("the supplied native authorities admit");
        let projection = bare
            .project_function("same", &bounds, &storage)
            .expect("the admitted reference equality projects")
            .expect("the named comparison function");
        assert!(matches!(projection.kind(projection.root()),
            Some(filament_checked::NodeKind::Equality(operator, _, _, _)) if *operator == expected));
        let missing = crate::BarePackage::new(&admitted)
            .with_supply(
                crate::BareSupply {
                    identities: &identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .expect("missing equality authority is deferred until its read");
        assert!(matches!(
            missing.project_function("same", &bounds, &storage),
            Err(crate::BareSelectionFailure::Equality(
                crate::equality_file::EqualityWitnessRefusal::Missing
            ))
        ));
    }
}

/// FR-056-AC-9 (TC-442 step 3): `M::Nope` names no object type of the
/// admitted domain package and refuses at the assembler, at the name's
/// span, as `missing_declaration`; the same unit given no domain package
/// refuses at I1, at its `model` declaration, as `missing_import`.
#[trace("TC-442", "FR-056-AC-9")]
#[test]
fn an_unknown_model_type_refuses_at_the_assembler_and_a_missing_package_at_intake() {
    let (bounds, storage) = crate::emit::tests::execution();
    let fixture = spine_model::unit();
    let unknown = fixture.replace("w: Reference<M::Widget>", "w: Reference<M::Nope>");
    let packages = crate::emit::tests::model_input([SPINE_MODEL_DOCUMENT]).unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        unknown.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let models = fsl_semantics::model::intake::admit_unit(
        &unit.selections().models,
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .unwrap();
    let refusal = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        unit,
        models,
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect_err("M::Nope refuses");
    let [error] = refusal.errors() else {
        panic!("one error: {refusal:?}");
    };
    assert_eq!(
        error.cause,
        fsl_semantics::check::AssemblyCause::UnresolvedTypeName {
            name: "M::Nope".to_owned()
        }
    );
    assert_eq!(error.cause.code(), fsl_foundation::Code::MissingDeclaration);
    assert_eq!(&unknown[error.span.start..error.span.end], "M::Nope");

    let missing = fsl_semantics::model::intake::admit_unit(
        &unit_selections(&fixture),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect_err("no domain package is supplied");
    assert_eq!(missing.cause.code(), fsl_foundation::Code::MissingImport);
    assert!(fixture[missing.span.start..missing.span.end].starts_with("model M = "));
}

/// `unit`'s S2 selections.
fn unit_selections(unit: &str) -> Vec<fsl_foundation::selection::ModelSelection> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    fsl_forms::build_unit(&parsed)
        .unwrap()
        .selections()
        .models
        .clone()
}

/// FR-056-AC-9 (TC-442 step 3): the assembler given no admitted model for
/// the unit's `model M` refuses `UnadmittedModel` at the declaration, as
/// `missing_import`.
#[trace("TC-442", "FR-056-AC-9")]
#[test]
fn a_model_declaration_with_no_admitted_package_refuses_at_the_assembler() {
    let (bounds, storage) = crate::emit::tests::execution();
    let fixture = spine_model::unit();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:spine-model"),
        "program.native",
        fixture.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let unit = fsl_forms::build_unit(&parsed).unwrap();
    let refusal = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect_err("no package is admitted for M");
    let first = &refusal.errors()[0];
    assert_eq!(
        first.cause,
        fsl_semantics::check::AssemblyCause::UnadmittedModel {
            alias: "M".to_owned()
        }
    );
    assert_eq!(first.cause.code(), fsl_foundation::Code::MissingImport);
    assert!(fixture[first.span.start..first.span.end].starts_with("model M = "));
}

/// FR-056-AC-9 (TC-442 step 3): a refusal after admission and a
/// normalization ceiling each stop I1 at the `model` declaration: a
/// supertype cycle (`Widget` and `Gadget` generalizing each other) is
/// refused by normalization as
/// `invalid_model_binding`/`specialization-cycle`, and a
/// `declaration_records` ceiling of one is a limit, `stage_limit_exceeded`.
#[trace("TC-442", "FR-056-AC-9")]
#[test]
fn normalization_refusals_and_limits_stop_intake_at_the_declaration() {
    let (bounds, storage) = crate::emit::tests::execution();
    let fixture = spine_model::unit();
    let selections = unit_selections(&fixture);
    let limited = fsl_semantics::model::intake::admit_unit(
        &selections,
        &crate::emit::tests::model_input([SPINE_MODEL_DOCUMENT]).unwrap(),
        fsl_semantics::model::accounting::ModelNormalizationLimits {
            declaration_records: 1,
            ..Default::default()
        },
        &bounds,
        &storage,
    )
    .expect_err("four records exceed a ceiling of one");
    assert!(
        matches!(
            limited.cause,
            fsl_semantics::model::intake::UnitIntakeCause::Limit(_)
        ),
        "{limited:?}"
    );
    // The ceiling is `ModelNormalizationLimitsV1`, the caller's budget
    // (ADR-014 section 1, FR-255 Behavior 1).
    assert_eq!(
        limited.cause.code(),
        fsl_foundation::Code::StageLimitExceeded
    );
    assert_eq!(limited.cause.cause(), Some("node-count-exceeded"));
    assert!(fixture[limited.span.start..limited.span.end].starts_with("model M = "));

    let mut cyclic: Value = serde_json::from_slice(SPINE_MODEL_DOCUMENT).unwrap();
    for node in cyclic["types"].as_array_mut().unwrap() {
        if node["identity"] == "ix://acme/orders/Widget" {
            node["supertypes"] = json!(["ix://acme/orders/Gadget"]);
        }
    }
    let mut packages = fsl_semantics::model::intake::ModelPackageInput::new();
    packages
        .insert(
            "acme/orders".to_owned(),
            fsl_semantics::model::intake::ModelPackageDocument::from_value(cyclic),
            u64::try_from(SPINE_MODEL_DOCUMENT.len()).unwrap(),
        )
        .unwrap();
    let text = spine_model::unit();
    let refused = fsl_semantics::model::intake::admit_unit(
        &unit_selections(&text),
        &packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &bounds,
        &storage,
    )
    .expect_err("a supertype cycle does not normalize");
    let fsl_semantics::model::intake::UnitIntakeCause::Refused(refusals) = &refused.cause else {
        panic!("expected a refusal, got {refused:?}");
    };
    assert_eq!(refusals[0].code, fsl_foundation::Code::InvalidModelBinding);
    assert_eq!(refusals[0].cause.as_str(), "specialization-cycle");
    assert!(text[refused.span.start..refused.span.end].starts_with("model M = "));
}

/// A checked graph of `t` read from [`TEXT`], so `emit_checked` places its
/// occurrences when E4 binds the named dependency.
fn dependency(name: &str) -> CheckedPackage {
    CheckedPackage::link(graph_of_named(name, vec![t_read_from_text()]))
}

fn root_graph() -> fsl_semantics::check::SourceCheckedGraph {
    graph_of(vec![f()])
}

fn lib(identity: &str) -> LibraryName {
    LibraryName::new(identity).expect("a non-empty library identity")
}

fn import(identity: &str, package: CheckedPackage) -> crate::Import {
    crate::Import {
        identity: lib(identity),
        package: Arc::new(package),
    }
}

/// `mid`-style package: `t` read from [`TEXT`], linked with `imports`.
fn linked(name: &str, imports: Vec<crate::Import>) -> CheckedPackage {
    crate::link_with(
        graph_of_named(name, vec![t_read_from_text()]),
        imports,
        crate::EmitLimits::fixture(),
    )
    .expect("the intermediate package links")
}

/// Each package materializes its entire transitive selection/emission maps,
/// so linking n packages retains O(n^2) map entries. This 256-link control
/// exercises public construction and fresh emission, not a 100,000-link
/// claim about that closure representation.
#[trace("FR-640-AC-17", "FR-264-AC-7")]
#[test]
fn fresh_dependency_chain_emission_reuses_every_publicly_linked_snapshot() {
    const LINKS: usize = 256;
    let graphs: Vec<_> = (0..=LINKS)
        .map(|level| graph_of_named(&format!("test/chain-{level}"), vec![t_read_from_text()]))
        .collect();
    crate::term_scan::deep::on_small_stack(move || {
        let mut graphs = graphs.into_iter();
        let mut package = CheckedPackage::link(graphs.next().expect("the leaf graph"));
        for (level, graph) in graphs.enumerate() {
            assert!(crate::remembered_emission(&package).is_none());
            let identity = lib(&format!("test/chain-{level}"));
            let dependency = Arc::new(package);
            package = crate::link_with(
                graph,
                vec![crate::Import {
                    identity: identity.clone(),
                    package: Arc::clone(&dependency),
                }],
                ceiling(),
            )
            .expect("the fresh dependency emits during linking");
            let linked = crate::dependency_emission(&package, &identity).expect("link snapshot");
            let remembered = crate::remembered_emission(&dependency).expect("link emitted it");
            assert_eq!(linked.package().bytes(), remembered.package().bytes());
            assert_eq!(package.dependency_selections().len(), level + 1);
        }
        assert!(crate::remembered_emission(&package).is_none());
        let fresh = crate::emit(&package, &crate::EmitRequest::new(ceiling()))
            .expect("the fresh root emits");
        let repeated = crate::emit(
            &package,
            &crate::EmitRequest {
                cancel: Some(&Cancel::new()),
                ..crate::EmitRequest::new(ceiling())
            },
        )
        .expect("uncached emission keeps the same linked snapshots");
        assert_eq!(fresh.package().bytes(), repeated.package().bytes());
        assert_eq!(package.dependency_selections().len(), LINKS);
        assert!(matches!(
            crate::emit(
                &package,
                &crate::EmitRequest::new(crate::EmitLimits::new(0))
            ),
            Err(EmitRefusal::OutputLimit(_))
        ));
        drop(package);
    });
}

/// FSL's I2 read of `package`, a package with a dependency closure, admits
/// it: `read_import_view` supplies IR's reader each directly selected package
/// after recursively admitting its own dependencies (FSpec FR-322-AC-36).
fn read_linked(package: &CheckedPackage) {
    let emission = emit(package);
    let mut evidence = read_evidence(&emission);
    crate::supply_closure(
        package,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        crate::V2ReadLimits::fixture(),
        ceiling(),
        &mut evidence,
        &filament_exact::Cancel::new(),
    )
    .expect("each dependency reads back");
    let outcome = read_with(&emission, &evidence);
    assert!(matches!(outcome, Read::Verified { .. }), "{outcome:?}");
}

/// The closure of `package` as `(identity, path)`.
fn closure(package: &CheckedPackage) -> Vec<(LibraryName, Vec<LibraryName>)> {
    package
        .dependency_selections()
        .iter()
        .map(|(identity, resolved)| (identity.clone(), resolved.path(identity)))
        .collect()
}

fn path(identities: &[&str]) -> Vec<LibraryName> {
    identities.iter().map(|identity| lib(identity)).collect()
}

/// Direct imports enter the lock; the recursive
/// closure remains available for linking and replay.
#[trace("FSpec-FR-307-AC-7", "FSpec-TC-227")]
#[trace("FR-093-AC-16", "TC-416")]
#[test]
fn the_lock_records_direct_imports_and_derives_the_closure() {
    let unlinked = emit(&CheckedPackage::link(root_graph()));
    let linked_root = crate::link_with(
        root_graph(),
        vec![
            import("test/units", dependency("test/units")),
            import("test/geometry", dependency("test/geometry")),
        ],
        crate::EmitLimits::fixture(),
    )
    .expect("two named imports link");
    assert_eq!(
        linked_root.dependencies().keys().collect::<Vec<_>>(),
        [&lib("test/geometry"), &lib("test/units")]
    );
    let emission = emit(&linked_root);
    read_linked(&linked_root);
    let written = wire(&emission);
    let entry = |identity: &str| json!({"identity": identity});
    let expected = json!([entry("test/geometry"), entry("test/units")]);
    assert_eq!(written["lock"]["dependency_selections"], expected);
    assert_ne!(emission.package().bytes(), unlinked.package().bytes());

    // A chain four packages deep: root -> b -> c -> units.
    let c = linked(
        "test/c",
        vec![import("test/units", dependency("test/units"))],
    );
    assert_eq!(
        wire(&emit(&c))["lock"]["dependency_selections"][0]["identity"],
        "test/units"
    );
    let b = linked("test/b", vec![import("test/c", c)]);
    assert_eq!(
        wire(&emit(&b))["lock"]["dependency_selections"][0]["identity"],
        "test/c"
    );
    assert_eq!(
        wire(&emit(&b))["lock"]["dependency_selections"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    let root = crate::link_with(
        root_graph(),
        vec![import("test/b", b)],
        crate::EmitLimits::fixture(),
    )
    .expect("the root links through b and c");
    assert_eq!(
        closure(&root),
        [
            (lib("test/b"), path(&["test/b"])),
            (lib("test/c"), path(&["test/b", "test/c"])),
            (lib("test/units"), path(&["test/b", "test/c", "test/units"])),
        ]
    );
    let emission = emit(&root);
    // Check the producer's canonical direct-only form separately from the
    // reader, which cannot distinguish direct from over-listed entries.
    let written = wire(&emission);
    assert_eq!(
        written["lock"]["dependency_selections"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    assert_eq!(
        written["lock"]["dependency_selections"][0]["identity"],
        "test/b"
    );
    assert!(written["lock"]["dependency_selections"]
        .as_array()
        .unwrap()
        .iter()
        .all(
            |selection| selection["identity"] != "test/c" && selection["identity"] != "test/units"
        ));
}

#[trace("FSpec-FR-307-AC-7", "FSpec-TC-227")]
#[test]
fn direct_only_chain_reads_with_recursively_admitted_dependencies() {
    let c = linked(
        "test/c",
        vec![import("test/units", dependency("test/units"))],
    );
    let b = linked("test/b", vec![import("test/c", c)]);
    let root = crate::link_with(
        root_graph(),
        vec![import("test/b", b)],
        crate::EmitLimits::fixture(),
    )
    .expect("A links through B and C");
    read_linked(&root);
}

/// FR-307's diamond rule admits two separately allocated packages with
/// identical canonical bytes under the same library name. The first path
/// remains the selected path.
#[test]
fn a_diamond_selecting_one_package_unifies() {
    let first = Arc::new(dependency("test/units"));
    let second = Arc::new(dependency("test/units"));
    assert!(!Arc::ptr_eq(&first, &second));
    let first_bytes = emit_checked(&first)
        .expect("first emits")
        .package()
        .bytes()
        .to_vec();
    let second_bytes = emit_checked(&second)
        .expect("second emits")
        .package()
        .bytes()
        .to_vec();
    assert_eq!(
        first_bytes, second_bytes,
        "both selections have equal content"
    );
    let mid = crate::link_with(
        graph_of_named("test/mid", vec![t_read_from_text()]),
        vec![crate::Import {
            identity: lib("test/units"),
            package: second,
        }],
        crate::EmitLimits::fixture(),
    )
    .expect("the intermediate package links");
    let root = crate::link_with(
        root_graph(),
        vec![
            crate::Import {
                identity: lib("test/units"),
                package: Arc::clone(&first),
            },
            import("test/mid", mid),
        ],
        crate::EmitLimits::fixture(),
    )
    .expect("equal canonical package bytes unify across distinct allocations");
    let units = &root.dependency_selections()[&lib("test/units")];
    assert_eq!(units.path(&lib("test/units")), path(&["test/units"]));
    assert!(Arc::ptr_eq(
        &root.dependencies()[&lib("test/units")],
        &first
    ));
    read_linked(&root);
}

/// Linking an import under another library's name refuses before admission.
#[trace("FR-093-AC-16", "TC-416")]
#[test]
fn e4_refuses_an_import_whose_manifest_names_another_library() {
    let wrong = dependency("test/actual");
    let refusal = crate::link_with(
        root_graph(),
        vec![import("test/expected", wrong)],
        crate::EmitLimits::fixture(),
    )
    .expect_err("an import must match its emitted manifest name");
    let crate::LinkRefusal::IdentityMismatch { expected, actual } = refusal else {
        panic!("expected IdentityMismatch, got {refusal:?}");
    };
    assert_eq!(expected, lib("test/expected"));
    assert_eq!(actual.as_ref(), "test/actual");
}

#[trace("FSpec-FR-307-AC-7", "FSpec-TC-227")]
#[test]
fn a_direct_import_reached_transitively_first_stays_in_the_lock() {
    let mid = linked(
        "test/mid",
        vec![import("test/units", dependency("test/units"))],
    );
    let root = crate::link_with(
        root_graph(),
        vec![
            import("test/mid", mid),
            import("test/units", dependency("test/units")),
        ],
        crate::EmitLimits::fixture(),
    )
    .expect("equal direct and transitive paths unify");
    assert_eq!(
        root.dependency_selections()[&lib("test/units")].path(&lib("test/units")),
        path(&["test/mid", "test/units"])
    );
    let written = wire(&emit(&root));
    let identities = written["lock"]["dependency_selections"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["identity"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(identities, ["test/mid", "test/units"]);
}

/// FR-322 orders `dependency_selections` by UTF-8 bytes. `test/\u{FF61}`
/// (UTF-8 `EF BD A1`) is written before `test/\u{1F600}` (UTF-8 `F0 …`),
/// the reverse of their UTF-16 order (`FF61` after the surrogate `D83D`),
/// and IR's reader admits that order.
#[trace("FR-093-AC-16", "TC-416")]
#[test]
fn dependency_selections_are_written_in_utf8_byte_order() {
    let root = crate::link_with(
        root_graph(),
        vec![
            import("test/\u{1F600}", dependency("test/\u{1F600}")),
            import("test/\u{FF61}", dependency("test/\u{FF61}")),
        ],
        crate::EmitLimits::fixture(),
    )
    .expect("two identities link");
    let emission = emit(&root);
    read_linked(&root);
    let identities: Vec<String> = wire(&emission)["lock"]["dependency_selections"]
        .as_array()
        .unwrap()
        .iter()
        .map(|entry| entry["identity"].as_str().unwrap().to_owned())
        .collect();
    assert_eq!(identities, ["test/\u{FF61}", "test/\u{1F600}"]);
}

/// ADR-011 §4 dependency binding at E4: FR-307's diamond rule refuses two
/// selections of one identity with different canonical content as
/// `invalid_package`/`conflicting-definition` listing both dependency
/// paths. A dependency that does not emit refuses too. None yields a
/// package.
#[trace("FSpec-FR-307-AC-2", "FSpec-TC-227")]
#[test]
fn e4_refuses_a_conflicting_diamond() {
    let direct = dependency("test/units");
    let direct_bytes = emit_checked(&direct)
        .expect("direct dependency emits")
        .package()
        .bytes()
        .to_vec();

    // Mid's units is the direct package; mid2's units has an additional import.
    let another = linked("test/units", vec![import("test/x", dependency("test/x"))]);
    let another_bytes = emit_checked(&another)
        .expect("other dependency emits")
        .package()
        .bytes()
        .to_vec();
    assert_ne!(
        another_bytes, direct_bytes,
        "the two selections differ in content"
    );
    let mid = linked("test/mid", vec![import("test/units", direct)]);
    let mid2 = linked("test/mid2", vec![import("test/units", another)]);
    assert_eq!(
        wire(&emit(&mid))["lock"]["dependency_selections"][0]["identity"],
        "test/units"
    );
    assert_eq!(
        wire(&emit(&mid2))["lock"]["dependency_selections"][0]["identity"],
        "test/units"
    );
    let split = crate::link_with(
        root_graph(),
        vec![import("test/mid", mid), import("test/mid2", mid2)],
        crate::EmitLimits::fixture(),
    )
    .expect_err("one identity at two different packages does not unify");
    let crate::LinkRefusal::ConflictingDefinition {
        identity,
        selections,
    } = &split
    else {
        panic!("expected ConflictingDefinition, got {split:?}");
    };
    assert_eq!(*identity, lib("test/units"));
    assert_eq!(
        selections[0].path(identity),
        path(&["test/mid", "test/units"])
    );
    assert_eq!(
        selections[1].path(identity),
        path(&["test/mid2", "test/units"])
    );

    // A dependency whose occurrences have no source region does not emit.
    let unplaced = crate::link_with(
        root_graph(),
        vec![crate::Import {
            identity: lib("test/units"),
            package: Arc::new(package(vec![t()])),
        }],
        crate::EmitLimits::fixture(),
    )
    .expect_err("an unplaceable dependency does not emit");
    assert!(
        matches!(
            &unplaced,
            crate::LinkRefusal::DependencyEmission {
                refusal: Some(refusal),
                ..
            } if matches!(**refusal, EmitRefusal::UnlocatedOccurrence { .. })
        ),
        "{unplaced:?}"
    );
    assert_eq!(unplaced.code(), Code::UnsupportedProjection);
}

// ---------------------------------------------------------------------
// FR-114: a protocol `attempt`'s own `operation_anchor`/`frame`
// nodes, all the way through emission. emit.rs needs no new code for
// this node shape, but that was confirmed only in the absence of
// real FR-114 nodes; this exercises it with a real attempt and a real
// `post` clause naming the same operation, so their frame occurrences and
// `operation-contract` requirement record are expected to be shared
// exactly once (FR-114-AC-1).
// ---------------------------------------------------------------------

/// `Config::ConfigVersion`, with a `versionNumber` field and an
/// `attemptUpdate` operation whose effect frame modifies it: a real,
/// non-trivial frame for a real attempt to bind against. With `with_sub`,
/// the package also declares `Sub`, specializing `ConfigVersion` and
/// inheriting `attemptUpdate` (FR-114-AC-4).
fn config_version_model(with_sub: bool) -> fsl_semantics::model::intake::SelectedModel {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_checked::key::DeclarationKey;
    use filament_checked::model::domain_package::DomainPackageRef;
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::domain_package::{
        DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, NativeValueType,
        ObjectTypeRecord, OperationMemberRecord, ValueTypeRef,
    };
    use fsl_semantics::model::normalize::{normalize, NormalizeOutcome};

    let key = |name: &str| DeclarationKey {
        package: "example/config-version".to_owned(),
        node: format!("ix://example/config-version/{name}"),
    };
    let mut records = vec![
        DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("ConfigVersion"),
            interface_features: None,
            abstract_type: false,
            supertypes: Vec::new(),
        }),
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: key("ConfigVersion/versionNumber"),
            owner: key("ConfigVersion"),
            value_type: ValueTypeRef::Native(NativeValueType::Integer),
            multiplicity: Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }),
        DomainPackageRecord::OperationMember(OperationMemberRecord {
            key: key("ConfigVersion/attemptUpdate"),
            owner: key("ConfigVersion"),
            parameters: Vec::new(),
            result: None,
            effect: OperationEffect {
                modifies: vec![key("ConfigVersion/versionNumber")],
                creates: Vec::new(),
                deletes: Vec::new(),
                ..Default::default()
            },
            requires: Vec::new(),
            ensures: Vec::new(),
            has_body: false,
            redefines: None,
        }),
    ];
    if with_sub {
        records.push(DomainPackageRecord::ObjectType(ObjectTypeRecord {
            key: key("Sub"),
            interface_features: None,
            abstract_type: false,
            supertypes: vec![key("ConfigVersion")],
        }));
    }
    let package = DomainPackage::new(
        DomainPackageRef {
            identity: "example/config-version".to_owned(),
        },
        records,
    );
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &bounds,
        &storage,
    ) else {
        panic!("the ConfigVersion fixture normalizes");
    };
    fsl_semantics::model::intake::SelectedModel {
        alias: "Config".to_owned(),
        span: SPAN,
        view,
        operation_clauses: Vec::new(),
        type_invariants: Vec::new(),
    }
}

/// A unit declaring [`config_version_model`]'s `Config` alias, then
/// `declarations`, then a protocol whose `run sequence` holds one `attempt
/// Update by R on {operation} contracts [{contracts}]`, every body the bare
/// literal `true` (the protocol content the checker covers in full).
fn attempt_frame_unit(declarations: &str, operation: &str, contracts: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model Config = \"example/config-version\";\n\
         {declarations}\n\
         protocol Flow using p over (input: Config::ConfigVersion) on origin {{\n\
         role R on Config::ConfigVersion;\n\
         run sequence Main {{\n\
         attempt Update by R on {operation} contracts [{contracts}] \
         as (tried: Boolean) {{ true }};\n\
         }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    )
}

/// The `post` clause FR-114-AC-1's unit names in its attempt's `contracts`.
const VERSION_UNCHANGED: &str =
    "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate { true }";

/// S1, S2 and the assembler over `unit` against [`config_version_model`],
/// then `check`, or its refusals.
fn check_attempt_unit(
    unit: &str,
    with_sub: bool,
) -> Result<fsl_semantics::check::SourceCheckedGraph, Vec<fsl_semantics::check::SemanticCheckRefusal>>
{
    let (bounds, storage) = crate::emit::tests::execution();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-309"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        vec![config_version_model(with_sub)],
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
}

/// The attempt's contract clauses, anchor node and frame node.
struct AttemptNodes {
    contracts: Vec<filament_exact::NodeKey>,
    anchor: filament_exact::NodeKey,
    frame: filament_exact::NodeKey,
}

/// What FR-114's emission assertions read from one attempt unit: the
/// checked attempt, each state clause's identity, the number of
/// requirement records keyed at the attempt's frame node, and the wire.
struct AttemptEmission {
    attempt: AttemptNodes,
    clauses: Vec<filament_exact::NodeKey>,
    frame_records: usize,
    wire: Value,
}

/// [`check_attempt_unit`], then `CheckedPackage::link` and `emit_checked`
/// with nothing omitted.
fn emit_attempt_unit(unit: &str, with_sub: bool) -> AttemptEmission {
    let graph = check_attempt_unit(unit, with_sub)
        .unwrap_or_else(|refusals| panic!("{unit}: the package checks: {refusals:?}"));
    let [protocol] = graph.checked().protocols() else {
        panic!("one protocol: {:?}", graph.checked().protocols());
    };
    let [attempt] = protocol.attempts() else {
        panic!("one attempt: {:?}", protocol.attempts());
    };
    let attempt = AttemptNodes {
        contracts: attempt.contracts().to_vec(),
        anchor: attempt.anchor().clone(),
        frame: attempt.frame().clone(),
    };
    let clauses = graph
        .checked()
        .state_clauses()
        .iter()
        .map(|clause| clause.identity().clone())
        .collect();
    let frame = attempt.frame.clone();
    let frame_records = graph
        .requirements()
        .keys()
        .filter(|key| key.node() == &frame)
        .count();
    let emission = emit_checked(&CheckedPackage::link(graph)).expect("the package emits");
    assert_eq!(emission.omitted(), []);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-309"),
        "program.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the original attempt passed S1");
    let formatted = fsl_cst::format::format_with_limit(&parsed, usize::MAX)
        .expect("the admitted attempt formats");
    let reparsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("agent-ix", "test:qsl-309"),
        "program.native",
        formatted.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the formatted attempt parses");
    assert_eq!(
        fsl_cst::format::format_with_limit(&reparsed, usize::MAX).unwrap(),
        formatted,
        "attempt second-pass bytes"
    );
    let formatted_graph = check_attempt_unit(&formatted, with_sub)
        .unwrap_or_else(|refusals| panic!("formatted attempt refuses: {refusals:?}"));
    let formatted_emission = emit_checked(&CheckedPackage::link(formatted_graph))
        .expect("the formatted attempt emits through public S4");
    assert_eq!(
        formatted_emission.omitted(),
        [],
        "formatted attempt S4 omissions"
    );
    let ids = |emission: &Emission| {
        wire(emission)["semantic_graph"]["nodes"]
            .as_array()
            .expect("emitted graph nodes")
            .iter()
            .map(|node| node["node_id"].clone())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        ids(&formatted_emission),
        ids(&emission),
        "formatting changed the attempt's structural node identities"
    );
    AttemptEmission {
        attempt,
        clauses,
        frame_records,
        wire: wire(&emission),
    }
}

/// The one wire node of `semantic_form`, expecting exactly one.
fn only_node<'w>(wire: &'w Value, semantic_form: &str) -> &'w Value {
    let matching: Vec<&Value> = nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == semantic_form)
        .collect();
    let [node] = matching[..] else {
        panic!("one {semantic_form} node: {:#?}", nodes(wire));
    };
    node
}

/// `key`'s wire node id in `wire`, each operand an index segment.
fn node_id_of(wire: &Value, key: &filament_exact::NodeKey) -> Value {
    let (bounds, storage) = crate::emit::tests::execution();
    WireGraph::of_package_value(wire, &bounds, &storage)
        .unwrap()
        .wire_value(key)
        .expect("an admitted node key")
}

/// TC-513 step 1/FR-114-AC-1: the checked attempt holds the identities of
/// `attemptUpdate`'s anchor node, its frame node and `VersionUnchanged`'s
/// clause node; the compiled package holds exactly one anchor node and one
/// frame node for `attemptUpdate` -- the very nodes the attempt names, the
/// frame's `modifies` exactly `versionNumber` -- and exactly one
/// `operation-contract` record for the frame. The "emit.rs needs no
/// new code" claim, exercised against real nodes rather than their absence.
#[trace("TC-513", "FR-114-AC-1", "FR-003-AC-9")]
#[test]
fn an_attempt_and_its_clause_share_one_frame_node_through_emission() {
    let emitted = emit_attempt_unit(
        &attempt_frame_unit(
            VERSION_UNCHANGED,
            "Config::ConfigVersion::attemptUpdate",
            "VersionUnchanged",
        ),
        false,
    );
    assert_eq!(emitted.attempt.contracts, emitted.clauses);
    assert_eq!(emitted.clauses.len(), 1);
    let anchor = only_node(&emitted.wire, "operation_anchor");
    let frame = only_node(&emitted.wire, "frame");
    assert_eq!(
        anchor["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.anchor)
    );
    assert_eq!(
        frame["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.frame)
    );
    assert_frame_modifies_version_number(frame);
    assert_eq!(emitted.frame_records, 1);
}

/// The frame body's `modifies` is exactly the `versionNumber` field, and it
/// creates and deletes nothing.
fn assert_frame_modifies_version_number(frame: &Value) {
    let modifies: Vec<&Value> = frame["body"]["modifies"]
        .as_array()
        .expect("a frame body lists `modifies`")
        .iter()
        .map(|entry| &entry["name"])
        .collect();
    assert_eq!(modifies, [&json!("versionNumber")], "{frame:#}");
    assert_eq!(frame["body"]["creates"], json!([]), "{frame:#}");
    assert_eq!(frame["body"]["deletes"], json!([]), "{frame:#}");
}

/// TC-513 step 2/FR-114-AC-2 (SR-770 FND-002, SR-771 FND-002): with no
/// clause naming `attemptUpdate` -- only the attempt, `contracts []` --
/// the package still checks, emits with nothing omitted, and holds exactly
/// one anchor node, one frame node and one frame record for it. The
/// attempt's own occurrences are the only ones placing these nodes, so this
/// fails if an attempt's generated occurrences have no enclosing region.
#[trace("TC-513", "FR-114-AC-2", "FR-003-AC-9")]
#[test]
fn an_operation_named_only_by_an_attempt_emits_its_anchor_frame_and_record() {
    let emitted = emit_attempt_unit(
        &attempt_frame_unit("", "Config::ConfigVersion::attemptUpdate", ""),
        false,
    );
    assert!(emitted.attempt.contracts.is_empty());
    assert!(emitted.clauses.is_empty());
    let anchor = only_node(&emitted.wire, "operation_anchor");
    let frame = only_node(&emitted.wire, "frame");
    assert_eq!(
        anchor["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.anchor)
    );
    assert_eq!(
        frame["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.frame)
    );
    assert_frame_modifies_version_number(frame);
    assert_eq!(emitted.frame_records, 1);
}

/// TC-513 step 4/FR-114-AC-4 (SR-771 FND-004): over a package where `Sub`
/// specializes `ConfigVersion`, an attempt on `Config::Sub::attemptUpdate`
/// and a `post` on `Config::ConfigVersion::attemptUpdate` share one anchor
/// node and one frame node, whose context is `ConfigVersion`'s own object
/// node -- the same one the unit without `Sub` binds.
#[trace("TC-513", "FR-114-AC-4", "FR-003-AC-9")]
#[test]
fn an_inherited_operation_binds_its_declaring_types_anchor_and_frame() {
    let emitted = emit_attempt_unit(
        &attempt_frame_unit(VERSION_UNCHANGED, "Config::Sub::attemptUpdate", ""),
        true,
    );
    let anchor = only_node(&emitted.wire, "operation_anchor");
    let frame = only_node(&emitted.wire, "frame");
    assert_eq!(
        anchor["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.anchor)
    );
    assert_eq!(
        frame["node_id"],
        node_id_of(&emitted.wire, &emitted.attempt.frame)
    );
    // The context both nodes name is `ConfigVersion`'s own object node:
    // the node the same unit binds over the package without `Sub`, where no
    // other object type exists for it to be.
    let context = &frame["semantic_type"];
    assert_eq!(anchor["body"]["members"][0]["value"]["target"], *context);
    let without_sub = emit_attempt_unit(
        &attempt_frame_unit(
            VERSION_UNCHANGED,
            "Config::ConfigVersion::attemptUpdate",
            "",
        ),
        false,
    );
    let config_version = &only_node(&without_sub.wire, "frame")["semantic_type"];
    assert_eq!(context, config_version);
    assert_eq!(
        only_node(&without_sub.wire, "object_type")["node_id"],
        *context
    );
}

/// SR-770 FND-001 (the reviewer's own probe): a unit with a function and a
/// protocol whose content is garbage -- undeclared types (`Nope::Input`,
/// `Nope::Actor`, `Undeclared`), a `send` via an undeclared channel and
/// ill-typed bodies (`1 + true`) -- refuses at check, at the undeclared
/// names, rather than checking and emitting a package the protocol is
/// silently missing from.
#[trace("TC-513")]
#[test]
fn a_protocol_with_unchecked_garbage_content_refuses_at_check() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model Config = \"example/config-version\";\n\
        function f using v (): Boolean pure { true }\n\
        protocol Flow using p over (input: Nope::Input) on origin {\n\
        role R on Nope::Actor;\n\
        run sequence Main {\n\
        send S via Nope as (x: Undeclared) { 1 + true };\n\
        }\n\
        finish End as (outcome: Boolean) { 1 + true };\n\
        }";
    let refusals = check_attempt_unit(unit, false)
        .map(|_| ())
        .expect_err("a protocol with unchecked content must not check");
    assert!(!refusals.is_empty());
    assert!(
        refusals
            .iter()
            .all(|refusal| refusal.cause.code().as_str() == "missing_declaration"),
        "{refusals:?}"
    );
}

/// SR-770 FND-001/SR-771 FND-005 (probe C): the same garbage beside a
/// valid, resolving attempt still refuses at check. Each part is refused on
/// its own: an ill-typed body by the clause checker, and an undeclared role
/// or binder type as a missing name. SR-773 FND-002 adds the rest of
/// the content `protocol_clause::content` checks rather than refuses (a
/// `using` naming no profile, a `by` naming no role, two roles of one name)
/// and a `relationship` naming an object type, which refuses as a wrong
/// export (FR-218 "Relationships").
#[trace("TC-513")]
#[test]
fn a_valid_attempt_does_not_let_garbage_content_through() {
    let valid = attempt_frame_unit("", "Config::ConfigVersion::attemptUpdate", "");
    for (from, to, code) in [
        ("{ true };\n}", "{ 1 + true };\n}", "ill_typed"),
        (
            "role R on Config::ConfigVersion;",
            "role R on Nope::Actor;",
            "missing_declaration",
        ),
        (
            "(tried: Boolean)",
            "(tried: Undeclared)",
            "missing_declaration",
        ),
        (
            "over (input: Config::ConfigVersion)",
            "over (input: Nope::Input)",
            "missing_declaration",
        ),
        (
            "protocol Flow using p",
            "protocol Flow using Config",
            "missing_declaration",
        ),
        (
            "attempt Update by R",
            "attempt Update by Q",
            "missing_declaration",
        ),
        (
            "role R on Config::ConfigVersion;",
            "role R on Config::ConfigVersion;\nrole R on Config::ConfigVersion;",
            "ambiguous_declaration",
        ),
        (
            "role R on Config::ConfigVersion;",
            "role R on Config::ConfigVersion;\nrelationship rel = Config::ConfigVersion;",
            "invalid_model_binding",
        ),
    ] {
        let unit = valid.replacen(from, to, 1);
        assert_ne!(unit, valid, "{from}");
        let refusals = check_attempt_unit(&unit, false)
            .map(|_| ())
            .expect_err("garbage content beside a valid attempt must not check");
        assert!(
            refusals
                .iter()
                .all(|refusal| refusal.cause.code().as_str() == code),
            "{unit}: {refusals:?}"
        );
    }
}

/// "Behavior" (SR-770 FND-004): the operation's anchor node gets
/// one `anchor` occurrence per clause or attempt naming it, ordinals in
/// source order -- whichever is written first, the protocol's attempt or
/// the `post` clause, gets ordinal 0.
#[trace("TC-513", "FR-003-AC-9")]
#[test]
fn anchor_occurrence_ordinals_follow_source_order() {
    let protocol = attempt_frame_unit(
        "",
        "Config::ConfigVersion::attemptUpdate",
        "VersionUnchanged",
    );
    let protocol_first = format!("{protocol}\n{VERSION_UNCHANGED}");
    let clause_first = attempt_frame_unit(
        VERSION_UNCHANGED,
        "Config::ConfigVersion::attemptUpdate",
        "VersionUnchanged",
    );
    // Each unit's second declaration: the first anchor occurrence lies
    // before it, the second one inside it.
    for (unit, second) in [
        (&protocol_first, "post VersionUnchanged"),
        (&clause_first, "protocol Flow"),
    ] {
        let emitted = emit_attempt_unit(unit, false);
        let anchor = &only_node(&emitted.wire, "operation_anchor")["node_id"];
        let mut entries: Vec<(u64, usize)> = emitted.wire["source_map"]
            .as_array()
            .expect("the source map is a list")
            .iter()
            .filter(|entry| entry["node_id"] == *anchor && entry["role"] == "anchor")
            .map(|entry| {
                let start = entry["regions"][0]["start"]
                    .as_u64()
                    .expect("a region start");
                (
                    entry["ordinal"].as_u64().expect("an ordinal"),
                    usize::try_from(start).expect("a region start fits usize"),
                )
            })
            .collect();
        entries.sort_unstable();
        let starts: Vec<usize> = entries.iter().map(|(_, start)| *start).collect();
        assert_eq!(entries.len(), 2, "{unit}: {entries:?}");
        assert!(
            starts.windows(2).all(|pair| pair[0] < pair[1]),
            "{unit}: {entries:?}"
        );
        let boundary = unit.find(second).expect("the unit holds both declarations");
        assert!(
            starts[0] < boundary && boundary <= starts[1],
            "{unit}: {entries:?}"
        );
    }
}

/// `declarations` after the complete-V1 profile header, run S1, S2, the
/// assembler, check and link as spine `compile` runs them, and emitted.
fn emit_from_text(declarations: &str) -> (String, Emission) {
    let (text, package) = package_from_text(declarations);
    let emission = emit_checked(&package).expect("the package emits");
    (text, emission)
}

/// `declarations` after the complete-V1 profile header, run S1, S2, the
/// assembler, check and link as spine `compile` runs them: the unit's text
/// and the linked package.
pub(crate) fn package_from_text(declarations: &str) -> (String, CheckedPackage) {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let graph = PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_semantics::check::test_support::ZeroRewardEvaluator,
    )
    .expect("the package checks");
    (text, CheckedPackage::link(graph))
}

/// [`package_from_text`] through the explicit original source-use owner: the
/// package emits through its original operation (FSpec FR-322-AC-666).
pub(crate) fn package_from_text_prepared(declarations: &str) -> (String, CheckedPackage) {
    let (bounds, storage) = crate::emit::tests::execution();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {declarations}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), []);
    let raw = parsed.source().reference().clone();
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        raw,
        "pkg".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
        &bounds,
        &storage,
    )
    .expect("the unit assembles");
    let (graph, owner) = check_prepared(declarations, CheckMode::Linked, CheckingLimits::default())
        .expect("the package checks");
    (
        text,
        crate::link_prepared(graph, owner).expect("the original source owner links"),
    )
}

#[trace("TC-416", "FR-093-AC-9")]
#[test]
fn function_parameter_occurrences_cover_each_own_declaration_and_each_read() {
    let (text, package) = package_from_text(
        "function both using v(a: Boolean, b: Boolean): Boolean pure { a and b }\n\
         function other using v(a: Boolean, b: Boolean): Boolean pure { not a and b }\n",
    );
    let emission = emit_checked(&package).expect("source parameters have real regions");
    let wire = wire(&emission);
    let parameters: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "parameter")
        .map(|node| &node["node_id"])
        .collect();
    assert_eq!(
        parameters.len(),
        2,
        "equal parameter content shares a key across functions"
    );
    let mut slices = Vec::new();
    let mut ranges = Vec::new();
    for entry in wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| parameters.contains(&&entry["node_id"]))
    {
        assert_eq!(entry["role"], "expression");
        let regions = entry["regions"].as_array().unwrap();
        assert_eq!(regions.len(), 1);
        let region = &regions[0];
        assert_eq!(
            region["source"],
            serde_json::to_value(source_artifact(package.checker_record().source())).unwrap()
        );
        let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
        let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
        slices.push(&text[start..end]);
        ranges.push((start, end));
    }
    slices.sort();
    assert_eq!(
        slices,
        [
            "a",
            "a",
            "a: Boolean",
            "a: Boolean",
            "b",
            "b",
            "b: Boolean",
            "b: Boolean"
        ]
    );
    let mut expected_ranges = Vec::new();
    for declaration in ["a: Boolean", "b: Boolean"] {
        expected_ranges.extend(
            text.match_indices(declaration)
                .map(|(start, matched)| (start, start + matched.len())),
        );
    }
    for (body, offsets) in [("{ a and b }", [2, 8]), ("{ not a and b }", [6, 12])] {
        let start = text.find(body).unwrap();
        expected_ranges.extend(offsets.map(|offset| (start + offset, start + offset + 1)));
    }
    ranges.sort();
    expected_ranges.sort();
    assert_eq!(ranges, expected_ranges);
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
}

/// The source text each `generated` source-map entry of `node` covers.
fn generated_texts<'t>(wire: &Value, text: &'t str, node: &Value) -> Vec<&'t str> {
    wire["source_map"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry["node_id"] == *node && entry["role"] == "generated")
        .flat_map(|entry| entry["regions"].as_array().unwrap())
        .map(|region| {
            let start = usize::try_from(region["start"].as_u64().unwrap()).unwrap();
            let end = usize::try_from(region["end"].as_u64().unwrap()).unwrap();
            &text[start..end]
        })
        .collect()
}

/// QSL-349: `declarations` emits with nothing omitted, and each enum
/// member node, which no literal names, carries one `generated` occurrence
/// whose region is `placed`.
fn members_are_placed_at(declarations: &str, placed: &str) -> Emission {
    let (text, emission) = emit_from_text(declarations);
    assert_eq!(emission.omitted(), []);
    let wire = wire(&emission);
    let members: Vec<&Value> = nodes(&wire)
        .iter()
        .filter(|node| node["semantic_form"] == "enum_value")
        .collect();
    assert_eq!(members.len(), 2, "{members:?}");
    for member in members {
        assert_eq!(
            member["occurrences"],
            json!([{"role": "generated", "ordinal": 0}])
        );
        assert_eq!(
            generated_texts(&wire, &text, &member["node_id"]),
            [placed],
            "{member}"
        );
    }
    emission
}

/// An ordered enum named only by two parameter types, compared with `<`.
const ORDERED_COMPARISON: &str = "ordered enum Status { READY, DONE }\n\
    function before using v(a: Status, b: Status): Boolean pure { a < b }\n";

/// QSL-349: an ordered enum named only by two parameter types, compared
/// with `<`, places each member's `generated` occurrence at the body of the
/// function that reaches the enum, though no member literal is written.
/// The read back is
/// [`an_ordered_comparison_of_enum_parameters_reads_back_verified`].
#[trace("FR-093-AC-18", "TC-416")]
#[test]
fn enum_members_no_literal_names_are_placed_under_an_ordered_comparison() {
    members_are_placed_at(ORDERED_COMPARISON, "a < b");
}

/// FR-093-AC-18: the package of
/// [`enum_members_no_literal_names_are_placed_under_an_ordered_comparison`]
/// reads back Verified.
#[trace("FR-093-AC-18", "TC-416")]
#[test]
fn an_ordered_comparison_of_enum_parameters_reads_back_verified() {
    let emission = members_are_placed_at(ORDERED_COMPARISON, "a < b");
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
}

/// QSL-349: the same enum compared with `=` places each member the same
/// way. IR admits the carrier, while the admitted-equality accessor reports
/// its missing enum-member witness until FSL's per-fact rows are consumed.
#[trace("FR-093-AC-18", "TC-416")]
#[test]
fn enum_members_no_literal_names_are_placed_under_an_equality() {
    let emission = members_are_placed_at(
        "ordered enum Status { READY, DONE }\n\
         function same using v(a: Status, b: Status): Boolean pure { a = b }\n",
        "a = b",
    );
    let wire = wire(&emission);
    assert!(
        wire["checked_term_data"]["equality_decisions"]
            .as_array()
            .is_some_and(|rows| !rows.is_empty()),
        "the producer must retain the checked equality row"
    );
    assert_equality_reader_outcomes(&emission, read_back(&emission));
}

/// QSL-349: an enum and a record no function names place each member, and
/// the record's field type node, at the declared name, and each package
/// reads back Verified.
#[trace("FR-093-AC-18", "TC-416")]
#[test]
fn types_no_function_names_are_placed_at_their_declared_names() {
    let emission = members_are_placed_at(
        "ordered enum Status { READY, DONE }\n\
         function t using v(): Boolean pure { true }\n",
        "Status",
    );
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let (text, emission) = emit_from_text(
        "record P { x: Int[0, 9]; }\n\
         function t using v(): Boolean pure { true }\n",
    );
    assert_eq!(emission.omitted(), []);
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let wire = wire(&emission);
    let field_type = nodes(&wire)
        .iter()
        .find(|node| node["semantic_form"] == "integer_range")
        .expect("x's Int[0, 9] node");
    assert_eq!(generated_texts(&wire, &text, &field_type["node_id"]), ["P"]);
}

/// QSL-349: two records no function names, `Q` declared before `P`, share
/// the `Int[0, 9]` node; it is placed at the least declared name, `P`, by
/// byte order and not by source order.
#[trace("FR-093-AC-18", "TC-416")]
#[test]
fn a_node_two_unnamed_types_share_is_placed_at_the_least_name() {
    let (text, emission) = emit_from_text(
        "record Q { y: Int[0, 9]; }\n\
         record P { x: Int[0, 9]; }\n\
         function t using v(): Boolean pure { true }\n",
    );
    assert_eq!(emission.omitted(), []);
    let read = read_back(&emission);
    assert!(matches!(read, Read::Verified { .. }), "{read:?}");
    let wire = wire(&emission);
    let shared = only_node(&wire, "integer_range");
    assert_eq!(generated_texts(&wire, &text, &shared["node_id"]), ["P"]);
}

/// QSL-349: a node a state clause reaches keeps its clause placement when
/// a declared type no function names also reaches it, though a type name
/// sorts before a state clause. `VersionUnchanged`'s body `1 < 2` and
/// `record R { x: Int[0, 9]; }` both reach the `Integer` scalar node.
#[trace("FR-093-AC-18", "TC-416", "FR-003-AC-9")]
#[test]
fn a_node_a_state_clause_places_does_not_move_to_a_type_name() {
    const CLAUSE: &str =
        "post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate { 1 < 2 }";
    let unit = attempt_frame_unit(
        &format!("record R {{ x: Int[0, 9]; }}\n{CLAUSE}"),
        "Config::ConfigVersion::attemptUpdate",
        "VersionUnchanged",
    );
    let emitted = emit_attempt_unit(&unit, false);
    let integer = only_node(&emitted.wire, "integer");
    assert_eq!(
        integer["occurrences"],
        json!([{"role": "generated", "ordinal": 0}])
    );
    assert_eq!(
        generated_texts(&emitted.wire, &unit, &integer["node_id"]),
        ["1 < 2"]
    );
}

/// ADR-013 O-02: the emission a package remembers is the emitter's own, and a
/// repeat emit and a `link_with` reuse it rather than emitting again.
#[test]
fn a_package_remembers_its_emission_and_link_with_reuses_it() {
    let shared = Arc::new(dependency("test/units"));
    assert!(crate::remembered_emission(&shared).is_none());
    let first = emit_checked(&shared).expect("the dependency emits");
    let remembered = crate::remembered_emission(&shared).expect("the emit remembers its emission");
    assert_eq!(remembered.package(), first.package());
    let again = emit_checked(&shared).expect("a repeat emit");
    assert_eq!(again.package(), first.package());
    let linked = crate::link_with(
        root_graph(),
        vec![crate::Import {
            identity: lib("test/units"),
            package: Arc::clone(&shared),
        }],
        crate::EmitLimits::fixture(),
    )
    .expect("the root links");
    assert!(Arc::ptr_eq(
        &linked.dependencies()[&lib("test/units")],
        &shared
    ));

    let unemitted = Arc::new(dependency("test/units"));
    crate::link_with(
        root_graph(),
        vec![crate::Import {
            identity: lib("test/units"),
            package: Arc::clone(&unemitted),
        }],
        crate::EmitLimits::fixture(),
    )
    .expect("the root links");
    assert!(crate::remembered_emission(&unemitted).is_some());
}

/// QSL-1448: an unselected dimension package is refused rather than minted
/// as a Local id (FR-322-AC-299).
#[ix_trace_rs::trace("QSL-1448", "FSpec-FR-322-AC-299")]
#[test]
fn dimension_equivalence_refuses_a_foreign_package_operand_and_keeps_local_ones() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_exact::{Integer, Rational};
    use fsl_semantics::value::nominal_payload::{DimensionEquivalencePayload, NominalPayload};

    let key = |package: &str, name: &str| {
        crate::emit::tests::node_key(package, vec![PathSegment::Text(name.to_owned())], 0)
    };
    let scale =
        || Rational::from_parts(&Integer::one(), &Integer::one(), &bounds, &storage).expect("one");
    let equivalence = key("pkg", "equivalence");
    let ids = StructuralIds::default();

    let foreign = NominalPayload::DimensionEquivalence(DimensionEquivalencePayload::new(
        [key("pkg", "Time"), key("other", "Time")],
        scale(),
    ));
    match nominal_term(
        &ids,
        &equivalence,
        &foreign,
        &BTreeSet::new(),
        &bounds,
        &storage,
    ) {
        Err(EmitRefusal::ForeignDimensionOperand { node, operand }) => {
            assert_eq!(node.package.as_ref(), "pkg");
            assert_eq!(operand.package.as_ref(), "other");
        }
        other => panic!("a foreign dimension operand must refuse, got {other:?}"),
    }

    let local = NominalPayload::DimensionEquivalence(DimensionEquivalencePayload::new(
        [key("pkg", "Length"), key("pkg", "Time")],
        scale(),
    ));
    assert!(
        nominal_term(
            &ids,
            &equivalence,
            &local,
            &BTreeSet::new(),
            &bounds,
            &storage
        )
        .is_ok(),
        "same-package operands stay Local"
    );
}

/// FR-094-AC-13: selected foreign dimension operands retain the selected
/// package identity and declared node, while local dimensions remain Local.
#[trace("FR-094-AC-13")]
#[test]
fn dimension_equivalence_emits_a_package_operand_for_a_selected_model() {
    let (bounds, storage) = crate::emit::tests::execution();
    use filament_exact::{Integer, Rational};
    use fsl_semantics::value::nominal_payload::{DimensionEquivalencePayload, NominalPayload};

    let key = |package: &str, name: &str| {
        crate::emit::tests::node_key(package, vec![PathSegment::Text(name.to_owned())], 0)
    };
    let local = key("acme/rpc", "Time");
    let foreign = key("acme/flow", "Time");
    let equivalence = key("acme/rpc", "equivalence");
    let payload = NominalPayload::DimensionEquivalence(DimensionEquivalencePayload::new(
        [local.clone(), foreign.clone()],
        Rational::from_parts(&Integer::one(), &Integer::one(), &bounds, &storage).expect("one"),
    ));
    let selected = BTreeSet::from(["acme/rpc", "acme/flow"]);
    let term = nominal_term(
        &StructuralIds::default(),
        &equivalence,
        &payload,
        &selected,
        &bounds,
        &storage,
    )
    .expect("both operands belong to selected models");
    let CheckedTerm::NominalBody(body) = term else {
        panic!("the equivalence has its typed nominal body");
    };
    let (operands, scale) = body
        .dimension_equivalence_details()
        .expect("the IR nominal body exposes equivalence operands");
    assert_eq!(operands[0], CheckedDimensionOperand::Local(node_id(&local)));
    assert_eq!(
        operands[1],
        CheckedDimensionOperand::Package(CheckedPackageNodeRef {
            package: "acme/flow".into(),
            node: CheckedDeclaredNodeId::try_new(node_id(&foreign))
                .expect("the foreign dimension uses a declared node path"),
        })
    );
    assert_eq!(scale.numerator.as_ref(), "1");
    assert_eq!(scale.denominator.as_ref(), "1");
}

/// FR-094-AC-13: source declarations derive the cross-package scale through
/// the selected root units, emit one canonical package-referenced node, and
/// survive reversal of the declaration's source order and the checked read.
fn flow_millisecond_dimension_equivalence_fixture(include_negative_controls: bool) {
    const RPC: &str = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"acme/rpc\";\n\
        dimension Time;\n\
        unit s: Time = rational(1, 1);\n\
        object Rpc identity (id) { id: Int[0, 1]; }\n";
    const FLOW: &str = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"acme/flow\";\n\
        dimension Time;\n\
        unit s: Time = rational(1, 1);\n\
        object Flow identity (id) { id: Int[0, 1]; }\n";
    const CLOCK: &str = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"acme/clock\";\n\
        dimension Time;\n\
        unit ms: Time = rational(1, 1);\n\
        object ClockRecord identity (id) { id: Int[0, 1]; }\n";
    let mut models =
        crate::emit::tests::model_input([RPC.as_bytes(), FLOW.as_bytes(), CLOCK.as_bytes()])
            .expect("the rpc, flow, and clock model units compile");
    let mut flow = models
        .get("acme/flow")
        .expect("the compiled flow model is present")
        .tree()
        .clone();
    let flow_units = flow["units"]
        .as_array_mut()
        .expect("the flow's declared units");
    let mut flow_ms = flow_units[0].clone();
    flow_ms["identity"] = json!("ix://acme/flow/unit/ms");
    flow_ms["name"] = json!("ms");
    flow_ms["origin"]["source"]["startLine"] = json!(5);
    flow_units.push(flow_ms);
    let flow_ms = flow["units"]
        .as_array_mut()
        .expect("the flow's declared units")
        .iter_mut()
        .find(|unit| unit["name"] == "ms")
        .expect("the fixture's equivalent ms unit");
    flow_ms["target"] = json!("ix://acme/flow/unit/s");
    flow_ms["scale"] = json!("1/1000");
    assert_eq!(flow_ms["target"], "ix://acme/flow/unit/s");
    assert_eq!(flow_ms["scale"], "1/1000");
    let mut updated_models = fsl_semantics::model::intake::ModelPackageInput::new();
    for (identity, document) in models.iter() {
        let tree = if identity == "acme/flow" {
            flow.clone()
        } else {
            document.tree().clone()
        };
        updated_models
            .insert(
                identity.clone(),
                fsl_semantics::model::intake::ModelPackageDocument::from_value(tree),
                models
                    .source_bytes(identity)
                    .expect("source size is retained"),
            )
            .expect("model identities remain unique");
    }
    models = updated_models;
    let read_equivalence = |declaration: &str| {
        let source_time = if declaration.contains("~ Time by") {
            "dimension Time;\n\
             unit s: Time = rational(1, 1);\n"
        } else {
            ""
        };
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             model R = \"acme/rpc\";\n\
             model F = \"acme/flow\";\n\
             model G = \"acme/clock\";\n\
             {source_time}\
             {declaration}\n"
        );
        let graph = assemble_with_models(source.as_bytes(), &models)
            .expect("the selected dimensions and units assemble")
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_semantics::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the cross-package equivalence checks");
        let emission =
            emit_checked(&CheckedPackage::link(graph)).expect("the selected package operands emit");
        let raw_wire = raw_wire(&emission);
        let wire = wire(&emission);
        let mut evidence = CheckedPackageEvidence::new();
        for feature in wire["lock"]["required_features"]
            .as_array()
            .expect("the lock lists required features")
        {
            evidence.support_feature(feature.as_str().expect("a feature identity"));
        }
        for identity in ["acme/rpc", "acme/flow", "acme/clock"] {
            evidence
                .insert_domain_package_document(
                    identity.to_owned(),
                    models.get(identity).expect("model exists").to_json_bytes(),
                )
                .expect("each selected model document is fresh evidence");
        }
        let result = read_v2(
            emission.package().bytes(),
            library(),
            V2ReadLimits::fixture(),
            &evidence,
        );
        let admitted = match result {
            Read::Verified { admitted, .. } => admitted,
            other => panic!(
                "the emitted selected-model equivalence admits through IR: {other:?}; nodes={}",
                wire["semantic_graph"]["nodes"]
            ),
        };
        assert_eq!(
            admitted.selected_model_packages().collect::<Vec<_>>(),
            ["acme/clock", "acme/flow", "acme/rpc"]
        );
        let nodes = admitted
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| {
                admitted.node_kind(&node.node_id)
                    == Some(CheckedNodeKind::ScalarType(
                        ScalarTypeForm::DimensionEquivalence,
                    ))
            })
            .cloned()
            .collect::<Vec<_>>();
        (wire, nodes, raw_wire)
    };

    let only_equivalence = |nodes: &[filament_contract_model::CheckedSemanticNodeV2]| {
        assert_eq!(nodes.len(), 1);
        let node = &nodes[0];
        assert_eq!(node.semantic_type, node.node_id);
        assert!(node.declaration.is_none());
        assert_eq!(node.occurrences.len(), 1);
        assert_eq!(
            node.occurrences[0].role,
            filament_contract_model::CheckedOccurrenceRole::Anchor
        );
        assert_eq!(node.occurrences[0].ordinal, 0);
        let CheckedTerm::NominalBody(body) = &node.body else {
            panic!("the admitted equivalence has its nominal body");
        };
        let (operands, scale) = body
            .dimension_equivalence_details()
            .expect("the IR reader admits a typed dimension equivalence");
        assert_eq!(operands.len(), 2);
        assert!(matches!(operands[0], CheckedDimensionOperand::Package(_)));
        assert!(matches!(operands[1], CheckedDimensionOperand::Package(_)));
        let package_ids = operands
            .iter()
            .map(|operand| match operand {
                CheckedDimensionOperand::Package(reference) => {
                    reference.package.as_ref().to_owned()
                }
                CheckedDimensionOperand::Local(_) => panic!("model dimensions stay package refs"),
            })
            .collect::<Vec<_>>();
        let package_refs = operands
            .iter()
            .map(|operand| match operand {
                CheckedDimensionOperand::Package(reference) => json!({
                    "package": reference.package.as_ref(),
                    "node": reference.node.node_id(),
                }),
                CheckedDimensionOperand::Local(_) => panic!("model dimensions stay package refs"),
            })
            .collect::<Vec<_>>();
        let operand_ids = operands
            .iter()
            .map(|operand| match operand {
                CheckedDimensionOperand::Local(id) => id.clone(),
                CheckedDimensionOperand::Package(reference) => reference.node.node_id().clone(),
            })
            .collect::<Vec<_>>();
        assert!(operand_ids[0] < operand_ids[1]);
        let local_ids = operands
            .iter()
            .filter_map(|operand| match operand {
                CheckedDimensionOperand::Local(id) => Some(id.clone()),
                CheckedDimensionOperand::Package(_) => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(node.dependencies, local_ids);
        (
            node.node_id.clone(),
            package_ids,
            package_refs,
            (scale.numerator.to_string(), scale.denominator.to_string()),
        )
    };

    let (forward_wire, forward_nodes, forward_raw_wire) =
        read_equivalence("dimension R::Time ~ F::Time by 1 R::s = 1000 F::ms;");
    let (reverse_wire, reverse_nodes, _) =
        read_equivalence("dimension F::Time ~ R::Time by 1000 F::ms = 1 R::s;");
    let forward = only_equivalence(&forward_nodes);
    let reverse = only_equivalence(&reverse_nodes);
    assert_eq!(forward.1, ["acme/flow", "acme/rpc"]);
    assert_eq!(
        forward.2,
        vec![
            json!({
                "package": "acme/flow",
                "node": {
                    "package": "acme/flow",
                    "path": ["scalar_type", "dimension", "ix://acme/flow/dimension/Time"],
                    "ordinal": 0
                }
            }),
            json!({
                "package": "acme/rpc",
                "node": {
                    "package": "acme/rpc",
                    "path": ["scalar_type", "dimension", "ix://acme/rpc/dimension/Time"],
                    "ordinal": 0
                }
            }),
        ]
    );
    assert_eq!(forward.3, ("1".to_owned(), "1".to_owned()));
    assert_eq!(forward.0, reverse.0);
    assert_eq!(forward_nodes, reverse_nodes);

    let (_, third_nodes, _) =
        read_equivalence("dimension R::Time ~ G::Time by 1 R::s = 1000 G::ms;");
    let third = only_equivalence(&third_nodes);
    assert_eq!(third.1, ["acme/clock", "acme/rpc"]);
    assert_eq!(
        third.2,
        vec![
            json!({
                "package": "acme/clock",
                "node": {
                    "package": "acme/clock",
                    "path": ["scalar_type", "dimension", "ix://acme/clock/dimension/Time"],
                    "ordinal": 0
                }
            }),
            json!({
                "package": "acme/rpc",
                "node": {
                    "package": "acme/rpc",
                    "path": ["scalar_type", "dimension", "ix://acme/rpc/dimension/Time"],
                    "ordinal": 0
                }
            }),
        ]
    );
    assert_eq!(third.3, ("1".to_owned(), "1000".to_owned()));
    let (_, reverse_third_nodes, _) =
        read_equivalence("dimension G::Time ~ R::Time by 1000 G::ms = 1 R::s;");
    let reverse_third = only_equivalence(&reverse_third_nodes);
    assert_eq!(third.0, reverse_third.0);
    assert_eq!(third_nodes, reverse_third_nodes);

    let (self_wire, self_nodes, _) = read_equivalence(
        "dimension R::Time ~ F::Time by 1 R::s = 1000 F::ms;\n\
         dimension R::Time ~ Time by 1 R::s = 1 s;",
    );
    assert_eq!(self_nodes.len(), 2);
    let local_equivalence = self_nodes
        .iter()
        .find(|node| {
            matches!(&node.body, CheckedTerm::NominalBody(body) if body.dimension_equivalence_details().is_some_and(|(operands, _)| operands.iter().any(|operand| matches!(operand, CheckedDimensionOperand::Local(_)))))
        })
        .expect("the equivalence over the source Time is emitted");
    assert_eq!(local_equivalence.node_id.ordinal, 0);
    assert!(local_equivalence.declaration.is_none());
    assert_eq!(local_equivalence.semantic_type, local_equivalence.node_id);
    assert_eq!(local_equivalence.dependencies.len(), 1);
    assert_eq!(local_equivalence.occurrences.len(), 1);
    assert_eq!(local_equivalence.occurrences[0].ordinal, 1);
    assert!(
        matches!(&local_equivalence.body, CheckedTerm::NominalBody(body) if body.dimension_equivalence_details().is_some_and(|(operands, scale)| operands.iter().any(|operand| matches!(operand, CheckedDimensionOperand::Local(_))) && (&*scale.numerator, &*scale.denominator) == ("1", "1")))
    );
    let selected_time_nodes = |nodes: &[filament_contract_model::CheckedSemanticNodeV2]| {
        nodes
            .iter()
            .flat_map(|node| {
                let CheckedTerm::NominalBody(body) = &node.body else {
                    return Vec::new();
                };
                let Some((operands, _)) = body.dimension_equivalence_details() else {
                    return Vec::new();
                };
                operands
                    .iter()
                    .filter_map(|operand| match operand {
                        CheckedDimensionOperand::Package(reference)
                            if matches!(reference.package.as_ref(), "acme/rpc" | "acme/flow") =>
                        {
                            Some(reference.node.node_id().clone())
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(
        selected_time_nodes(&forward_nodes),
        selected_time_nodes(&self_nodes)
    );
    assert!(self_wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the source package nodes")
        .iter()
        .all(|node| node["semantic_form"] != "quantity"));

    if !include_negative_controls {
        return;
    }

    let node_position = forward_wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("the wire semantic nodes")
        .iter()
        .position(|node| node["semantic_form"] == "dimension_equivalence")
        .expect("the forward equivalence row");
    let mut invalid_scale_refusals = Vec::new();
    for (numerator, denominator) in [("0", "1"), ("-1", "1"), ("2000", "2")] {
        let mut invalid = forward_raw_wire.clone();
        invalid["semantic_graph"]["nodes"][node_position]["body"]["root_scale"] =
            json!({"numerator": numerator, "denominator": denominator});
        let bytes = filament_canonical::to_vec(
            &invalid,
            fsl_package_base::internal::canonical_limits(ceiling()),
        )
        .expect("the changed ratio remains canonical JSON");
        let evidence = {
            let mut evidence = CheckedPackageEvidence::new();
            for feature in forward_wire["lock"]["required_features"]
                .as_array()
                .expect("the required features")
            {
                evidence.support_feature(feature.as_str().expect("feature identity"));
            }
            for identity in ["acme/rpc", "acme/flow", "acme/clock"] {
                evidence
                    .insert_domain_package_document(
                        identity.to_owned(),
                        models.get(identity).expect("model exists").to_json_bytes(),
                    )
                    .expect("selected evidence is unique");
            }
            evidence
        };
        let filament_contract_model::CheckedPackageV2ReadResult::Refused(refusal) =
            filament_contract_model::CheckedPackageV2::read(
                &bytes,
                filament_contract_model::CheckedPackageReadLimits::bounded(),
                &evidence,
            )
        else {
            panic!("nonpositive or unreduced root scales must be refused");
        };
        invalid_scale_refusals.push((numerator, denominator, refusal));
    }
    let (_, _, cycle_raw_wire) = read_equivalence(
        "dimension R::Time ~ F::Time by 1 R::s = 1000 F::ms;\n\
         dimension F::Time ~ G::Time by 1 F::ms = 1 G::ms;\n\
         dimension R::Time ~ G::Time by 1 R::s = 1000 G::ms;",
    );
    let mut inconsistent_cycle = cycle_raw_wire;
    let clock_equivalence_position = inconsistent_cycle["semantic_graph"]["nodes"]
        .as_array()
        .expect("the third-package wire nodes")
        .iter()
        .position(|node| {
            node["semantic_form"] == "dimension_equivalence"
                && node["body"].to_string().contains("acme/clock")
                && node["body"].to_string().contains("acme/rpc")
        })
        .expect("the rpc-to-clock equivalence row");
    inconsistent_cycle["semantic_graph"]["nodes"][clock_equivalence_position]["body"]
        ["root_scale"] = json!({"numerator": "999", "denominator": "1"});
    let mutated_cycle_node =
        inconsistent_cycle["semantic_graph"]["nodes"][clock_equivalence_position].clone();
    let bytes = filament_canonical::to_vec(
        &inconsistent_cycle,
        fsl_package_base::internal::canonical_limits(ceiling()),
    )
    .expect("the inconsistent cycle remains canonical JSON");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in inconsistent_cycle["lock"]["required_features"]
        .as_array()
        .expect("the required features")
    {
        evidence.support_feature(feature.as_str().expect("feature identity"));
    }
    for identity in ["acme/rpc", "acme/flow", "acme/clock"] {
        evidence
            .insert_domain_package_document(
                identity.to_owned(),
                models.get(identity).expect("model exists").to_json_bytes(),
            )
            .expect("selected evidence is unique");
    }
    let filament_contract_model::CheckedPackageV2ReadResult::Refused(refusal) =
        filament_contract_model::CheckedPackageV2::read(
            &bytes,
            filament_contract_model::CheckedPackageReadLimits::bounded(),
            &evidence,
        )
    else {
        panic!("inconsistent dimension ratios around a cycle must be refused");
    };
    let cycle_code = refusal.code;
    let cycle_path = refusal.loci[0].path.as_ref().map(ToString::to_string);
    let cycle_cause = refusal.cause;
    let cycle_refusal = refusal;

    let mut missing = forward_raw_wire;
    missing["semantic_graph"]["nodes"][node_position]["body"]
        .as_object_mut()
        .expect("the equivalence body object")
        .remove("root_scale");
    let bytes = filament_canonical::to_vec(
        &missing,
        fsl_package_base::internal::canonical_limits(ceiling()),
    )
    .expect("the body with missing scale is canonical JSON");
    let mut evidence = CheckedPackageEvidence::new();
    for feature in reverse_wire["lock"]["required_features"]
        .as_array()
        .expect("the required features")
    {
        evidence.support_feature(feature.as_str().expect("feature identity"));
    }
    for identity in ["acme/rpc", "acme/flow", "acme/clock"] {
        evidence
            .insert_domain_package_document(
                identity.to_owned(),
                models.get(identity).expect("model exists").to_json_bytes(),
            )
            .expect("selected evidence is unique");
    }
    let filament_contract_model::CheckedPackageV2ReadResult::Refused(refusal) =
        filament_contract_model::CheckedPackageV2::read(
            &bytes,
            filament_contract_model::CheckedPackageReadLimits::bounded(),
            &evidence,
        )
    else {
        panic!("a missing root scale must be refused");
    };
    let missing_path = refusal.loci[0].path.as_ref().map(ToString::to_string);
    let missing_refusal = refusal;
    assert_eq!(
        missing_refusal.code,
        filament_contract_model::CheckedPackageRefusalCode::MalformedWire,
        "missing scale: {missing_refusal:?}"
    );
    assert_eq!(missing_refusal.cause, None);
    let expected_node_path = format!("/semantic_graph/nodes/{node_position}");
    assert_eq!(
        missing_path.as_deref(),
        Some(expected_node_path.as_str()),
        "missing scale must identify its equivalence node: {missing_refusal:?}"
    );
    assert_eq!(
        cycle_code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidSemanticGraph,
        "inconsistent cycle: {cycle_refusal:?}; node={mutated_cycle_node}"
    );
    // IR-FR-063-AC-4 and FSpec FR-322-AC-268 (IR-1625): the refused edge is
    // the latest, in node-id order, of the inconsistent cycle it closes. The
    // three equivalence rows form one triangle, so the cycle's latest edge is
    // the last equivalence row of the wire (rows are in node-id order),
    // whichever row was edited.
    let latest_equivalence_position = inconsistent_cycle["semantic_graph"]["nodes"]
        .as_array()
        .expect("the nodes")
        .iter()
        .rposition(|node| node["semantic_form"] == "dimension_equivalence")
        .expect("the cycle's equivalence rows");
    assert_eq!(
        cycle_path.as_deref(),
        Some(format!("/semantic_graph/nodes/{latest_equivalence_position}").as_str()),
        "an inconsistent cycle is refused at its latest equivalence row"
    );
    assert_eq!(cycle_cause, None);
    for (numerator, denominator, refusal) in invalid_scale_refusals {
        let expected_code = if numerator == "2000" {
            filament_contract_model::CheckedPackageRefusalCode::InvalidSemanticGraph
        } else {
            filament_contract_model::CheckedPackageRefusalCode::MalformedWire
        };
        assert_eq!(
            refusal.code, expected_code,
            "root scale {numerator}/{denominator}: {refusal:?}"
        );
        assert_eq!(refusal.cause, None);
        let path = refusal.loci[0].path.as_ref().map(ToString::to_string);
        assert_eq!(
            path.as_deref(),
            Some(expected_node_path.as_str()),
            "root scale {numerator}/{denominator} must identify its equivalence node: {refusal:?}"
        );
    }
}

/// FR-094-AC-13 positive producer, strict IR admission and FSL readback path.
#[trace("FR-094-AC-13", "TC-419")]
#[test]
fn flow_millisecond_dimension_equivalence_emits_and_reads_canonically() {
    flow_millisecond_dimension_equivalence_fixture(false);
}

/// FR-094-AC-13 independent reader controls for malformed scales and cycles.
#[trace("FR-094-AC-13", "TC-419")]
#[test]
fn flow_millisecond_dimension_equivalence_reader_rejects_invalid_scales() {
    flow_millisecond_dimension_equivalence_fixture(true);
}

/// FR-094-AC-17 (QSL-2652): over the `ConfigVersion` domain package, every
/// `model` and `relation` declaration node of the emitted package has exactly
/// one occurrence, `generated` at ordinal 0, exactly one `source_map` entry,
/// and that entry's regions are the `model_root` entry's.
#[trace("TC-3085", "FR-094-AC-17")]
#[test]
fn every_model_declaration_node_has_one_generated_entry_at_its_roots_regions() {
    let emitted = emit_attempt_unit(
        &attempt_frame_unit(
            VERSION_UNCHANGED,
            "Config::ConfigVersion::attemptUpdate",
            "VersionUnchanged",
        ),
        true,
    );
    let wire = &emitted.wire;
    let source_map = wire["source_map"].as_array().expect("source_map");
    let entries_of = |id: &Value| -> Vec<&Value> {
        source_map
            .iter()
            .filter(|entry| entry["node_id"] == *id)
            .collect()
    };
    let roots: Vec<&Value> = nodes(wire)
        .iter()
        .filter(|node| node["semantic_form"] == "model_root")
        .collect();
    assert!(!roots.is_empty(), "the package selects a model");
    let mut declarations = 0;
    for node in nodes(wire).iter().filter(|node| {
        matches!(node["node_tag"].as_str(), Some("model" | "relation"))
            && node["semantic_form"] != "model_root"
            && node["owner"]["kind"] == "model"
    }) {
        declarations += 1;
        let id = &node["node_id"];
        assert_eq!(
            node["occurrences"],
            json!([{"role": "generated", "ordinal": 0}]),
            "{id}"
        );
        let [entry] = entries_of(id)[..] else {
            panic!("{id}: one source_map entry, found {:?}", entries_of(id));
        };
        assert_eq!(entry["role"], "generated", "{id}");
        assert_eq!(entry["ordinal"], 0, "{id}");
        let root = roots
            .iter()
            .find(|root| root["owner"]["identity"] == node["owner"]["identity"])
            .unwrap_or_else(|| panic!("{id}: its selecting model_root"));
        let root_entries: Vec<&Value> = entries_of(&root["node_id"])
            .into_iter()
            .filter(|entry| entry["role"] == "generated" && entry["ordinal"] == 0)
            .collect();
        let [root_entry] = root_entries[..] else {
            panic!("{id}: one generated model_root entry");
        };
        assert_eq!(entry["regions"], root_entry["regions"], "{id}");
    }
    assert!(
        declarations > 0,
        "the package holds model declaration nodes"
    );
}
