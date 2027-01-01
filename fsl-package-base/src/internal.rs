// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-crate construction access for the package writer and reader.

pub mod source;

use alloc::vec::Vec;
use filament_checked::model::temporal::TemporalProfile;
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;

use crate::{EmissionGraph, EmissionIdentity, EmitRefusal};

/// Data-only access for the rank-2 package writer. This module is hidden from
/// the facade because these functions expose CheckedPackage's internal state.
#[doc(hidden)]
pub mod checked_package {
    use alloc::{collections::BTreeMap, collections::BTreeSet, sync::Arc};
    use ix_trace_rs::implements;
    use std::sync::Mutex;

    use fsl_semantics::{check::SourceCheckedGraph, library::LibraryName};

    use crate::{CheckedPackage, DependencyPath, ResolvedDependency, UseEmissionBudgetState};

    /// A fixture construction failure from the package reader's test support.
    #[cfg(any(test, feature = "test-support"))]
    #[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
    pub enum DependencyChainRefusal {
        /// The empty checked source fixture could not be created.
        #[error("the dependency-chain source fixture could not be created")]
        Source,
        /// The fixture's structural key could not be created.
        #[error("the dependency-chain structural key could not be created")]
        StructuralKey,
        /// The fixture declaration could not be created.
        #[error("the dependency-chain declaration could not be created")]
        Declaration,
        /// The fixture package could not be checked.
        #[error("the dependency-chain package could not be checked")]
        Check,
        /// A fixture library identity could not be created.
        #[error("the dependency-chain library identity could not be created")]
        LibraryName,
    }

    /// The resolved dependency closure retained by a checked package.
    pub fn selections(package: &CheckedPackage) -> &BTreeMap<LibraryName, ResolvedDependency> {
        package.dependency_selections()
    }

    /// The package selected by one resolved dependency.
    pub fn selected_package(dependency: &ResolvedDependency) -> &Arc<CheckedPackage> {
        &dependency.package
    }

    /// Construct a direct dependency selection.
    pub fn direct_selection(package: Arc<CheckedPackage>) -> ResolvedDependency {
        ResolvedDependency {
            package,
            path: DependencyPath::Direct,
        }
    }

    /// Construct a dependency selection reached through its first import.
    #[implements("FSpec-FR-307-AC-7", "FSpec-FR-307-AC-2")]
    pub fn via_selection(
        import: &crate::Import,
        selected: &ResolvedDependency,
    ) -> ResolvedDependency {
        ResolvedDependency {
            package: Arc::clone(&selected.package),
            path: DependencyPath::Via {
                first: import.identity.clone(),
                package: Arc::clone(&import.package),
            },
        }
    }

    /// Retain the original source-use owner on a package.
    #[implements("FR-087-AC-1")]
    pub fn set_source_use_owner(
        package: &mut CheckedPackage,
        owner: Arc<Mutex<UseEmissionBudgetState>>,
    ) {
        package.set_source_use_owner(owner);
    }

    /// The retained original source-use owner, if present.
    #[implements("FR-087-AC-1")]
    pub fn source_use_owner(
        package: &CheckedPackage,
    ) -> Option<&Arc<Mutex<UseEmissionBudgetState>>> {
        package.source_use_owner()
    }

    /// Build the same long dependency closure used by the reader stack test.
    #[cfg(feature = "test-support")]
    pub fn dependency_chain_for_test(
        length: usize,
    ) -> Result<CheckedPackage, DependencyChainRefusal> {
        crate::checked_package::dependency_chain(length)
    }

    /// Obtain the default state for a writer-private type on this exact graph.
    /// Callers can neither supply a value nor name the writer's cache type.
    /// Changes to the checked graph invalidate all such state.
    ///
    /// ```compile_fail,E0425
    /// use fsl_package_base::{CheckedPackage, Emission};
    /// use ix_trace_rs::trace;
    /// #[trace("FR-640-AC-16", "FR-640-AC-17")]
    /// fn inject(package: &CheckedPackage, other: &Emission) {
    ///     fsl_package_base::internal::checked_package::remember_emission(package, other);
    /// }
    /// ```
    #[implements("FR-640-AC-16", "FR-640-AC-17")]
    pub fn writer_state<T: Default + Send + Sync + 'static>(package: &CheckedPackage) -> Arc<T> {
        package.writer_state()
    }

    /// Only the owner of the original private snapshot type can read it.
    #[implements("FR-640-AC-17")]
    pub fn link_snapshot<T: 'static>(package: &CheckedPackage) -> Option<&T> {
        package.link_snapshot()
    }

    /// Store link data once, on a fresh package. A raw emission map is
    /// never interpreted by base and cannot stand in for the writer's type.
    #[implements("FR-640-AC-17")]
    pub fn linked<T: Send + Sync + 'static>(
        graph: SourceCheckedGraph,
        dependencies: BTreeMap<LibraryName, Arc<CheckedPackage>>,
        selections: BTreeMap<LibraryName, ResolvedDependency>,
        snapshot: T,
        direct_imports: BTreeSet<LibraryName>,
    ) -> CheckedPackage {
        CheckedPackage::linked(graph, dependencies, selections, snapshot, direct_imports)
    }
}

pub use crate::base::{IdentityRowSelection, RetainedNodes};

/// Read the stable wire tag for a clock-selection refusal cause.
pub fn clock_selection_cause_as_str(cause: crate::ClockSelectionCause) -> &'static str {
    cause.as_str()
}

/// Read the source-enum catalog inputs through the package implementation boundary.
pub fn source_enum_catalog_parts(
    data: &crate::SourceEnumCatalogData,
) -> (
    &[filament_contract_model::SelectedSourceEnumRow],
    &[filament_contract_model::SelectedModelEnumShapeRow],
    &filament_semantic_value::enumeration::EnumMemberIndex,
) {
    (&data.sources, &data.models, &data.members)
}

/// Construct the reader's immutable source-enum index after authenticated admission.
pub fn source_enum_catalog_data(
    sources: Vec<filament_contract_model::SelectedSourceEnumRow>,
    models: Vec<filament_contract_model::SelectedModelEnumShapeRow>,
    members: filament_semantic_value::enumeration::EnumMemberIndex,
) -> crate::SourceEnumCatalogData {
    crate::SourceEnumCatalogData {
        sources,
        models,
        members,
    }
}

/// Read the checked facts retained for one source-object member.
pub fn source_object_member_facts(
    facts: &crate::SourceObjectMemberFacts,
) -> (
    &str,
    &str,
    filament_exact::Presence,
    Option<&filament_exact::ValueType>,
) {
    (
        &facts.original_member_identity,
        &facts.admitted_name,
        facts.presence,
        facts.value_type.as_deref(),
    )
}

/// Read the source identity and query flag retained for one source-object operation.
pub fn source_object_operation_facts(facts: &crate::SourceObjectOperationFacts) -> (&str, bool) {
    (&facts.identity, facts.query)
}

/// Construct checked source-object member facts at the package boundary.
pub fn source_object_member_facts_row(
    original_member_identity: alloc::boxed::Box<str>,
    admitted_name: alloc::boxed::Box<str>,
    presence: filament_exact::Presence,
    value_type: Option<std::sync::Arc<filament_exact::ValueType>>,
) -> crate::SourceObjectMemberFacts {
    crate::SourceObjectMemberFacts {
        original_member_identity,
        admitted_name,
        presence,
        value_type,
    }
}

/// Construct checked source-object operation facts at the package boundary.
pub fn source_object_operation_facts_row(
    identity: alloc::boxed::Box<str>,
    query: bool,
) -> crate::SourceObjectOperationFacts {
    crate::SourceObjectOperationFacts { identity, query }
}

/// Construct one selected model-enum shape case from checked writer data.
pub fn model_enum_shape_case_row(
    case: alloc::boxed::Box<str>,
    structural_node: filament_contract_model::CheckedNodeId,
    member_key: NodeKey,
    member_original_identity: alloc::boxed::Box<str>,
    variant: filament_exact::VariantId,
) -> crate::SelectedModelEnumShapeCaseRow {
    crate::SelectedModelEnumShapeCaseRow {
        case,
        structural_node,
        member_key,
        member_original_identity,
        variant,
    }
}

/// Construct one selected model-enum shape from checked writer data.
pub fn model_enum_shape_row(
    structural_node: filament_contract_model::CheckedNodeId,
    node_key: NodeKey,
    selected_document: alloc::boxed::Box<str>,
    original_identity: alloc::boxed::Box<str>,
    shape: filament_exact::EnumShape,
    cases: Vec<crate::SelectedModelEnumShapeCaseRow>,
) -> crate::SelectedModelEnumShapeRow {
    crate::SelectedModelEnumShapeRow {
        structural_node,
        node_key,
        selected_document,
        original_identity,
        shape,
        cases,
    }
}

/// Construct one selected source-collection row from checked writer data.
pub fn source_collection_row(
    structural_node: filament_contract_model::CheckedNodeId,
    base_node: filament_contract_model::CheckedNodeId,
    element_node: filament_contract_model::CheckedNodeId,
    key_node: Option<filament_contract_model::CheckedNodeId>,
    value_type: std::sync::Arc<filament_exact::ValueType>,
) -> crate::SelectedSourceCollectionRow {
    crate::SelectedSourceCollectionRow {
        structural_node,
        base_node,
        element_node,
        key_node,
        value_type,
    }
}

/// Construct one selected source-record member from checked writer data.
pub fn source_record_member_row(
    original_member_identity: alloc::boxed::Box<str>,
    admitted_name: alloc::boxed::Box<str>,
    presence: filament_exact::Presence,
    type_node: Option<filament_contract_model::CheckedNodeId>,
    value_type: Option<std::sync::Arc<filament_exact::ValueType>>,
    member_type: Option<alloc::boxed::Box<str>>,
    collections: Vec<filament_contract_model::SelectedClockCollectionLayer>,
) -> crate::SelectedSourceRecordMemberRow {
    crate::SelectedSourceRecordMemberRow {
        original_member_identity,
        admitted_name,
        presence,
        type_node,
        value_type,
        member_type,
        collections,
    }
}

/// Construct the refusal payload for a recognized but unsupported wire version.
pub fn unsupported_wire(actual: alloc::boxed::Box<str>) -> crate::UnsupportedWire {
    crate::UnsupportedWire { actual }
}

/// Read one omitted node and its reason without exposing the carrier fields.
pub fn omitted_node_fields(
    omitted: &crate::OmittedNode,
) -> (
    &filament_contract_model::CheckedNodeId,
    &crate::OmissionCause,
) {
    (&omitted.node, &omitted.cause)
}

/// Mutate only an omitted node's identity.
pub fn omitted_node_id_mut(
    omitted: &mut crate::OmittedNode,
) -> &mut filament_contract_model::CheckedNodeId {
    &mut omitted.node
}

/// Mutate only an omitted node's reason.
pub fn omitted_node_cause_mut(omitted: &mut crate::OmittedNode) -> &mut crate::OmissionCause {
    &mut omitted.cause
}

/// Construct one omitted-node carrier after the writer has selected its cause.
pub fn omitted_node(
    node: filament_contract_model::CheckedNodeId,
    cause: crate::OmissionCause,
) -> crate::OmittedNode {
    crate::OmittedNode { node, cause }
}

/// Read the chosen clock and its provenance through the package boundary.
pub fn temporal_clock_selection_fields(
    selection: &crate::TemporalClockSelection,
) -> (
    &filament_contract_model::ClockConfiguration,
    &filament_contract_model::CheckedArtifactRef,
    &fsl_foundation::source::provenance::RawSourceRef,
    fsl_foundation::Span,
    Option<&str>,
) {
    (
        &selection.clock,
        &selection.definition,
        &selection.source,
        selection.declaration_span,
        selection.trace.as_deref(),
    )
}

/// Read the clock and cause used to locate a refused dependency selection.
pub fn clock_selection_refusal_fields(
    refusal: &crate::ClockSelectionRefusal,
) -> (&crate::ClockSelectionCause, &str) {
    (&refusal.cause, &refusal.clock)
}

/// Read the declaration attached to a clock-selection refusal.
pub fn clock_selection_refusal_declaration(
    refusal: &crate::ClockSelectionRefusal,
) -> Option<&crate::ClockSelectionDeclaration> {
    refusal.declaration.as_ref()
}

/// Read the declaration name and profile attached to a clock-selection refusal.
pub fn clock_selection_declaration_fields(
    declaration: &crate::ClockSelectionDeclaration,
) -> (&str, filament_checked::model::temporal::TemporalProfile) {
    (&declaration.name, declaration.profile)
}

/// Construct a clock-selection declaration payload at the package boundary.
pub fn clock_selection_declaration(
    name: String,
    profile: TemporalProfile,
) -> crate::ClockSelectionDeclaration {
    crate::ClockSelectionDeclaration { name, profile }
}

/// Construct a clock-selection refusal payload at the package boundary.
pub fn clock_selection_refusal(
    cause: crate::ClockSelectionCause,
    clock: String,
    declaration: Option<crate::ClockSelectionDeclaration>,
    supplied: Option<&'static str>,
    unit: Option<String>,
) -> crate::ClockSelectionRefusal {
    crate::ClockSelectionRefusal {
        cause,
        clock,
        declaration,
        supplied,
        unit,
    }
}

/// Attach the parsed hyper-trace identity to a selected clock configuration.
pub fn temporal_clock_selection_with_trace(
    mut selection: crate::TemporalClockSelection,
    trace: Option<Box<str>>,
) -> crate::TemporalClockSelection {
    selection.trace = trace;
    selection
}

/// Read the emitted declaration and occurrence identity of one temporal clause.
pub fn temporal_clause_ref_fields(
    clause: &crate::TemporalClauseRef,
) -> (&filament_contract_model::CheckedNodeId, u64) {
    (&clause.declaration, clause.occurrence)
}

/// Read the source-graph position of one emitted temporal clause reference.
pub fn temporal_clause_ref_position(clause: &crate::TemporalClauseRef) -> usize {
    clause.clause
}

/// Read the source-record row data required by the identity reader.
pub fn source_record_fields(
    row: &crate::SelectedSourceRecordRow,
) -> (
    &filament_contract_model::CheckedNodeId,
    &str,
    &str,
    &[Box<str>],
    &NodeKey,
    &[crate::SelectedSourceRecordMemberRow],
) {
    (
        &row.structural_node,
        &row.source_authority,
        &row.source_identity,
        &row.qualified_declaration,
        &row.record_key,
        &row.members,
    )
}

/// Read byte and storage ceilings used to keep an emitted package within the caller's limits.
pub fn emit_limit_values(limits: &crate::EmitLimits) -> (u64, u64, u64) {
    (
        limits.output_bytes,
        limits.use_location_steps,
        limits.use_location_storage,
    )
}

/// The checked authoring output owner's per-request projected-node bound
/// (`output.projected_nodes`). Package encoding uses `emit.output_bytes` from
/// the original `EmitLimits`.
#[must_use]
pub fn output_admission_limits(
    limits: &crate::EmitLimits,
) -> fsl_foundation::budget::OutputAdmissionLimits {
    fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: limits.projected_nodes,
    }
}

/// Read limits needed by the reader's structural preflight.
pub fn read_limit_values(limits: &crate::V2ReadLimits) -> (usize, u64) {
    (limits.artifact_bytes, limits.storage)
}

/// Read the strict-read allocation ceiling from the reader's limits.
pub fn read_limit_storage_bytes(limits: &crate::V2ReadLimits) -> u64 {
    limits.read_storage_bytes
}

/// Set the reader's native-join storage ceiling without exposing limit fields.
pub fn read_limits_with_storage(
    mut limits: crate::V2ReadLimits,
    storage: u64,
) -> crate::V2ReadLimits {
    limits.storage = storage;
    limits
}

/// Construct one selected source-record carrier after its identity is admitted.
pub fn source_record_row(
    structural_node: filament_contract_model::CheckedNodeId,
    source_authority: Box<str>,
    source_identity: Box<str>,
    qualified_declaration: Vec<Box<str>>,
    record_key: NodeKey,
    members: Vec<crate::SelectedSourceRecordMemberRow>,
) -> crate::SelectedSourceRecordRow {
    crate::SelectedSourceRecordRow {
        structural_node,
        source_authority,
        source_identity,
        qualified_declaration,
        record_key,
        members,
    }
}

/// Mutate the structural node and member rows retained for one source record.
pub fn source_record_node_and_members_mut(
    row: &mut crate::SelectedSourceRecordRow,
) -> (
    &mut filament_contract_model::CheckedNodeId,
    &mut Vec<crate::SelectedSourceRecordMemberRow>,
) {
    (&mut row.structural_node, &mut row.members)
}

/// Mutate the emitted declaration identity of one temporal clause row.
pub fn temporal_clause_declaration_mut(
    clause: &mut crate::TemporalClauseRef,
) -> &mut filament_contract_model::CheckedNodeId {
    &mut clause.declaration
}

/// Construct a temporal-clause reference after its declaration identity is admitted.
pub fn temporal_clause_ref(
    declaration: filament_contract_model::CheckedNodeId,
    occurrence: u64,
    clause: usize,
) -> crate::TemporalClauseRef {
    crate::TemporalClauseRef {
        declaration,
        occurrence,
        clause,
    }
}

/// Construct a clock selection at the package implementation boundary.
pub fn temporal_clock_selection(
    source: fsl_foundation::source::provenance::RawSourceRef,
    declaration_span: fsl_foundation::Span,
    clock: filament_contract_model::ClockConfiguration,
    definition: filament_contract_model::CheckedArtifactRef,
    trace: Option<Box<str>>,
) -> crate::TemporalClockSelection {
    crate::TemporalClockSelection {
        source,
        declaration_span,
        clock,
        definition,
        trace,
    }
}

type SourceRecordMemberFields<'a> = (
    &'a str,
    &'a str,
    filament_exact::Presence,
    Option<&'a filament_contract_model::CheckedNodeId>,
    Option<&'a filament_exact::ValueType>,
    Option<&'a str>,
    &'a [filament_contract_model::SelectedClockCollectionLayer],
);

/// Inspect one source-record member through the package implementation boundary.
pub fn source_record_member_fields(
    row: &crate::SelectedSourceRecordMemberRow,
) -> SourceRecordMemberFields<'_> {
    (
        &row.original_member_identity,
        &row.admitted_name,
        row.presence,
        row.type_node.as_ref(),
        row.value_type.as_deref(),
        row.member_type.as_deref(),
        &row.collections,
    )
}

/// Mutate only the emitted name on a retained source-record member.
pub fn source_record_member_admitted_name_mut(
    row: &mut crate::SelectedSourceRecordMemberRow,
) -> &mut alloc::boxed::Box<str> {
    &mut row.admitted_name
}

/// Read the selected model-enum shape required by the reader adapter.
pub fn model_enum_shape_fields(
    row: &crate::SelectedModelEnumShapeRow,
) -> (
    &filament_contract_model::CheckedNodeId,
    &NodeKey,
    &str,
    &str,
    &filament_exact::EnumShape,
    &[crate::SelectedModelEnumShapeCaseRow],
) {
    (
        &row.structural_node,
        &row.node_key,
        &row.selected_document,
        &row.original_identity,
        &row.shape,
        &row.cases,
    )
}

/// Read one selected model-enum case required by the reader adapter.
pub fn model_enum_shape_case_fields(
    row: &crate::SelectedModelEnumShapeCaseRow,
) -> (
    &str,
    &filament_contract_model::CheckedNodeId,
    &NodeKey,
    &str,
    &filament_exact::VariantId,
) {
    (
        &row.case,
        &row.structural_node,
        &row.member_key,
        &row.member_original_identity,
        &row.variant,
    )
}

/// Mutate the node identity on a selected model-enum shape and its cases.
pub fn model_enum_shape_nodes_mut(
    row: &mut crate::SelectedModelEnumShapeRow,
) -> (
    &mut filament_contract_model::CheckedNodeId,
    &mut Vec<crate::SelectedModelEnumShapeCaseRow>,
) {
    (&mut row.structural_node, &mut row.cases)
}

/// Mutate one selected model-enum case's node identity.
pub fn model_enum_shape_case_node_mut(
    row: &mut crate::SelectedModelEnumShapeCaseRow,
) -> &mut filament_contract_model::CheckedNodeId {
    &mut row.structural_node
}

/// Read the selected collection row needed by its reader adapter.
pub fn source_collection_fields(
    row: &crate::SelectedSourceCollectionRow,
) -> (
    &filament_contract_model::CheckedNodeId,
    &filament_contract_model::CheckedNodeId,
    Option<&filament_contract_model::CheckedNodeId>,
    &filament_contract_model::CheckedNodeId,
    &std::sync::Arc<filament_exact::ValueType>,
) {
    (
        &row.structural_node,
        &row.base_node,
        row.key_node.as_ref(),
        &row.element_node,
        &row.value_type,
    )
}

/// Mutate the final node identities on a retained source collection row.
pub fn source_collection_fields_mut(
    row: &mut crate::SelectedSourceCollectionRow,
) -> (
    &mut filament_contract_model::CheckedNodeId,
    &mut filament_contract_model::CheckedNodeId,
    &mut Option<filament_contract_model::CheckedNodeId>,
    &mut filament_contract_model::CheckedNodeId,
) {
    (
        &mut row.structural_node,
        &mut row.base_node,
        &mut row.key_node,
        &mut row.element_node,
    )
}

/// Mutate one retained source-record member's optional type node.
pub fn source_record_member_type_node_mut(
    row: &mut crate::SelectedSourceRecordMemberRow,
) -> &mut Option<filament_contract_model::CheckedNodeId> {
    &mut row.type_node
}

/// Construct the writer's retained-node count and function-mode summary.
pub fn retained_nodes(
    node_count: usize,
    function_modes: Vec<(filament_contract_model::CheckedNodeId, Option<&'static str>)>,
) -> RetainedNodes {
    RetainedNodes {
        node_count,
        function_modes: function_modes.into(),
        source_rekeys: None,
    }
}

/// Retain only the source identities changed by structural settlement.
pub fn retain_source_node_rekeys(
    nodes: &mut RetainedNodes,
    source: &crate::CheckedPackage,
    keys: HashMap<NodeKey, NodeKey>,
) {
    if !keys.is_empty() {
        nodes.source_rekeys = Some(Arc::new(crate::base::SourceNodeRekeys {
            source: Arc::downgrade(&source.shared_graph()),
            keys,
        }));
    }
}

/// The settlement correspondence for the checked graph that produced this
/// emission, when the writer changed any source identities.
pub fn source_node_rekeys<'a>(
    emission: &'a crate::Emission,
    source: &crate::CheckedPackage,
) -> Option<&'a HashMap<NodeKey, NodeKey>> {
    let rekeys = emission.retained_nodes.source_rekeys.as_ref()?;
    std::ptr::eq(rekeys.source.as_ptr(), source.checker_record()).then_some(&rekeys.keys)
}

/// Writer-only construction input for one final emission carrier.
#[doc(hidden)]
pub struct EmissionParts {
    #[cfg(not(feature = "test-support"))]
    package: crate::EmittedPackage,
    #[cfg(feature = "test-support")]
    pub package: crate::EmittedPackage,
    #[cfg(not(feature = "test-support"))]
    artifact_identity: fsl_foundation::source::provenance::RawSourceRef,
    #[cfg(feature = "test-support")]
    pub artifact_identity: fsl_foundation::source::provenance::RawSourceRef,
    #[cfg(not(feature = "test-support"))]
    omitted: Vec<crate::OmittedNode>,
    #[cfg(feature = "test-support")]
    pub omitted: Vec<crate::OmittedNode>,
    #[cfg(not(feature = "test-support"))]
    evidence: filament_contract_model::CheckedPackageEvidence,
    #[cfg(feature = "test-support")]
    pub evidence: filament_contract_model::CheckedPackageEvidence,
    #[cfg(not(feature = "test-support"))]
    capability_report: Vec<filament_contract_model::CheckedCapability>,
    #[cfg(feature = "test-support")]
    pub capability_report: Vec<filament_contract_model::CheckedCapability>,
    #[cfg(not(feature = "test-support"))]
    source_map: Arc<fsl_foundation::source::provenance::PackageSourceMap>,
    #[cfg(feature = "test-support")]
    pub source_map: Arc<fsl_foundation::source::provenance::PackageSourceMap>,
    model_aliases: Vec<(String, String)>,
    #[cfg(not(feature = "test-support"))]
    selected_operation_member_rows: Vec<filament_contract_model::SelectedOperationMemberRow>,
    #[cfg(feature = "test-support")]
    pub selected_operation_member_rows: Vec<filament_contract_model::SelectedOperationMemberRow>,
    #[cfg(not(feature = "test-support"))]
    selected_tuple_declaration_rows: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    #[cfg(feature = "test-support")]
    pub selected_tuple_declaration_rows: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_unit_rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_unit_rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    #[cfg(not(feature = "test-support"))]
    selected_model_enum_declaration_rows:
        Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    #[cfg(feature = "test-support")]
    pub selected_model_enum_declaration_rows:
        Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    #[cfg(not(feature = "test-support"))]
    selected_model_enum_member_rows: Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    #[cfg(feature = "test-support")]
    pub selected_model_enum_member_rows: Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    #[cfg(not(feature = "test-support"))]
    selected_enum_declaration_rows: Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    #[cfg(feature = "test-support")]
    pub selected_enum_declaration_rows: Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    #[cfg(not(feature = "test-support"))]
    selected_enum_member_rows: Vec<filament_contract_model::SelectedEnumMemberRow>,
    #[cfg(feature = "test-support")]
    pub selected_enum_member_rows: Vec<filament_contract_model::SelectedEnumMemberRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_union_rows: Vec<filament_contract_model::SelectedSourceUnionRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_union_rows: Vec<filament_contract_model::SelectedSourceUnionRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_record_rows: Vec<crate::SelectedSourceRecordRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_record_rows: Vec<crate::SelectedSourceRecordRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_object_rows: Vec<filament_contract_model::SelectedSourceObjectRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_object_rows: Vec<filament_contract_model::SelectedSourceObjectRow>,
    #[cfg(not(feature = "test-support"))]
    source_object_member_facts: Vec<Vec<crate::SourceObjectMemberFacts>>,
    #[cfg(feature = "test-support")]
    pub source_object_member_facts: Vec<Vec<crate::SourceObjectMemberFacts>>,
    #[cfg(not(feature = "test-support"))]
    source_object_operations: Vec<Vec<crate::SourceObjectOperationFacts>>,
    #[cfg(feature = "test-support")]
    pub source_object_operations: Vec<Vec<crate::SourceObjectOperationFacts>>,
    #[cfg(not(feature = "test-support"))]
    selected_source_operation_rows: Vec<filament_contract_model::SelectedSourceOperationRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_operation_rows: Vec<filament_contract_model::SelectedSourceOperationRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_tuple_rows: Vec<filament_contract_model::SelectedSourceTupleRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_tuple_rows: Vec<filament_contract_model::SelectedSourceTupleRow>,
    #[cfg(not(feature = "test-support"))]
    selected_model_enum_shape_rows: Vec<crate::SelectedModelEnumShapeRow>,
    #[cfg(feature = "test-support")]
    pub selected_model_enum_shape_rows: Vec<crate::SelectedModelEnumShapeRow>,
    #[cfg(not(feature = "test-support"))]
    selected_model_union_rows: Vec<filament_contract_model::SelectedModelUnionRow>,
    #[cfg(feature = "test-support")]
    pub selected_model_union_rows: Vec<filament_contract_model::SelectedModelUnionRow>,
    #[cfg(not(feature = "test-support"))]
    selected_source_collection_rows: Vec<crate::SelectedSourceCollectionRow>,
    #[cfg(feature = "test-support")]
    pub selected_source_collection_rows: Vec<crate::SelectedSourceCollectionRow>,
    #[cfg(not(feature = "test-support"))]
    selected_exact_declaration_rows: Vec<filament_contract_model::SelectedExactDeclarationRow>,
    #[cfg(feature = "test-support")]
    pub selected_exact_declaration_rows: Vec<filament_contract_model::SelectedExactDeclarationRow>,
    #[cfg(not(feature = "test-support"))]
    selected_exact_field_rows: Vec<filament_contract_model::SelectedExactFieldRow>,
    #[cfg(feature = "test-support")]
    pub selected_exact_field_rows: Vec<filament_contract_model::SelectedExactFieldRow>,
    #[cfg(not(feature = "test-support"))]
    identity_row_selection: IdentityRowSelection,
    #[cfg(feature = "test-support")]
    pub identity_row_selection: IdentityRowSelection,
    #[cfg(not(feature = "test-support"))]
    equality_producer_identity_rows: Vec<crate::EqualityProducerEmissionRow>,
    #[cfg(feature = "test-support")]
    pub equality_producer_identity_rows: Vec<crate::EqualityProducerEmissionRow>,
    #[cfg(not(feature = "test-support"))]
    equality_fact_witness_rows: Vec<crate::EqualityFactWitnessRow>,
    #[cfg(feature = "test-support")]
    pub equality_fact_witness_rows: Vec<crate::EqualityFactWitnessRow>,
    #[cfg(not(feature = "test-support"))]
    retained_nodes: RetainedNodes,
    #[cfg(feature = "test-support")]
    pub retained_nodes: RetainedNodes,
    #[cfg(not(feature = "test-support"))]
    temporal_binding_rows: crate::TemporalBindingRows,
    #[cfg(feature = "test-support")]
    pub temporal_binding_rows: crate::TemporalBindingRows,
    #[cfg(not(feature = "test-support"))]
    temporal_rows: crate::TemporalRows,
    #[cfg(feature = "test-support")]
    pub temporal_rows: crate::TemporalRows,
}

/// Selected row groups accepted by the package writer's hidden carrier builder.
#[doc(hidden)]
pub type SelectedEmissionRows = (
    Vec<filament_contract_model::SelectedOperationMemberRow>,
    Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    Vec<filament_contract_model::SelectedSourceUnitRow>,
    Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    Vec<filament_contract_model::SelectedEnumMemberRow>,
    Vec<filament_contract_model::SelectedSourceUnionRow>,
    Vec<crate::SelectedSourceRecordRow>,
    Vec<filament_contract_model::SelectedSourceObjectRow>,
    Vec<Vec<crate::SourceObjectMemberFacts>>,
    Vec<Vec<crate::SourceObjectOperationFacts>>,
    Vec<filament_contract_model::SelectedSourceOperationRow>,
    Vec<filament_contract_model::SelectedSourceTupleRow>,
    Vec<crate::SelectedModelEnumShapeRow>,
    Vec<filament_contract_model::SelectedModelUnionRow>,
    Vec<crate::SelectedSourceCollectionRow>,
    Vec<filament_contract_model::SelectedExactDeclarationRow>,
    Vec<filament_contract_model::SelectedExactFieldRow>,
);

impl EmissionParts {
    /// Start a writer-owned emission assembly with the wire and source identity.
    pub fn new(
        package: crate::EmittedPackage,
        artifact_identity: fsl_foundation::source::provenance::RawSourceRef,
        omitted: Vec<crate::OmittedNode>,
        evidence: filament_contract_model::CheckedPackageEvidence,
        capability_report: Vec<filament_contract_model::CheckedCapability>,
        source_map: Arc<fsl_foundation::source::provenance::PackageSourceMap>,
    ) -> Self {
        Self {
            package,
            artifact_identity,
            omitted,
            evidence,
            capability_report,
            source_map,
            model_aliases: Vec::new(),
            selected_operation_member_rows: Vec::new(),
            selected_tuple_declaration_rows: Vec::new(),
            selected_source_unit_rows: Vec::new(),
            selected_model_enum_declaration_rows: Vec::new(),
            selected_model_enum_member_rows: Vec::new(),
            selected_enum_declaration_rows: Vec::new(),
            selected_enum_member_rows: Vec::new(),
            selected_source_union_rows: Vec::new(),
            selected_source_record_rows: Vec::new(),
            selected_source_object_rows: Vec::new(),
            source_object_member_facts: Vec::new(),
            source_object_operations: Vec::new(),
            selected_source_operation_rows: Vec::new(),
            selected_source_tuple_rows: Vec::new(),
            selected_model_enum_shape_rows: Vec::new(),
            selected_model_union_rows: Vec::new(),
            selected_source_collection_rows: Vec::new(),
            selected_exact_declaration_rows: Vec::new(),
            selected_exact_field_rows: Vec::new(),
            identity_row_selection: IdentityRowSelection::default(),
            equality_producer_identity_rows: Vec::new(),
            equality_fact_witness_rows: Vec::new(),
            retained_nodes: retained_nodes(0, Vec::new()),
            temporal_binding_rows: crate::TemporalBindingRows::default(),
            temporal_rows: crate::TemporalRows::default(),
        }
    }

    /// Add the selected semantic rows retained by this emission.
    pub fn selected_rows(mut self, rows: SelectedEmissionRows) -> Self {
        (
            self.selected_operation_member_rows,
            self.selected_tuple_declaration_rows,
            self.selected_source_unit_rows,
            self.selected_model_enum_declaration_rows,
            self.selected_model_enum_member_rows,
            self.selected_enum_declaration_rows,
            self.selected_enum_member_rows,
            self.selected_source_union_rows,
            self.selected_source_record_rows,
            self.selected_source_object_rows,
            self.source_object_member_facts,
            self.source_object_operations,
            self.selected_source_operation_rows,
            self.selected_source_tuple_rows,
            self.selected_model_enum_shape_rows,
            self.selected_model_union_rows,
            self.selected_source_collection_rows,
            self.selected_exact_declaration_rows,
            self.selected_exact_field_rows,
        ) = rows;
        self
    }

    /// Attach the root unit's authored model bindings for the identities companion.
    pub fn with_model_aliases(mut self, rows: Vec<(String, String)>) -> Self {
        self.model_aliases = rows;
        self
    }

    /// Add equality rows, selection metadata and retained nodes from the writer.
    pub fn equality_rows(
        mut self,
        producer_rows: Vec<crate::EqualityProducerEmissionRow>,
        witness_rows: Vec<crate::EqualityFactWitnessRow>,
    ) -> Self {
        self.equality_producer_identity_rows = producer_rows;
        self.equality_fact_witness_rows = witness_rows;
        self
    }

    /// Set the exact identity rows selected for later reader materialization.
    pub fn identity_row_selection(mut self, selection: IdentityRowSelection) -> Self {
        self.identity_row_selection = selection;
        self
    }

    /// Set the writer's retained-node summary.
    pub fn retained_nodes(mut self, nodes: RetainedNodes) -> Self {
        self.retained_nodes = nodes;
        self
    }

    /// Set the temporal row groups retained by this emission.
    pub fn temporal_rows(
        mut self,
        bindings: crate::TemporalBindingRows,
        rows: crate::TemporalRows,
    ) -> Self {
        self.temporal_binding_rows = bindings;
        self.temporal_rows = rows;
        self
    }

    /// Test-only access to selected source rows for retained-row fixtures.
    #[cfg(feature = "test-support")]
    pub fn selected_source_record_rows(&self) -> &[crate::SelectedSourceRecordRow] {
        &self.selected_source_record_rows
    }

    /// Test-only mutable access to retained equality producer rows.
    #[cfg(feature = "test-support")]
    pub fn equality_producer_identity_rows_mut(
        &mut self,
    ) -> &mut Vec<crate::EqualityProducerEmissionRow> {
        &mut self.equality_producer_identity_rows
    }

    /// Test-only mutable access to retained equality fact rows.
    #[cfg(feature = "test-support")]
    pub fn equality_fact_witness_rows_mut(&mut self) -> &mut Vec<crate::EqualityFactWitnessRow> {
        &mut self.equality_fact_witness_rows
    }

    /// Test-only mutable access to selected model enum declaration rows.
    #[cfg(feature = "test-support")]
    pub fn selected_model_enum_declaration_rows_mut(
        &mut self,
    ) -> &mut Vec<filament_contract_model::SelectedModelEnumDeclarationRow> {
        &mut self.selected_model_enum_declaration_rows
    }

    /// Test-only mutable access to selected model enum member rows.
    #[cfg(feature = "test-support")]
    pub fn selected_model_enum_member_rows_mut(
        &mut self,
    ) -> &mut Vec<filament_contract_model::SelectedModelEnumMemberRow> {
        &mut self.selected_model_enum_member_rows
    }

    /// Test-only mutable access to selected enum declaration rows.
    #[cfg(feature = "test-support")]
    pub fn selected_enum_declaration_rows_mut(
        &mut self,
    ) -> &mut Vec<filament_contract_model::SelectedEnumDeclarationRow> {
        &mut self.selected_enum_declaration_rows
    }

    /// Test-only mutable access to selected enum member rows.
    #[cfg(feature = "test-support")]
    pub fn selected_enum_member_rows_mut(
        &mut self,
    ) -> &mut Vec<filament_contract_model::SelectedEnumMemberRow> {
        &mut self.selected_enum_member_rows
    }

    /// Test-only mutable access to selected source union rows.
    #[cfg(feature = "test-support")]
    pub fn selected_source_union_rows_mut(
        &mut self,
    ) -> &mut Vec<filament_contract_model::SelectedSourceUnionRow> {
        &mut self.selected_source_union_rows
    }

    /// Test-only mutable access to selected source record rows.
    #[cfg(feature = "test-support")]
    pub fn selected_source_record_rows_mut(&mut self) -> &mut Vec<crate::SelectedSourceRecordRow> {
        &mut self.selected_source_record_rows
    }

    /// Test-only mutable access to omitted emission rows.
    #[cfg(feature = "test-support")]
    pub fn omitted_mut(&mut self) -> &mut Vec<crate::OmittedNode> {
        &mut self.omitted
    }

    /// Test-only mutable access to temporal binding rows.
    #[cfg(feature = "test-support")]
    pub fn temporal_binding_rows_mut(&mut self) -> &mut crate::TemporalBindingRows {
        &mut self.temporal_binding_rows
    }

    /// Test-only access to temporal binding rows.
    #[cfg(feature = "test-support")]
    pub fn temporal_binding_rows(&self) -> &crate::TemporalBindingRows {
        &self.temporal_binding_rows
    }
}

/// Construct the private base-owned emission fields for the writer crate.
pub fn emission(parts: EmissionParts) -> crate::Emission {
    crate::Emission {
        package: parts.package,
        artifact_identity: parts.artifact_identity,
        omitted: parts.omitted,
        evidence: parts.evidence,
        capability_report: parts.capability_report,
        source_map: parts.source_map,
        model_aliases: parts.model_aliases,
        selected_operation_member_rows: parts.selected_operation_member_rows,
        selected_tuple_declaration_rows: parts.selected_tuple_declaration_rows,
        selected_source_unit_rows: parts.selected_source_unit_rows,
        selected_model_enum_declaration_rows: parts.selected_model_enum_declaration_rows,
        selected_model_enum_member_rows: parts.selected_model_enum_member_rows,
        selected_enum_declaration_rows: parts.selected_enum_declaration_rows,
        selected_enum_member_rows: parts.selected_enum_member_rows,
        selected_source_union_rows: parts.selected_source_union_rows,
        selected_source_record_rows: parts.selected_source_record_rows,
        selected_source_object_rows: parts.selected_source_object_rows,
        source_object_member_facts: parts.source_object_member_facts,
        source_object_operations: parts.source_object_operations,
        selected_source_operation_rows: parts.selected_source_operation_rows,
        selected_source_tuple_rows: parts.selected_source_tuple_rows,
        selected_model_enum_shape_rows: parts.selected_model_enum_shape_rows,
        selected_model_union_rows: parts.selected_model_union_rows,
        selected_source_collection_rows: parts.selected_source_collection_rows,
        selected_exact_declaration_rows: parts.selected_exact_declaration_rows,
        selected_exact_field_rows: parts.selected_exact_field_rows,
        identity_row_selection: parts.identity_row_selection,
        equality_producer_identity_rows: parts.equality_producer_identity_rows,
        equality_fact_witness_rows: parts.equality_fact_witness_rows,
        retained_nodes: parts.retained_nodes,
        temporal_binding_rows: parts.temporal_binding_rows,
        temporal_rows: parts.temporal_rows,
    }
}

/// Split the writer's final carrier into the same private-field input used to
/// construct it, so its crate can compose and rekey retained rows.
#[cfg(any(test, feature = "test-support"))]
pub fn into_emission_parts(emission: crate::Emission) -> EmissionParts {
    EmissionParts {
        package: emission.package,
        artifact_identity: emission.artifact_identity,
        omitted: emission.omitted,
        evidence: emission.evidence,
        capability_report: emission.capability_report,
        source_map: emission.source_map,
        model_aliases: emission.model_aliases,
        selected_operation_member_rows: emission.selected_operation_member_rows,
        selected_tuple_declaration_rows: emission.selected_tuple_declaration_rows,
        selected_source_unit_rows: emission.selected_source_unit_rows,
        selected_model_enum_declaration_rows: emission.selected_model_enum_declaration_rows,
        selected_model_enum_member_rows: emission.selected_model_enum_member_rows,
        selected_enum_declaration_rows: emission.selected_enum_declaration_rows,
        selected_enum_member_rows: emission.selected_enum_member_rows,
        selected_source_union_rows: emission.selected_source_union_rows,
        selected_source_record_rows: emission.selected_source_record_rows,
        selected_source_object_rows: emission.selected_source_object_rows,
        source_object_member_facts: emission.source_object_member_facts,
        source_object_operations: emission.source_object_operations,
        selected_source_operation_rows: emission.selected_source_operation_rows,
        selected_source_tuple_rows: emission.selected_source_tuple_rows,
        selected_model_enum_shape_rows: emission.selected_model_enum_shape_rows,
        selected_model_union_rows: emission.selected_model_union_rows,
        selected_source_collection_rows: emission.selected_source_collection_rows,
        selected_exact_declaration_rows: emission.selected_exact_declaration_rows,
        selected_exact_field_rows: emission.selected_exact_field_rows,
        identity_row_selection: emission.identity_row_selection,
        equality_producer_identity_rows: emission.equality_producer_identity_rows,
        equality_fact_witness_rows: emission.equality_fact_witness_rows,
        retained_nodes: emission.retained_nodes,
        temporal_binding_rows: emission.temporal_binding_rows,
        temporal_rows: emission.temporal_rows,
    }
}

/// The root unit's authored model bindings retained by the final emission.
pub fn emission_model_aliases(emission: &crate::Emission) -> &[(String, String)] {
    &emission.model_aliases
}

/// Replace the evidence payload after monitor-plan rekeying.
pub fn set_emission_evidence(
    emission: &mut crate::Emission,
    evidence: filament_contract_model::CheckedPackageEvidence,
) {
    emission.evidence = evidence;
}

type TemporalBindingRowsPartsMut<'a> = (
    &'a mut Vec<(NodeKey, filament_contract_model::TemporalBinding)>,
    &'a mut Vec<(NodeKey, u64, filament_contract_model::CheckedNodeId)>,
);

/// Mutably access temporal binding rows for the package writer's rekey pass.
pub fn temporal_binding_rows_parts_mut(
    rows: &mut crate::TemporalBindingRows,
) -> TemporalBindingRowsPartsMut<'_> {
    (&mut rows.rows, &mut rows.declarations)
}

/// Mutably access wire temporal rows for the package writer's rekey pass.
pub fn temporal_rows_parts_mut(
    rows: &mut crate::TemporalRows,
) -> (
    &mut Vec<crate::TemporalClauseRef>,
    &mut Vec<filament_contract_model::TemporalBinding>,
) {
    (&mut rows.clauses, &mut rows.bindings)
}

/// Update the selected-emission marker while the writer carries equality rows.
pub fn set_equality_fact_selected_for_emission(
    row: &mut crate::EqualityFactWitnessRow,
    selected: bool,
) {
    row.selected_for_emission = selected;
}

/// Construct writer-owned equality occurrence metadata.
pub fn equality_producer_emission_row(
    application: NodeKey,
    checked_node: filament_contract_model::CheckedNodeId,
    occurrence: filament_contract_model::CheckedOccurrence,
    location: filament_exact::Location,
    source_map_entry: filament_contract_model::CheckedSourceMapEntry,
    producer_identity: fsl_semantics::check::EqualityProducerIdentity,
    producer_data: fsl_semantics::check::EqualityProducerData,
) -> crate::EqualityProducerEmissionRow {
    crate::EqualityProducerEmissionRow {
        application,
        checked_node,
        occurrence,
        location,
        source_map_entry,
        producer_identity,
        producer_data,
    }
}

/// Construct writer-owned equality fact metadata.
#[allow(clippy::too_many_arguments)]
pub fn equality_fact_witness_row(
    application: NodeKey,
    checked_application: filament_contract_model::CheckedNodeId,
    occurrence: filament_contract_model::CheckedOccurrence,
    source_map_entry: filament_contract_model::CheckedSourceMapEntry,
    structural_key: NodeKey,
    structural_node: filament_contract_model::CheckedNodeId,
    owner: Option<filament_contract_model::CheckedNodeOwner>,
    value_type: Option<std::sync::Arc<filament_exact::ValueType>>,
    fact: crate::EqualityFactWitness,
    selected_for_emission: bool,
) -> crate::EqualityFactWitnessRow {
    crate::EqualityFactWitnessRow {
        application,
        checked_application,
        occurrence,
        source_map_entry,
        structural_key,
        structural_node,
        owner,
        value_type,
        fact,
        selected_for_emission,
    }
}

/// Construct the wire temporal rows produced by the package writer.
pub fn temporal_rows(
    clauses: Vec<crate::TemporalClauseRef>,
    profile_selections: Vec<filament_contract_model::CheckedSelection>,
    bindings: Vec<filament_contract_model::TemporalBinding>,
) -> crate::TemporalRows {
    crate::TemporalRows {
        clauses,
        profile_selections,
        bindings,
    }
}

/// Construct retained temporal binding rows for the package writer.
#[cfg(any(test, feature = "test-support"))]
pub fn temporal_binding_rows(
    rows: Vec<(NodeKey, filament_contract_model::TemporalBinding)>,
    declarations: Vec<(NodeKey, u64, filament_contract_model::CheckedNodeId)>,
) -> crate::TemporalBindingRows {
    crate::TemporalBindingRows { rows, declarations }
}

/// Mutable node and source-map fields for rekeying an equality producer row.
pub fn equality_producer_rekey_parts_mut(
    row: &mut crate::EqualityProducerEmissionRow,
) -> (
    &mut filament_contract_model::CheckedNodeId,
    &mut filament_contract_model::CheckedSourceMapEntry,
) {
    (&mut row.checked_node, &mut row.source_map_entry)
}

/// Mutable node, source-map and fact fields for rekeying an equality witness.
pub fn equality_fact_rekey_parts_mut(
    row: &mut crate::EqualityFactWitnessRow,
) -> (
    &mut filament_contract_model::CheckedNodeId,
    &mut filament_contract_model::CheckedSourceMapEntry,
    &mut filament_contract_model::CheckedNodeId,
    &mut crate::EqualityFactWitness,
) {
    (
        &mut row.checked_application,
        &mut row.source_map_entry,
        &mut row.structural_node,
        &mut row.fact,
    )
}

/// Construct the writer-owned package bytes without exposing a facade method.
pub fn emission_identity(
    kind: crate::EmissionIdentityKind,
    over: Option<filament_exact::NodeKey>,
) -> crate::EmissionIdentity {
    crate::EmissionIdentity::new(kind, over)
}

/// Translate an emission byte limit to the canonical encoder limit.
pub fn canonical_limits(limits: crate::EmitLimits) -> filament_canonical::Limits {
    limits.canonical()
}

/// Set the writer's producer membership for the final emission.
pub fn set_emission_identity_selection(
    emission: &mut crate::Emission,
    declarations: Vec<usize>,
    fields: Vec<usize>,
) {
    emission.identity_row_selection = IdentityRowSelection {
        declarations,
        fields,
    };
}

/// Read the writer's producer membership for the final emission.
pub fn emission_identity_selection(emission: &crate::Emission) -> (&[usize], &[usize]) {
    (
        &emission.identity_row_selection.declarations,
        &emission.identity_row_selection.fields,
    )
}

/// The mutable equality occurrence needed while the writer rekeys its rows.
pub fn equality_producer_occurrence_mut(
    row: &mut crate::EqualityProducerEmissionRow,
) -> &mut filament_contract_model::CheckedOccurrence {
    &mut row.occurrence
}

/// The mutable source-map row updated with the writer's rekeyed occurrence.
pub fn equality_producer_source_map_entry_mut(
    row: &mut crate::EqualityProducerEmissionRow,
) -> &mut filament_contract_model::CheckedSourceMapEntry {
    &mut row.source_map_entry
}

/// The mutable structural location updated with the writer's rekeyed occurrence.
pub fn equality_producer_location_mut(
    row: &mut crate::EqualityProducerEmissionRow,
) -> &mut filament_exact::Location {
    &mut row.location
}

/// The mutable equality occurrence needed while the writer rekeys its facts.
pub fn equality_fact_occurrence_mut(
    row: &mut crate::EqualityFactWitnessRow,
) -> &mut filament_contract_model::CheckedOccurrence {
    &mut row.occurrence
}

/// The mutable source-map row updated with the writer's rekeyed fact occurrence.
pub fn equality_fact_source_map_entry_mut(
    row: &mut crate::EqualityFactWitnessRow,
) -> &mut filament_contract_model::CheckedSourceMapEntry {
    &mut row.source_map_entry
}

/// Build the base-owned identity graph from writer-computed records.
pub fn emission_graph_from_parts(
    graph: crate::wire_id::WireGraph,
    unavailable: BTreeMap<NodeKey, EmitRefusal>,
    identities: Vec<(OccurrenceKey, EmissionIdentity, usize)>,
) -> EmissionGraph {
    EmissionGraph::from_parts(graph, unavailable, identities)
}

/// The checked-package admission code-to-diagnostic mapping shared with the
/// reader crate.
pub fn checked_package_refusal_code(
    code: filament_contract_model::CheckedPackageRefusalCode,
) -> fsl_foundation::diagnostic::Code {
    crate::base::checked_package_refusal_code(code)
}

/// Construct canonical package bytes from the package writer.
pub fn emitted_package<E>(
    name: &str,
    lock: &filament_contract_model::CheckedPackageLockV2,
    encode: impl FnOnce(&str) -> Result<Vec<u8>, E>,
) -> Result<crate::EmittedPackage, E> {
    crate::EmittedPackage::new(name, lock, encode)
}

/// The package read/write crates' shared checked-body scans.
pub mod term_scan {
    /// The checked primitive type of the first literal of wire kind `kind`.
    pub use crate::term_scan::first_literal_type;
    /// The checked step-identity field for a package kind.
    pub use crate::term_scan::step_identity_field;
}

/// The package writer's structural-ID construction and reader preparation
/// helpers, hidden from the stable base API.
pub mod wire_id {
    pub use crate::wire_id::*;
}

/// Package reader/writer native-row accounting helpers.
pub mod native_row {
    pub use crate::native_row::*;
}
