// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cross-crate construction access for the package writer and reader.

use alloc::vec::Vec;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;

use crate::{EmissionGraph, EmissionIdentity, EmitRefusal};

pub use crate::base::{IdentityRowSelection, RetainedNodes};

/// Construct the writer's retained-node count and function-mode summary.
pub fn retained_nodes(
    node_count: usize,
    function_modes: Vec<(filament_contract_model::CheckedNodeId, Option<&'static str>)>,
) -> RetainedNodes {
    RetainedNodes {
        node_count,
        function_modes: function_modes.into(),
    }
}

/// Writer-only construction input for one final emission carrier.
#[doc(hidden)]
pub struct EmissionParts {
    pub package: crate::EmittedPackage,
    pub artifact_identity: fsl_foundation::source::provenance::RawSourceRef,
    pub omitted: Vec<crate::OmittedNode>,
    pub evidence: filament_contract_model::CheckedPackageEvidence,
    pub capability_report: Vec<filament_contract_model::CheckedCapability>,
    pub source_map: Arc<fsl_foundation::source::provenance::PackageSourceMap>,
    pub selected_operation_member_rows: Vec<filament_contract_model::SelectedOperationMemberRow>,
    pub selected_tuple_declaration_rows: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    pub selected_source_unit_rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    pub selected_model_enum_declaration_rows:
        Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    pub selected_model_enum_member_rows: Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    pub selected_enum_declaration_rows: Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    pub selected_enum_member_rows: Vec<filament_contract_model::SelectedEnumMemberRow>,
    pub selected_source_union_rows: Vec<filament_contract_model::SelectedSourceUnionRow>,
    pub selected_source_record_rows: Vec<crate::SelectedSourceRecordRow>,
    pub selected_source_object_rows: Vec<filament_contract_model::SelectedSourceObjectRow>,
    pub source_object_member_facts: Vec<Vec<crate::SourceObjectMemberFacts>>,
    pub source_object_operations: Vec<Vec<crate::SourceObjectOperationFacts>>,
    pub selected_source_operation_rows: Vec<filament_contract_model::SelectedSourceOperationRow>,
    pub selected_source_tuple_rows: Vec<filament_contract_model::SelectedSourceTupleRow>,
    pub selected_model_enum_shape_rows: Vec<crate::SelectedModelEnumShapeRow>,
    pub selected_model_union_rows: Vec<filament_contract_model::SelectedModelUnionRow>,
    pub selected_source_collection_rows: Vec<crate::SelectedSourceCollectionRow>,
    pub selected_exact_declaration_rows: Vec<filament_contract_model::SelectedExactDeclarationRow>,
    pub selected_exact_field_rows: Vec<filament_contract_model::SelectedExactFieldRow>,
    pub identity_row_selection: IdentityRowSelection,
    pub equality_producer_identity_rows: Vec<crate::EqualityProducerEmissionRow>,
    pub equality_fact_witness_rows: Vec<crate::EqualityFactWitnessRow>,
    pub retained_nodes: RetainedNodes,
    pub temporal_binding_rows: crate::TemporalBindingRows,
    pub temporal_rows: crate::TemporalRows,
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
pub fn into_emission_parts(emission: crate::Emission) -> EmissionParts {
    EmissionParts {
        package: emission.package,
        artifact_identity: emission.artifact_identity,
        omitted: emission.omitted,
        evidence: emission.evidence,
        capability_report: emission.capability_report,
        source_map: emission.source_map,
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

/// Replace the evidence payload after monitor-plan rekeying.
pub fn set_emission_evidence(
    emission: &mut crate::Emission,
    evidence: filament_contract_model::CheckedPackageEvidence,
) {
    emission.evidence = evidence;
}

/// Mutably access temporal binding rows for the package writer's rekey pass.
pub fn temporal_binding_rows_parts_mut(
    rows: &mut crate::TemporalBindingRows,
) -> (
    &mut Vec<(NodeKey, filament_contract_model::TemporalBinding)>,
    &mut Vec<(NodeKey, u64, filament_contract_model::CheckedNodeId)>,
) {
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
    value_type: Option<filament_exact::ValueType>,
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
