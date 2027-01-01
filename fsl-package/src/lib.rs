// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![cfg_attr(not(feature = "std"), no_std)]
//! ADR-043 package facade. The implementation lives in the base, reader, and
//! writer crates; this crate preserves their established public root paths.

/// Selected wire reader and model types accepted by package admission.
#[cfg(feature = "std")]
pub use filament_contract_model as contract_model;

#[cfg(feature = "std")]
pub use fsl_package_base::{SourceEnumCatalogError, SourceEnumRowKind, SourceEnumUnsupportedScope};
#[cfg(feature = "std")]
pub use fsl_package_read::source_enum_catalog::{EnumScope, SourceEnumCatalog};
/// Derive the reader's equality witness from one checked package emission.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use fsl_package_read::source_read::equality_witness;
/// Derive the reader's identity rows from one checked package emission.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use fsl_package_read::source_read::identity_rows;
/// Construct a selected temporal clock for an exact checked declaration.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use fsl_package_write::temporal_clock_selection;

#[cfg(feature = "std")]
pub use fsl_package_read::occurrence_source::OccurrenceSourceRefusal;
#[cfg(feature = "std")]
pub use fsl_package_read::reference_catalog::{
    ReferenceCatalog, ReferenceCatalogError, ReferenceDeclaration,
};
#[cfg(feature = "std")]
pub use fsl_package_read::{
    consume_semantic_reference, SemanticReferenceError, SemanticReferenceErrorCode,
    SemanticReferenceSupport,
};

#[cfg(feature = "std")]
pub use fsl_package_read::bare_probability::{ProbabilityPolicyRefusal, ProbabilityReadFailure};
#[cfg(feature = "std")]
pub use fsl_package_read::input_preparation;
#[cfg(feature = "std")]
pub use fsl_package_read::{original_query_binder, original_query_binders};
/// FR-286: the package reader's typed refusal catalog pairs.
#[cfg(feature = "std")]
pub use fsl_package_read::CATALOG_PAIRS;

#[cfg(feature = "std")]
pub use fsl_package_base::number;
#[cfg(feature = "std")]
pub use fsl_package_base::wire_id;
#[cfg(feature = "std")]
pub use fsl_package_base::{AnalysisEmission, EmissionGraph};
#[cfg(feature = "std")]
pub use fsl_package_base::{
    ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, Emission,
    EmissionIdentity, EmissionIdentityKind, EmitRefusal, OmissionCause, OmittedNode,
    OrderFault as TimedOrderFault, SelectedModelEnumShapeCaseRow, SelectedModelEnumShapeRow,
    SelectedSourceCollectionRow, SelectedSourceRecordMemberRow, SelectedSourceRecordRow,
    SourceObjectMemberFacts, SourceObjectOperationFacts, TemporalBindingRows, TemporalClauseRef,
    TemporalClockSelection, TemporalRows,
};
#[cfg(feature = "std")]
pub use fsl_package_read::analysis_view::{
    AnalysisView, ClaimOccurrence, DependencyClosure, ValueFunction,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_synthesis::{
    is_plan_synthesis, BareSynthesis, BareSynthesisObjective, PlanSynthesisReadFailure,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_term::BareUseProjectionRefusal;
#[cfg(feature = "std")]
pub use fsl_package_read::bare_timed::BareTimedModelFailure;
#[cfg(feature = "std")]
pub use fsl_package_read::checked_views;
#[cfg(feature = "std")]
pub use fsl_package_read::clock_authority::{ClockDeclarationTableError, ClockDeclarations};
#[cfg(feature = "std")]
pub use fsl_package_read::composition_context::{
    BoundedCompositionModelContext, CompositionModelContext, CompositionModelContextRefusal,
};
#[cfg(feature = "std")]
pub use fsl_package_read::composition_view::{
    CompositionMember, CompositionMemberValue, CompositionView, CompositionViewRefusal,
    OwnedNodeRef,
};
#[cfg(feature = "std")]
pub use fsl_package_read::evaluation_view;
#[cfg(feature = "std")]
pub use fsl_package_read::model_input_form::UnreadModelForm;
#[cfg(feature = "std")]
pub use fsl_package_read::model_relation_form::{
    BareModelRelation, ModelRelationFormRefusal, ModelRelationRead, ModelRelationSubject,
    PackageModelRelationForm,
};
#[cfg(feature = "std")]
pub use fsl_package_read::occurrence_source;
#[cfg(feature = "std")]
pub use fsl_package_read::occurrence_source::{UseSourceCoordinate, UseSourceRefusal};
#[cfg(feature = "std")]
pub use fsl_package_read::probabilistic_read::ProbabilisticReadFault;
#[cfg(feature = "std")]
pub use fsl_package_read::proof;
#[cfg(feature = "std")]
pub use fsl_package_read::protocol_view;
#[cfg(feature = "std")]
pub use fsl_package_read::refinement_view::{
    RefinementRowRefusal, RefinementView, RefinementViewCode, RefinementViewRefusal,
};
#[cfg(feature = "std")]
pub use fsl_package_read::source_model_read::{
    SourceModel, SourceModelFault, SourceModelInput, UnreadSourceParameter,
};
#[cfg(feature = "std")]
pub use fsl_package_read::verification_plan;
#[cfg(feature = "std")]
pub use fsl_package_read::TaskInputRefusal;
#[cfg(feature = "std")]
pub use fsl_package_read::{
    AbstractionBindingRefusal, PackageAbstractionBindings, SourceOperationClause,
};

#[cfg(feature = "std")]
pub use fsl_package_base::{CheckedPackage, ResolvedDependency};
#[cfg(feature = "std")]
pub use fsl_package_base::selected_source_collection_row_to_ir;
#[cfg(feature = "std")]
pub use fsl_package_base::{EmitLimits, EmittedPackage, V2ReadLimits};
#[cfg(feature = "std")]
pub use fsl_package_read::bare::{
    state_model_with_population_domains, state_model_with_population_domains_and_type_owner,
    BareCallRequirement, BarePackage, BareSupply, IdentityFileRefusal, IdentityJoinFailure,
    IdentityMember, IdentityWitnessRefusal, ModelDocuments, ObservedDeclarations,
    ObservedProofMember, PreparedProtocolModel, ProofObservation, ReadIdentityRows,
    SnapshotProvision, IDENTITIES_FORMAT,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_slot::{
    BareProtocolPreparationError, BareProtocolProof, BareSelectionFailure, BareSlot, BareSource,
    BareSourceOperationFailure, ProtocolProofKind,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_state_graph::BareStatePredicate;
#[cfg(feature = "std")]
pub use fsl_package_read::bare_term::{
    BareClauseConstraints, BareClauseFormRefusal, BareClauseRefusal, BareClauseTerm,
    BareFairnessRefusal, BareFrameOperation, BareStateClause, BareStateClauseDeclaration,
    ClauseBinder, DeclaredComposite, DeclaredShape,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_terminal::{
    BareTerminal, BareTerminalDeclaration, BareTerminalPredicate,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_type_invariant::{
    BareFundingFailure, BareTypeInvariant, BareTypeInvariantFailure,
};
#[cfg(feature = "std")]
pub use fsl_package_read::bare_world::{BareStateObjectFailure, BareWorld};
#[cfg(feature = "std")]
pub use fsl_package_read::checked_views::BareHyperTerm;
#[cfg(feature = "std")]
pub use fsl_package_read::equality_file::{
    EqualityFileRefusal, EqualityWitnessRefusal, ReadEqualityRows, EQUALITY_FORMAT,
};
#[cfg(feature = "std")]
pub use fsl_package_read::evaluation_view::{
    AdmittedEvaluationView, AdmittedProtocolObservation, ProtocolSource, SelectedProtocolTerm,
    TermHandle, ViewFailure,
};
#[cfg(feature = "std")]
pub use fsl_package_read::export::{
    export_bindings, export_invariant_operation_bindings, BoundItem, ExportRefusal,
    InvariantOperationBinding, UnboundElement,
};
#[cfg(feature = "std")]
pub use fsl_package_read::refusal_text;
#[cfg(feature = "std")]
pub use fsl_package_read::source_read::{
    clause_roots, read_hybrids, read_terminal, read_terminals, resolve_clause_root,
    resolve_terminals, AdmittedPackageRead, ClauseRoot, EvaluationWitnessSupplier,
    EvaluationWitnesses, HybridExpressionLocation, HybridExpressionOccurrence,
    HybridOccurrenceCount, HybridRead, HybridReadError, PackageHybridReader, PackageTerminal,
    PackageTerminalDeclaration, ReadHybridClaim, ReadHybridModel, ReadTerminal,
    ReadTerminalDeclaration, SelectedHybrid, SelectedHybridReadError, SourceRead,
    SourceWitnessSupplier, TerminalResolveRefusal, WitnessSupplyFailure,
};
#[cfg(all(feature = "std", feature = "test-support"))]
pub use fsl_package_read::ImportedClauseFailure;
#[cfg(feature = "std")]
pub use fsl_package_read::{
    checked_package_refusal_code, hyper_roots, resolve_hyper_root, resolve_schedulability_root,
    resolve_state_graph_root, schedulability_roots, state_graph_roots, AdmittedPackages,
    CheckedClockPlace, CheckedConstraintTarget, CheckedGuardFamily, CheckedGuardPart,
    CheckedGuardQuantifier, CheckedResetTarget, CheckedTimeSource, CheckedTimeSourceKind,
    ClauseRootUnresolved, ClockComparison, ClockConstraintNode, ClockGuardNode, ClockPathStep,
    ClockResetNode, HyperRoot, HyperRootUnresolved, ImportViewRefusal, ResolvedClockPathStep,
    SchedulabilityRoot, SourceMapDefect, StateGraphKind, StateGraphRoot, TimeInvariantNode,
    TimedLiteralTypes, TimedModelError, TimedModelNodes, TimedModelReadFailure, TimedNodeMetadata,
    UnsupportedWire, UrgencyNode, V2ReadRefusal,
};
#[cfg(feature = "std")]
pub use fsl_package_write::emit::emit;
#[cfg(feature = "std")]
pub use fsl_package_write::emit::{read_original_package, OriginalPackageRead};
#[cfg(feature = "std")]
pub use fsl_package_write::write_operand_slots;
#[cfg(feature = "std")]
pub use fsl_package_write::UseEmissionBudget;
#[cfg(feature = "std")]
pub use fsl_package_write::{
    checked_occurrence, clock_configuration_invalid_field, clock_kind,
    declaration_less_function_id, dependency_emission, emit_monitor_plan_over, emit_timed_models,
    emitted_package_name, has_original_source_operation, hyper_clock_name, hyper_wrapper,
    is_model_binding_name, link_prepared, link_with, link_with_prepared, original_source_operation,
    profile_clock_kind, provide_closure, provide_package, read_evaluation_emission_under,
    read_evaluation_package, read_import_view, remembered_emission, source_emission_operation,
    supply_closure, Analysis, Dependency, EmitPurpose, EmitRequest, Linked, MonitorPlanWire,
    Package, ProtocolEmission, ProtocolEmissionAggregate, ProtocolEmissionResult, ProtocolResults,
    RegionResolver, SourceEmissionOperation,
};
#[cfg(feature = "std")]
pub use fsl_package_write::{Import, LinkRefusal};
#[cfg(all(feature = "std", any(test, feature = "test-support")))]
pub use fsl_package_write::read_evaluation_emission;

#[cfg(feature = "std")]
pub use filament_contract_model::{
    CheckedBindingNameKind, CheckedLiteralValue, CheckedNodeKind, CheckedTerm,
    CheckedUseLocationSlot, ValueForm,
};
#[cfg(feature = "std")]
pub use fsl_package_base::obligation_identity::{
    ModelIdentity, ObligationIdentity, ObligationIdentityCodecError, ObligationIdentityError,
};
#[cfg(feature = "std")]
pub use fsl_package_base::{NativeRowError, NativeRowErrorCode};
#[cfg(feature = "std")]
pub use fsl_package_read::protocol_occurrence::{
    protocol_occurrence_schemas, protocol_occurrence_schemas_from_read, CompensationEntry,
    ControlEntry, ControlOperator, ControlOwner, OccurrenceRefusal, ProtocolOccurrence,
    ProtocolOccurrenceSchema, RepeatDimension, RoleLifetime, RoleModelMember, RoleReplication,
    RoleSlot, RuntimeBindingRequirement, SubjectKind,
};
#[cfg(feature = "std")]
pub use fsl_package_read::protocol_occurrence_key::{
    OccurrenceKeyError, ProtocolOccurrenceKey, WorkflowInstanceIdentity,
};
#[cfg(feature = "std")]
pub use fsl_package_read::protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
#[cfg(feature = "test-support")]
pub use fsl_package_read::reader_protocol_projection::{
    projected_operation_identities, projects_operation,
};
#[cfg(feature = "std")]
pub use fsl_package_read::reader_protocol_projection::{
    MissingLocation, ReaderFunctionBody, ReaderProtocolFunction, ReaderProtocolParameter,
    ReaderProtocolProjection, ReaderSlot, ReaderStorageSink, UnsupportedReason, UnsupportedView,
    ViewLocus,
};
#[cfg(feature = "std")]
pub use fsl_package_read::verification_plan::{
    read_verification_plan, VerificationPlan, VerificationPlanClaim,
    VerificationPlanDeclarationKey, VerificationPlanEdge, VerificationPlanIdentity,
    VerificationPlanMethod, VerificationPlanNode, VerificationPlanNodeIdentity,
    VerificationPlanPathSegment, VerificationPlanRefusal, VerificationPlanSource,
    VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
};
#[cfg(feature = "std")]
pub use fsl_package_write::{
    clock_claim_unnamed, emit_verification_plans, write_verification_plan,
};

#[cfg(feature = "std")]
pub use filament_contract_model::{
    CheckedArtifactRef, CheckedIntervalEnd, CheckedNodeId, CheckedNodeOwner, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedOperationInterval, CheckedOperationRational, CheckedPackageV2,
    CheckedSelection, CheckedSourceMapEntry, ClockConfiguration, ClockExactNumber,
    ExactTypeProjection, ExactTypeProjectionError, ExactTypeProjectionErrorCode,
    ProtocolCorrelationReadError, ProtocolCorrelationRow, SelectedExactIdentities,
    SelectedModelUnionPayload, SelectedModelUnionRow, TemporalBinding,
    UnavailableCorrelationProvenance, CHECKED_PACKAGE_V2,
};

/// Fault-injection seam used by dependent crate tests.
#[cfg(all(feature = "std", feature = "test-support"))]
pub use fsl_package_write::checked_node_id_of;

/// Test-only instrumentation for focused package regression tests.
#[cfg(all(feature = "std", feature = "test-support"))]
#[doc(hidden)]
pub mod test_support {
    pub use fsl_package_read::internal::read::wire_graph_build_count;
    pub use fsl_package_write::provide_package_with_fault_for_test;
    pub use fsl_package_read::internal::test_support::reader_fixtures::{
        admitted_fixture_bytes, admitted_guard_family_witness, apply_json_patch, fspec_directory,
    };
    pub use fsl_package_read::read_import_view;
    pub use fsl_package_write::test_support::*;
}

/// Package evidence carriers used by integration-test fixtures.
#[cfg(all(feature = "std", feature = "test-support"))]
pub use fsl_package_base::{ClosureProvision, PackageProvision};
#[cfg(feature = "std")]
pub use fsl_package_base::{DependencyJoinRefusal, NativeJoinCause, NativeJoinFailure};
#[cfg(feature = "std")]
pub use fsl_package_read::dependency_artifact::{AdmittedDependencyPackage, DependencyArtifact};
#[cfg(feature = "std")]
pub use fsl_package_read::{CanonicalPackageBinding, CanonicalPackageRead};
#[cfg(feature = "std")]
pub use fsl_package_read::internal::package_admission::{
    admit_checked_package_with_catalog, admit_checked_package_with_evidence_bounded,
    checked_package_evidence, incomplete_limit, read_checked_package_with_extensions_bounded,
    PackageAdmissionReaderFailure,
    PackageAdmissionRefusal,
};
#[cfg(all(feature = "std", feature = "test-support"))]
pub use fsl_package_read::internal::test_support::package_admission::{
    admit_checked_package, admit_checked_package_with_dependencies, PackageDocumentSource,
};
#[cfg(feature = "std")]
pub use fsl_package_read::source_operation::select_source_operation_clause;
#[cfg(feature = "std")]
pub use fsl_package_write::{source_supply, SourceSupply, SourceSupplyRefusal};
