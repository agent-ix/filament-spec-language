// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![cfg_attr(not(feature = "std"), no_std)]
//! ADR-011 §6.1 layer 4, `package` (ADR-011 §7.3 X-7): the S4
//! in-process [`CheckedPackage`]/[`EmittedPackage`] typestate (ADR-013 T-1,
//! FR-087, the `checked` module), the
//! `filament.checked-package/v2` I2 byte reader (`read`, ADR-011 §4) and
//! the v2 emitter (`emit`, ADR-011 T-8, M-4).
//!
//! This crate depends on layer 3 (`fsl-semantics`), F (`fsl-foundation`), K
//! (`filament-exact`) and `filament-contract-model` for the v2 wire vocabulary. It never names the root crate or a
//! SEAM-1 module (the root crate's `checking` or `linking`): Cargo refuses the
//! first, and the root crate is the only home of the second. The layer-5 evaluator and every later layer
//! depend on this crate, never the other way.

// NFR-015: with `std` disabled the crate is `no_std` + `alloc` and keeps the
// in-memory checked-IR path; the `filament.checked-package/v2` emitter and reader
// (`emit`, `read`) and the dependency-bearing `link_with` need
// `filament-contract-model` and are behind `std`.
extern crate alloc;

/// Selected wire reader and model types accepted by package admission.
#[cfg(feature = "std")]
pub use filament_contract_model as contract_model;

#[cfg(feature = "std")]
pub use fsl_package_base::{SourceEnumCatalogError, SourceEnumRowKind, SourceEnumUnsupportedScope};
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::source_enum_catalog;
#[cfg(feature = "std")]
pub use fsl_package_read::source_enum_catalog::{EnumScope, SourceEnumCatalog};
/// Construct a selected temporal clock for an exact checked declaration.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use fsl_package_write::temporal_clock_selection;
/// Derive the reader's equality witness from one checked package emission.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use read::equality_reader::equality_witness;
/// Derive the reader's identity rows from one checked package emission.
#[cfg(feature = "std")]
#[doc(hidden)]
pub use read::identity_rows::identity_rows;

#[cfg(feature = "std")]
pub(crate) use fsl_package_read::reference_catalog;
#[cfg(feature = "std")]
pub use fsl_package_read::reference_catalog::{
    ReferenceCatalog, ReferenceCatalogError, ReferenceDeclaration,
};
#[cfg(feature = "std")]
pub use fsl_package_read::{
    consume_semantic_reference, SemanticReferenceError, SemanticReferenceErrorCode,
    SemanticReferenceSupport,
};

/// FR-286: the typed refusal pairs produced by package admission and emission.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("unknown_wire", "unsupported-wire"),
    fsl_foundation::diagnostic::CatalogCode::new("unknown_required_feature", "unsupported-feature"),
    fsl_foundation::diagnostic::CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
];

#[cfg(feature = "std")]
pub use analysis_view::{AnalysisView, ClaimOccurrence, DependencyClosure, ValueFunction};
#[cfg(feature = "std")]
pub use bare_synthesis::{is_plan_synthesis, BareSynthesis, BareSynthesisObjective};
#[cfg(feature = "std")]
pub use bare_term::BareUseProjectionRefusal;
#[cfg(feature = "std")]
pub use bare_timed::BareTimedModelFailure;
#[cfg(feature = "std")]
pub use clock_authority::{ClockDeclarationTableError, ClockDeclarations};
#[cfg(feature = "std")]
pub use composition_context::{CompositionModelContext, CompositionModelContextRefusal};
#[cfg(feature = "std")]
pub use composition_view::{
    CompositionMember, CompositionMemberValue, CompositionView, CompositionViewRefusal,
    OwnedNodeRef,
};
#[cfg(feature = "std")]
pub use fsl_package_base::number;
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub(crate) use fsl_package_base::obligation_identity;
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
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::analysis_view;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_probability;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_slot;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_state_graph;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_synthesis;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_term;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_terminal;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_timed;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_type_invariant;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_units;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::bare_world;
#[cfg(feature = "std")]
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub use fsl_package_read::checked_views;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::clock_authority;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::composition_context;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::composition_view;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::equality_file;
#[cfg(feature = "std")]
pub use fsl_package_read::evaluation_view;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::export;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::introduced_binders;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::model_input_form;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::model_relation_form;
#[cfg(feature = "std")]
pub use fsl_package_read::occurrence_source;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::probabilistic_read;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::protocol_activation;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::protocol_occurrence;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::protocol_occurrence_key;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::protocol_selection;
#[cfg(feature = "std")]
pub use fsl_package_read::protocol_view;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::reader_protocol_projection;
#[cfg(feature = "std")]
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::refinement_view;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::source_model_read;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::source_read as read;
#[cfg(feature = "std")]
pub(crate) use fsl_package_read::term_scan;
#[cfg(feature = "std")]
pub use fsl_package_read::verification_plan;
#[cfg(feature = "std")]
pub use fsl_package_read::SourceOperationClause;
#[cfg(feature = "std")]
pub use fsl_package_read::{AbstractionBindingRefusal, PackageAbstractionBindings};
#[cfg(feature = "std")]
pub use model_input_form::UnreadModelForm;
#[cfg(feature = "std")]
pub use model_relation_form::{
    BareModelRelation, ModelRelationFormRefusal, ModelRelationRead, ModelRelationSubject,
    PackageModelRelationForm,
};
#[cfg(feature = "std")]
pub use occurrence_source::{UseSourceCoordinate, UseSourceRefusal};
#[cfg(feature = "std")]
pub use probabilistic_read::ProbabilisticReadFault;
#[cfg(feature = "std")]
pub use refinement_view::{
    RefinementRowRefusal, RefinementView, RefinementViewCode, RefinementViewRefusal,
};
#[cfg(feature = "std")]
pub use source_model_read::{SourceModel, SourceModelFault, UnreadSourceParameter};
#[cfg(feature = "std")]
pub mod wire_id;

#[cfg(feature = "std")]
pub use bare::{
    state_model_with_population_domains, state_model_with_population_domains_and_type_owner,
    BareCallRequirement, BarePackage, BareSupply, IdentityFileRefusal, IdentityJoinFailure,
    IdentityMember, IdentityWitnessRefusal, PreparedProtocolModel, ReadIdentityRows,
    IDENTITIES_FORMAT,
};
#[cfg(feature = "std")]
pub use bare_slot::{
    BareProtocolPreparationError, BareProtocolProof, BareSelectionFailure, BareSlot, BareSource,
    BareSourceOperationFailure, ProtocolProofKind,
};
#[cfg(feature = "std")]
pub use bare_state_graph::BareStatePredicate;
#[cfg(feature = "std")]
pub use bare_term::{
    BareClauseConstraints, BareClauseFormRefusal, BareClauseRefusal, BareClauseTerm,
    BareFairnessRefusal, BareFrameOperation, BareStateClause, BareStateClauseDeclaration,
    ClauseBinder, DeclaredComposite, DeclaredShape,
};
#[cfg(feature = "std")]
pub use bare_terminal::{BareTerminal, BareTerminalDeclaration, BareTerminalPredicate};
#[cfg(feature = "std")]
pub use bare_type_invariant::{BareFundingFailure, BareTypeInvariant, BareTypeInvariantFailure};
#[cfg(feature = "std")]
pub use bare_world::{BareStateObjectFailure, BareWorld};
#[cfg(feature = "std")]
pub use checked_views::BareHyperTerm;
#[cfg(feature = "std")]
pub use equality_file::{
    EqualityFileRefusal, EqualityWitnessRefusal, ReadEqualityRows, EQUALITY_FORMAT,
};
pub use evaluation_view::{
    AdmittedEvaluationView, AdmittedProtocolObservation, ProtocolSource, SelectedProtocolTerm,
    TermHandle, ViewFailure,
};
pub use export::{export_bindings, BoundItem, ExportRefusal, UnboundElement};
#[cfg(feature = "std")]
pub use fsl_package_base::NativeJoinLimitError;
pub use fsl_package_base::{CheckedPackage, ResolvedDependency};
#[cfg(feature = "std")]
pub use fsl_package_base::{EmitLimits, EmittedPackage, NativeJoinLimits, V2ReadLimits};
#[cfg(feature = "std")]
pub use fsl_package_read::{
    checked_package_refusal_code, clause_roots, hyper_roots, read_hybrids, read_terminal,
    read_terminals, resolve_clause_root, resolve_hyper_root, resolve_schedulability_root,
    resolve_state_graph_root, resolve_terminals, schedulability_roots, state_graph_roots,
    AdmittedPackageRead, AdmittedPackages, CheckedClockPlace, CheckedConstraintTarget,
    CheckedGuardPart, CheckedGuardQuantifier, CheckedResetTarget, CheckedTimeSource,
    CheckedTimeSourceKind, ClauseRoot, ClauseRootUnresolved, ClockComparison, ClockConstraintNode,
    ClockGuardNode, ClockPathStep, ClockResetNode, EvaluationWitnessSupplier, EvaluationWitnesses,
    HybridRead, HybridReadError, HyperRoot, HyperRootUnresolved, ImportViewRefusal,
    PackageTerminal, PackageTerminalDeclaration, ReadHybridClaim, ReadHybridModel, ReadTerminal,
    ReadTerminalDeclaration, ResolvedClockPathStep, SchedulabilityRoot, SourceMapDefect,
    SourceRead, SourceWitnessSupplier, StateGraphKind, StateGraphRoot, TerminalResolveRefusal,
    TimeInvariantNode, TimedLiteralTypes, TimedModelError, TimedModelNodes, TimedNodeMetadata,
    UnsupportedWire, UrgencyNode, V2ReadRefusal, WitnessSupplyFailure,
};
#[cfg(feature = "std")]
pub use fsl_package_write::emit::emit;
#[cfg(feature = "std")]
pub use fsl_package_write::write_operand_slots;
#[cfg(feature = "std")]
pub use fsl_package_write::UseEmissionBudget;
#[cfg(feature = "std")]
pub use fsl_package_write::{
    checked_occurrence, clock_configuration_invalid_field, clock_kind,
    declaration_less_function_id, emit_monitor_plan_over, emit_timed_models,
    has_original_source_operation, hyper_clock_name, hyper_wrapper, is_model_binding_name,
    link_prepared, link_with, link_with_prepared, original_source_operation, profile_clock_kind,
    provide_closure, read_evaluation_emission, read_evaluation_package, read_import_view,
    source_emission_operation, supply_closure, Analysis, Dependency, EmitPurpose, EmitRequest,
    Linked, MonitorPlanWire, Package, ProtocolEmission, ProtocolEmissionAggregate,
    ProtocolEmissionResult, ProtocolResults, RegionResolver, SourceEmissionOperation,
};
#[cfg(feature = "std")]
pub use fsl_package_write::{Import, LinkRefusal};

#[cfg(feature = "std")]
pub use filament_contract_model::{
    CheckedBindingNameKind, CheckedLiteralValue, CheckedNodeKind, CheckedTerm,
    CheckedUseLocationSlot, ValueForm,
};
#[cfg(feature = "std")]
pub use fsl_package_base::{NativeRowError, NativeRowErrorCode};
#[cfg(feature = "std")]
pub use fsl_package_write::{
    clock_claim_unnamed, emit_verification_plans, write_verification_plan,
};
pub use obligation_identity::{
    ModelIdentity, ObligationIdentity, ObligationIdentityCodecError, ObligationIdentityError,
};
#[cfg(feature = "std")]
pub use protocol_occurrence::{
    protocol_occurrence_schemas, protocol_occurrence_schemas_from_read, CompensationEntry,
    ControlEntry, ControlOperator, ControlOwner, OccurrenceRefusal, ProtocolOccurrence,
    ProtocolOccurrenceSchema, RepeatDimension, RoleLifetime, RoleModelMember, RoleReplication,
    RoleSlot, RuntimeBindingRequirement, SubjectKind,
};
#[cfg(feature = "std")]
pub use protocol_occurrence_key::{
    OccurrenceKeyError, ProtocolOccurrenceKey, WorkflowInstanceIdentity,
};
pub use protocol_selection::{ProtocolSlotDescriptor, SlotSelectionFailure};
#[cfg(feature = "std")]
pub use reader_protocol_projection::admit_exact_type_copy;
#[cfg(feature = "std")]
pub use reader_protocol_projection::{
    MissingLocation, ReaderFunctionBody, ReaderProtocolFunction, ReaderProtocolParameter,
    ReaderProtocolProjection, ReaderSlot, ReaderStorageSink, UnsupportedReason, UnsupportedView,
    ViewLocus,
};
#[cfg(feature = "std")]
pub use verification_plan::{
    read_verification_plan, VerificationPlan, VerificationPlanClaim,
    VerificationPlanDeclarationKey, VerificationPlanEdge, VerificationPlanIdentity,
    VerificationPlanMethod, VerificationPlanNode, VerificationPlanNodeIdentity,
    VerificationPlanPathSegment, VerificationPlanRefusal, VerificationPlanSource,
    VerificationPlanSourceLocation, VERIFICATION_PLAN_FORMAT,
};

#[cfg(feature = "std")]
pub use filament_contract_model::{
    CheckedArtifactRef, CheckedIntervalEnd, CheckedNodeId, CheckedNodeOwner, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedOperationInterval, CheckedOperationRational, CheckedPackageV2,
    CheckedSelection, CheckedSourceMapEntry, ClockConfiguration, ClockExactNumber,
    ExactTypeProjection, ExactTypeProjectionError, ExactTypeProjectionErrorCode, NativeJoinBudget,
    ProtocolCorrelationReadError, ProtocolCorrelationRow, SelectedExactIdentities,
    SelectedModelUnionPayload, SelectedModelUnionRow, TemporalBinding,
    UnavailableCorrelationProvenance, CHECKED_PACKAGE_V2,
};

// The FR-105-AC-6 fault-injection seam. Public only under
// `test-support` (see `emit.rs`'s doc comments and this crate's
// `Cargo.toml`), so a dependent crate's own tests can reach it while it
// compiles into no shipped build.
#[cfg(all(feature = "std", feature = "test-support"))]
pub use fsl_package_write::checked_node_id_of;

/// Test-only instrumentation for focused emitter regression tests.
#[cfg(all(feature = "std", any(test, feature = "test-support")))]
#[doc(hidden)]
pub mod test_support {
    use filament_contract_model::{CheckedSemanticNodeV2, CheckedSourceMapEntry};

    /// Materialize the selected source-enum rows for an integration-test
    /// assertion without exposing the writer's producer helper in normal builds.
    pub fn selected_source_enum_rows(
        emission: &fsl_package_base::Emission,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Vec<filament_contract_model::SelectedSourceEnumRow>, crate::NativeRowError> {
        crate::read::selected_rows::selected_source_enum_rows(emission, budget)
    }

    /// Materialize selected model-enum shapes for an integration-test
    /// assertion without exposing the writer's producer helper in normal builds.
    pub fn selected_ir_model_enum_shape_rows(
        emission: &fsl_package_base::Emission,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<Vec<filament_contract_model::SelectedModelEnumShapeRow>, crate::NativeRowError>
    {
        crate::read::selected_rows::selected_ir_model_enum_shape_rows(emission, budget)
    }

    /// Convert one selected collection row for an integration-test assertion.
    pub fn selected_source_collection_row_to_ir(
        row: &fsl_package_base::SelectedSourceCollectionRow,
        budget: &mut filament_contract_model::NativeJoinBudget,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Result<filament_contract_model::SelectedSourceCollectionRow, crate::NativeRowError> {
        fsl_package_base::selected_source_collection_row_to_ir(row, budget, locus)
    }

    pub use fsl_package_write::test_support::{
        DocumentNodeDiagnostics, EmissionProbe, EmitProbe, EmitProbeEvent, S4Phase,
        S4RetainedCounts, WriteIndexDiagnostics,
    };

    /// How many strict `filament.checked-package/v2` reads the calling thread
    /// has started; a test takes the difference across one operation.
    pub fn strict_read_count() -> usize {
        fsl_package_read::internal::read::strict_read_count()
    }
    /// Timings for major S4 emission subphases, in microseconds.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct S4PhaseTimes {
        /// Graph/node and temporal setup before lock assembly.
        pub pre_lock_graph_temporal_us: u128,
        /// Lock assembly.
        pub lock_us: u128,
        /// Inspection source-map construction.
        pub inspection_us: u128,
        /// Node and sidecar index rewriting.
        pub index_us: u128,
        /// Producer, temporal, claim and term rows.
        pub producer_temporal_claim_term_us: u128,
        /// Source, requirement and operand rows.
        pub source_requirement_operand_us: u128,
        /// Final canonical package encoding.
        pub final_encode_us: u128,
        /// Retained-node and post-encode construction.
        pub retained_post_encode_us: u128,
        /// Retained-node summary construction.
        pub retained_summary_us: u128,
        /// Exact-row selection and typed-graph conversion/drop.
        pub retained_disposition_us: u128,
        /// Emission value assembly.
        pub retained_emission_assembly_us: u128,
        /// Exact identity-row membership selection.
        pub retained_identity_selection_us: u128,
    }
}

// ADR-011 §4 I2: `read_checked_package_v2` and its staged outcome remain
// crate-local. The public `read_import_view` returns a structural import
// view after Contract IR admits the package bytes.

/// NFR-015-AC-5, TC-1111: with `std` disabled, the exports of the `filament.checked-package/v2`
/// wire do not resolve. One case per export.
///
/// ```compile_fail,E0599
/// fn named(graph: fsl_semantics::check::SourceCheckedGraph) {
///     let _ = fsl_package::link_with(graph, Vec::new(), EmitLimits::default());
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn named(package: &fsl_package::CheckedPackage) {
///     let _ = package.emitted_package_name();
/// }
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::Import;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::LinkRefusal;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::EmittedPackage;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::emit;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::EmitRequest;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::checked_node_id;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::checked_occurrence;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::Emission;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::EmitRefusal;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::OmissionCause;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::OmittedNode;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::read_import_view;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::supply_closure;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::clause_roots;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::resolve_clause_root;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::hyper_roots;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::resolve_hyper_root;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::HyperRoot;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::HyperRootUnresolved;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::state_graph_roots;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::resolve_state_graph_root;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::StateGraphRoot;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::StateGraphKind;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::AdmittedPackages;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::ClauseRoot;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::ClauseRootUnresolved;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::ImportViewRefusal;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::SourceMapDefect;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::UnsupportedWire;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::V2ReadLimits;
/// ```
///
/// ```compile_fail,E0432
/// use fsl_package::V2ReadRefusal;
/// ```
///
#[cfg(not(feature = "std"))]
mod behind_std {}

#[cfg(all(test, feature = "std"))]
const TEST_PACKAGE_NAME: &str = "pkg";

#[cfg(feature = "std")]
pub(crate) use fsl_package_read::dependency_artifact;
#[cfg(feature = "std")]
mod package_admission {
    pub(crate) use fsl_package_read::internal::package_admission::*;
    #[cfg(test)]
    pub(crate) use fsl_package_read::internal::test_support::package_admission::{
        cause_spelling, CauseSpellingSerializer,
    };
}
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub use dependency_artifact::DependencyArtifact;
#[cfg(feature = "std")]
pub use fsl_package_read::internal::package_admission::{
    admit_checked_package_with_catalog, admit_checked_package_with_evidence,
    checked_package_evidence, incomplete_limit, read_checked_package_with_extensions,
    PackageAdmissionReaderFailure, PackageAdmissionRefusal,
};
#[cfg(feature = "std")]
pub use fsl_package_read::source_operation::select_source_operation_clause;
#[cfg(feature = "std")]
pub use fsl_package_write::{source_supply, SourceSupply, SourceSupplyRefusal};
#[cfg(all(feature = "std", any(test, feature = "test-support")))]
mod package_admission_test_api {
    use std::collections::BTreeMap;
    use std::sync::Arc;

    use filament_contract_model::NativeJoinBudget;
    use fsl_semantics::model::intake::ModelPackageInput;

    use crate::{CheckedPackageV2, PackageAdmissionRefusal, V2ReadLimits};

    /// A test fixture's package documents, either before or after intake.
    pub trait PackageDocumentSource {
        /// Materializes the documents in the admission reader's owned form.
        fn package_documents(&self) -> BTreeMap<String, Vec<u8>>;
    }

    impl PackageDocumentSource for BTreeMap<String, Vec<u8>> {
        fn package_documents(&self) -> BTreeMap<String, Vec<u8>> {
            self.clone()
        }
    }

    impl PackageDocumentSource for ModelPackageInput {
        fn package_documents(&self) -> BTreeMap<String, Vec<u8>> {
            self.iter()
                .map(|(identity, document)| (identity.clone(), document.to_json_bytes()))
                .collect()
        }
    }

    /// Admit a fixture package without an extension catalog. Test-only.
    pub fn admit_checked_package<D: PackageDocumentSource + ?Sized>(
        bytes: &[u8],
        documents: &D,
        limits: V2ReadLimits,
    ) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
        crate::package_admission::admit_checked_package(
            bytes,
            &documents.package_documents(),
            limits,
        )
    }

    /// Admit a fixture package with dependency evidence. Test-only.
    pub fn admit_checked_package_with_dependencies<D: PackageDocumentSource + ?Sized>(
        bytes: &[u8],
        documents: &D,
        dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
        limits: V2ReadLimits,
    ) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
        crate::package_admission::admit_checked_package_with_dependencies(
            bytes,
            &documents.package_documents(),
            dependencies,
            limits,
        )
    }

    /// Admit a fixture package against evidence and a shared read budget. Test-only.
    pub fn admit_checked_package_with_budget<D: PackageDocumentSource + ?Sized>(
        bytes: &[u8],
        documents: &D,
        dependencies: &BTreeMap<String, Arc<CheckedPackageV2>>,
        limits: V2ReadLimits,
        budget: &mut NativeJoinBudget,
    ) -> Result<CheckedPackageV2, PackageAdmissionRefusal> {
        crate::package_admission::admit_checked_package_with_budget(
            bytes,
            &documents.package_documents(),
            dependencies,
            limits,
            budget,
        )
    }
}
#[cfg(feature = "std")]
pub use fsl_package_base::{DependencyJoinRefusal, NativeJoinFailure};
#[cfg(all(feature = "std", any(test, feature = "test-support")))]
pub use package_admission_test_api::{
    admit_checked_package, admit_checked_package_with_budget,
    admit_checked_package_with_dependencies, PackageDocumentSource,
};
