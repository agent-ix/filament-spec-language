// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-027, FR-098 and FR-278: the spine (ADR-011 §5, §7.3 M-6a; ADR-013
//! O-26). Complete-V1 source enters S1 and goes through the stage APIs in
//! DAG order: S1 (`fsl_cst::parse`), S2 (`fsl_forms::build_unit`), I1
//! (`model::intake::admit_unit`, the unit's `model` declarations against
//! the supplied domain packages, FR-056), the S4 source resolution of the
//! unit's `import`s against the dependency input (ADR-015 D-1, FR-099), the
//! FR-091 assembler, S3 (`PackageDeclarations::check`), E4
//! (`CheckedPackage::link_with`) and the v2 emitter
//! (`fsl_package::emit_checked`). This module calls them and makes no
//! semantic decision. They are published as four typed operations,
//! [`parse`], [`select`], [`check`] and [`package`], each over a
//! caller-owned [`Cancel`](filament_exact::Cancel) handle (FR-275, FR-276,
//! FR-278); a checked function is called by the crate-internal `execute`.
//!
//! It lives in layer 6 `replay` because its callers are layer 6: `command`'s
//! CLI `compile`, which writes the emitted bytes, and this crate's replay
//! executor ([`crate::replay`](fn@crate::replay)), which recompiles a replay request's
//! source-selected inputs and keeps the in-process checked package
//! (ADR-011 §2.1 E9). No layer below 6 may depend on S1 and S2 together
//! (ADR-011 §6.1), and `replay` may not depend on `command`, so this is the
//! one place the chain is written.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::outcome::hint::MissingSelection;
use filament_checked::key::DeclarationKey;
use filament_semantic_value::catalog::CatalogCoded;
pub use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::StorageUnit;
use fsl_cst::{CompleteDiagnostic, HostCause};
use fsl_forms::{ClauseTextRefusal, FormsCause, FormsRefusal};
use fsl_foundation::diagnostic::{unit_spelling, LimitExceeded, Locus};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::Setting;
use fsl_foundation::{Code, SourceIdentity, Span};
pub use fsl_package::{
    ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, EmitRefusal,
};
use fsl_package::{ImportViewRefusal, LinkRefusal, OmittedNode};
use fsl_semantics::check::AssemblyLimits;
use fsl_semantics::check::{
    AccessClass, AssemblyCause, AssemblyRefusal, CheckCause, ClockSelectionFault, ExtensionCause,
    Obligation, ProbabilisticCause, ProfileRefusal, ProtocolAnchorCause, ProvedInterval,
    RefinementCause, RowClass, SemanticCheckRefusal, ShadowedDeclaration, SourceObjectFault,
    TemporalCause, TimeTypeMismatchReason, TimeUnitCause, TopologyRetained,
};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{UnitIntakeCause, UnitIntakeRefusal};
use fsl_semantics::model::refusal::MemberPath;
use ix_trace_rs::implements;

mod clocks;
#[cfg(feature = "filament-extraction")]
mod filament_fences;
mod lifecycle;
#[cfg(feature = "filament-extraction")]
mod native_fences;
mod relationships;
/// FR-527's TL mapping table and the native valuation a TL cross-evaluation
/// reads (FR-757, FR-931), for the command adapter's correspondence stage.
pub use crate::spine_eval_api::{
    SpineEvalAtomReading as AtomReading, SpineEvalLateCutoff as LateCutoff,
    SpineEvalObservedValuation as ObservedValuation, SpineEvalStampInterval as StampInterval,
    SpineEvalTemporalOutcome as TemporalOutcome, SpineEvalTemporalRefusal as TemporalRefusal,
    SpineEvalValueInvariantEvaluation as ValueInvariantEvaluation,
};
pub use call::relationship_call_outcome;
pub(crate) use clocks::ClockLocator;
pub use clocks::{InvalidClock, RequestClocks};
#[cfg(feature = "filament-extraction")]
pub use filament_fences::{
    check_fences, FenceArtifact, FenceCheckRequest, FenceDiagnostic, FenceReport, FenceResult,
    FilamentFenceCheckCause,
};
pub use fsl_package::checked_views::{
    support_of as tl_support_of, Closure as TlClosure, Support as TlSupport, Target as TlTarget,
    Unmatched as TlUnmatched,
};
pub use fsl_package::TemporalClockSelection;
#[cfg(feature = "filament-extraction")]
pub use native_fences::{
    check_native_fences, CheckLimits, FenceCheckCause, NativeFenceDiagnostic, NativeFenceReport,
    NativeFenceRequest, NativeFenceResult, NativeFenceUnit,
};
pub use relationships::package_selection as relationship_package_selection;
pub use relationships::{
    invalid_snapshot_relationship_identity, snapshot_relationship_member,
    unknown_snapshot_relationship, ReadError as RelationshipReadError, RelationshipSelection,
};
mod subject;
#[cfg(feature = "test-support")]
pub use lifecycle::package_with_temporal_selections_and_probe;
pub use lifecycle::{
    admit_parsed_unit_list, check, check_units, check_units_with_integer_division,
    check_units_with_refinement_internals, check_with_execution_points,
    check_with_execution_points_and_refinement_internals,
    check_with_execution_points_and_source_inputs, check_with_integer_division,
    check_with_profile_catalog, check_with_profile_catalog_and_inputs,
    check_with_refinement_internals, check_with_refinement_internals_and_integer_division,
    check_with_temporal_selections_and_execution_points, core_vocabulary, extension_forms, package,
    package_with_temporal_selections, parse, parse_selecting_extensions,
    parse_selecting_extensions_context, parse_with_context, parse_with_extensions,
    parse_with_extensions_context, preflight_unit_list, refusal_or_fault, select, select_units,
    AdmittedModels, AdmittedUnitList, CheckedUnit, EmittedUnit, FrontEndFailure,
    FrontEndFailurePayload, ObligationState, PackageLimits, ParseReport, ParseRequest,
    ParsedUnitSource, PendingObligation, ProfileCatalogInput, ProfileCheckFailure,
    ProfileCheckInputs, ProtocolCheckSite, SourceInputs, TypeDeclaration, TypeReport,
    TypeRequirement,
};
pub(crate) use lifecycle::{
    check_for_continuation, check_units_with_options, parse_for_continuation, ContinuationInputs,
    ExternalPackageBytes, UnitCheckOptions,
};
pub use protocol_structure::{
    arena_names, replay_protocol_analysis, ProtocolReplayRefusal, StructureError,
};
pub use subject::{
    BuildProvenance, ComponentKind, DeclarationProfileComponent, DependencyComponent,
    DependencyReferenceComponent, ModelComponent, ProfileComponent, RoleComponent, RoleKind,
    SourceComponent, StaticSubject, SubjectUnavailable,
};

/// Accepted execution points keyed by the exact authored state-clause name
/// (FR-104-AC-15). An absent entry means no point was supplied.
pub type StateClauseExecutionPoints = BTreeMap<String, filament_contract_model::ExecutionPoint>;

/// One protocol declaration's result through the lifecycle operation that
/// stopped the unit. Results stay in source declaration order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolResult {
    /// The declaration passed every stage the operation reached.
    Cleared {
        /// The authored protocol declaration name.
        declaration: String,
        /// The last stage the operation completed for this declaration.
        stage: SpineStage,
    },
    /// The declaration emitted independently, even though another protocol
    /// prevented the unit package from being admitted.
    Emitted {
        /// The authored protocol declaration name.
        declaration: String,
        /// The emitted clause's stable structural key.
        clause_key: String,
        /// Canonical protocol-owned nodes retained from emission.
        nodes: Vec<serde_json::Value>,
    },
    /// The declaration was refused at an attributable stage.
    Refused {
        /// The authored protocol declaration name.
        declaration: String,
        /// The source-unit index of the declaration.
        source_index: usize,
        /// The declaration's full source span.
        declaration_span: fsl_foundation::Span,
        /// Stable catalog code of the primary refusal.
        code: fsl_foundation::Code,
        /// Stable catalog cause of the primary refusal.
        cause: String,
        /// The refusal locus, when the stage supplied one.
        locus: Option<fsl_foundation::diagnostic::Locus>,
    },
    /// The shared protocol work budget ended before this declaration
    /// completed its check.
    Incomplete {
        /// The authored protocol declaration name.
        declaration: String,
        /// The reached typed stage limit.
        limit: fsl_foundation::diagnostic::LimitExceeded,
    },
}

/// The kind of a source-level profile use retained by profile-aware spine
/// checking.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProfileUseKind {
    /// `protocol P using alias` requires a protocol profile.
    Protocol,
}

/// Independent site admission result for a selected profile.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProfileUseAdmission {
    /// The selected identity has the protocol profile role and identity.
    Admitted,
    /// The selected profile exists but does not satisfy the use-site kind.
    WrongProfileKind,
    /// A selected identity did not resolve to a complete registered closure.
    ClosureRefused,
    /// The authored alias has no selected profile identity.
    MissingSelection,
}

/// Typed status of one profile definition's dependency closure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProfileClosureStatus {
    /// The registered profile and every transitive dependency resolved.
    Complete(fsl_semantics::library::profile_closure::ProfileClosure),
    /// The registry could not supply the selected profile closure.
    Refused(fsl_semantics::library::profile_closure::ProfileClosureRefusal),
    /// The use-site alias was not selected in the source header.
    NotSelected,
}

/// One typed protocol profile use, including closure and separate site
/// admission outcomes. Closure success never implies site admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProfileUseResult {
    /// Exact source owner of this use site.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// The containing protocol declaration.
    pub protocol: String,
    /// The source-selected profile alias.
    pub alias: String,
    /// Selected profile identity, when the header supplied one.
    pub selected: Option<String>,
    /// Required semantic use-site kind.
    pub required_kind: ProfileUseKind,
    /// Exact source region of the `using` alias.
    pub region: fsl_foundation::Span,
    /// Dependency closure status, independent of use-site kind.
    pub closure: ProfileClosureStatus,
    /// Whether the selected identity admits at this site.
    pub admission: ProfileUseAdmission,
}

#[cfg(test)]
pub(crate) use lifecycle::{
    compose, compose_in_mode, composed_declaration, ComposeModes, ComposedUnit,
};

mod bind;
pub use bind::{
    admission_evidence, bind_scalar_operands, BindIdentityCause, BindOutcome, BindRefusal,
    BoundOperand, BoundScalarOperands, OperandSource, ScalarOccurrence,
};

mod call;
mod identity_form;
mod package_call;
mod run_value;
#[cfg(test)]
pub(crate) use call::tests::bounded_record_fixture;
pub use call::{
    default_accounting, run, run_with_integer_division, run_with_profile_catalog,
    run_with_profile_catalog_and_integer_division, Call, CallArgument, CallIncomplete, CallLocus,
    CallOutcome, CallRefusal, CallSnapshot, CallValue, RunRefusal, WireArgument,
    DEFAULT_LIVE_OCCURRENCES, DEFAULT_WORK_UNITS,
};
#[cfg(test)]
pub(crate) use call::{run_compiled, CallSources};
pub(crate) use call::{run_reading, run_reading_with_integer_division, CallEmissionPolicy};
pub(crate) use identity_form::is_effective_form;
pub use identity_form::{effective_form, node_key_form, universe_form};
pub use package_call::{
    run_package, run_package_with_snapshot_views, run_package_with_sources,
    run_package_with_sources_and_budget, DomainPackages, EvaluationUsage, PackageCallResult,
    PackageSourceAttributionFailure,
};
pub(crate) use run_value::unit_bound_defect;
pub use run_value::{
    admit_canonical_value_form, ArgumentDefect, CanonicalValueReadError, UnitBoundDefect,
};
pub(crate) use run_value::{
    catalog_error_cause, catalog_error_code, reference_cancel_cause, reference_error_cause,
    reference_error_code, reference_error_pointer,
};

pub(crate) mod clause;
pub use clause::{
    admit_progress, assertion_json, assertion_of, authenticate_emission,
    authenticate_package_trace, clause_trace_binding, disposition_report, incomplete_json,
    incomplete_of, name_clause_atom, package_function_claim_refusal, package_function_claim_report,
    package_function_claim_snapshot_refusal, pending_report, profile_reads, read_evidence_ledger,
    read_ledger, render_clause_atom, run_bare_value_invariants, run_clause, run_clause_batch,
    run_clause_observed, run_clause_with_source_map, run_clause_with_temporal_selections,
    run_package_behaviours, run_package_sampled, run_package_sampled_authenticated,
    run_package_sampled_authenticated_with_budget, run_package_snapshots, run_package_state_clause,
    run_package_temporal, run_package_temporal_bounded, run_package_trace_subject,
    run_package_valuation, run_program_batch, run_temporal_behaviours, run_temporal_valuation,
    run_trace_subject_clause, run_value_invariants, sample_position, settle_correction,
    settle_run_correction, temporal_batch_exit_code, temporal_batch_outcome, write_ledger,
    AdmittedLate, AdmittedPosition, AdmittedValue, Advance, AuthenticatedTemporalSelection,
    AuthenticationFailure, ClauseArgument, ClauseArgumentValue, ClauseDisposition, ClauseLimits,
    ClauseMark, ClauseOpen, ClauseProgress, ClauseRefusal, ClauseRunBatchOutcome,
    ClauseRunBatchRefusal, ClauseRunRefusal, ClauseRunReport, ClauseRunRequest, ClauseRunSelection,
    ClauseRunSource, ClauseRunStage, ClauseRunUsage, ClauseState, ClauseTraceKind,
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentEventRefusal,
    ConsequentObservationLimits, ConsequentSourceEvent, ConsequentSourceEvents, ConsequentState,
    ContradictedDimension, CorrectionRecord, CorrectionRefusal, EvidenceLedgerFile,
    EvidenceLedgerReadError, FiniteWindowAssessment, FiniteWindowPremises, FiniteWindowReport,
    FiniteWindowSupport, LateEntry, LateInputs, LedgerBinding, LedgerReadError, ObservedPosition,
    OperationName, OverObject, PackageAtomAttributionFailure, PackageAuthentication,
    PackageBehaviours, PackageSampledRequest, PackageSelectionNotRead, PackageSnapshotRequest,
    PackageStateClauseRequest, PackageTemporalRequest, PackageTraceSubjectRequest, PackagesStage,
    ProgramBatchCallOutcome, ProgramBatchItemResult, ProgramBatchOutcome, ProgramBatchRefusal,
    ProgramBatchSelection, ProgramCompilationRequest, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction, ProgressLedger, ProgressLedgerEntry,
    ProgressLimitReached, ProgressLowerBoundary, ProgressRefusal, ProgressValue,
    RenderedClauseAtom, RunBinding, RunRelation, TemporalAuthentication,
    TemporalIndeterminateReason, TemporalPositionRefusal, TemporalTraceRefusal,
    TemporalUndefinedCause, TemporalValuation, TemporalVerdict, TemporalWindowRefusal,
    TimedObservation, TimestampedCover, TimestampedMissingValuation, TimestampedObservation,
    TimestampedOrderKey, TimestampedWindow, TraceBinding, TraceInput, TraceRefusal,
    TraceSubjectClauseRequest, ValueInvariantsBatchFailure, ValueInvariantsBatchOutcome,
    ValueInvariantsBatchRequest, CLAUSE_STATE_FORMAT, DEFAULT_MODEL_MAX_CANDIDATES,
    EVIDENCE_LEDGER_FORMAT, SAMPLE_AUTHORITY,
};
mod refinement;
pub use refinement::{
    classify_clause_run, classify_compile, classify_refusal, Classification, ReachedLimit,
    RefinementClass, RefusalCause, RunClassification,
};
mod native_result;
pub(crate) use native_result::fairness_wire;
mod protocol_premises;
mod protocol_proof;
mod protocol_structure;
#[cfg(test)]
pub(crate) use native_result::reencode_clause_document as native_result_reencode_for_tests;
pub(crate) use native_result::undefined_cause;
pub(crate) use native_result::{item_record, ReasonWire};
pub use native_result::{
    item_run_result_value, read_labelled, read_native_run_result, read_native_run_result_bounded,
    read_outcome_diagnostics, read_route_result, same_clause_run_disposition,
    temporal_disposition_json, write_clause_run_result, write_clause_run_result_for, CallLocation,
    CallLocusRecord, CallOrigin, ClauseRunRecord, ClosureRead, CommandErrorRecord,
    CounterexampleRead, DimensionRead, EffectiveIdRead, FairnessGranularityRead, FairnessKindRead,
    FairnessOperationRead, FairnessRead, GuardRead, IndeterminateReasonRead, ItemRunOutcome,
    Located, ModelBindingRead, ModelStepRead, ModelTransitionRead, NativeRunLimits,
    NativeRunOutcome, NativeRunReadError, NativeRunResult, NativeRunResultError,
    OutcomeDiagnosticRead, ProgressValueRead, ProtocolAnalysisKind, ProtocolAnalysisRecord,
    ProtocolIncompleteCause, ProtocolInconclusiveCause, ProtocolProofBasis, ProtocolRecordError,
    ProtocolSettlementEntry, RefusalLocus, RunPosition, RunSpan, SourceRef, StepTag,
    TemporalRecord, UndefinedLocusRead, UnsupportedDiagnostic,
};
pub(crate) use native_result::{kernel_diagnostic_fields, kernel_diagnostic_pair};
pub(crate) use native_result::{replay_locus_wire, replay_outcome_wire};
pub use native_result::{
    write_clause_run_result_for_with_admission, write_clause_run_result_for_with_extraction,
    DocumentObject, ExtractionBinding, ExtractionBody, ExtractionMap, ExtractionOriginal,
    ExtractionOutcome, ExtractionPosition, ExtractionRecord, ExtractionRegion, ExtractionSegment,
    ExtractionSegments, ExtractionSpan, FieldValue, FieldsView, OperationClause,
};
pub use native_result::{FormatMarker, Label, Labelled, RouteResult};
pub use protocol_proof::{
    ProtocolProofCause, ProtocolProofCorrespondence, ProtocolProofDisposition,
    ProtocolProofRequest, ProtocolProofResult,
};
pub use quire_rs::semantic::{
    AvailabilityState, ClauseRef, KindAvailability, SemanticDiagnostic, SemanticSeverity,
    SourceLocus,
};
pub mod query_proof;
mod request;
pub use request::{
    canonical_function_arguments, read_canonical_clause_run_request, read_clause_run_request,
    read_clause_selection, read_cover, read_lower_boundary, read_progress_assertion,
    read_sample_text, read_trace_binding, AnchorWire, BindingWire, ClauseArgumentWire,
    ClauseRequestParts, ClauseRequestReadError, ClauseRunSelectionWire, ClauseSelectionParts,
    ClauseSelectionPartsKind, ClauseSelectionWire, CoverWire, FrameSelectionWire,
    FunctionSelectionWire, LowerBoundaryWire, ObjectReferenceWire, ObservationLimitsWire,
    OrderKeyWire, ProgressWire, RelationWire, SuppliedObservation, TemporalTraceParts,
    TimestampedParts,
};
// FR-116: FR-115's frame run, shared with the frame replay (`crate::execute`).
pub(crate) use clause::{check_clause_admitted, check_frame, ClauseCheck, CompiledRun, FrameCheck};
// FR-268: the separation check settles a stopped evaluation through
// FR-100's outcome mapping.
pub(crate) use call::{convert_outcome, kernel_undefined_reason};

/// Why the spine's front-end operations produced no output. Each
/// variant is the stage that refused, with its typed cause and, where the
/// stage records one, the region of the unit it concerns.
#[derive(thiserror::Error)]
pub enum CompileRefusal {
    /// FR-480: unit-list admission refused before the package is assembled.
    #[error("{0}")]
    UnitList(UnitListRefusal),
    /// E1: S1 refused the bytes, or the CST carries a diagnostic or a
    /// recovery, which E2 does not admit. Holds the first diagnostic.
    #[error("{}", .0.message)]
    Source(Box<CompleteDiagnostic>),
    /// E1: S1 produced several syntax diagnostics.
    #[error("{}", source_diagnostics_message(.diagnostics))]
    SourceDiagnostics {
        /// Every retained syntax diagnostic, including a diagnostic-list-cut marker.
        diagnostics: Vec<CompleteDiagnostic>,
    },
    /// E2: the forms stage refused the unit.
    #[error("{}", forms_refusal_message(.failure))]
    Forms {
        /// The S2 refusal.
        failure: FormsRefusal,
        /// The region it concerns, when it concerns one.
        region: Option<SourceRegion>,
    },
    /// I1: a `model` declaration's domain package did not admit.
    #[error("{}", intake_refusal_message(.refusal))]
    Intake {
        /// The intake refusal.
        refusal: UnitIntakeRefusal,
        /// The region of the `model` declaration.
        region: Option<SourceRegion>,
    },
    /// FR-103: a kept operation `requires`/`ensures` clause text did not
    /// parse as an expression.
    #[error("the {member} clause of `{}` does not parse: {}", .operation.node, clause_text_message(.failure))]
    OperationClause {
        /// The operation whose clause it is.
        operation: DeclarationKey,
        /// The member the clause is at: `Operation.pre[k]` or
        /// `Operation.post[k]`.
        member: MemberPath,
        /// The S1 or S2 cause.
        failure: ClauseTextRefusal,
    },
    /// FR-366: the text of a type-level invariant clause did not parse as an
    /// expression.
    #[error("the {member} clause of `{}` does not parse: {}", .clause.node, clause_text_message(.failure))]
    TypeInvariant {
        /// The clause that did not parse.
        clause: DeclarationKey,
        /// The member the clause is at: `TypeDefinition.clauses[k]`.
        member: MemberPath,
        /// The S1 or S2 cause.
        failure: ClauseTextRefusal,
    },
    /// E3 (FR-110): a header profile selection does not resolve against the
    /// closed `DefinitionRole` set.
    #[error("{}", .refusals[0].message())]
    Profile {
        /// Every refusing profile in source order, never empty.
        refusals: Vec<ProfileRefusal>,
        /// The region of the first refusal's identity literal.
        region: Option<SourceRegion>,
    },
    /// FR-354 "Definition validation": a selected extension definition did
    /// not validate, or its selection did not resolve in the catalog.
    #[error("{0}")]
    Extension(fsl_semantics::library::extension::ExtensionRefusal),
    /// E3: the FR-091 assembler refused the unit.
    #[error("{}", assembly_message(.refusal))]
    Assembly {
        /// Every assembly error, never empty.
        refusal: AssemblyRefusal,
        /// The region of each error, in assembly order.
        regions: Vec<Option<SourceRegion>>,
    },
    /// E3: the checker refused the package.
    #[error("{}", check_refusals_message(.refusals))]
    Check {
        /// Every check refusal in deterministic source/check order, each with
        /// the region it names.
        refusals: CheckRefusals,
    },
    /// ADR-015 D-1: the dependency input refused. Closure-level: reported
    /// unwrapped, with no source region.
    #[error("the dependency input refused: {0}")]
    DependencyInput(DependencyInputRefusal),
    /// ADR-015 D-1: the S4 source resolution refused one of this unit's own
    /// `import`s.
    #[error("{refusal}")]
    Import {
        /// The resolution's refusal.
        refusal: ImportRefusal,
        /// The region of the import, or of its identity string, in the
        /// source that declares it.
        region: Option<SourceRegion>,
    },
    /// ADR-015 D-1: a library's own refusal, raised while resolving or
    /// compiling it. It reports the library's own stage and region, located
    /// in the library's source.
    #[error("{}", refusal_owned::dependency_message(.path, .refusal))]
    Dependency {
        /// The library identities from the unit's import down to the
        /// library that refused, that library last.
        path: Vec<LibraryName>,
        /// The library's own refusal; never itself a `Dependency`.
        refusal: NestedRefusal,
    },
    /// E4: the link step refused the unit's dependency closure.
    #[error("{0}")]
    Link(LinkRefusal),
    /// E4: the v2 emitter wrote no bytes.
    #[error("{0}")]
    Emit(EmitRefusal, Option<SourceRegion>),
    /// A stage limit the front end reached (FR-277): the limit kind, the
    /// configured value, the counter reached and the setting that raises it
    /// (FR-255), rendered as FR-255 Behavior 3 states.
    #[error("{0}")]
    Limit(LimitExceeded),
    /// E4: the v2 emitter would omit these nodes. A package missing part of
    /// the checked graph is partial output, which E4 never writes
    /// (ADR-011 §2.3).
    #[error("the checked-package/v2 wire would omit {} node(s)", .0.len())]
    Omitted(Vec<OmittedNode>),
}

/// One checker refusal with the region of the unit it names.
#[derive(Clone, Debug)]
pub struct LocatedCheckRefusal {
    /// The checker's refusal.
    pub refusal: SemanticCheckRefusal,
    /// The refusal's first source region, when it names one.
    pub region: Option<SourceRegion>,
}

/// The checker refusals of one package in deterministic source/check order,
/// each paired with its own region. Never empty.
#[derive(Clone, Debug)]
pub struct CheckRefusals(Vec<LocatedCheckRefusal>);

impl CheckRefusals {
    /// The refusals with their regions, or `None` when there are none.
    pub fn new(
        located: impl IntoIterator<Item = (SemanticCheckRefusal, Option<SourceRegion>)>,
    ) -> Option<Self> {
        let located: Vec<_> = located
            .into_iter()
            .map(|(refusal, region)| LocatedCheckRefusal { refusal, region })
            .collect();
        (!located.is_empty()).then_some(Self(located))
    }

    /// The refusals with `region` on the first and none on the rest, or
    /// `None` when there are none.
    pub fn at_first(
        refusals: Vec<SemanticCheckRefusal>,
        region: Option<SourceRegion>,
    ) -> Option<Self> {
        let mut region = Some(region);
        Self::new(
            refusals
                .into_iter()
                .map(|refusal| (refusal, region.take().flatten())),
        )
    }

    /// The first refusal with its region.
    pub fn head(&self) -> &LocatedCheckRefusal {
        &self.0[0]
    }

    /// The region of the first refusal, when it names one.
    pub fn first_region(&self) -> Option<&SourceRegion> {
        self.head().region.as_ref()
    }

    /// Every refusal with its region, in order.
    pub fn as_slice(&self) -> &[LocatedCheckRefusal] {
        &self.0
    }

    /// Every refusal, in order, without its region.
    pub fn into_refusals(self) -> Vec<SemanticCheckRefusal> {
        self.0.into_iter().map(|located| located.refusal).collect()
    }
}

impl std::ops::Deref for CheckRefusals {
    type Target = [LocatedCheckRefusal];
    fn deref(&self) -> &[LocatedCheckRefusal] {
        &self.0
    }
}

impl std::ops::Deref for LocatedCheckRefusal {
    type Target = SemanticCheckRefusal;
    fn deref(&self) -> &SemanticCheckRefusal {
        &self.refusal
    }
}

/// The message of a check refusal: the checker's one refusal as it is, or
/// several under a shared lead-in.
fn check_refusals_message(refusals: &CheckRefusals) -> String {
    if refusals.len() > 1 {
        format!(
            "the checker refused the package: {}",
            check_message(refusals.iter().map(|located| &located.refusal))
        )
    } else {
        check_message(refusals.iter().map(|located| &located.refusal))
    }
}

/// A library's own refusal, held under its [`CompileRefusal::Dependency`].
/// A refusal nested under many imports is a chain of these: dropping one
/// walks the chain from a loop, so a deep chain never recurses. The owner
/// is a newtype because `CompileRefusal` itself is taken apart by value.
pub struct NestedRefusal(Box<CompileRefusal>);

mod refusal_owned;

impl NestedRefusal {
    /// Hold `refusal`.
    pub fn new(refusal: CompileRefusal) -> Self {
        Self(Box::new(refusal))
    }

    /// The held refusal, boxed.
    pub fn into_boxed(mut self) -> Box<CompileRefusal> {
        std::mem::replace(&mut self.0, Box::new(CompileRefusal::Omitted(Vec::new())))
    }
}

impl From<Box<CompileRefusal>> for NestedRefusal {
    fn from(refusal: Box<CompileRefusal>) -> Self {
        Self(refusal)
    }
}

impl AsRef<CompileRefusal> for NestedRefusal {
    fn as_ref(&self) -> &CompileRefusal {
        &self.0
    }
}

impl std::fmt::Display for NestedRefusal {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Display::fmt(&*self.0, formatter)
    }
}

impl std::ops::Deref for NestedRefusal {
    type Target = CompileRefusal;
    fn deref(&self) -> &CompileRefusal {
        &self.0
    }
}

impl Drop for NestedRefusal {
    /// Each held refusal is emptied of its own nested refusal before it is
    /// dropped, so the drop that follows finds nothing to descend into.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut next =
            std::mem::replace(&mut self.0, Box::new(CompileRefusal::Omitted(Vec::new())));
        while let CompileRefusal::Dependency { refusal, .. } = &mut *next {
            let inner = std::mem::replace(
                &mut refusal.0,
                Box::new(CompileRefusal::Omitted(Vec::new())),
            );
            drop(next);
            next = inner;
        }
    }
}

impl CompileRefusal {
    #[implements("FR-356-AC-14")]
    fn dependency_leaf(&self) -> &Self {
        let mut current = self;
        while let Self::Dependency { refusal, .. } = current {
            current = refusal;
        }
        current
    }

    /// The limit this refusal reports, directly or through the library
    /// dependency chain whose innermost refusal it is.
    #[implements("FR-356-AC-14")]
    pub fn limit(&self) -> Option<&LimitExceeded> {
        match self.dependency_leaf() {
            Self::Limit(limit) => Some(limit),
            Self::Emit(refusal, _) => refusal.limit(),
            _ => None,
        }
    }

    /// This refusal's message with a reached limit's advice rendered for
    /// `request` (FR-255-AC-2), keeping the library prefix of a dependency
    /// chain. Every other refusal renders as its `Display`.
    #[implements("FR-255-AC-2", "FR-356-AC-14")]
    pub fn render_for(&self, request: fsl_foundation::diagnostic::RequestKind) -> String {
        let mut rendered = String::new();
        let mut leaf = self;
        while let Self::Dependency { path, refusal } = leaf {
            use std::fmt::Write;
            write!(rendered, "the library {} refused: ", display_path(path))
                .expect("writing a dependency prefix to a String");
            leaf = refusal;
        }
        let message = match leaf {
            Self::Limit(limit) => limit.render(request).to_string(),
            Self::Emit(refusal, _) if refusal.limit().is_some() => refusal
                .limit()
                .expect("guarded reached producer limit")
                .render(request)
                .to_string(),
            other => other.to_string(),
        };
        rendered.push_str(&message);
        rendered
    }

    /// The catalog code of this refusal: the stage cause's own.
    #[implements("FR-356-AC-14")]
    pub fn code(&self) -> Code {
        match self.dependency_leaf() {
            Self::UnitList(refusal) => refusal.code(),
            Self::Source(diagnostic) => diagnostic.code,
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .first()
                .map_or(Code::RuntimeInvariant, |diagnostic| diagnostic.code),
            Self::Forms { failure, .. } => failure.catalog_code(),
            Self::Intake { refusal, .. } => refusal.cause.code(),
            Self::OperationClause { failure, .. } | Self::TypeInvariant { failure, .. } => {
                match failure {
                    ClauseTextRefusal::Source(diagnostic) => diagnostic.code,
                    ClauseTextRefusal::Forms(failure) => failure.catalog_code(),
                    ClauseTextRefusal::NotOneExpression => Code::InvalidSyntax,
                }
            }
            Self::Profile { refusals, .. } => refusals
                .first()
                .map_or(Code::RuntimeInvariant, ProfileRefusal::code),
            Self::Extension(refusal) => refusal.code(),
            Self::Assembly { refusal, .. } => refusal
                .errors
                .first()
                .map_or(Code::RuntimeInvariant, |error| error.cause.code()),
            Self::Check { refusals } => refusals.head().refusal.cause.code(),
            Self::DependencyInput(refusal) => refusal.code(),
            Self::Import { refusal, .. } => refusal.code(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Link(refusal) => refusal.code(),
            Self::Emit(refusal, _) => refusal.code(),
            Self::Limit(_) => Code::StageLimitExceeded,
            // An emission path IR's pinned v2 vocabulary does not hold yet.
            Self::Omitted(_) => Code::UnsupportedProjection,
        }
    }

    /// The catalog cause tag under [`Self::code`], where the stage cause
    /// names one.
    #[implements("FR-356-AC-14")]
    pub fn cause(&self) -> Option<&'static str> {
        match self.dependency_leaf() {
            Self::UnitList(refusal) => refusal.cause(),
            Self::Source(diagnostic) => Some(diagnostic.cause.as_str()),
            Self::Forms { failure, .. }
                if matches!(
                    &failure.cause,
                    FormsCause::NoDispatchEntry { .. } | FormsCause::UnrepresentedConstruct { .. }
                ) =>
            {
                Some("not-yet-implemented")
            }
            Self::SourceDiagnostics { diagnostics } => Some(diagnostics.first()?.cause.as_str()),
            Self::Check { refusals } => refusals.head().refusal.cause.cause(),
            Self::Assembly { refusal, .. } => refusal
                .errors
                .first()
                .map(|error| error.cause.catalog_code().cause()),
            Self::Profile { refusals, .. } => refusals.first().map(ProfileRefusal::cause),
            Self::Extension(refusal) => Some(refusal.cause().as_str()),
            Self::DependencyInput(refusal) => refusal.cause(),
            Self::Import { refusal, .. } => refusal.cause(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Link(refusal) => refusal.cause(),
            Self::Emit(refusal, _) => refusal.cause(),
            Self::Limit(limit) => Some(limit.kind().catalog_cause()),
            Self::Intake { refusal, .. } => refusal.cause.cause(),
            Self::Forms { .. }
            | Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::Omitted(_) => None,
        }
    }

    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` refusal says is missing, `None`
    /// for every other refusal.
    #[implements("FR-356-AC-14")]
    pub fn selection(&self) -> Option<MissingSelection> {
        match self.dependency_leaf() {
            Self::UnitList(UnitListRefusal::SiblingImport { .. }) => {
                Some(MissingSelection::SiblingUnit)
            }
            Self::Intake { refusal, .. } => match &refusal.cause {
                UnitIntakeCause::Refused(refusals) => {
                    MissingSelection::of_model_refusal(&refusals[0])
                }
                UnitIntakeCause::Limit(_) | UnitIntakeCause::Invariant => None,
            },
            Self::Extension(refusal) if refusal.code() == Code::MissingImport => {
                Some(MissingSelection::ExtensionDefinition)
            }
            Self::Assembly { refusal, .. } => refusal
                .errors
                .first()
                .and_then(|error| MissingSelection::of_assembly_cause(&error.cause)),
            Self::Import {
                refusal: ImportRefusal::MissingSelection { .. },
                ..
            } => Some(MissingSelection::Library),
            _ => None,
        }
    }

    /// The typed fields of a reached limit this refusal reports: a stage
    /// limit's `kind`, `bound`, `actual` and `setting`, or a caller-budget
    /// ceiling's record: the intake size record, or a denied charge's `setting`,
    /// `limit`, `actual` and retained charge (FR-255 Behavior 1). `None`
    /// for a refusal that is no limit.
    #[implements("FR-356-AC-14")]
    pub fn fields(&self) -> Option<std::collections::BTreeMap<&'static str, String>> {
        match self.dependency_leaf() {
            Self::Limit(limit) => limit.catalog_fields(),
            Self::Intake { refusal, .. } => {
                refusal.cause.denial().map(|denial| denial.catalog_fields())
            }
            // FR-302: a family that stopped on a caller-budget ceiling
            // reports its retained charge.
            Self::Check { refusals } => {
                let mut fields = refusals
                    .head()
                    .refusal
                    .cause
                    .type_check_fields()
                    .or_else(|| {
                        refusals
                            .iter()
                            .find_map(|refusal| match refusal.cause.unwrapped() {
                                CheckCause::DispatchLink(cause) => {
                                    cause.denial.as_ref().map(|denial| denial.catalog_fields())
                                }
                                _ => None,
                            })
                    })
                    .unwrap_or_default();
                // FR-366: a refusal in a type-level invariant names the
                // clause and the `TypeDefinition.clauses[k]` member it is at,
                // since its location is a bare expression.
                if let Some(refusal) = refusals.iter().find_map(|refusal| match &*refusal.cause {
                    CheckCause::TypeInvariant(refusal) => Some(refusal),
                    _ => None,
                }) {
                    fields.insert("clause", refusal.clause.node.clone());
                    fields.insert("member", refusal.member().to_string());
                }
                (!fields.is_empty()).then_some(fields)
            }
            _ => None,
        }
    }

    /// The stage that refused.
    #[implements("FR-356-AC-14")]
    pub fn stage(&self) -> SpineStage {
        match self.dependency_leaf() {
            Self::UnitList(_) => SpineStage::Intake,
            Self::Source(_) | Self::SourceDiagnostics { .. } => SpineStage::Source,
            Self::Forms { .. } => SpineStage::Forms,
            Self::Intake { refusal, .. }
                if refusal.cause.cause() == Some(MISSING_SELECTION_CAUSE) =>
            {
                SpineStage::Compile
            }
            Self::Intake { .. }
            | Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::DependencyInput(_)
            | Self::Import { .. } => SpineStage::Intake,
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Assembly { .. } | Self::Profile { .. } | Self::Extension(_) => {
                SpineStage::Assembly
            }
            Self::Check { .. } => SpineStage::Check,
            Self::Link(_) | Self::Emit(..) | Self::Omitted(_) => SpineStage::Emit,
            Self::Limit(limit) => match limit.setting() {
                // Formatting, rendering, generation and backend prepare are never compile stages.
                Setting::FormatOutputBytes
                | Setting::GenerateOutputBytes
                | Setting::GenerateWorkUnits
                | Setting::ExportOutputBytes
                | Setting::ExportNodes
                | Setting::ExportWorkUnits
                | Setting::ExportEvidenceMaxWallTime
                | Setting::ExportEvidenceMaxMemory
                | Setting::ExportEvidenceMaxOutput
                | Setting::ExportEvidenceMaxArtifact
                | Setting::RenderOutputBytes
                | Setting::PrepareCompileWorkUnits
                | Setting::PrepareCodeBytes => {
                    unreachable!(
                        "format, render, export and prepare limits are not compile refusals"
                    )
                }
                Setting::EmitOutputBytes
                | Setting::EmitUseLocationWorkUnits
                | Setting::EmitUseLocationStorage => SpineStage::Emit,
                Setting::S1InputBytes
                | Setting::S1Tokens
                | Setting::S1Nodes
                | Setting::S1WorkUnits
                | Setting::S1Diagnostics => SpineStage::Source,
                Setting::S3Nodes
                | Setting::S3InputBytes
                | Setting::S3WorkUnits
                | Setting::S3RationalBits
                | Setting::S3DecimalLiteralScale
                | Setting::S3DecimalLiteralScaleTotal => SpineStage::Check,
                Setting::S3DecimalScale
                | Setting::EnvironmentAncestorSteps
                | Setting::EnvironmentWorkUnits
                | Setting::IdentityInputBytes => SpineStage::Assembly,
                Setting::ModelDeclarationRecords
                | Setting::ModelSequenceMaximum
                | Setting::ModelDerivationFacts
                | Setting::ModelEffectiveDeclarations
                | Setting::ModelDispatchCandidates
                | Setting::ModelWorkUnits
                | Setting::ModelAncestorSteps
                | Setting::ModelFamilySteps
                | Setting::DependencyLibraries
                | Setting::DependencyImportEdges
                | Setting::DependencySourceBytes
                | Setting::LibraryDefinitions
                | Setting::LibraryDependencyEdges
                | Setting::LibraryArtifactBytes
                | Setting::LibrarySingleArtifactBytes
                | Setting::IntakeInputBytes
                | Setting::I2InputBytes
                | Setting::I2Nodes
                | Setting::I2Edges
                | Setting::I2Occurrences
                | Setting::I2Diagnostics
                | Setting::I2WorkUnits
                | Setting::I2NativeJoinStorage
                | Setting::I2ReadStorageBytes => SpineStage::Intake,
                // Limits of operations outside the front-end compile: no
                // front-end refusal carries one, so they name no stage of it.
                // The `temporal_evidence.*` ceilings are of this kind: a
                // temporal evidence call reports them as `Incomplete` (FR-523),
                // and the spec gives them no compile stage (FR-255), so the
                // arm only completes this exhaustive match.
                Setting::AdmissionPopulationMembers
                | Setting::AdmissionWorkUnits
                | Setting::AdmissionAncestorSteps
                | Setting::ObservationInputBytes
                | Setting::ObservationObjects
                | Setting::ObservationValues
                | Setting::ReplayInputBytes
                | Setting::ExploreStates
                | Setting::ExploreTransitions
                | Setting::ModelCheckMaxStates
                | Setting::ModelCheckMaxTransitions
                | Setting::ModelCheckMaxAutomatonStates
                | Setting::ModelCheckWitnessSamples
                | Setting::ModelCheckMaxWalkSteps
                | Setting::ModelCheckMaxWitnessSet
                | Setting::ModelCheckMaxRelationTuples
                | Setting::ModelCheckMaxLiveInstances
                | Setting::ModelCheckMaxStoreBuffer
                | Setting::ModelCheckMaxMessages
                | Setting::ExpansionMaxCandidates
                | Setting::MonitorMaxWindowValues
                | Setting::MonitorRetainedPositions
                | Setting::MonitorRetainedIdentities
                | Setting::MonitorMaxActivations
                | Setting::MonitorPreparationWorkUnits
                | Setting::MonitorPreparationStorage
                | Setting::TemporalEvidenceFormulaNodes
                | Setting::TemporalEvidenceInstances
                | Setting::TemporalEvidencePositions
                | Setting::TemporalEvidenceValuations
                | Setting::TemporalEvidenceCaptures
                | Setting::TemporalEvidenceSupport
                | Setting::TemporalEvidenceHistorySpan
                | Setting::TemporalEvidenceEvaluationSteps
                | Setting::TemporalEvidenceLineage
                | Setting::TemporalEvidenceVisited
                | Setting::TemporalEvidenceRequestBytes
                | Setting::TemporalEvidenceResultBytes
                | Setting::TemporalEvidenceMemberBytes
                | Setting::InspectMaxViewEntries
                | Setting::SimulationMaxSteps
                | Setting::ExactProbMaxStates
                | Setting::ExactProbMaxTransitions
                | Setting::ExactProbMaxAutomatonStates
                | Setting::ExactProbMaxIterations
                | Setting::ExactProbPrecisionBits
                | Setting::ExactProbMaxPrecisionBits
                | Setting::ExactProbMaxRationalBits
                | Setting::ExactProbMaxPolicyIterations
                | Setting::ExactProbMaxWitnessPaths
                | Setting::ExactProbMaxClocks
                | Setting::ExactProbMaxClockScale
                | Setting::ExactProbMaxClockCap
                | Setting::StatisticalMaxSamples
                | Setting::StatisticalMaxDraws
                | Setting::StatisticalMaxCycleSteps
                | Setting::StatisticalMaxSampleSteps
                | Setting::ZoneCheckMaxSymbolicStates
                | Setting::ZoneCheckMaxSymbolicTransitions
                | Setting::ZoneCheckMaxAutomatonStates
                | Setting::ZoneCheckMaxZoneBytes
                | Setting::ZoneCheckMaxCheckWork
                | Setting::AnalysisRetainedBytes
                | Setting::CertificateCheckMaxCertificateEdges
                | Setting::CertificateCheckMaxCertificateBytes
                | Setting::CertificateCheckMaxWorkingBytes
                | Setting::CertificateCheckMaxRank
                | Setting::ScheduleMaxDemandPoints
                | Setting::HybridMaxSolverSteps
                | Setting::HybridMaxSolverTime
                | Setting::SmtEncodingMaxConstants
                | Setting::SmtEncodingMaxApplications
                | Setting::SmtEncodingMaxMonitorAtoms
                | Setting::SmtEncodingMaxMonitorStates
                | Setting::SmtEncodingMaxCandidates
                | Setting::SmtEncodingMaxScriptBytes
                | Setting::SmtMaxSolverSteps
                | Setting::SmtMaxSolverTime
                | Setting::PlanSearchMaxStates
                | Setting::PlanSearchMaxWork
                | Setting::PlanSearchMaxCertificateEntries
                | Setting::PlanSearchMaxCheckWork
                | Setting::PlanSearchMaxStateKeyBytes
                | Setting::ProgressCoveredPositions => SpineStage::Emit,
            },
        }
    }

    /// The region of the unit this refusal concerns, when its stage records
    /// one.
    #[implements("FR-356-AC-14")]
    pub fn region(&self) -> Option<&SourceRegion> {
        match self.dependency_leaf() {
            Self::UnitList(refusal) => refusal.region(),
            Self::Source(diagnostic) => diagnostic.region.as_ref(),
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .first()
                .and_then(|diagnostic| diagnostic.region.as_ref()),
            Self::Forms { region, .. }
            | Self::Intake { region, .. }
            | Self::Profile { region, .. }
            | Self::Import { region, .. } => region.as_ref(),
            Self::Assembly { regions, .. } => regions.first().and_then(Option::as_ref),
            Self::Check { refusals } => refusals.first_region(),
            Self::Dependency { .. } => unreachable!("dependency_leaf removes dependency wrappers"),
            Self::Emit(_, region) => region.as_ref(),
            Self::Limit(limit) => match limit.locus() {
                Some(Locus::Region(region)) => Some(region),
                Some(_) | None => None,
            },
            Self::OperationClause { .. }
            | Self::TypeInvariant { .. }
            | Self::DependencyInput(_)
            | Self::Extension(_)
            | Self::Link(_)
            | Self::Omitted(_) => None,
        }
    }

    /// The offending parameter's own imported origin. An outer `Some`
    /// identifies this refusal even when the parameter has no origin.
    pub fn unbounded_parameter_origin(
        &self,
    ) -> Option<Option<&fsl_semantics::check::PlanParameterOrigin>> {
        let Self::Check { refusals } = self else {
            return None;
        };
        refusals.iter().find_map(|refusal| match &*refusal.cause {
            CheckCause::PlanUnboundedParameter { origin, .. } => Some(origin.as_deref()),
            _ => None,
        })
    }

    /// The first check cause's imported path, source identity and coordinates.
    /// An outer `Some` identifies an imported subject even without coordinates;
    /// absence must not be replaced with the selecting program's region.
    #[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
    pub fn imported_check_origin(
        &self,
    ) -> Option<Option<(&str, &str, fsl_foundation::SourceCoordinates)>> {
        let Self::Check { refusals } = self else {
            return None;
        };
        checked_imported_origin(&refusals.head().refusal)
    }

    /// Project every retained cause as an outcome diagnostic in source or
    /// intake, assembly or checker order.
    #[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
    pub fn outcome_diagnostics(&self) -> Vec<crate::outcome::OutcomeDiagnostic> {
        use crate::outcome::{OutcomeDiagnostic, OutcomeLocus};

        match self {
            Self::SourceDiagnostics { diagnostics } => diagnostics
                .iter()
                .map(OutcomeDiagnostic::from_source_diagnostic)
                .collect(),
            Self::Intake { refusal, region } => match &refusal.cause {
                UnitIntakeCause::Refused(refusals) => refusals
                    .iter()
                    .map(|entry| {
                        OutcomeDiagnostic::new(
                            Some(entry.cause.as_str()),
                            entry.code.as_str(),
                            region
                                .as_ref()
                                .map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
                            intake_entry_message(&refusal.alias, entry),
                        )
                        .with_selection(MissingSelection::of_model_refusal(entry))
                    })
                    .collect(),
                _ => vec![OutcomeDiagnostic::from_compile_refusal(self)],
            },
            Self::Assembly { refusal, regions } => refusal
                .errors
                .iter()
                .enumerate()
                .map(|(index, error)| {
                    OutcomeDiagnostic::new(
                        Some(error.cause.catalog_code().cause()),
                        error.cause.code().as_str(),
                        regions
                            .get(index)
                            .and_then(Option::as_ref)
                            .map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
                        assembly_error_message(&error.cause),
                    )
                    .with_selection(MissingSelection::of_assembly_cause(&error.cause))
                })
                .collect(),
            Self::Check { refusals }
                if refusals.len() > 1
                    || refusals
                        .iter()
                        .any(|refusal| checked_imported_origin(refusal).is_some()) =>
            {
                refusals
                    .iter()
                    .map(|located| checked_diagnostic(&located.refusal, located.region.as_ref()))
                    .collect()
            }
            _ => vec![OutcomeDiagnostic::from_compile_refusal(self)],
        }
    }

    /// Whether this refusal is closure-level (ADR-015 D-1): the top-level
    /// compile reports it unwrapped, wherever in the closure it arose.
    fn is_closure_level(&self) -> bool {
        matches!(
            self,
            Self::DependencyInput(_)
                | Self::Import {
                    refusal: ImportRefusal::Cycle { .. },
                    ..
                }
        )
    }
}

/// FR-480's pre-S3 refusal from validating a supplied source-unit list.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UnitListRefusal {
    /// The package supplied no source units.
    #[error("invalid_package/invalid-value: a source-unit list must not be empty")]
    Empty,
    /// Two request positions name the same source owner.
    #[error(
        "invalid_package/conflicting-definition: source units at positions {first} and {second} share owner {authority}/{identity}"
    )]
    DuplicateOwner {
        /// Earlier request position.
        first: usize,
        /// Later request position.
        second: usize,
        /// Shared authority.
        authority: String,
        /// Shared identity.
        identity: String,
    },
    /// A supplied library source has the owner of a source unit.
    #[error(
        "invalid_package/conflicting-definition: library {library} shares source owner {authority}/{identity} with unit {unit}"
    )]
    LibraryOwner {
        /// Request position of the unit.
        unit: usize,
        /// Supplied library identity.
        library: String,
        /// Shared authority.
        authority: String,
        /// Shared identity.
        identity: String,
    },
    /// Unit headers disagree on language, edition, or ordered profile identities.
    #[error(
        "invalid_package/conflicting-definition: headers of {first_unit:?} ({first_header:?}) and {second_unit:?} ({second_header:?}) differ"
    )]
    HeaderConflict {
        /// Identity of the first unit.
        first_unit: Box<SourceIdentity>,
        /// Header span in the first unit.
        first_header: Span,
        /// Identity of the conflicting unit.
        second_unit: Box<SourceIdentity>,
        /// Header span in the conflicting unit.
        second_header: Span,
        /// Region of the conflicting unit's header.
        region: Option<SourceRegion>,
    },
    /// A native declaration name is repeated across distinct units.
    #[error(
        "ambiguous_declaration/ambiguous-name: `{name}` is declared at unit {first_unit:?} ({first_span:?}) and unit {second_unit:?} ({second_span:?})"
    )]
    DuplicateName {
        /// The repeated declared spelling.
        name: String,
        /// Identity of the unit holding the first declaration.
        first_unit: Box<SourceIdentity>,
        /// Span of the first declaration in its source.
        first_span: Span,
        /// Identity of the unit holding the later declaration.
        second_unit: Box<SourceIdentity>,
        /// Span of the later declaration in its source.
        second_span: Span,
    },
    /// An import names another supplied unit instead of a library.
    #[error(
        "missing_import/missing-selection: import `{identity}` at {region:?} names sibling unit {unit:?} but no library is supplied"
    )]
    SiblingImport {
        /// The import identity that matches a sibling unit.
        identity: String,
        /// Identity of the sibling unit.
        unit: Box<SourceIdentity>,
        /// Region of the import identity in the importing unit.
        region: Option<SourceRegion>,
    },
}

impl UnitListRefusal {
    /// Catalog code for the refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::Empty
            | Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::HeaderConflict { .. } => Code::InvalidPackage,
            Self::DuplicateName { .. } => Code::AmbiguousDeclaration,
            Self::SiblingImport { .. } => Code::MissingImport,
        }
    }

    /// Catalog cause for the refusal.
    pub fn cause(&self) -> Option<&'static str> {
        Some(match self {
            Self::Empty => "invalid-value",
            Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::HeaderConflict { .. } => "conflicting-definition",
            Self::DuplicateName { .. } => "ambiguous-name",
            Self::SiblingImport { .. } => "missing-selection",
        })
    }

    /// Source region carried by a refusal, when it identifies an offending
    /// unit header or import.
    pub fn region(&self) -> Option<&SourceRegion> {
        match self {
            Self::HeaderConflict { region, .. } | Self::SiblingImport { region, .. } => {
                region.as_ref()
            }
            Self::Empty
            | Self::DuplicateOwner { .. }
            | Self::LibraryOwner { .. }
            | Self::DuplicateName { .. } => None,
        }
    }
}

/// The catalogued cause of a model whose package the request omits.
const MISSING_SELECTION_CAUSE: &str = "missing-selection";

/// The spine stage a [`CompileRefusal`] comes from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SpineStage {
    /// S1: `fsl_cst::parse`.
    Source,
    /// S2: `fsl_forms::build_unit`.
    Forms,
    /// I1: `model::intake::admit_unit`.
    Intake,
    /// A model the unit selects whose package the request does not supply.
    Compile,
    /// The FR-091 assembler.
    Assembly,
    /// S3: `PackageDeclarations::check`.
    Check,
    /// S4: the v2 emitter.
    Emit,
}

impl SpineStage {
    /// The stage's name in the command-error envelope.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Source => "source",
            Self::Forms => "forms",
            Self::Intake => "intake",
            Self::Compile => "compile",
            Self::Assembly => "assembly",
            Self::Check => "check",
            Self::Emit => "emit",
        }
    }
}

/// A readable account of a kept operation clause's parse failure.
fn clause_text_message(failure: &ClauseTextRefusal) -> String {
    match failure {
        ClauseTextRefusal::Source(diagnostic) => diagnostic.message.clone(),
        ClauseTextRefusal::Forms(refusal) => forms_message(refusal),
        ClauseTextRefusal::NotOneExpression => "the text is not one expression".to_owned(),
    }
}

/// A readable account of an S2 failure.
fn forms_message(refusal: &FormsRefusal) -> String {
    match &refusal.cause {
        FormsCause::RecoveringCst => {
            "the source has a syntax error the parser recovered from".to_owned()
        }
        FormsCause::DiagnosedSource(code) => {
            format!("the source carries a {} diagnostic", code.as_str())
        }
        FormsCause::NoDispatchEntry {
            construct,
            text,
            declaration,
            ..
        }
        | FormsCause::UnrepresentedConstruct {
            construct,
            text,
            declaration,
            ..
        } => {
            let message = match construct {
                fsl_forms::ConstructKind::Declaration => {
                    format!("`{text}` declarations are not supported yet")
                }
            };
            if let Some(declaration) = declaration {
                format!("{message} (declaration {declaration})")
            } else {
                message
            }
        }
        FormsCause::UnexpectedShape { .. } => {
            "a node does not have the shape of its grammar rule".to_owned()
        }
    }
}

/// FR-763 messages lead with the source construct so the first words of the
/// diagnostic identify what the author needs to change.
fn forms_refusal_message(refusal: &FormsRefusal) -> String {
    forms_message(refusal)
}

/// A readable account of an I1 refusal.
pub(crate) fn intake_message(cause: &UnitIntakeCause) -> String {
    match cause {
        UnitIntakeCause::Refused(refusals) => refusals
            .iter()
            .map(|entry| {
                format!(
                    "{} ({}): {}",
                    entry.code.as_str(),
                    entry.cause.as_str(),
                    entry.detail
                )
            })
            .collect::<Vec<_>>()
            .join("\n"),
        UnitIntakeCause::Invariant => "the record reader refused with no refusal".to_owned(),
        UnitIntakeCause::Limit(incomplete) => format!(
            "model normalization reached its `{}` limit ({})",
            incomplete.limit_kind.as_str(),
            incomplete.limit
        ),
    }
}

fn intake_entry_message(
    alias: &str,
    entry: &fsl_semantics::model::normalize::ModelRefusal,
) -> String {
    format!(
        "domain package intake refused `model {alias}`: {} ({}): {}",
        entry.code.as_str(),
        entry.cause.as_str(),
        entry.detail
    )
}

fn intake_refusal_message(refusal: &UnitIntakeRefusal) -> String {
    match &refusal.cause {
        UnitIntakeCause::Refused(entries) => entries
            .iter()
            .map(|entry| intake_entry_message(&refusal.alias, entry))
            .collect::<Vec<_>>()
            .join("\n"),
        cause => format!(
            "domain package intake refused `model {}`: {}",
            refusal.alias,
            intake_message(cause)
        ),
    }
}

/// A readable account of every assembler error in assembly order.
fn assembly_message(refusal: &AssemblyRefusal) -> String {
    if refusal.errors.is_empty() {
        return "no error recorded".to_owned();
    }
    refusal
        .errors
        .iter()
        .map(|error| assembly_error_message(&error.cause))
        .collect::<Vec<_>>()
        .join("\n")
}

fn assembly_error_message(cause: &AssemblyCause) -> String {
    match cause {
        AssemblyCause::Profile(refusal) => refusal.message(),
        AssemblyCause::EmptyUnitList => "the package has no source units".to_owned(),
        AssemblyCause::UnresolvedTypeName { name } => format!("no declaration is named `{name}`"),
        AssemblyCause::UnresolvedUnitName { name, packages } => {
            if packages.is_empty() {
                format!("no unit is named `{name}`")
            } else {
                let spellings = packages
                    .iter()
                    .map(|package| format!("`{package}`"))
                    .collect::<Vec<_>>()
                    .join(", ");
                format!(
                    "no unit of this unit is named `{name}`; the selected packages {spellings} each declare one, reached as `Alias::{name}`"
                )
            }
        }
        AssemblyCause::ImportedTypeName { name } => {
            format!("`{name}` names an imported declaration, which stands only as a callee")
        }
        AssemblyCause::AmbiguousTypeName { name, .. } => {
            format!("`{name}` names more than one candidate")
        }
        AssemblyCause::IllFormedBounds(_) => "a type's declared bounds are ill-formed".to_owned(),
        AssemblyCause::AliasCycle { edges } => format!(
            "the alias `{}` reaches itself",
            edges.first().map_or("", |(alias, _)| alias.as_str())
        ),
        AssemblyCause::UndeclaredAlias { alias } => {
            format!("`using {alias}` names no profile selection")
        }
        AssemblyCause::DuplicateAlias { alias, .. } => {
            format!("the selection alias `{alias}` is declared more than once")
        }
        AssemblyCause::InvalidTypeDeclaration(_) => {
            "the records and tuples are not an admitted declaration set".to_owned()
        }
        AssemblyCause::IdentityAllocation { requested } => {
            format!("an identity preimage could not reserve {requested} bytes of memory")
        }
        AssemblyCause::StorageAllocation { requested, unit } => format!(
            "the type registry could not reserve {requested} {} of storage",
            match unit {
                StorageUnit::Bytes => "bytes",
                StorageUnit::AdditionalElements => "additional elements",
            }
        ),
        AssemblyCause::StorageCapacity { requested, unit } => format!(
            "the type registry could not represent a reservation of {requested} {}",
            match unit {
                StorageUnit::Bytes => "bytes",
                StorageUnit::AdditionalElements => "additional elements",
            }
        ),
        AssemblyCause::TypeLimit(limit) | AssemblyCause::IdentityLimit(limit) => format!(
            "{} (bound {}, reached {})",
            limit.kind().catalog_cause(),
            limit.configured_bound(),
            limit.actual()
        ),
        AssemblyCause::Handle(_) => "a declared type's handle could not be encoded".to_owned(),
        AssemblyCause::DuplicateEnumMember {
            enumeration, case, ..
        } => format!("the enum `{enumeration}` declares the case `{case}` more than once"),
        AssemblyCause::DuplicateQuantityName { name, .. } => {
            format!("the dimension or unit `{name}` is declared more than once")
        }
        AssemblyCause::UnresolvedQuantityName { name } => {
            format!("no dimension or unit is named `{name}`")
        }
        AssemblyCause::UnresolvedDimensionTerm { dimension, term } => {
            format!("dimension `{dimension}` names undeclared term `{term}`")
        }
        AssemblyCause::UnanchoredBaseDimension { dimension, unit } => {
            format!("the base dimension `{dimension}` of unit `{unit}` has no unit")
        }
        AssemblyCause::UnresolvedModelQuantityType {
            name,
            member_identity,
            member_path,
        } => format!(
            "model member `{member_identity}` has {member_path} naming undeclared unit `{name}`"
        ),
        AssemblyCause::QuantityCycle { .. } => "a dimension or unit reaches itself".to_owned(),
        AssemblyCause::ZeroDenominator => "an exact number has a zero denominator".to_owned(),
        AssemblyCause::DecimalScaleLimit(limit) => format!(
            "a decimal scale is above the bound {} (reached {}); raise `{}`",
            limit.configured_bound(),
            limit.actual(),
            limit.setting()
        ),
        AssemblyCause::DimensionEquivalence { retained, .. } => {
            format!(
                "the dimension equivalence is not admissible at {}",
                retained
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        AssemblyCause::UnitGraphTopology { retained, .. } => {
            format!(
                "the unit graph is not admissible at {}",
                retained
                    .iter()
                    .map(|value| match value {
                        TopologyRetained::Unit { name, .. }
                        | TopologyRetained::Dimension { name, .. }
                        | TopologyRetained::TargetName(name) => name.clone(),
                        TopologyRetained::Scale(value) => value.to_string(),
                        TopologyRetained::Offset(value) => value.to_string(),
                        TopologyRetained::Edge { from, to } => format!("{from} -> {to}"),
                    })
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }
        AssemblyCause::NominalAdmission(_) => {
            "an enum declaration could not be admitted".to_owned()
        }
        AssemblyCause::DimensionClassProjection(refusal) => {
            format!("admitted dimension classes could not be projected: {refusal}")
        }
        AssemblyCause::UnsuppliedImport { identity } => {
            format!("`import \"{identity}\"` names a library no dependency input supplies")
        }
        AssemblyCause::UnadmittedModel { alias } => {
            format!("`model {alias}` names no admitted domain package")
        }
        AssemblyCause::UnsupportedModelMember { alias, node } => format!(
            "the domain package of `model {alias}` declares `{node}`, which no type environment \
             entry represents yet"
        ),
        AssemblyCause::SourceObject(fault) => match fault {
            SourceObjectFault::NotAnObjectType { name } => {
                format!("`{name}` is not a source object type")
            }
            SourceObjectFault::NotAReference { name } => {
                format!("`{name}` is not a reference the operation can delete")
            }
            SourceObjectFault::MissingMember { name } => {
                format!("no field or operation `{name}` is declared or inherited here")
            }
            SourceObjectFault::SupertypeCycle { edges } => format!(
                "the object type `{}` is its own supertype",
                edges.first().map_or("", |(subtype, _)| subtype.as_str())
            ),
            SourceObjectFault::ModelAliasAsType { alias } => format!(
                "`{alias}` is a model alias; a context names `{alias}::Type` or a source type"
            ),
            SourceObjectFault::Normalization(refusal) => refusal.detail.clone(),
            SourceObjectFault::Limit(_) => {
                "normalizing the source object types reached a limit".to_owned()
            }
            SourceObjectFault::UnsupportedType => {
                "a source object member's type is not supported yet".to_owned()
            }
        },
        AssemblyCause::ModelType { alias, node } => {
            format!("the domain package of `model {alias}` has no effective type for `{node}`")
        }
        AssemblyCause::UnresolvedOperation { context, operation } => {
            format!("`{context}` has no operation `{operation}`")
        }
        AssemblyCause::UnresolvedTerminalModel { alias } => {
            format!("`terminal ... on {alias}` names no `model` declaration of the unit")
        }
        AssemblyCause::UnresolvedTerminalState { model } => {
            format!("`terminal when` on `{model}`: the model declares no population to range over")
        }
        AssemblyCause::AmbiguousTerminalState { model } => format!(
            "`terminal when` on `{model}`: the model's populations range over more than one \
             object type"
        ),
        AssemblyCause::AmbiguousTerminal { model, spans } => {
            format!("{} `terminal` declarations are on `{model}`", spans.len())
        }
        AssemblyCause::AmbiguousOperation { context, operation } => {
            format!("`{context}` inherits more than one operation `{operation}`")
        }
        AssemblyCause::DuplicateOperationBody { operation, bodies } => format!(
            "{} operation-body declarations resolve to the operation `{}`",
            bodies.len(),
            operation.node
        ),
        AssemblyCause::OverNotObjectType { claim } => {
            format!("the `over` type of state-graph claim `{claim}` is not an object type")
        }
        AssemblyCause::DuplicateStateGraphClaim { name, .. } => {
            format!("a second state-graph claim is named `{name}`")
        }
        AssemblyCause::UnresolvedPopulationBound { name } => {
            format!("`bound` names `{name}`, which no declaration resolves")
        }
        AssemblyCause::AmbiguousPopulationBound { name, spans } => {
            format!("{} `bound` declarations share `{name}`", spans.len())
        }
        AssemblyCause::AmbiguousPopulation {
            context,
            populations,
        } => format!(
            "`{context}` is a member type of more than one population: {}",
            populations
                .iter()
                .map(|population| population.node.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        AssemblyCause::UnsupportedLayerForm { layer, form } => format!(
            "{} is not an admitted form of `{}`",
            form.refusal_cause(),
            layer.identity()
        ),
        AssemblyCause::UnselectedModelConstruct(gate) => format!(
            "a {} needs the header profile `{}`",
            gate.family.as_str(),
            gate.required_layer().identity()
        ),
        AssemblyCause::TimedNotChecked(construct) => {
            format!("{} builds but is not checked yet", construct.description())
        }
    }
}

/// Render a proved interval for a checker diagnostic.
fn interval_source(interval: &ProvedInterval) -> String {
    let lower = interval
        .lower
        .as_ref()
        .map_or_else(|| "-inf".to_owned(), ToString::to_string);
    let upper = interval
        .upper
        .as_ref()
        .map_or_else(|| "+inf".to_owned(), ToString::to_string);
    format!("[{lower}, {upper}]")
}

/// A readable account of every checker refusal, in check order.
fn check_message<'a>(refusals: impl IntoIterator<Item = &'a SemanticCheckRefusal>) -> String {
    let messages: Vec<_> = refusals.into_iter().map(check_message_one).collect();
    if messages.is_empty() {
        return "no refusal recorded".to_owned();
    }
    messages.join("\n")
}

#[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
fn checked_imported_origin(
    refusal: &SemanticCheckRefusal,
) -> Option<Option<(&str, &str, fsl_foundation::SourceCoordinates)>> {
    use fsl_semantics::model::refusal::ModelRefusalCause;

    match &*refusal.cause {
        CheckCause::PlanUnboundedParameter { origin, .. } => Some(
            origin
                .as_ref()
                .map(|origin| (origin.path.as_str(), origin.artifact.as_str(), origin.span)),
        ),
        CheckCause::ModelConformance(failure)
            if matches!(
                failure.cause,
                ModelRefusalCause::SubsettingType { .. }
                    | ModelRefusalCause::VarianceResult
                    | ModelRefusalCause::MultiplicityNarrowing { .. }
                    | ModelRefusalCause::TypeMismatch
                    | ModelRefusalCause::VarianceParameter { .. }
                    | ModelRefusalCause::EffectEscape { .. }
            ) =>
        {
            Some(
                failure
                    .member_origin
                    .as_ref()
                    .and_then(fsl_semantics::check::imported_source_location),
            )
        }
        _ => None,
    }
}

#[implements("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4")]
fn checked_diagnostic(
    refusal: &SemanticCheckRefusal,
    region: Option<&SourceRegion>,
) -> crate::outcome::OutcomeDiagnostic {
    use crate::outcome::{OutcomeDiagnostic, OutcomeLocus};
    let locus = match checked_imported_origin(refusal) {
        Some(origin) => origin.map(|(path, identity, span)| OutcomeLocus::ImportedLocated {
            file: path.to_owned(),
            source_identity: identity.to_owned(),
            span,
        }),
        None => region.map(|region| OutcomeLocus::from(&Locus::Region(region.clone()))),
    };
    OutcomeDiagnostic::new(
        refusal.cause.cause(),
        refusal.cause.code().as_str(),
        locus,
        check_message_one(refusal),
    )
}

fn check_message_one(first: &SemanticCheckRefusal) -> String {
    let mut message = first.cause.code().as_str().to_owned();
    if let Some(cause) = first.cause.cause() {
        message = format!("{message} ({cause})");
    }
    if let CheckCause::TypeInvariant(refusal) = &*first.cause {
        message = format!(
            "{message}: the invariant `{}` at {}",
            refusal.clause.node,
            refusal.member()
        );
    }
    match &*first.cause {
        CheckCause::NullExpression => {
            message = format!(
                "{message}: `null` is only a record field's explicit-null state; \
                 use `none` or `absent` for an empty option"
            );
        }
        CheckCause::EmptyPackage {
            package_name,
            sources,
        } => {
            let identities = sources
                .iter()
                .map(|source| format!("{}:{}", source.authority(), source.identity()))
                .collect::<Vec<_>>()
                .join(", ");
            message = format!(
                "{message}: checked package `{package_name}` needs at least one declaration that has a node; a type alias has none (sources: {identities})"
            );
        }
        CheckCause::OperandTypeMismatch {
            operator,
            left_type,
            right_type,
        } => {
            let operator = match operator {
                fsl_forms::BinaryOperator::Add => "+",
                fsl_forms::BinaryOperator::Subtract => "-",
                fsl_forms::BinaryOperator::Multiply => "*",
                fsl_forms::BinaryOperator::Divide => "/",
                fsl_forms::BinaryOperator::IntegerDiv => "div",
                fsl_forms::BinaryOperator::IntegerRem => "rem",
                fsl_forms::BinaryOperator::IntegerMod => "mod",
                fsl_forms::BinaryOperator::Equal => "=",
                fsl_forms::BinaryOperator::NotEqual => "!=",
                fsl_forms::BinaryOperator::Less => "<",
                fsl_forms::BinaryOperator::LessOrEqual => "<=",
                fsl_forms::BinaryOperator::Greater => ">",
                fsl_forms::BinaryOperator::GreaterOrEqual => ">=",
                fsl_forms::BinaryOperator::And => "and",
                fsl_forms::BinaryOperator::Or => "or",
                fsl_forms::BinaryOperator::Implies => "implies",
            };
            message = format!(
                "{message}: operator `{operator}` has operands of types `{}` and `{}`",
                value_type_source(left_type),
                value_type_source(right_type)
            );
        }
        CheckCause::StateGraph(cause) => {
            if let fsl_semantics::check::StateGraphCause::NotStateLayer {
                alias, identity, ..
            } = &**cause
            {
                message = format!(
                    "{message}: `using {alias}` selects `{identity}`, which is not a state-bearing \
                     layer; a state-graph claim checks under a state-bearing layer profile"
                );
            }
            if let fsl_semantics::check::StateGraphCause::Predicate { cause, .. } = &**cause {
                if let CheckCause::LayerEquality {
                    selected, required, ..
                } = &**cause
                {
                    message = format!(
                        "{message}: equality under `{}` requires `{}`",
                        selected.identity(),
                        required.identity()
                    );
                }
            }
        }
        CheckCause::LayerEquality {
            selected, required, ..
        } => {
            message = format!(
                "{message}: equality under `{}` requires `{}`",
                selected.identity(),
                required.identity()
            );
        }
        CheckCause::MissingName(name)
        | CheckCause::AmbiguousName { name, .. }
        | CheckCause::ClockReadingCall(name) => {
            message = format!("{message}: `{name}`");
        }
        CheckCause::PlanUnsupported { form, .. } => {
            message = format!("{message}: {form}");
        }
        CheckCause::PlanUnboundedParameter {
            operation,
            parameter,
            component,
            ..
        } => {
            message =
                format!("{message}: operation {operation} parameter {parameter}: {component}");
        }
        CheckCause::DuplicateClockDeclaration(collision) => {
            message = format!("{message}: {collision}");
        }
        CheckCause::AmbiguousClockDeclaration(ambiguity) => {
            message = format!("{message}: {ambiguity}");
        }
        CheckCause::PlanUnknownField { owner, field, .. }
        | CheckCause::UnknownField { owner, field, .. } => {
            message = format!("{message}: `{owner}` has no field `{field}`");
        }
        CheckCause::UndeclaredVariantCase { owner, case } => {
            message = format!("{message}: `{owner}` has no case `{case}`");
        }
        CheckCause::StateModel(refusal) => {
            if let CheckCause::UnknownField { owner, field, .. } = &refusal.cause {
                message = format!("{message}: `{owner}` has no field `{field}`");
            }
        }
        CheckCause::Hyper(cause)
            if matches!(
                cause.as_ref(),
                fsl_semantics::check::HyperCause::OutsideHyperClause
            ) =>
        {
            message = format!(
                "{message}: indexed reads using `@` are admitted only inside a `hyper` clause"
            );
        }
        // FR-104-AC-2: name the clause kind and, when the clause names one,
        // the operation `result` was written under.
        CheckCause::UnanchoredResult { clause, operation } => {
            let clause = match clause {
                Some(filament_semantic_value::temporal::StateClauseKind::Invariant) => {
                    "an invariant"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Constraint) => {
                    "a constraint"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Precondition) => {
                    "a precondition"
                }
                Some(filament_semantic_value::temporal::StateClauseKind::Postcondition) => {
                    "a postcondition of an operation with no result"
                }
                None => "no state clause",
            };
            message = match operation {
                Some(operation) => format!("{message}: {clause} of `{operation}`"),
                None => format!("{message}: {clause}"),
            };
        }
        // FR-113: name the anchor's failing segment or ambiguous/mismatched
        // name so a protocol refusal reads like a state clause's.
        CheckCause::ProtocolAnchor(cause) => {
            message = match cause.as_ref() {
                ProtocolAnchorCause::ObserveOnlyAction {
                    action, boundary, ..
                } => format!(
                    "{message}: `{action}` changes state behind observe-only boundary `{boundary}`"
                ),
                ProtocolAnchorCause::Missing { segment, .. } => {
                    format!("{message}: `{segment}`")
                }
                ProtocolAnchorCause::Ambiguous { name, .. } => {
                    format!("{message}: `{name}`")
                }
                ProtocolAnchorCause::WrongKind {
                    site,
                    actual,
                    admitted,
                    ..
                } => format!(
                    "{message}: `{site}` names a `{actual}`, not {}",
                    admitted.join(" or ")
                ),
                ProtocolAnchorCause::JoinFunctionMissing {
                    parallel, function, ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}`, but no function declaration resolves"
                ),
                ProtocolAnchorCause::RefusedDependency {
                    function,
                    refused_dependency,
                    ..
                } => format!(
                    "{message}: predicate `{function}` depends on refused protocol `{}` ({}/{})",
                    refused_dependency.declaration,
                    refused_dependency.code.as_str(),
                    refused_dependency.cause
                ),
                ProtocolAnchorCause::JoinFunctionKind {
                    parallel,
                    function,
                    kind,
                    ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}`, which resolves to a `{kind}`, not a function"
                ),
                ProtocolAnchorCause::JoinFunctionType {
                    parallel,
                    function,
                    expected_parameters,
                    actual_parameters,
                    expected_result,
                    actual_result,
                    ..
                } => format!(
                    "{message}: parallel `{parallel}` joins on predicate `{function}` with signature {} -> {}; expected {} -> {}",
                    signature_source(actual_parameters),
                    value_type_source(actual_result),
                    signature_source(expected_parameters),
                    value_type_source(expected_result),
                ),
                ProtocolAnchorCause::ChannelMismatch {
                    receive_channel,
                    send_channel,
                    ..
                } => format!(
                    "{message}: `receive` via `{receive_channel}` names a `send` via \
                     `{send_channel}`"
                ),
                ProtocolAnchorCause::Shadow { name, shadowed, .. } => {
                    let shadowed = match shadowed {
                        ShadowedDeclaration::ProfileAlias => "the unit's own profile alias",
                        ShadowedDeclaration::ModelAlias => "the unit's own model alias",
                        ShadowedDeclaration::Function => {
                            "a native function or predicate declaration"
                        }
                        ShadowedDeclaration::Type => "a native type declaration",
                        ShadowedDeclaration::Quantity => "a native dimension or unit declaration",
                        ShadowedDeclaration::Binder(_) => "another binder",
                    };
                    format!("{message}: `{name}` shadows {shadowed}")
                }
                ProtocolAnchorCause::MissingContract { entry, .. } => {
                    format!("{message}: `{entry}` names no state clause of the unit")
                }
                ProtocolAnchorCause::WrongContractAnchor {
                    entry,
                    attempt_anchor,
                    clause_anchor,
                    ..
                } => format!(
                    "{message}: `{entry}` names `{clause_anchor}`, not the attempt's own anchor \
                     `{attempt_anchor}`"
                ),
                ProtocolAnchorCause::Unimplemented {
                    name, construct, ..
                } => format!(
                    "{message}: `protocol {name}` holds a `{construct}`, which is not checked \
                     or emitted yet"
                ),
                ProtocolAnchorCause::MissingProfile { alias, .. } => {
                    format!("{message}: `using {alias}` names no profile selection of the unit")
                }
                ProtocolAnchorCause::WrongProfileKind {
                    alias,
                    selected,
                    required,
                    ..
                } => format!(
                    "{message}: `using {alias}` selects `{selected}`, which is not an admitted {required}"
                ),
                ProtocolAnchorCause::MissingRoleType { role, context, .. } => {
                    format!(
                        "{message}: role `{role}` is on `{context}`, which names no object type"
                    )
                }
                ProtocolAnchorCause::MissingRole { role, .. } => {
                    format!("{message}: `by {role}` names no role of the protocol")
                }
                ProtocolAnchorCause::BinderType { binder, fault, .. } => {
                    format!("{message}: binder `{binder}`'s type does not resolve ({fault:?})")
                }
                ProtocolAnchorCause::AttemptBinderRead {
                    binder,
                    expected_result,
                    actual_result,
                    ..
                } => format!(
                    "{message}: a read of attempt binder `{binder}` of type {actual_result:?}, operation result is {expected_result:?}"
                ),
                ProtocolAnchorCause::ChannelRole {
                    channel, end, name, ..
                } => format!(
                    "{message}: channel `{channel}` names `{name}` as its {end:?} role, which the \
                     protocol does not declare"
                ),
                ProtocolAnchorCause::ChannelType { channel, fault, .. } => {
                    format!(
                        "{message}: channel `{channel}`'s carried type does not resolve ({fault:?})"
                    )
                }
                ProtocolAnchorCause::ChannelCarriesObject { channel, name, .. } => format!(
                    "{message}: channel `{channel}` carries the object type `{name}`, not a message \
                     type"
                ),
                ProtocolAnchorCause::RoleModel { role, context, .. } => format!(
                    "{message}: role `{role}` is on `{context}`, which is not a type a role takes"
                ),
                ProtocolAnchorCause::ConnectionAdmission {
                    connection, detail, ..
                } => format!("{message}: connection {}: {}", connection.node, detail),
                ProtocolAnchorCause::JoinList {
                    parallel, fault, ..
                } => format!("{message}: the join of `{parallel}` is unsound ({fault:?})"),
                ProtocolAnchorCause::MemoryConflict {
                    outermost, nested, ..
                } => format!(
                    "{message}: `{nested}` declares a memory default other than its outermost \
                     `{outermost}`'s"
                ),
                ProtocolAnchorCause::WeakJoin {
                    parallel,
                    model,
                    policy,
                    ..
                } => format!(
                    "{message}: `{parallel}` declares `memory {}` and joins `{policy}`",
                    model.label()
                ),
                ProtocolAnchorCause::AccessOrdering {
                    attempt,
                    class,
                    ordering,
                    ..
                } => {
                    let kind = match class {
                        AccessClass::Load => "load",
                        AccessClass::Store => "store",
                        AccessClass::Rmw => "read-modify-write",
                        AccessClass::Local => "local",
                    };
                    match ordering {
                        Some(ordering) => format!(
                            "{message}: `{attempt}` is a {kind} access and takes no `{}` ordering",
                            ordering.label()
                        ),
                        None => format!(
                            "{message}: `{attempt}` is a {kind} access and needs an `ordering`"
                        ),
                    }
                }
                ProtocolAnchorCause::AccessShape {
                    attempt, locations, ..
                } => format!(
                    "{message}: `{attempt}` is not one memory access ({})",
                    locations.join(", ")
                ),
                ProtocolAnchorCause::NodeRole { node, name, .. } => {
                    format!("{message}: `{node}` names `{name}`, which is no role of the protocol")
                }
                ProtocolAnchorCause::MissingChannel { node, name, .. } => format!(
                    "{message}: `{node}` is written via `{name}`, which is no channel of the \
                     protocol"
                ),
                ProtocolAnchorCause::MissingChannelConnection { channel, name, .. } => format!(
                    "{message}: channel `{channel}` is written via `{name}`, which names no \
                     connection of the protocol"
                ),
                ProtocolAnchorCause::ChannelConnectionExport {
                    channel,
                    name,
                    required,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` uses `{name}`, which is a `{actual}`, not a \
                     `{required}`"
                ),
                ProtocolAnchorCause::ChannelPortRole { channel, role, .. } => format!(
                    "{message}: endpoint role `{role}` of channel `{channel}` is not bound to a Port"
                ),
                ProtocolAnchorCause::ChannelConnectionEnds {
                    channel,
                    connection,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` via connection `{connection}` resolves to \
                     ports {actual:?}, but the connection's directed ends are {expected:?}"
                ),
                ProtocolAnchorCause::ChannelConnectionCarries {
                    channel,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: channel `{channel}` carries {}, but its connection source Port \
                     requires {}",
                    value_type_source(actual),
                    value_type_source(expected)
                ),
                ProtocolAnchorCause::VariantType { repeat, .. } => format!(
                    "{message}: the variant of repeat `{repeat}` is neither an integer nor a \
                     tuple of integers"
                ),
                ProtocolAnchorCause::CarriesMismatch { channel, .. } => format!(
                    "{message}: the binder's type is not the type channel `{channel}` carries"
                ),
                ProtocolAnchorCause::ChannelDeliveryRange {
                    channel,
                    lower,
                    upper,
                    ..
                } => format!(
                    "{message}: channel `{channel}` delivers between {lower} and {upper}, \
                     the lower count above the upper"
                ),
                ProtocolAnchorCause::CausalCycle { nodes, .. } => format!(
                    "{message}: the causal edges form a cycle through {}",
                    nodes.join(", ")
                ),
                ProtocolAnchorCause::NoProgress { repeat, .. } => format!(
                    "{message}: the body of `repeat {repeat}` does not necessarily take a step"
                ),
                ProtocolAnchorCause::KeyClause { channel, cause, .. } => format!(
                    "{message}: the FIFO key of channel `{channel}` does not check ({})",
                    cause.cause().unwrap_or_default()
                ),
                ProtocolAnchorCause::KeyModelState { channel, .. } => {
                    format!("{message}: the FIFO key of channel `{channel}` reads model state")
                }
                ProtocolAnchorCause::KeyEquality {
                    channel,
                    operator,
                    key_text,
                    key_type,
                    ..
                } => format!(
                    "{message}: key type {} of channel {channel} is not FIFO-key-stable \
                     (key {operator} {key_text})",
                    value_type_source(key_type)
                ),
                ProtocolAnchorCause::SlotClause {
                    node, slot, cause, ..
                } => format!(
                    "{message}: the {slot:?} of `{node}` does not check ({})",
                    cause.cause().unwrap_or_default()
                ),
                ProtocolAnchorCause::SlotModelState { node, slot, .. } => {
                    format!("{message}: the {slot:?} of `{node}` reads model state")
                }
                ProtocolAnchorCause::WrongObservation {
                    node,
                    owner,
                    binder,
                    reason,
                    ..
                } => format!(
                    "{message}: `{node}` reads `{binder}`, which is no listed fact of `{owner}` \
                     ({})",
                    reason.identifier()
                ),
                ProtocolAnchorCause::Exhaustiveness { choice, failed, .. } => format!(
                    "{message}: the guards of `choice {choice}` are not exhaustive and exclusive \
                     ({})",
                    failed
                        .iter()
                        .map(|fault| fault.identifier())
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                ProtocolAnchorCause::AwaitedForm {
                    node, event, form, ..
                } => format!(
                    "{message}: `await {node}` matches `{form} {event}`; an await matches a \
                     receive, an effect or an event"
                ),
                ProtocolAnchorCause::AwaitWindow { node, .. } => format!(
                    "{message}: the `within` of `await {node}` is not a closed interval with \
                     lower <= upper"
                ),
                ProtocolAnchorCause::MissingTemporalProfile {
                    construct, node, ..
                } => format!(
                    "{message}: `{construct} {node}` reads a clock, but the unit selects no \
                     temporal profile"
                ),
                ProtocolAnchorCause::RoleMax { role, actual, .. } => format!(
                    "{message}: replicated role `{role}` allows at most {actual} live instances; \
                     at least 1 is required"
                ),
                ProtocolAnchorCause::RepeatMaxConflict { repeat, .. } => format!(
                    "{message}: post-test repeat `{repeat}` must allow its unconditional first iteration"
                ),
                ProtocolAnchorCause::MissingRolePopulation {
                    role, population, ..
                } => format!(
                    "{message}: replicated role `{role}` is drawn from `{population}`, which is \
                     no population of the package that declares its type"
                ),
                ProtocolAnchorCause::RolePopulationType {
                    role, population, ..
                } => format!(
                    "{message}: replicated role `{role}` is drawn from `{population}`, whose \
                     element type is not the role's type"
                ),
                ProtocolAnchorCause::MissingRelationship { name, .. } => {
                    format!("{message}: `{name}` names no export of a selected model")
                }
                ProtocolAnchorCause::RelationshipExport { name, actual, .. } => {
                    format!("{message}: `{name}` names a {actual}, not a relationship")
                }
                ProtocolAnchorCause::MissingRelated { node, name, .. } => format!(
                    "{message}: `{node}` is related by `{name}`, which is no relationship of the \
                     protocol"
                ),
                ProtocolAnchorCause::RelatedConnection {
                    name,
                    message: detail,
                    ..
                } => format!(
                    "{message}: `{name}` names a Connection, which cannot be used in `related by`; \
                     {detail}"
                ),
                ProtocolAnchorCause::RelatedEnd {
                    relationship, end, ..
                } => format!(
                    "{message}: the {} end of `related by {relationship}` is not of the \
                     relationship end's type",
                    end.identifier()
                ),
                ProtocolAnchorCause::MissingRequirement { name, .. } => {
                    format!(
                        "{message}: `requires temporal {name}` names no declaration of the unit"
                    )
                }
                ProtocolAnchorCause::RequirementKind { name, kind, .. } => format!(
                    "{message}: `requires temporal {name}` names a {kind}, not a temporal clause"
                ),
                ProtocolAnchorCause::RequirementCycle {
                    protocol, temporal, ..
                } => format!(
                    "{message}: `requires temporal {temporal}` reaches `protocol {protocol}` again"
                ),
            };
        }
        CheckCause::Unproved(Obligation::Range {
            required,
            proved,
            operand,
        }) if operand.text().is_some() => {
            message = format!(
                "{message}: `{}` must lie in {} but is proved only in {}",
                operand.text().unwrap_or_default(),
                interval_source(required),
                interval_source(proved)
            );
        }
        CheckCause::Extension(cause) => {
            message = match cause.as_ref() {
                ExtensionCause::TypeMismatch {
                    clause,
                    expected,
                    actual,
                    ..
                } => format!(
                    "{message}: clause `{clause}` is checked against `{expected}` but its value is `{actual}`"
                ),
                ExtensionCause::AmbiguousName { name, .. } => {
                    format!("{message}: `{name}` names an extension form and another declaration")
                }
                ExtensionCause::Cycle { cycle, .. } => {
                    format!(
                        "{message}: the forms {} reach themselves",
                        cycle.join(" -> ")
                    )
                }
                ExtensionCause::UnheldKeyword { keyword, .. } => {
                    format!(
                        "{message}: `{keyword}` is the leading keyword of no selected extension"
                    )
                }
                ExtensionCause::ClauseOrder {
                    found, expected, ..
                } => format!(
                    "{message}: found {}, expected {}",
                    found
                        .as_deref()
                        .map_or("no clause".to_owned(), |name| format!("clause `{name}`")),
                    expected
                        .as_deref()
                        .map_or("no further clause".to_owned(), |name| format!(
                            "clause `{name}`"
                        )),
                ),
            };
        }
        CheckCause::Abstraction(refusal) => {
            message = format!("{message}: in an `abstraction` declaration: {refusal:?}");
        }
        CheckCause::Hybrid(cause) => {
            message = format!("{message}: in a hybrid model or temporal claim: {cause:?}");
        }
        CheckCause::TerminalWithoutObjectType { name, .. } => {
            message = format!("{message}: `terminal {name}` is on a model with no object type");
        }
        CheckCause::RefinementNotEmitted { name, .. } => {
            message = format!("{message}: `refinement {name}` checks but is not emitted yet");
        }
        CheckCause::Refinement(refusal) => {
            let detail = match &refusal.cause {
                RefinementCause::Unresolved { name, .. } => {
                    format!("the refinement refers to unresolved name `{name}`")
                }
                RefinementCause::MissingRow {
                    class: RowClass::Step,
                    name,
                } => format!("the refinement has no step row for `{name}`"),
                RefinementCause::MissingRow {
                    class: RowClass::Object,
                    name,
                } => format!("the refinement has no object row for `{name}`"),
                RefinementCause::MissingRow {
                    class: RowClass::Population,
                    name,
                } => format!("the refinement has no population row for `{name}`"),
                _ => format!("in `refinement {}`", refusal.refinement),
            };
            message = format!("{message}: {detail}");
        }
        CheckCause::TimedNotChecked { construct, .. } => {
            message = format!("{message}: {} is not checked yet", construct.description());
        }
        // FR-185, FR-186: name what the `Probabilistic` check refused.
        CheckCause::Probabilistic(cause) => {
            message = match cause.as_ref() {
                ProbabilisticCause::InvalidWeight { owner, .. } => {
                    format!(
                        "{message}: {owner:?} has a weight that is not a positive exact rational"
                    )
                }
                ProbabilisticCause::ZeroDenominator { .. } => {
                    format!("{message}: a rational has the denominator 0")
                }
                ProbabilisticCause::RepeatedSupportValue {
                    operation,
                    parameter,
                    ..
                } => format!(
                    "{message}: `{operation}({parameter})` lists a value twice in its distribution"
                ),
                ProbabilisticCause::DuplicateDistribution {
                    operation,
                    parameter,
                    ..
                } => format!("{message}: `{operation}({parameter})` already has a distribution"),
                ProbabilisticCause::DuplicateWeight {
                    workload,
                    operation,
                    ..
                } => format!("{message}: workload `{workload}` weights `{operation}` twice"),
                ProbabilisticCause::DuplicateReward {
                    reward, operation, ..
                } => format!("{message}: reward `{reward}` is already declared on `{operation}`"),
                ProbabilisticCause::InvalidDelay {
                    operation, fault, ..
                } => format!("{message}: the delay of `{operation}` is malformed ({fault:?})"),
                ProbabilisticCause::DelayOnUntimedModel { operation, .. } => format!(
                    "{message}: `{operation}` has a delay, but its model is not `time dense`"
                ),
                ProbabilisticCause::QuantileOverFraction { claim, .. } => format!(
                    "{message}: claim `{claim}` takes a quantile of a fraction, which has none"
                ),
                ProbabilisticCause::StateReadInReward {
                    reward, operation, ..
                } => format!(
                    "{message}: reward `{reward}` on `{operation}` reads state or an ambient value"
                ),
                ProbabilisticCause::NegativeReward {
                    reward,
                    operation,
                    arguments,
                } => format!(
                    "{message}: reward `{reward}` on `{operation}` is negative for arguments {arguments:?}"
                ),
                ProbabilisticCause::QualitativeThreshold {
                    claim,
                    qualitative_form,
                    ..
                } => {
                    let form = match qualitative_form {
                        Some(fsl_semantics::check::QualitativeForm::Possible) => {
                            "; a threshold of 0 is equivalent to a `possible` property"
                        }
                        Some(fsl_semantics::check::QualitativeForm::Always) => {
                            "; a threshold of 1 is equivalent to an `always` claim"
                        }
                        None => "",
                    };
                    format!(
                        "{message}: the probability threshold or level of claim `{claim}` must be \
                         strictly between 0 and 1 (for example, `0.99`, not `99`){form}"
                    )
                }
                ProbabilisticCause::PartialConfidence { claim, fault, .. } => format!(
                    "{message}: the confidence of claim `{claim}` must state alpha, beta and \
                     indifference once each ({fault:?})"
                ),
                ProbabilisticCause::InvalidConfidence {
                    claim, parameter, ..
                } => format!("{message}: `{parameter}` of claim `{claim}` is out of range"),
                ProbabilisticCause::UnresolvedOperation { name, .. } => {
                    format!("{message}: `{name}` names no operation of a selected model")
                }
                ProbabilisticCause::AmbiguousOperation { name, .. } => {
                    format!("{message}: `{name}` names more than one operation")
                }
                ProbabilisticCause::UnresolvedParameter {
                    operation,
                    parameter,
                    ..
                } => format!("{message}: `{operation}` has no parameter `{parameter}`"),
                ProbabilisticCause::UnresolvedModel {
                    workload, model, ..
                } => format!("{message}: workload `{workload}` names no model `{model}`"),
                ProbabilisticCause::ValueOutsideType {
                    operation,
                    parameter,
                    ..
                } => format!(
                    "{message}: a value of `{operation}({parameter})` is not a literal of its type"
                ),
                ProbabilisticCause::RandomReadInPrecondition {
                    operation,
                    parameter,
                    precondition,
                } => format!(
                    "{message}: precondition {precondition:?} of `{operation}` reads its random \
                     parameter `{parameter}`"
                ),
                ProbabilisticCause::IncompleteWorkload {
                    workload,
                    operation,
                    ..
                } => format!("{message}: workload `{workload}` gives `{operation}` no weight"),
                ProbabilisticCause::UnknownOperation {
                    workload,
                    operation,
                    ..
                } => format!(
                    "{message}: workload `{workload}` weights `{operation}`, which is not in its model"
                ),
                ProbabilisticCause::RewardType {
                    reward, operation, ..
                } => format!(
                    "{message}: reward `{reward}` on `{operation}` is neither an integer nor a quantity"
                ),
                ProbabilisticCause::DuplicateWorkload { workload, .. } => {
                    format!("{message}: a workload `{workload}` is already declared")
                }
                ProbabilisticCause::UnresolvedSubject { claim, subject, .. } => {
                    format!("{message}: claim `{claim}` is over `{subject}`, which names no model")
                }
                ProbabilisticCause::TraceSubject { claim, subject, .. } => format!(
                    "{message}: claim `{claim}` is over the trace subject `{subject}`; a \
                     probabilistic claim has a model subject, and observed statistics of a trace \
                     are window aggregates (FR-194)"
                ),
                ProbabilisticCause::TimeTypeMismatch {
                    claim,
                    reason: TimeTypeMismatchReason::MissingTimeBinding,
                    ..
                } => format!(
                    "{message}: claim `{claim}` has a time-valued position, but its subject's \
                     model declares no time binding"
                ),
                ProbabilisticCause::TimeTypeMismatch {
                    claim,
                    reason: TimeTypeMismatchReason::IncompatiblePosition,
                    ..
                } => format!(
                    "{message}: the time-valued position of claim `{claim}` does not match its \
                     model's time type"
                ),
                ProbabilisticCause::UnresolvedProfile { claim, alias, .. } => {
                    format!("{message}: claim `{claim}` uses `{alias}`, which names no profile")
                }
                ProbabilisticCause::NotTemporalProfile { claim, profile, .. } => format!(
                    "{message}: claim `{claim}` is checked under `{profile}`, which is not a \
                     temporal profile"
                ),
                ProbabilisticCause::UnboundedEvent { claim, .. } => format!(
                    "{message}: the event of claim `{claim}` needs a finite window: every \
                     operator takes a closed interval under a bounded profile"
                ),
                ProbabilisticCause::UnresolvedWorkload {
                    claim, workload, ..
                } => format!(
                    "{message}: claim `{claim}` is under `{workload}`, which names no workload"
                ),
                ProbabilisticCause::ForeignWorkload {
                    claim,
                    workload,
                    model,
                    ..
                } => format!(
                    "{message}: claim `{claim}` is under workload `{workload}`, which is declared \
                     on model `{model}`, not on the claim's subject"
                ),
                ProbabilisticCause::UnresolvedReward { claim, reward, .. } => format!(
                    "{message}: claim `{claim}` names reward `{reward}`, which no operation of its \
                     model declares"
                ),
                ProbabilisticCause::AmbiguousReward { claim, reward, .. } => format!(
                    "{message}: claim `{claim}` names reward `{reward}`, which its model declares \
                     with different value types"
                ),
                ProbabilisticCause::UnitMismatch {
                    claim,
                    threshold,
                    reward,
                    ..
                } => format!(
                    "{message}: a threshold of claim `{claim}` has dimension `{threshold}`, not \
                     the reward's `{reward}`"
                ),
                ProbabilisticCause::FractionBound { claim, .. } => format!(
                    "{message}: a fraction compared in an event of claim `{claim}` must be an \
                     exact rational strictly between 0 and 1"
                ),
                ProbabilisticCause::ThresholdNotLiteral { claim, .. } => format!(
                    "{message}: a threshold of claim `{claim}` must be a literal of the type of \
                     the measure it bounds"
                ),
                ProbabilisticCause::OverNotObjectType {
                    claim, parameter, ..
                } => format!(
                    "{message}: the `over` parameter `{parameter}` of claim `{claim}` must have \
                     an object type of the claim's model"
                ),
                ProbabilisticCause::NotStatePredicate { claim, .. } => format!(
                    "{message}: an operand of the reachability event of claim `{claim}` must be a \
                     `holds(..)` state predicate"
                ),
            };
        }
        // FR-326: name what the `TemporalTrace` check refused.
        CheckCause::Temporal(cause) => {
            message = match cause.as_ref() {
                TemporalCause::ProfileSelection {
                    alias,
                    selected,
                    found,
                    ..
                } if found.is_empty() => {
                    let selection = if selected.is_empty() {
                        "no profile".to_owned()
                    } else {
                        format!("`{}`", selected.join("`, `"))
                    };
                    format!(
                        "{message}: the clause's `using` alias `{alias}` selects {selection}, \
                         which is no temporal profile"
                    )
                }
                TemporalCause::ProfileSelection { alias, found, .. } => format!(
                    "{message}: the clause's `using` alias `{alias}` selects {} temporal profiles: {}",
                    found.len(),
                    found.join(", ")
                ),
                TemporalCause::MissingInterval { .. } => {
                    format!("{message}: the operator needs a closed interval under this profile")
                }
                TemporalCause::OpenInterval { .. } => {
                    format!("{message}: this profile admits no `[a,*]` interval")
                }
                TemporalCause::Multiple { causes } => format!(
                    "{message}: multiple temporal faults in source order ({})",
                    causes.len()
                ),
                TemporalCause::InvertedInterval { lower, upper, .. } => {
                    format!("{message}: the interval [{lower},{upper}] has a > b")
                }
                TemporalCause::ParameterType { parameter, .. } => {
                    format!("{message}: the type of `{parameter}` does not resolve")
                }
                TemporalCause::TriggerType { parameter, .. } => format!(
                    "{message}: the type of `on each` parameter `{parameter}` is not the type of \
                     the `over` parameter"
                ),
                TemporalCause::DuplicateTrigger { name, .. } => format!(
                    "{message}: the `on each` parameter `{name}` repeats the `over` parameter's name"
                ),
                TemporalCause::DuplicateCapture { name, .. } => format!(
                    "{message}: the capture `{name}` repeats the name of the `over` parameter, \
                     the `on each` parameter or an earlier capture"
                ),
                TemporalCause::UnknownReleaseTaskSet {
                    name, operation, ..
                } => format!("{message}: the release on `{operation}` names no task set `{name}`"),
                TemporalCause::UnknownReleaseTask { task_set, task, .. } => format!(
                    "{message}: the release names no task `{task}` of task set `{task_set}`"
                ),
                TemporalCause::UnresolvedReleaseOperation { name, .. } => {
                    format!("{message}: the release operation `{name}` names no model operation")
                }
                TemporalCause::AmbiguousReleaseOperation { name, .. } => format!(
                    "{message}: the release operation `{name}` names operations of several types"
                ),
                TemporalCause::DuplicateRelease {
                    task_set,
                    task,
                    operation,
                    ..
                } => format!(
                    "{message}: `{operation}` already releases task `{task}` of task set `{task_set}`"
                ),
                TemporalCause::UnknownModeSwitchTaskSet {
                    name, operation, ..
                } => format!(
                    "{message}: the mode switch on `{operation}` names no task set `{name}`"
                ),
                TemporalCause::UnresolvedModeSwitchOperation { name, .. } => format!(
                    "{message}: the mode switch operation `{name}` names no model operation"
                ),
                TemporalCause::AmbiguousModeSwitchOperation { name, .. } => format!(
                    "{message}: the mode switch operation `{name}` names operations of several types"
                ),
                TemporalCause::DuplicateModeSwitch {
                    task_set,
                    operation,
                    ..
                } => format!(
                    "{message}: `{operation}` already switches task set `{task_set}` to `hi` mode"
                ),
                TemporalCause::UnresolvedFairnessOperation { name, .. } => {
                    format!("{message}: the fairness operation `{name}` names no model operation")
                }
                TemporalCause::AmbiguousFairnessOperation { name, .. } => format!(
                    "{message}: the fairness operation `{name}` names operations of several types"
                ),
                TemporalCause::FairnessUnderBoundedProfile { .. } => {
                    format!("{message}: this profile admits no fairness constraint")
                }
                TemporalCause::AggregateModelSubject { .. } => {
                    format!("{message}: aggregate terms require a trace subject")
                }
                TemporalCause::InvalidAggregateValue { .. } => {
                    format!("{message}: an aggregate literal is outside its admitted range")
                }
                TemporalCause::InvalidAggregateWindow { .. } => {
                    format!("{message}: the aggregate window has a > b")
                }
                TemporalCause::AggregateWindowKindMismatch { .. } => {
                    format!(
                        "{message}: the aggregate window bound has the wrong kind for this profile"
                    )
                }
                TemporalCause::AggregateProfileUnsupported { .. } => {
                    format!("{message}: this temporal profile admits no aggregate window")
                }
                TemporalCause::NotEmitted { name, .. } => {
                    format!("{message}: `temporal {name}` checks but is not emitted yet")
                }
                TemporalCause::TimedIntervalNotChecked { .. } => {
                    format!("{message}: a timed interval in a hyper clause is not checked yet")
                }
                TemporalCause::TimedIntervalUnderStepCount { .. } => {
                    format!("{message}: a timed interval where the clause counts steps or ticks")
                }
                TemporalCause::ProtocolFairnessNotEmitted { constraint, .. } => format!(
                    "{message}: the fairness constraint names a target of protocol `{}`, \
                     which is not emitted yet",
                    constraint.protocol
                ),
                TemporalCause::InvalidTimedInterval { reason, .. } => {
                    format!("{message}: the timed interval is invalid: {reason}")
                }
                TemporalCause::ModelTimeOnUntimedModel { model, .. } => {
                    format!(
                        "{message}: `model-time` under `filament.temporal.timed/v1` over \
                         `{model}`, which has no time member; a step-counted claim over this \
                         model is written under a step profile"
                    )
                }
                TemporalCause::UnitlessTimedBound { .. } => {
                    format!("{message}: a `model-time` interval bound needs a time unit")
                }
                TemporalCause::ZeroDenominator { .. } => {
                    format!("{message}: an interval bound has a zero denominator")
                }
                TemporalCause::TimeQuantity { cause, .. } => match &**cause {
                    TimeUnitCause::NoTimeDimension { .. } => {
                        format!("{message}: the unit graph has no base dimension `Time`")
                    }
                    TimeUnitCause::UnknownUnit { name } => {
                        format!("{message}: the unit graph has no unit `{name}`")
                    }
                    TimeUnitCause::NotTimeDimension { name } => {
                        format!("{message}: `{name}` is not a unit of the dimension `Time`")
                    }
                    TimeUnitCause::AffineUnit { name, offset } => {
                        format!("{message}: the time unit `{name}` has the offset {offset}")
                    }
                    TimeUnitCause::OtherTimeDimension { name } => format!(
                        "{message}: `{name}` is a unit of another `Time` dimension than the model's"
                    ),
                },
                TemporalCause::TimedProfileModelSteps { .. } => format!(
                    "{message}: the timed profile counts time units of the model's time source, \
                     not steps; a step-counted claim over this model is written under the \
                     event-position or infinite-trace profile with `clock \"model-steps\"`"
                ),
                TemporalCause::ModelClockName { clock, .. } => format!(
                    "{message}: `clock \"{clock}\"` over a model subject; the clock of a model \
                     claim is `model-steps` or `model-time`"
                ),
                TemporalCause::ClockRoleSpellsTick { role, profile, .. } => format!(
                    "{message}: the clock role `{role}` spells a time unit or a model binding \
                     name, but under `{}` one tick is {}; name the role otherwise",
                    profile.identity(),
                    profile.tick()
                ),
                TemporalCause::TimedTraceSubject { .. } => {
                    format!("{message}: a timed clause over snapshots is not checked yet")
                }
                TemporalCause::ModelTimeOnTraceSubject { .. } => format!(
                    "{message}: `model-time` over a record trace subject, which has no model \
                     time source"
                ),
                TemporalCause::ClockSelection {
                    fault,
                    clock,
                    declaration,
                    profile,
                    ..
                } => {
                    let profile = profile.identity();
                    match fault {
                        ClockSelectionFault::MissingClockSelection => format!(
                            "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             has no configuration; add \"{clock}\" to the request's clocks member"
                        ),
                        ClockSelectionFault::ClockKindMismatch { supplied } => format!(
                            "{message}: clock \"{clock}\" is a {supplied} configuration but \
                             {declaration} uses {profile}, which needs timed"
                        ),
                        ClockSelectionFault::UnknownClockUnit { unit } => format!(
                            "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             names the unit \"{unit}\", which the program unit does not declare"
                        ),
                        ClockSelectionFault::ClockUnitDimension { unit } => format!(
                            "{message}: clock \"{clock}\" used by {declaration} under {profile} \
                             names the unit \"{unit}\", which is not a unit of the dimension Time"
                        ),
                    }
                }
                TemporalCause::TimedFacetRequired { owner, .. } => format!(
                    "{message}: `{owner}` is a timed declaration, which needs the \
                     `filament.temporal.complete/v1` layer"
                ),
                TemporalCause::DuplicateTimeSource { model, .. } => {
                    format!("{message}: model `{model}` already has a time source")
                }
                TemporalCause::MissingTimedModel { name, .. } => {
                    format!("{message}: the time source names no admitted model `{name}`")
                }
                TemporalCause::AmbiguousTimedModel { name, .. } => {
                    format!(
                        "{message}: the time source names more than one admitted model `{name}`"
                    )
                }
                TemporalCause::UrgencyWithoutTimeSource { .. } => {
                    format!("{message}: `urgent when` needs a model with a time source")
                }
                TemporalCause::TimeInvariantWithoutTimeSource { .. } => {
                    format!("{message}: a time invariant needs a model with a time source")
                }
                TemporalCause::AmbiguousTimedDeclaration { .. } => format!(
                    "{message}: the unit has several time sources, so a time invariant or \
                     `urgent` declaration names no one model"
                ),
                TemporalCause::TimedStateObject { ambiguous, .. } => {
                    if *ambiguous {
                        format!(
                            "{message}: the timed model's populations range over several object types"
                        )
                    } else {
                        format!(
                            "{message}: the timed model's populations range over no object type"
                        )
                    }
                }
                TemporalCause::ClockWithoutDenseTime { field, .. } => {
                    format!("{message}: the clock `{field}` needs a `dense` time source")
                }
                TemporalCause::ClockReadOutsideConstraint { .. } => format!(
                    "{message}: a clock is read only as the clock of an atomic clock constraint"
                ),
                TemporalCause::ClockReadingCycle { cycle, .. } => format!(
                    "{message}: the unfolding of {} reaches a value that is not a constant",
                    cycle.join(" -> ")
                ),
                TemporalCause::ClockComparison { .. } => {
                    format!("{message}: a clock constraint compares a clock with a constant")
                }
                TemporalCause::NegativeClockConstant { .. } => {
                    format!("{message}: a clock constant is non-negative")
                }
                TemporalCause::ClockBoundNotConstant { .. } => {
                    format!("{message}: a clock is compared with a time quantity literal")
                }
                TemporalCause::NotAPlaceExpression { .. } => format!(
                    "{message}: a `Clock` argument or result is a place expression, not a value"
                ),
                TemporalCause::ClockWrite { .. } => format!(
                    "{message}: the one write to a clock is a reset of a clock of the frame \
                     to a constant"
                ),
                TemporalCause::TimeInvariantShape { .. } => format!(
                    "{message}: a `min` constraint on clocks is no upper bound a time \
                     invariant states"
                ),
                TemporalCause::ConflictingClockWrite { .. } => format!(
                    "{message}: a postcondition writes a clock place or clock collection \
                     at most once"
                ),
                TemporalCause::ClockPresenceUnwritten { .. } => format!(
                    "{message}: a postcondition requires a clock place present that it \
                     does not write, though the precondition establishes it absent"
                ),
                TemporalCause::UnprovedPresence { .. } => format!(
                    "{message}: `value(p)` of a guarded clock place is read only where \
                     `present(p)` holds"
                ),
                TemporalCause::PresenceNotChecked { .. } => format!(
                    "{message}: `present(p)` of a guarded clock place is not checked in \
                     this position yet"
                ),
                TemporalCause::SelectionNotChecked { .. } => format!(
                    "{message}: a selector `p[s]` of a clock place is checked only inside `ref` \
                     yet"
                ),
                TemporalCause::UnknownClock { .. } => {
                    format!("{message}: a time invariant bounds a clock of `self`")
                }
                TemporalCause::UrgentOperation {
                    name, ambiguous, ..
                } => {
                    if *ambiguous {
                        format!("{message}: the urgent operation `{name}` resolves more than once")
                    } else {
                        format!("{message}: the urgent operation `{name}` names no operation")
                    }
                }
                TemporalCause::UrgentGuardReadsClock { clock, .. } => {
                    format!("{message}: the urgent operation's guard reads the clock `{clock}`")
                }
                TemporalCause::TimedPredicate { .. } => {
                    format!("{message}: a timed model's predicate does not check")
                }
                TemporalCause::TimedModelNotEmitted { model, member, .. } => format!(
                    "{message}: timed model `{model}` is not written to the checked package \
                     yet: {}",
                    member.description()
                ),
                TemporalCause::ExcludedClauseForm { model, form, .. } => format!(
                    "{message}: timed model `{model}` has a clause form the checked package \
                     excludes: {}",
                    form.description()
                ),
                TemporalCause::MalformedTimeUnit { name, .. } => {
                    format!("{message}: the time unit `{name}` has a zero scale")
                }
                TemporalCause::InvalidTickPeriod { .. } => {
                    format!("{message}: a tick period must be positive")
                }
                TemporalCause::MissingTickOperation { name, .. } => {
                    format!(
                        "{message}: the tick operation `{name}` names no operation of the model"
                    )
                }
                TemporalCause::AmbiguousTickOperation { name, .. } => {
                    format!("{message}: the tick operation `{name}` resolves more than once")
                }
                TemporalCause::InvalidTaskSet { task_set, .. } => {
                    format!("{message}: task set `{task_set}` breaks a rule of the task model")
                }
                TemporalCause::DuplicateTask { task_set, task, .. } => {
                    format!("{message}: task set `{task_set}` already declares a task `{task}`")
                }
                TemporalCause::DuplicateTaskSet { name, .. } => {
                    format!("{message}: the unit already declares a task set `{name}`")
                }
                TemporalCause::MissingTaskSet { claim, name, .. } => {
                    format!("{message}: claim `{claim}` names no task set `{name}`")
                }
                TemporalCause::UnknownResponseTask {
                    claim,
                    task_set,
                    task,
                    ..
                } => format!(
                    "{message}: claim `{claim}` names no task `{task}` of task set `{task_set}`"
                ),
            };
        }
        _ => {}
    }
    message
}

fn source_diagnostics_message(diagnostics: &[CompleteDiagnostic]) -> String {
    if diagnostics.is_empty() {
        return "no source diagnostic recorded".to_owned();
    }
    diagnostics
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

/// `span` as a region of `source`.
fn region(source: &RawSourceRef, span: Span) -> Option<SourceRegion> {
    let start = u64::try_from(span.start).ok()?;
    let end = u64::try_from(span.end).ok()?;
    SourceRegion::new(source.clone(), start, end).ok()
}

/// A dependency path written `a -> b -> c`.
fn display_path(path: &[LibraryName]) -> String {
    path.iter()
        .map(LibraryName::as_str)
        .collect::<Vec<_>>()
        .join(" -> ")
}

/// One supplied library as its supplier names it (ADR-015 D-1; FSpec
/// FR-307): its identity and its source unit. A library is identified by
/// its [`fsl_semantics::library::LibraryName`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SuppliedLibrary {
    /// The library identity, a non-empty string (ADR-015 D-3).
    pub identity: String,
    /// The source's four FR-001 labels.
    pub source: SourceIdentity,
    /// The source's display path; only displayed, never opened.
    pub path: String,
    /// The source bytes.
    pub bytes: Vec<u8>,
}

/// The dependency input of one compile (ADR-015 D-1): at most one supplied
/// library per library identity, each source with its own owner.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DependencyInput {
    libraries: BTreeMap<LibraryName, Arc<SuppliedLibrary>>,
    /// Every source unit of each supplied library, in canonical owner order.
    /// Single-source entries also appear here so library compilation has one
    /// source of truth for its unit list.
    library_units: BTreeMap<LibraryName, Vec<Arc<SuppliedLibrary>>>,
    /// FR-147/FR-099: each supplied library's own unchecked internal-list
    /// value, keyed by the library identity that owns it.
    refinement_internals: BTreeMap<LibraryName, serde_json::Value>,
    /// FR-767: each supplied library's caller-selected division law.
    integer_division: BTreeMap<LibraryName, crate::AdmittedIntegerDivision>,
}

/// Which source of a compile a [`DependencyInputRefusal`] names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SourceHolder {
    /// The unit being compiled.
    Unit,
    /// The supplied library of this identity.
    Library(LibraryName),
}

/// Why a dependency input was refused (ADR-015 D-1), naming both offending
/// libraries or the empty field. Closure-level: the compile reports it
/// unwrapped and at no source region.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencyInputRefusal {
    /// A library is supplied under the empty identity
    /// (`invalid_identifier`, [`HostCause::SelectionIdentity`]).
    #[error("invalid_identifier: a library from source {} has an empty identity", .labels.identity)]
    EmptyIdentity {
        /// The library's source labels.
        labels: Box<SourceIdentity>,
    },
    /// Two libraries are supplied under one identity
    /// (`invalid_package`/`conflicting-definition`).
    #[error(
        "invalid_package/conflicting-definition: {identity} is supplied from {} and from {}",
        .first.identity,
        .second.identity
    )]
    DuplicateIdentity {
        /// The identity supplied twice.
        identity: LibraryName,
        /// The first library's source labels.
        first: Box<SourceIdentity>,
        /// The second library's source labels.
        second: Box<SourceIdentity>,
    },
    /// A library's source has the authority and identity of the unit's or
    /// of another library's source: one owner per compile (ADR-013 O-04)
    /// (`invalid_package`/`conflicting-definition`).
    #[error(
        "invalid_package/conflicting-definition: the library {second} has the source owner {authority}/{identity} of {}",
        match .first { SourceHolder::Unit => "the unit".to_owned(), SourceHolder::Library(name) => format!("the library {name}") }
    )]
    SharedOwner {
        /// The source that holds the owner first.
        first: SourceHolder,
        /// The library whose source repeats it.
        second: LibraryName,
        /// The shared source authority.
        authority: String,
        /// The shared source identity.
        identity: String,
    },
    /// An internal-list value names no supplied library.
    #[error("invalid_request: refinement_internals names unsupplied library {identity}")]
    UnknownRefinementInternals {
        /// The unmatched library identity.
        identity: String,
    },
    /// A caller-selected division law names no supplied library.
    #[error("invalid_request: integer_division names unsupplied library {identity}")]
    UnknownIntegerDivision {
        /// The unmatched library identity.
        identity: String,
    },
    /// A multi-source library was supplied without any source units.
    #[error("invalid_package/invalid-value: library {identity} has no source units")]
    EmptyLibraryUnits {
        /// The library identity.
        identity: String,
    },
    /// A unit listed for a library declares a different library identity.
    #[error(
        "invalid_package/conflicting-definition: source {} is listed under library {library} but declares {declared}",
        .source_labels.identity
    )]
    LibraryIdentityMismatch {
        /// The library identity whose source list contains the unit.
        library: LibraryName,
        /// The library identity declared by the source list entry.
        declared: String,
        /// The mismatched unit's source labels.
        source_labels: Box<SourceIdentity>,
    },
}

impl DependencyInputRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::EmptyIdentity { .. } => Code::InvalidIdentifier,
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. } => Code::InvalidPackage,
            Self::EmptyLibraryUnits { .. } => Code::InvalidPackage,
            Self::UnknownRefinementInternals { .. } => Code::InvalidRequest,
            Self::UnknownIntegerDivision { .. } => Code::InvalidRequest,
        }
    }

    /// The host cause of an `invalid_identifier` refusal.
    pub fn host_cause(&self) -> Option<HostCause> {
        match self {
            Self::EmptyIdentity { .. } => Some(HostCause::SelectionIdentity),
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. }
            | Self::EmptyLibraryUnits { .. } => None,
            Self::UnknownRefinementInternals { .. } | Self::UnknownIntegerDivision { .. } => {
                Some(HostCause::SelectionIdentity)
            }
        }
    }

    /// The catalog cause of an `invalid_package` refusal.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::DuplicateIdentity { .. }
            | Self::SharedOwner { .. }
            | Self::LibraryIdentityMismatch { .. } => Some("conflicting-definition"),
            Self::EmptyLibraryUnits { .. } => Some("invalid-value"),
            Self::EmptyIdentity { .. }
            | Self::UnknownRefinementInternals { .. }
            | Self::UnknownIntegerDivision { .. } => None,
        }
    }
}

impl DependencyInput {
    /// The dependency input holding `libraries`, refusing, in supply order,
    /// an empty identity, a second library under one identity,
    /// and a library whose source repeats another library's owner.
    pub fn new(
        libraries: impl IntoIterator<Item = SuppliedLibrary>,
    ) -> Result<Self, DependencyInputRefusal> {
        let mut held: BTreeMap<LibraryName, Arc<SuppliedLibrary>> = BTreeMap::new();
        let mut library_units: BTreeMap<LibraryName, Vec<Arc<SuppliedLibrary>>> = BTreeMap::new();
        for library in libraries {
            let Ok(identity) = LibraryName::new(library.identity.as_str()) else {
                return Err(DependencyInputRefusal::EmptyIdentity {
                    labels: Box::new(library.source),
                });
            };
            if let Some(first) = held.get(&identity) {
                return Err(DependencyInputRefusal::DuplicateIdentity {
                    identity,
                    first: Box::new(first.source.clone()),
                    second: Box::new(library.source),
                });
            }
            if let Some((first, _)) = held
                .iter()
                .find(|(_, other)| same_owner(&other.source, &library.source))
            {
                return Err(DependencyInputRefusal::SharedOwner {
                    first: SourceHolder::Library(first.clone()),
                    second: identity,
                    authority: library.source.authority,
                    identity: library.source.identity,
                });
            }
            let library = Arc::new(library);
            library_units.insert(identity.clone(), vec![Arc::clone(&library)]);
            held.insert(identity, library);
        }
        Ok(Self {
            libraries: held,
            library_units,
            refinement_internals: BTreeMap::new(),
            integer_division: BTreeMap::new(),
        })
    }

    /// Replace one supplied library's source with a non-empty source-unit
    /// list. Every unit must name `identity`; units are sorted in canonical
    /// authority and identity order before the package is checked.
    pub fn with_library_units(
        mut self,
        identity: &str,
        mut units: Vec<SuppliedLibrary>,
    ) -> Result<Self, DependencyInputRefusal> {
        if units.is_empty() {
            return Err(DependencyInputRefusal::EmptyLibraryUnits {
                identity: identity.to_owned(),
            });
        }
        let name =
            LibraryName::new(identity).map_err(|_| DependencyInputRefusal::EmptyIdentity {
                labels: Box::new(units[0].source.clone()),
            })?;
        for unit in &units {
            if unit.identity != identity {
                return Err(DependencyInputRefusal::LibraryIdentityMismatch {
                    library: name.clone(),
                    declared: unit.identity.clone(),
                    source_labels: Box::new(unit.source.clone()),
                });
            }
        }
        units.sort_by(|left, right| {
            left.source
                .authority
                .as_bytes()
                .cmp(right.source.authority.as_bytes())
                .then_with(|| {
                    left.source
                        .identity
                        .as_bytes()
                        .cmp(right.source.identity.as_bytes())
                })
        });
        let mut owners = BTreeSet::new();
        for unit in &units {
            if !owners.insert((unit.source.authority.clone(), unit.source.identity.clone())) {
                return Err(DependencyInputRefusal::SharedOwner {
                    first: SourceHolder::Library(name.clone()),
                    second: name.clone(),
                    authority: unit.source.authority.clone(),
                    identity: unit.source.identity.clone(),
                });
            }
        }
        if let Some(other) = self
            .library_units
            .iter()
            .filter(|(other, _)| **other != name)
            .find_map(|(other, sources)| {
                sources
                    .iter()
                    .find(|source| {
                        units
                            .iter()
                            .any(|unit| same_owner(&source.source, &unit.source))
                    })
                    .map(|source| (other.clone(), source.source.clone()))
            })
        {
            return Err(DependencyInputRefusal::SharedOwner {
                first: SourceHolder::Library(other.0),
                second: name,
                authority: other.1.authority,
                identity: other.1.identity,
            });
        }
        let units: Vec<_> = units.into_iter().map(Arc::new).collect();
        self.libraries.insert(name.clone(), Arc::clone(&units[0]));
        self.library_units.insert(name, units);
        Ok(self)
    }

    /// All supplied source units for `identity`, in canonical owner order.
    pub(crate) fn source_units(&self, identity: &LibraryName) -> Option<&[Arc<SuppliedLibrary>]> {
        self.library_units.get(identity).map(Vec::as_slice)
    }

    pub(crate) fn without_library(&self, identity: &LibraryName) -> Self {
        let mut dependencies = self.clone();
        dependencies.libraries.remove(identity);
        dependencies.library_units.remove(identity);
        dependencies.refinement_internals.remove(identity);
        dependencies.integer_division.remove(identity);
        dependencies
    }

    /// The dependency input with unchecked internal-list values attached to
    /// their supplied library identities (FR-147/FR-099).
    pub fn with_refinement_internals(
        mut self,
        values: impl IntoIterator<Item = (String, serde_json::Value)>,
    ) -> Result<Self, DependencyInputRefusal> {
        for (identity, value) in values {
            let name = LibraryName::new(&identity).map_err(|_| {
                DependencyInputRefusal::UnknownRefinementInternals {
                    identity: identity.clone(),
                }
            })?;
            if !self.libraries.contains_key(&name) {
                return Err(DependencyInputRefusal::UnknownRefinementInternals { identity });
            }
            self.refinement_internals.insert(name, value);
        }
        Ok(self)
    }

    /// The dependency input with caller-selected division laws attached to
    /// their supplied library identities (FR-767).
    pub fn with_integer_division(
        mut self,
        laws: impl IntoIterator<Item = (String, crate::AdmittedIntegerDivision)>,
    ) -> Result<Self, DependencyInputRefusal> {
        for (identity, law) in laws {
            let name = LibraryName::new(&identity).map_err(|_| {
                DependencyInputRefusal::UnknownIntegerDivision {
                    identity: identity.clone(),
                }
            })?;
            if !self.libraries.contains_key(&name) {
                return Err(DependencyInputRefusal::UnknownIntegerDivision { identity });
            }
            self.integer_division.insert(name, law);
        }
        Ok(self)
    }

    /// The caller-selected integer-division law for `identity`, if any.
    pub(crate) fn integer_division(
        &self,
        identity: &LibraryName,
    ) -> Option<crate::AdmittedIntegerDivision> {
        self.integer_division.get(identity).copied()
    }

    /// The unchecked internal-list value owned by `identity`, if supplied.
    pub(crate) fn refinement_internals(
        &self,
        identity: &LibraryName,
    ) -> Option<&serde_json::Value> {
        self.refinement_internals.get(identity)
    }

    /// Refuse a library whose source has the owner of `unit`, the unit
    /// being compiled against this input (ADR-013 O-04).
    pub(crate) fn check_unit_owner(
        &self,
        unit: &SourceIdentity,
    ) -> Result<(), DependencyInputRefusal> {
        match self.library_units.iter().find_map(|(identity, sources)| {
            sources
                .iter()
                .find(|library| same_owner(&library.source, unit))
                .map(|_| identity)
        }) {
            Some(identity) => Err(DependencyInputRefusal::SharedOwner {
                first: SourceHolder::Unit,
                second: identity.clone(),
                authority: unit.authority.clone(),
                identity: unit.identity.clone(),
            }),
            None => Ok(()),
        }
    }
}

/// Whether two sources have one owner: the same authority and identity
/// (ADR-013 O-04).
fn same_owner(first: &SourceIdentity, second: &SourceIdentity) -> bool {
    first.authority == second.authority && first.identity == second.identity
}

/// Why the S4 source resolution refused an `import` (ADR-015 D-1).
#[derive(Debug, thiserror::Error)]
pub enum ImportRefusal {
    /// Step 1: the import names a library whose compile is in progress
    /// (`invalid_package`/`definition-cycle`). Closure-level.
    #[error("invalid_package/definition-cycle: {}", display_path(.path))]
    Cycle {
        /// The identity path, from the library the cycle returns to, back
        /// to it.
        path: Vec<LibraryName>,
    },
    /// Step 3: no library is supplied under the import's identity
    /// (`missing_import`/`missing-selection`).
    #[error("missing_import/missing-selection: no library is supplied as {identity}")]
    MissingSelection {
        /// The identity the import names.
        identity: LibraryName,
    },
    /// Step 4: charging the import graph reached a [`DependencyLimits`]
    /// ceiling, naming the limit kind, bound, counter and setting
    /// (`stage_limit_exceeded`, FR-099).
    #[error("{0}")]
    Limit(LimitExceeded),
    /// An import names the empty identity, which the parser never admits:
    /// a broken invariant (`runtime_invariant`).
    #[error("runtime_invariant: an admitted import names the empty library identity")]
    UnnamedImport,
    /// Step 5: the I2 read of the library's emitted bytes built no import
    /// view.
    #[error("the I2 read of {identity} refused: {refusal}")]
    View {
        /// The library identity.
        identity: LibraryName,
        /// The read's refusal or reached ceiling.
        refusal: Box<ImportViewRefusal>,
    },
}

impl ImportRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::Cycle { .. } => Code::InvalidPackage,
            Self::MissingSelection { .. } => Code::MissingImport,
            Self::Limit(_) => Code::StageLimitExceeded,
            Self::UnnamedImport => Code::RuntimeInvariant,
            Self::View { refusal, .. } => refusal.code(),
        }
    }

    /// The catalog cause, where the catalog names one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::Cycle { .. } => Some("definition-cycle"),
            Self::MissingSelection { .. } => Some("missing-selection"),
            Self::Limit(limit) => Some(limit.kind().catalog_cause()),
            Self::UnnamedImport => None,
            Self::View { .. } => None,
        }
    }
}

/// The stage limits one spine compile runs under: S1's, I1's, S3's and the
/// import read's own limits types, each defaulting to that stage's published default. S2
/// and the v2 emitter take none: S1's limits bound what S2 builds. The import
/// read's native-join storage ceiling uses the FR-255
/// `i2.native_join_storage` default at the compile entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SpineLimits {
    /// S1: the lexer and parser ceilings.
    pub source: fsl_cst::Limits,
    /// I1: domain package normalization ceilings.
    pub model: ModelNormalizationLimits,
    /// S3: the checker's ceilings.
    pub checking: CheckingLimits,
    /// The S4 source resolution's ceilings (FR-099).
    pub dependencies: DependencyLimits,
    /// The assembler's ceilings: decimal scale and the type-environment
    /// ceilings records, tuples and object types are admitted under (FR-082).
    pub assembly: AssemblyLimits,
    /// The I2 reader's ceilings for each library's emitted package the
    /// compile imports (`i2.*`).
    pub imports: fsl_package::V2ReadLimits,
    /// The progress ledger's ceilings (FR-502).
    pub progress: ProgressLimits,
    /// E4's ceiling on the canonical bytes of each emitted package
    /// (`emit.output_bytes`, FR-264 Behavior 5): the library compiles of the
    /// closure and the unit itself.
    pub package: PackageLimits,
    /// The export limits a caller supplied (`export.*`, FR-1015): each is
    /// `None` until given, so a request that also names one is refused.
    pub export: ExportLimits,
    /// The `export_evidence.*` limits of a target-tool run (FR-1022).
    pub evidence: EvidenceLimits,
}

/// `i2.native_join_storage` default, in logical ownership units (FR-255,
/// FR-358). The outer compile entry supplies this finite ceiling; lower layers
/// do not derive or default it.
pub const I2_NATIVE_JOIN_STORAGE_DEFAULT: u64 = 16_777_216;

/// `emit.output_bytes` default, in canonical bytes (FR-255, FR-264). The outer
/// compile entry supplies this finite ceiling; the emit entries below it do
/// not derive or default it.
pub const EMIT_OUTPUT_BYTES_DEFAULT: u64 = 16_777_216;

impl Default for SpineLimits {
    fn default() -> Self {
        Self {
            source: fsl_cst::Limits::default(),
            model: ModelNormalizationLimits::default(),
            checking: CheckingLimits::default(),
            dependencies: DependencyLimits::default(),
            assembly: AssemblyLimits::default(),
            imports: fsl_package::V2ReadLimits::bounded(I2_NATIVE_JOIN_STORAGE_DEFAULT),
            progress: ProgressLimits::default(),
            package: PackageLimits::default(),
            export: ExportLimits::default(),
            evidence: EvidenceLimits::default(),
        }
    }
}

/// FR-255: every compile stage's settings, each owned by one part.
impl fsl_foundation::SettingLimits for SpineLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        let mut bounds = self.source.bounds();
        bounds.extend(self.model.bounds());
        bounds.extend(fsl_semantics::check::checking_bounds(&self.checking));
        bounds.extend(self.dependencies.bounds());
        bounds.extend(self.assembly.bounds());
        bounds.extend(self.imports.bounds());
        bounds.extend(self.progress.bounds());
        bounds.extend(self.package.bounds());
        bounds.extend(self.export.bounds());
        bounds.extend(self.evidence.bounds());
        bounds
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        self.source.set_bound(setting, bound)
            || self.model.set_bound(setting, bound)
            || fsl_semantics::check::set_checking_bound(&mut self.checking, setting, bound)
            || self.dependencies.set_bound(setting, bound)
            || self.assembly.set_bound(setting, bound)
            || self.imports.set_bound(setting, bound)
            || self.progress.set_bound(setting, bound)
            || self.package.set_bound(setting, bound)
            || self.export.set_bound(setting, bound)
            || self.evidence.set_bound(setting, bound)
    }
}

/// The `export.*` limits a caller supplied beside a request (FR-255,
/// FR-1015). A limit not given is `None`, so the export can tell a setting
/// the caller gave from one it defaults, and refuse one given twice.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExportLimits {
    /// `export.output_bytes`, the bytes of the target text.
    pub output_bytes: Option<u64>,
    /// `export.nodes`, the nodes of the dependency closures read.
    pub nodes: Option<u64>,
    /// `export.work_units`, one per node mapped and per region written.
    pub work_units: Option<u64>,
}

/// FR-255: the `export.*` settings that were given.
impl fsl_foundation::SettingLimits for ExportLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        [
            (Setting::ExportOutputBytes, self.output_bytes),
            (Setting::ExportNodes, self.nodes),
            (Setting::ExportWorkUnits, self.work_units),
        ]
        .into_iter()
        .filter_map(|(setting, bound)| bound.map(|bound| (setting, bound)))
        .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ExportOutputBytes => &mut self.output_bytes,
            Setting::ExportNodes => &mut self.nodes,
            Setting::ExportWorkUnits => &mut self.work_units,
            _ => return false,
        };
        *slot = Some(bound);
        true
    }
}

/// The ceilings on one target-tool run over an export (`export_evidence.*`,
/// FR-1022, FR-255): wall-clock seconds, peak summed resident bytes of the
/// tool's process group, bytes of its output and bytes of each artifact
/// read. They are outside the request key and each is used as given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EvidenceLimits {
    /// `export_evidence.max_wall_time`, whole seconds. Defaults to 120.
    pub max_wall_time: u64,
    /// `export_evidence.max_memory`, bytes. Defaults to 2147483648.
    pub max_memory: u64,
    /// `export_evidence.max_output`, bytes. Defaults to 4194304.
    pub max_output: u64,
    /// `export_evidence.max_artifact`, bytes. Defaults to 16777216.
    pub max_artifact: u64,
}

impl Default for EvidenceLimits {
    fn default() -> Self {
        let published = |setting: Setting| setting.default_bound().unwrap_or(u64::MAX);
        Self {
            max_wall_time: published(Setting::ExportEvidenceMaxWallTime),
            max_memory: published(Setting::ExportEvidenceMaxMemory),
            max_output: published(Setting::ExportEvidenceMaxOutput),
            max_artifact: published(Setting::ExportEvidenceMaxArtifact),
        }
    }
}

/// FR-255: the `export_evidence.*` settings.
impl fsl_foundation::SettingLimits for EvidenceLimits {
    #[implements("FR-255-AC-59")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::ExportEvidenceMaxWallTime, self.max_wall_time),
            (Setting::ExportEvidenceMaxMemory, self.max_memory),
            (Setting::ExportEvidenceMaxOutput, self.max_output),
            (Setting::ExportEvidenceMaxArtifact, self.max_artifact),
        ]
    }

    #[implements("FR-255-AC-59")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ExportEvidenceMaxWallTime => &mut self.max_wall_time,
            Setting::ExportEvidenceMaxMemory => &mut self.max_memory,
            Setting::ExportEvidenceMaxOutput => &mut self.max_output,
            Setting::ExportEvidenceMaxArtifact => &mut self.max_artifact,
            _ => return false,
        };
        *slot = bound;
        true
    }
}

/// The progress ledger's ceiling (FR-502).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgressLimits {
    /// The positions the ledger may list as covered, set by
    /// `progress.covered_positions`. Defaults to 1000000.
    pub covered_positions: u64,
}

/// FR-255: the `progress.*` settings.
impl fsl_foundation::SettingLimits for ProgressLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(Setting::ProgressCoveredPositions, self.covered_positions)]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Setting::ProgressCoveredPositions {
            return false;
        }
        self.covered_positions = bound;
        true
    }
}

impl Default for ProgressLimits {
    fn default() -> Self {
        Self {
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        }
    }
}

/// The S4 source resolution's ceilings (FR-099): caller-configurable
/// resource limits on the import graph, each used as given. A library
/// compile is charged the full S1 to S4 limits as its own unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DependencyLimits {
    /// A node count of the library compiles in the closure, set by
    /// `dependency.libraries`. Defaults to 4096.
    pub libraries: usize,
    /// An edge count of the imports resolved across the closure, set by
    /// `dependency.import_edges`. Defaults to 16384.
    pub import_edges: usize,
    /// The summed input bytes of the library sources compiled, set by
    /// `dependency.source_bytes`. Defaults to 16777216.
    pub source_bytes: usize,
}

/// FR-255: the `dependency.*` settings.
impl fsl_foundation::SettingLimits for DependencyLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let wide = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
        vec![
            (Setting::DependencyLibraries, wide(self.libraries)),
            (Setting::DependencyImportEdges, wide(self.import_edges)),
            (Setting::DependencySourceBytes, wide(self.source_bytes)),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let bound = usize::try_from(bound).unwrap_or(usize::MAX);
        match setting {
            Setting::DependencyLibraries => self.libraries = bound,
            Setting::DependencyImportEdges => self.import_edges = bound,
            Setting::DependencySourceBytes => self.source_bytes = bound,
            _ => return false,
        }
        true
    }
}

impl Default for DependencyLimits {
    fn default() -> Self {
        Self {
            libraries: 4096,
            import_edges: 16384,
            source_bytes: 16_777_216,
        }
    }
}

impl crate::outcome::OutcomeDiagnostic {
    /// The public entry to the source-diagnostic projection in
    /// the crate-private `project_source_diagnostic`. It lives in the
    /// spine because it takes S1's pre-check diagnostic, which ADR-032 CK-3
    /// keeps out of stage-entry parameters.
    pub fn from_source_diagnostic(diagnostic: &CompleteDiagnostic) -> Self {
        Self::project_source_diagnostic(diagnostic)
    }
}

#[cfg(test)]
mod dependency_tests;

#[cfg(test)]
mod forms_message_tests;

#[cfg(test)]
pub(crate) mod fixture_ids;

#[cfg(test)]
pub(crate) mod spine_model;

#[cfg(test)]
mod wide_integer_tests;

/// A parameter list in source syntax: `(Boolean, Int[0, 3])`.
fn signature_source(parameters: &[filament_exact::ValueType]) -> String {
    let parameters: Vec<String> = parameters.iter().map(value_type_source).collect();
    format!("({})", parameters.join(", "))
}

/// A value type in source syntax, with the bounds and modes the type
/// declares. A record, tuple, union, enum or reference type carries only
/// opaque identity digests, never a declared name, so it spells its kind and
/// identity (`Composite[<node key>]`, `Reference[<effective id>]`) and an
/// enum its kind alone.
fn value_type_source(value_type: &filament_exact::ValueType) -> String {
    use filament_exact::{CollectionKind, RoundingMode, ValueType};
    use fsl_foundation::diagnostic::{spell_decimal, spell_int, spell_rational};
    /// A piece of the spelling: literal text, or a type still to spell.
    enum Piece<'a> {
        Text(String),
        Type(&'a ValueType),
    }
    // The spelling is written from an explicit heap stack, so a type of any
    // depth runs on a small native stack.
    let mut out = String::new();
    let mut pending = vec![Piece::Type(value_type)];
    while let Some(piece) = pending.pop() {
        let value_type = match piece {
            Piece::Text(text) => {
                out.push_str(&text);
                continue;
            }
            Piece::Type(value_type) => value_type,
        };
        let spelled = match value_type {
            ValueType::Map(map) => {
                let tail = match map.bound() {
                    Some(bound) => format!(">[{}, {}]", bound.minimum(), bound.maximum()),
                    None => ">".to_owned(),
                };
                pending.push(Piece::Text(tail));
                pending.push(Piece::Type(map.values()));
                pending.push(Piece::Text(", ".to_owned()));
                pending.push(Piece::Type(map.key()));
                pending.push(Piece::Text("Map<".to_owned()));
                continue;
            }
            ValueType::Option(inner) => {
                pending.push(Piece::Text(">".to_owned()));
                pending.push(Piece::Type(inner));
                pending.push(Piece::Text("Option<".to_owned()));
                continue;
            }
            ValueType::Collection(collection) => {
                let kind = match collection.kind() {
                    CollectionKind::Sequence => "Sequence",
                    CollectionKind::Set => "Set",
                    CollectionKind::Bag => "Bag",
                    CollectionKind::OrderedSet => "OrderedSet",
                };
                let tail = match collection.bound() {
                    Some(bound) => format!(">[{}, {}]", bound.minimum(), bound.maximum()),
                    None => ">".to_owned(),
                };
                pending.push(Piece::Text(tail));
                pending.push(Piece::Type(collection.element()));
                pending.push(Piece::Text(format!("{kind}<")));
                continue;
            }
            ValueType::Boolean => "Boolean".to_owned(),
            ValueType::Integer => "Integer".to_owned(),
            ValueType::Int(interval) => spell_int(interval),
            ValueType::Rational(domain) => spell_rational(domain),
            ValueType::Decimal(decimal) => spell_decimal(decimal),
            ValueType::Float(float) => {
                let bare = format!("Float{}", float.width().bits());
                match float.rounding() {
                    RoundingMode::Exact => bare,
                    mode => format!("{bare}[{}]", mode.as_str()),
                }
            }
            ValueType::Quantity(unit) => format!("Quantity[{}]", unit_spelling(unit)),
            ValueType::BoundedQuantity(bounded) => {
                format!("BoundedQuantity[{}]", unit_spelling(bounded.unit()))
            }
            // FR-497: `Quantity<unit, carrier>`, the rounding mode written
            // inside the carrier bracket.
            ValueType::CarriedQuantity(carried) => {
                let carrier = match carried.carrier() {
                    filament_exact::QuantityCarrier::Decimal(decimal) => {
                        carrier_with_mode(&spell_decimal(decimal), decimal.rounding())
                    }
                    filament_exact::QuantityCarrier::Integer { domain, rounding } => {
                        carrier_with_mode(&spell_int(domain), *rounding)
                    }
                    // A Rational[..] carrier names no mode (FR-497).
                    filament_exact::QuantityCarrier::Rational(domain) => spell_rational(domain),
                };
                format!("Quantity<{}, {carrier}>", unit_spelling(carried.unit()))
            }
            ValueType::Text(text) => format!(
                "Text[{}, {}; {}]",
                text.min(),
                text.max(),
                text.profile().as_str()
            ),
            ValueType::String => "String".to_owned(),
            ValueType::Bytes => "Bytes".to_owned(),
            ValueType::JsonObject => "JsonObject".to_owned(),
            ValueType::Uuid => "Uuid".to_owned(),
            ValueType::Timestamp => "Timestamp".to_owned(),
            ValueType::Enum(_) => "Enum".to_owned(),
            ValueType::Composite(key) => format!("Composite[{key}]"),
            ValueType::Reference(id) => format!("Reference[{}]", effective_spelling(id)),
            ValueType::Population(Some(maximum)) => format!("Population<_>[{maximum}]"),
            ValueType::Population(None) => "Population<_>".to_owned(),
            ValueType::ClockReference => "Reference<Clock>".to_owned(),
        };
        out.push_str(&spelled);
    }
    out
}

/// `Decimal[..; mode]` or `Int[..; mode]`: `bracketed` (`Name[..]`) with the
/// rounding mode written as its last bracket member (FR-497).
fn carrier_with_mode(bracketed: &str, mode: filament_exact::RoundingMode) -> String {
    let inner = bracketed.strip_suffix(']').unwrap_or(bracketed);
    format!("{inner}; {}]", mode.as_str())
}

/// A structural spelling of an effective identity: its original declaration.
pub(crate) fn effective_spelling(id: &filament_exact::EffectiveId) -> String {
    let original = id.original();
    format!("{}/{}", original.package(), original.node())
}

#[cfg(test)]
mod tests {
    use super::{
        check_message, compose, CompileRefusal, DependencyInput, ImportRefusal, SpineLimits,
        SpineStage,
    };
    use filament_exact::{Integer, IntegerInterval, ValueType};
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };
    use fsl_foundation::{Code, Setting, SettingLimits, SourceIdentity, Span};
    use fsl_semantics::check::Edge;
    use fsl_semantics::check::{
        CheckCause, HybridCause, ProtocolAnchorCause, RefinementCause, RefinementRefusal,
        RefusedProtocolDependency, RowClass, SemanticCheckRefusal,
    };
    use fsl_semantics::value::DefinitionRole;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("FR-135-AC-2", "FR-136-AC-2")]
    #[test]
    fn refinement_missing_row_messages_name_the_missing_subject() {
        let refusal = |cause| SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Refinement(Edge::new(RefinementRefusal {
                refinement: "ClientChargesOnce".to_owned(),
                span: Span { start: 0, end: 1 },
                cause,
            }))),
        };
        let refusals = [
            refusal(RefinementCause::MissingRow {
                class: RowClass::Step,
                name: "Client::Payment::retry".to_owned(),
            }),
            refusal(RefinementCause::MissingRow {
                class: RowClass::Object,
                name: "Spec::Payment".to_owned(),
            }),
            refusal(RefinementCause::Unresolved {
                name: "X".to_owned(),
                held_by: None,
            }),
        ];
        let expected = [
            "the refinement has no step row for `Client::Payment::retry`",
            "the refinement has no object row for `Spec::Payment`",
            "the refinement refers to unresolved name `X`",
        ];
        let messages = refusals
            .iter()
            .map(|refusal| check_message(std::slice::from_ref(refusal)))
            .collect::<Vec<_>>();

        for (message, expected) in messages.iter().zip(expected) {
            assert!(message.contains(expected), "{message}");
            assert!(
                !message.ends_with("in `refinement ClientChargesOnce`"),
                "{message}"
            );
        }
        assert_ne!(messages[0], messages[1]);
        assert_ne!(messages[0], messages[2]);
        assert_ne!(messages[1], messages[2]);
    }

    #[trace("TC-1339", "FR-534-AC-3")]
    #[test]
    fn declared_type_storage_requests_reach_compile_diagnostics() {
        use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
        use fsl_semantics::check::{
            CheckingStage, PredicateRole, SlotKind, StateGraphCause, StateModelRefusal,
            TemporalCause,
        };
        for (amount, unit, name) in [
            (13, StorageUnit::Bytes, "bytes"),
            (31, StorageUnit::AdditionalElements, "additional-elements"),
        ] {
            let request = StorageRequest::new(amount, unit);
            for (cause, field, tag) in [
                (
                    CheckCause::TypeCheckAllocation(request),
                    "requested",
                    "allocation-failed",
                ),
                (
                    CheckCause::TypeCheckCapacity(request),
                    "upstream",
                    "reservation-size-overflow",
                ),
            ] {
                let span = Span { start: 2, end: 5 };
                let wrapped = [
                    cause.clone(),
                    CheckCause::StateModel(Edge::new(StateModelRefusal {
                        cause: cause.clone(),
                        absent_dereferenced_model_field: false,
                        receiver: None,
                    })),
                    CheckCause::StateGraph(Edge::new(StateGraphCause::Predicate {
                        role: PredicateRole::Target,
                        span,
                        cause: Box::new(cause.clone()),
                    })),
                    CheckCause::Temporal(Edge::new(TemporalCause::TimedPredicate {
                        span,
                        cause: Box::new(cause.clone()),
                    })),
                    CheckCause::Temporal(Edge::new(TemporalCause::Multiple {
                        causes: vec![
                            TemporalCause::TimedPredicate {
                                span,
                                cause: Box::new(cause.clone()),
                            },
                            TemporalCause::TimedPredicate {
                                span,
                                cause: Box::new(CheckCause::IllTyped(
                                    filament_exact::IllTypedCause::TypeMismatch,
                                )),
                            },
                        ],
                    })),
                    CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::KeyClause {
                        channel: "channel".to_owned(),
                        span,
                        cause: Box::new(cause.clone()),
                    })),
                    CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::SlotClause {
                        node: "slot".to_owned(),
                        slot: SlotKind::Condition,
                        span,
                        cause: Box::new(cause),
                    })),
                ];
                for cause in wrapped {
                    let location = Location::at(Origin::Expression, &[7, 2]);
                    assert_eq!(cause.type_check_stage(), Some(CheckingStage::Typing));
                    let refusal = CompileRefusal::Check {
                        refusals: crate::spine::CheckRefusals::at_first(
                            vec![SemanticCheckRefusal {
                                cause: Box::new(cause),
                                location: location.clone(),
                            }],
                            None,
                        )
                        .expect("a check refusal names a cause"),
                    };
                    assert_eq!(refusal.code(), Code::ResourceExhausted);
                    assert_eq!(refusal.cause(), Some(tag));
                    assert_eq!(refusal.stage(), SpineStage::Check);
                    assert_eq!(
                        refusal.fields(),
                        Some(BTreeMap::from([(field, format!("{name}:{amount}"))]))
                    );
                    let CompileRefusal::Check { refusals } = refusal else {
                        unreachable!()
                    };
                    assert_eq!(refusals[0].location, location);
                    assert_eq!(
                        refusals[0].cause.type_check_stage(),
                        Some(CheckingStage::Typing)
                    );
                }
            }
        }
    }

    #[trace("TC-1339", "FR-534-AC-3")]
    #[test]
    fn temporal_multiple_projects_only_its_first_reported_cause() {
        use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
        use fsl_semantics::check::TemporalCause;
        let span = Span { start: 1, end: 4 };
        let cause = CheckCause::Temporal(Edge::new(TemporalCause::Multiple {
            causes: vec![
                TemporalCause::TimedPredicate {
                    span,
                    cause: Box::new(CheckCause::IllTyped(
                        filament_exact::IllTypedCause::TypeMismatch,
                    )),
                },
                TemporalCause::TimedPredicate {
                    span,
                    cause: Box::new(CheckCause::TypeCheckAllocation(StorageRequest::new(
                        9,
                        StorageUnit::Bytes,
                    ))),
                },
            ],
        }));
        assert_eq!(cause.type_check_stage(), None);
        let refusal = CompileRefusal::Check {
            refusals: crate::spine::CheckRefusals::at_first(
                vec![SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(cause),
                }],
                None,
            )
            .expect("a check refusal names a cause"),
        };
        assert_eq!(refusal.code(), Code::IllTyped);
        assert_eq!(refusal.cause(), Some("type-mismatch"));
        assert_eq!(refusal.fields(), None);
        let refusal = CompileRefusal::Check {
            refusals: crate::spine::CheckRefusals::at_first(
                vec![
                    SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::IllTyped(
                            filament_exact::IllTypedCause::TypeMismatch,
                        )),
                    },
                    SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::TypeCheckCapacity(StorageRequest::new(
                            23,
                            StorageUnit::AdditionalElements,
                        ))),
                    },
                ],
                None,
            )
            .expect("a check refusal names a cause"),
        };
        assert_eq!(refusal.code(), Code::IllTyped);
        assert_eq!(refusal.cause(), Some("type-mismatch"));
        assert_eq!(refusal.fields(), None);
    }

    /// FR-255-AC-15/16 (TC-721): the outer import limits own the published
    /// native-join storage default and accept the named setting independently.
    #[trace("FR-255-AC-15", "FR-255-AC-16", "TC-721")]
    #[test]
    fn native_join_storage_uses_its_named_setting_and_default() {
        let mut limits = SpineLimits::default();
        assert_eq!(limits.imports.storage, 16_777_216);
        assert!(limits
            .bounds()
            .contains(&(Setting::I2NativeJoinStorage, 16_777_216)));
        assert!(limits.set_bound(Setting::I2NativeJoinStorage, 4096));
        assert_eq!(limits.imports.storage, 4096);
        assert_eq!(limits.imports.work, 1_000_000);
    }

    /// FR-255-AC-51: strict-read heap bytes have an independent setting.
    #[trace("FR-255-AC-51", "TC-721")]
    #[test]
    fn strict_read_storage_uses_its_named_setting_and_default() {
        let mut limits = SpineLimits::default();
        assert_eq!(
            limits.imports.read_storage_bytes,
            fsl_foundation::DEFAULT_I2_READ_STORAGE_BYTES
        );
        assert!(limits.bounds().contains(&(
            Setting::I2ReadStorageBytes,
            fsl_foundation::DEFAULT_I2_READ_STORAGE_BYTES
        )));
        assert!(limits.set_bound(Setting::I2ReadStorageBytes, 0));
        assert_eq!(limits.imports.read_storage_bytes, 0);
        assert_eq!(limits.imports.storage, 16_777_216);
    }

    /// FR-447: a hybrid checker refusal may belong to a temporal claim, so
    /// its message must not identify every cause as a hybrid declaration.
    #[trace("FR-447-AC-3")]
    #[test]
    fn hybrid_claim_refusal_message_does_not_mislabel_its_declaration() {
        let refusal = SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::Hybrid(Box::new(
                HybridCause::UnsupportedClock {
                    span: Span { start: 0, end: 12 },
                },
            ))),
        };
        let message = check_message(&[refusal]);
        assert!(message.contains("temporal claim"), "{message}");
        assert!(!message.contains("in a `hybrid` declaration"), "{message}");
    }

    /// A map and a bounded quantity spell their kind, bounds and unit in a
    /// refusal. No FSL criterion governs the spelling of these two types (the
    /// source-syntax spelling is a message aid); filament-exact FR-386 and FR-387
    /// define the types.
    #[test]
    fn map_bounded_and_carried_quantity_types_have_a_source_spelling() {
        let map = |bound| {
            ValueType::Map(std::sync::Arc::new(
                filament_exact::MapType::new(ValueType::String, ValueType::Boolean, bound)
                    .expect("a leaf key"),
            ))
        };
        assert_eq!(super::value_type_source(&map(None)), "Map<String, Boolean>");
        let bound = filament_exact::CardinalityBound::new(1, 4).expect("a bound");
        assert_eq!(
            super::value_type_source(&map(Some(bound))),
            "Map<String, Boolean>[1, 4]"
        );
        let unit = filament_exact::UnitId::declared(
            filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
            )
            .expect("a key"),
        );
        let bounded = ValueType::BoundedQuantity(std::sync::Arc::new(
            filament_exact::BoundedQuantityType::new(unit.clone(), None, None)
                .expect("an unbounded bounded quantity type"),
        ));
        assert_eq!(
            super::value_type_source(&bounded),
            format!("BoundedQuantity[{}]", super::unit_spelling(&unit))
        );
        // FR-497: the rounding mode sits inside the carrier bracket.
        let carried = |carrier| {
            ValueType::CarriedQuantity(std::sync::Arc::new(
                filament_exact::CarriedQuantityType::new(unit.clone(), carrier),
            ))
        };
        let decimal = filament_exact::DecimalType::new(
            filament_exact::Integer::from(-100_i64),
            filament_exact::Integer::from(100_i64),
            2,
            2,
            filament_exact::RoundingMode::Exact,
        )
        .expect("a decimal type");
        assert_eq!(
            super::value_type_source(&carried(filament_exact::QuantityCarrier::Decimal(decimal))),
            format!(
                "Quantity<{}, Decimal[-100, 100; 2, 2; exact]>",
                super::unit_spelling(&unit)
            )
        );
        let domain = filament_exact::IntegerInterval::spanning(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
        );
        assert_eq!(
            super::value_type_source(&carried(filament_exact::QuantityCarrier::Integer {
                domain,
                rounding: filament_exact::RoundingMode::NearestEven,
            })),
            format!(
                "Quantity<{}, Int[-2, 2; nearest-even]>",
                super::unit_spelling(&unit)
            )
        );
        // A Rational[..] carrier names no mode (FR-497).
        let interval = |low: i64, high: i64| {
            filament_exact::IntegerInterval::spanning(
                filament_exact::Integer::from(low),
                filament_exact::Integer::from(high),
            )
        };
        let rational = filament_exact::RationalDomain::new(interval(-3, 7), interval(1, 12))
            .expect("a positive denominator");
        assert_eq!(
            super::value_type_source(&carried(filament_exact::QuantityCarrier::Rational(
                rational
            ))),
            format!(
                "Quantity<{}, Rational[-3, 7; 1, 12]>",
                super::unit_spelling(&unit)
            )
        );
    }

    #[trace("TC-1065", "FR-218-AC-31")]
    #[test]
    fn predicate_join_refusal_messages_name_each_function_failure() {
        let span = super::Span { start: 0, end: 0 };
        let cases = [
            (
                ProtocolAnchorCause::JoinFunctionMissing {
                    parallel: "Workers".to_owned(),
                    function: "done".to_owned(),
                    span,
                },
                "parallel `Workers` joins on predicate `done`, but no function declaration resolves",
            ),
            (
                ProtocolAnchorCause::JoinFunctionKind {
                    parallel: "Workers".to_owned(),
                    function: "done".to_owned(),
                    kind: "predicate",
                    span,
                },
                "parallel `Workers` joins on predicate `done`, which resolves to a `predicate`, not a function",
            ),
            (
                ProtocolAnchorCause::JoinFunctionType {
                    parallel: "Workers".to_owned(),
                    function: "done".to_owned(),
                    expected_parameters: vec![ValueType::Boolean, ValueType::Boolean]
                        .into_boxed_slice(),
                    actual_parameters: vec![ValueType::Int(
                        IntegerInterval::new(Integer::from(0_i64), Integer::from(3_i64)).unwrap(),
                    )]
                    .into_boxed_slice(),
                    expected_result: Box::new(ValueType::Boolean),
                    actual_result: Box::new(ValueType::Integer),
                    span,
                },
                "parallel `Workers` joins on predicate `done` with signature (Int[0, 3]) -> Integer; expected (Boolean, Boolean) -> Boolean",
            ),
        ];

        for (cause, expected) in cases {
            let refusal = SemanticCheckRefusal {
                location: Location::root(Origin::Expression),
                cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(cause))),
            };
            let message = check_message(&[refusal]);
            assert!(message.ends_with(expected), "{message}");
        }
    }

    /// FR-509-AC-2: a channel interval with its lower count above its upper
    /// count renders both counts and the channel in the refusal message.
    #[trace("FR-509-AC-2", "TC-1304")]
    #[test]
    fn channel_delivery_range_message_names_the_channel_and_both_counts() {
        let refusal = SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                ProtocolAnchorCause::ChannelDeliveryRange {
                    channel: "Pay".to_owned(),
                    lower: 4,
                    upper: 3,
                    span: Span { start: 4, end: 9 },
                },
            ))),
        };
        let message = check_message(&[refusal]);
        assert!(
            message.ends_with(
                "channel `Pay` delivers between 4 and 3, the lower count above the upper"
            ),
            "{message}"
        );
    }

    /// FR-881-AC-1 (TC-2504): the FIFO-key refusal uses the source spelling
    /// of its checked type and names its channel.
    #[trace("FR-881-AC-1", "TC-2504")]
    #[test]
    fn fifo_key_instability_message_names_the_type_and_channel() {
        let refusal = SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                ProtocolAnchorCause::KeyEquality {
                    channel: "Q".to_owned(),
                    operator: "=".to_owned(),
                    key_text: "m.ready".to_owned(),
                    key_type: Box::new(ValueType::Integer),
                    span: Span { start: 0, end: 1 },
                },
            ))),
        };
        let message = check_message(&[refusal]);
        assert!(
            message
                .ends_with("key type Integer of channel Q is not FIFO-key-stable (key = m.ready)"),
            "{message}"
        );
    }

    #[trace("FR-383-AC-28")]
    #[test]
    fn refused_protocol_dependency_message_includes_typed_target_cause() {
        let refusal = SemanticCheckRefusal {
            location: Location::root(Origin::Expression),
            cause: Box::new(CheckCause::ProtocolAnchor(Edge::new(
                ProtocolAnchorCause::RefusedDependency {
                    function: "Retired".to_owned(),
                    refused_dependency: Box::new(RefusedProtocolDependency {
                        declaration: "Retired".to_owned(),
                        code: Code::UnsupportedConstruct,
                        cause: "not-yet-implemented",
                    }),
                    consequence: true,
                    span: Span { start: 4, end: 11 },
                },
            ))),
        };
        let message = check_message(&[refusal]);
        assert!(
            message.ends_with(
                "missing_declaration (missing-name): predicate `Retired` depends on refused \
                 protocol `Retired` (unsupported_construct/not-yet-implemented)"
            ),
            "{message}"
        );
    }

    /// FR-096 at the CLI's compile: `Typer`'s package-wide node stop on
    /// `not not not true`, after `g`'s one node, under a node limit of 4
    /// is reported at the region of `true`, not the whole body.
    #[trace("TC-378", "FR-096-AC-11")]
    #[test]
    fn a_family_node_stop_is_reported_at_the_node_that_failed() {
        const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function g using v(): Boolean pure { true }\n\
            function f using v(): Boolean pure { not not not true }\n";
        let refusal = compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            UNIT.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits {
                checking: CheckingLimits::new(4),
                ..SpineLimits::default()
            },
        )
        .expect_err("a node limit of 4 stops `f` after `g`");
        assert_eq!(refusal.stage(), SpineStage::Check);
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        let region = refusal.region().expect("the stop is located");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(&UNIT[start..end], "true");
        assert_eq!(start, UNIT.rfind("true").unwrap());
    }

    /// SR-761/SR-762 FND-001, extended: a protocol naming an
    /// undeclared model in its `attempt`'s own `on M::T::op` operation still
    /// refuses through the whole front-end pipeline rather than silently
    /// succeeding with the protocol just missing from the emitted package --
    /// the defect SR-753 FND-002 already fixed once, reintroduced
    /// when `AssemblyCause::UnimplementedProtocol` was replaced. FR-114
    /// now resolves an attempt's own operation at assembly (E3),
    /// mirroring a `pre`/`post` clause's own resolution, so this undeclared
    /// model now refuses there rather than only at the check stage's own
    /// anchor pass -- an earlier, stronger catch of the same defect,
    /// not a weaker one.
    #[test]
    fn a_protocol_naming_an_undeclared_model_does_not_compile_silently() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function f using v(): Boolean pure { true }\n\
            protocol Flow using p over (input: Nope::Input) on origin {\n\
            role R on Nope::Actor;\n\
            run sequence Main {\n\
            attempt Tried by R on Nope::Actor::op contracts [] as (tried: Undeclared) \
            { 1 + true };\n\
            effect Applied of Tried as (applied: Undeclared) { true };\n\
            }\n\
            finish End as (outcome: Boolean) { true };\n\
            }\n";
        let refusal = compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        )
        .expect_err("a protocol naming an undeclared model must not compile to a package");
        match refusal.as_ref() {
            CompileRefusal::Assembly { refusal, .. } => {
                assert!(
                    refusal.errors.iter().any(|error| matches!(
                        error.cause,
                        fsl_semantics::check::AssemblyCause::UnresolvedTypeName { .. }
                    )),
                    "{refusal:?}"
                );
            }
            other => panic!("an Assembly refusal, got {other:?}"),
        }
    }

    /// FR-186-AC-3 (TC-621 step 3), at the CLI's compile: a `probabilistic`
    /// claim over a trace subject is refused, and the diagnostic names window
    /// aggregates as the form for observed statistics.
    #[trace("TC-621", "FR-186-AC-3")]
    #[test]
    fn a_claim_over_a_trace_subject_names_window_aggregates() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
            record Reading { level: Integer; }\n\
            probabilistic C using ev on Reading under Steady on origin \
            { probability >= 0.9 [ holds(true) ] }\n";
        let refusal = compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        )
        .expect_err("a trace subject is refused");
        assert_eq!(refusal.stage(), SpineStage::Check);
        assert_eq!(refusal.code(), Code::InvalidProbabilisticModel);
        let message = refusal.to_string();
        assert!(message.contains("trace-subject"), "{message}");
        assert!(message.contains("window aggregates (FR-194)"), "{message}");
        let region = refusal.region().expect("the subject is located");
        let (start, end) = (region.start() as usize, region.end() as usize);
        assert_eq!(&unit[start..end], "Reading");
    }

    /// FR-186-AC-2 (TC-621 step 2), at the CLI's compile: probability
    /// thresholds must be strictly between 0 and 1, and the endpoints have
    /// their equivalent qualitative forms.
    #[trace("TC-621", "FR-186-AC-2")]
    #[test]
    fn qualitative_threshold_diagnostics_explain_ranges_and_endpoints() {
        let refusal_for = |threshold: &str| {
            let unit = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
                 probabilistic C using ev on Service under Steady on origin \
                 {{ probability >= {threshold} [ holds(true) ] }}\n"
            );
            compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::PackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            )
            .expect_err("an out-of-range probability threshold is refused")
        };

        let invalid_99 = refusal_for("99");
        assert_eq!(invalid_99.code(), Code::InvalidProbabilisticModel);
        let message_99 = invalid_99.to_string();
        assert!(
            message_99.contains("invalid_probabilistic_model (qualitative-threshold)"),
            "{message_99}"
        );
        assert!(
            message_99.contains("strictly between 0 and 1"),
            "{message_99}"
        );
        assert!(message_99.contains("`0.99`, not `99`"), "{message_99}");
        assert!(!message_99.contains("possible property"), "{message_99}");
        assert!(!message_99.contains("`always` claim"), "{message_99}");
        assert!(!contains_adr_number(&message_99), "{message_99}");

        let zero = refusal_for("0");
        assert_eq!(zero.code(), Code::InvalidProbabilisticModel);
        let message_zero = zero.to_string();
        assert!(
            message_zero.contains("`possible` property"),
            "{message_zero}"
        );
        assert!(!message_zero.contains("`always` claim"), "{message_zero}");
        assert!(!contains_adr_number(&message_zero), "{message_zero}");

        let one = refusal_for("1");
        assert_eq!(one.code(), Code::InvalidProbabilisticModel);
        let message_one = one.to_string();
        assert!(message_one.contains("`always` claim"), "{message_one}");
        assert!(
            !message_one.contains("`possible` property"),
            "{message_one}"
        );
        assert!(!contains_adr_number(&message_one), "{message_one}");
    }

    fn contains_adr_number(message: &str) -> bool {
        message
            .as_bytes()
            .windows(5)
            .any(|window| window[..4] == *b"ADR-" && window[4].is_ascii_digit())
    }

    /// FR-186-AC-3 (TC-621 step 3): the diagnostics of an unbounded event and
    /// of a foreign workload read as the FR states them, and a fraction bound
    /// outside (0, 1) is not advised as a qualitative claim.
    #[trace("TC-621", "FR-186-AC-3")]
    #[test]
    fn the_event_and_workload_diagnostics_read_as_the_requirement_states_them() {
        use filament_semantic_value::location::{
            ExpressionLocation as Location, ExpressionOwner as Origin,
        };
        use fsl_semantics::check::{CheckCause, ProbabilisticCause, SemanticCheckRefusal};
        let render = |cause: ProbabilisticCause| {
            CompileRefusal::Check {
                refusals: crate::spine::CheckRefusals::at_first(
                    vec![SemanticCheckRefusal {
                        location: Location::root(Origin::Expression),
                        cause: Box::new(CheckCause::Probabilistic(Box::new(cause))),
                    }],
                    None,
                )
                .expect("a check refusal names a cause"),
            }
            .to_string()
        };
        let span = fsl_foundation::Span { start: 0, end: 1 };
        let message = render(ProbabilisticCause::UnboundedEvent {
            claim: "NoFault".to_owned(),
            span,
        });
        assert!(message.contains("unbounded-event"), "{message}");
        assert!(message.contains("needs a finite window"), "{message}");
        let message = render(ProbabilisticCause::ForeignWorkload {
            claim: "NoFault".to_owned(),
            workload: "Throttle".to_owned(),
            model: "Service".to_owned(),
            span,
        });
        assert!(message.contains("foreign-workload"), "{message}");
        assert!(
            message.contains("`Throttle`") && message.contains("`Service`"),
            "{message}"
        );
        let message = render(ProbabilisticCause::FractionBound {
            claim: "Monthly".to_owned(),
            span,
        });
        assert!(message.contains("fraction-bound-out-of-range"), "{message}");
        assert!(message.contains("strictly between 0 and 1"), "{message}");
        assert!(
            !message.contains("TP-2") && !message.contains("possible property"),
            "{message}"
        );
    }

    /// FR-186-AC-2 (TC-621 step 2): the diagnostic of a threshold whose
    /// dimension is not the reward's names both dimensions.
    #[trace("TC-621", "FR-186-AC-2")]
    #[test]
    fn a_unit_mismatch_names_the_dimensions() {
        use filament_semantic_value::location::{
            ExpressionLocation as Location, ExpressionOwner as Origin,
        };
        use fsl_semantics::check::{CheckCause, ProbabilisticCause, SemanticCheckRefusal};
        let refusal = CompileRefusal::Check {
            refusals: crate::spine::CheckRefusals::at_first(
                vec![SemanticCheckRefusal {
                    location: Location::root(Origin::Expression),
                    cause: Box::new(CheckCause::Probabilistic(Box::new(
                        ProbabilisticCause::UnitMismatch {
                            claim: "P95".to_owned(),
                            threshold: "Length".to_owned(),
                            reward: "Time".to_owned(),
                            span: fsl_foundation::Span { start: 0, end: 1 },
                        },
                    ))),
                }],
                None,
            )
            .expect("a check refusal names a cause"),
        };
        let message = refusal.to_string();
        assert!(message.contains("ill_typed (unit-mismatch)"), "{message}");
        assert!(
            message.contains("`Length`") && message.contains("`Time`"),
            "{message}"
        );
    }

    /// SR-771 FND-005 (SR-770 FND-001): the check-stage guard the rename
    /// above no longer gave. A protocol that names no model at all (so the
    /// assembler has nothing to refuse) but holds unchecked garbage -- an
    /// undeclared input and role type, a `send` via an undeclared channel,
    /// an undeclared binder type and ill-typed bodies -- still refuses at
    /// check, through the whole front-end pipeline, rather than compiling
    /// with the protocol silently missing from the emitted package.
    #[test]
    fn a_protocol_with_unchecked_garbage_content_does_not_compile_silently() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function f using v(): Boolean pure { true }\n\
            protocol Flow using p over (input: Nope::Input) on origin {\n\
            role R on Nope::Actor;\n\
            run sequence Main {\n\
            send S via Nope as (x: Undeclared) { 1 + true };\n\
            }\n\
            finish End as (outcome: Boolean) { 1 + true };\n\
            }\n";
        let refusal = compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        )
        .expect_err("a protocol with unchecked content must not compile to a package");
        match refusal.as_ref() {
            CompileRefusal::Check { refusals } => {
                // Every part is checked now: the undeclared input, role and
                // binder types and the undeclared channel each refuse.
                assert!(
                    refusals.iter().any(|refusal| matches!(
                        refusal.cause.as_ref(),
                        fsl_semantics::check::CheckCause::ProtocolAnchor(cause)
                            if matches!(
                                cause.as_ref(),
                                fsl_semantics::check::ProtocolAnchorCause::MissingChannel { node, .. } if node == "S"
                            )
                    )),
                    "{refusals:?}"
                );
            }
            other => panic!("a Check refusal, got {other:?}"),
        }
    }

    /// The unit `header` declares, compiled through the spine's operations.
    fn compile_header(header: &str) -> Result<super::ComposedUnit, Box<CompileRefusal>> {
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n{header}\
             function f using v(): Boolean pure {{ true }}\n"
        );
        compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        )
    }

    fn profile_line(alias: &str, identity: &str) -> String {
        format!("profile {alias} = \"{identity}\";\n")
    }

    fn profile_refusals(refusal: &CompileRefusal) -> &[fsl_semantics::check::ProfileRefusal] {
        let CompileRefusal::Profile { refusals, .. } = refusal else {
            panic!("expected a profile refusal, got {refusal:?}");
        };
        refusals
    }

    /// FR-110 (TC-490): E3 resolves a header profile by identity alone. It
    /// admits the `root` role and refuses every other identity with its
    /// typed code and cause, all of them in
    /// source order.
    #[trace(
        "TC-490",
        "FR-110-AC-1",
        "FR-110-AC-2",
        "FR-110-AC-3",
        "FR-110-AC-6",
        "FR-049-AC-10"
    )]
    #[test]
    fn a_header_profile_resolves_by_identity_against_the_root_row() {
        let root = DefinitionRole::Root.reference();

        // Step 1 (AC-1): compiles; the lock selects the root row once.
        let compiled =
            compile_header(&profile_line("v", &root.identity)).expect("the root identity resolves");
        let wire: serde_json::Value = serde_json::from_slice(compiled.emitted.bytes()).unwrap();
        assert_eq!(wire["lock"]["profile_selections"], serde_json::json!([]));
        let selected: Vec<_> = wire["lock"]["definition_selections"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| row["identity"] == root.identity)
            .collect();
        assert_eq!(selected, [&serde_json::to_value(&root).unwrap()]);

        // Step 2 (AC-2): an identity in no catalog.
        let header = profile_line("v", "test:unknown-profile");
        let refusal = compile_header(&header).expect_err("an unknown identity refuses");
        assert_eq!(refusal.stage(), SpineStage::Assembly);
        assert_eq!(refusal.code(), Code::UnknownProfile);
        let [first] = profile_refusals(&refusal) else {
            panic!("expected one refusal");
        };
        assert_eq!(first.cause(), "unsupported-selection");
        assert_eq!(first.alias, "v");
        assert_eq!(first.selected, "test:unknown-profile");
        assert_eq!(first.required_role, DefinitionRole::Root);
        let unit = format!("language \"ix:native\" edition \"1-draft\";\n{header}");
        let region = refusal.region().expect("the refusal is located");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(&unit[start..end], "\"test:unknown-profile\"");

        // Step 3 (AC-3): another closed role's identity.
        for role in [DefinitionRole::IeeeProfile, DefinitionRole::Edition] {
            let reference = role.reference();
            let refusal = compile_header(&profile_line("v", &reference.identity))
                .expect_err("another row's identity refuses");
            assert_eq!(refusal.code(), Code::UnknownProfile);
            let [first] = profile_refusals(&refusal) else {
                panic!("expected one refusal");
            };
            assert_eq!(first.cause(), "wrong-selection-role");
            assert_eq!(first.selected, reference.identity);
            assert_eq!(first.required_role, DefinitionRole::Root);
        }

        // Step 4 (AC-6): every refusing profile, in source order.
        let ieee = DefinitionRole::IeeeProfile.reference();
        let header = format!(
            "{}{}{}",
            profile_line("v", &root.identity),
            profile_line("w", &ieee.identity),
            profile_line("x", "test:unknown-profile"),
        );
        let refusal = compile_header(&header).expect_err("w and x refuse");
        let both = profile_refusals(&refusal);
        assert_eq!(
            both.iter()
                .map(|r| (r.alias.as_str(), r.cause()))
                .collect::<Vec<_>>(),
            [
                ("w", "wrong-selection-role"),
                ("x", "unsupported-selection")
            ]
        );
        compile_header(&format!(
            "{}{}",
            profile_line("v", &root.identity),
            profile_line("u", &root.identity)
        ))
        .expect("two root selections resolve");
    }

    /// FR-110-AC-5 (TC-490): a header profile is
    /// `profile <alias> = "<identity>";`. Any token after the identity, a
    /// `version` or `digest` clause included, is a syntax error at that
    /// token, at S1, before E3, and no package is produced.
    #[trace("TC-490", "FR-110-AC-5")]
    #[test]
    fn a_token_after_a_header_profile_identity_is_a_syntax_error() {
        for trailing in [
            " version \"1-draft.2\"",
            " digest \"sha256:aaaa\"",
            " \"extra\"",
        ] {
            let header = format!("profile v = \"filament.value.complete/v1\"{trailing};\n");
            let refusal = compile_header(&header).expect_err("a trailing token refuses");
            assert_eq!(refusal.stage(), SpineStage::Source, "{trailing}");
            assert_eq!(refusal.code(), Code::InvalidSyntax, "{trailing}");
            let unit = format!("language \"ix:native\" edition \"1-draft\";\n{header}");
            let region = refusal.region().expect("the refusal is located");
            let start = usize::try_from(region.start()).unwrap();
            assert_eq!(
                start,
                unit.find(trailing.trim_start()).unwrap(),
                "{trailing}"
            );
        }
    }

    /// FR-091-AC-24 (ADR-015 D-1): with no library supplied, the S4 source
    /// resolution refuses an `import` at stage `intake`, before assembly, as
    /// `missing_import`/`missing-selection` at the import's identity string,
    /// rather than drop the import from the package it emits.
    #[trace("TC-405", "FR-091-AC-24")]
    #[test]
    fn an_import_no_dependency_input_supplies_refuses() {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             import \"test/units\" as u;\n\
             function f using v(): Boolean pure { true }\n";
        let refusal = compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::PackageInput::new(),
            &DependencyInput::default(),
            SpineLimits::default(),
        )
        .expect_err("no dependency input supplies test/units");
        assert_eq!(refusal.stage(), SpineStage::Intake);
        assert_eq!(refusal.code(), Code::MissingImport);
        let CompileRefusal::Import {
            refusal: import, ..
        } = &*refusal
        else {
            panic!("expected an import refusal, got {refusal:?}");
        };
        assert!(
            matches!(import, ImportRefusal::MissingSelection { identity } if identity.as_str() == "test/units"),
            "{import:?}"
        );
        assert_eq!(import.cause(), Some("missing-selection"));
        let region = refusal.region().expect("the refusal is located");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(&unit[start..end], "\"test/units\"");
    }

    /// FR-027-AC-8 (TC-435 step 6): an emission that would omit part of the
    /// checked graph refuses at the emit stage as `unsupported_projection`.
    /// No complete-V1 source reaches it through the CLI yet, since every
    /// construct S3 checks today has a v2 form.
    #[trace("TC-435", "FR-027-AC-8")]
    #[test]
    fn an_omitting_emission_refuses_at_the_emit_stage() {
        let refusal = CompileRefusal::Omitted(Vec::new());
        assert_eq!(refusal.stage(), SpineStage::Emit);
        assert_eq!(refusal.code(), Code::UnsupportedProjection);
        assert!(refusal.region().is_none());
    }
    /// A join signature spells every parameter type in source syntax, not
    /// its debug form.
    #[test]
    fn join_signature_types_are_spelled_in_source_syntax() {
        use filament_exact::{
            CardinalityBound, CollectionKind, CollectionType, FloatType, IeeeWidth, NodeKey,
            RoundingMode, TextProfile, TextType,
        };
        let sequence = ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Integer,
            Some(CardinalityBound::new(1, 4).unwrap()),
        ));
        let composite = NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("node".into())],
            0xab,
        )
        .expect("a fixture key");
        let cases = [
            (
                ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
                "Float64",
            ),
            (
                ValueType::Float(FloatType::new(
                    IeeeWidth::Binary32,
                    RoundingMode::NearestEven,
                )),
                "Float32[nearest-even]",
            ),
            (
                ValueType::Text(TextType::new(0, 8, TextProfile::Nfc).unwrap()),
                "Text[0, 8; nfc]",
            ),
            (sequence.clone(), "Sequence<Integer>[1, 4]"),
            (
                ValueType::Option(std::sync::Arc::new(sequence)),
                "Option<Sequence<Integer>[1, 4]>",
            ),
            (
                ValueType::Composite(composite.clone()),
                &format!("Composite[{composite}]"),
            ),
        ];
        for (value_type, expected) in cases {
            assert_eq!(super::value_type_source(&value_type), expected);
        }
        assert_eq!(
            super::signature_source(&[ValueType::Boolean, ValueType::String]),
            "(Boolean, String)"
        );
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::value_type_source;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference type is spelled as the
    /// `Reference<Clock>` the source writes.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_type_is_spelled_as_a_clock_reference() {
        assert_eq!(
            value_type_source(&filament_exact::ValueType::ClockReference),
            "Reference<Clock>"
        );
    }
}

#[cfg(test)]
mod deep_type_tests {
    use super::value_type_source;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: a type nested 100,000 deep is spelled on a 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn deep_type_spells_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value_type = ValueType::Boolean;
                for _ in 0..100_000 {
                    value_type = ValueType::option(value_type);
                }
                let spelled = value_type_source(&value_type);
                assert_eq!(spelled.len(), 100_000 * "Option<>".len() + "Boolean".len());
            })
            .expect("the thread starts")
            .join()
            .expect("the spelling does not overflow the stack");
    }
}
