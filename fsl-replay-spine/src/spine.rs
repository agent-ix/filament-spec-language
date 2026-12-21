// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-027, FR-098 and FR-278: the spine (ADR-011 §5, §7.3 M-6a; ADR-013
//! O-26). Complete-V1 source enters S1 and goes through the stage APIs in
//! DAG order: S1 (`fsl_cst::parse`), S2 (`fsl_forms::build_unit`), I1
//! (`model::intake::admit_unit`, the unit's `model` declarations against
//! the supplied domain packages, FR-056), the S4 source resolution of the
//! unit's `import`s against the dependency input (ADR-015 D-1, FR-099), the
//! FR-091 assembler, S3 (`PackageDeclarations::check`), E4
//! (`CheckedPackage::link_with`) and the v2 emitter
//! (`fsl_package::emit`). This module calls them and makes no
//! semantic decision. They are published as four typed operations,
//! [`parse`], [`select`], [`check`] and [`package`], each over a
//! caller-owned [`Cancel`](filament_exact::Cancel) handle (FR-275, FR-276,
//! FR-278); a checked function is called by the crate-internal `execute`.
//!
//! It lives in layer 6 `replay` because its callers are layer 6: `command`'s
//! CLI `compile`, which writes the emitted bytes, and the facade’s replay
//! executor (`fsl_replay::replay`), which recompiles a replay request's
//! source-selected inputs and keeps the in-process checked package
//! (ADR-011 §2.1 E9). No layer below 6 may depend on S1 and S2 together
//! (ADR-011 §6.1), and `replay` may not depend on `command`, so this is the
//! one place the chain is written.

pub use crate::limits::spine_limits::{
    DependencyLimits, EvidenceLimits, ExportLimits, PackageEmissionLimits, ProgressLimits,
    SpineLimits, EMIT_OUTPUT_BYTES_DEFAULT,
    I2_NATIVE_JOIN_STORAGE_DEFAULT,
};
pub(crate) use crate::outcome::front_end_refusal::LocatedAssemblyRefusal;
pub use crate::outcome::front_end_refusal::{
    CheckRefusals, CompileRefusal, DependencyInputRefusal, ImportRefusal, LocatedCheckRefusal,
    NestedRefusal, SourceHolder, UnitListRefusal,
};
pub use crate::outcome::spine_stage::SpineStage;
use fsl_replay_base::outcome::diagnostic::OutcomeDiagnosticExt as _;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

pub use filament_semantic_value::checking::CheckingLimits;
use fsl_cst::CompleteDiagnostic;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion};
use fsl_foundation::{SourceIdentity, Span};
pub use fsl_package_base::{
    ClockSelectionCause, ClockSelectionDeclaration, ClockSelectionRefusal, EmitRefusal,
};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

mod writer;
pub use writer::SourceWriter;

pub mod call_requirements;
pub mod call_site;
pub mod clocks;
pub mod compile;
pub mod run_vocabulary;
pub use run_vocabulary::{
    ClauseRunStage, OperationName, PackageAtomAttributionFailure, DEFAULT_MODEL_MAX_CANDIDATES,
    SAMPLE_AUTHORITY,
};
#[cfg(feature = "filament-extraction")]
mod filament_fences;
pub mod front_end_report;
#[cfg(feature = "filament-extraction")]
pub(crate) use front_end_report::check_category_and_diagnostics;
pub mod lifecycle;
#[cfg(feature = "filament-extraction")]
mod native_fences;
pub mod protocol_replay;
mod relationships;
pub use crate::outcome::front_end_values::FenceCheckCause;
pub use crate::shared_wire::request_clocks::{InvalidClock, RequestClocks};
/// FR-527's TL mapping table and the native valuation a TL cross-evaluation
/// reads (FR-757, FR-931), for the command adapter's correspondence stage.
pub use crate::spine_eval_api::{
    SpineEvalAtomReading as AtomReading, SpineEvalLateCutoff as LateCutoff,
    SpineEvalObservedValuation as ObservedValuation, SpineEvalStampInterval as StampInterval,
    SpineEvalTemporalOutcome as TemporalOutcome, SpineEvalTemporalRefusal as TemporalRefusal,
    SpineEvalValueInvariantEvaluation as ValueInvariantEvaluation,
};
pub use call::relationship_call_outcome;
pub use clocks::{
    request_available_package_selections, request_check_selections, request_model_selections,
    request_package_selections,
};
pub(crate) use clocks::{request_library_selections, ClockLocator};
#[cfg(feature = "filament-extraction")]
pub use filament_fences::{
    check_fences, FenceArtifact, FenceArtifactMetadata, FenceCheckRequest, FenceDiagnostic,
    FenceReport, FenceResult, FilamentFenceCheckCause,
};
pub use fsl_package_base::TemporalClockSelection;
pub use fsl_package_read::checked_views::{
    support_of as tl_support_of, Closure as TlClosure, Support as TlSupport, Target as TlTarget,
    Unmatched as TlUnmatched,
};
#[cfg(feature = "filament-extraction")]
pub use native_fences::{
    check_native_fences, CheckLimits, NativeFenceDiagnostic, NativeFenceReport, NativeFenceRequest,
    NativeFenceResult, NativeFenceUnit,
};
pub use relationships::package_selection as relationship_package_selection;
pub use relationships::{
    invalid_snapshot_relationship_identity, snapshot_relationship_member,
    unknown_snapshot_relationship, RelationshipSelection,
};
mod subject;
pub use crate::outcome::front_end_values::ParseReport;
pub use fsl_replay_base::spine::protocol_structure::vocabulary::StructureError;
#[cfg(feature = "test-support")]
pub(crate) use lifecycle::check_for_continuation;
#[cfg(feature = "test-support")]
pub use lifecycle::package_with_temporal_selections_and_probe;
pub use lifecycle::{
    admit_parsed_unit_list, check, check_units, check_with_profile_catalog,
    core_vocabulary, extension_forms, package, package_with_temporal_selections, parse,
    parse_selecting_extensions, parse_selecting_extensions_context,
    parse_with_context, parse_with_extensions, parse_with_extensions_context, preflight_unit_list,
    refusal_or_fault, select, select_units, AdmittedModels, AdmittedUnitList, CheckSubject,
    CheckedUnit, EmittedUnit, FrontEndFailure, FrontEndFailurePayload, FrontEndStop, ObligationState,
    ParseRequest, ParsedUnitSource, PendingObligation, PositionCheckOptions, PreparedPositionInputs,
    ProfileCatalogInput, ProfileCheckFailure,
    ProtocolCheckSite, TypeDeclaration, TypeReport, TypeRequirement, UnitCheckOptions,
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
mod composition_fixture;
#[cfg(test)]
mod source_owner_tests;
#[cfg(test)]
pub(crate) use composition_fixture::{
    compose, compose_in_mode, ComposeFailure, ComposeModes, ComposedUnit,
};

pub mod bind;
pub use bind::{
    admission_evidence, bind_scalar_operands, BindIdentityCause, BindOutcome, BindRefusal,
    BoundOperand, BoundScalarOperands, OperandSource, ScalarOccurrence,
};

pub mod call;
pub mod identity_form;
pub mod package_call;
pub mod run_value;
pub use crate::outcome::call_record::{CallIncomplete, CallLocus, CallRefusal};
pub use call::{
    run, Call, CallArgument, CallExecution, CallOutcome, CallSnapshot, CallValue, RunRefusal,
    RunRequest, UnsupportedResultReason, WireArgument, DEFAULT_LIVE_OCCURRENCES,
};
pub(crate) use call::{run_reading_with_policy, CallEmissionPolicy};
pub use identity_form::{effective_form, node_key_form, universe_form};
pub use package_call::{
    run_package, DomainPackages, PackageCallResult, PackageRun,
    PackageSourceAttributionFailure, PackageViews,
};
pub use run_value::{
    admit_canonical_value_form, ArgumentDefect, CanonicalValueReadError, UnitBoundDefect,
};

pub mod clause_request;
pub use clause_request::{
    ClauseArgument, ClauseArgumentValue, ClauseRunRequest, ClauseRunSelection, ClauseRunSource,
};
pub mod evidence_ledger;
pub use evidence_ledger::{
    read_evidence_ledger, CorrectionRefusal, EvidenceLedgerFile, EvidenceLedgerReadError,
    RunRelation, EVIDENCE_LEDGER_FORMAT,
};
pub mod ledger_wire;
pub use ledger_wire::{read_ledger, write_ledger};
pub mod progress;
pub use progress::{ProgressLimitReached, ProgressLowerBoundary};
pub mod native_failure;
pub use native_failure::{IdentityEncodingRefusal, NativeConstructionFailure};
pub mod temporal_verdict;
pub use temporal_verdict::{
    FiniteWindowAssessment, ProgressRefusal, TemporalIndeterminateReason, TemporalPositionRefusal,
    TemporalTraceRefusal, TemporalUndefinedCause, TemporalVerdict, TemporalWindowRefusal,
};
pub mod trace_input;
pub use trace_input::{
    sample_position, LateInputs, OverObject, TimedObservation, TimestampedCover,
    TimestampedMissingValuation, TimestampedObservation, TimestampedOrderKey, TimestampedWindow,
    TraceInput,
};

pub mod refinement;
pub use refinement::{
    classify_clause_run, classify_compile, classify_refusal, Classification, ReachedLimit,
    RefinementClass, RefusalCause, RunClassification,
};
pub mod native_result;

mod protocol_proof;

pub use crate::shared_wire::model_step::ModelStepRead;
pub use crate::shared_wire::model_step::ModelTransitionRead;
pub use crate::shared_wire::model_step::StepTag;

pub use native_result::{
    item_run_disposition_value, item_run_result_value, read_labelled, read_native_run_result,
    read_native_run_result_bounded, read_outcome_diagnostics, read_route_result,
    same_clause_run_disposition, temporal_disposition_json, undefined_item_disposition_value,
    write_clause_run_result, write_clause_run_result_for, CallLocation, CallLocusRecord,
    CallOrigin, ClauseRunRecord, ClosureRead, CommandErrorRecord, CounterexampleRead,
    DimensionRead, EffectiveIdRead, FairnessGranularityRead, FairnessKindRead,
    FairnessOperationRead, FairnessRead, GuardRead, IndeterminateReasonRead, ItemRunOutcome,
    Located, ModelBindingRead, NativeRunLimits, NativeRunOutcome, NativeRunReadError,
    NativeRunResult, NativeRunResultError, OutcomeDiagnosticRead, ProgressValueRead,
    ProtocolAnalysisKind, ProtocolAnalysisRecord, ProtocolAnalysisSettlement,
    ProtocolIncompleteCause, ProtocolInconclusiveCause, ProtocolProofBasis, ProtocolRecordError,
    ProtocolSettlementEntry, RefusalLocus, RunPosition, RunSpan, SourceRef, TemporalRecord,
    UndefinedLocusRead, UnsupportedDiagnostic,
};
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
    ClauseReadError, ClauseRequestParts, ClauseRunSelectionWire, ClauseSelectionParts, ClauseSelectionPartsKind,
    ClauseSelectionWire, CoverWire, FrameSelectionWire, FunctionSelectionWire, LowerBoundaryWire,
    ObjectReferenceWire, ObservationLimitsWire, OrderKeyWire, ProgressWire, RelationWire,
    SuppliedObservation, TemporalTraceParts, TimestampedParts,
};
// FR-268: the separation check settles a stopped evaluation through
// FR-100's outcome mapping.
pub(crate) use crate::outcome::label::kernel_undefined_reason;

/// `span` as a region of `source`.
fn region(source: &RawSourceRef, span: Span) -> Option<SourceRegion> {
    let start = u64::try_from(span.start).ok()?;
    let end = u64::try_from(span.end).ok()?;
    SourceRegion::new(source.clone(), start, end).ok()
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
}

/// Internal operations on [`DependencyInput`] used by higher replay layers.
#[doc(hidden)]
pub trait DependencyInputExt: Sized {
    /// Refuse a library whose source has the owner of `unit`, the unit
    /// being compiled against this input (ADR-013 O-04).
    fn check_unit_owner(&self, unit: &SourceIdentity) -> Result<(), DependencyInputRefusal>;
}

impl DependencyInputExt for DependencyInput {
    fn check_unit_owner(&self, unit: &SourceIdentity) -> Result<(), DependencyInputRefusal> {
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

/// The public entry to the source-diagnostic projection in
/// the crate-private `project_source_diagnostic`. It lives in the
/// spine because it takes S1's pre-check diagnostic, which ADR-032 CK-3
/// keeps out of stage-entry parameters.
#[implements("FR-286-AC-15")]
pub fn from_source_diagnostic(
    diagnostic: &CompleteDiagnostic,
) -> crate::outcome::OutcomeDiagnostic {
    crate::outcome::OutcomeDiagnostic::project_source_diagnostic(diagnostic)
}

#[cfg(test)]
mod dependency_tests;

#[cfg(test)]
mod call_location_fixture;

#[cfg(test)]
mod forms_message_tests;

#[cfg(test)]
pub mod fixture_ids;

#[cfg(test)]
pub mod spine_model;

#[cfg(test)]
mod wide_integer_tests;

#[cfg(test)]
mod stop_tests;

#[cfg(test)]
mod tests {
    use super::{
        compose, CompileRefusal, ComposeFailure, DependencyInput,
        ImportRefusal, SpineStage,
    };
    use crate::limits::spine_limits::SpineLimits;
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin,
    };
    use fsl_foundation::{Code, SourceIdentity, Span};
    use fsl_semantics::check::Edge;
    use fsl_semantics::check::{CheckCause, ProtocolAnchorCause, SemanticCheckRefusal};
    use fsl_semantics::value::DefinitionRole;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("TC-1339", "FR-534-AC-3")]
    #[test]
    fn declared_type_storage_requests_reach_compile_diagnostics() {
        use filament_checked::model::state_graph::PredicateRole;
        use filament_exact::{Needed, PhysicalStop};
        use fsl_semantics::check::{
            CheckingStage, SlotKind, StateGraphCause, StateModelRefusal, TemporalCause,
        };
        for (amount, _unit) in [
            (13, "bytes"),
            (31, "additional-elements"),
        ] {
            for (capacity, field, tag) in [
                (false, "requested", "allocation-failed"),
                (true, "upstream", "reservation-size-overflow"),
            ] {
                let cause = || {
                    if capacity {
                        CheckCause::TypeCheckStorage(PhysicalStop::Capacity {
                            requested: Needed::from_size(amount),
                        })
                    } else {
                        CheckCause::TypeCheckStorage(PhysicalStop::Allocation {
                            requested_bytes: amount as usize,
                        })
                    }
                };
                let span = Span { start: 2, end: 5 };
                let wrapped = [
                    cause(),
                    CheckCause::StateModel(Edge::new(StateModelRefusal {
                        cause: cause(),
                        absent_dereferenced_model_field: false,
                        receiver: None,
                    })),
                    CheckCause::StateGraph(Edge::new(StateGraphCause::Predicate {
                        role: PredicateRole::Target,
                        span,
                        cause: Box::new(cause()),
                    })),
                    CheckCause::Temporal(Edge::new(TemporalCause::TimedPredicate {
                        span,
                        cause: Box::new(cause()),
                    })),
                    CheckCause::Temporal(Edge::new(TemporalCause::Multiple {
                        causes: vec![
                            TemporalCause::TimedPredicate {
                                span,
                                cause: Box::new(cause()),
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
                        cause: Box::new(cause()),
                    })),
                    CheckCause::ProtocolAnchor(Edge::new(ProtocolAnchorCause::SlotClause {
                        node: "slot".to_owned(),
                        slot: SlotKind::Condition,
                        span,
                        cause: Box::new(cause()),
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
                        Some(BTreeMap::from([(
                            field,
                            if capacity {
                                format!("Exact({amount})")
                            } else {
                                format!("bytes:{amount}")
                            },
                        )]))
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
        use filament_exact::{Needed, PhysicalStop};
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
                    cause: Box::new(CheckCause::TypeCheckStorage(PhysicalStop::Allocation {
                        requested_bytes: 9,
                    })),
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
                        cause: Box::new(CheckCause::TypeCheckStorage(PhysicalStop::Capacity {
                            requested: Needed::Exact(23),
                        })),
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

    /// FR-096 at the CLI's compile: `Typer`'s package-wide node stop on
    /// `not not not true`, after `g`'s one node, under a node limit of 4
    /// is reported at the region of `true`, not the whole body.
    #[trace("TC-378", "FR-096-AC-11")]
    #[test]
    fn a_family_node_stop_is_reported_at_the_node_that_failed() -> Result<(), ComposeFailure> {
        const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.value.complete/v1\";\n\
            function g using v(): Boolean pure { true }\n\
            function f using v(): Boolean pure { not not not true }\n";
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                UNIT.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits {
                    checking: CheckingLimits::new(4),
                    ..SpineLimits::default()
                },
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("a node limit of 4 stops `f` after `g`"),
        };
        assert_eq!(refusal.stage(), SpineStage::Check);
        assert_eq!(refusal.code(), Code::StageLimitExceeded);
        let region = refusal.region().expect("the stop is located");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(&UNIT[start..end], "true");
        assert_eq!(start, UNIT.rfind("true").unwrap());
        Ok(())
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
    fn a_protocol_naming_an_undeclared_model_does_not_compile_silently(
    ) -> Result<(), ComposeFailure> {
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
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("a protocol naming an undeclared model must not compile to a package"),
        };
        match refusal.as_ref() {
            CompileRefusal::Assembly { refusal } => {
                assert!(
                    refusal.errors().any(|error| matches!(
                        error.cause,
                        fsl_semantics::check::AssemblyCause::UnresolvedTypeName { .. }
                    )),
                    "{refusal:?}"
                );
            }
            other => panic!("an Assembly refusal, got {other:?}"),
        }
        Ok(())
    }

    /// FR-186-AC-3 (TC-621 step 3), at the CLI's compile: a `probabilistic`
    /// claim over a trace subject is refused, and the diagnostic names window
    /// aggregates as the form for observed statistics.
    #[trace("TC-621", "FR-186-AC-3")]
    #[test]
    fn a_claim_over_a_trace_subject_names_window_aggregates() -> Result<(), ComposeFailure> {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
            profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
            record Reading { level: Integer; }\n\
            probabilistic C using ev on Reading under Steady on origin \
            { probability >= 0.9 [ holds(true) ] }\n";
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("a trace subject is refused"),
        };
        assert_eq!(refusal.stage(), SpineStage::Check);
        assert_eq!(refusal.code(), Code::InvalidProbabilisticModel);
        let message = refusal.to_string();
        assert!(message.contains("trace-subject"), "{message}");
        assert!(message.contains("window aggregates (FR-194)"), "{message}");
        let region = refusal.region().expect("the subject is located");
        let (start, end) = (region.start() as usize, region.end() as usize);
        assert_eq!(&unit[start..end], "Reading");
        Ok(())
    }

    /// FR-186-AC-2 (TC-621 step 2), at the CLI's compile: probability
    /// thresholds must be strictly between 0 and 1, and the endpoints have
    /// their equivalent qualitative forms.
    #[trace("TC-621", "FR-186-AC-2")]
    #[test]
    fn qualitative_threshold_diagnostics_explain_ranges_and_endpoints(
    ) -> Result<(), ComposeFailure> {
        let refusal_for = |threshold: &str| -> Result<Box<CompileRefusal>, ComposeFailure> {
            let unit = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
                 probabilistic C using ev on Service under Steady on origin \
                 {{ probability >= {threshold} [ holds(true) ] }}\n"
            );
            match compose(
                    SourceIdentity::new("a", "u"),
                    "unit.native",
                    unit.as_bytes(),
                    &fsl_semantics::model::intake::ModelPackageInput::new(),
                    &DependencyInput::default(),
                    SpineLimits::default(),
                ) {
                Err(ComposeFailure::Compile(refusal)) => Ok(refusal),
                Err(failure) => Err(failure),
                Ok(_) => panic!("an out-of-range probability threshold is refused"),
            }
        };

        let invalid_99 = refusal_for("99")?;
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

        let zero = refusal_for("0")?;
        assert_eq!(zero.code(), Code::InvalidProbabilisticModel);
        let message_zero = zero.to_string();
        assert!(
            message_zero.contains("`possible` property"),
            "{message_zero}"
        );
        assert!(!message_zero.contains("`always` claim"), "{message_zero}");
        assert!(!contains_adr_number(&message_zero), "{message_zero}");

        let one = refusal_for("1")?;
        assert_eq!(one.code(), Code::InvalidProbabilisticModel);
        let message_one = one.to_string();
        assert!(message_one.contains("`always` claim"), "{message_one}");
        assert!(
            !message_one.contains("`possible` property"),
            "{message_one}"
        );
        assert!(!contains_adr_number(&message_one), "{message_one}");
        Ok(())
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
    fn a_protocol_with_unchecked_garbage_content_does_not_compile_silently(
    ) -> Result<(), ComposeFailure> {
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
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("a protocol with unchecked content must not compile to a package"),
        };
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
        Ok(())
    }

    /// The unit `header` declares, compiled through the spine's operations.
    fn compile_header(
        header: &str,
    ) -> Result<super::ComposedUnit, ComposeFailure> {
        let unit = format!(
            "language \"ix:native\" edition \"1-draft\";\n{header}\
             function f using v(): Boolean pure {{ true }}\n"
        );
        compose(
            SourceIdentity::new("a", "u"),
            "unit.native",
            unit.as_bytes(),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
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
    fn a_header_profile_resolves_by_identity_against_the_root_row(
    ) -> Result<(), ComposeFailure> {
        let root = DefinitionRole::Root.reference();

        // Step 1 (AC-1): compiles; the lock selects the root row once.
        let compiled = compile_header(&profile_line("v", &root.identity))
            .unwrap_or_else(|failure| std::panic::panic_any(failure));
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
        let refusal = match compile_header(&header) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("an unknown identity refuses"),
        };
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
            let refusal = match compile_header(&profile_line("v", &reference.identity)) {
                Err(ComposeFailure::Compile(refusal)) => refusal,
                Err(failure) => return Err(failure),
                Ok(_) => panic!("another row's identity refuses"),
            };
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
        let refusal = match compile_header(&header) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("w and x refuse"),
        };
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
        .unwrap_or_else(|failure| std::panic::panic_any(failure));
        Ok(())
    }

    /// FR-110-AC-5 (TC-490): a header profile is
    /// `profile <alias> = "<identity>";`. Any token after the identity, a
    /// `version` or `digest` clause included, is a syntax error at that
    /// token, at S1, before E3, and no package is produced.
    #[trace("TC-490", "FR-110-AC-5")]
    #[test]
    fn a_token_after_a_header_profile_identity_is_a_syntax_error(
    ) -> Result<(), ComposeFailure> {
        for trailing in [
            " version \"1-draft.2\"",
            " digest \"sha256:aaaa\"",
            " \"extra\"",
        ] {
            let header = format!("profile v = \"filament.value.complete/v1\"{trailing};\n");
            let refusal = match compile_header(&header) {
                Err(ComposeFailure::Compile(refusal)) => refusal,
                Err(failure) => return Err(failure),
                Ok(_) => panic!("a trailing token refuses"),
            };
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
        Ok(())
    }

    /// FR-091-AC-24 (ADR-015 D-1): with no library supplied, the S4 source
    /// resolution refuses an `import` at stage `intake`, before assembly, as
    /// `missing_import`/`missing-selection` at the import's identity string,
    /// rather than drop the import from the package it emits.
    #[trace("TC-405", "FR-091-AC-24")]
    #[test]
    fn an_import_no_dependency_input_supplies_refuses() -> Result<(), ComposeFailure> {
        let unit = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             import \"test/units\" as u;\n\
             function f using v(): Boolean pure { true }\n";
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("no dependency input supplies test/units"),
        };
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
        Ok(())
    }

    /// FR-753-AC-2 (QSL-4601): a `verify` step whose claim names nothing is
    /// a located S3 refusal through the spine compile, at the claim's name.
    #[trace("FR-753-AC-2")]
    #[test]
    fn a_verify_step_missing_claim_refuses_at_the_claim_name() -> Result<(), ComposeFailure> {
        let unit = "language \"ix:native\" edition \"1-draft\" ; verify sample using sample \
             { check sample claim sample method sample domain sample ; }";
        let refusal = match compose(
                SourceIdentity::new("a", "u"),
                "unit.native",
                unit.as_bytes(),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                &DependencyInput::default(),
                SpineLimits::default(),
            ) {
            Err(ComposeFailure::Compile(refusal)) => refusal,
            Err(failure) => return Err(failure),
            Ok(_) => panic!("the claim names nothing"),
        };
        assert_eq!(refusal.code(), Code::MissingDeclaration, "{refusal:?}");
        let region = refusal.region().expect("the refusal is located");
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(
            (start, &unit[start..end]),
            (
                unit.find("claim sample").unwrap() + "claim ".len(),
                "sample"
            ),
            "{refusal:?}"
        );
        Ok(())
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
}

#[cfg(test)]
mod located_reason_tests;
#[cfg(test)]
mod reference_codec_output_tests;
#[cfg(test)]
pub mod reference_codec_tests;

#[cfg(test)]
use fsl_package_read::reference_catalog::ReferenceCatalog;
#[cfg(test)]
mod carrier_fixture;

#[cfg(feature = "test-support")]
pub mod source_fixture;
#[cfg(feature = "test-support")]
pub mod timed_fixture;

/// Compile a checked test declaration with the spine's fixture emission limits.
#[cfg(feature = "test-support")]
pub fn fixture_emission(
    package: &fsl_package_base::CheckedPackage,
) -> Result<std::sync::Arc<fsl_package_base::Emission>, fsl_package_base::EmitRefusal> {
    fsl_package::emit(
        package,
        &fsl_package::EmitRequest::new(fsl_package_base::EmitLimits::fixture()),
    )
}
