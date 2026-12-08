// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098 (ADR-013 O-26, C-13, TK-01; ADR-011 §2.1 E9, §4, §6.1): the
//! replay executor entry, [`replay`].
//!
//! It reads the request (FR-071), recompiles the one source unit the
//! package reference names through the spine ([`crate::spine::parse`],
//! S1 to S4) from the byte provision, selects the function by
//! its `QualifiedName` in the recompiled package's declarations, joins the
//! replay source's arguments to the function's parameters by parameter node
//! id (an id names a parameter only by lookup in the recompiled
//! package), calls it through S6a (`CheckedPackage::call`) and
//! settles the verdict against the counterexample's. No `CheckedPackage` is
//! built from wire bytes, and nothing is read from a path, environment
//! variable or search location.
//!
//! Every failure before a verdict is a [`ReplayRefusal`], and no partial
//! result accompanies it. A replay that runs and disagrees with the
//! counterexample, including an S6a outcome that completed no value,
//! settles `inconclusive` with its typed cause and is never repaired
//! ([`crate::ReplayResult`]).

use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{
    Cancel, CancelCause, LimitKind, Meter, NodeKey, Origin, Outcome, Role, ScalarLimits, Value,
    ValueType,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::CatalogCoded;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::EnvironmentFailure;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::{
    SuppliedCause, SuppliedEvent, SuppliedFailure, SuppliedLocus, SuppliedRun, SuppliedStop,
    UnsupportedHelperStop,
};
use filament_semantic_value::value_path::{
    InvocationBinding, InvocationIdentity, RuntimeValuePath, ValuePathSubject,
};
use fsl_eval::temporal::{evaluate_observed, TemporalPosition, TemporalRefusal, TemporalTrace};
use fsl_eval::value::{
    input_refusal_code, supplied_stop_cause, supplied_stop_code, CheckedPackageEvaluation,
};
use fsl_foundation::{Code, SourceIdentity};
use fsl_package::CheckedPackage;
use fsl_semantics::check::{Capability, CheckedInterval};
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::environment_stage::{membership_failure_cause, membership_failure_code};
use ix_trace_rs::implements;

#[implements("FR-630-AC-13")]
fn refinement_package_catalog(
    refusal: &fsl_eval::simulation::model::PendingPackageForm,
) -> (Code, Option<&'static str>) {
    use fsl_eval::simulation::model::PendingPackageForm as Input;
    use fsl_package::{BareSelectionFailure as Selection, SlotSelectionFailure as Slot};
    match refusal {
        Input::World(Selection::NativeJoin(failure))
        | Input::Reward(Selection::NativeJoin(failure)) => failure.limit().map_or(
            (Code::RuntimeInvariant, Some("established-invariant-broken")),
            |limit| {
                (
                    Code::from_code(limit.catalog_code().code()).unwrap_or(Code::RuntimeInvariant),
                    Some(limit.catalog_code().cause()),
                )
            },
        ),
        Input::Model(AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)) => (
            Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
            Some(record.catalog.cause()),
        ),
        Input::Model(AdmissionFailure::Fault(_)) => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
        Input::Operations(refusal) => {
            let Some(catalog) = refusal
                .errors
                .first()
                .map(|error| error.cause.catalog_code())
            else {
                return (Code::RuntimeInvariant, Some("established-invariant-broken"));
            };
            (
                Code::from_code(catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(catalog.cause()),
            )
        }
        Input::World(
            Selection::Unsupported(view)
            | Selection::FunctionParameterType { view, .. }
            | Selection::FunctionResultType { view, .. },
        )
        | Input::Reward(
            Selection::Unsupported(view)
            | Selection::FunctionParameterType { view, .. }
            | Selection::FunctionResultType { view, .. },
        ) => {
            let (code, cause) = view.catalog();
            (
                Code::from_code(code).unwrap_or(Code::RuntimeInvariant),
                Some(cause),
            )
        }
        Input::World(Selection::Identity(_) | Selection::Equality(_))
        | Input::Reward(Selection::Identity(_) | Selection::Equality(_)) => {
            (Code::UnknownRequiredFeature, Some("unsupported-feature"))
        }
        Input::World(Selection::Slot(Slot::Fault(fault)))
        | Input::Reward(Selection::Slot(Slot::Fault(fault))) => {
            let catalog = fault.catalog_code();
            (
                Code::from_code(catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(catalog.cause()),
            )
        }
        Input::World(Selection::Slot(
            Slot::MissingNode(_) | Slot::MalformedNode(_) | Slot::MissingMember { .. },
        ))
        | Input::Reward(Selection::Slot(
            Slot::MissingNode(_) | Slot::MalformedNode(_) | Slot::MissingMember { .. },
        )) => (Code::InvalidRuntimeInput, Some("invalid-value")),
        Input::Form { .. }
        | Input::MultipleTimedPreconditions { .. }
        | Input::MultipleTimedPostconditions { .. }
        | Input::Probabilistic(_) => (Code::UnsupportedConstruct, Some("not-yet-implemented")),
        Input::SourceModel(_) | Input::ProbabilisticNodes(_) => {
            (Code::RuntimeInvariant, Some("established-invariant-broken"))
        }
    }
}

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::hybrid_replay::{
    exact_replay, static_replay, ExactGap, ExactRecord, ExactReplay, HybridCounterexample,
    HybridCounterexampleKind, HybridReplayMeter, HybridReplayRefusal, ReplayRecord, TraceRefusal,
};
use crate::identity::{DefinitionSourceRef, ProfileSelection};
use crate::limits::CallerLimits;
use crate::outcome::hint::MissingSelection;
use crate::request::StageLimits;
use crate::request::{ReplayPackage, ReplayRequest, ReplayRequestRefusal, ReplayRequestWire};
use crate::result::{
    EvaluatedValue, HybridReplayRecord, HybridReplayResult, HybridReplaySettlement, InputArmResult,
    ObservedTemporalResult, ReplayResult, ReplayResultVerdict, WitnessArmResult, WitnessCheck,
};
use crate::spine::{
    self, CompileRefusal, DependencyInput, DependencyInputRefusal, ParseRequest, SpineLimits,
    SuppliedLibrary,
};
use crate::target::{ReplayEntry, ReplayTarget, TargetMember};
use crate::witness::{
    DecodeRefusal, EnvelopeSource, FrameOperation, ReplaySource, WitnessBinding, WitnessValue,
    WitnessValueType,
};
use argument::Stopped;
use filament_exact::Identifier;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_foundation::QualifiedName;
use fsl_foundation::Setting;
use fsl_package::ObligationIdentity;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, population_universe_for, AdmissionFailure, DocumentRef, ObservationForm,
};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::mem::size_of;

mod argument;
mod object_environment;
pub use object_environment::{ObjectEnvironmentFailure, Unresolved};
pub(crate) mod frame;
pub use frame::{replay_frame, FrameIdentityMismatch, FrameReplayResult};

mod composite_domain;
mod composite_parity;
mod composite_site;
mod operator_parity;
mod parity_identity;
pub(crate) use parity_identity::process_provider_obligation;
pub use parity_identity::{
    parity_obligation, value_parity_obligation, BoundEntries, Domain, IdentityEncodeError,
    ParityArgument, ParityPreimage, ValueParityArgument, ValueParityPreimage,
};
pub(crate) mod scalar_site;
pub use composite_domain::ParityBoundRefusal;
pub use composite_parity::{replay_composite_parity, settle_verified_shadow};
pub use operator_parity::{replay_operator_parity, ScalarIdentityMismatch};

mod value_parity;
pub use value_parity::{replay_value_parity, ValueParityReport, ValueParityResult};

mod state_clause;
pub(crate) use state_clause::{
    clone_witness_with_funding, prepare_state_clause, separating_records_equal_with_funding,
    separation_refusal,
};
pub use state_clause::{replay_state_clause, ClauseIdentityMismatch, StateClauseReplayResult};
#[cfg(test)]
pub(crate) use state_clause::{separate, settle_separation, stopped_reason, SeparationOutcome};

/// The S1 limit a request names that is above this executor's reader
/// limit (ADR-013 O-26: "a limit above the reader limit").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LimitAboveReader {
    /// The request's `s1.input_bytes` entry.
    pub requested: u64,
    /// The reader limit: `replay.input_bytes`, the most bytes any admitted
    /// request can carry.
    pub reader: u64,
}

/// Why a `frame_operation` object is not the operation's declaring object
/// (FR-116, FSpec FR-323).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MalformedOperationReason {
    /// The object names a declaration that is no operation owner (not an
    /// object type, a process or a state machine: a value type, an enum, a
    /// record). The variant keeps its name from before processes and state
    /// machines were owners.
    #[error("the object names a declaration that cannot declare operations")]
    NotAnObjectType,
    /// The object only inherits the operation; the target names the
    /// declaring object.
    #[error("the object only inherits the operation")]
    OnlyInherited,
}

/// Why the replay's read of the run's package bytes refused (FR-940).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageReadRefusal {
    /// The bytes are not a readable package document.
    #[error("invalid_package: the bytes are not a readable package document")]
    Malformed,
    /// The read could not allocate the bytes it retains.
    #[error("resource_exhausted: the read could not allocate the package bytes")]
    Allocation,
}

/// FR-531 producer-side handoff mapping for identity-row admission.
#[implements("FR-531-AC-61")]
fn producer_handoff_identities_refusal(
    refusal: fsl_package::IdentityFileRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package::IdentityFileRefusal::Native(error) => producer_native_join_refusal(
            fsl_package::NativeJoinFailure::from(error),
            budget,
            "handoff-identities-admit",
        ),
        fsl_package::IdentityFileRefusal::Rows(error) => producer_native_join_refusal(
            fsl_package::NativeJoinFailure::Rows(error),
            budget,
            "handoff-identities-admit",
        ),
        _ => crate::fault::fault("handoff-identities-admit"),
    }
}

/// FR-531 producer-side handoff mapping for dependency joins.
#[implements("FR-531-AC-61")]
fn producer_handoff_join_refusal(
    refusal: fsl_package::DependencyJoinRefusal,
    budget: &filament_contract_model::NativeJoinBudget,
) -> ReplayRefusal {
    match refusal {
        fsl_package::DependencyJoinRefusal::Name { .. } => {
            ReplayRefusal::PackageRead(PackageReadRefusal::Malformed)
        }
        fsl_package::DependencyJoinRefusal::Native(failure) => {
            producer_native_join_refusal(failure, budget, "handoff-supply-joins")
        }
    }
}

fn producer_native_join_refusal(
    failure: fsl_package::NativeJoinFailure,
    budget: &filament_contract_model::NativeJoinBudget,
    invariant: &'static str,
) -> ReplayRefusal {
    match failure.with_budget(budget).limit() {
        Some(limit) => ReplayRefusal::Recompile {
            refusal: Box::new(crate::spine::CompileRefusal::Limit(limit.clone())),
            pointer: None,
        },
        None => crate::fault::fault(invariant),
    }
}

/// Why [`replay`] settled no verdict. Each variant is one ADR-013 O-26
/// refusal, with its typed cause; none carries a partial result.
#[derive(Debug, thiserror::Error)]
pub enum ReplayRefusal {
    /// The request's output owner refused exact typed path comparison.
    #[error("runtime value path comparison refused: {0:?}")]
    RuntimeValuePathComparison(fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure),
    /// A checked value copy could not be materialized under its request owner.
    #[error("value materialization refused: {0:?}")]
    ValueMaterialization(
        filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>,
    ),
    /// The protocol witness cause codec refused while reading or retaining its typed payload.
    #[error(transparent)]
    WitnessCodec(#[from] crate::CauseCodecError),
    /// The request output owner refused retaining a hybrid certificate rejection.
    #[error("hybrid certificate rejection {rejection:?} retention refused: {failure:?}")]
    CertificateRetention {
        /// The original rejected certificate rule and pointer.
        rejection: crate::hybrid_replay::Rejection,
        /// The exact request-owner refusal, including its counters.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// The request's output owner refused retaining replay's byte materialization.
    #[error("replay output materialization refused: {0:?}")]
    OutputAdmission(fsl_foundation::budget::OutputAdmissionFailure),
    /// The host allocator refused the replay materialization's byte copy.
    #[error(
        "host allocation failed while materializing replay payload: requested {requested} bytes"
    )]
    ReplayMaterializationHostAllocationFailed {
        /// Bytes requested from the host allocator.
        requested: usize,
    },
    /// The replay materialization's reservation size overflowed `usize`.
    #[error("replay materialization reservation size overflowed")]
    ReplayMaterializationReservationSizeOverflow,
    /// A replayed state constraint produced a semantic family incomplete cause.
    #[error("semantic family evaluation incomplete: {0:?}")]
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// Exact consuming-use projection failed; preserve the native replay result
    /// or original refusal without publishing it as a completed verdict.
    #[error("consuming-use source projection refused: {failure}")]
    ConsumingUse {
        /// The original typed projection failure.
        failure: Box<fsl_package::occurrence_source::UseSourceRefusal>,
        /// Replay's original result, retained for diagnosis.
        original: Result<Box<crate::ModelTraceReplayResult>, Box<ReplayRefusal>>,
    },
    /// FR-071: the request did not decode -- an unknown version, an input
    /// absent from the byte provision, or an encoding above the reader
    /// bound.
    #[error(transparent)]
    Request(#[from] ReplayRequestRefusal),
    /// The complete offered checked package failed native admission after recompilation.
    #[error(transparent)]
    Package(#[from] crate::ReplayPackageAdmissionRefusal),
    /// The package reader refused bytes and the request supplied the identity
    /// under which those bytes were selected.
    #[error("{refusal}")]
    PackageWithIdentity {
        /// The native reader refusal.
        refusal: crate::ReplayPackageAdmissionRefusal,
        /// The request's package binding, never the package's own claim.
        identity: Option<fsl_foundation::source::provenance::RawSourceRef>,
    },
    /// Genuine recompilation evidence could not be assembled by the spine owner.
    #[error(transparent)]
    PackageEvidence(Box<spine::RunRefusal>),
    /// The request's S1 source limit is above the reader limit: the request
    /// asks for more than the reader allows, which is invalid input
    /// (`invalid-request`, exit 20), not an exhausted limit.
    #[error(
        "invalid-request: the request's `s1.input_bytes` {} is above the reader limit `replay.input_bytes` {}",
        .0.requested,
        .0.reader
    )]
    LimitAboveReader(LimitAboveReader),
    /// The package name is not a library name (it is empty).
    #[error("invalid-request: the package name is not a library name: {0}")]
    InvalidPackageName(fsl_semantics::library::InvalidLibraryName),
    /// The package reference does not name exactly one source unit. The
    /// spine recompiles one unit: a package over more than one waits on
    /// E3 import resolution (FR-087-AC-13).
    #[error("the package reference names {0} source units; the spine recompiles exactly one")]
    SourceCount(usize),
    /// FR-480: the package reference's source list is empty, repeats an
    /// owner, or names a document from the byte provision.
    #[error("invalid_package/invalid-value at /package/lock/sources: {0}")]
    PackageSources(&'static str),
    /// FR-940: a replay's read of the run's package bytes refused: the
    /// bytes are no readable package (`invalid_package`) or the read could
    /// not allocate (`resource_exhausted`).
    #[error("the package bytes cannot be read: {0}")]
    PackageRead(PackageReadRefusal),
    /// The catalog-bound package reader refused the package, a lock
    /// selection or a dependency cycle among them, and its typed cause and
    /// pointer must survive replay's package route.
    #[error(
        "catalog-bound package admission refused: {cause} at {pointer}",
        cause = .0.catalog_cause(),
        pointer = .0.pointer.as_deref().unwrap_or("/package")
    )]
    CatalogPackage(fsl_package::PackageAdmissionRefusal),
    /// The operation catalog itself could not be read; the package was not
    /// judged and the reader failure must remain an internal outcome.
    #[error("operation-catalog-unavailable: {0}")]
    CatalogUnavailable(filament_contract_model::CatalogReadError),
    /// A package reader admitted storage that the host allocator could not
    /// provide; the package was not judged.
    #[error(
        "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
        .0.stage,
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
    /// FR-098: one dependency entry's source list is empty, repeats an owner,
    /// or names a definition document.
    #[error("invalid_package/invalid-value at /dependencies/{index}/sources: {reason}")]
    DependencySources {
        /// The dependency entry's zero-based index.
        index: usize,
        /// Why the source list is invalid.
        reason: &'static str,
    },
    /// The recompile refused at one spine stage, or reached one of the
    /// stage limits the request carries (`stage_limit_exceeded`).
    #[error("the recompile refused at stage {stage}: {refusal}", stage = .refusal.stage().as_str(), refusal = .refusal.render_for(fsl_foundation::diagnostic::RequestKind::Replay))]
    Recompile {
        /// The stage refusal.
        refusal: Box<CompileRefusal>,
        /// A wire locus that supersedes the source locus when a dependency
        /// clock selection row is responsible for the refusal.
        pointer: Option<String>,
    },
    /// A compile stage reached an attributable protocol outcome and retained
    /// the ordered declaration results with its primary refusal or limit.
    #[error("the recompile refused at stage {refusal_stage}: {refusal}", refusal_stage = .refusal.stage().as_str(), refusal = .refusal.render_for(fsl_foundation::diagnostic::RequestKind::Replay))]
    RecompileWithProtocolResults {
        /// The primary stage refusal or limit, which determines category.
        refusal: Box<CompileRefusal>,
        /// Ordered per-protocol results through the stage that stopped.
        protocol_results: Vec<spine::ProtocolResult>,
        /// A dependency clock lock-row locus, when it supersedes a source locus.
        pointer: Option<String>,
    },
    /// QC-1: the request's domain package documents do not form a package
    /// input (an unreadable document, or two for one identity).
    #[error("{}", .0.detail)]
    DomainPackages(Box<fsl_semantics::model::normalize::ModelRefusal>),
    /// A supplied refinement-internals list refused in its semantic owner.
    /// The native refusal keeps its relative locus; the request boundary adds
    /// the exact supplied list's pointer without changing that native value.
    #[error("the refinement internals at {pointer} refused: {refusal}")]
    RefinementInternals {
        /// The complete native compiler refusal, including any dependency path.
        refusal: Box<CompileRefusal>,
        /// The actual supplied list's pointer followed by the native relative locus.
        pointer: String,
        /// Genuine protocol results retained by the refusing compile stage, if any.
        protocol_results: Option<Vec<spine::ProtocolResult>>,
    },
    /// ADR-015 D-4 rules 1 and 6: the package reference's `dependencies`
    /// are not in strictly ascending UTF-8 byte order of identity, or name
    /// an identity the recompiled package does not select
    /// (`invalid_package`/`invalid-value` at `/dependencies`).
    #[error("invalid_package/invalid-value at /dependencies: {0}")]
    DependencySelections(DependencySelectionsCause),
    /// ADR-015 D-4 rule 3: the `dependencies` entries do not form a
    /// dependency input (ADR-015 D-1).
    #[error("the package reference's dependencies are no dependency input: {0}")]
    DependencyInput(DependencyInputRefusal),
    /// The selection names no function node of the recompiled package.
    #[error(
        "missing_declaration/missing-name: package {package} declares no function {selection}",
        selection = .selection.render_dotted()
    )]
    UnknownFunction {
        /// The request's selection.
        selection: QualifiedName,
        /// The recompiled package it was looked up in.
        package: LibraryName,
    },
    /// FR-098, FR-121: a `function` request names an owner the unit does not
    /// import directly, so the dependency input holds no package for it
    /// (`missing_import`/`missing-selection` at `/replay/function_owner`).
    #[error(
        "missing_import/missing-selection at /replay/function_owner: package {package} imports no library {owner}"
    )]
    UnknownOwner {
        /// The request's `function_owner`.
        owner: LibraryName,
        /// The recompiled package that was asked for the owner.
        package: LibraryName,
    },
    /// FR-098, FR-121: the owner's function has a package-dependent
    /// signature (ADR-015 D-5), so no importing package may call it.
    #[error(
        "ill_typed/operator-ineligible: package {package} function {selection} has a package-dependent signature",
        selection = .selection.render_dotted()
    )]
    NotImportable {
        /// The request's selection.
        selection: QualifiedName,
        /// The owner's package name.
        package: LibraryName,
    },
    /// FR-098: this entry replays the unit's own function and reads no
    /// `function_owner`.
    #[error(
        "invalid_runtime_input/unknown-member at /replay/function_owner: the request's target is {target}, but `{entry}` replays only the unit's own functions"
    )]
    ImportedFunctionTarget {
        /// The request's replay target.
        target: Box<ReplayTarget>,
        /// The entry that refused it.
        entry: ReplayEntry,
    },
    /// FR-098 "The claim a function request decides": the request's
    /// `occurrence_key` selects no claim of the selected function. It is
    /// neither the function's `declaration` occurrence nor the key of a
    /// `value-validity` record the function owns (a key whose node the
    /// package does not hold, another function's declaration, an occurrence
    /// holding no record, a record of another kind or owner). Refused before
    /// any call, with no charge.
    #[error(
        "missing_declaration/missing-name: the occurrence {key} selects no claim of the function {function}",
        function = .function.render_dotted()
    )]
    ClaimOccurrence {
        /// The request's occurrence key.
        key: OccurrenceKey,
        /// The selected function.
        function: QualifiedName,
    },
    /// An argument names a node that is not a parameter of the selected
    /// function.
    #[error("invalid_runtime_input: node {0} is not a parameter of the selected function")]
    UnknownParameter(NodeKey),
    /// Two arguments name the same parameter.
    #[error("invalid_runtime_input: parameter {0} is bound twice")]
    DuplicateArgument(NodeKey),
    /// A parameter of the selected function has no argument.
    #[error("invalid_runtime_input: parameter {0} has no argument")]
    UnboundParameter(NodeKey),
    /// The backend witness does not decode against the selected function's
    /// parameters. Carries the obligation the request replays (ADR-013
    /// O-25), so a caller replaying many obligations knows which failed.
    #[error("the witness for obligation {obligation} does not decode: {refusal}")]
    Witness {
        /// The request's obligation identity (ADR-013 O-09).
        obligation: ObligationIdentity,
        /// The decode's cause.
        refusal: DecodeRefusal,
    },
    /// An argument refused admission as `WrongValueKind`: its value is not
    /// of the parameter's declared type, whether that is found before the
    /// call (an integer bound to a Boolean parameter, a Boolean to an
    /// integer one, or any value to a parameter of a kind no witness value
    /// is) or by S6a admission in
    /// `CheckedPackage::call` (a value outside the declared domain, such as
    /// `12` for `Int[0, 9]`) -- carried as ADR-011 §2.3's
    /// `StageFailure::Refused` cause.
    #[error("{code} ({cause}): {refusal}", code = input_refusal_code(&.0).as_str(), cause = .0.cause(), refusal = .0)]
    Input(InputRefusal),
    /// FR-056: a UUID or Timestamp argument whose payload text the kernel's
    /// canonical constructor refuses, `invalid_runtime_input`/`invalid-value`
    /// with the kernel's class beneath it (`refusal.cause`): noncanonical
    /// UUID text, noncanonical Timestamp text, or a canonical Timestamp
    /// outside the signed 128-bit domain. No value is built.
    #[error(
        "invalid_runtime_input (invalid-value): the argument at position {parameter} is refused: {refusal}"
    )]
    NativePayload {
        /// The parameter's zero-based declared position.
        parameter: usize,
        /// The kernel's typed refusal.
        refusal: filament_exact::ConstructionRefusal,
    },
    /// An argument's membership in its parameter's declared type was not
    /// decided because the type environment could not reserve storage:
    /// `resource_exhausted`, never an [`Self::Input`] wrong-value-kind
    /// refusal.
    #[error("the argument at position {position} was not decided: {failure:?}")]
    Storage {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The kernel's storage failure.
        failure: EnvironmentFailure,
    },
    /// FR-277: a supplied-value phase stopped before the call on invalid
    /// input, the original cancellation, a failed reservation or an
    /// unrepresentable size, with the phase context (a helper-ceiling stop
    /// settles `inconclusive`/`NoValue` instead, see
    /// [`ReplayResult::pre_call_limit`]). No evaluation ran.
    #[error("supplied-value {phase} stopped before the call: {cause:?}", phase = .0.context.phase.as_str(), cause = .0.cause)]
    Supplied(Box<SuppliedStop>),
    /// FR-277: the supplied-value walk reached a helper family FSV has not
    /// qualified, before that helper ran. Distinct from invalid input, a
    /// limit, a cancellation, storage and capacity.
    #[error("supplied-value {phase} reached the unqualified {family:?} helper", phase = .0.context.phase.as_str(), family = .0.family)]
    UnsupportedHelper(Box<UnsupportedHelperStop>),
    /// The caller's [`Cancel`] stopped the evaluation (ADR-029 LC-3): no
    /// value and no verdict.
    #[error("the replay was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The selected function's declared result is not `Boolean`, so it
    /// states no property a counterexample refutes. Refused before the
    /// call, from the declaration alone.
    #[error(
        "the selected function {selection} of package {package} is not a predicate: its declared result is not Boolean",
        selection = .selection.render_dotted()
    )]
    NotAPredicate {
        /// The request's selection.
        selection: QualifiedName,
        /// The recompiled package that declares it.
        package: LibraryName,
    },
    /// FR-357: the selected function's declared result is `Boolean`, so its
    /// claim is a predicate's, replayed by [`replay`], not a value-parity
    /// claim. Refused before the call, from the declaration alone.
    #[error(
        "the selected function {selection} of package {package} is a predicate: its declared result is Boolean, so it has no value-parity replay",
        selection = .selection.render_dotted()
    )]
    NotAValueFunction {
        /// The request's selection.
        selection: QualifiedName,
        /// The recompiled package that declares it.
        package: LibraryName,
    },
    /// FR-357: an operator-level claim's scalar node, enclosing function or
    /// operator is not the recompiled package's.
    #[error("stale_dependency/content-mismatch: {0}")]
    ScalarIdentity(Box<ScalarIdentityMismatch>),
    /// FR-358: a request's declared domain or a claim's harness bound does
    /// not fit the claimed node's operands (naming the domain key), or the
    /// operand types hold more positions than the check stage allows.
    #[error("{0}")]
    ParityBound(Box<ParityBoundRefusal>),
    /// FR-098, FR-116, FR-122: the request's replay target is not the member
    /// the entry reads (`invalid_runtime_input`/`unknown-member` at the
    /// target member's `/replay/<member>` pointer). The code and pointer
    /// tell it apart from FSpec FR-323's refusal of a request carrying two
    /// targets (`invalid-value`).
    #[error("invalid_runtime_input/unknown-member at {}: the request's target is {target}, but `{entry}` reads `{member}`", .target.member().pointer())]
    WrongReplayTarget {
        /// The request's replay target.
        target: Box<ReplayTarget>,
        /// The entry that refused it.
        entry: ReplayEntry,
        /// The member the entry reads.
        member: TargetMember,
    },
    /// FR-331: a temporal counterexample arm requires a `state_clause`
    /// target and reports the observed-counterexample member as the one
    /// this entry cannot read.
    #[error(
        "invalid_runtime_input/unknown-member at /replay/observed_counterexample: replay target {target} is not a state clause"
    )]
    WrongObservedTemporalTarget {
        /// The request's replay target.
        target: Box<ReplayTarget>,
    },
    /// FR-331: observed temporal replay requires a witness source.
    #[error(
        "invalid_runtime_input/invalid-value at /replay/source: observed temporal replay requires a Witness source"
    )]
    WrongObservedTemporalSource,
    /// FR-170 replay requires its explicit subject argument.
    #[error(
        "invalid_runtime_input/invalid-value: model-graph replay requires replay_model_graph and its subject"
    )]
    WrongModelGraphEntry,
    /// FR-170: model-graph envelope metadata differs from the request or
    /// the recompiled claim.
    #[error(
        "stale_dependency/content-mismatch: model-graph {member} differs from the replay request or recompiled claim"
    )]
    ModelGraphMismatch {
        /// The mismatching envelope member.
        member: &'static str,
    },
    /// FSpec FR-393 "Validation": the model-graph evidence document is not one
    /// for the recompiled subject. Replay did not run.
    #[error(
        "invalid_runtime_input/invalid-value: model-graph evidence member `{pointer}` is not one of the subject"
    )]
    ModelGraphEvidence {
        /// The JSON pointer of the member within the document, empty for the
        /// document itself.
        pointer: String,
    },
    /// FR-170: the explicit state-graph replay entry received another arm.
    #[error(
        "invalid_runtime_input/invalid-value at /replay/source: state-graph replay requires a ModelGraph source"
    )]
    WrongModelGraphSource,
    /// ADR-036 PA-20: a protocol analysis source replays through
    /// `spine::replay_protocol_analysis` and its checked package alone.
    #[error(
        "invalid_runtime_input/invalid-value at /replay/source: a ProtocolAnalysis source replays through replay_protocol_analysis and its checked package"
    )]
    WrongProtocolAnalysisEntry,
    /// FR-116, FR-122: the envelope's replay target differs from the
    /// request's (`stale_dependency`/`content-mismatch`), naming both.
    #[error(
        "stale_dependency/content-mismatch: the request's target is {request} but the envelope's is {envelope}"
    )]
    TargetMismatch {
        /// The request's replay target.
        request: Box<ReplayTarget>,
        /// The envelope's replay target.
        envelope: Box<ReplayTarget>,
    },
    /// FR-116: the request's `frame_operation` names no operation frame of
    /// the recompiled package.
    #[error(
        "missing_declaration/missing-name: package {package} holds no operation frame {operation}"
    )]
    UnknownOperation {
        /// The request's operation.
        operation: FrameOperation,
        /// The recompiled package it was looked up in.
        package: LibraryName,
    },
    /// FR-116: the request's `frame_operation` names an object that cannot
    /// be its operation's declaring object (`invalid_model_binding`/
    /// `malformed-declaration`).
    #[error(
        "invalid_model_binding/malformed-declaration: package {package} cannot select operation {operation}: {reason}"
    )]
    MalformedOperationTarget {
        /// The request's operation.
        operation: FrameOperation,
        /// The recompiled package it was looked up in.
        package: LibraryName,
        /// Why the object cannot be the declaring object.
        reason: MalformedOperationReason,
    },
    /// FR-116: two supertypes of the request's `frame_operation` object
    /// expose the operation's name (`ambiguous_declaration`/
    /// `ambiguous-name`).
    #[error(
        "ambiguous_declaration/ambiguous-name: package {package} exposes operation {operation} through two supertypes"
    )]
    AmbiguousOperation {
        /// The request's operation.
        operation: FrameOperation,
        /// The recompiled package it was looked up in.
        package: LibraryName,
    },
    /// FR-116: a frame counterexample's anchor, frame or occurrence
    /// identity is not the recompiled package's (refused before any
    /// admission), or its envelope's clause node or occurrence key is not
    /// the payload's frame node or occurrence (refused before recompiling).
    #[error("stale_dependency/content-mismatch: {0}")]
    FrameIdentity(Box<FrameIdentityMismatch>),
    /// FR-122: the request's `state_clause` names no state clause of the
    /// recompiled package (a function's name included).
    #[error(
        "missing_declaration/missing-name: package {package} declares no state clause {clause}",
        clause = .clause.render_dotted()
    )]
    UnknownClause {
        /// The request's `state_clause`.
        clause: QualifiedName,
        /// The recompiled package it was looked up in.
        package: LibraryName,
    },
    /// The retained checked owner declares no refinement with this native
    /// claim name.
    #[error("missing_declaration/missing-name: no checked refinement {refinement}")]
    UnknownRefinement {
        /// The refinement selected by the native request.
        refinement: String,
    },
    /// Fresh refinement subject admission retained its original typed
    /// setup failure.
    #[error("refinement replay subject admission refused: {0:?}")]
    RefinementSubject(Box<crate::refinement::ProtocolSystemsRefusal>),
    /// FR-331: an observed trace carries no enabledness with which to check
    /// this fairness constraint, so the formula is not evaluated.
    #[error(
        "unsupported_projection/missing-fairness-premise: observed trace cannot check {constraint:?}"
    )]
    MissingFairnessPremise {
        /// The first member of the checked clause's fairness set.
        constraint: filament_semantic_value::fairness::FairnessConstraint,
    },
    /// FR-331: a profile, interval or checked temporal identity in the
    /// packet differs from the recompiled clause.
    #[error(
        "stale_dependency/content-mismatch: observed temporal {member} differs from the recompiled clause"
    )]
    ObservedTemporalMismatch {
        /// The member that differs.
        member: &'static str,
    },
    /// FR-331: the observed trace shape or requested position is invalid.
    #[error("invalid_runtime_input/invalid-value at {pointer}: {reason}")]
    ObservedTemporalInput {
        /// The observed-counterexample member that failed.
        pointer: &'static str,
        /// Why the member is invalid.
        reason: &'static str,
    },
    /// FR-331: a refusal from the temporal evaluator.
    #[error(transparent)]
    ObservedTemporalRefusal(#[from] TemporalRefusal),
    /// FR-122: a state-clause counterexample's envelope names a clause node
    /// or `claim` occurrence that is not the recompiled clause's (refused
    /// before any admission).
    #[error("stale_dependency/content-mismatch: {0}")]
    ClauseIdentity(Box<ClauseIdentityMismatch>),
    /// FR-122: a state-clause counterexample's observation form is not the
    /// one its clause's kind takes (refused before any admission).
    #[error("wrong_snapshot/wrong-observation: a {kind:?} clause takes no {form} observation")]
    WrongObservation {
        /// The resolved clause's kind.
        kind: StateClauseKind,
        /// The payload's observation form.
        form: ObservationForm,
    },
    /// FR-116, FR-122: FR-106 admission of the counterexample's documents
    /// failed, with its own record.
    #[error(transparent)]
    Admission(AdmissionFailure),
    /// FR-098 step 1: the request carries an `object_environment` and no
    /// parameter of the selected function holds a `Reference`
    /// (`invalid_runtime_input`/`unknown-member`, naming
    /// `object_environment`).
    #[error(
        "invalid_runtime_input/unknown-member: `object_environment` is supplied for a function with no Reference parameter"
    )]
    UnusedObjectEnvironment,
    /// FR-484: a function-value parity request carries `profile_selections`.
    /// A value-parity claim has no proving run, so the list is fixed empty
    /// and lock rows bind through the package alone
    /// (`invalid_runtime_input`/`unknown-member`). Refused before the
    /// recompile, with no call and no charge.
    #[error(
        "invalid_runtime_input/unknown-member: `profile_selections` is supplied for a function-value parity claim, which has no proving run"
    )]
    UnusedProfileSelections {
        /// The request's selections, in request order.
        selections: Vec<ProfileSelection>,
    },
    /// FR-098 step 2, FR-100: a reference argument's universe is not the
    /// universe of its declared `Reference<T>`'s object type
    /// (`foreign_reference`/`foreign-universe`).
    #[error(
        "foreign_reference/foreign-universe: the reference at position {position} is in universe {supplied:?}, not {required:?}"
    )]
    ForeignReference {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The universe of the declared object type.
        required: filament_exact::UniverseId,
        /// The universe the reference names.
        supplied: filament_exact::UniverseId,
    },
    /// FSpec FR-154 "Unit bounds": a replayed recorded value holds a quantity
    /// beyond a bound on the slot of a model record or tuple
    /// (`invalid_runtime_input`/`invalid-value`), before the call.
    #[error(
        "invalid_runtime_input/{}: the argument at position {position} violates a unit bound at {}",
        defect.cause,
        defect.path
    )]
    UnitBound {
        /// The parameter's zero-based declared position.
        position: usize,
        /// The violated bound and the path to the quantity.
        defect: Box<crate::spine::ArgumentDefect>,
    },
    /// FR-098 steps 3 and 4: FR-106 admission of the environment document, or
    /// FR-364's `resolve` of a reference argument, refused.
    #[error("the object environment is refused: {0}")]
    ObjectEnvironment(ObjectEnvironmentFailure),
    /// FR-128: a model counterexample's replay refused.
    #[error("{0}")]
    ModelTrace(Box<crate::model_check::replay::ModelTraceRefusal>),
    /// FR-128, FR-131: a model counterexample's lasso is unfair under a
    /// constraint of the clause's fairness set, the first that fails.
    #[error("invalid_runtime_input/invalid-value: the lasso is unfair under {constraint:?}")]
    UnfairLasso {
        /// The first constraint of the fairness set the loop fails.
        constraint: filament_semantic_value::fairness::FairnessConstraint,
    },
    /// FR-750: caller-supplied hybrid trace is malformed under FR-193.
    #[error("invalid_runtime_input/invalid-value at `{}`", .0.pointer)]
    HybridTrace(#[from] TraceRefusal),
    /// FSpec FR-652: the `certificate` of a hybrid replay request is not a
    /// readable `validated-witness`.
    #[error("invalid_runtime_input/{}: the certificate is refused at `{}`", .0.code.as_str(), .0.pointer)]
    HybridCertificate(crate::hybrid_replay::CertificateRefusal),
    /// An executor or S6a invariant broke.
    #[error("internal fault in {}: {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
}

impl ReplayRefusal {
    /// Return the original output-owner refusal, including one retained by a
    /// protocol witness cause codec.
    #[implements("FR-286-AC-21")]
    pub fn output_admission_failure(
        &self,
    ) -> Option<&fsl_foundation::budget::OutputAdmissionFailure> {
        match self {
            Self::OutputAdmission(failure) | Self::CertificateRetention { failure, .. } => {
                Some(failure)
            }
            Self::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::Admission(
                    failure,
                ),
            ) => Some(failure),
            Self::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::ValueFunding(
                    filament_exact::ValueFundingError::Policy(failure),
                ),
            ) => Some(failure),
            Self::ValueMaterialization(filament_exact::ValueFundingError::Policy(failure)) => {
                Some(failure)
            }
            Self::WitnessCodec(error) => error.output_admission_failure(),
            _ => None,
        }
    }

    /// Borrow the original native or codec physical allocation request.
    /// Output-owner denials retain their separate typed payloads.
    #[implements("FR-286-AC-43")]
    pub fn native_allocation_requested(&self) -> Option<usize> {
        match self {
            Self::RuntimeValuePathComparison(
                fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure::ValueFunding(
                    filament_exact::ValueFundingError::Allocation { requested },
                ),
            )
            | Self::ReplayMaterializationHostAllocationFailed { requested } => Some(*requested),
            Self::WitnessCodec(error) => error.native_allocation_requested(),
            Self::ValueMaterialization(filament_exact::ValueFundingError::Allocation {
                requested,
            }) => Some(*requested),
            Self::Admission(failure) => failure.allocation_requested(),
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(outcome)) => outcome
                .allocation_stop()
                .and_then(|stop| stop.allocation_requested),
            Self::ModelTrace(refusal) => match refusal.as_ref() {
                crate::model_check::replay::ModelTraceRefusal::NotSimulated(refusal) => {
                    refusal.allocation_requested()
                }
                _ => None,
            },
            _ => None,
        }
    }

    /// The catalog code of this refusal: the request's, the recompile
    /// stage's or S6a admission's own where one refused, and the executor's
    /// otherwise.
    #[implements("FR-531-AC-69")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn code(&self) -> Code {
        match self {
            Self::FamilyIncomplete(cause) => {
                Code::from_code(&cause.code).unwrap_or(Code::RuntimeInvariant)
            }
            Self::ConsumingUse { failure, .. } => {
                Code::from_code(failure.catalog_code().code()).unwrap_or(Code::RuntimeInvariant)
            }
            Self::Request(refusal) => refusal.code(),
            Self::Package(refusal) => refusal.code(),
            Self::PackageWithIdentity { refusal, .. } => refusal.code(),
            Self::PackageEvidence(refusal) => refusal.code(),
            Self::LimitAboveReader(_) => Code::InvalidRequest,
            Self::RuntimeValuePathComparison(failure) => {
                runtime_value_path_comparison_catalog(failure).0
            }
            Self::ValueMaterialization(failure) => value_materialization_catalog(failure).0,
            Self::WitnessCodec(error) => error.catalog().0,
            Self::CertificateRetention { failure, .. } => output_admission_catalog(failure).0,
            Self::OutputAdmission(failure) => output_admission_catalog(failure).0,
            Self::ReplayMaterializationHostAllocationFailed { .. } => {
                replay_materialization_catalog(ReplayMaterializationFailure::HostAllocation).0
            }
            Self::ReplayMaterializationReservationSizeOverflow => {
                replay_materialization_catalog(
                    ReplayMaterializationFailure::ReservationSizeOverflow,
                )
                .0
            }
            Self::SourceCount(_) => Code::InvalidRequest,
            Self::PackageSources(_) => Code::InvalidPackage,
            Self::PackageRead(PackageReadRefusal::Malformed) => Code::InvalidPackage,
            Self::PackageRead(PackageReadRefusal::Allocation) => Code::ResourceExhausted,
            Self::CatalogPackage(refusal) => refusal.code,
            Self::CatalogUnavailable(_) => Code::RuntimeInvariant,
            Self::HostAllocationFailed(_) => Code::RuntimeInvariant,
            Self::DependencySources { .. } => Code::InvalidPackage,
            Self::InvalidPackageName(_) => Code::InvalidRequest,
            Self::Recompile { refusal, .. } => refusal.code(),
            Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.code(),
            Self::DomainPackages(refusal) => refusal.code,
            Self::DependencySelections(_) => Code::InvalidPackage,
            Self::DependencyInput(refusal) => refusal.code(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::ClaimOccurrence { .. } => Code::MissingDeclaration,
            Self::UnknownOwner { .. } => Code::MissingImport,
            Self::NotImportable { .. } => Code::IllTyped,
            Self::ImportedFunctionTarget { .. } => Code::InvalidRuntimeInput,
            Self::MissingFairnessPremise { .. } => Code::UnsupportedProjection,
            Self::ObservedTemporalMismatch { .. } => Code::StaleDependency,
            Self::ModelGraphMismatch { .. } => Code::StaleDependency,
            Self::ModelGraphEvidence { .. } => Code::InvalidRuntimeInput,
            Self::ObservedTemporalInput { .. } => Code::InvalidRuntimeInput,
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(_)) => {
                Code::ResourceExhausted
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::Encoding(error)) => match error {
                fsl_eval::simulation::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
                fsl_eval::simulation::EncodingRefusal::Allocation { .. } => Code::ResourceExhausted,
                fsl_eval::simulation::EncodingRefusal::NoEncoding(_) => Code::InvalidRuntimeInput,
            },
            Self::ObservedTemporalRefusal(TemporalRefusal::Fault(_)) => Code::RuntimeInvariant,
            Self::ObservedTemporalRefusal(_) => Code::InvalidRuntimeInput,
            Self::WrongReplayTarget { .. } => Code::InvalidRuntimeInput,
            Self::WrongObservedTemporalTarget { .. } | Self::WrongObservedTemporalSource => {
                Code::InvalidRuntimeInput
            }
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Code::InvalidRuntimeInput,
            Self::MalformedOperationTarget { .. } => Code::InvalidModelBinding,
            Self::AmbiguousOperation { .. } => Code::AmbiguousDeclaration,
            Self::FrameIdentity(_)
            | Self::ClauseIdentity(_)
            | Self::ScalarIdentity(_)
            | Self::TargetMismatch { .. } => Code::StaleDependency,
            Self::UnknownClause { .. } | Self::UnknownRefinement { .. } => Code::MissingDeclaration,
            Self::RefinementSubject(refusal) => {
                use crate::refinement::{
                    ProtocolSystemsRefusal as Open, SubjectRefusal as Subject,
                };
                match &**refusal {
                    Open::Subject(Subject::Admission(failure)) => match &**failure {
                        AdmissionFailure::Refused(record)
                        | AdmissionFailure::Incomplete(record) => {
                            Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant)
                        }
                        AdmissionFailure::Fault(_) => Code::RuntimeInvariant,
                    },
                    Open::Subject(Subject::Stopped(stop)) => {
                        Code::from_code(stop.cause.code()).unwrap_or(Code::RuntimeInvariant)
                    }
                    Open::Subject(Subject::InitialStateLimit(_)) => Code::ResourceExhausted,
                    Open::Subject(Subject::ProtocolSubject | Subject::ProtocolAbstractSide) => {
                        Code::UnsupportedConstruct
                    }
                    Open::Subject(Subject::NoModels | Subject::NoUniverse) => {
                        Code::InvalidModelBinding
                    }
                    Open::Subject(Subject::InitialEncoding) => Code::RuntimeInvariant,
                    Open::Subject(Subject::InitialConstruction(refusal)) => refusal.code(),
                    Open::Capacity(refusal) => refusal.code(),
                    Open::Protocol(refusal) => refusal.code(),
                    Open::Package(refusal) => refinement_package_catalog(refusal).0,
                    Open::BudgetUnavailable => Code::RuntimeInvariant,
                    Open::UnboundCapacity(_) => Code::InvalidRuntimeInput,
                }
            }
            Self::UnusedObjectEnvironment | Self::UnusedProfileSelections { .. } => {
                Code::InvalidRuntimeInput
            }
            Self::ForeignReference { .. } => Code::ForeignReference,
            Self::UnitBound { defect, .. } => defect.code,
            Self::ObjectEnvironment(failure) => failure.code(),
            Self::ParityBound(refusal) => refusal.code(),
            Self::WrongObservation { .. } => Code::WrongSnapshot,
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
            Self::Admission(AdmissionFailure::Fault(_)) => Code::RuntimeInvariant,
            Self::UnfairLasso { .. }
            | Self::UnknownParameter(_)
            | Self::DuplicateArgument(_)
            | Self::UnboundParameter(_)
            | Self::Witness { .. }
            | Self::NotAPredicate { .. }
            | Self::NotAValueFunction { .. } => Code::InvalidRuntimeInput,
            Self::Input(refusal) => input_refusal_code(refusal),
            Self::NativePayload { .. } => Code::InvalidRuntimeInput,
            Self::Storage { failure, .. } => membership_failure_code(failure),
            Self::Supplied(stop) => supplied_stop_code(stop),
            Self::UnsupportedHelper(_) => Code::UnsupportedConstruct,
            Self::Cancelled(_) => Code::Cancelled,
            Self::ModelTrace(refusal) => refusal.code(),
            Self::HybridTrace(_) => Code::InvalidRuntimeInput,
            Self::HybridCertificate(_) => Code::InvalidRuntimeInput,
            Self::Fault(_) => Code::RuntimeInvariant,
        }
    }

    /// FR-286 "Missing selections": the kind of thing a
    /// `missing_import`/`missing-selection` refusal says is missing, `None`
    /// for every other refusal.
    pub fn selection(&self) -> Option<MissingSelection> {
        match self {
            Self::Request(ReplayRequestRefusal::IncompleteByteProvision { .. }) => {
                Some(MissingSelection::ByteProvision)
            }
            Self::Package(refusal) | Self::PackageWithIdentity { refusal, .. }
                if refusal.code() == Code::MissingImport =>
            {
                Some(MissingSelection::PackageReference)
            }
            Self::Recompile { refusal, .. }
            | Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.selection(),
            Self::DomainPackages(refusal) => MissingSelection::of_model_refusal(refusal),
            Self::UnknownOwner { .. } => Some(MissingSelection::FunctionOwner),
            _ => None,
        }
    }

    /// The catalog cause tag under [`Self::code`], where the refusing stage
    /// or request check names one.
    #[implements("FR-531-AC-69")]
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn cause(&self) -> Option<&str> {
        match self {
            Self::FamilyIncomplete(cause) => Some(&cause.cause),
            Self::ConsumingUse { failure, .. } => Some(failure.catalog_cause()),
            Self::Request(refusal) => refusal.cause(),
            Self::Package(refusal) | Self::PackageWithIdentity { refusal, .. } => {
                if refusal.code() == Code::MissingImport {
                    Some("missing-selection")
                } else {
                    refusal.cause()
                }
            }
            Self::PackageEvidence(_) => None,
            Self::Recompile { refusal, .. } => refusal.cause(),
            Self::RecompileWithProtocolResults { refusal, .. }
            | Self::RefinementInternals { refusal, .. } => refusal.cause(),
            Self::DomainPackages(refusal) => Some(refusal.cause.as_str()),
            Self::DependencySelections(_) => Some("invalid-value"),
            Self::PackageSources(_) => Some("invalid-value"),
            Self::PackageRead(_) | Self::HostAllocationFailed(_) => None,
            Self::CatalogUnavailable(_) => Some("operation-catalog-unavailable"),
            Self::CatalogPackage(refusal) => refusal.reader_cause(),
            Self::DependencySources { .. } => Some("invalid-value"),
            Self::DependencyInput(refusal) => refusal.cause(),
            Self::UnknownFunction { .. }
            | Self::UnknownOperation { .. }
            | Self::ClaimOccurrence { .. }
            | Self::UnknownClause { .. }
            | Self::UnknownRefinement { .. } => Some("missing-name"),
            Self::RefinementSubject(refusal) => {
                use crate::refinement::{
                    ProtocolSystemsRefusal as Open, SubjectRefusal as Subject,
                };
                match &**refusal {
                    Open::Subject(Subject::Admission(failure)) => match &**failure {
                        AdmissionFailure::Refused(record)
                        | AdmissionFailure::Incomplete(record) => Some(record.catalog.cause()),
                        AdmissionFailure::Fault(_) => None,
                    },
                    Open::Subject(Subject::Stopped(stop)) => Some(stop.cause.cause()),
                    Open::Subject(Subject::InitialStateLimit(_)) => {
                        Some("insufficient-next-charge")
                    }
                    Open::Subject(Subject::ProtocolSubject | Subject::ProtocolAbstractSide) => {
                        Some("not-yet-implemented")
                    }
                    Open::Subject(Subject::NoModels | Subject::NoUniverse) => Some("invalid-value"),
                    Open::Subject(Subject::InitialEncoding) | Open::UnboundCapacity(_) => None,
                    Open::Subject(Subject::InitialConstruction(refusal)) => Some(refusal.cause()),
                    Open::Capacity(refusal) => Some(refusal.cause()),
                    Open::Protocol(refusal) => Some(refusal.cause()),
                    Open::Package(refusal) => refinement_package_catalog(refusal).1,
                    Open::BudgetUnavailable => Some("established-invariant-broken"),
                }
            }
            Self::UnknownOwner { .. } => Some("missing-selection"),
            Self::NotImportable { .. } => Some("operator-ineligible"),
            Self::ImportedFunctionTarget { .. } => Some("unknown-member"),
            Self::MissingFairnessPremise { .. } => Some("missing-fairness-premise"),
            Self::ObservedTemporalMismatch { .. } => Some("content-mismatch"),
            Self::ModelGraphMismatch { .. } => Some("content-mismatch"),
            Self::ModelGraphEvidence { .. } => Some("invalid-value"),
            Self::ObservedTemporalInput { .. } => Some("invalid-value"),
            Self::ObservedTemporalRefusal(TemporalRefusal::NativeConstruction(_)) => {
                Some("allocation-failed")
            }
            Self::ObservedTemporalRefusal(TemporalRefusal::Encoding(error)) => Some(match error {
                fsl_eval::simulation::EncodingRefusal::Limit(_) => "input-bytes-exceeded",
                fsl_eval::simulation::EncodingRefusal::Allocation { .. } => "allocation-failed",
                fsl_eval::simulation::EncodingRefusal::NoEncoding(_) => "invalid-value",
            }),
            Self::ObservedTemporalRefusal(TemporalRefusal::Fault(_)) => None,
            Self::ObservedTemporalRefusal(_) => Some("invalid-value"),
            Self::FrameIdentity(_)
            | Self::ClauseIdentity(_)
            | Self::ScalarIdentity(_)
            | Self::TargetMismatch { .. } => Some("content-mismatch"),
            Self::WrongReplayTarget { .. } => Some("unknown-member"),
            Self::WrongObservedTemporalTarget { .. } => Some("unknown-member"),
            Self::WrongObservedTemporalSource => Some("invalid-value"),
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Some("invalid-value"),
            Self::MalformedOperationTarget { .. } => Some("malformed-declaration"),
            Self::AmbiguousOperation { .. } => Some("ambiguous-name"),
            Self::WrongObservation { .. } => Some("wrong-observation"),
            Self::ModelTrace(refusal) => Some(refusal.cause()),
            Self::HybridTrace(_) => Some("invalid-value"),
            Self::HybridCertificate(refusal) => Some(refusal.code.as_str()),
            Self::UnusedObjectEnvironment | Self::UnusedProfileSelections { .. } => {
                Some("unknown-member")
            }
            Self::ForeignReference { .. } => Some("foreign-universe"),
            Self::UnitBound { defect, .. } => Some(defect.cause),
            Self::ObjectEnvironment(failure) => failure.cause(),
            Self::Input(refusal) => Some(refusal.cause()),
            Self::NativePayload { .. } | Self::UnfairLasso { .. } => Some("invalid-value"),
            Self::Storage { failure, .. } => membership_failure_cause(failure),
            Self::Supplied(stop) => supplied_stop_cause(stop),
            Self::Admission(
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record),
            ) => Some(record.catalog.cause()),
            Self::LimitAboveReader(_)
            | Self::SourceCount(_)
            | Self::InvalidPackageName(_)
            | Self::Admission(AdmissionFailure::Fault(_))
            | Self::UnknownParameter(_)
            | Self::DuplicateArgument(_)
            | Self::UnboundParameter(_)
            | Self::Witness { .. }
            | Self::NotAPredicate { .. }
            | Self::NotAValueFunction { .. }
            | Self::ParityBound(_)
            | Self::UnsupportedHelper(_)
            | Self::Cancelled(_)
            | Self::Fault(_) => None,
            Self::RuntimeValuePathComparison(failure) => {
                Some(runtime_value_path_comparison_catalog(failure).1)
            }
            Self::ValueMaterialization(failure) => Some(value_materialization_catalog(failure).1),
            Self::WitnessCodec(error) => Some(error.catalog().1),
            Self::CertificateRetention { failure, .. } => Some(output_admission_catalog(failure).1),
            Self::OutputAdmission(failure) => Some(output_admission_catalog(failure).1),
            Self::ReplayMaterializationHostAllocationFailed { .. } => {
                Some(replay_materialization_catalog(ReplayMaterializationFailure::HostAllocation).1)
            }
            Self::ReplayMaterializationReservationSizeOverflow => Some(
                replay_materialization_catalog(
                    ReplayMaterializationFailure::ReservationSizeOverflow,
                )
                .1,
            ),
        }
    }

    /// Per-protocol results retained by a compile-stage refusal, when the
    /// stage could attribute the result to protocol declarations.
    pub fn protocol_results(&self) -> Option<&[spine::ProtocolResult]> {
        match self {
            Self::RecompileWithProtocolResults {
                protocol_results, ..
            } => Some(protocol_results),
            Self::RefinementInternals {
                protocol_results, ..
            } => protocol_results.as_deref(),
            _ => None,
        }
    }

    /// The RFC 6901 pointer of a refusal that names a request or observed
    /// counterexample member. The member names are the wire's, so this is a
    /// string edge.
    #[ix_trace_rs::string_edge]
    #[implements("FR-531-AC-69")]
    pub fn pointer(&self) -> Option<Cow<'static, str>> {
        match self {
            Self::ConsumingUse { .. } => Some(Cow::Borrowed("/checked_term_data/use_locations")),
            Self::Recompile {
                pointer: Some(pointer),
                ..
            } => Some(Cow::Owned(pointer.clone())),
            Self::Recompile { .. } => None,
            Self::RecompileWithProtocolResults {
                pointer: Some(pointer),
                ..
            } => Some(Cow::Owned(pointer.clone())),
            Self::Request(refusal) => refusal
                .pointer()
                .map(|pointer| Cow::Owned(pointer.to_owned())),
            Self::HostAllocationFailed(_) => None,
            Self::Package(crate::ReplayPackageAdmissionRefusal::HostAllocationFailed(_))
            | Self::PackageWithIdentity {
                refusal: crate::ReplayPackageAdmissionRefusal::HostAllocationFailed(_),
                ..
            } => None,
            Self::Package(refusal) => Some(Cow::Owned(refusal.pointer())),
            Self::PackageWithIdentity { refusal, .. } => Some(Cow::Owned(refusal.pointer())),
            Self::ModelTrace(refusal) => match refusal.as_ref() {
                crate::model_check::replay::ModelTraceRefusal::NativeWire { pointer } => {
                    Some(Cow::Owned(pointer.clone()))
                }
                _ => None,
            },
            Self::RefinementInternals { pointer, .. } => Some(Cow::Owned(pointer.clone())),
            Self::WrongReplayTarget { target, .. } => {
                Some(Cow::Borrowed(target.member().pointer()))
            }
            Self::HybridTrace(refusal) => Some(Cow::Owned(refusal.pointer.to_string())),
            Self::HybridCertificate(refusal) => Some(Cow::Owned(refusal.pointer.clone())),
            Self::WrongObservedTemporalTarget { .. } => {
                Some(Cow::Borrowed("/replay/observed_counterexample"))
            }
            Self::WrongObservedTemporalSource => Some(Cow::Borrowed("/replay/source")),
            Self::WrongModelGraphEntry
            | Self::WrongModelGraphSource
            | Self::WrongProtocolAnalysisEntry => Some(Cow::Borrowed("/replay/source")),
            Self::ObservedTemporalMismatch { member } => Some(match *member {
                "clause_node" => Cow::Borrowed("/replay/observed_counterexample/clause_node"),
                "occurrence_key" => Cow::Borrowed("/replay/observed_counterexample/occurrence_key"),
                "fairness" => Cow::Borrowed("/replay/observed_counterexample/fairness"),
                "interval" => Cow::Borrowed("/replay/observed_counterexample/interval"),
                "profile_selections" => Cow::Borrowed("/replay/profile_selections"),
                "obligation_identity" => Cow::Borrowed("/replay/obligation_identity"),
                _ => Cow::Borrowed("/replay/source"),
            }),
            Self::ModelGraphMismatch { member } => Some(match *member {
                "claim_identity" | "clause_node" => {
                    Cow::Borrowed("/replay/source/model_graph/clause_node")
                }
                "occurrence_key" => Cow::Borrowed("/replay/source/model_graph/occurrence_key"),
                "profile_selections" => Cow::Borrowed("/replay/profile_selections"),
                "declared_domains" => Cow::Borrowed("/replay/declared_domains"),
                "undefined_locus" => {
                    Cow::Borrowed("/replay/source/model_graph/undefined/where/locus")
                }
                _ => Cow::Borrowed("/replay/obligation_identity"),
            }),
            Self::ModelGraphEvidence { pointer } => Some(Cow::Owned(format!(
                "/replay/source/model_graph/evidence{pointer}"
            ))),
            Self::ObservedTemporalInput { pointer, .. } => Some(Cow::Borrowed(pointer)),
            Self::PackageSources(_) => Some(Cow::Borrowed("/package/lock/sources")),
            Self::CatalogPackage(refusal) => refusal
                .pointer
                .as_deref()
                .map(|pointer| Cow::Owned(pointer.to_owned())),
            Self::CatalogUnavailable(_) => None,
            Self::DependencySelections(_) => Some(Cow::Borrowed("/dependencies")),
            Self::DependencySources { index, .. } => {
                Some(Cow::Owned(format!("/dependencies/{index}/sources")))
            }
            _ => None,
        }
    }

    /// The input refusal this refusal carries, whether it stopped before
    /// any phase budget or inside the supplied-value conversion or
    /// admission phase: the original kind and parameter either way.
    pub fn input_refusal(&self) -> Option<&InputRefusal> {
        if let Self::Input(refusal) = self {
            return Some(refusal);
        }
        if let Self::Supplied(stop) = self {
            if let SuppliedCause::Input { refusal, .. } = &stop.cause {
                return Some(refusal);
            }
        }
        None
    }
}

fn runtime_value_path_comparison_catalog(
    failure: &fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure,
) -> (Code, &'static str) {
    use fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure as CompareFailure;

    match failure {
        CompareFailure::Admission(failure) => output_admission_catalog(failure),
        CompareFailure::ValueFunding(failure) => value_materialization_catalog(failure),
        CompareFailure::IncomparableMapKey => (Code::InvalidRuntimeInput, "invalid-value"),
        CompareFailure::InvalidStepRank => (Code::RuntimeInvariant, "established-invariant-broken"),
    }
}

fn value_materialization_catalog(
    failure: &filament_exact::ValueFundingError<fsl_foundation::budget::OutputAdmissionFailure>,
) -> (Code, &'static str) {
    match failure {
        filament_exact::ValueFundingError::Policy(failure) => output_admission_catalog(failure),
        filament_exact::ValueFundingError::Allocation { .. } => {
            replay_materialization_catalog(ReplayMaterializationFailure::HostAllocation)
        }
        filament_exact::ValueFundingError::Capacity { .. } => {
            replay_materialization_catalog(ReplayMaterializationFailure::ReservationSizeOverflow)
        }
    }
}

#[derive(Clone, Copy)]
enum ReplayMaterializationFailure {
    HostAllocation,
    ReservationSizeOverflow,
}

fn replay_materialization_catalog(failure: ReplayMaterializationFailure) -> (Code, &'static str) {
    match failure {
        ReplayMaterializationFailure::HostAllocation => {
            (Code::ResourceExhausted, "allocation-failed")
        }
        ReplayMaterializationFailure::ReservationSizeOverflow => {
            (Code::ResourceExhausted, "reservation-size-overflow")
        }
    }
}

/// Classify a request output-owner denial with its existing native catalog pair.
///
/// Callers retain the original failure separately when the diagnostic needs
/// its work/output counters or requested amount.
#[must_use]
pub fn output_admission_catalog(
    failure: &fsl_foundation::budget::OutputAdmissionFailure,
) -> (Code, &'static str) {
    match failure {
        fsl_foundation::budget::OutputAdmissionFailure::Work { .. } => {
            (Code::ResourceExhausted, "insufficient-next-charge")
        }
        fsl_foundation::budget::OutputAdmissionFailure::OutputBytes { .. } => {
            (Code::StageLimitExceeded, "output-bytes-exceeded")
        }
    }
}

/// Why the package reference's `dependencies` refused (ADR-015 D-4 rules 1
/// and 6).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DependencySelectionsCause {
    /// Rule 1: the entry at `index` does not follow the one before it in
    /// strictly ascending UTF-8 byte order of identity; a repeated identity
    /// included.
    #[error("entry {index} ({identity}) is not after the entry before it")]
    Unordered {
        /// The entry's position.
        index: usize,
        /// The entry's identity.
        identity: LibraryName,
    },
    /// Rule 6: the recompiled package selects no library of this identity.
    #[error("the recompiled package selects no {identity}")]
    Unselected {
        /// The entry's identity.
        identity: LibraryName,
    },
}

/// ADR-013 C-13: settle the selected predicate's replayed verdict. A
/// counterexample replay has a proved `violation` verdict; a claim-free
/// nullary plain call uses its completed value as the claim and replayed
/// verdict. `false` is `violation`, `true` is `success`, and an S6a outcome
/// that completed no value is its own category, which never agrees.
///
/// FR-063 seam: adding a `FamilyOutcome` variant with no arm here fails
/// `--cfg seam_probe` with `E0004`; FR-063-AC-7's `#[deny(...)]` closes the
/// wildcard-arm escape the probe alone cannot see.
///
/// # Function selection (TC-166)
///
/// FR-062-AC-10, FR-065-AC-6: the request selects its function by a typed
/// [`QualifiedName`], resolved against the recompiled package's own
/// declarations; a name that resolves to none refuses
/// [`ReplayRefusal::UnknownFunction`]. No entry takes a bare `&str` in its
/// place: this request, which differs from the one after it only in its
/// `replay_target` line, does not compile.
///
/// ```compile_fail,E0308
/// # use fsl_replay::*;
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
/// # let small = QualifiedName::new(vec![Identifier::new("small").unwrap()]).unwrap();
/// # let parser = fsl_cst::ParserContext::new();
/// # let site = call_site(
/// #     &parser,
/// #     SourceIdentity::new("a", "u"),
/// #     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
/// #     &fsl_semantics::model::intake::ModelPackageInput::new(),
/// #     &DependencyInput::default(),
/// #     &fsl_replay::RequestClocks::default(),
/// #     &small,
/// # )
/// # .unwrap();
/// # let unlimited = ScalarLimits {
/// #     integer_bits: u64::MAX,
/// #     decimal_digits: u64::MAX,
/// #     scale_expansion: u64::MAX,
/// #     text_input_bytes: u64::MAX,
/// #     text_scalars: u64::MAX,
/// #     normalized_scalars: u64::MAX,
/// #     unit_edges: u64::MAX,
/// #     value_occurrences: u64::MAX,
/// #     work_units: u64::MAX,
/// #     result_units: u64::MAX,
/// #     projection_bytes: u64::MAX,
/// # };
/// # let key = site.site.declaration.clone();
/// # let invocation_document = br#"{"format":"filament.state.invocation/v1","identity":{"authority":"test","identity":"ix://test/invocation","revision_namespace":"test-revisions","revision":"test-revision-1"},"context":"test/context","operation":"small","self":null,"pre":{"identity":{"authority":"test","identity":"ix://test/pre"}},"parameters":{},"post":{"identity":{"authority":"test","identity":"ix://test/post"}},"result":null,"created":[],"deleted":[]}"#.to_vec();
/// # let pre_snapshot = br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"ix://test/pre"},"observation":"pre","invocation":{"authority":"test","identity":"ix://test/invocation"},"populations":[]}"#.to_vec();
/// let wire = ReplayRequestWire {
///     certificate: None,
///     replay_target: RequestTargetWire::function("small", key),
///     invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
///     observation: Some(ObservationIdentity {
///         authority: "test".to_owned(),
///         identity: "ix://test/pre".to_owned(),
///     }),
///     source_invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
/// #   profile_selections: vec![],
/// #   package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
/// #   dependencies: Vec::new(),
/// #   source: ReplaySource::Input(vec![CanonicalAssignment {
/// #       parameter: site.site.parameters[0].1.clone(),
/// #       value: WitnessValue::Integer(7),
/// #   }]),
/// #   obligation_identity: fsl_package::ObligationIdentity::new(NodeKey::new("fixture", vec![filament_exact::PathSegment::Text("0".to_owned())], 0).unwrap(), None, 0),
/// #   backend: "kani-backend-1".to_owned(),
/// #   state_environment: StateEnvironment::new(vec![]),
/// #   accounting_limits: unlimited,
/// #   stage_limits: std::collections::BTreeMap::new(),
/// #   supplied_limits: None,
/// #   object_environment: None,
/// #   declared_domains: Vec::new(),
/// #   byte_provision: vec![
/// #       ("a".to_owned(), "u".to_owned(), unit.as_bytes().to_vec()),
/// #   ],
/// #   documents: vec![invocation_document, pre_snapshot],
///     // ...every other member names the proved package and its input.
/// };
/// # let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
/// #     fsl_foundation::budget::OutputAdmissionLimits {
/// #         work_units: u64::MAX,
/// #         output_bytes: u64::MAX,
/// #     },
/// # );
/// let replayed = replay(wire, &fsl_semantics::model::intake::ModelPackageInput::new(), ReplayLimits::default(), &mut output_admission);
/// assert!(replayed.is_ok(), "{replayed:?}");
/// ```
///
/// The same request selecting `small` by its `QualifiedName` compiles and
/// replays:
///
/// ```
/// # use fsl_replay::*;
/// # let unit = "language \"ix:native\" edition \"1-draft\";\n\
/// #     profile v = \"filament.value.complete/v1\";\n\
/// #     function small using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
/// # let small = QualifiedName::new(vec![Identifier::new("small").unwrap()]).unwrap();
/// # let parser = fsl_cst::ParserContext::new();
/// # let site = call_site(
/// #     &parser,
/// #     SourceIdentity::new("a", "u"),
/// #     CallSiteUnit::new("fixture", "u", unit.as_bytes()),
/// #     &fsl_semantics::model::intake::ModelPackageInput::new(),
/// #     &DependencyInput::default(),
/// #     &fsl_replay::RequestClocks::default(),
/// #     &small,
/// # )
/// # .unwrap();
/// # let unlimited = ScalarLimits {
/// #     integer_bits: u64::MAX,
/// #     decimal_digits: u64::MAX,
/// #     scale_expansion: u64::MAX,
/// #     text_input_bytes: u64::MAX,
/// #     text_scalars: u64::MAX,
/// #     normalized_scalars: u64::MAX,
/// #     unit_edges: u64::MAX,
/// #     value_occurrences: u64::MAX,
/// #     work_units: u64::MAX,
/// #     result_units: u64::MAX,
/// #     projection_bytes: u64::MAX,
/// # };
/// # let key = site.site.declaration.clone();
/// # let invocation_document = br#"{"format":"filament.state.invocation/v1","identity":{"authority":"test","identity":"ix://test/invocation","revision_namespace":"test-revisions","revision":"test-revision-1"},"context":"test/context","operation":"small","self":null,"pre":{"identity":{"authority":"test","identity":"ix://test/pre"}},"parameters":{},"post":{"identity":{"authority":"test","identity":"ix://test/post"}},"result":null,"created":[],"deleted":[]}"#.to_vec();
/// # let pre_snapshot = br#"{"format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"ix://test/pre"},"observation":"pre","invocation":{"authority":"test","identity":"ix://test/invocation"},"populations":[]}"#.to_vec();
/// let wire = ReplayRequestWire {
///     certificate: None,
///     replay_target: RequestTargetWire::function(small, key),
///     invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
///     observation: Some(ObservationIdentity {
///         authority: "test".to_owned(),
///         identity: "ix://test/pre".to_owned(),
///     }),
///     source_invocation: Some(InvocationDocumentRef {
///         authority: "test".to_owned(),
///         identity: "ix://test/invocation".to_owned(),
///         revision_namespace: "test-revisions".to_owned(),
///         revision: "test-revision-1".to_owned(),
///     }),
/// #   profile_selections: vec![],
/// #   package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap(),
/// #   dependencies: Vec::new(),
/// #   source: ReplaySource::Input(vec![CanonicalAssignment {
/// #       parameter: site.site.parameters[0].1.clone(),
/// #       value: WitnessValue::Integer(7),
/// #   }]),
/// #   obligation_identity: fsl_package::ObligationIdentity::new(NodeKey::new("fixture", vec![filament_exact::PathSegment::Text("0".to_owned())], 0).unwrap(), None, 0),
/// #   backend: "kani-backend-1".to_owned(),
/// #   state_environment: StateEnvironment::new(vec![]),
/// #   accounting_limits: unlimited,
/// #   stage_limits: std::collections::BTreeMap::new(),
/// #   supplied_limits: None,
/// #   object_environment: None,
/// #   declared_domains: Vec::new(),
/// #   byte_provision: vec![
/// #       ("a".to_owned(), "u".to_owned(), unit.as_bytes().to_vec()),
/// #   ],
/// #   documents: vec![invocation_document, pre_snapshot],
///     // ...every other member names the proved package and its input.
/// };
/// # let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
/// #     fsl_foundation::budget::OutputAdmissionLimits {
/// #         work_units: u64::MAX,
/// #         output_bytes: u64::MAX,
/// #     },
/// # );
/// let replayed = replay(wire, &fsl_semantics::model::intake::ModelPackageInput::new(), ReplayLimits::default(), &mut output_admission);
/// assert!(replayed.is_ok(), "{replayed:?}");
/// ```
fn replay_observed_temporal(
    request: ReplayRequest,
    compiled: Recompiled,
    caller: CallerLimits,
    cancel: &Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    let ReplaySource::ObservedTemporal(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongObservedTemporalSource);
    };
    let envelope = envelope.as_ref();
    let Some(target) = request.replay_target() else {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    };
    if target.member() != TargetMember::StateClause {
        return Err(ReplayRefusal::WrongObservedTemporalTarget {
            target: Box::new(target.clone()),
        });
    }
    if !matches!(envelope.source(), EnvelopeSource::Witness(_)) {
        return Err(ReplayRefusal::WrongObservedTemporalSource);
    }
    check_envelope_target(&request, envelope.replay_target())?;
    let Some(name) = target.as_state_clause() else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "state-clause-target-has-a-name",
        )));
    };
    if request.obligation_identity() != envelope.obligation_identity() {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: "obligation_identity",
        });
    }
    if request.profile_selections() != envelope.profile_selections() {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: "profile_selections",
        });
    }
    let package_name = compiled.package.clone();
    let package = compiled.checked.package();
    let graph = package.graph();
    let Some(clause_node) = graph
        .temporal_clauses()
        .iter()
        .find(|candidate| candidate.clause().name() == name.render_dotted())
    else {
        return Err(ReplayRefusal::UnknownClause {
            clause: name.clone(),
            package: package_name,
        });
    };
    let expected_node = clause_node.identity().clone();
    let expected_occurrence =
        OccurrenceKey::new(expected_node.clone(), clause_node.claim().clone());
    if envelope.clause_node() != &expected_node || envelope.occurrence_key() != &expected_occurrence
    {
        return Err(ReplayRefusal::ObservedTemporalMismatch {
            member: if envelope.clause_node() != &expected_node {
                "clause_node"
            } else {
                "occurrence_key"
            },
        });
    }
    let payload = envelope.family_payload();
    let clause = clause_node.clause();
    if payload.fairness.as_slice() != clause.fairness() {
        return Err(ReplayRefusal::ModelTrace(Box::new(
            crate::model_check::replay::ModelTraceRefusal::FairnessSet {
                payload: payload.fairness.clone(),
                recompiled: clause.fairness().to_vec(),
            },
        )));
    }
    let packet_position = envelope
        .trace_position()
        .and_then(|position| TemporalPosition::decode(position.as_str()).ok());
    if packet_position != Some(payload.trace_position) {
        return Err(ReplayRefusal::ObservedTemporalInput {
            pointer: "/replay/observed_counterexample/trace_position",
            reason: "the envelope and observed payload trace positions differ",
        });
    }
    if matches!(
        payload.kind,
        crate::model_check::counterexample::ObservedTemporalKind::Formula
    ) {
        let checked_interval = clause
            .operators()
            .iter()
            .find_map(|operator| operator.interval.as_ref());
        let interval_matches = match (checked_interval, payload.interval) {
            (None, None) => true,
            (Some(CheckedInterval::Steps(interval)), Some(packet)) => *interval == packet,
            _ => false,
        };
        if !interval_matches {
            return Err(ReplayRefusal::ObservedTemporalMismatch { member: "interval" });
        }
    }

    let documents: Vec<DocumentRef> = payload
        .prefix
        .iter()
        .map(|step| step.document.clone())
        .collect();
    let len = u64::try_from(documents.len()).unwrap_or(u64::MAX);
    if documents.is_empty() {
        return Err(ReplayRefusal::ObservedTemporalInput {
            pointer: "/replay/observed_counterexample/prefix",
            reason: "an observed counterexample must contain at least one document",
        });
    }
    if payload.trace_position.index() >= len {
        return Err(ReplayRefusal::ObservedTemporalInput {
            pointer: "/replay/observed_counterexample/trace_position",
            reason: "trace_position lies outside the represented observed trace",
        });
    }
    let trace = match payload.loop_start {
        Some(prefix) if prefix < len => TemporalTrace::Lasso {
            prefix,
            loop_len: len - prefix,
        },
        Some(_) => {
            return Err(ReplayRefusal::ObservedTemporalInput {
                pointer: "/replay/observed_counterexample/loop",
                reason: "an observed lasso must have a non-empty loop",
            });
        }
        None => TemporalTrace::Finite { len },
    };
    let evaluator_profile = clause.evaluator_view().profile();
    if matches!(trace, TemporalTrace::Lasso { .. })
        && evaluator_profile != filament_checked::model::temporal::TemporalProfile::InfiniteTrace
    {
        return Err(ReplayRefusal::ObservedTemporalRefusal(
            fsl_eval::temporal::TemporalRefusal::LassoUnderBoundedProfile {
                profile: evaluator_profile,
            },
        ));
    }

    let snapshots = request.byte_provision().snapshots();
    let mut environments = Vec::with_capacity(documents.len());
    for document in &documents {
        let (environment, _) = admit_trace_snapshot(
            graph.model_inputs(),
            graph.scope().types(),
            &compiled.packages,
            compiled.model_limits,
            &snapshots,
            document,
            caller.observation,
            &clause_node.named_populations(),
        )
        .map_err(ReplayRefusal::Admission)?;
        environments.push(environment);
    }
    let Some(over) = request.over() else {
        return Err(ReplayRefusal::Input(InputRefusal::ObservationsMismatch));
    };
    let (_, over_type) = clause.over();
    let ValueType::Reference(type_identity) = over_type else {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "checked-temporal-over-is-a-reference",
        )));
    };
    let universe = population_universe_for(
        graph.model_inputs(),
        &compiled.packages,
        compiled.model_limits,
        type_identity.clone(),
    )
    .map_err(ReplayRefusal::Admission)?;
    let reference = environments
        .first()
        .and_then(|environment| environment.objects().find(universe, &over.key))
        .ok_or(ReplayRefusal::Input(InputRefusal::ObservationsMismatch))?;
    if let Some(constraint) = clause.fairness().first() {
        return Err(ReplayRefusal::MissingFairnessPremise {
            constraint: constraint.clone(),
        });
    }
    let mut meter = Meter::new(request.accounting_limits()).with_cancel(cancel.clone());
    let evaluation = evaluate_observed(
        package,
        clause_node,
        &environments,
        trace,
        reference,
        &mut meter,
    );
    if evaluation.stopped.is_some() {
        return Err(ReplayRefusal::Fault(InternalFault::new(
            "replay.temporal",
            "observed-holds-evaluation-stopped",
        )));
    }
    let outcome = evaluation
        .result
        .map_err(ReplayRefusal::ObservedTemporalRefusal)?;
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    Ok(ReplayResult::ObservedTemporal(
        ObservedTemporalResult::settle(
            payload.kind.clone(),
            payload.trace_position,
            outcome,
            // FR-331-AC-9: an observed packet names an undefined atom only.
            evaluation.undefined.and_then(|first| match first.locus {
                fsl_eval::temporal::ObservedLocus::Atom(atom) => Some(
                    fsl_semantics::check::FormulaNodeId::from_arena_index(atom.index()),
                ),
                fsl_eval::temporal::ObservedLocus::Activation
                | fsl_eval::temporal::ObservedLocus::Capture(_) => None,
            }),
            consumed(&meter),
        ),
    ))
}

/// FR-098: decode, recompile and replay a typed request. An observed
/// temporal counterexample source dispatches to FR-331 after the common
/// request and package checks.
pub fn replay(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    replay_limits: ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_temporal_selections(wire, packages, &[], replay_limits, output_owner)
}

/// [`replay`] with explicit clock configurations for checked temporal clauses.
pub fn replay_with_temporal_selections(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_cancel_and_temporal_selections(
        wire,
        packages,
        temporal_selections,
        replay_limits,
        &Cancel::new(),
        output_owner,
    )
}

/// [`replay`] under the caller's original [`Cancel`] handle (ADR-029,
/// FR-277). The handle reaches every supplied-value phase and the call: a
/// cancellation observed in conversion or admission is
/// [`ReplayRefusal::Supplied`] with the original cause and its phase
/// context, one observed during the call [`ReplayRefusal::Cancelled`], and
/// neither is ever read as a limit.
///
/// The request's `limits.supplied` ceilings bound the conversion helper work
/// H and the final admission helper work A as two cumulative budgets across
/// every argument. A pre-call limit (those two, the per-argument converted
/// nodes against `work_units`, or the occurrence count against
/// `value_occurrences`) makes no call and settles `inconclusive`/`NoValue`
/// carrying [`ReplayResult::pre_call_limit`]: zero replay charges, no
/// `FunctionCall` charge point.
pub fn replay_with_cancel(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_cancel_and_temporal_selections(
        wire,
        packages,
        &[],
        replay_limits,
        cancel,
        output_owner,
    )
}

/// [`replay_with_cancel`] with explicit clock configurations for checked
/// temporal clauses.
pub fn replay_with_cancel_and_temporal_selections(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_cancel_temporal_selections_and_counter(
        wire,
        packages,
        temporal_selections,
        replay_limits,
        cancel,
        &mut NoopParseCallCounter,
        output_owner,
    )
}

/// Benchmark-only replay entry that counts source-document parse calls in a
/// caller-owned counter, with no process-global instrumentation.
#[cfg(feature = "bench-counters")]
pub fn replay_with_parse_counter(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    replay_limits: ReplayLimits,
    parse_calls: &mut u64,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_cancel_temporal_selections_and_counter(
        wire,
        packages,
        &[],
        replay_limits,
        &Cancel::new(),
        &mut CallerParseCallCounter(parse_calls),
        output_owner,
    )
}

/// Benchmark-only replay entry that counts source and package document
/// parser calls in caller-owned counters.
#[cfg(feature = "bench-counters")]
pub fn replay_with_parse_counts(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    replay_limits: ReplayLimits,
    source_parse_calls: &mut u64,
    package_parse_calls: &mut u64,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_cancel_temporal_selections_and_counter(
        wire,
        packages,
        &[],
        replay_limits,
        &Cancel::new(),
        &mut CallerParseCounts {
            source: source_parse_calls,
            packages: package_parse_calls,
        },
        output_owner,
    )
}

trait ParseCallCounter {
    fn record_source_parse(&mut self);
    fn record_package_parses(&mut self, count: usize);
}

struct NoopParseCallCounter;

const _: () = assert!(size_of::<NoopParseCallCounter>() == 0);

#[cfg(test)]
thread_local! {
    static NOOP_PARSE_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn reset_noop_parse_calls() {
    NOOP_PARSE_CALLS.with(|calls| calls.set(0));
}

#[cfg(test)]
fn noop_parse_call_count() -> u64 {
    NOOP_PARSE_CALLS.with(std::cell::Cell::get)
}

impl ParseCallCounter for NoopParseCallCounter {
    #[inline(always)]
    fn record_source_parse(&mut self) {
        #[cfg(test)]
        NOOP_PARSE_CALLS.with(|calls| calls.set(calls.get().saturating_add(1)));
    }

    fn record_package_parses(&mut self, _count: usize) {}
}

#[cfg(feature = "bench-counters")]
struct CallerParseCallCounter<'a>(&'a mut u64);

#[cfg(feature = "bench-counters")]
impl ParseCallCounter for CallerParseCallCounter<'_> {
    fn record_source_parse(&mut self) {
        *self.0 = self.0.saturating_add(1);
    }

    fn record_package_parses(&mut self, _count: usize) {}
}

#[cfg(feature = "bench-counters")]
struct CallerParseCounts<'a> {
    source: &'a mut u64,
    packages: &'a mut u64,
}

#[cfg(feature = "bench-counters")]
impl ParseCallCounter for CallerParseCounts<'_> {
    fn record_source_parse(&mut self) {
        *self.source = self.source.saturating_add(1);
    }

    fn record_package_parses(&mut self, count: usize) {
        let count = u64::try_from(count).unwrap_or(u64::MAX);
        *self.packages = self.packages.saturating_add(count);
    }
}

/// Replay a function directly from an admitted checked-v2 package. Handoff
/// evidence and dependencies are typed inputs outside the existing request
/// wire; this route does not compile request source or synthesize a graph.
#[allow(clippy::too_many_arguments)]
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-323-AC-51",
    "FSpec-FR-336-AC-21"
)]
pub fn replay_checked_package(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    supply: crate::HandoffSupply<'_>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let request = ReplayRequest::decode_package_route(wire, replay_limits)?;
    let caller = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let (function_name, owner) = declared_function_target(&request, ReplayEntry::Replay)?;
    if matches!(
        request.source(),
        ReplaySource::Witness(_) | ReplaySource::Input(_)
    ) {
        admit_function_source_observation(&request, caller.observation, cancel, output_owner)?;
    }
    request.check_external_package_bytes(
        supply
            .dependencies
            .iter()
            .map(|artifact| artifact.bytes.len()),
    )?;

    let read_limits = caller.spine.imports;
    let mut budget = read_limits
        .native_join_limits()
        .budget()
        .with_read_storage_limit(u64::MAX);
    let (admitted, dependencies) = supply.admit_package(
        request.package().bytes(),
        &packages,
        read_limits,
        &mut budget,
    )?;
    let root_identities =
        fsl_package::ReadIdentityRows::read(supply.identities, &admitted, &mut budget)
            .map_err(|refusal| producer_handoff_identities_refusal(refusal, &budget))?;
    let root_equality = supply
        .equality
        .map(|bytes| fsl_package::ReadEqualityRows::read(bytes, &admitted))
        .transpose()
        .map_err(|_| ReplayRefusal::Fault(InternalFault::new("FR-531", "equality-admit")))?;

    let requested_owner = owner.map(LibraryName::as_str);
    let root_selected = requested_owner.is_none_or(|name| name == admitted.name());
    let selected_dependency = if root_selected {
        None
    } else {
        dependencies
            .iter()
            .find(|artifact| Some(artifact.identity.as_str()) == requested_owner)
    };
    let (selected_package, selected_bytes, selected_identities, selected_equality) =
        if root_selected {
            (
                &admitted,
                request.package().bytes(),
                &root_identities,
                root_equality.as_ref(),
            )
        } else if let Some(artifact) = selected_dependency {
            (
                artifact.package.as_ref(),
                artifact.bytes.as_ref(),
                &artifact.identities,
                Some(&artifact.equality),
            )
        } else {
            return Err(ReplayRefusal::UnknownOwner {
                owner: owner.cloned().ok_or_else(|| {
                    ReplayRefusal::Fault(InternalFault::new(
                        "strict-replay",
                        "selected-owner-is-present",
                    ))
                })?,
                package: LibraryName::of_package(&admitted),
            });
        };
    let selected_closure = if root_selected {
        dependencies.clone()
    } else {
        dependencies
            .iter()
            .filter(|artifact| Some(artifact.identity.as_str()) != requested_owner)
            .cloned()
            .collect()
    };
    let bare = fsl_package::BarePackage::new(selected_package)
        .with_canonical_bytes(selected_bytes)
        .with_dependency_artifacts(&selected_closure, &mut budget)
        .map_err(|refusal| producer_handoff_join_refusal(refusal, &budget))?
        .with_supply(
            fsl_package::BareSupply {
                identities: selected_identities,
                equality: selected_equality,
            },
            &mut budget,
        )
        .map_err(|failure| {
            producer_handoff_join_refusal(
                fsl_package::DependencyJoinRefusal::from(failure),
                &budget,
            )
        })?;

    let projection = bare
        .project_function(&function_name.render_dotted())
        .map_err(|failure| strict_projection_refusal(failure, &budget, bare.package().name()))?
        .ok_or_else(|| ReplayRefusal::UnknownFunction {
            selection: function_name.clone(),
            package: LibraryName::of_package(bare.package()),
        })?;
    let reader_function = projection.selected_function().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "strict-replay",
            "projected-function-has-selected-function",
        ))
    })?;
    if owner.is_some_and(|owner| owner.as_str() != bare.package().name()) {
        return Err(ReplayRefusal::UnknownOwner {
            owner: owner
                .cloned()
                .unwrap_or_else(|| LibraryName::of_package(bare.package())),
            package: LibraryName::of_package(&admitted),
        });
    }
    let call_name = fsl_eval::value::QualifiedName::unqualified(reader_function.name)
        .map_err(|_| ReplayRefusal::Fault(InternalFault::new("strict-replay", "function-name")))?;
    let call = Selected {
        name: call_name,
        identity: reader_function.node.clone(),
        parameters: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.node.clone())
            .collect(),
        parameter_names: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.name.clone())
            .collect(),
        types: reader_function
            .parameters
            .iter()
            .map(|parameter| parameter.value_type.clone())
            .collect(),
    };
    let claim = strict_function_claim(&bare, &projection, &call, target, &function_name)?;
    if matches!(claim, FunctionClaim::Predicate)
        && reader_function.result_type != &ValueType::Boolean
    {
        return Err(ReplayRefusal::NotAPredicate {
            selection: function_name.clone(),
            package: LibraryName::of_package(bare.package()),
        });
    }
    let world = bare
        .world()
        .map_err(|failure| strict_projection_refusal(failure, &budget, bare.package().name()))?;
    if request.object_environment().is_some()
        && !object_environment::holds_reference(world.types(), &call.types)
    {
        return Err(ReplayRefusal::UnusedObjectEnvironment);
    }
    let selections = bare.model_selections();
    let model_selection =
        fsl_semantics::model::observation::ModelSelections::from(selections.as_slice());
    let model =
        argument::ReferenceModel::from_selections(model_selection, &packages, caller.spine.model);
    let enums = checked_package_enum_declarations(&root_identities, &dependencies);
    let claim_free_plain_call = matches!(request.source(), ReplaySource::ClaimFree)
        && call.parameters.is_empty()
        && matches!(claim, FunctionClaim::Predicate);
    replay_selected_function(
        &request,
        &call,
        &claim,
        claim_free_plain_call,
        world.types(),
        enums,
        &model,
        &bare,
        cancel,
        |references| {
            object_environment::admit_from_projection(
                &request,
                fsl_semantics::model::observation::ModelSelections::from(selections.as_slice()),
                world.types(),
                &packages,
                caller.spine.model,
                call.identity.clone(),
                references,
                &caller,
            )
        },
        |location| {
            location
                .map(|location| {
                    projection.source_at_location(&bare, location).map_err(|_| {
                        ReplayRefusal::Fault(InternalFault::new(
                            "strict-replay",
                            "function-result-location-has-source-attribution",
                        ))
                    })
                })
                .transpose()
                .map(|region| region.into_iter().flatten().collect())
        },
    )
}

fn checked_package_enum_declarations(
    root: &fsl_package::ReadIdentityRows,
    dependencies: &[fsl_package::DependencyArtifact],
) -> Vec<argument::EnumDeclaration> {
    let mut declarations = Vec::new();
    for rows in
        std::iter::once(root).chain(dependencies.iter().map(|artifact| &artifact.identities))
    {
        declarations.extend(rows.source_enums().iter().map(|row| {
            argument::EnumDeclaration {
                key: row.declaration.node_key.clone(),
                members: row
                    .members
                    .iter()
                    .map(|member| member.case.to_string())
                    .collect(),
            }
        }));
        declarations.extend(
            rows.model_enum_shapes()
                .iter()
                .map(|row| argument::EnumDeclaration {
                    key: row.node_key.clone(),
                    members: row.cases.iter().map(|case| case.case.to_string()).collect(),
                }),
        );
    }
    declarations
}

fn strict_function_claim(
    package: &fsl_package::BarePackage<'_>,
    projection: &fsl_package::ReaderProtocolProjection,
    call: &Selected,
    target: &ReplayTarget,
    function: &QualifiedName,
) -> Result<FunctionClaim, ReplayRefusal> {
    let key = target
        .occurrence_key()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    if *key == declaration_occurrence(call.identity.clone()) {
        return Ok(FunctionClaim::Predicate);
    }
    let refused = || ReplayRefusal::ClaimOccurrence {
        key: key.clone(),
        function: function.clone(),
    };
    let requirement = package
        .call_requirements(&function.render_dotted())
        .into_iter()
        .find(|requirement| requirement.occurrence() == key)
        .ok_or_else(refused)?;
    let Some(filament_contract_model::RequirementRecord::ValueValidity(record)) =
        requirement.item().record.as_ref()
    else {
        return Err(refused());
    };
    if package.node_key(&record.owner).as_ref() != Some(&call.identity) {
        return Err(refused());
    }
    let roots = record
        .extent_roots
        .iter()
        .map(|root| {
            package.node_key(root).ok_or_else(|| {
                ReplayRefusal::Fault(InternalFault::new(
                    "strict-replay",
                    "requirement-extent-root-has-structural-key",
                ))
            })
        })
        .collect::<Result<_, _>>()?;
    let site = projection
        .location_for_occurrence(key)
        .cloned()
        .ok_or_else(refused)?;
    Ok(FunctionClaim::Application(ApplicationClaim { site, roots }))
}

fn strict_projection_refusal(
    failure: fsl_package::BareSelectionFailure,
    budget: &filament_contract_model::NativeJoinBudget,
    package: &str,
) -> ReplayRefusal {
    match failure {
        fsl_package::BareSelectionFailure::NativeJoin(failure) => {
            producer_handoff_join_refusal(fsl_package::DependencyJoinRefusal::from(failure), budget)
        }
        fsl_package::BareSelectionFailure::Identity(_)
        | fsl_package::BareSelectionFailure::Equality(_)
        | fsl_package::BareSelectionFailure::Unsupported(_) => {
            let Ok(view) = failure.into_view(package) else {
                return ReplayRefusal::Fault(InternalFault::new(
                    "strict-replay",
                    "identity-refusal-has-projection-view",
                ));
            };
            ReplayRefusal::PackageEvidence(Box::new(crate::spine::RunRefusal::PackageProjection(
                view,
            )))
        }
        fsl_package::BareSelectionFailure::FunctionParameterType { position, .. } => {
            ReplayRefusal::PackageEvidence(Box::new(
                crate::spine::RunRefusal::UnsupportedParameter { position },
            ))
        }
        fsl_package::BareSelectionFailure::FunctionResultType { function, .. } => {
            ReplayRefusal::PackageEvidence(Box::new(crate::spine::RunRefusal::UnsupportedResult {
                function,
            }))
        }
        fsl_package::BareSelectionFailure::Slot(failure) => match failure {
            fsl_package::SlotSelectionFailure::Fault(fault) => ReplayRefusal::Fault(fault),
            fsl_package::SlotSelectionFailure::MissingNode(_)
            | fsl_package::SlotSelectionFailure::MalformedNode(_)
            | fsl_package::SlotSelectionFailure::MissingMember { .. } => {
                ReplayRefusal::PackageRead(PackageReadRefusal::Malformed)
            }
        },
    }
}

#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7")]
#[implements("FSpec-FR-323-AC-51", "FSpec-FR-207-AC-14")]
#[implements("FR-071-AC-33")]
#[implements("FR-098-AC-12", "FR-277-AC-5", "FR-486-AC-7")]
fn replay_with_cancel_temporal_selections_and_counter<C: ParseCallCounter>(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    parse_calls: &mut C,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ReplayResult, ReplayRefusal> {
    if let Some(cause) = cancel.cause() {
        if matches!(
            &wire.source,
            ReplaySource::Witness(_) | ReplaySource::Input(_)
        ) && wire.replay_target.members.function.is_some()
        {
            if let Ok(request) = ReplayRequest::decode(wire.clone(), replay_limits) {
                let mut run = SuppliedRun::new(request.supplied_limits(), cancel.clone())
                    .map_err(ReplayRefusal::Supplied)?;
                if let Err(stop) = run.charge_conversion(
                    0,
                    SuppliedEvent::WitnessPreflight,
                    SuppliedLocus::Witness {
                        argument: 0,
                        position: 0,
                    },
                ) {
                    return settle_supplied(&request, SuppliedFailure::Stop(stop));
                }
            }
        }
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let request = ReplayRequest::decode(wire, replay_limits)?;
    if matches!(request.source(), ReplaySource::ProtocolAnalysis(_)) {
        return Err(ReplayRefusal::WrongProtocolAnalysisEntry);
    }
    if matches!(request.source(), ReplaySource::ModelGraph(_)) {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    }
    if matches!(request.source(), ReplaySource::ModelTrace) {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    }
    if request
        .replay_target()
        .is_some_and(|target| target.member() == TargetMember::Function)
    {
        match request.source() {
            ReplaySource::ClaimFree => {
                return Err(ReplayRefusal::Request(
                    ReplayRequestRefusal::ObservationIdentity {
                        pointer: "/replay/observation",
                        cause: crate::request::InvocationIdentityCause::SourceUnavailable,
                    },
                ));
            }
            _ => {}
        }
    }
    let function = match request.source() {
        ReplaySource::ObservedTemporal(_) => None,
        ReplaySource::ModelGraph(_)
        | ReplaySource::ProtocolAnalysis(_)
        | ReplaySource::ModelTrace => None,
        ReplaySource::Witness(_) | ReplaySource::Input(_) | ReplaySource::ClaimFree => {
            Some(declared_function_target(&request, ReplayEntry::Replay)?)
        }
        ReplaySource::Hybrid(_) => None,
    };
    let caller = request_limits(
        request.stage_limits(),
        request.accounting_limits(),
        replay_limits,
    )?;
    if request
        .replay_target()
        .is_some_and(|target| target.member() == TargetMember::Function)
        && matches!(
            request.source(),
            ReplaySource::Witness(_) | ReplaySource::Input(_)
        )
    {
        admit_function_source_observation(&request, caller.observation, cancel, output_owner)?;
    }
    let compiled = recompile_with_temporal_selections_and_counter(
        &request,
        packages,
        &caller,
        temporal_selections,
        parse_calls,
    )?;
    if let ReplaySource::ObservedTemporal(_) = request.source() {
        return replay_observed_temporal(request, compiled, caller, cancel);
    }
    if let ReplaySource::Hybrid(counterexample) = request.source() {
        let counterexample = (**counterexample).clone();
        return replay_hybrid(request, &compiled, &counterexample);
    }
    let (function, owner) = function.ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "non-temporal-source-has-function-target",
        ))
    })?;
    replay_function(&request, &compiled, &caller, function, owner, cancel)
}

/// Resolve and admit the source-selected invocation and its pre snapshot
/// before the function source is recompiled or evaluated.
#[implements(
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-26",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29",
    "FSpec-FR-336-AC-21"
)]
pub(super) fn admit_function_source_observation(
    request: &ReplayRequest,
    limits: fsl_semantics::model::observation::ObservationLimits,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<(), ReplayRefusal> {
    let invalid = || {
        ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
            pointer: "/replay/observation",
            cause: crate::request::InvocationIdentityCause::Invalid,
        })
    };
    if !matches!(
        request.source(),
        ReplaySource::Witness(_) | ReplaySource::Input(_)
    ) {
        return Err(ReplayRefusal::Request(
            ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: crate::request::InvocationIdentityCause::SourceUnavailable,
            },
        ));
    }
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let selected_invocation = request.source_invocation().ok_or_else(invalid)?;
    let observation = request.observation().ok_or_else(invalid)?;
    output_owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let invocation_bytes = resolve_source_document(
        request,
        &selected_invocation.authority,
        &selected_invocation.identity,
        "filament.state.invocation/v1",
        cancel,
        output_owner,
    )?;
    output_owner
        .admit_work(u64::try_from(invocation_bytes.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    let pre = fsl_semantics::model::observation::function_source_pre_reference(
        &invocation_bytes,
        selected_invocation,
        limits,
    )
    .map_err(source_observation_admission_refusal)?;
    output_owner
        .admit_work(1)
        .map_err(ReplayRefusal::OutputAdmission)?;
    let snapshot_bytes = resolve_source_document(
        request,
        &pre.authority,
        &pre.identity,
        "filament.state.snapshot/v1",
        cancel,
        output_owner,
    )?;
    if let Some(cause) = cancel.cause() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    output_owner
        .admit_work(u64::try_from(snapshot_bytes.len()).unwrap_or(u64::MAX))
        .map_err(ReplayRefusal::OutputAdmission)?;
    fsl_semantics::model::observation::check_function_source_observation(
        &snapshot_bytes,
        &pre,
        selected_invocation,
        observation,
        limits,
    )
    .map_err(source_observation_admission_refusal)
}

fn source_observation_admission_refusal(failure: AdmissionFailure) -> ReplayRefusal {
    let invalid_input = match &failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            Code::from_code(record.catalog.code()) == Some(Code::InvalidRuntimeInput)
                && record.catalog.cause() == "invalid-value"
        }
        AdmissionFailure::Fault(_) => false,
    };
    if invalid_input {
        observation_invalid_refusal()
    } else {
        ReplayRefusal::Admission(failure)
    }
}

/// Select the unique byte content for one source document identity across
/// ordinary source provisions and the request's document provisions.
#[implements("FR-071-AC-33")]
fn resolve_source_document(
    request: &ReplayRequest,
    authority: &str,
    identity: &str,
    expected_format: &str,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<Vec<u8>, ReplayRefusal> {
    let mut selected: Option<&[u8]> = None;
    for (provided_authority, provided_identity, bytes) in request.byte_provision().entries() {
        if provided_authority == authority && provided_identity == identity {
            if let Some(cause) = cancel.cause() {
                return Err(ReplayRefusal::Cancelled(cause));
            }
            output_owner
                .admit_work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
                .map_err(ReplayRefusal::OutputAdmission)?;
            if fsl_semantics::model::observation::document_format(bytes) == Some(expected_format) {
                select_source_bytes(&mut selected, bytes)?;
            }
        }
    }
    for bytes in request.byte_provision().documents() {
        if let Some(cause) = cancel.cause() {
            return Err(ReplayRefusal::Cancelled(cause));
        }
        output_owner
            .admit_work(u64::try_from(bytes.len()).unwrap_or(u64::MAX))
            .map_err(ReplayRefusal::OutputAdmission)?;
        if fsl_semantics::model::observation::document_format(bytes) != Some(expected_format) {
            continue;
        }
        let Some(reference) = fsl_semantics::model::observation::document_reference(bytes) else {
            continue;
        };
        if reference.authority == authority && reference.identity == identity {
            select_source_bytes(&mut selected, bytes)?;
        }
    }
    selected
        .map(<[u8]>::to_vec)
        .ok_or_else(source_observation_unavailable_refusal)
}

#[implements("FR-071-AC-33")]
fn source_observation_unavailable_refusal() -> ReplayRefusal {
    ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
        pointer: "/replay/observation",
        cause: crate::request::InvocationIdentityCause::SourceUnavailable,
    })
}

fn observation_invalid_refusal() -> ReplayRefusal {
    ReplayRefusal::Request(ReplayRequestRefusal::ObservationIdentity {
        pointer: "/replay/observation",
        cause: crate::request::InvocationIdentityCause::Invalid,
    })
}

fn select_source_bytes<'a>(
    selected: &mut Option<&'a [u8]>,
    candidate: &'a [u8],
) -> Result<(), ReplayRefusal> {
    if selected.is_some_and(|existing| existing != candidate) {
        return Err(ReplayRefusal::Request(
            ReplayRequestRefusal::IdentityContentConflict,
        ));
    }
    *selected = Some(candidate);
    Ok(())
}

/// Evaluate and settle an already recompiled function claim under its caller's limits.
#[deny(clippy::wildcard_enum_match_arm)]
#[implements("FR-063-AC-7", "FR-098-AC-18", "FR-098-AC-22", "FR-098-AC-27")]
fn replay_function(
    request: &ReplayRequest,
    compiled: &Recompiled,
    caller: &CallerLimits,
    function: &QualifiedName,
    owner: Option<&LibraryName>,
    cancel: &Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    // FR-098, FR-121: the function is looked up in the owner's package when
    // the target names one, and in the unit's own only otherwise.
    let declaring = compiled.declaring(owner)?;
    let package = declaring.package;
    let replay_target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let claim = function_claim(declaring, function, replay_target)?;
    let call = select(declaring, function, claim.kind())?;
    // Claim-free settlement requires its explicit source marker. Even an
    // empty Input remains a stored counterexample and keeps violation claim.
    let claim_free_plain_call = matches!(request.source(), ReplaySource::ClaimFree)
        && call.parameters.is_empty()
        && matches!(&claim, FunctionClaim::Predicate);
    // FR-098 step 1, after the join and before any conversion.
    if request.object_environment().is_some()
        && !object_environment::holds_reference(package.graph().scope().types(), &call.types)
    {
        return Err(ReplayRefusal::UnusedObjectEnvironment);
    }
    let model = compiled.reference_model(package);
    replay_selected_function(
        &request,
        &call,
        &claim,
        claim_free_plain_call,
        package.graph().scope().types(),
        argument::enum_declarations(package),
        &model,
        package,
        cancel,
        |references| {
            object_environment::admit(
                &request,
                &compiled,
                declaring,
                call.identity.clone(),
                references,
                &caller,
            )
        },
        |location| {
            Ok(location
                .and_then(|location| package.graph().region(location))
                .into_iter()
                .collect())
        },
    )
}

/// Run and settle a selected function over either the source checked package
/// or the strict checked-v2 package projection. Argument joining, conversion,
/// cancellation, supplied-value accounting, call evaluation and claim
/// settlement have one definition across both admissions.
#[allow(clippy::too_many_arguments)]
fn replay_selected_function<P, E, R>(
    request: &ReplayRequest,
    call: &Selected,
    claim: &FunctionClaim,
    claim_free_plain_call: bool,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    enums: Vec<argument::EnumDeclaration>,
    model: &argument::ReferenceModel<'_>,
    package: &P,
    cancel: &Cancel,
    admit_environment: E,
    regions: R,
) -> Result<ReplayResult, ReplayRefusal>
where
    P: CheckedPackageEvaluation,
    E: FnOnce(
        &[(usize, filament_exact::ObjectReference)],
    ) -> Result<ObjectEnvironment, ReplayRefusal>,
    R: FnOnce(
        Option<&Location>,
    ) -> Result<Vec<fsl_foundation::source::provenance::SourceRegion>, ReplayRefusal>,
{
    let joined = arguments_for_parameters(
        &call.parameters,
        &call.types,
        request.source(),
        request.obligation_identity(),
        claim.unread_roots(),
    )?;
    let limits = request.accounting_limits();
    let mut run = SuppliedRun::new(request.supplied_limits(), cancel.clone())
        .map_err(ReplayRefusal::Supplied)?;
    let converted = match argument::convert_arguments_from_projection(
        types,
        enums,
        &call.types,
        &joined,
        &limits,
        &mut run,
        model,
    ) {
        Ok(converted) => converted,
        Err(Stopped::Refusal(refusal)) => return Err(*refusal),
        Err(Stopped::Supplied(failure)) => return settle_supplied(request, failure),
    };
    // FR-098 steps 3 and 4: without a named environment the call runs over
    // unresolved references; otherwise the selected package route admits the
    // request's actual environment and resolves every converted reference.
    let environment = if request.object_environment().is_some() {
        admit_environment(&converted.references)?
    } else {
        ObjectEnvironment::default().with_unresolved_references()
    };
    let mut meter = Meter::new(limits).with_cancel(cancel.clone());
    let evaluation = match package.call_supplied(
        &call.name,
        converted.values,
        &environment,
        &mut meter,
        &mut run,
    ) {
        Ok(evaluation) => evaluation,
        // A supplied-phase stop is the run's full record, whatever arm the
        // checked call gave it; anything else is the call's own failure.
        Err(failure) => return after_call_failure(&request, &run, failure),
    };
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let mut limit = None;
    // FR-098 "Application claim: the observation": the call stopped
    // undefined at the application step of the claim's own site. A stop
    // inside an operand or at another occurrence is no observation. The
    // evaluation's frame depth distinguishes a stop at the same source site
    // in a nested call from the selected call's own stop.
    let failed_at_site = match &claim {
        FunctionClaim::Application(application) => {
            evaluation.frame_depth == 0 && evaluation.location.as_ref() == Some(&application.site)
        }
        FunctionClaim::Predicate => false,
    };
    let (replayed, value) = match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => match (&claim, value) {
            (FunctionClaim::Predicate, Value::Boolean(holds)) => (
                if holds {
                    Category::Success
                } else {
                    Category::Violation
                },
                Some(EvaluatedValue::Boolean(holds)),
            ),
            // A completed call with no failing observation holds the claim,
            // whether or not it evaluated the occurrence on any path. FR-098's
            // "completes outside the record's result bound" arm is not
            // implemented: no checked package reaches it, and omitting it
            // fails safe (a missed reproduction, never an invented one).
            (FunctionClaim::Application(_), _) => {
                (Category::Success, Some(EvaluatedValue::Boolean(true)))
            }
            // `select` admitted only a function declared `Boolean`.
            (FunctionClaim::Predicate, _) => {
                return Err(ReplayRefusal::Fault(InternalFault::new(
                    "replay",
                    "boolean-function-completes-a-boolean",
                )));
            }
        },
        FamilyOutcome::Evaluated(Outcome::Undefined(_)) if failed_at_site => {
            (Category::Violation, Some(EvaluatedValue::Boolean(false)))
        }
        FamilyOutcome::Evaluated(Outcome::Refused(_)) => (Category::Refusal, None),
        FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)) => {
            limit = Some(incomplete);
            (Category::Incomplete, None)
        }
        // O-16's `undefined` row is not a proof category, and a
        // family-owned result is not a kernel verdict: neither agrees.
        FamilyOutcome::Evaluated(Outcome::Undefined(_)) | FamilyOutcome::FamilyEvaluated(_) => {
            (Category::Inconclusive, None)
        }
        // FR-063: no arm for the probe variant under `--cfg seam_probe`
        // alone -- this match is the replay facade's own seam over
        // `FamilyOutcome` (`E0004` in `xtask seam-probe`'s build of this
        // crate): a family whose S6a result is new widens the facade here
        // (ADR-013 TK-01). The arm below exists only in the probe's build of
        // the root crate (`--cfg seam_probe_replay_downstream`), which
        // depends on this crate. Do not add a catch-all to make it compile.
        #[cfg(seam_probe_replay_downstream)]
        FamilyOutcome::__SeamProbe => {
            unreachable!("never constructed outside the probe build")
        }
    };
    let regions = regions(evaluation.location.as_ref())?;
    let settled = settle(
        request,
        replayed,
        value,
        regions,
        consumed(&meter),
        claim_free_plain_call,
    )
    .with_function_parameter_paths(function_parameter_paths(request, &call.parameter_names));
    Ok(match limit {
        Some(incomplete) => settled.with_limit(incomplete),
        None => settled,
    })
}

/// FR-098's hybrid `state_clause` arm: resolve the claim in the recompiled
/// graph, admit the caller's trace, then run FR-193 static and exact replay.
fn replay_hybrid(
    request: ReplayRequest,
    compiled: &Recompiled,
    counterexample: &HybridCounterexample,
) -> Result<ReplayResult, ReplayRefusal> {
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    let Some(clause) = target.as_state_clause() else {
        return Err(wrong_target(
            target,
            ReplayEntry::ReplayStateClause,
            TargetMember::StateClause,
        ));
    };
    let graph = compiled.checked.package().graph();
    let claim_position = match clause.segments() {
        [name] => graph
            .hybrid_claim_sites()
            .iter()
            .position(|site| site.name == name.as_str()),
        _ => None,
    }
    .ok_or_else(|| ReplayRefusal::UnknownClause {
        clause: clause.clone(),
        package: compiled.package.clone(),
    })?;
    let claim = graph
        .hybrid_claims()
        .get(claim_position)
        .ok_or_else(|| ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model")))?;
    let model = graph
        .hybrid_models()
        .get(claim.model.get())
        .ok_or_else(|| ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model")))?;
    crate::hybrid_replay::admit(model, &counterexample.trace)
        .map_err(ReplayRefusal::HybridTrace)?;
    let certificate = request
        .hybrid_certificate()
        .map(|value| {
            crate::hybrid_replay::read_certificate(
                model,
                crate::hybrid_replay::Expect::Witness(&counterexample.trace),
                value,
            )
        })
        .transpose()
        .map_err(|refusal| ReplayRefusal::HybridCertificate(refusal.under("/replay")))?;

    let work_units = request.accounting_limits().work_units;
    let mut meter = HybridReplayMeter::new(work_units);
    let static_outcome = match static_replay(graph, claim, &counterexample.trace, &mut meter) {
        Ok(outcome) => outcome,
        Err(HybridReplayRefusal::ResourceExhausted { .. }) => {
            return Ok(ReplayResult::Hybrid(HybridReplayResult {
                settlement: HybridReplaySettlement::Incomplete { work_units },
                counterexample_wire: None,
            }));
        }
        Err(refusal) => return Err(hybrid_runtime_refusal(refusal)),
    };
    let exact = match exact_replay(graph, claim, &counterexample.trace, &mut meter) {
        Ok(exact) => exact,
        Err(HybridReplayRefusal::ResourceExhausted { .. }) => {
            return Ok(ReplayResult::Hybrid(HybridReplayResult {
                settlement: HybridReplaySettlement::Incomplete { work_units },
                counterexample_wire: None,
            }));
        }
        Err(refusal) => return Err(hybrid_runtime_refusal(refusal)),
    };
    let (settlement, counterexample_wire) = match exact {
        ExactReplay::Reproduced(found) => {
            let wire = hybrid_counterexample_wire(compiled, graph, claim_position, model, &found)?;
            (
                HybridReplaySettlement::Reproduced {
                    replay: HybridReplayRecord {
                        static_outcome,
                        exact_reproduced: true,
                    },
                    counterexample: found,
                },
                Some(wire),
            )
        }
        ExactReplay::NotReproduced { at, check } => (
            HybridReplaySettlement::Inconclusive {
                replay: ReplayRecord {
                    static_outcome,
                    exact: Some(ExactRecord::NotReproduced { at, check }),
                },
                disagreement: crate::HybridTraceDisagreement::NotReproduced {
                    counterexample: Box::new(counterexample.clone()),
                },
            },
            Some(hybrid_counterexample_wire(
                compiled,
                graph,
                claim_position,
                model,
                counterexample,
            )?),
        ),
        ExactReplay::NotExact => {
            let witnessed = match &certificate {
                Some(certificate) => crate::hybrid_replay::check_certificate(
                    graph,
                    claim,
                    certificate,
                    None,
                    Some(&counterexample.trace),
                    &mut meter,
                )
                .map_err(hybrid_runtime_refusal)?,
                None => crate::hybrid_replay::CertificateOutcome::Rejected(
                    crate::hybrid_replay::Rejection {
                        rule: crate::hybrid_replay::HybridCertificateRule::WitnessStart,
                        at: String::new(),
                    },
                ),
            };
            let record = ReplayRecord {
                static_outcome,
                exact: Some(ExactRecord::NotExact),
            };
            match witnessed {
                crate::hybrid_replay::CertificateOutcome::Accepted(
                    crate::hybrid_replay::Acceptance::Witness(decisive),
                ) if crate::hybrid::witness_agrees(&counterexample.kind, &decisive) => {
                    let found = HybridCounterexample {
                        kind: decisive.kind,
                        trace: counterexample.trace.clone(),
                    };
                    let wire =
                        hybrid_counterexample_wire(compiled, graph, claim_position, model, &found)?;
                    (
                        HybridReplaySettlement::ReproducedWithValidatedWitness { replay: record },
                        Some(wire),
                    )
                }
                crate::hybrid_replay::CertificateOutcome::Rejected(rejection)
                    if certificate.is_some()
                        && rejection.rule
                            == crate::hybrid_replay::HybridCertificateRule::WorkLimit =>
                {
                    (HybridReplaySettlement::Incomplete { work_units }, None)
                }
                _ => (
                    HybridReplaySettlement::Inconclusive {
                        replay: record,
                        disagreement: crate::HybridTraceDisagreement::NotExact {
                            counterexample: Box::new(counterexample.clone()),
                        },
                    },
                    Some(hybrid_counterexample_wire(
                        compiled,
                        graph,
                        claim_position,
                        model,
                        counterexample,
                    )?),
                ),
            }
        }
    };
    Ok(ReplayResult::Hybrid(HybridReplayResult {
        settlement,
        counterexample_wire,
    }))
}

fn hybrid_counterexample_wire(
    compiled: &Recompiled,
    graph: &fsl_semantics::CheckedGraph,
    claim: usize,
    model: &fsl_semantics::check::CheckedHybridModel,
    counterexample: &HybridCounterexample,
) -> Result<serde_json::Value, ReplayRefusal> {
    let locus = match &counterexample.kind {
        HybridCounterexampleKind::Formula => None,
        HybridCounterexampleKind::UndefinedEvaluation { at, .. } => {
            let wire = fsl_semantics::check::wire_id::WireGraph::of_package_bytes(
                compiled.emitted.package().bytes(),
            )
            .map_err(|_| {
                ReplayRefusal::Fault(InternalFault::new(
                    "replay",
                    "hybrid-counterexample-wire-graph",
                ))
            })?;
            Some(
                crate::hybrid_locus_wire(graph, &wire, claim, &at.locus).ok_or_else(|| {
                    ReplayRefusal::Fault(InternalFault::new(
                        "replay",
                        "hybrid-counterexample-locus-is-spellable",
                    ))
                })?,
            )
        }
    };
    Ok(counterexample.to_wire(model, &|_| locus.clone().unwrap_or(serde_json::Value::Null)))
}

/// FR-750's hybrid replay refusal mapping for checked-package faults.
fn hybrid_runtime_refusal(refusal: HybridReplayRefusal) -> ReplayRefusal {
    match refusal {
        HybridReplayRefusal::Trace(trace) => ReplayRefusal::HybridTrace(trace),
        HybridReplayRefusal::UnknownModel(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-claim-model"))
        }
        HybridReplayRefusal::Expansion(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-call-expansion"))
        }
        HybridReplayRefusal::Exact(ExactGap::IllKindedTerm) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-term-kind"))
        }
        HybridReplayRefusal::Exact(_) => {
            ReplayRefusal::Fault(InternalFault::new("replay", "hybrid-exact-replay"))
        }
        HybridReplayRefusal::ResourceExhausted { .. } => ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "hybrid-resource-exhaustion-settles-incomplete",
        )),
        HybridReplayRefusal::CertificateRetention { rejection, failure } => {
            ReplayRefusal::CertificateRetention { rejection, failure }
        }
    }
}

/// The checked call's failure, read as the run's full supplied-phase record
/// when the run stopped (FR-277), and as the call's own failure otherwise.
fn after_call_failure(
    request: &ReplayRequest,
    run: &SuppliedRun,
    failure: CallFailure,
) -> Result<ReplayResult, ReplayRefusal> {
    match run.failure() {
        Some(recorded) => settle_supplied(request, recorded.clone()),
        None => Err(call_failure_to_replay_refusal(failure)),
    }
}

/// A supplied-value phase that stopped before the call: a helper or counter
/// ceiling settles the replay `inconclusive`/`NoValue` with the phase-marked
/// pre-call limit; every other stop is its own typed refusal (FR-277).
fn settle_supplied(
    request: &ReplayRequest,
    failure: SuppliedFailure,
) -> Result<ReplayResult, ReplayRefusal> {
    match failure {
        SuppliedFailure::Stop(stop) if stop.limit().is_some() => Ok(settle(
            request,
            Category::Incomplete,
            None,
            Vec::new(),
            charges(std::iter::empty()),
            false,
        )
        .with_pre_call(stop)),
        SuppliedFailure::Stop(stop) => Err(ReplayRefusal::Supplied(stop)),
        SuppliedFailure::Unsupported(stop) => Err(ReplayRefusal::UnsupportedHelper(stop)),
        SuppliedFailure::Fault(fault) => Err(ReplayRefusal::Fault(fault)),
    }
}

/// The result on the arm of the request's replay source.
fn settle(
    request: &ReplayRequest,
    replayed: Category,
    value: Option<EvaluatedValue>,
    regions: Vec<fsl_foundation::source::provenance::SourceRegion>,
    charges: ScalarLimits,
    claim_free_plain_call: bool,
) -> ReplayResult {
    let proved = ReplayResultVerdict::from_category(if claim_free_plain_call {
        replayed
    } else {
        Category::Violation
    });
    // ADR-031 SW-7: a function call's result has no decisive occurrence, so
    // it carries no record.
    match request.source() {
        ReplaySource::Witness(_) => ReplayResult::Witness(WitnessArmResult::settle(
            proved,
            ReplayResultVerdict::from_category(replayed),
            replayed,
            value,
            WitnessCheck::Agrees(None),
            regions,
            charges,
        )),
        ReplaySource::Input(_) | ReplaySource::ClaimFree => {
            ReplayResult::Input(InputArmResult::settle(
                proved,
                ReplayResultVerdict::from_category(replayed),
                replayed,
                value,
                WitnessCheck::Agrees(None),
                regions,
                charges,
            ))
        }
        ReplaySource::ObservedTemporal(_) => {
            unreachable!("observed temporal requests dispatch before function replay settlement")
        }
        ReplaySource::ModelGraph(_) => {
            unreachable!("state-graph requests dispatch before function replay settlement")
        }
        ReplaySource::ProtocolAnalysis(_) => {
            unreachable!("protocol analysis requests dispatch before function replay settlement")
        }
        ReplaySource::ModelTrace => {
            unreachable!("model-trace requests dispatch through the typed model entry")
        }
        ReplaySource::Hybrid(_) => {
            unreachable!("hybrid requests dispatch before function replay settlement")
        }
    }
}

/// FR-096-AC-15, SR-746 FND-002: a broken S6a invariant -- including a
/// kernel `Refusal::CheckedInvariant`, which the seam itself now turns into
/// `CallFailure::Fault` before `package.call` ever returns -- settles
/// `Err(ReplayRefusal::Fault(_))`, never `Ok(ReplayResult::..)` with
/// `Category::Refusal`. `CallFailure::Input` passes its own refusal
/// through unchanged.
fn call_failure_to_replay_refusal(failure: CallFailure) -> ReplayRefusal {
    match failure {
        CallFailure::Input(refusal) => ReplayRefusal::Input(refusal),
        // FR-049-AC-2: the call's entry refused its object environment, a
        // caller input refusal. This path selects no checked protocol slot,
        // so every other admission failure is a broken invariant.
        CallFailure::Admission(failure) => {
            match fsl_eval::value::object_environment_refusal(&failure) {
                Some(record) => ReplayRefusal::ObjectEnvironment(
                    object_environment::ObjectEnvironmentFailure::Admission(
                        fsl_semantics::model::observation::AdmissionFailure::Refused(Box::new(
                            record.clone(),
                        )),
                    ),
                ),
                None => ReplayRefusal::Fault(InternalFault::new(
                    "call",
                    "function-replay-has-no-protocol-slot-admission",
                )),
            }
        }
        CallFailure::Fault(fault) => ReplayRefusal::Fault(fault),
        // The request replay path constructs no registered host body. Body
        // failures are surfaced unchanged by the checked application facade.
        CallFailure::Body(_) => unreachable!("request replay registers no host bodies"),
        CallFailure::Storage { parameter, failure } => ReplayRefusal::Storage {
            position: parameter,
            failure,
        },
        CallFailure::Supplied(stop) => ReplayRefusal::Supplied(stop),
        CallFailure::UnsupportedHelper(stop) => ReplayRefusal::UnsupportedHelper(stop),
        CallFailure::Cancelled(cause) => ReplayRefusal::Cancelled(cause),
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        CallFailure::Unsupported(_) | CallFailure::Limit(_) => ReplayRefusal::Fault(
            InternalFault::new("call", "interpreter-returns-no-prepare-refusal"),
        ),
    }
}

/// The limits a request replays under: every stage at the request's
/// `stage_limits` entry for its setting, or at its published default, and
/// `replay.input_bytes` from the library entry's own limits. An `s1.input_bytes`
/// entry above `replay.input_bytes` refuses before the recompile.
pub(crate) fn request_limits(
    stage_limits: &StageLimits,
    accounting: ScalarLimits,
    replay: ReplayLimits,
) -> Result<CallerLimits, ReplayRefusal> {
    let limits = CallerLimits::for_request(stage_limits, accounting, replay);
    if let Some(requested) = stage_limits.bound(Setting::S1InputBytes) {
        if requested > replay.input_bytes {
            return Err(ReplayRefusal::LimitAboveReader(LimitAboveReader {
                requested,
                reader: replay.input_bytes,
            }));
        }
    }
    Ok(limits)
}

/// The recompile of a request's unit: its checked package and the bytes it
/// emits.
pub(crate) struct Recompiled {
    /// The recompiled in-process package, with the sources it came from.
    pub(crate) checked: spine::CheckedUnit,
    /// The recompiled package's v2 bytes.
    pub(crate) emitted: spine::EmittedUnit,
    /// The package the unit declares, by its source identity.
    pub(crate) package: LibraryName,
    /// The domain packages the recompile read, by package identity.
    pub(crate) packages: fsl_semantics::model::intake::ModelPackageInput,
    /// The limits the models were normalized under.
    pub(crate) model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
}

impl Recompiled {
    /// Where a reference argument's universe is read from, over `package`.
    pub(crate) fn reference_model<'a>(
        &'a self,
        package: &'a CheckedPackage,
    ) -> argument::ReferenceModel<'a> {
        argument::ReferenceModel::new(package, &self.packages, self.model_limits)
    }

    /// The unit's own package, the one a one-segment function name resolves in.
    pub(crate) fn own(&self) -> Declaring<'_> {
        Declaring {
            package: self.checked.package(),
            library: &self.package,
            imported: false,
        }
    }

    /// The package that declares a `function` target's function: the unit's
    /// own, or the checked package of the direct import `owner` names (FR-121:
    /// `CheckedPackage::dependencies` holds only direct imports, built from the
    /// request's dependency lock).
    pub(crate) fn declaring<'a>(
        &'a self,
        owner: Option<&'a LibraryName>,
    ) -> Result<Declaring<'a>, ReplayRefusal> {
        let Some(owner) = owner else {
            return Ok(self.own());
        };
        let package = self
            .checked
            .package()
            .dependencies()
            .get(owner)
            .ok_or_else(|| ReplayRefusal::UnknownOwner {
                owner: owner.clone(),
                package: self.package.clone(),
            })?;
        Ok(Declaring {
            package,
            library: owner,
            imported: true,
        })
    }
}

/// The checked package a replayed function is declared in, with the name its
/// refusals pair the function with.
#[derive(Clone, Copy)]
pub(crate) struct Declaring<'a> {
    pub(crate) package: &'a CheckedPackage,
    pub(crate) library: &'a LibraryName,
    /// The package is a direct import's, not the unit's own.
    pub(crate) imported: bool,
}

/// The one source unit a spine run recompiles: its identity, the library name
/// its nodes are keyed under, its display path and its bytes.
pub(crate) struct SpineUnit<'a> {
    pub(crate) identity: &'a SourceIdentity,
    pub(crate) package: &'a LibraryName,
    pub(crate) path: &'a str,
    pub(crate) bytes: &'a [u8],
}

#[allow(
    clippy::too_many_arguments,
    reason = "spine inputs plus selected temporal clocks"
)]
pub(crate) fn run_spine_with_temporal_selections_and_execution_points(
    unit: SpineUnit<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    execution_points: &spine::StateClauseExecutionPoints,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    integer_division: Option<filament_checked::integer_division::AdmittedIntegerDivision>,
    function_modes: Option<
        &std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
    >,
    limits: SpineLimits,
) -> Result<Recompiled, ReplayRefusal> {
    let SpineUnit {
        identity: unit,
        package,
        path,
        bytes,
    } = unit;
    #[cfg(test)]
    SPINE_RUNS.with(|runs| runs.set(runs.get() + 1));
    let cancel = Cancel::new();
    let refusal = |failure: spine::FrontEndFailure| match failure {
        fsl_foundation::diagnostic::StageFailure::RefusedWithPayload(refusal, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: *refusal,
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        fsl_foundation::diagnostic::StageFailure::LimitWithPayload(limit, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: Box::new(CompileRefusal::Limit(limit)),
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        failure => match spine::refusal_or_fault(failure) {
            Ok(refusal) => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
            Err(fault) => ReplayRefusal::Fault(fault),
        },
    };
    let parsed = spine::parse_for_continuation(
        &ParseRequest {
            source: unit,
            path,
            bytes,
        },
        limits.source,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    let models = spine::select(&parsed, packages, limits.model, &cancel)
        .map_err(refusal)?
        .into_value();
    let checked = spine::check_for_continuation(
        &parsed,
        spine::ContinuationInputs {
            package_name: package.as_str().to_owned(),
            execution_points,
            temporal_selections,
            integer_division,
            function_modes,
        },
        &models,
        dependencies,
        limits,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    let emitted = spine::package_with_temporal_selections(
        &checked,
        temporal_selections,
        limits.package,
        &cancel,
    )
    .map_err(refusal)?
    .into_value();
    Ok(Recompiled {
        checked,
        emitted,
        package: package.clone(),
        packages: packages.clone(),
        model_limits: limits.model,
    })
}

#[cfg(test)]
thread_local! {
    static SPINE_RUNS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn spine_run_count() -> u64 {
    SPINE_RUNS.with(std::cell::Cell::get)
}

/// Recompile the request's one source unit from the byte provision against
/// the dependency input its `dependencies` entries build, with every domain
/// package the provision carries under its package identity as I1's
/// package input, applying ADR-015 D-4's seven rules in order: each rule
/// over every entry, in entry order, before the next.
pub(crate) fn recompile(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
) -> Result<Recompiled, ReplayRefusal> {
    recompile_with_temporal_selections(request, packages, limits, &[])
}

pub(crate) fn recompile_with_temporal_selections(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    temporal_selections: &[fsl_package::TemporalClockSelection],
) -> Result<Recompiled, ReplayRefusal> {
    recompile_with_temporal_selections_and_counter(
        request,
        packages,
        limits,
        temporal_selections,
        &mut NoopParseCallCounter,
    )
}

#[implements("NFR-141-AC-5")]
#[implements("NFR-141-AC-30")]
fn recompile_with_temporal_selections_and_counter<C: ParseCallCounter>(
    request: &ReplayRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &CallerLimits,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    parse_calls: &mut C,
) -> Result<Recompiled, ReplayRefusal> {
    // Rule 1: strictly ascending identities, before anything is built.
    for (index, pair) in request.dependencies().windows(2).enumerate() {
        if let [before, entry] = pair {
            if entry.identity() <= before.identity() {
                return Err(ReplayRefusal::DependencySelections(
                    DependencySelectionsCause::Unordered {
                        index: index + 1,
                        identity: entry.identity().clone(),
                    },
                ));
            }
        }
    }
    // Rule 2: the proved package's and each dependency's sources name
    // non-empty sets of unique source units, independent of request order.
    // Parse package documents once for this request and reuse the same
    // request-local input for owner checks and later admission.
    let definition_documents = DefinitionDocumentOwners::from_request(request, Some(packages));
    let sources = package_sources(request, &definition_documents)?;
    let library_sources = request
        .dependencies()
        .iter()
        .enumerate()
        .map(|(index, entry)| {
            canonical_dependency_sources(index, entry.sources(), &definition_documents)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let provided = |reference: &DefinitionSourceRef| {
        request.byte_provision().get(reference).ok_or_else(|| {
            // `ReplayRequest::decode` refuses an incomplete provision.
            ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "decoded-request-byte-provision-complete",
            ))
        })
    };
    // Rule 3: the dependency input.
    let libraries = request
        .dependencies()
        .iter()
        .zip(library_sources)
        .map(|(entry, references)| {
            references
                .into_iter()
                .map(|reference| {
                    Ok(SuppliedLibrary {
                        identity: entry.identity().as_str().to_owned(),
                        source: labels(reference),
                        path: reference.identity().to_owned(),
                        bytes: provided(reference)?.to_vec(),
                    })
                })
                .collect::<Result<Vec<_>, ReplayRefusal>>()
        })
        .collect::<Result<Vec<_>, ReplayRefusal>>()?;
    let dependencies = DependencyInput::new(libraries.iter().map(|units| {
        units
            .first()
            .expect("dependency sources are non-empty")
            .clone()
    }))
    .map_err(ReplayRefusal::DependencyInput)?;
    let dependencies = request.dependencies().iter().zip(libraries).try_fold(
        dependencies,
        |dependencies, (entry, units)| {
            dependencies
                .with_library_units(entry.identity().as_str(), units)
                .map_err(ReplayRefusal::DependencyInput)
        },
    )?;
    let supplied_internals = request
        .dependencies()
        .iter()
        .filter_map(|entry| {
            entry.refinement_internals().map(|rows| {
                internals_value(rows).map(|value| (entry.identity().as_str().to_owned(), value))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let dependencies = dependencies
        .with_refinement_internals(supplied_internals)
        .map_err(ReplayRefusal::DependencyInput)?;
    for source in &sources {
        dependencies
            .check_unit_owner(&labels(source))
            .map_err(ReplayRefusal::DependencyInput)?;
    }
    parse_calls.record_package_parses(packages.parse_count());
    // Rule 4: the recompile.
    let package_name =
        LibraryName::new(request.package_name()).map_err(ReplayRefusal::InvalidPackageName)?;
    let units = sources
        .iter()
        .map(|source| {
            Ok::<_, ReplayRefusal>((
                labels(source),
                source.identity().to_owned(),
                provided(source)?,
            ))
        })
        .collect::<Result<Vec<_>, _>>()?;
    // FR-640-AC-8: without explicit selections the recompile reads its
    // clocks from the proving package's `temporal_bindings` rows; a replay
    // request carries no `clocks` member of its own.
    let read;
    let clocks = if temporal_selections.is_empty() {
        read = request.package().clocks()?;
        RecompileClocks::ByName(&read)
    } else {
        RecompileClocks::Explicit(temporal_selections)
    };
    let (compiled, evidence) = run_spine_units(
        SpineUnitRun {
            units: &units,
            package: &package_name,
            packages,
            dependencies: &dependencies,
            clocks,
            limits: limits.spine,
            refinement_internals: request.refinement_internals(),
            check_mode: request.package().check_mode(),
            function_modes: &request.package().function_modes(),
            external_package_bytes: request.external_package_allowance(),
        },
        parse_calls,
    )
    .map_err(|failure| {
        locate_dependency_clock_refusal(
            request.package(),
            locate_refinement_internals(request, failure),
        )
    })?;
    // Rule 6: every entry names a selection of the recompiled closure.
    let selections = compiled.checked.package().dependency_selections();
    for entry in request.dependencies() {
        if !selections.contains_key(entry.identity()) {
            return Err(ReplayRefusal::DependencySelections(
                DependencySelectionsCause::Unselected {
                    identity: entry.identity().clone(),
                },
            ));
        }
    }
    check_recorded_modes(request.package().functions(), compiled.emitted.emission())?;
    request
        .package()
        .admit(&evidence, limits.spine.imports.for_ir())
        .map_err(|refusal| ReplayRefusal::PackageWithIdentity {
            refusal,
            identity: request.sources().first().and_then(|source| {
                fsl_foundation::source::provenance::RawSourceRef::new(
                    source.authority().to_owned(),
                    source.identity().to_owned(),
                )
                .ok()
            }),
        })?;
    Ok(compiled)
}

/// Compose the request location only when the genuine compiler owner path
/// identifies an explicitly supplied list. Ordinary compile failures stay intact.
fn locate_refinement_internals(request: &ReplayRequest, failure: ReplayRefusal) -> ReplayRefusal {
    let (refusal, protocol_results) = match failure {
        ReplayRefusal::Recompile { refusal, .. } => (refusal, None),
        ReplayRefusal::RecompileWithProtocolResults {
            refusal,
            protocol_results,
            ..
        } => (refusal, Some(protocol_results)),
        other => return other,
    };
    let pointer = refinement_internals_pointer(request, &refusal);
    match pointer {
        Some(pointer) => ReplayRefusal::RefinementInternals {
            refusal,
            pointer,
            protocol_results,
        },
        None => match protocol_results {
            Some(protocol_results) => ReplayRefusal::RecompileWithProtocolResults {
                refusal,
                protocol_results,
                pointer: None,
            },
            None => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
        },
    }
}

fn locate_dependency_clock_refusal(
    package: &ReplayPackage,
    failure: ReplayRefusal,
) -> ReplayRefusal {
    let (refusal, protocol_results) = match failure {
        ReplayRefusal::Recompile { refusal, .. } => (refusal, None),
        ReplayRefusal::RecompileWithProtocolResults {
            refusal,
            protocol_results,
            ..
        } => (refusal, Some(protocol_results)),
        other => return other,
    };
    let mut current = refusal.as_ref();
    let mut nested_dependency = false;
    let mut clock_refusal = None;
    loop {
        match current {
            CompileRefusal::Dependency { refusal, .. } => {
                nested_dependency = true;
                current = refusal;
            }
            CompileRefusal::Emit(fsl_package::EmitRefusal::ClockSelection(selection), region) => {
                clock_refusal = Some((selection, region));
                break;
            }
            _ => break,
        }
    }
    let fsl_replay_clock = clock_refusal.and_then(|(selection, region)| {
        let dependency_locus = nested_dependency
            || region
                .as_ref()
                .is_some_and(|region| !package.is_program_source(region.source()));
        let unused_dependency_row =
            selection.cause == fsl_package::ClockSelectionCause::UnusedClockSelection;
        (dependency_locus || unused_dependency_row)
            .then(|| package.dependency_clock_pointer(&selection.clock, selection.cause))
            .flatten()
    });
    match fsl_replay_clock {
        Some(pointer) => ReplayRefusal::Recompile {
            refusal,
            pointer: Some(pointer),
        },
        None => match protocol_results {
            Some(protocol_results) => ReplayRefusal::RecompileWithProtocolResults {
                refusal,
                protocol_results,
                pointer: None,
            },
            None => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
        },
    }
}

fn refinement_internals_pointer(
    request: &ReplayRequest,
    refusal: &CompileRefusal,
) -> Option<String> {
    let (owner, refusal) = match refusal {
        CompileRefusal::Dependency { path, refusal } => (Some(path.last()?), refusal.as_ref()),
        refusal => (None, refusal),
    };
    let CompileRefusal::Check { refusals } = refusal else {
        return None;
    };
    let fsl_semantics::check::CheckCause::Refinement(refinement) = &*refusals.head().refusal.cause
    else {
        return None;
    };
    let fsl_semantics::check::RefinementCause::InternalList(defect) = &refinement.cause else {
        return None;
    };
    let prefix = match owner {
        Some(owner) => {
            // ADR-015 rule 1 has already rejected duplicate identities. The
            // compiler's actual dependency path names this unique supplied row.
            let (index, entry) = request
                .dependencies()
                .iter()
                .enumerate()
                .find(|(_, entry)| entry.identity() == owner)?;
            entry.refinement_internals()?;
            format!("/dependencies/{index}/refinement_internals")
        }
        None => {
            request.refinement_internals()?;
            "/package/lock/refinement_internals".to_owned()
        }
    };
    Some(format!("{prefix}{}", defect.pointer))
}

fn internals_value(
    rows: &[filament_contract_model::CheckedRefinementInternal],
) -> Result<serde_json::Value, ReplayRefusal> {
    serde_json::to_value(rows).map_err(|_| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "typed-refinement-internals-serialize",
        ))
    })
}

/// A dependency entry's source references in canonical owner order, else
/// the entry's [`ReplayRefusal::DependencySources`].
fn canonical_dependency_sources<'a>(
    index: usize,
    references: &'a [DefinitionSourceRef],
    definition_documents: &DefinitionDocumentOwners,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    canonical_sources(references, definition_documents, |reason| {
        ReplayRefusal::DependencySources { index, reason }
    })
}

/// Validate a non-empty list of unique, non-definition-document source
/// references and return it in canonical authority and identity order.
fn canonical_sources<'a>(
    references: &'a [DefinitionSourceRef],
    definition_documents: &DefinitionDocumentOwners,
    refuse: impl Fn(&'static str) -> ReplayRefusal,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    if references.is_empty() {
        return Err(refuse("the list is empty"));
    }
    for (second, source) in references.iter().enumerate() {
        if references[..second].iter().any(|earlier| {
            earlier.authority() == source.authority() && earlier.identity() == source.identity()
        }) {
            return Err(refuse("an owner is repeated"));
        }
        if definition_documents.contains(source) {
            return Err(refuse("a source reference names a definition document"));
        }
    }
    let mut canonical = references.iter().collect::<Vec<_>>();
    canonical.sort_by(|left, right| {
        left.authority()
            .as_bytes()
            .cmp(right.authority().as_bytes())
            .then_with(|| left.identity().as_bytes().cmp(right.identity().as_bytes()))
    });
    Ok(canonical)
}
struct DefinitionDocumentOwners {
    source_owners: BTreeSet<(String, String)>,
    package_identities: BTreeSet<String>,
}
impl DefinitionDocumentOwners {
    fn from_request(
        request: &ReplayRequest,
        packages: Option<&fsl_semantics::model::intake::ModelPackageInput>,
    ) -> Self {
        let source_owners = request
            .byte_provision()
            .documents()
            .filter_map(fsl_semantics::model::observation::document_reference)
            .map(|document| (document.authority, document.identity))
            .collect();
        let package_identities = packages
            .map(|packages| packages.keys().cloned().collect())
            .unwrap_or_default();
        Self {
            source_owners,
            package_identities,
        }
    }

    fn contains(&self, source: &DefinitionSourceRef) -> bool {
        self.source_owners
            .contains(&(source.authority().to_owned(), source.identity().to_owned()))
            || self.package_identities.contains(source.identity())
    }
}
/// The proved package's source references in canonical owner order.
fn package_sources<'a>(
    request: &'a ReplayRequest,
    definition_documents: &DefinitionDocumentOwners,
) -> Result<Vec<&'a DefinitionSourceRef>, ReplayRefusal> {
    canonical_sources(
        request.sources(),
        definition_documents,
        ReplayRefusal::PackageSources,
    )
}

/// The clock configurations a recompile compiles under: the caller's
/// explicit selections, keyed by declaration locus, or the `clocks` by clock
/// name read from the proving package (FR-640-AC-8).
#[derive(Clone, Copy)]
enum RecompileClocks<'a> {
    Explicit(&'a [fsl_package::TemporalClockSelection]),
    ByName(&'a spine::RequestClocks),
}

struct SpineUnitRun<'a> {
    units: &'a [(SourceIdentity, String, &'a [u8])],
    package: &'a LibraryName,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &'a DependencyInput,
    clocks: RecompileClocks<'a>,
    limits: SpineLimits,
    refinement_internals: Option<&'a [filament_contract_model::CheckedRefinementInternal]>,
    check_mode: filament_semantic_value::checking::CheckMode,
    function_modes:
        &'a std::collections::BTreeMap<String, filament_semantic_value::checking::CheckMode>,
    /// The `replay.input_bytes` allowance the closure's library packages are
    /// charged against as each is emitted.
    external_package_bytes: spine::ExternalPackageBytes,
}

/// A library-package charge that crossed `replay.input_bytes` is the
/// request's [`BoundExceeded`] refusal, not a recompile refusal.
fn external_package_bound(refusal: ReplayRefusal) -> ReplayRefusal {
    let ReplayRefusal::Recompile {
        refusal: compile, ..
    } = &refusal
    else {
        return refusal;
    };
    match replay_input_limit(compile) {
        Some(limit) => ReplayRequestRefusal::BoundExceeded(BoundExceeded {
            bound: limit.configured_bound(),
            actual: limit.actual(),
        })
        .into(),
        None => refusal,
    }
}

/// The `replay.input_bytes` limit `refusal` reports, seen through a library
/// path that wraps it.
fn replay_input_limit(
    refusal: &CompileRefusal,
) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
    let mut refusal = refusal;
    while let CompileRefusal::Dependency { refusal: inner, .. } = refusal {
        refusal = inner.as_ref();
    }
    match refusal {
        CompileRefusal::Limit(limit) if limit.setting() == Setting::ReplayInputBytes => Some(limit),
        _ => None,
    }
}

fn run_spine_units<C: ParseCallCounter>(
    input: SpineUnitRun<'_>,
    parse_calls: &mut C,
) -> Result<(Recompiled, filament_contract_model::CheckedPackageEvidence), ReplayRefusal> {
    let SpineUnitRun {
        units,
        package,
        packages,
        dependencies,
        clocks,
        limits,
        refinement_internals,
        check_mode,
        function_modes,
        external_package_bytes,
    } = input;
    #[cfg(test)]
    SPINE_RUNS.with(|runs| runs.set(runs.get() + 1));
    let cancel = Cancel::new();
    let refusal = |failure: spine::FrontEndFailure| match failure {
        fsl_foundation::diagnostic::StageFailure::RefusedWithPayload(refusal, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: *refusal,
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        fsl_foundation::diagnostic::StageFailure::LimitWithPayload(limit, protocol_results)
            if !protocol_results.protocol_results.is_empty() =>
        {
            ReplayRefusal::RecompileWithProtocolResults {
                refusal: Box::new(CompileRefusal::Limit(limit)),
                protocol_results: protocol_results.protocol_results,
                pointer: None,
            }
        }
        failure => match spine::refusal_or_fault(failure) {
            Ok(refusal) => ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            },
            Err(fault) => ReplayRefusal::Fault(fault),
        },
    };
    let requests = units
        .iter()
        .map(|(identity, path, bytes)| ParseRequest {
            source: identity,
            path,
            bytes,
        })
        .collect::<Vec<_>>();
    spine::preflight_unit_list(&requests, dependencies).map_err(|refusal| {
        ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        }
    })?;
    let parsed = requests
        .iter()
        .map(|request| {
            parse_calls.record_source_parse();
            spine::parse_for_continuation(request, limits.source, &cancel)
                .map(|parsed| parsed.into_value())
                .map_err(&refusal)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let admitted = spine::admit_parsed_unit_list(parsed, dependencies).map_err(|refusal| {
        ReplayRefusal::Recompile {
            refusal,
            pointer: None,
        }
    })?;
    let models = spine::select_units(&admitted, &packages, limits.model, limits.source, &cancel)
        .map_err(&refusal)?
        .into_value();
    let check_selections: Vec<_> = match clocks {
        RecompileClocks::Explicit(selections) => selections.to_vec(),
        RecompileClocks::ByName(clocks) => admitted
            .units()
            .iter()
            .flat_map(|unit| clocks.check_selections(unit))
            .collect(),
    };
    let checked = spine::check_units_with_options(
        &admitted,
        package.as_str().to_owned(),
        &models,
        dependencies,
        spine::UnitCheckOptions {
            integer_division: None,
            temporal_selections: &check_selections,
            clocks: match clocks {
                RecompileClocks::Explicit(_) => None,
                RecompileClocks::ByName(clocks) => Some(clocks),
            },
            continue_protocol_refusals: true,
            refinement_internals: refinement_internals
                .map(internals_value)
                .transpose()?
                .as_ref(),
            check_mode: Some(check_mode),
            function_modes: Some(function_modes),
            extension_catalog: None,
            external_package_bytes: Some(external_package_bytes),
        },
        limits,
        &cancel,
    )
    .map_err(&refusal)
    .map_err(external_package_bound)?
    .into_value();
    let checked = checked.into_iter().next().ok_or_else(|| {
        ReplayRefusal::Fault(InternalFault::new(
            "replay",
            "non-empty-package-has-checked-unit",
        ))
    })?;
    let package_selections = match clocks {
        RecompileClocks::Explicit(selections) => selections.to_vec(),
        RecompileClocks::ByName(clocks) => {
            let units: Vec<_> = admitted.units().iter().collect();
            clocks
                .package_selections(&checked, &units)
                .map_err(|refusal| ReplayRefusal::Recompile {
                    refusal,
                    pointer: None,
                })?
        }
    };
    let emitted = spine::package_with_temporal_selections(
        &checked,
        &package_selections,
        limits.package,
        &cancel,
    )
    .map_err(&refusal)?
    .into_value();
    let evidence = spine::admission_evidence(
        &models,
        &checked,
        &emitted,
        limits.imports,
        limits.package.emit(),
    )
    .map_err(ReplayRefusal::PackageEvidence)?;
    Ok((
        Recompiled {
            checked,
            emitted,
            package: package.clone(),
            packages: packages.clone(),
            model_limits: limits.model,
        },
        evidence,
    ))
}

/// A source reference's two FR-001 labels.
fn labels(reference: &DefinitionSourceRef) -> SourceIdentity {
    SourceIdentity::new(reference.authority(), reference.identity())
}

/// What a replay claims of the function it selects.
#[derive(Clone, Copy)]
enum Claim {
    /// A Boolean predicate is false at the bindings ([`replay`]).
    Predicate,
    /// An application of the function's body is undefined at the bindings
    /// ([`replay`]); the function may declare any result type.
    Application,
    /// The generated code's outcome equals FSL's `f(b)`
    /// ([`replay_value_parity`]).
    ValueParity,
}

/// The claim a `function` request's `occurrence_key` selects (FR-098 "The
/// claim a function request decides").
enum FunctionClaim {
    /// The function's `declaration` occurrence: the function returns `true`.
    Predicate,
    /// A `value-validity` record the function owns: the application at the
    /// record's occurrence is defined and within the record's result bound.
    Application(ApplicationClaim),
}

/// An application claim: where its application is evaluated and which of
/// the function's parameters its extent reads.
struct ApplicationClaim {
    /// The record's claim site, the `Location` `check` paired with its key.
    site: Location,
    /// The extent roots that are parameter nodes of the function.
    roots: BTreeSet<NodeKey>,
}

impl FunctionClaim {
    /// The claim as `select` reads it.
    fn kind(&self) -> Claim {
        match self {
            Self::Predicate => Claim::Predicate,
            Self::Application(_) => Claim::Application,
        }
    }

    /// The extent roots an application claim's replay source must bind; an
    /// owner parameter outside them may be left unbound (FR-098 "unread
    /// parameters"). `None` for a predicate claim, which binds every
    /// parameter.
    fn unread_roots(&self) -> Option<&BTreeSet<NodeKey>> {
        match self {
            Self::Predicate => None,
            Self::Application(application) => Some(&application.roots),
        }
    }
}

/// Resolve the claim `target`'s occurrence key selects for the function
/// `name`, after the function resolves and before the argument join: the
/// predicate claim at the function's `declaration` occurrence, else the
/// application claim of a `value-validity` record the function owns, else
/// [`ReplayRefusal::ClaimOccurrence`].
fn function_claim(
    declaring: Declaring<'_>,
    name: &QualifiedName,
    target: &ReplayTarget,
) -> Result<FunctionClaim, ReplayRefusal> {
    let (segment, callable) = lookup(declaring, name)?;
    let fault = |invariant| ReplayRefusal::Fault(InternalFault::new("replay", invariant));
    let key = target
        .occurrence_key()
        .ok_or_else(|| fault("function-request-carries-an-occurrence-key"))?;
    if *key == declaration_occurrence(callable.identity.clone()) {
        return Ok(FunctionClaim::Predicate);
    }
    let graph = declaring.package.graph();
    let refused = || ReplayRefusal::ClaimOccurrence {
        key: key.clone(),
        function: name.clone(),
    };
    let record = graph
        .requirements()
        .get(key)
        .filter(|record| {
            record.requirements().kind() == Capability::ValueValidity
                && record.owner() == Some(segment.as_str())
        })
        .ok_or_else(refused)?;
    let semantic = graph.semantic_graph();
    let node = semantic
        .node(key.node().clone())
        .map(|node| node.key().clone())
        .ok_or_else(refused)?;
    let site = graph
        .occurrence(node, key.origin())
        .cloned()
        .ok_or_else(|| fault("requirement-record-has-a-claim-site"))?;
    let roots = record
        .extent_roots()
        .iter()
        .map(|root| {
            semantic
                .node(root.clone())
                .map(|node| node.key().clone())
                .ok_or_else(|| fault("extent-root-is-a-node"))
        })
        .collect::<Result<_, _>>()?;
    Ok(FunctionClaim::Application(ApplicationClaim { site, roots }))
}

/// A function node's one `declaration` occurrence (ADR-013 O-07): the node,
/// role `declaration`, ordinal 0. The one constructor `call_site`, the
/// predicate claim and the value-parity claim share.
pub(crate) fn declaration_occurrence(function: NodeKey) -> OccurrenceKey {
    OccurrenceKey::new(function, Origin::new(Role::new("declaration"), 0))
}

/// The selected function: its S6a name, and its parameter nodes and
/// declared types in declared order.
struct Selected {
    name: fsl_eval::value::QualifiedName,
    /// The function's node.
    identity: NodeKey,
    parameters: Vec<NodeKey>,
    /// The parameter names corresponding to `parameters`, in declaration
    /// order, for FR-207 invocation-rooted value paths.
    parameter_names: Vec<String>,
    types: Vec<ValueType>,
}

/// `callable`'s own parameter node keys, checked against its own declared
/// signature: the node lookup [`select`] and [`crate::call_site::call_site`]
/// each need to turn a `CallableFunction` into the parameter node ids a
/// `CanonicalAssignment` or a witness transcript names (ADR-013 O-25, C-11).
/// Shared so the two entries cannot silently drift apart (SR-780 FND-002).
pub(crate) fn callable_parameter_keys(
    package: &CheckedPackage,
    callable: &fsl_semantics::check::CallableFunction<'_>,
) -> Result<Vec<NodeKey>, InternalFault> {
    let parameters = package
        .graph()
        .semantic_graph()
        .node(callable.identity.clone())
        .and_then(|node| node.function_parameters())
        .ok_or_else(|| InternalFault::new("replay", "callable-identity-is-a-function-node"))?;
    if parameters.len() != callable.parameters.len() {
        return Err(InternalFault::new(
            "replay",
            "function-node-parameters-match-signature",
        ));
    }
    Ok(parameters)
}

/// FR-484: the preimage of the value-parity claim about the function node
/// `function` with the parameter nodes `parameters`, read from the checked
/// package alone: each argument names the parameter node and its declared
/// type node (`semantic_type`). The one builder `call_site` mints from and
/// `replay_value_parity` recomputes from, so the two cannot disagree.
pub(crate) fn value_parity_preimage(
    package: &CheckedPackage,
    function: NodeKey,
    parameters: &[NodeKey],
) -> Result<ValueParityPreimage, InternalFault> {
    let graph = package.graph().semantic_graph();
    let arguments = parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| {
            let semantic_type = graph
                .node(parameter.clone())
                .and_then(|node| node.semantic_type())
                .ok_or_else(|| {
                    InternalFault::new("replay", "parameter-node-has-a-semantic-type")
                })?;
            Ok(ValueParityArgument {
                parameter: parameter.clone(),
                position,
                semantic_type: semantic_type.clone(),
            })
        })
        .collect::<Result<Vec<_>, InternalFault>>()?;
    Ok(ValueParityPreimage {
        node: function.clone(),
        arguments,
    })
}

/// The function `name` selects in the recompiled package, by name lookup in
/// its declarations (OQ-5): its one segment and its callable. A name that
/// resolves to none refuses [`ReplayRefusal::UnknownFunction`].
/// FSpec FR-323 resolution, first step: the request's `function` replay
/// target, or the `unknown-member` refusal of `entry` for any other target
/// (FR-098, FR-357, FR-358), made after the request decodes and before it
/// recompiles.
pub(crate) fn function_target(
    request: &ReplayRequest,
    entry: ReplayEntry,
) -> Result<&QualifiedName, ReplayRefusal> {
    let (name, owner) = declared_function_target(request, entry)?;
    match (owner, request.replay_target()) {
        (Some(_), Some(target)) => Err(ReplayRefusal::ImportedFunctionTarget {
            target: Box::new(target.clone()),
            entry,
        }),
        (Some(_), None) | (None, _) => Ok(name),
    }
}

/// The `function` target's name and its declaring owner, if it names one.
pub(crate) fn declared_function_target(
    request: &ReplayRequest,
    entry: ReplayEntry,
) -> Result<(&QualifiedName, Option<&LibraryName>), ReplayRefusal> {
    let target = request
        .replay_target()
        .ok_or(ReplayRefusal::WrongModelGraphEntry)?;
    target
        .as_function()
        .map(|name| (name, target.function_owner()))
        .ok_or_else(|| wrong_target(target, entry, TargetMember::Function))
}

/// `entry` reads `member`, but the request's target is `target`.
pub(crate) fn wrong_target(
    target: &ReplayTarget,
    entry: ReplayEntry,
    member: TargetMember,
) -> ReplayRefusal {
    ReplayRefusal::WrongReplayTarget {
        target: Box::new(target.clone()),
        entry,
        member,
    }
}

/// FR-116, FR-122 check 2: the envelope's replay target is the request's.
pub(crate) fn check_envelope_target(
    request: &ReplayRequest,
    envelope: &ReplayTarget,
) -> Result<(), ReplayRefusal> {
    let Some(target) = request.replay_target() else {
        return Err(ReplayRefusal::WrongModelGraphEntry);
    };
    if target == envelope {
        return Ok(());
    }
    Err(ReplayRefusal::TargetMismatch {
        request: Box::new(target.clone()),
        envelope: Box::new(envelope.clone()),
    })
}

pub(crate) fn lookup<'a>(
    declaring: Declaring<'a>,
    name: &'a QualifiedName,
) -> Result<(&'a Identifier, fsl_semantics::check::CallableFunction<'a>), ReplayRefusal> {
    let unknown = || ReplayRefusal::UnknownFunction {
        selection: name.clone(),
        package: declaring.library.clone(),
    };
    let [segment] = name.segments() else {
        return Err(unknown());
    };
    let callable = declaring
        .package
        .graph()
        .callable(segment.as_str())
        .ok_or_else(unknown)?;
    // A function of another package is callable only through an import, which
    // ADR-015 D-5 allows when its signature is package-independent.
    if declaring.imported && !callable.is_importable() {
        return Err(ReplayRefusal::NotImportable {
            selection: name.clone(),
            package: declaring.library.clone(),
        });
    }
    Ok((segment, callable))
}

/// OQ-5: resolve `name` by name lookup in the recompiled package's
/// declarations -- the one name lookup after the check stage (R-06).
/// Complete-V1 declares no qualified names, so only a one-segment name
/// can resolve. A predicate replay of a function whose declared result is
/// not `Boolean` states no property, and a value-parity replay of one whose
/// result is `Boolean` is a predicate's; each refuses here, before any call
/// or charge.
fn select(
    declaring: Declaring<'_>,
    name: &QualifiedName,
    claim: Claim,
) -> Result<Selected, ReplayRefusal> {
    let package = declaring.package;
    let (segment, callable) = lookup(declaring, name)?;
    match (claim, *callable.result == ValueType::Boolean) {
        (Claim::Predicate, true) | (Claim::ValueParity, false) | (Claim::Application, _) => {}
        (Claim::Predicate, false) => {
            return Err(ReplayRefusal::NotAPredicate {
                selection: name.clone(),
                package: declaring.library.clone(),
            });
        }
        (Claim::ValueParity, true) => {
            return Err(ReplayRefusal::NotAValueFunction {
                selection: name.clone(),
                package: declaring.library.clone(),
            });
        }
    }
    let types: Vec<ValueType> = callable
        .parameters
        .iter()
        .map(|(_, value_type)| value_type.clone())
        .collect();
    let parameter_names = callable
        .parameters
        .iter()
        .map(|(name, _)| name.clone())
        .collect();
    let parameters = callable_parameter_keys(package, &callable).map_err(ReplayRefusal::Fault)?;
    let name = fsl_eval::value::QualifiedName::unqualified(segment.as_str()).map_err(|_| {
        ReplayRefusal::UnknownFunction {
            selection: name.clone(),
            package: declaring.library.clone(),
        }
    })?;
    Ok(Selected {
        name,
        identity: callable.identity,
        parameters,
        parameter_names,
        types,
    })
}

/// The parameter roots the executor evaluated, identified only by the exact
/// product request invocation selected by the caller (FSpec FR-207-AC-13).
#[implements("FSpec-FR-207-AC-13")]
fn function_parameter_paths(
    request: &ReplayRequest,
    parameter_names: &[String],
) -> Vec<RuntimeValuePath> {
    let Some(invocation) = request.invocation() else {
        return Vec::new();
    };
    let Some(observation) = request.observation() else {
        return Vec::new();
    };
    parameter_names
        .iter()
        .map(|parameter| RuntimeValuePath {
            observation: filament_semantic_value::value_path::ObservationIdentity {
                authority: observation.authority.clone(),
                identity: observation.identity.clone(),
            },
            subject: ValuePathSubject::Invocation {
                invocation: InvocationIdentity::Document(invocation.clone()),
                binding: InvocationBinding::Parameter(parameter.clone()),
            },
            steps: Vec::new(),
        })
        .collect()
}

/// The call's arguments in declared parameter order (ADR-013 O-25, C-11):
/// an `Input` source's assignments joined by parameter node id, or a
/// `Witness` source's transcript decoded against one binding per
/// parameter, each naming the parameter's node id and declared type.
fn arguments(
    call: &Selected,
    source: &ReplaySource,
    obligation: ObligationIdentity,
    roots: Option<&BTreeSet<NodeKey>>,
) -> Result<Vec<WitnessValue>, ReplayRefusal> {
    arguments_for_parameters(&call.parameters, &call.types, source, obligation, roots)
}

/// Join a replay source to an admitted function signature. Both source-recompiled
/// and strict checked-package routes use the same node-key ordering and witness
/// decoding rules; the caller supplies the signature projected by its package
/// admission path.
#[implements("FSpec-FR-323-AC-51")]
fn arguments_for_parameters(
    parameters: &[NodeKey],
    types: &[ValueType],
    source: &ReplaySource,
    obligation: ObligationIdentity,
    roots: Option<&BTreeSet<NodeKey>>,
) -> Result<Vec<WitnessValue>, ReplayRefusal> {
    // FR-098 "Application claim: unread parameters": a parameter outside the
    // claim's extent roots, of type `Boolean` or an integer type, may be left
    // unbound and takes its nearest-to-zero value.
    let filled = |position: usize| -> Option<WitnessValue> {
        let unread = roots.is_some_and(|roots| {
            parameters
                .get(position)
                .is_some_and(|parameter| !roots.contains(parameter))
        });
        if !unread {
            return None;
        }
        match types.get(position)? {
            ValueType::Boolean => Some(WitnessValue::Boolean(false)),
            ValueType::Integer => Some(WitnessValue::Integer(0)),
            ValueType::Int(interval) => {
                let nearest = if interval.contains(&filament_exact::Integer::zero()) {
                    filament_exact::Integer::zero()
                } else if interval.lower() > &filament_exact::Integer::zero() {
                    interval.lower().clone()
                } else {
                    interval.upper().clone()
                };
                // A bound beyond `i128` has no `WitnessValue`; the parameter then stays unbound.
                Some(WitnessValue::Integer(nearest.to_string().parse().ok()?))
            }
            _ => None,
        }
    };
    let values = match source {
        ReplaySource::Input(assignments) => {
            let mut values: Vec<Option<WitnessValue>> = std::iter::repeat_with(|| None)
                .take(parameters.len())
                .collect();
            for assignment in assignments {
                let position = parameters
                    .iter()
                    .position(|parameter| *parameter == assignment.parameter)
                    .ok_or_else(|| ReplayRefusal::UnknownParameter(assignment.parameter.clone()))?;
                let slot = values
                    .get_mut(position)
                    .ok_or_else(|| ReplayRefusal::UnknownParameter(assignment.parameter.clone()))?;
                if slot.replace(assignment.value.clone()).is_some() {
                    return Err(ReplayRefusal::DuplicateArgument(
                        assignment.parameter.clone(),
                    ));
                }
            }
            values
                .into_iter()
                .zip(parameters)
                .enumerate()
                .map(|(position, (value, parameter))| {
                    value
                        .or_else(|| filled(position))
                        .ok_or_else(|| ReplayRefusal::UnboundParameter(parameter.clone()))
                })
                .collect::<Result<Vec<_>, _>>()?
        }
        ReplaySource::ClaimFree => {
            if let Some(parameter) = parameters.first() {
                return Err(ReplayRefusal::UnboundParameter(parameter.clone()));
            }
            Vec::new()
        }
        ReplaySource::Witness(witness) => {
            let bindings = parameters
                .iter()
                .zip(types)
                .enumerate()
                .map(|(position, (parameter, value_type))| {
                    Ok(WitnessBinding {
                        parameter: parameter.clone(),
                        value_type: witness_type(position, value_type)?,
                    })
                })
                .collect::<Result<Vec<_>, ReplayRefusal>>()?;
            let decoded = witness
                .decode_optional(&bindings, |binding| {
                    parameters
                        .iter()
                        .position(|parameter| parameter == &binding.parameter)
                        .is_some_and(|position| filled(position).is_some())
                })
                .map_err(|refusal| ReplayRefusal::Witness {
                    obligation,
                    refusal,
                })?;
            decoded
                .into_iter()
                .enumerate()
                .map(|(position, value)| {
                    value.or_else(|| filled(position)).ok_or_else(|| {
                        ReplayRefusal::Fault(InternalFault::new(
                            "replay",
                            "optional-witness-binding-is-filled",
                        ))
                    })
                })
                .collect::<Result<Vec<_>, _>>()?
        }
        ReplaySource::ObservedTemporal(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "observed-temporal-source-dispatched-by-replay-facade",
            )));
        }
        ReplaySource::ModelGraph(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "state-graph-source-dispatched-by-replay-facade",
            )));
        }
        ReplaySource::ProtocolAnalysis(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "protocol-analysis-source-dispatched-by-protocol-replay",
            )));
        }
        ReplaySource::ModelTrace => return Err(ReplayRefusal::WrongModelGraphEntry),
        ReplaySource::Hybrid(_) => {
            return Err(ReplayRefusal::Fault(InternalFault::new(
                "replay",
                "hybrid-source-dispatched-by-replay-facade",
            )));
        }
    };
    Ok(values)
}

/// The witness type a parameter of `value_type` is read as: `Boolean` for
/// `Boolean`, `I128` for an integer type, and `Canonical` (a witness value
/// text) for every other value type, the native `UUID` and `Timestamp`
/// included. A `Population<T>` and a `Map` are not values, and a
/// `BoundedQuantity` and `CarriedQuantity` have no native binding
/// (`argument_value` refuses them too), so none has a witness form and each
/// refuses `WrongValueKind` before the call.
fn witness_type(
    parameter: usize,
    value_type: &ValueType,
) -> Result<WitnessValueType, ReplayRefusal> {
    match value_type {
        ValueType::Boolean => Ok(WitnessValueType::Boolean),
        ValueType::Integer | ValueType::Int(_) => Ok(WitnessValueType::I128),
        ValueType::Rational(_)
        | ValueType::Decimal(_)
        | ValueType::Float(_)
        | ValueType::Quantity(_)
        | ValueType::String
        | ValueType::Text(_)
        | ValueType::Enum(_)
        | ValueType::Option(_)
        | ValueType::Composite(_)
        | ValueType::Collection(_)
        | ValueType::Reference(_)
        | ValueType::Bytes
        | ValueType::JsonObject
        | ValueType::Uuid
        | ValueType::Timestamp => Ok(WitnessValueType::Canonical),
        ValueType::Map(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::ClockReference
        | ValueType::Population(_) => Err(ReplayRefusal::Input(InputRefusal::WrongValueKind {
            parameter,
        })),
    }
}

/// The replay's charges: what `meter` consumed of each counter.
pub(crate) fn consumed(meter: &Meter) -> ScalarLimits {
    charges(
        LimitKind::ALL
            .iter()
            .map(|kind| (*kind, meter.consumed(*kind))),
    )
}

/// Per-counter consumed totals as a replay result's charges: one
/// [`ScalarLimits`] member per [`LimitKind`], zero where none is given.
fn charges(consumed: impl IntoIterator<Item = (LimitKind, u64)>) -> ScalarLimits {
    let mut charges = ScalarLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 0,
        work_units: 0,
        result_units: 0,
        projection_bytes: 0,
    };
    for (kind, amount) in consumed {
        let counter = match kind {
            LimitKind::IntegerBits => &mut charges.integer_bits,
            LimitKind::DecimalDigits => &mut charges.decimal_digits,
            LimitKind::ScaleExpansion => &mut charges.scale_expansion,
            LimitKind::TextInputBytes => &mut charges.text_input_bytes,
            LimitKind::TextScalars => &mut charges.text_scalars,
            LimitKind::NormalizedScalars => &mut charges.normalized_scalars,
            LimitKind::UnitEdges => &mut charges.unit_edges,
            LimitKind::ValueOccurrences => &mut charges.value_occurrences,
            LimitKind::WorkUnits => &mut charges.work_units,
            LimitKind::ResultUnits => &mut charges.result_units,
            LimitKind::ProjectionBytes => &mut charges.projection_bytes,
            // Evaluation-session high-water state is not an FR-255 scalar
            // accounting counter and has no replay charge field.
            LimitKind::LiveOccurrences => continue,
        };
        *counter = amount;
    }
    charges
}

/// FR-098-AC-34: [`verify_recorded_modes`] over the recompile's function nodes,
/// read from its typed nodes (not its bytes) with each id spelled as the
/// emitted bytes spell it, the form `function_records` reads from the
/// proving package.
#[implements("FR-098-AC-34")]
fn check_recorded_modes(
    recorded: &[crate::request::FunctionRecord],
    recompiled: &fsl_package::Emission,
) -> Result<(), ReplayRefusal> {
    let recompiled_modes = recompiled
        .function_check_modes()
        .iter()
        .map(|(id, mode)| {
            (
                filament_canonical::to_vec(id, filament_canonical::Limits::new(u64::MAX))
                    .unwrap_or_default(),
                mode.map(str::to_owned),
            )
        })
        .collect();
    verify_recorded_modes(recorded, &recompiled_modes)
}

/// FR-098-AC-34: every function the proving package records is rechecked
/// under exactly the mode it records; a function whose recompile records
/// another mode, or none, is refused at its node. `recompiled_modes` is the
/// recompile's recorded mode by canonical node id.
#[implements("FR-098-AC-34")]
fn verify_recorded_modes(
    recorded: &[crate::request::FunctionRecord],
    recompiled_modes: &std::collections::BTreeMap<Vec<u8>, Option<String>>,
) -> Result<(), ReplayRefusal> {
    for record in recorded {
        if recompiled_modes.get(&record.node_id) != Some(&record.mode) {
            return Err(ReplayRefusal::Request(
                crate::ReplayRequestRefusal::PackageMember {
                    pointer: format!(
                        "/package/semantic_graph/nodes/{}/check_mode",
                        record.position
                    ),
                    cause: crate::PackageMemberCause::CheckModeMismatch,
                },
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod tests;

#[cfg(test)]
mod carried_quantity_tests {
    use super::{witness_type, InputRefusal, ReplayRefusal};
    use ix_trace_rs::trace;

    fn carried() -> filament_exact::ValueType {
        let unit = filament_exact::UnitId::declared(
            filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("unit".into())],
                5,
            )
            .expect("a key"),
        );
        let domain = filament_exact::IntegerInterval::spanning(
            filament_exact::Integer::from(-2_i64),
            filament_exact::Integer::from(2_i64),
        );
        filament_exact::ValueType::CarriedQuantity(std::sync::Arc::new(
            filament_exact::CarriedQuantityType::new(
                unit,
                filament_exact::QuantityCarrier::Integer {
                    domain,
                    rounding: filament_exact::RoundingMode::Exact,
                },
            ),
        ))
    }

    /// FR-497: a carried quantity has no native binding, so no witness form;
    /// it refuses `WrongValueKind` before the call.
    #[trace("FR-497-AC-2")]
    #[test]
    fn a_carried_quantity_parameter_has_no_witness_form() {
        assert!(matches!(
            witness_type(3, &carried()),
            Err(ReplayRefusal::Input(InputRefusal::WrongValueKind {
                parameter: 3
            }))
        ));
    }
}

#[cfg(test)]
mod external_package_bound_tests {
    use super::{external_package_bound, CompileRefusal, ReplayRefusal, ReplayRequestRefusal};
    use crate::bounds::BoundExceeded;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use fsl_semantics::library::LibraryName;

    fn crossing() -> LimitExceeded {
        LimitExceeded::new(Setting::ReplayInputBytes, 10, 25)
    }

    fn expected() -> BoundExceeded {
        BoundExceeded {
            bound: 10,
            actual: 25,
        }
    }

    /// QSL-2849, FR-255-AC-1: the library-package charge that crosses
    /// `replay.input_bytes` surfaces as the request's `BoundExceeded`, with the
    /// same message, whether or not a library path wraps it.
    #[test]
    fn a_library_package_charge_surfaces_as_the_request_bound_refusal() {
        let direct = ReplayRefusal::Recompile {
            refusal: Box::new(CompileRefusal::Limit(crossing())),
            pointer: None,
        };
        let nested = ReplayRefusal::Recompile {
            refusal: Box::new(CompileRefusal::Dependency {
                path: vec![LibraryName::new("test/z").expect("a library name")],
                refusal: crate::spine::NestedRefusal::new(CompileRefusal::Limit(crossing())),
            }),
            pointer: None,
        };
        for refusal in [direct, nested] {
            let mapped = external_package_bound(refusal);
            assert_eq!(
                mapped.to_string(),
                ReplayRequestRefusal::BoundExceeded(expected()).to_string()
            );
            assert!(matches!(
                mapped,
                ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(found))
                    if found == expected()
            ));
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::witness_type;
    use filament_exact::ValueType;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference has no witness form; the call
    /// refuses `WrongValueKind` before it runs.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_parameter_has_no_witness_form() {
        assert!(witness_type(0, &ValueType::ClockReference).is_err());
    }
}

#[cfg(test)]
mod deep_dependency_tests {
    use super::replay_input_limit;
    use crate::spine::CompileRefusal;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: `replay_input_limit` sees through a 100,000-deep
    /// dependency chain on a 512 KiB stack, and dropping the chain is
    /// iterative too (FR-356-AC-8).
    #[trace("FR-356-AC-5", "FR-356-AC-8")]
    #[test]
    fn replay_input_limit_walks_a_deep_dependency_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut refusal =
                    CompileRefusal::Limit(LimitExceeded::new(Setting::ReplayInputBytes, 1, 2));
                for _ in 0..100_000 {
                    refusal = CompileRefusal::Dependency {
                        path: Vec::new(),
                        refusal: crate::spine::NestedRefusal::new(refusal),
                    };
                }
                assert!(replay_input_limit(&refusal).is_some());
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}
