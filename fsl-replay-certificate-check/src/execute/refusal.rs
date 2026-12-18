// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`ReplayRefusal`] and its source-free internal fault.

use filament_exact::{CancelCause, NodeKey};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::EnvironmentFailure;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::{SuppliedStop, UnsupportedHelperStop};
use filament_semantic_value::temporal::StateClauseKind;
use fsl_eval::temporal::TemporalRefusal;
use fsl_eval::value::input_refusal_code;
use fsl_package_base::ObligationIdentity;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::observation::{AdmissionFailure, ObservationForm};
use ix_trace_rs::implements;

use crate::hybrid_replay::TraceRefusal;
use crate::identity::ProfileSelection;
use crate::limits::spine_limits::LimitAboveReader;
use crate::request::ReplayRequestRefusal;
use crate::shared_wire::LocatedReason;
use crate::spine::{self, CompileRefusal, DependencyInputRefusal};
use crate::target::{ReplayEntry, ReplayTarget, TargetMember};
use crate::witness::{DecodeRefusal, FrameOperation};
use fsl_foundation::QualifiedName;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};

/// Internal operations on [`ReplayTarget`] used by higher replay layers.
trait ReplayTargetExt: Sized {
    /// The target member's pointer, or the replay root when this is an
    /// internal model-subject selector.
    fn member_pointer(&self) -> &'static str;
}

#[cfg(feature = "test-support")]
/// Read the same member pointer used by the refusal catalog in facade fixtures.
pub fn target_member_pointer(target: &ReplayTarget) -> &'static str {
    target.member_pointer()
}

impl ReplayTargetExt for ReplayTarget {
    fn member_pointer(&self) -> &'static str {
        self.member()
            .map(TargetMember::pointer)
            .unwrap_or("/replay")
    }
}

mod admission;
mod catalog;

/// Physical allocation details for replay settlement, outside the facade API.
#[doc(hidden)]
pub trait ReplayAllocation {
    /// Preserve the requested bytes separately from output-owner denials.
    fn native_allocation_requested(&self) -> Option<usize>;
}
pub mod causes;
pub(crate) use causes::{
    ClauseIdentityMismatch, DependencySelectionsCause, FrameIdentityMismatch,
    MalformedOperationReason, ObjectEnvironmentFailure, PackageReadRefusal, ParityBoundRefusal,
    ScalarIdentityMismatch,
};

/// Why `replay` settled no verdict. Each variant is one ADR-013 O-26
/// refusal, with its typed cause; none carries a partial result.
#[derive(Debug, thiserror::Error)]
pub enum ReplayRefusal {
    /// Original native protocol key admission, including the cumulative ledger.
    #[error("native protocol key refused: {0}")]
    NativeProtocolKey(
        Box<fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal>,
    ),
    /// Original checked-package clause admission refusal and native ledger denial.
    #[error("native checked clause refused: {0}")]
    NativeClause(Box<fsl_eval::simulation::model::PendingClauseForm>),
    /// Original package-input refusal while preparing a selected clause's key.
    #[error("native checked clause key refused: {0}")]
    NativeClausePreparation(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// Original native mapping failure of an Initial query, including its
    /// row, object and evaluation allocation location.
    #[error("native Initial mapping stopped")]
    InitialMapping(Box<fsl_replay_base::proof_result::refinement_values::MappingUndetermined>),
    /// Original native expansion refusal, before any replay observation exists.
    #[error("native replay expansion stopped: {cause}", cause = .0.cause)]
    NativeExpansion(fsl_eval::simulation::ExpansionStop),
    /// The original source-package provision failure, before replay admission.
    #[error("source replay provision refused: {0}")]
    Provision(Box<fsl_package_read::ImportViewRefusal>),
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
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// Exact consuming-use projection failed before publishing a completed verdict.
    #[error("consuming-use source projection refused: {failure}")]
    ConsumingUse {
        /// The original typed projection failure.
        failure: Box<fsl_package_read::occurrence_source::UseSourceRefusal>,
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
    /// The original canonical reader failure while retaining package transport.
    #[error("the package transport cannot be read: {0}")]
    PackageWireRead(#[source] filament_canonical::ReadError),
    /// The catalog-bound package reader refused the package, a lock
    /// selection or a dependency cycle among them, and its typed cause and
    /// pointer must survive replay's package route.
    #[error(
        "catalog-bound package admission refused: {cause} at {pointer}",
        cause = .0.catalog_cause(),
        pointer = .0.pointer.as_deref().unwrap_or("/package")
    )]
    CatalogPackage(fsl_package_read::internal::package_admission::PackageAdmissionRefusal),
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
    /// `ReplayResult::pre_call_limit`). No evaluation ran.
    #[error("supplied-value {phase} stopped before the call: {cause:?}", phase = .0.context.phase.as_str(), cause = .0.cause)]
    Supplied(Box<SuppliedStop>),
    /// FR-277: the supplied-value walk reached a helper family FSV has not
    /// qualified, before that helper ran. Distinct from invalid input, a
    /// limit, a cancellation, storage and capacity.
    #[error("supplied-value {phase} reached the unqualified {family:?} helper", phase = .0.context.phase.as_str(), family = .0.family)]
    UnsupportedHelper(Box<UnsupportedHelperStop>),
    /// The caller's [`Cancel`](filament_exact::Cancel) stopped the evaluation (ADR-029 LC-3): no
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
    /// claim is a predicate's, replayed by `replay`, not a value-parity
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
    #[error("invalid_runtime_input/unknown-member at {}: the request's target is {target}, but `{entry}` reads `{member}`", .target.member_pointer())]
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
    RefinementSubject(Box<fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal>),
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
    #[error("invalid_runtime_input/invalid-value at {0}")]
    ObservedTemporalInput(LocatedReason),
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
    ModelTrace(Box<crate::trace_refusal::ModelTraceRefusal>),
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
    /// A checked evaluator call failed after dispatch; preserve the catalog
    /// code and cause through replay settlement.
    #[error("runtime invariant: {0:?}")]
    RuntimeInvariant(filament_semantic_value::catalog::CatalogCode),
}

// The envelopes carry a refusal's code and limit, not `ReplayRefusal`, so
// the conversions live with the refusal (ADR-039 criterion 2).

/// The cause of a refused replay: `replay_refused` with the refusal's code,
/// naming the cause and the setting when the run's `replay.input_bytes` bound
/// refused it (FR-940-AC-22).
impl From<&ReplayRefusal> for InconclusiveCause {
    #[implements("FR-1051-AC-43")]
    #[implements("FR-940-AC-22")]
    #[implements("FR-255-AC-1")]
    fn from(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::PackageWireRead(filament_canonical::ReadError::Limit(native))
                if native.kind == filament_canonical::LimitKind::InputBytes =>
            {
                Self::ReplayRefusedAtBound {
                    code: refusal.code(),
                    cause: "input-bytes-exceeded",
                    setting: "replay.input_bytes",
                    exceeded: fsl_replay_base::bounds::BoundExceeded {
                        bound: native.bound,
                        actual: u128::from(native.required),
                    },
                }
            }
            ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(exceeded)) => {
                Self::ReplayRefusedAtBound {
                    code: refusal.code(),
                    cause: "input-bytes-exceeded",
                    setting: "replay.input_bytes",
                    exceeded: *exceeded,
                }
            }
            ReplayRefusal::Package(admission)
            | ReplayRefusal::PackageWithIdentity {
                refusal: admission, ..
            } => match admission.limit() {
                Some(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit),
                },
                None => Self::ReplayRefused(refusal.code()),
            },
            ReplayRefusal::Recompile {
                refusal: compile, ..
            } => match &**compile {
                CompileRefusal::Limit(limit) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit.clone()),
                },
                _ => Self::ReplayRefused(refusal.code()),
            },
            ReplayRefusal::ModelTrace(trace) => match trace.as_ref() {
                crate::trace_refusal::ModelTraceRefusal::Identity(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
                )
                | crate::trace_refusal::ModelTraceRefusal::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Limit(limit),
                ) => Self::ReplayRefusedAtLimit {
                    code: refusal.code(),
                    limit: Box::new(limit.clone()),
                },
                _ => Self::ReplayRefused(refusal.code()),
            },
            ReplayRefusal::RefinementSubject(subject) => {
                use fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal;
                let limit = match subject.as_ref() {
                    ProtocolSystemsRefusal::Package(input) => match input.as_ref() {
                        fsl_eval::simulation::model::PendingPackageForm::Preparation(failure) => {
                            failure.limit()
                        }
                        _ => None,
                    },
                    _ => None,
                };
                match limit {
                    Some(limit) => Self::ReplayRefusedAtLimit {
                        code: refusal.code(),
                        limit: Box::new(limit),
                    },
                    None => Self::ReplayRefused(refusal.code()),
                }
            }
            _ => Self::ReplayRefused(refusal.code()),
        }
    }
}

/// ADR-013 C-09's replay-refusal row, for a refusal of a counterexample's E9
/// replay (a refusal after a backend run): `Inconclusive` with `ReplayRefused`
/// carrying the refusal's code, or [`TerminalValue::Failed`] when the refusal
/// is a fault (`Fault`, `RuntimeInvariant`, or [`ReplayRefusal::Admission`]
/// with [`AdmissionFailure::Fault`]), so a defect stays a tool failure. A refusal
/// before any backend run is no replay refusal: it settles `declined`
/// (FR-121).
impl From<&ReplayRefusal> for TerminalValue {
    #[implements("FR-121-AC-16")]
    fn from(refusal: &ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Fault(_)
            | ReplayRefusal::RuntimeInvariant(_)
            | ReplayRefusal::Admission(AdmissionFailure::Fault(_)) => Self::Failed,
            _ => Self::Inconclusive(InconclusiveCause::from(refusal)),
        }
    }
}

/// Builds a source-free replay fault with the stable SV identity.
#[doc(hidden)]
pub fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(crate::fault::identity("replay", invariant))
}

#[cfg(test)]
mod terminal_record_tests;

#[cfg(test)]
mod diagnostic_text_tests {
    use super::ReplayRefusal;
    use filament_checked::key::DeclarationKey;
    use fsl_eval::simulation::ExpansionStop;
    use fsl_replay_base::model_check::counterexample::{MappingRowRef, ObjectKey};
    use fsl_replay_base::proof_result::refinement_values::{EvalFailure, MappingUndetermined};
    use ix_trace_rs::trace;

    #[trace("FR-1051-AC-44")]
    #[test]
    fn replay_refusal_messages_preserve_plain_catalog_text() {
        let mapping = MappingUndetermined {
            row: MappingRowRef::Object {
                concrete_type: DeclarationKey {
                    package: "native".into(),
                    node: "Counter".into(),
                },
            },
            object: Some(ObjectKey {
                population: DeclarationKey {
                    package: "native".into(),
                    node: "counters".into(),
                },
                key: "c".into(),
            }),
            cause: EvalFailure::OutOfType,
        };
        let initial = ReplayRefusal::InitialMapping(Box::new(mapping)).to_string();
        assert_eq!(initial, "native Initial mapping stopped");

        let stop = ExpansionStop::allocation(42);
        let expansion = ReplayRefusal::NativeExpansion(stop).to_string();
        assert!(
            expansion.starts_with("native replay expansion stopped: "),
            "{expansion}"
        );
        assert!(expansion.contains(stop.cause.cause()), "{expansion}");
        assert!(!expansion.contains('{'), "{expansion}");
        assert!(!expansion.contains("ExpansionStop"), "{expansion}");
    }
}
