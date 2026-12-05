// SPDX-License-Identifier: AGPL-3.0-or-later
//! The S4 checked-package/v2 emitter (FSpec FR-322, ADR-011 T-8).
//!
//! It writes the checked semantic graph with structural node identities
//! `{package, path, ordinal}` and converts checked body terms into IR's typed
//! term vocabulary. A pending lowering reference refuses emission. The
//! package name is the checked graph's required manifest name.
//!
//! The emitter preserves graph order, occurrences, source regions, lock
//! selections and omission causes. The IR encoder writes the envelope.

use ix_trace_rs::implements;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque},
    marker::PhantomData,
    rc::Rc,
    sync::Arc,
};

use filament_contract_model::{
    encode_checked_package_v2_with_type_invariant_forms, ApplicationOperator,
    CheckedAbstractionField, CheckedAbstractionFrame, CheckedAbstractionObject,
    CheckedAbstractionParameter, CheckedAbstractionPopulation, CheckedArtifactRef,
    CheckedCapability, CheckedCapabilityDisposition, CheckedComponentClause,
    CheckedCompositionComponent, CheckedCompositionPremise, CheckedDeclaration,
    CheckedDeclaredNodeId, CheckedDependencyClockSelection, CheckedDependencyOperand,
    CheckedDependencySelection, CheckedDiagnosticsV2, CheckedDimensionOperand, CheckedEffectiveId,
    CheckedEnvironmentEntry, CheckedEnvironmentSupplies, CheckedFairnessGranularity,
    CheckedFairnessKind, CheckedFairnessSupply, CheckedFieldScope, CheckedFrameModification,
    CheckedGuaranteeMeasure, CheckedGuaranteeProgress, CheckedJson, CheckedNodeId, CheckedNodeKind,
    CheckedNodeOwner, CheckedNodeTag, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedOperandEntry, CheckedOperationAnchorBody, CheckedOriginalDeclarationId,
    CheckedPackageEvidence, CheckedPackageLockV2, CheckedPackageNodeRef, CheckedPackageSidecarsRef,
    CheckedPackageSourceCorrespondenceRef, CheckedPackageV2, CheckedRational,
    CheckedRefinementStepRowRegion, CheckedScopedDeletion, CheckedSelection, CheckedSelectionRole,
    CheckedSemanticGraphV2, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRef,
    CheckedSourceRegion, CheckedTerm, DimensionTerm, LiteralKind, NominalBody, OperationBody,
    OperationBodyRow, ProtocolCorrelationProvenance, ProtocolCorrelationRow, ProtocolForm,
    ScalarTypeForm, StateForm, ValueForm,
};

use filament_exact::{Cancel, NodeKey, Origin, PathSegment, Role};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::node_table::{scoped, DebugTable, DebugWith, With};
use fsl_foundation::source::provenance::{PackageSourceMap, RawSourceRef, SourceRegion};
use fsl_foundation::Code;
use fsl_semantics::check::quantity_spelling;
use fsl_semantics::check::wire_id::{StructuralIds, StructuralKeys};
use fsl_semantics::check::{
    AbstractionNodeRefusal, AbstractionNodes, Arrival, Binding, BindingValue, BodyTerm,
    CheckedRefinement, CheckedScheduleClaim, CheckedTaskSets, FrameDeletesScoped, FrameModifies,
    FrameScope, FrameTerm, GroupMember, GroupTerm, LawRole, LeafTerm, LiteralValue, MeasureEntry,
    MemberTerm, NodeRef, NodeTag, OperationContractReferenceResolver, OperationLaw, Operator,
    Owner, ScheduleClaim, SchedulingPolicy, SemanticNode, SuppliesEntry, TemporalProfile,
    TimeNominalForm, TimeNominalOrigin, TupleMember, TupleTerm, Wcet,
};
use fsl_semantics::value::nominal_payload::NominalPayload;
use fsl_semantics::value::{
    native_diagnostics_catalog, DefinitionReference, DefinitionRole, HeaderLayer, Member,
    ModelRole, NodeOwner, TemporalRole,
};
use fsl_semantics::CheckedGraph;
use ix_trace_rs::string_edge;

use super::{CheckedPackage, EmittedPackage};
use crate::checked::EmitLimits;
use crate::checked_v2::{
    CheckedClockConstraint, CheckedClockGuard, CheckedClockPlace, CheckedClockReset,
    CheckedConstraintTarget, CheckedGuardPart, CheckedResetTarget, CheckedTimeInvariant,
    CheckedTimedModel, CheckedUrgency, ClockComparison, TimedNodeMetadata,
};
use crate::source_operation::{
    declared_source_operations, source_identity_segment, source_node_for_declaration,
};
use crate::wire_form::{OperationSuffix, WireForm};

/// Whether a member binding is named `body`, the binding that carries a
/// function's body term.
#[string_edge]
fn is_body_binding(name: &str) -> bool {
    name == "body"
}

/// The FR-322 graph schema version every node carries.
const GRAPH_V2: &str = "filament.checked-semantic-graph/v2";

/// One explicit observer supplied for one emission. Production entrypoints
/// use `NoopEmitProbe`; test-support callers own all accumulated state.
#[allow(missing_docs)]
pub trait EmitProbe {
    fn repeated_operand_rewrite(&self) -> bool {
        false
    }
    fn repeated_read_index_rewrite(&self) -> bool {
        false
    }
    fn repeated_compile_index_rewrites(&self) -> bool {
        false
    }
    fn use_location_spend(&mut self, _work: u64, _storage: u64) {}
    fn event(&mut self, event: EmitProbeEvent<'_>);
}

pub(crate) struct NoopEmitProbe;
impl EmitProbe for NoopEmitProbe {
    fn event(&mut self, _event: EmitProbeEvent<'_>) {}
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(missing_docs)]
pub enum S4Phase {
    PreLockGraphTemporal,
    #[cfg(any(test, feature = "test-support"))]
    PreLockSelection,
    #[cfg(any(test, feature = "test-support"))]
    PreLockWireNodes,
    #[cfg(any(test, feature = "test-support"))]
    PreLockTimedAssembly,
    #[cfg(any(test, feature = "test-support"))]
    PreLockTimedRekey,
    #[cfg(any(test, feature = "test-support"))]
    PreLockModelRows,
    #[cfg(any(test, feature = "test-support"))]
    PreLockClaimsProfiles,
    Lock,
    Inspection,
    Index,
    ProducerTemporalClaimTerm,
    #[cfg(any(test, feature = "test-support"))]
    ProducerIdentityMap,
    #[cfg(any(test, feature = "test-support"))]
    ProducerTemporalRows,
    #[cfg(any(test, feature = "test-support"))]
    ProducerClaimNames,
    #[cfg(any(test, feature = "test-support"))]
    ProducerEqualityRows,
    #[cfg(any(test, feature = "test-support"))]
    ProducerCheckedTermData,
    SourceRequirementOperand,
    FinalEncode,
    RetainedPostEncode,
    RetainedSummary,
    RetainedDisposition,
    RetainedEmissionAssembly,
    RetainedIdentitySelection,
}

/// Test-only write-index rewrite work report.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub struct WriteIndexDiagnostics {
    /// Linear mapping build, one-pass slot visits/lookups and sidecars.
    pub linear_work_units: usize,
    /// Slot visits and path allowances for the repeated replacement scans.
    pub repeated_scan_work_units: usize,
    /// ID slots visited by the simulated one-pass node traversal.
    pub one_pass_id_slots: usize,
    /// Number of structural ID rewrites collected.
    pub changed_ids: usize,
    /// Structural-key lookups in the linear mapping and sidecar passes.
    pub structural_key_lookups: usize,
}

/// Test-only work report for document-node operand restoration.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub struct DocumentNodeDiagnostics {
    /// Linear slot visits, path inspections, and operand-row lookups.
    pub linear_work_units: usize,
    /// Slot visits and path allowances for repeated replacement scans.
    pub repeated_scan_work_units: usize,
    /// ID slots visited by one pass over document nodes.
    pub one_pass_id_slots: usize,
    /// Number of structural ID replacements collected.
    pub changed_ids: usize,
    /// Operand-row lookups performed while restoring index segments.
    pub operand_row_lookups: usize,
}

/// Retained-path counts for interpreting the S4 subphase timings.
#[derive(Clone, Copy, Debug, Default)]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub struct S4RetainedCounts {
    /// Number of nodes in the typed semantic graph before disposition.
    pub graph_node_count: usize,
    /// Selected exact declaration rows.
    pub exact_declaration_count: usize,
    /// Selected exact field rows.
    pub exact_field_count: usize,
    /// Whether the caller requested typed nodes to be retained.
    pub keep_nodes: bool,
    /// Number of document nodes produced after disposition.
    pub document_node_count: usize,
}

#[derive(Clone, Copy)]
#[allow(missing_docs)]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub enum EmitProbeEvent<'a> {
    NodeIdSlotVisited,
    ReadIndexWork(usize),
    WriteIndexDiagnostics(WriteIndexDiagnostics),
    DocumentNodeDiagnostics(DocumentNodeDiagnostics),
    PhaseStarted(S4Phase),
    PhaseFinished(S4Phase),
    RetainedCounts(S4RetainedCounts),
    TypedGraph(&'a [CheckedSemanticNodeV2], &'a [CheckedSourceMapEntry]),
    OperandNodeBuffer(usize),
}

/// The diagnostics catalog the package's (empty) diagnostics are qualified
/// by, written at `diagnostics.catalog`: FSpec's `filament.native.diagnostics/v1`
/// `DefinitionRef`.
fn diagnostics_catalog() -> CheckedArtifactRef {
    artifact(&native_diagnostics_catalog())
}

/// Why the v2 emitter writes no bytes for `package` at all. A node that
/// cannot be written is omitted instead ([`OmittedNode`]).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EmitRefusal {
    /// No node of the package can be written, and FR-322 admits no empty
    /// semantic graph.
    #[error("no node of the package can be written to a checked-package/v2 graph")]
    NothingToEmit {
        /// Every node the wire would omit, with its cause.
        omitted: Vec<OmittedNode>,
    },
    /// The graph has protocol-local refusals, so only its per-protocol result
    /// API may expose the successful protocol nodes.
    #[error("per-protocol refusals require emit_checked_with_protocol_results")]
    ProtocolResultsRequired,
    /// Interval-bearing source emission requires its original prepared owner.
    #[error("source emission requires its original prepared source-use owner")]
    SourceUseOwnerRequired,
    /// A later call changed the original native allowance or cancel identity.
    #[error("source emission changed its original work/storage allowance or cancellation owner")]
    SourceUseContextChanged,
    /// A failed writer poisoned the retained original operation owner.
    #[error("the original source-use operation owner is poisoned")]
    SourceUseOwnerPoisoned,
    /// The caller's region conversion places no region, or an empty one,
    /// for one occurrence.
    #[error("occurrence {role:?}/{ordinal} of node {node} has no source region")]
    UnlocatedOccurrence {
        /// The node.
        node: NodeKey,
        /// The occurrence's role.
        role: CheckedOccurrenceRole,
        /// The occurrence's ordinal.
        ordinal: u64,
    },
    /// `check` recorded an occurrence role FR-322 does not name.
    #[error("occurrence role {role} of node {node} is not an FR-322 occurrence role")]
    UnknownOccurrenceRole {
        /// The node.
        node: NodeKey,
        /// The role as `check` spelled it.
        role: String,
    },
    /// A node body or the wire could not be encoded.
    #[error("the checked-package/v2 wire could not be encoded: {reason}")]
    Encoding {
        /// The encoder's message.
        reason: String,
    },
    /// The checker's retained protocol results and emitted node identities
    /// do not agree.
    #[error("the checked graph's per-protocol result mapping is incomplete")]
    ProtocolResultInvariant,
    /// The package's canonical bytes would exceed the caller's
    /// `emit.output_bytes` ceiling (FR-264 Behavior 5). The emitter writes no
    /// bytes.
    #[error("{0}")]
    OutputLimit(fsl_foundation::diagnostic::LimitExceeded),
    /// The consuming-use producer stopped at its original caller allowance.
    #[error("{limit} at {locus:?}")]
    UseLocationLimit {
        /// Original setting, configured bound and attempted cumulative count.
        limit: fsl_foundation::diagnostic::LimitExceeded,
        /// The exact nonowning producer position of the first unpaid operation.
        locus: fsl_semantics::check::SourceUseLocus,
        /// Original first unpaid amount; its resource is named by `limit`.
        native_amount: u128,
        /// Original native AuthorityRow operation, including a retained denial.
        native_form: &'static str,
    },
    /// A paid producer reservation could not allocate its requested bytes.
    #[error("use-location allocation of {requested} bytes failed at {locus:?}")]
    UseLocationAllocation {
        /// Full actual allocation request, in bytes.
        requested: u128,
        /// Original producer position.
        locus: fsl_semantics::check::SourceUseLocus,
    },
    /// An opaque collection could not reserve the requested additional entries.
    #[error(
        "use-location reservation of {additional} additional entries failed at {locus:?}: {source}"
    )]
    UseLocationEntryAllocation {
        /// Additional entry capacity requested from the collection owner.
        additional: u128,
        /// Original allocation error.
        source: std::collections::TryReserveError,
        /// Original producer position.
        locus: fsl_semantics::check::SourceUseLocus,
    },
    /// The shared structural-key owner could not reserve its prepaid storage.
    #[error("use-location structural-key allocation failed at {locus:?}: {source}")]
    UseLocationKeyAllocation {
        /// Original opaque owner error, without an invented byte request.
        source: std::collections::TryReserveError,
        /// Original producer position.
        locus: fsl_semantics::check::SourceUseLocus,
    },
    /// A producer size cannot be represented on this platform.
    #[error("use-location size overflow at {locus:?}")]
    UseLocationSizeOverflow {
        /// Original producer position.
        locus: fsl_semantics::check::SourceUseLocus,
    },
    /// Compiler-retained capture facts disagree with their exact owner.
    #[error("inconsistent use-location capture at {locus:?}")]
    UseLocationInvariant {
        /// Original position, absent only when the requested root is missing.
        locus: Option<fsl_semantics::check::SourceUseLocus>,
    },
    /// A protocol reference is bound to a key that is not the key of a node
    /// the emitter writes (FR-218 stale target): a reference binds a key,
    /// never a name, and a name is never looked up again.
    #[error(
        "protocol reference {reference:?} is bound to {target:?}, which no written node carries"
    )]
    StaleProtocolReference {
        /// The reference's node.
        reference: CheckedNodeId,
        /// The key it is bound to.
        target: CheckedNodeId,
    },
    /// The package's abstraction relation has no node to write (FR-306).
    #[error("the abstraction relation cannot be written: {0}")]
    Abstraction(AbstractionNodeRefusal),
    /// The caller's [`filament_exact::Cancel`] handle was cancelled, and the
    /// emitter stopped at its next charge (FR-276).
    #[error("the emitter was cancelled ({cause:?})")]
    Cancelled {
        /// Why the handle was cancelled.
        cause: filament_exact::CancelCause,
    },
    /// The package declares checked random parameters, rewards or
    /// workloads (FR-185 "Package emission"), which FR-322's v2 vocabulary
    /// has no node for: the emitter refuses rather than write a package
    /// without them, naming the first such declaration in source order.
    #[error(
        "{feature_name} `{declaration}` cannot be written to a checked-package/v2 graph yet",
        feature_name = feature.display_name()
    )]
    ProbabilisticModelNotEmitted {
        /// The first such declaration's name: `operation(parameter)` for a
        /// random parameter, the declared name of a reward or a workload.
        declaration: String,
        /// Its feature.
        feature: fsl_semantics::check::ProbabilisticFeature,
        /// The unit's selected header profile identity, when it selects one.
        profile: Option<&'static str>,
        /// The checked source locus of the first unsupported declaration.
        region: fsl_foundation::source::provenance::SourceRegion,
    },
    /// Interim fail-closed guard: this emission path does not yet map a
    /// checked time source into `timed_model` nodes, and it cannot omit one
    /// because the time source is part of the package's meaning.
    /// [`emit_timed_models`] writes typed timed models; QSL-1032 maps
    /// `CheckedGraph::time_sources` into them here and removes this guard
    /// (FR-230-AC-32, TC-685 step 26).
    #[error(
        "timed model `{model}` is not yet mapped to checked-package/v2 timed nodes on this path (QSL-1032)"
    )]
    TimedModelNotEmitted {
        /// The first timed model's alias.
        model: String,
    },
    /// The typed timed models do not describe exactly the timed nodes in the
    /// already-admitted base package.
    #[error("typed timed models do not match the admitted package's timed-node set")]
    TimedModelNodeSetMismatch,
    /// A checked probabilistic claim has no emitted node or `claim`
    /// occurrence to write its FR-322 row from (FR-498): lowering keys every
    /// claim of an assembled package, so this is a broken invariant.
    #[error("probabilistic claim `{claim}` has no emitted claim node and occurrence")]
    UnkeyedProbabilisticClaim {
        /// The claim's declared name (diagnostic text only).
        claim: String,
    },
    /// A checked claim `under W` finds no emitted `workload` node named `W`
    /// to resolve to (FSL FR-740, FSpec FR-640 "Emission"): S3 admits the
    /// claim only over a recorded workload and S4 emits every recorded
    /// workload, so this is a broken invariant.
    #[error("probabilistic claim `{claim}` resolves to no emitted workload node `{workload}`")]
    UnresolvedClaimWorkload {
        /// The claim's declared name (diagnostic text only).
        claim: String,
        /// The workload the claim is stated under.
        workload: String,
    },
    /// A checked claim whose form reads reward `R` finds no emitted `reward`
    /// node named `R` on its subject's model (FSpec FR-640 "Emission"): S3
    /// admits the form only over a recorded reward and S4 emits every recorded
    /// reward, so this is a broken invariant.
    #[error("probabilistic claim `{claim}` reads reward `{reward}`, which has no emitted node")]
    UnresolvedClaimReward {
        /// The claim's declared name (diagnostic text only).
        claim: String,
        /// The reward the claim's form reads.
        reward: String,
    },
    /// The timed nodes cannot be put in FSpec FR-322's declared order.
    #[error("timed aggregate order: {0}")]
    TimedOrder(#[source] timed_order::OrderFault),
    /// A typed timed model cannot be serialized with its available literals.
    #[error("typed timed-model writer invariant: {0}")]
    TimedModelWriterInvariant(&'static str),
    /// The plan-root writer found the package missing a node it needs
    /// (FSpec FR-487).
    #[error("the tick-monitor plan cannot be written: {0}")]
    MonitorPlanInvariant(&'static str),
    /// A writer that re-encodes an admitted base package cannot carry the
    /// base requirement rows (FSpec FR-825), because its graph does not hold
    /// the base nodes at their base positions.
    #[error("the base requirement rows cannot be carried: {0}")]
    RequirementRowCarry(&'static str),
    /// A writer that re-encodes an admitted base package cannot read the
    /// base type-invariant table back through its funded accessor.
    #[error("the base type-invariant table cannot be carried: {0}")]
    TypeInvariantCarry(String),
    /// FR-640: a clock selection keyed by clock name does not fit the
    /// program's clock-bearing declarations.
    #[error("{0}")]
    ClockSelection(Box<ClockSelectionRefusal>),
    /// FR-517, FR-640: an explicit clause-name clock selection for a hyper
    /// clause whose traces range over more than one model, named by the
    /// clause. Each trace's clock is derived from its model instead.
    #[error(
        "an explicit clock selection cannot serve traces over different models (declaration {declaration})"
    )]
    PerTraceClockConfigurations {
        /// The clause's declared name.
        declaration: String,
    },
    /// The strict reader refused the base package the plan root is written
    /// over (FR-251 "Fault boundary", QSL-1822), so no plan root exists for
    /// it. The refusal is the reader's, not a broken producer invariant. For
    /// instance, Contract IR FR-347 "Function-call arguments" admits a helper
    /// call only when each argument's type node is the parameter's own, so a
    /// bounded model field passed to an `Integer` parameter is refused. The
    /// reader's refusal is carried whole; its code is this refusal's code.
    #[error("the tick-monitor plan cannot be written: the base package is refused ({0})")]
    MonitorBaseRefused(#[source] Box<crate::checked_v2::V2ReadRefusal>),
    /// The plan-root writer found a name or selection declared more than
    /// once and refuses to bind the first (FSpec FR-487).
    #[error("the tick-monitor plan cannot be written: {name} is declared more than once")]
    MonitorPlanAmbiguous {
        /// The ambiguous declared name.
        name: String,
    },
    /// A checked refinement has no selected subject key to bind.
    #[error("a checked refinement has no selected state-machine subject node")]
    RefinementSubjectNotEmitted,
    /// The refinement identity preimage exceeded the emitter's canonical
    /// encoding limit or could not be encoded.
    #[error("the checked refinement identity preimage could not be encoded")]
    RefinementIdentityEncoding,
    /// A literal's value could not be built as a checked JSON value.
    #[error("a literal value could not be encoded as checked JSON")]
    LiteralEncoding,
    /// A checked refinement is not supported by the current emission slice.
    #[error("the checked refinement body is not supported by the current V2 emission slice")]
    RefinementNotEmitted,
    /// A checked refinement's declaration occurrence has no original source region.
    #[error("the checked refinement declaration has no source region")]
    UnlocatedRefinementDeclaration,
    /// The emitted source correspondence could not be represented in-process.
    #[error("the emitted source map violated its typed correspondence invariant")]
    SourceMapInvariant,
    /// A lowering-local placeholder reached the wire boundary unresolved.
    #[error("a checked node body contains an unresolved node reference")]
    UnresolvedNodeReference,
    /// A written node's path names an operand node the graph does not hold,
    /// so the operand has no index segment (FR-322 "Operand index segments").
    #[error("node {node:?} names operand {operand:?}, which the graph does not hold")]
    OperandNotInGraph {
        /// The written node.
        node: Box<CheckedNodeId>,
        /// Its operand.
        operand: Box<CheckedNodeId>,
    },
    /// A dimension equivalence names a dimension of another package. IR
    /// admits that only as a Package operand against a direct dependency
    /// selection, which the emitter does not yet establish (QSL-1177); a
    /// Local operand must not carry a foreign package.
    #[error("dimension equivalence {node:?} names operand {operand:?} of another package")]
    ForeignDimensionOperand {
        /// The dimension-equivalence node.
        node: Box<CheckedNodeId>,
        /// The operand from another package.
        operand: Box<CheckedNodeId>,
    },
    /// An equality producer identity row has no unique emitted application
    /// occurrence to which it can be attached.
    #[error(
        "equality producer identity for application {application:?} has no unique emitted occurrence"
    )]
    MissingEqualityIdentityContext {
        /// The exact checked application key retained by FSL lowering.
        application: NodeKey,
    },
    /// A checked requirement names a fact without an emitted package form.
    #[error("requirement kind {kind} has unsupported package shape {shape}")]
    RequirementNotEmitted {
        /// The record's capability spelling.
        kind: &'static str,
        /// The source fact without an emitted representation.
        shape: &'static str,
    },
    /// A temporal declaration whose selected profile requires a clock
    /// configuration has no exact producer selection.
    #[error(
        "{declaration} at {}/{} bytes {}..{} has no selected clock configuration",
        .source_ref.authority(),
        .source_ref.identity(),
        .span.start,
        .span.end
    )]
    MissingTemporalClockSelection {
        /// The declaration's kind and qualified name.
        declaration: String,
        /// The checked source document.
        source_ref: fsl_foundation::source::provenance::RawSourceRef,
        /// The exact declaration locus.
        span: fsl_foundation::Span,
    },
    /// A temporal clock selection does not name a configured declaration in
    /// the checked source.
    #[error(
        "temporal clock selection at {source_ref:?} bytes {span:?} has no configured declaration"
    )]
    SurplusTemporalClockSelection {
        /// The selected source document.
        source_ref: fsl_foundation::source::provenance::RawSourceRef,
        /// The selected declaration locus.
        span: fsl_foundation::Span,
    },
    /// A temporal clock selection repeats one checked source locus.
    #[error("temporal clock selection at {source_ref:?} bytes {span:?} is duplicated")]
    DuplicateTemporalClockSelection {
        /// The selected source document.
        source_ref: fsl_foundation::source::provenance::RawSourceRef,
        /// The selected declaration locus.
        span: fsl_foundation::Span,
    },
    /// The selected configuration alternative does not match the checked
    /// declaration's selected temporal profile.
    #[error(
        "temporal clock configuration at {source_ref:?} bytes {span:?} does not match profile {profile}"
    )]
    TemporalClockProfileMismatch {
        /// The checked source document.
        source_ref: fsl_foundation::source::provenance::RawSourceRef,
        /// The exact declaration locus.
        span: fsl_foundation::Span,
        /// The selected temporal profile identity.
        profile: &'static str,
    },
    /// A selected clock name or one of its exact configuration fields is
    /// empty, oversized, noncanonical or outside its declared range.
    #[error("temporal clock selection at {source_ref:?} bytes {span:?} has an invalid {field}")]
    InvalidTemporalClockValue {
        /// The checked source document.
        source_ref: fsl_foundation::source::provenance::RawSourceRef,
        /// The exact declaration locus.
        span: fsl_foundation::Span,
        /// The invalid clock member.
        field: &'static str,
    },
    /// A dispatch producer decision has no unique emitted call occurrence or
    /// one of its exact model/function identities is not in the emitted graph.
    #[error(
        "dispatch producer decision for application {application:?} has no complete emitted identity context"
    )]
    MissingDispatchIdentityContext {
        /// The exact checked application key retained by FSL lowering.
        application: NodeKey,
    },
    /// A term of an emitted protocol slot expression has no single emitted
    /// application, recorded occurrence or slot site name to write its
    /// FR-383 `protocol_locations` row from.
    #[error("protocol slot term {application:?} has no complete emitted location context")]
    MissingProtocolLocationContext {
        /// The checked application key lowered at the term.
        application: NodeKey,
    },
    /// A term of an emitted protocol slot expression whose kind always
    /// lowers to an application has no application recorded at its
    /// `Location`, so FR-383's one row per term cannot be written.
    #[error("protocol slot term at {location:?} has no recorded application")]
    UnrecordedProtocolTerm {
        /// The checker's `Location` of the term.
        location: Location,
    },
}

/// One clock configuration selected for an exact checked temporal declaration
/// or quantified hyper trace. The emitter obtains the clock name and
/// structural declaration identity from the checked graph; this selection
/// supplies only the independent typed clock configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClockSelection {
    /// The exact source document containing the checked declaration.
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    /// The declaration's exact half-open source byte span.
    pub declaration_span: fsl_foundation::Span,
    /// The independently selected typed clock configuration.
    pub clock: filament_contract_model::ClockConfiguration,
    /// The selected temporal definition identity. Emission requires it to
    /// equal the declaration's `temporal_profile` law, which the lock's
    /// `profile_selections` row names (FSpec FR-322 "Temporal clock
    /// bindings"); the wire carries no second copy.
    pub definition: filament_contract_model::CheckedArtifactRef,
    /// The quantified hyper trace this model-derived selection serves.
    /// Configurable clock-role selections are unscoped.
    pub trace: Option<Box<str>>,
}

impl TemporalClockSelection {
    /// The selection of `clock` for the declaration at `declaration_span`,
    /// naming the temporal definition `clock`'s alternative selects
    /// (FSpec FR-322 "Temporal clock bindings": the selected definition
    /// determines exactly the `clock.kind`).
    pub fn new(
        source: fsl_foundation::source::provenance::RawSourceRef,
        declaration_span: fsl_foundation::Span,
        clock: filament_contract_model::ClockConfiguration,
    ) -> Self {
        Self {
            definition: profile_definition(clock_profile(&clock)),
            trace: None,
            source,
            declaration_span,
            clock,
        }
    }
}

impl From<filament_canonical::Error> for EmitRefusal {
    fn from(error: filament_canonical::Error) -> Self {
        match error {
            filament_canonical::Error::Limit(limit) => {
                Self::OutputLimit(output_limit(limit.bound, u128::from(limit.required)))
            }
            other => encoding(other),
        }
    }
}

/// The `emit.output_bytes` outcome for a package whose canonical bytes reach
/// `actual` under `bound`.
fn output_limit(bound: u64, actual: u128) -> fsl_foundation::diagnostic::LimitExceeded {
    fsl_foundation::diagnostic::LimitExceeded::new(
        fsl_foundation::Setting::EmitOutputBytes,
        bound,
        // A row or writer fragment can straddle the ceiling. Report the
        // first unpaid byte, rather than that fragment's complete length.
        actual.min(u128::from(bound) + 1),
    )
}

/// A sink that keeps no bytes: the writer counts them.
struct Discard;

impl filament_canonical::Sink for Discard {
    fn write_bytes(&mut self, _bytes: &[u8]) -> Result<(), filament_canonical::Error> {
        Ok(())
    }
}

/// A running floor on the emission's canonical bytes (FR-264 Behavior 5).
///
/// Each section that reaches the package verbatim is charged as soon as it is
/// built, so a section over the ceiling is refused before the sections after
/// it are built. The floor never exceeds the package's length, so a refusal
/// here is one the final encode would also return, with the same first unpaid
/// byte.
///
/// Charging encodes a section a second time, which costs about 3 percent of an
/// emission.
struct OutputMeter {
    bound: u64,
    charged: u64,
}

/// One section being charged: the writer that counts the rows pushed into it.
struct Section<'w> {
    writer: filament_canonical::Writer<'w, Discard>,
}

impl Section<'_> {
    /// Count the canonical bytes of one row.
    fn push<T: filament_canonical::Encode>(&mut self, row: &T) -> Result<(), EmitRefusal> {
        row.encode_into(&mut self.writer)?;
        Ok(())
    }
}

impl OutputMeter {
    fn new(limits: EmitLimits) -> Self {
        Self {
            bound: limits.output_bytes,
            charged: 0,
        }
    }

    fn over(&self) -> EmitRefusal {
        EmitRefusal::OutputLimit(output_limit(self.bound, u128::from(self.bound) + 1))
    }

    /// Charge `bytes` that the package carries beyond the rows charged.
    fn charge_bytes(&mut self, bytes: u64) -> Result<(), EmitRefusal> {
        match self.charged.checked_add(bytes) {
            Some(total) if total <= self.bound => {
                self.charged = total;
                Ok(())
            }
            _ => Err(self.over()),
        }
    }

    /// Run `fill`, which pushes one section's rows, and charge the bytes it
    /// wrote. The section is an array in the package, so its brackets are
    /// left uncharged. The writer refuses at the first byte past the bound.
    fn section<R>(
        &mut self,
        fill: impl FnOnce(&mut Section<'_>) -> Result<R, EmitRefusal>,
    ) -> Result<R, EmitRefusal> {
        let mut sink = Discard;
        let writer = filament_canonical::Writer::new(
            &mut sink,
            filament_canonical::Limits::new(self.bound - self.charged),
        );
        let mut section = Section { writer };
        let written = (|| {
            section.writer.begin_array()?;
            let filled = fill(&mut section)?;
            section.writer.end_array()?;
            Ok((filled, section.writer.finish()?))
        })();
        match written {
            Ok((filled, bytes)) => {
                self.charged += bytes.saturating_sub(2);
                Ok(filled)
            }
            Err(EmitRefusal::OutputLimit(_)) => Err(self.over()),
            Err(other) => Err(other),
        }
    }

    /// Charge the canonical bytes of `rows`.
    fn charge<T: filament_canonical::Encode>(&mut self, rows: &[T]) -> Result<(), EmitRefusal> {
        if rows.is_empty() {
            return Ok(());
        }
        self.section(|section| {
            for row in rows {
                section.push(row)?;
            }
            Ok(())
        })
    }
}

/// Give an emission-size refusal the first checked source occurrence. The
/// byte ceiling is charged while the canonical artifact is written, so the
/// encoder itself has no source offset to report; the package's first
/// occurrence is the closest available source locus.
fn locate_output_limit(refusal: EmitRefusal, graph: &CheckedGraph) -> EmitRefusal {
    let EmitRefusal::OutputLimit(limit) = refusal else {
        return refusal;
    };
    if limit.locus().is_some() {
        return EmitRefusal::OutputLimit(limit);
    }
    let locus = graph.occurrences().next().map(|(node, origin, _)| {
        fsl_foundation::diagnostic::Locus::Occurrence(filament_exact::Location::new(node, origin))
    });
    EmitRefusal::OutputLimit(limit.at(locus))
}

impl EmitRefusal {
    /// The original consuming-use owner charge and native nonowning locus.
    #[implements("FR-531-AC-68")]
    pub fn native_use_charge(
        &self,
    ) -> Option<(
        filament_contract_model::NativeJoinDeniedCharge,
        filament_contract_model::NativeJoinLocus,
    )> {
        let Self::UseLocationLimit {
            limit,
            native_amount,
            native_form,
            ..
        } = self
        else {
            return None;
        };
        let kind = match limit.setting() {
            fsl_foundation::Setting::EmitUseLocationWorkUnits => {
                filament_contract_model::NativeJoinChargeKind::Work
            }
            fsl_foundation::Setting::EmitUseLocationStorage => {
                filament_contract_model::NativeJoinChargeKind::Storage
            }
            _ => return None,
        };
        Some((
            filament_contract_model::NativeJoinDeniedCharge {
                kind,
                amount: *native_amount,
            },
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::AuthorityRow,
                form: native_form,
            },
        ))
    }

    /// The original caller ceiling reached by this emission operation.
    pub fn limit(&self) -> Option<&fsl_foundation::diagnostic::LimitExceeded> {
        match self {
            Self::OutputLimit(limit) | Self::UseLocationLimit { limit, .. } => Some(limit),
            _ => None,
        }
    }

    /// The catalog code (FR-010).
    pub fn code(&self) -> Code {
        match self {
            Self::NothingToEmit { .. }
            | Self::UnlocatedOccurrence { .. }
            | Self::UnknownOccurrenceRole { .. }
            | Self::ProtocolResultsRequired => Code::UnsupportedProjection,
            Self::MissingTemporalClockSelection { .. } => Code::MissingDeclaration,
            Self::SurplusTemporalClockSelection { .. }
            | Self::DuplicateTemporalClockSelection { .. }
            | Self::TemporalClockProfileMismatch { .. } => Code::InvalidPackage,
            Self::InvalidTemporalClockValue { .. } => Code::InvalidPackage,
            Self::Encoding { .. } => Code::OutputFailure,
            Self::Abstraction(AbstractionNodeRefusal::Internal(_)) => Code::RuntimeInvariant,
            Self::Abstraction(_) => Code::UnsupportedProjection,
            Self::StaleProtocolReference { .. } => Code::MissingDeclaration,
            Self::Cancelled { .. } => Code::Cancelled,
            Self::UseLocationAllocation { .. }
            | Self::UseLocationEntryAllocation { .. }
            | Self::UseLocationKeyAllocation { .. }
            | Self::UseLocationSizeOverflow { .. } => Code::ResourceExhausted,
            Self::UseLocationInvariant { .. }
            | Self::SourceUseOwnerRequired
            | Self::SourceUseContextChanged
            | Self::SourceUseOwnerPoisoned => Code::RuntimeInvariant,
            Self::UseLocationLimit { .. } => Code::StageLimitExceeded,
            Self::ProbabilisticModelNotEmitted { .. } | Self::TimedModelNotEmitted { .. } => {
                Code::UnsupportedConstruct
            }
            Self::RequirementNotEmitted { .. } => Code::UnsupportedConstruct,
            Self::MonitorPlanAmbiguous { .. } => Code::InvalidProjectionCorrespondence,
            Self::MonitorBaseRefused(read) => read.code(),
            Self::ClockSelection(_) => Code::InvalidRequest,
            Self::PerTraceClockConfigurations { .. } => Code::UnsupportedConstruct,
            Self::TimedModelNodeSetMismatch
            | Self::UnkeyedProbabilisticClaim { .. }
            | Self::UnresolvedClaimWorkload { .. }
            | Self::UnresolvedClaimReward { .. }
            | Self::TimedOrder(_) => Code::RuntimeInvariant,
            Self::TimedModelWriterInvariant(_)
            | Self::MonitorPlanInvariant(_)
            | Self::RequirementRowCarry(_)
            | Self::TypeInvariantCarry(_)
            | Self::RefinementSubjectNotEmitted => Code::RuntimeInvariant,
            Self::RefinementIdentityEncoding | Self::LiteralEncoding => Code::OutputFailure,
            Self::RefinementNotEmitted => Code::UnsupportedConstruct,
            Self::UnlocatedRefinementDeclaration => Code::UnsupportedProjection,
            Self::SourceMapInvariant
            | Self::UnresolvedNodeReference
            | Self::OperandNotInGraph { .. }
            | Self::MissingEqualityIdentityContext { .. } => Code::RuntimeInvariant,
            Self::ForeignDimensionOperand { .. } => Code::UnsupportedConstruct,
            Self::MissingDispatchIdentityContext { .. }
            | Self::MissingProtocolLocationContext { .. }
            | Self::UnrecordedProtocolTerm { .. } => Code::RuntimeInvariant,
            Self::ProtocolResultInvariant => Code::RuntimeInvariant,
            Self::OutputLimit(_) => Code::StageLimitExceeded,
        }
    }

    /// The catalog cause, where the code has one (FR-010).
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::StaleProtocolReference { .. } => Some("missing-name"),
            Self::MonitorBaseRefused(_) => None,
            Self::ClockSelection(refusal) => Some(refusal.cause.as_str()),
            Self::PerTraceClockConfigurations { .. } => Some("not-yet-implemented"),
            Self::ProbabilisticModelNotEmitted { .. } | Self::TimedModelNotEmitted { .. } => {
                Some("not-yet-implemented")
            }
            Self::RefinementNotEmitted => Some("not-yet-implemented"),
            Self::NothingToEmit { .. }
            | Self::ProtocolResultsRequired
            | Self::UnlocatedOccurrence { .. }
            | Self::UnknownOccurrenceRole { .. }
            | Self::Encoding { .. }
            | Self::Abstraction(_)
            | Self::Cancelled { .. }
            | Self::TimedModelNodeSetMismatch
            | Self::UnkeyedProbabilisticClaim { .. }
            | Self::UnresolvedClaimWorkload { .. }
            | Self::UnresolvedClaimReward { .. }
            | Self::TimedOrder(_)
            | Self::TimedModelWriterInvariant(_)
            | Self::MonitorPlanInvariant(_)
            | Self::RequirementRowCarry(_)
            | Self::TypeInvariantCarry(_)
            | Self::MonitorPlanAmbiguous { .. }
            | Self::RefinementSubjectNotEmitted
            | Self::RefinementIdentityEncoding
            | Self::LiteralEncoding
            | Self::UnlocatedRefinementDeclaration
            | Self::SourceMapInvariant
            | Self::UnresolvedNodeReference
            | Self::OperandNotInGraph { .. }
            | Self::MissingEqualityIdentityContext { .. } => None,
            Self::RequirementNotEmitted { .. } => Some("not-yet-implemented"),
            Self::MissingTemporalClockSelection { .. } => Some("missing-selection"),
            Self::SurplusTemporalClockSelection { .. }
            | Self::DuplicateTemporalClockSelection { .. }
            | Self::TemporalClockProfileMismatch { .. } => Some("timed-node-reference"),
            Self::InvalidTemporalClockValue { .. } => Some("invalid-value"),
            Self::ForeignDimensionOperand { .. } => Some("not-yet-implemented"),
            Self::MissingDispatchIdentityContext { .. }
            | Self::MissingProtocolLocationContext { .. }
            | Self::UnrecordedProtocolTerm { .. } => None,
            Self::ProtocolResultInvariant => None,
            Self::OutputLimit(limit) => Some(limit.kind().catalog_cause()),
            Self::UseLocationLimit { limit, .. } => Some(limit.kind().catalog_cause()),
            Self::UseLocationAllocation { .. }
            | Self::UseLocationEntryAllocation { .. }
            | Self::UseLocationKeyAllocation { .. } => Some("allocation-failed"),
            Self::UseLocationSizeOverflow { .. } => Some("size-overflow"),
            Self::UseLocationInvariant { .. }
            | Self::SourceUseOwnerRequired
            | Self::SourceUseContextChanged
            | Self::SourceUseOwnerPoisoned => None,
        }
    }
}

/// One node the wire omits, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OmittedNode {
    /// The omitted node.
    pub node: CheckedNodeId,
    /// Why it is omitted.
    pub cause: OmissionCause,
}

/// Why a node is omitted from the wire.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OmissionCause {
    /// IR's v2 vocabulary has no such form for the tag.
    UnsupportedForm {
        /// The node's tag.
        node_tag: NodeTag,
        /// The node's form.
        semantic_form: &'static str,
    },
    /// The node carries a `declaration` and no `declaration` occurrence, or
    /// the reverse; FR-322 requires both or neither.
    DeclarationOccurrenceMismatch,
    /// A nominal node whose owner is not the checked unit's source, so the
    /// lock the emitter writes selects no owner it joins.
    UnlockedOwner,
    /// A claim the emitter decides to write no node for: a timed presence
    /// requirement is a presence read with no clause node of its own. The
    /// records that name the claim are omitted with it (FR-062 "Packaging is
    /// all-or-nothing").
    NoClauseNode,
    /// The node names a node the checked graph does not hold.
    NamesAbsentNode(CheckedNodeId),
    /// The node names a node the wire omits.
    NamesOmittedNode(CheckedNodeId),
}

/// One source-owned record's FSL-stage declaration witness (FR-092 "Source
/// record identity rows"). The checking stage identifies a source record's
/// fields by declared name and issues them no member identity, so this row
/// has no `MemberId`; only model records carry one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceRecordRow {
    /// The record declaration's emitted `composite_type` node.
    pub structural_node: CheckedNodeId,
    /// Authority of the selected raw source.
    pub source_authority: Box<str>,
    /// Identity of the selected raw source.
    pub source_identity: Box<str>,
    /// Original qualified declaration segments in that source.
    pub qualified_declaration: Vec<Box<str>>,
    /// The checked declaration's key, which every `ValueType::Composite` of
    /// the record carries.
    pub record_key: NodeKey,
    /// Every member in declaration order, unselected members included.
    pub members: Vec<SelectedSourceRecordMemberRow>,
}

/// One member of a [`SelectedSourceRecordRow`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceRecordMemberRow {
    /// The declared field name, read from the checked declaration.
    pub original_member_identity: Box<str>,
    /// The record node's binding name, read from the emitted node.
    pub admitted_name: Box<str>,
    /// The declared presence, never inferred from an `Option` type.
    pub presence: filament_exact::Presence,
    /// The emitted type node the binding references; `None` for a clock
    /// entry, which has no node (FR-367 "Member entries").
    pub type_node: Option<CheckedNodeId>,
    /// The checked field type after presence handling; `None` exactly for a
    /// clock entry.
    pub value_type: Option<filament_exact::ValueType>,
    /// The FSpec FR-789 rendering of a clock entry's type; `None` for a data
    /// entry.
    pub member_type: Option<Box<str>>,
    /// The collection layers of a clock entry, outermost first.
    pub collections: Vec<filament_contract_model::SelectedClockCollectionLayer>,
}

/// The FR-531 member facts retained for each source-object member while its
/// IR witness is reduced to name, target node and optionality. A source-object
/// identity row constructor needs these exact checked facts to write
/// `identities.json` without rebuilding member identity from display text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectMemberFacts {
    /// The exact original declaration identity of the field.
    pub original_member_identity: Box<str>,
    /// The admitted member name.
    pub admitted_name: Box<str>,
    /// The field's checked required/optional presence.
    pub presence: filament_exact::Presence,
    /// The field's checked original value type; `None` for a clock entry,
    /// which has no Exact value type.
    pub value_type: Option<filament_exact::ValueType>,
}

/// One operation a source object type itself declares, as its FR-569
/// "Source-object identity rows" `operations` entry carries it. The IR row
/// type has no operations member, so these ride beside the rows, aligned
/// one-for-one with them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectOperationFacts {
    /// The operation's source identity, `<type>::<operation>`.
    pub identity: Box<str>,
    /// Whether the operation is a query: it has a result and an empty effect.
    pub query: bool,
}

/// One model-owned enum (a variant type of a selected domain model)'s checked
/// variant shape, joined to the final emitted declaration and case nodes
/// (FR-092 "Model enum shape rows"). It carries the checker's
/// [`filament_exact::EnumShape`] and each case's [`filament_exact::VariantId`] with
/// the original model identities, and derives no variant from a node key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumShapeRow {
    /// The variant type declaration's emitted node.
    pub structural_node: CheckedNodeId,
    /// The checked declaration's key, which every enum type of it carries.
    pub node_key: NodeKey,
    /// The selected domain model document.
    pub selected_document: Box<str>,
    /// The declaration's original IR identity in that document.
    pub original_identity: Box<str>,
    /// The checked shape: the ordered flag and the canonical variant sequence.
    pub shape: filament_exact::EnumShape,
    /// Every case in the shape's canonical order.
    pub cases: Vec<SelectedModelEnumShapeCaseRow>,
}

/// One case of a [`SelectedModelEnumShapeRow`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumShapeCaseRow {
    /// The selected case label.
    pub case: Box<str>,
    /// The case's emitted member node.
    pub structural_node: CheckedNodeId,
    /// The case's checked member key.
    pub member_key: NodeKey,
    /// The case's original IR identity in the selected document.
    pub member_original_identity: Box<str>,
    /// The checked variant the shape holds at this case's rank.
    pub variant: filament_exact::VariantId,
}

/// One collection type node the package carries, paired with the checker's
/// collection type (FR-092 "Source collection rows"). A collection is
/// anonymous, so the row has a node and no declaration or source owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceCollectionRow {
    /// The collection type's emitted node: the `collection_bounds` domain of a
    /// bounded collection, otherwise the collection composite node itself.
    pub structural_node: CheckedNodeId,
    /// The emitted collection composite node holding the element reference.
    pub base_node: CheckedNodeId,
    /// The emitted element type node the base references; a map's value
    /// type node.
    pub element_node: CheckedNodeId,
    /// A map's emitted key type node, which the base references before the
    /// value; `None` for every other collection.
    pub key_node: Option<CheckedNodeId>,
    /// The checker's `ValueType::Collection` or `ValueType::Map`, kind,
    /// element and bound included.
    pub value_type: filament_exact::ValueType,
}

/// The emitted package and the nodes it omits.
#[derive(Clone)]
pub struct Emission {
    /// The v2 bytes and their manifest package name.
    pub(crate) package: EmittedPackage,
    /// The FR-001 identity of the source whose checked graph produced these bytes.
    pub(crate) artifact_identity: RawSourceRef,
    /// Every node of the checked graph the wire omits, and every
    /// `claim`/`value_validity` record node omitted with its application,
    /// ascending by node id.
    pub(crate) omitted: Vec<OmittedNode>,
    /// The lock's required features: the evidence IR's reader needs when
    /// these bytes are read back as a dependency's import view (ADR-015 D-1
    /// step 6).
    pub(crate) evidence: CheckedPackageEvidence,
    /// FR-322's feature-level report retained as typed data for inspection.
    pub(crate) capability_report: Vec<CheckedCapability>,
    /// The exact source correspondence emitted with these package bytes.
    pub(crate) source_map: Arc<PackageSourceMap>,
    /// FSL's selected model-operation witnesses, keyed by the admitted anchor
    /// identities written in these bytes.
    pub(crate) selected_operation_member_rows:
        Vec<filament_contract_model::SelectedOperationMemberRow>,
    /// FSL-stage tuple identities keyed by admitted model tuple nodes.
    pub(crate) selected_tuple_declaration_rows:
        Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    /// FSL-stage source-unit identities keyed by admitted source unit nodes.
    pub(crate) selected_source_unit_rows: Vec<filament_contract_model::SelectedSourceUnitRow>,
    /// FSL-stage identities for selected model-owned enum declarations/cases.
    pub(crate) selected_model_enum_declaration_rows:
        Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    pub(crate) selected_model_enum_member_rows:
        Vec<filament_contract_model::SelectedModelEnumMemberRow>,
    /// FSL-stage identities for emitted source-owned enum declarations and
    /// their cases (FR-092 "Source enum identity rows").
    pub(crate) selected_enum_declaration_rows:
        Vec<filament_contract_model::SelectedEnumDeclarationRow>,
    pub(crate) selected_enum_member_rows: Vec<filament_contract_model::SelectedEnumMemberRow>,
    /// FSL-stage identities for emitted source-owned unions: declaration,
    /// sealed members and ordered payload nodes (FR-092 "Source union
    /// identity rows").
    pub(crate) selected_source_union_rows: Vec<filament_contract_model::SelectedSourceUnionRow>,
    /// FSL-stage declaration witnesses for emitted source-owned records
    /// (FR-092 "Source record identity rows").
    pub(crate) selected_source_record_rows: Vec<SelectedSourceRecordRow>,
    /// FSL-stage source-object witnesses joined to their emitted nodes
    /// (FR-569).
    pub(crate) selected_source_object_rows: Vec<filament_contract_model::SelectedSourceObjectRow>,
    /// Full FR-531 source-record-shaped member witnesses aligned with source
    /// object rows and their members.
    pub(crate) source_object_member_facts: Vec<Vec<SourceObjectMemberFacts>>,
    /// The operations each source-object row's type declares, aligned with
    /// `selected_source_object_rows`.
    pub(crate) source_object_operations: Vec<Vec<SourceObjectOperationFacts>>,
    /// FSL-stage source-operation witnesses joined to emitted anchors
    /// (FR-390).
    pub(crate) selected_source_operation_rows:
        Vec<filament_contract_model::SelectedSourceOperationRow>,
    /// FSL-stage declaration and ordered position witnesses for emitted
    /// source-owned tuples (FR-092 "Source tuple identity rows").
    pub(crate) selected_source_tuple_rows: Vec<filament_contract_model::SelectedSourceTupleRow>,
    /// FSL-stage checked variant shapes of emitted model-owned enums.
    pub(crate) selected_model_enum_shape_rows: Vec<SelectedModelEnumShapeRow>,
    /// FSL-stage witnesses of emitted model-owned unions: case ranks,
    /// authored positions, sealed members and payload nodes.
    pub(crate) selected_model_union_rows: Vec<filament_contract_model::SelectedModelUnionRow>,
    /// FSL-stage collection type facts for emitted collection nodes.
    pub(crate) selected_source_collection_rows: Vec<SelectedSourceCollectionRow>,
    /// The checking stage's selected model declaration rows (record, object,
    /// declared unit), retained from the acquisition these bytes were
    /// emitted from. A collection type is structural and has no declaration row.
    pub(crate) selected_exact_declaration_rows:
        Vec<filament_contract_model::SelectedExactDeclarationRow>,
    /// The checking stage's selected record-field rows, retained from the same
    /// acquisition.
    pub(crate) selected_exact_field_rows: Vec<filament_contract_model::SelectedExactFieldRow>,
    /// Exact FSL identity witnesses for emitted equality occurrences.
    // Final-emission producer membership, computed before budgeted materialization.
    identity_row_selection: identity_rows::IdentityRowSelection,
    pub(crate) equality_producer_identity_rows: Vec<EqualityProducerEmissionRow>,
    /// Per-fact equality witnesses joined to final structural node ids.
    pub(crate) equality_fact_witness_rows: Vec<EqualityFactWitnessRow>,
    /// The node count and function check modes read from the typed graph
    /// nodes [`Self::package`] was encoded from. The typed nodes themselves
    /// are not retained beside the bytes.
    pub(crate) retained_nodes: RetainedNodes,
    /// The `temporal_bindings` rows of the checked graph's temporal and
    /// hyper clauses, keyed by the graph's own clause identity.
    pub(crate) temporal_binding_rows: TemporalBindingRows,
    /// The clause references, `profile_selections` and `temporal_bindings`
    /// rows exactly as written into [`Self::package`] (FR-337).
    pub(crate) temporal_rows: TemporalRows,
}

/// One declaration of a checked temporal clause as the emitter wrote it
/// (FR-337): the id the emitted bytes assign its node, its claim occurrence
/// ordinal, and the position of the clause in the checked graph's temporal
/// clauses. The pair `declaration`, `occurrence` equals a
/// `temporal_clause_names` row of the emitted bytes; no other derivation of
/// the id exists.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClauseRef {
    /// The emitted clause node.
    pub declaration: CheckedNodeId,
    /// The claim occurrence ordinal of this declaration.
    pub occurrence: u64,
    /// The position of the clause in the checked graph's temporal clauses.
    pub clause: usize,
}

/// The temporal rows of an emission, exactly as written (FR-337, FR-515).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TemporalRows {
    clauses: Vec<TemporalClauseRef>,
    profile_selections: Vec<filament_contract_model::CheckedSelection>,
    bindings: Vec<filament_contract_model::TemporalBinding>,
}

impl TemporalRows {
    /// One reference per claim occurrence of every checked temporal clause,
    /// ascending by `declaration` and `occurrence` like the name rows.
    pub fn clauses(&self) -> &[TemporalClauseRef] {
        &self.clauses
    }
    /// The lock's `profile_selections` rows.
    pub fn profile_selections(&self) -> &[filament_contract_model::CheckedSelection] {
        &self.profile_selections
    }

    /// The package's `temporal_bindings` rows, ascending by `declaration`
    /// and `occurrence`; empty when no clause has a clock configuration.
    pub fn bindings(&self) -> &[filament_contract_model::TemporalBinding] {
        &self.bindings
    }
}

/// The `temporal_bindings` rows (FR-050, FR-515) an emission wrote for the
/// checked graph's temporal clauses and hyper clauses. Rows are keyed by the
/// clause's [`NodeKey`], claim occurrence and optional quantified trace, so a
/// reader finds a declaration's row without wire node identities (FR-522
/// "Authentication").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TemporalBindingRows {
    rows: Vec<(NodeKey, filament_contract_model::TemporalBinding)>,
    declarations: Vec<(NodeKey, u64, filament_contract_model::CheckedNodeId)>,
}

impl TemporalBindingRows {
    /// The retained checked clause keys, occurrence ordinals and emitted
    /// declaration identities, borrowed in their original row order.
    ///
    /// Callers with an explicit work allowance can charge each comparison
    /// before searching, without copying or reconstructing this table.
    pub fn declaration_rows(&self) -> &[(NodeKey, u64, filament_contract_model::CheckedNodeId)] {
        &self.declarations
    }

    /// The unscoped row of `declaration`'s claim occurrence `occurrence`,
    /// `None` when it has only per-trace rows or no clock configuration.
    pub fn get(
        &self,
        declaration: &NodeKey,
        occurrence: u64,
    ) -> Option<&filament_contract_model::TemporalBinding> {
        self.rows
            .iter()
            .find(|(key, row)| {
                key == declaration && row.occurrence == occurrence && row.trace.is_none()
            })
            .map(|(_, row)| row)
    }

    /// The row of `declaration`'s claim occurrence `occurrence` for the
    /// quantified `trace`, `None` when that trace has no clock row.
    pub fn get_for_trace(
        &self,
        declaration: &NodeKey,
        occurrence: u64,
        trace: &str,
    ) -> Option<&filament_contract_model::TemporalBinding> {
        self.rows
            .iter()
            .find(|(key, row)| {
                key == declaration
                    && row.occurrence == occurrence
                    && row.trace.as_deref() == Some(trace)
            })
            .map(|(_, row)| row)
    }

    /// The checked-package declaration identity for one exact checked
    /// temporal clause occurrence.
    pub fn declaration(
        &self,
        declaration: &NodeKey,
        occurrence: u64,
    ) -> Option<&filament_contract_model::CheckedNodeId> {
        self.declarations
            .iter()
            .find(|(key, ordinal, _)| key == declaration && *ordinal == occurrence)
            .map(|(_, _, checked)| checked)
    }

    /// The number of keyed rows.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Whether no clause has a row.
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }
}

/// A protocol's result from checked-package emission (FR-383).
#[derive(Clone, Debug, PartialEq)]
pub enum ProtocolEmissionResult {
    /// The declaration emitted its checked clause and owned nodes. The node
    /// records retain structural operand ids, so a sibling protocol cannot
    /// change their bytes by shifting package-level index segments.
    Emitted {
        /// The authored protocol declaration name.
        declaration: String,
        /// The structural identity of the emitted clause.
        clause_key: NodeKey,
        /// The protocol-owned semantic nodes in canonical package order,
        /// with structural operand ids and no package-level index segments.
        nodes: Vec<serde_json::Value>,
    },
    /// The declaration was refused during checking. Independent results are
    /// retained alongside this refusal.
    Refused {
        /// The authored protocol declaration name.
        declaration: String,
        /// The declaration's index in the original source unit.
        source_index: usize,
        /// The span of the declaration's name.
        declaration_span: fsl_foundation::Span,
        /// The first typed refusal attributed to this declaration.
        refusal: fsl_semantics::check::SemanticCheckRefusal,
    },
    /// The protocol could not finish within its shared checking budget.
    Incomplete {
        /// The authored protocol declaration name.
        declaration: String,
        /// The typed S3 work-limit refusal.
        limit: fsl_semantics::check::StageLimitCause,
    },
}

/// The unit-level result of emitting independent protocol results.
#[derive(Clone, Debug, PartialEq)]
pub enum ProtocolEmissionAggregate {
    /// Every protocol declaration emitted successfully.
    Emitted,
    /// At least one protocol was refused; no package is admitted.
    Refused {
        /// The first refused protocol's primary record.
        primary: fsl_semantics::check::SemanticCheckRefusal,
    },
    /// No protocol was refused, but at least one is incomplete.
    Incomplete {
        /// The first incomplete protocol's typed limit.
        primary: fsl_semantics::check::StageLimitCause,
    },
}

/// Per-protocol results and the aggregate emission decision.
#[derive(Clone)]
pub struct ProtocolEmission {
    results: Vec<ProtocolEmissionResult>,
    aggregate: ProtocolEmissionAggregate,
    emission: Option<Emission>,
}

impl ProtocolEmission {
    /// Protocol results in source declaration order.
    pub fn results(&self) -> &[ProtocolEmissionResult] {
        &self.results
    }

    /// The aggregate admission result.
    pub fn aggregate(&self) -> &ProtocolEmissionAggregate {
        &self.aggregate
    }

    /// The package, present only when every protocol result is emitted.
    pub fn emission(&self) -> Option<&Emission> {
        self.emission.as_ref()
    }

    /// One primary diagnostic for each refused protocol, in declaration
    /// order (FR-383 diagnostics rule).
    pub fn diagnostics(
        &self,
    ) -> impl Iterator<Item = &fsl_semantics::check::SemanticCheckRefusal> + '_ {
        self.results.iter().filter_map(|result| match result {
            ProtocolEmissionResult::Emitted { .. } => None,
            ProtocolEmissionResult::Refused { refusal, .. } => Some(refusal),
            ProtocolEmissionResult::Incomplete { .. } => None,
        })
    }

    /// The unit exit code under FR-285's multi-item severity ordering.
    pub fn exit_code(&self) -> u8 {
        Category::most_severe(self.results.iter().map(|result| match result {
            ProtocolEmissionResult::Emitted { .. } => Category::Success.exit_code(),
            ProtocolEmissionResult::Refused { refusal, .. } => {
                refusal.cause.code().category().exit_code()
            }
            ProtocolEmissionResult::Incomplete { .. } => Category::Incomplete.exit_code(),
        }))
        .unwrap_or_else(|| Category::Success.exit_code())
    }
}

/// Debug writes the source map's node keys into the enclosing table, so a
/// package that retains its emission stays linear.
impl DebugWith for Emission {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            package,
            artifact_identity,
            omitted,
            evidence,
            capability_report,
            source_map,
            selected_operation_member_rows,
            selected_tuple_declaration_rows,
            selected_source_unit_rows,
            selected_model_enum_declaration_rows,
            selected_model_enum_member_rows,
            selected_enum_declaration_rows,
            selected_enum_member_rows,
            selected_source_union_rows,
            selected_source_record_rows,
            selected_source_object_rows,
            source_object_member_facts,
            source_object_operations,
            selected_source_operation_rows,
            selected_source_tuple_rows,
            selected_model_enum_shape_rows,
            selected_model_union_rows,
            selected_source_collection_rows,
            selected_exact_declaration_rows,
            selected_exact_field_rows,
            identity_row_selection: _,
            equality_producer_identity_rows,
            equality_fact_witness_rows,
            retained_nodes,
            temporal_binding_rows,
            temporal_rows,
        } = self;
        f.debug_struct("Emission")
            .field("package", package)
            .field("artifact_identity", artifact_identity)
            .field("omitted", omitted)
            .field("evidence", evidence)
            .field("capability_report", capability_report)
            .field("source_map", &With(source_map, table))
            .field(
                "selected_operation_member_rows",
                selected_operation_member_rows,
            )
            .field(
                "selected_tuple_declaration_rows",
                selected_tuple_declaration_rows,
            )
            .field("selected_source_unit_rows", selected_source_unit_rows)
            .field(
                "selected_model_enum_declaration_rows",
                selected_model_enum_declaration_rows,
            )
            .field(
                "selected_model_enum_member_rows",
                selected_model_enum_member_rows,
            )
            .field(
                "selected_enum_declaration_rows",
                selected_enum_declaration_rows,
            )
            .field("selected_enum_member_rows", selected_enum_member_rows)
            .field("selected_source_union_rows", selected_source_union_rows)
            .field("selected_source_record_rows", selected_source_record_rows)
            .field("selected_source_object_rows", selected_source_object_rows)
            .field("source_object_member_facts", source_object_member_facts)
            .field("source_object_operations", source_object_operations)
            .field(
                "selected_source_operation_rows",
                selected_source_operation_rows,
            )
            .field("selected_source_tuple_rows", selected_source_tuple_rows)
            .field(
                "selected_model_enum_shape_rows",
                selected_model_enum_shape_rows,
            )
            .field("selected_model_union_rows", selected_model_union_rows)
            .field(
                "selected_source_collection_rows",
                selected_source_collection_rows,
            )
            .field(
                "selected_exact_declaration_rows",
                selected_exact_declaration_rows,
            )
            .field("selected_exact_field_rows", selected_exact_field_rows)
            .field(
                "equality_producer_identity_rows",
                equality_producer_identity_rows,
            )
            .field("equality_fact_witness_rows", equality_fact_witness_rows)
            .field("wire_node_count", &retained_nodes.node_count)
            .field("temporal_binding_row_count", &temporal_binding_rows.len())
            .field("temporal_rows", temporal_rows)
            .finish()
    }
}

impl std::fmt::Debug for Emission {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        scoped(f, self)
    }
}

/// A producer-side equality fact paired with its exact structural key and
/// final checked id. These rows do not claim that the IR reader admits them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityFactWitnessRow {
    application: NodeKey,
    checked_application: CheckedNodeId,
    occurrence: CheckedOccurrence,
    source_map_entry: CheckedSourceMapEntry,
    structural_key: NodeKey,
    structural_node: CheckedNodeId,
    owner: Option<CheckedNodeOwner>,
    value_type: Option<filament_exact::ValueType>,
    fact: EqualityFactWitness,
    // Derived eligibility in this final emission, not an admission claim. It
    // avoids building a temporary identity index in the budgeted row adapter.
    selected_for_emission: bool,
}

/// The exact producer fact represented by an equality witness row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EqualityFactWitness {
    /// A quantity operand's source or conversion target type.
    OperandType {
        position: usize,
        role: EqualityOperandTypeRole,
    },
    /// A resolved unit paired to its quantity type and role.
    Unit {
        unit_id: filament_exact::UnitId,
        quantity_type: CheckedNodeId,
        operand_position: usize,
        role: EqualityUnitRole,
    },
    /// A dimension declaration's role and stable position within its unit.
    DimensionDeclaration {
        unit_id: filament_exact::UnitId,
        operand_position: usize,
        role: fsl_semantics::check::EqualityDimensionRole,
        ordinal: usize,
    },
    /// An ordered direct dimension term, retaining both structural endpoints.
    DimensionTerm {
        unit_id: filament_exact::UnitId,
        operand_position: usize,
        ordinal: usize,
        base: NodeKey,
        base_node: CheckedNodeId,
        exponent: Box<str>,
    },
    /// An ordered conversion edge, retaining source and target structural IDs.
    ConversionEdge {
        unit_id: filament_exact::UnitId,
        operand_position: usize,
        ordinal: usize,
        target: NodeKey,
        target_node: CheckedNodeId,
        scale: CheckedRational,
        offset: CheckedRational,
    },
    /// A selected Text/Plan operand type and its comparison role.
    TextPlanType {
        position: usize,
        role: EqualityOperandTypeRole,
    },
    /// One selected enum member, joined to its exact source and lowered
    /// declarations and the member's checked-package node.
    EnumMember {
        source_declaration: NodeKey,
        source_declaration_node: CheckedNodeId,
        declaration: NodeKey,
        declaration_node: CheckedNodeId,
        member: NodeKey,
        member_node: CheckedNodeId,
        case: Box<str>,
        ordinal: usize,
        ordered: bool,
    },
}

/// The operand role attached to a retained type identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityOperandTypeRole {
    Source,
    ConversionTarget,
}

/// Why a resolved UnitId is present in this equality's unit table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EqualityUnitRole {
    Source,
    ConversionTarget,
}

/// One equality's FSL producer identities joined to its emitted checked node
/// and exact occurrence. This is in-memory producer data, not wire data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerEmissionRow {
    application: NodeKey,
    checked_node: CheckedNodeId,
    occurrence: CheckedOccurrence,
    location: filament_exact::Location,
    source_map_entry: CheckedSourceMapEntry,
    producer_identity: fsl_semantics::check::EqualityProducerIdentity,
    producer_data: fsl_semantics::check::EqualityProducerData,
}

impl EqualityProducerEmissionRow {
    /// The exact FSL application key retained during lowering.
    pub fn application(&self) -> &NodeKey {
        &self.application
    }

    /// The corresponding checked-package node id produced by the emitter.
    pub fn checked_node(&self) -> &CheckedNodeId {
        &self.checked_node
    }

    /// The emitted checked-package occurrence.
    pub fn occurrence(&self) -> &CheckedOccurrence {
        &self.occurrence
    }

    /// The exact checked structural node occurrence from the source graph.
    pub fn location(&self) -> &filament_exact::Location {
        &self.location
    }

    /// The selected source-map context for this exact emitted occurrence.
    pub fn source_map_entry(&self) -> &CheckedSourceMapEntry {
        &self.source_map_entry
    }

    /// The FSL-owned typed producer identities for this occurrence.
    pub fn producer_identity(&self) -> &fsl_semantics::check::EqualityProducerIdentity {
        &self.producer_identity
    }

    /// The checker's exact equality schedule and typed producer values.
    pub fn producer_data(&self) -> &fsl_semantics::check::EqualityProducerData {
        &self.producer_data
    }
}

impl Emission {
    /// The v2 bytes and their manifest package name.
    pub fn package(&self) -> &EmittedPackage {
        &self.package
    }

    /// The FR-001 source identity under which these package bytes were produced.
    pub fn artifact_identity(&self) -> &RawSourceRef {
        &self.artifact_identity
    }

    /// The `temporal_bindings` rows of the checked graph's clauses, keyed by
    /// clause identity (FR-522). An emission re-encoded from a read package
    /// (timed models, a monitor plan) keys none: the read package's rows are
    /// keyed by wire identity only.
    pub fn temporal_binding_rows(&self) -> &TemporalBindingRows {
        &self.temporal_binding_rows
    }

    /// The emission with `bytes` as its package: how a test presents a
    /// package no emitter produces (FR-515-AC-20, FR-516-AC-32), such as twins
    /// whose occurrence ordinals the emitter would not assign. Every other
    /// member is the emission's own.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn with_package_bytes(mut self, bytes: Vec<u8>) -> Self {
        let identity = self.package.identity().clone();
        self.package = match EmittedPackage::new(&identity.name, &identity.lock, |_| {
            Ok::<_, std::convert::Infallible>(bytes)
        }) {
            Ok(package) => package,
            Err(never) => match never {},
        };
        self
    }

    /// The emission with `clauses` as its clause references: how a test
    /// presents an emission whose references name a clause position the
    /// emitter did not write. Every other member is the emission's own.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn with_temporal_clause_refs(mut self, clauses: Vec<TemporalClauseRef>) -> Self {
        self.temporal_rows.clauses = clauses;
        self
    }

    /// The emission with `profile_selections` as its profile selection rows,
    /// as [`Self::with_temporal_clause_refs`] presents other references.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn with_temporal_profile_selections(
        mut self,
        profile_selections: Vec<filament_contract_model::CheckedSelection>,
    ) -> Self {
        self.temporal_rows.profile_selections = profile_selections;
        self
    }

    /// The emission with `bindings` as its `temporal_bindings` rows, as
    /// [`Self::with_temporal_clause_refs`] presents other references.
    #[cfg(feature = "test-support")]
    #[must_use]
    pub fn with_temporal_bindings(
        mut self,
        bindings: Vec<filament_contract_model::TemporalBinding>,
    ) -> Self {
        self.temporal_rows.bindings = bindings;
        self
    }

    /// The temporal clause references, `profile_selections` and
    /// `temporal_bindings` rows as written into [`Self::package`] (FR-337).
    pub fn temporal_rows(&self) -> &TemporalRows {
        &self.temporal_rows
    }

    /// Every node of the checked graph the wire omits, and every
    /// `claim`/`value_validity` record node omitted with its application,
    /// ascending by node id.
    pub fn omitted(&self) -> &[OmittedNode] {
        &self.omitted
    }

    /// The evidence IR's reader needs to read these bytes: the artifacts the
    /// emission compiled against and its required features. A caller that
    /// reads the bytes itself adds the domain package documents.
    pub fn evidence(&self) -> &CheckedPackageEvidence {
        &self.evidence
    }

    /// FSL-stage rows for model-owned operation anchors in this package.
    pub fn selected_operation_member_rows(
        &self,
    ) -> &[filament_contract_model::SelectedOperationMemberRow] {
        &self.selected_operation_member_rows
    }

    /// Selected model tuple identity rows carried by this emission.
    pub fn selected_tuple_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedTupleDeclarationRow] {
        &self.selected_tuple_declaration_rows
    }

    /// Source-owned declared-unit identity rows carried by this emission.
    pub fn selected_source_unit_rows(&self) -> &[filament_contract_model::SelectedSourceUnitRow] {
        &self.selected_source_unit_rows
    }

    /// Selected model enum declaration rows carried by this emission.
    pub fn selected_model_enum_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedModelEnumDeclarationRow] {
        &self.selected_model_enum_declaration_rows
    }

    /// Selected model enum member rows carried by this emission.
    pub fn selected_model_enum_member_rows(
        &self,
    ) -> &[filament_contract_model::SelectedModelEnumMemberRow] {
        &self.selected_model_enum_member_rows
    }

    /// Source-owned enum declaration rows carried by this emission.
    pub fn selected_enum_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedEnumDeclarationRow] {
        &self.selected_enum_declaration_rows
    }

    /// Source-owned enum member rows carried by this emission.
    pub fn selected_enum_member_rows(&self) -> &[filament_contract_model::SelectedEnumMemberRow] {
        &self.selected_enum_member_rows
    }

    /// Source-owned union rows carried by this emission: each names the
    /// emitted union node, its sealed members and their ordered payload nodes.
    pub fn selected_source_union_rows(&self) -> &[filament_contract_model::SelectedSourceUnionRow] {
        &self.selected_source_union_rows
    }

    /// Source-owned record rows carried by this emission, ascending by the
    /// record nodes' keys.
    pub fn selected_source_record_rows(&self) -> &[SelectedSourceRecordRow] {
        &self.selected_source_record_rows
    }

    /// Source-owned object rows carried by this emission.
    pub fn selected_source_object_rows(
        &self,
    ) -> &[filament_contract_model::SelectedSourceObjectRow] {
        &self.selected_source_object_rows
    }

    /// Full FR-531 checked member facts aligned with the selected source-object
    /// rows and their members. These are needed when callers construct
    /// [`crate::ReadIdentityRows`] directly.
    pub fn source_object_member_facts(&self) -> &[Vec<SourceObjectMemberFacts>] {
        &self.source_object_member_facts
    }

    /// The operations each selected source-object row's type declares itself,
    /// aligned with [`Self::selected_source_object_rows`]. Needed when callers
    /// construct [`crate::ReadIdentityRows`] directly.
    pub fn source_object_operations(&self) -> &[Vec<SourceObjectOperationFacts>] {
        &self.source_object_operations
    }

    /// Source-owned operation rows carried by this emission.
    pub fn selected_source_operation_rows(
        &self,
    ) -> &[filament_contract_model::SelectedSourceOperationRow] {
        &self.selected_source_operation_rows
    }

    /// Source-owned tuple rows carried by this emission, ascending by the
    /// tuple nodes' keys: each names the emitted tuple node and its positions
    /// in declaration order with their final type nodes and checked types.
    pub fn selected_source_tuple_rows(&self) -> &[filament_contract_model::SelectedSourceTupleRow] {
        &self.selected_source_tuple_rows
    }

    /// The model-owned enum shape rows (FR-092 "Model enum shape rows"), in
    /// ascending declaration-key order.
    pub fn selected_model_enum_shape_rows(&self) -> &[SelectedModelEnumShapeRow] {
        &self.selected_model_enum_shape_rows
    }

    /// Model-owned union rows carried by this emission: each names the
    /// emitted union node, its cases in canonical order and each case's
    /// payload.
    pub fn selected_model_union_rows(&self) -> &[filament_contract_model::SelectedModelUnionRow] {
        &self.selected_model_union_rows
    }

    /// Collection type rows carried by this emission, ascending by the
    /// collection nodes' keys.
    pub fn selected_source_collection_rows(&self) -> &[SelectedSourceCollectionRow] {
        &self.selected_source_collection_rows
    }

    /// Selected model declaration rows (record, object, declared unit) of the
    /// acquisition these bytes were emitted from.
    pub fn selected_exact_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedExactDeclarationRow] {
        &self.selected_exact_declaration_rows
    }

    /// Selected record-field rows of the acquisition these bytes were emitted
    /// from.
    pub fn selected_exact_field_rows(&self) -> &[filament_contract_model::SelectedExactFieldRow] {
        &self.selected_exact_field_rows
    }

    /// The required identity handoff facts from this final emission. This
    /// preserves original opaque source keys separately from graph references.
    ///
    /// # Errors
    ///
    /// The native typed stage-row refusal when declaration or field claims do
    /// not join the admitted package, or an inline
    /// [`crate::IdentityFileRefusal::Rows`] denial before an unpaid producer copy.
    /// The same caller budget pays the producer inputs, one native join and
    /// the returned owned rows without restoring prior consumption.
    pub fn identity_rows(
        &self,
        package: &CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<crate::ReadIdentityRows, crate::IdentityFileRefusal> {
        self.materialize_identity_rows(package, budget)
    }

    /// The `function` nodes of the emitted graph in node order, each with its
    /// node id as the emitted bytes spell it (operand-slot segments) and its
    /// recorded `check_mode` spelling, taken from the typed nodes these bytes
    /// were encoded from so no reader parses the bytes again. Each id is read
    /// from the node after the operand-slot pass that wrote the bytes, so it
    /// is the one `function_records` reads back from the bytes.
    pub fn function_check_modes(&self) -> &[(CheckedNodeId, Option<&'static str>)] {
        &self.retained_nodes.function_modes
    }

    /// FSL-owned identity rows keyed by equality application and occurrence.
    pub fn equality_producer_identity_rows(&self) -> &[EqualityProducerEmissionRow] {
        &self.equality_producer_identity_rows
    }

    /// Exact producer facts joined to final structural IDs for equality.
    pub fn equality_fact_witness_rows(&self) -> &[EqualityFactWitnessRow] {
        &self.equality_fact_witness_rows
    }

    /// Validates the selected model enum rows against this admitted package.
    pub fn selected_model_enums<'a>(
        &'a self,
        package: &'a filament_contract_model::CheckedPackageV2,
        work_limit: u64,
    ) -> Result<
        filament_contract_model::SelectedModelEnums<'a>,
        filament_contract_model::SelectedModelEnumError,
    > {
        filament_contract_model::SelectedModelEnums::from_stage_rows(
            package,
            self.selected_model_enum_declaration_rows.clone(),
            self.selected_model_enum_member_rows.clone(),
            work_limit,
        )
    }

    /// Validates the operation-member rows against this emission's admitted IR
    /// package, returning a typed refusal for any absent or mismatched row.
    pub fn selected_operation_members<'a>(
        &'a self,
        package: &'a filament_contract_model::CheckedPackageV2,
        work_limit: u64,
    ) -> Result<
        filament_contract_model::SelectedOperationMembers<'a>,
        filament_contract_model::SelectedOperationMemberError,
    > {
        filament_contract_model::SelectedOperationMembers::from_stage_rows(
            package,
            self.selected_operation_member_rows.clone(),
            work_limit,
        )
    }

    /// The FR-322 feature-level capability report, in the emitted order.
    pub fn capability_report(&self) -> &[CheckedCapability] {
        &self.capability_report
    }

    /// The source map emitted with these package bytes.
    pub fn source_map(&self) -> &PackageSourceMap {
        &self.source_map
    }

    /// Share the admitted source map without cloning its package entries.
    pub fn source_map_shared(&self) -> Arc<PackageSourceMap> {
        Arc::clone(&self.source_map)
    }
}

impl EqualityFactWitnessRow {
    /// The exact checked application key retained during lowering.
    pub fn application(&self) -> &NodeKey {
        &self.application
    }

    /// The emitted checked id of the equality application.
    pub fn checked_application(&self) -> &CheckedNodeId {
        &self.checked_application
    }

    /// The exact occurrence of the equality application.
    pub fn occurrence(&self) -> &CheckedOccurrence {
        &self.occurrence
    }

    /// The selected source context for the equality occurrence.
    pub fn source_map_entry(&self) -> &CheckedSourceMapEntry {
        &self.source_map_entry
    }

    /// The structural key of the fact node.
    pub fn structural_key(&self) -> &NodeKey {
        &self.structural_key
    }

    /// The final checked id of the exact fact node.
    pub fn structural_node(&self) -> &CheckedNodeId {
        &self.structural_node
    }

    /// The emitted source/model owner context of the fact node, if present.
    pub fn owner(&self) -> Option<&CheckedNodeOwner> {
        self.owner.as_ref()
    }

    /// The checker's exact static type for this producer row when it names a
    /// typed operand or comparison type.
    pub fn value_type(&self) -> Option<&filament_exact::ValueType> {
        self.value_type.as_ref()
    }

    /// The exact producer fact retained for this row.
    pub fn fact(&self) -> &EqualityFactWitness {
        &self.fact
    }
}

/// IR's closed node family for `tag`. Exhaustive: a new FSL node tag does
/// not compile until it has a v2 arm (ADR-013 C-03).
fn ir_tag(tag: NodeTag) -> CheckedNodeTag {
    match tag {
        NodeTag::ScalarType => CheckedNodeTag::ScalarType,
        NodeTag::CompositeType => CheckedNodeTag::CompositeType,
        NodeTag::BoundedDomain => CheckedNodeTag::BoundedDomain,
        NodeTag::Value => CheckedNodeTag::Value,
        NodeTag::Expression => CheckedNodeTag::Expression,
        NodeTag::Function => CheckedNodeTag::Function,
        NodeTag::Model => CheckedNodeTag::Model,
        NodeTag::Relation => CheckedNodeTag::Relation,
        NodeTag::State => CheckedNodeTag::State,
        NodeTag::Temporal => CheckedNodeTag::Temporal,
        NodeTag::Protocol => CheckedNodeTag::Protocol,
        NodeTag::Claim => CheckedNodeTag::Claim,
        NodeTag::Correspondence => CheckedNodeTag::Correspondence,
        NodeTag::Hybrid => CheckedNodeTag::Hybrid,
        NodeTag::TimedModel => CheckedNodeTag::TimedModel,
        NodeTag::Extension => CheckedNodeTag::Extension,
    }
}

/// The structural V2 identity of a checked key (FR-322 "Operand index
/// segments"): each operand is the operand node's own id, shared where it is
/// named twice. The package writer holds each operand as its index segment.
pub(crate) fn node_id(
    ids: &StructuralIds,
    key: impl std::borrow::Borrow<NodeKey>,
) -> CheckedNodeId {
    ids.id(key.borrow())
}

fn admitted_id(ids: &StructuralIds, reference: &NodeRef) -> Result<CheckedNodeId, EmitRefusal> {
    admitted(reference).map(|key| node_id(ids, key))
}

/// The admitted kernel key `reference` names.
fn admitted(reference: &NodeRef) -> Result<NodeKey, EmitRefusal> {
    reference
        .admitted()
        .cloned()
        .ok_or(EmitRefusal::UnresolvedNodeReference)
}

/// The structural kernel key of an id this emitter built, which holds no
/// index segment, read through the task's key memo. An id read from a
/// package resolves against that package's graph instead
/// ([`fsl_semantics::check::wire_id::WireGraph::key`]).
fn admitted_key(keys: &mut StructuralKeys, id: &CheckedNodeId) -> Result<NodeKey, EmitRefusal> {
    keys.key(id).map_err(|_| EmitRefusal::SourceMapInvariant)
}

/// The Contract IR occurrence `origin` names, as [`emit_checked`] writes it
/// on a node. `None` for a role FR-322 does not name.
pub fn checked_occurrence(origin: &Origin) -> Option<CheckedOccurrence> {
    Some(CheckedOccurrence {
        role: crate::checked_v2::occurrence_role(origin.role().as_str())?,
        ordinal: origin.ordinal(),
    })
}

/// What one node body names: the FR-093 rule 1 and 2 dependencies, the
/// type annotations (literal `type`s and application `result_type`s), and
/// the law definitions of its applications.
#[derive(Default)]
struct BodyNames {
    dependencies: HashSet<NodeKey>,
    annotations: HashSet<NodeKey>,
    laws: Vec<OperationLaw>,
}

impl BodyNames {
    /// Read `body`: its stratified terms have a fixed depth (ADR-030 D-2),
    /// so this is a fixed-depth match over its leaves.
    fn of(body: &BodyTerm) -> Result<Self, EmitRefusal> {
        let mut names = Self::default();
        match body {
            BodyTerm::Application(application) => {
                let operation = &application.operation;
                names
                    .annotations
                    .insert(admitted(&application.result_type)?);
                if let Some(declaration) = operation.member().and_then(Member::declaration) {
                    names.dependencies.insert(declaration.clone());
                }
                // FR-380: the population node a reachability links to.
                if let Some(population) = operation.member().and_then(Member::population) {
                    names.dependencies.insert(population.clone());
                }
                let leaf_laws = operation.leaves().iter().flat_map(|leaf| &leaf.laws);
                names
                    .laws
                    .extend(operation.laws().iter().chain(leaf_laws).cloned());
            }
            // FSpec FR-340: every `modifies` declaration and every
            // `creates`/`deletes` entry is a declared dependency of the
            // frame node, so a reader can join each entry to the node it
            // names among the frame's own `dependencies`.
            BodyTerm::Frame(frame) => {
                for entry in &frame.modifies {
                    names.dependencies.insert(admitted(&entry.declaration())?);
                }
                for node in frame.creates.iter().chain(&frame.deletes) {
                    names.dependencies.insert(admitted(node)?);
                }
            }
            // FSpec FR-451: `dependencies` are exactly the unique set of every
            // `type`, `population` and `context` target of the body.
            BodyTerm::Abstraction(term) => {
                names
                    .dependencies
                    .extend(term.targets().map_err(encoding)?.iter().cloned());
            }
            // FSpec FR-469, FR-490, FR-491: `dependencies` are exactly the
            // unique targets of the form's references.
            BodyTerm::Extension(term) => {
                names
                    .dependencies
                    .extend(term.targets().map_err(encoding)?.iter().cloned());
            }
            BodyTerm::ImplementationGuarantee(term) => {
                names
                    .dependencies
                    .extend(term.targets().map_err(encoding)?.iter().cloned());
            }
            BodyTerm::Composition(term) => {
                names
                    .dependencies
                    .extend(term.targets().map_err(encoding)?.iter().cloned());
            }
            // FSpec FR-322 "Protocol step identity reads": a read depends on the
            // control node it reads; an identity type names no node.
            BodyTerm::StepRead(term) => {
                if let Some(target) = term.target() {
                    names.dependencies.insert(admitted(target)?);
                }
            }
            BodyTerm::Leaf(_) | BodyTerm::Aggregate(_) => {}
        }
        // FSpec FR-322 "The binder link": a `let` depends on its binder node,
        // read by its body or not.
        if let BodyTerm::Application(application) = body {
            for argument in &application.arguments {
                if let MemberTerm::Binding(binding) = argument {
                    if let Some(binder) = &binding.binder {
                        names.dependencies.insert(admitted(binder)?);
                    }
                }
            }
        }
        for leaf in body.leaves() {
            match leaf {
                LeafTerm::Literal { ty, .. } => {
                    names.annotations.insert(admitted(ty)?);
                }
                LeafTerm::Reference { target } => {
                    names.dependencies.insert(admitted(target)?);
                }
                // FR-322-AC-37: a `dependency_reference` is never one of the
                // node's `dependencies`, and names no node of this graph.
                LeafTerm::DependencyReference { .. } => {}
            }
        }
        Ok(names)
    }
}

/// A node's recorded occurrences, each with the location `check` recorded
/// it at.
type Recorded<'g> = Vec<(CheckedOccurrence, RecordedLocation<'g>)>;

/// Parameters and composition members retain their own source regions;
/// expression sites use the expression-location converter. An unlocated
/// member never takes its enclosing declaration's region.
#[derive(Clone)]
enum RecordedLocation<'g> {
    Expression(&'g Location),
    /// A source clause function's `declaration` occurrence (FR-569): where
    /// `check` recorded it, and the region of the declaration it is at.
    Declaration(&'g Location, SourceRegion),
    Parameter(Option<SourceRegion>),
    Captured(SourceRegion),
}

/// One checked node, read for the wire.
struct Candidate<'g> {
    node: &'g SemanticNode,
    source_graph: Option<&'g CheckedGraph>,
    key: NodeKey,
    id: CheckedNodeId,
    tag: CheckedNodeTag,
    semantic_type: CheckedNodeId,
    /// FR-093 rules 1 to 3, ascending by structural node identity.
    dependencies: Vec<CheckedNodeId>,
    /// Every node the written node names: its dependencies, its semantic
    /// type and its body's type annotations. Held by hash: two keys that
    /// share a deep operand chain cost its depth to order, never to hash.
    names: HashSet<NodeKey>,
    laws: Vec<OperationLaw>,
    /// The occurrences `check` recorded for the node, each with the
    /// location it was recorded at.
    occurrences: Recorded<'g>,
    /// The contiguous expression-occurrence range, ordered by ordinal.
    expression_occurrences: std::ops::Range<usize>,
}

impl Candidate<'_> {
    fn expression_region(
        &self,
        ordinal: u64,
        regions: &impl Fn(&Location) -> Option<SourceRegion>,
    ) -> Option<SourceRegion> {
        let expression_occurrences = &self.occurrences[self.expression_occurrences.clone()];
        let index = expression_occurrences
            .binary_search_by_key(&ordinal, |(occurrence, _)| occurrence.ordinal)
            .ok()?;
        match &expression_occurrences[index].1 {
            RecordedLocation::Expression(location) => self
                .source_graph
                .and_then(|graph| graph.region(location))
                .or_else(|| regions(location)),
            RecordedLocation::Declaration(..)
            | RecordedLocation::Parameter(_)
            | RecordedLocation::Captured(_) => None,
        }
    }
}

impl<'g> Candidate<'g> {
    fn of(
        ids: &StructuralIds,
        foreign: &ForeignNodes,
        local: &HashSet<NodeKey>,
        node: &'g SemanticNode,
        occurrences: Recorded<'g>,
    ) -> Result<Self, EmitRefusal> {
        // `recorded_occurrences` preserves the checked occurrence table's
        // role-then-ordinal ordering, so expression entries form one sorted
        // slice. Record its bounds once; each generated row can then find
        // its occurrence in logarithmic time.
        let expression_start = occurrences
            .iter()
            .position(|(occurrence, _)| occurrence.role == CheckedOccurrenceRole::Expression)
            .unwrap_or(occurrences.len());
        let expression_end = occurrences[expression_start..]
            .iter()
            .position(|(occurrence, _)| occurrence.role != CheckedOccurrenceRole::Expression)
            .map_or(occurrences.len(), |offset| expression_start + offset);
        let expression_occurrences = expression_start..expression_end;
        let key = node.key();
        let id = node_id(ids, &key);
        // A self-typed node names itself as its semantic type (FR-322).
        let type_key = node.semantic_type().unwrap_or_else(|| key.clone());
        let semantic_type = node_id(ids, &type_key);
        let BodyNames {
            mut dependencies,
            annotations,
            laws,
        } = BodyNames::of(node.body())?;
        // FSpec FR-464 "owner_model": a protocol clause depends on its exact
        // owner model, besides the nodes its body reaches.
        dependencies.extend(node.owner_model());
        // Rule 3: a `bounded_domain` node depends on the type it bounds.
        if node.node_tag() == NodeTag::BoundedDomain {
            dependencies.insert(type_key.clone());
        }
        // FSpec FR-322-AC-384: a `bounded_quantity` depends on its unit and on
        // the rational type of its exact endpoints.
        if CheckedNodeKind::decode(ir_tag(node.node_tag()), node.semantic_form())
            == Some(CheckedNodeKind::ScalarType(ScalarTypeForm::BoundedQuantity))
        {
            dependencies.extend(annotations.iter().cloned());
        }
        if CheckedNodeKind::decode(ir_tag(node.node_tag()), node.semantic_form())
            == Some(CheckedNodeKind::Value(ValueForm::EnumValue))
        {
            dependencies.insert(type_key.clone());
        }
        if let Some(nominal) = node.nominal_payload() {
            match nominal {
                // An `enum_value` depends on its enumeration declaration.
                NominalPayload::Enum(_) => {}
                NominalPayload::Dimension(dimension) => {
                    dependencies.extend(dimension.terms().iter().map(|(base, _)| base.clone()));
                }
                NominalPayload::Unit(unit) => {
                    dependencies.insert(unit.dimension().clone());
                    dependencies.extend(unit.target().cloned());
                }
                NominalPayload::DimensionEquivalence(equivalence) => {
                    dependencies.extend(equivalence.dimensions().iter().cloned());
                }
            }
        }
        let mut names = dependencies.clone();
        names.extend(annotations);
        names.insert(type_key);
        names.remove(&key);
        // A dependency's node is written as the dependency position of its
        // package, never as a node of this graph; a key this unit holds itself
        // stays its own node, whatever a dependency holds under the same key.
        names.retain(|name| !foreign.holds(name) || local.contains(name));
        // A node has a few dependencies, so sorting them by structural id is
        // cheap; they are rarely deep chains of each other.
        let mut dependencies: Vec<CheckedNodeId> =
            dependencies.iter().map(|key| node_id(ids, key)).collect();
        dependencies.sort_unstable();
        Ok(Self {
            node,
            source_graph: None,
            tag: ir_tag(node.node_tag()),
            key,
            id,
            semantic_type,
            dependencies,
            names,
            laws,
            occurrences,
            expression_occurrences,
        })
    }

    /// Whether `decodes` admits the node's (`node_tag`, `semantic_form`).
    fn form_is_supported(&self, decodes: &dyn Fn(CheckedNodeTag, &str) -> bool) -> bool {
        decodes(self.tag, self.node.semantic_form())
    }

    /// FR-322's declaration rule, as IR applies it: `declaration` is absent
    /// on an `expression`, `relation`, `state`, `temporal` or
    /// `correspondence` node other than `component_composition`, and on a
    /// `value`/`enum_value` node; on eligible nodes it is present exactly
    /// when the node has a `declaration` occurrence.
    #[ix_trace_rs::string_edge]
    #[implements("FR-569-AC-11", "FSpec-FR-322-AC-51")]
    fn declaration_matches_occurrences(&self) -> bool {
        // The `EnumValue` arm is not distinguished by any fixture today:
        // occurrence-recording never attaches a `Declaration`-role
        // occurrence to an enum-value node under current lowering, so
        // `declared` already comes out `false` for one without this arm
        // (SR-758 FND-006 mutation-tested this and found no fixture that
        // depends on it). It is kept because FR-322 states the rule as a
        // property of the node kind, not as a derived fact about today's
        // occurrence-recording: if recording ever starts attaching a
        // `Declaration` occurrence to an enum-value node (for example while
        // building out a future enum-value declaration form), this arm is
        // what keeps that node refused instead of silently accepted.
        let source_population = self.tag == CheckedNodeTag::Relation
            && self.node.semantic_form() == "population"
            && matches!(self.node.owner(), Some(Owner::Source(_)));
        let forced_absent = (matches!(
            self.tag,
            CheckedNodeTag::Expression
                | CheckedNodeTag::Relation
                | CheckedNodeTag::State
                | CheckedNodeTag::Temporal
        ) || (self.tag == CheckedNodeTag::Correspondence
            && self.node.semantic_form() != "component_composition")
            || matches!(
                CheckedNodeKind::decode(self.tag, self.node.semantic_form()),
                Some(CheckedNodeKind::Value(ValueForm::EnumValue))
            ))
            && !source_population;
        let declared = !forced_absent
            && self
                .occurrences
                .iter()
                .any(|(occurrence, _)| occurrence.role == CheckedOccurrenceRole::Declaration);
        declared == self.node.declaration().is_some()
    }

    /// FR-952: the mode a `function` node records, the one its function was
    /// checked under: the declaration index comes from the node's own
    /// `declaration` or `generated` occurrence, which `check` locates at the
    /// function's body. `None` for every other node.
    #[implements("FSpec-FR-322-AC-137")]
    fn function_check_mode(
        &self,
        function_modes: &dyn Fn(
            Option<usize>,
            &NodeKey,
        ) -> Option<filament_semantic_value::checking::CheckMode>,
    ) -> Result<Option<filament_contract_model::CheckMode>, EmitRefusal> {
        use filament_semantic_value::checking::CheckMode as Checked;
        use filament_semantic_value::location::ExpressionOwner;
        if self.node.node_tag() != NodeTag::Function {
            return Ok(None);
        }
        let index = self
            .occurrences
            .iter()
            .filter(|(occurrence, _)| {
                matches!(
                    occurrence.role,
                    CheckedOccurrenceRole::Declaration | CheckedOccurrenceRole::Generated
                )
            })
            .find_map(|(_, location)| match location {
                RecordedLocation::Expression(location)
                | RecordedLocation::Declaration(location, _) => match &location.origin {
                    ExpressionOwner::Body { index, .. } => Some(*index),
                    _ => None,
                },
                RecordedLocation::Parameter(_) | RecordedLocation::Captured(_) => None,
            });
        let mode = match self.source_graph {
            Some(graph) => index
                .and_then(|index| graph.function_check_mode(index))
                .or_else(|| {
                    graph
                        .probabilistic_model()
                        .reward_function_check_mode(&self.key)
                }),
            None => function_modes(index, &self.key),
        }
        .ok_or_else(|| encoding("a function node has no recorded check mode"))?;
        Ok(Some(match mode {
            Checked::Linked => filament_contract_model::CheckMode::Linked,
            Checked::Kernel => filament_contract_model::CheckMode::Kernel,
        }))
    }

    /// The node as FR-322 writes it.
    fn wire_node(
        &self,
        ids: &StructuralIds,
        selected_models: &BTreeSet<&str>,
        function_modes: &dyn Fn(
            Option<usize>,
            &NodeKey,
        ) -> Option<filament_semantic_value::checking::CheckMode>,
    ) -> Result<CheckedSemanticNodeV2, EmitRefusal> {
        let node = self.node;
        let dependencies = match node.nominal_payload() {
            Some(NominalPayload::DimensionEquivalence(equivalence)) => equivalence
                .dimensions()
                .iter()
                .filter(|operand| operand.package() == node.key().package())
                .map(|operand| node_id(ids, operand))
                .collect(),
            _ => self.dependencies.clone(),
        };
        Ok(CheckedSemanticNodeV2 {
            node_id: self.id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: self.tag.as_wire().into(),
            semantic_form: node.semantic_form().into(),
            semantic_type: self.semantic_type.clone(),
            dependencies,
            occurrences: self
                .occurrences
                .iter()
                .map(|(occurrence, _)| occurrence.clone())
                .collect(),
            recursion_group: node
                .recursion()
                .map(|group| {
                    let value = fsl_foundation::node_wire::node_key_to_json(group.anchor())
                        .map_err(encoding)?;
                    let label = serde_json::to_string(&value);
                    fsl_foundation::node_wire::discard_node_json(value);
                    Ok::<std::sync::Arc<str>, EmitRefusal>(label.map_err(encoding)?.into())
                })
                .transpose()?,
            declaration: node.declaration().map(|segments| CheckedDeclaration {
                qualified_name: segments
                    .iter()
                    .map(|segment| segment.as_str().into())
                    .collect(),
            }),
            owner: node.owner().map(wire_owner),
            owner_model: node.owner_model().map(|key| node_id(ids, key)),
            check_mode: self.function_check_mode(function_modes)?,
            body: checked_body(ids, node, self.tag, selected_models)?,
        })
    }
}

/// Convert the checked body grammar to IR's typed term vocabulary.  Every
/// reference is required to have an admitted structural identity here.
fn checked_body(
    ids: &StructuralIds,
    node: &SemanticNode,
    tag: CheckedNodeTag,
    selected_models: &BTreeSet<&str>,
) -> Result<CheckedTerm, EmitRefusal> {
    // A model-owned nominal node's values are read from the selected
    // document: its body is the empty aggregate (FR-322 "Model-owned
    // members"). Other nominal nodes are emitted from their payload.
    if let (Some(nominal), false) = (
        node.nominal_payload(),
        matches!(node.owner(), Some(Owner::Model(_))),
    ) {
        return nominal_term(ids, &node.key(), nominal, selected_models);
    }
    let BodyTerm::Aggregate(aggregate) = node.body() else {
        return checked_term(ids, node.body());
    };
    if CheckedNodeKind::decode(tag, node.semantic_form())
        == Some(CheckedNodeKind::State(StateForm::OperationAnchor))
        && matches!(aggregate.members.last(), Some(MemberTerm::Binding(binding)) if
            binding.name == "execution_point")
    {
        let [context, operation, frame, point] = aggregate.members.as_slice() else {
            return Err(encoding(
                "point-bearing operation-anchor body does not have four members",
            ));
        };
        let MemberTerm::Binding(point) = point else {
            return Err(encoding(
                "operation-anchor execution point is not a binding",
            ));
        };
        let BindingValue::ExecutionPoint(point) = &point.value else {
            return Err(encoding(
                "operation-anchor execution point has no typed point",
            ));
        };
        return Ok(CheckedTerm::OperationAnchorBody(Box::new(
            CheckedOperationAnchorBody {
                members: [
                    member_term(ids, context)?,
                    member_term(ids, operation)?,
                    member_term(ids, frame)?,
                ],
                execution_point: Some(point.point().clone()),
            },
        )));
    }
    checked_term(ids, node.body())
}

fn checked_rational(value: &filament_exact::Rational) -> CheckedRational {
    CheckedRational {
        numerator: value.numerator().to_string().into(),
        denominator: value.denominator().to_string().into(),
    }
}

/// Convert admitted nominal facts without reading an identity back out of a
/// structural key. Enum ordering and conversion factors are payload facts.
fn nominal_term(
    ids: &StructuralIds,
    node: &NodeKey,
    payload: &NominalPayload,
    selected_models: &BTreeSet<&str>,
) -> Result<CheckedTerm, EmitRefusal> {
    let body = match payload {
        NominalPayload::Enum(enumeration) => NominalBody::try_enum(
            enumeration.is_ordered(),
            enumeration
                .members()
                .iter()
                .map(|member| member.as_str().into())
                .collect(),
        ),
        NominalPayload::Dimension(dimension) => {
            let terms: Vec<DimensionTerm> = dimension
                .terms()
                .iter()
                .map(|(base, exponent)| DimensionTerm {
                    dimension_node_id: node_id(ids, base),
                    exponent: exponent.to_string().into(),
                })
                .collect();
            NominalBody::try_dimension(dimension.is_base(), terms)
        }
        NominalPayload::Unit(unit) => NominalBody::try_unit(
            node_id(ids, unit.dimension()),
            unit.target().map(|key| node_id(ids, key)),
            checked_rational(unit.factor()),
            checked_rational(unit.offset()),
        ),
        NominalPayload::DimensionEquivalence(equivalence) => {
            // Foreign package operands are legal only when their package was
            // selected by this checked graph. The IR reader authenticates the
            // reference against the package's admitted model selections.
            let [first, second] = equivalence.dimensions();
            let [first, second] = [first, second].map(|operand| {
                let id = node_id(ids, operand);
                if operand.package() == node.package() {
                    Ok(CheckedDimensionOperand::Local(id))
                } else if selected_models.contains(operand.package()) {
                    let declared = CheckedDeclaredNodeId::try_new(id).map_err(|_| {
                        EmitRefusal::ForeignDimensionOperand {
                            node: Box::new(node_id(ids, node)),
                            operand: Box::new(node_id(ids, operand)),
                        }
                    })?;
                    Ok(CheckedDimensionOperand::Package(CheckedPackageNodeRef {
                        package: operand.package().into(),
                        node: declared,
                    }))
                } else {
                    Err(EmitRefusal::ForeignDimensionOperand {
                        node: Box::new(node_id(ids, node)),
                        operand: Box::new(node_id(ids, operand)),
                    })
                }
            });
            NominalBody::try_dimension_equivalence(
                [first?, second?],
                checked_rational(equivalence.scale()),
            )
        }
    };
    Ok(CheckedTerm::NominalBody(Box::new(body.map_err(encoding)?)))
}

fn checked_term(ids: &StructuralIds, term: &BodyTerm) -> Result<CheckedTerm, EmitRefusal> {
    match term {
        BodyTerm::Leaf(leaf) => leaf_term(ids, leaf),
        BodyTerm::Aggregate(aggregate) => Ok(CheckedTerm::Aggregate {
            members: aggregate
                .members
                .iter()
                .map(|value| member_term(ids, value))
                .collect::<Result<_, _>>()?,
            temporal_profile: aggregate.temporal_profile.map(profile_definition),
        }),
        BodyTerm::Application(application) => {
            let mut arguments = application
                .arguments
                .iter()
                .map(|value| member_term(ids, value))
                .collect::<Result<Vec<_>, _>>()?;
            if application.operator == Operator::ProtocolControl {
                if let Some(Member::ProfileOperator { operator }) = application.operation.member() {
                    reference_sets::order_protocol_sets(operator.as_str(), &mut arguments)?;
                }
            }
            Ok(CheckedTerm::Application {
                operator: application_operator(application.operator),
                operation: operation_term(ids, &application.operation)?,
                result_type: admitted_id(ids, &application.result_type)?,
                arguments,
            })
        }
        BodyTerm::Frame(frame) => frame_term(ids, frame),
        BodyTerm::Abstraction(abstraction) => abstraction_term(ids, abstraction),
        BodyTerm::Extension(extension) => extension_term(ids, extension),
        BodyTerm::ImplementationGuarantee(guarantee) => guarantee_term(ids, guarantee),
        BodyTerm::Composition(composition) => composition_term(ids, composition),
        BodyTerm::StepRead(term) => step_read_term(ids, term),
    }
}

/// FSpec FR-322 "Protocol step identity reads": the `step-read` carrier body,
/// or the `step-identity-type` body of a node with no target.
#[implements("FSpec-FR-322-AC-480")]
fn step_read_term(
    ids: &StructuralIds,
    term: &fsl_semantics::check::StepReadTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    use filament_checked::node::StepIdentityField as Checked;
    Ok(match term.target() {
        Some(target) => CheckedTerm::StepRead {
            field: match term.field() {
                Checked::Message => filament_contract_model::StepIdentityField::Message,
                Checked::Delivery => filament_contract_model::StepIdentityField::Delivery,
                Checked::Effect => filament_contract_model::StepIdentityField::Effect,
            },
            target: admitted_id(ids, target)?,
        },
        None => CheckedTerm::StepIdentityType {
            kind: match term.field() {
                Checked::Message => filament_contract_model::StepIdentityKind::Message,
                Checked::Delivery => filament_contract_model::StepIdentityKind::Delivery,
                Checked::Effect => filament_contract_model::StepIdentityKind::EffectOccurrence,
            },
        },
    })
}

/// FSpec FR-490: the `implementation_guarantee` term.
fn guarantee_term(
    ids: &StructuralIds,
    guarantee: &fsl_semantics::check::ImplementationGuaranteeTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    let progress = guarantee
        .progress()
        .iter()
        .map(|entry| {
            Ok(CheckedGuaranteeProgress {
                context: admitted_id(ids, entry.context())?,
                operation: entry.operation().into(),
                measure: match entry.measure() {
                    MeasureEntry::Decreases(segments) => CheckedGuaranteeMeasure::Decreases(
                        segments
                            .iter()
                            .map(|segment| segment.as_str().into())
                            .collect(),
                    ),
                    MeasureEntry::Bound(count) => CheckedGuaranteeMeasure::Bound(*count),
                },
            })
        })
        .collect::<Result<_, EmitRefusal>>()?;
    Ok(CheckedTerm::ImplementationGuarantee {
        clause: admitted_id(ids, guarantee.clause())?,
        relation: admitted_id(ids, guarantee.relation())?,
        initial: guarantee
            .initial()
            .iter()
            .map(|segment| segment.as_str().into())
            .collect(),
        progress,
        environment: environment_terms(ids, guarantee.environment())?,
    })
}

/// FSpec FR-491: the `component_composition` term. A component's subject and
/// clauses are nodes of a dependency; [`write_index_segments`] names an
/// operand of theirs by its dependency position.
#[implements("FR-530-AC-1", "FR-530-AC-11")]
fn composition_term(
    ids: &StructuralIds,
    composition: &fsl_semantics::check::CompositionTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    let clause = |entry: &fsl_semantics::check::ClauseEntry| {
        Ok(CheckedComponentClause {
            component: entry.component().into(),
            clause: admitted_id(ids, entry.clause())?,
        })
    };
    let premise = |entry: &fsl_semantics::check::PremiseEntry| {
        Ok(CheckedCompositionPremise {
            guarantee: clause(entry.guarantee())?,
            on: clause(entry.on())?,
        })
    };
    Ok(CheckedTerm::ComponentComposition {
        rule: composition.rule().as_str().into(),
        composition_profile: composition
            .composition_profile()
            .map(|profile| CheckedArtifactRef {
                authority: profile.authority().into(),
                identity: profile.identity().into(),
            }),
        components: composition
            .components()
            .iter()
            .map(|entry| {
                Ok(CheckedCompositionComponent {
                    name: entry.name().into(),
                    package: entry.package().into(),
                    subject: admitted_id(ids, entry.subject())?,
                })
            })
            .collect::<Result<_, EmitRefusal>>()?,
        guarantees: composition
            .guarantees()
            .iter()
            .map(clause)
            .collect::<Result<_, EmitRefusal>>()?,
        relies: composition
            .relies()
            .iter()
            .map(premise)
            .collect::<Result<_, EmitRefusal>>()?,
        liveness_dependencies: composition
            .liveness_dependencies()
            .iter()
            .map(premise)
            .collect::<Result<_, EmitRefusal>>()?,
        supplies: composition
            .supplies()
            .iter()
            .map(|entry| {
                fairness_supply(
                    ids,
                    entry.kind(),
                    entry.granularity(),
                    entry.context(),
                    entry.operation(),
                )
            })
            .collect::<Result<_, EmitRefusal>>()?,
        environment: environment_terms(ids, composition.environment())?,
    })
}

/// The `environment` entries of a guarantee or composition body.
fn environment_terms(
    ids: &StructuralIds,
    entries: &[fsl_semantics::check::EnvironmentEntry],
) -> Result<Vec<CheckedEnvironmentEntry>, EmitRefusal> {
    entries
        .iter()
        .map(|entry| {
            Ok(CheckedEnvironmentEntry {
                name: entry.name().into(),
                supplier: entry.supplier().into(),
                supplies: match entry.supplies() {
                    SuppliesEntry::Fairness {
                        kind,
                        granularity,
                        context,
                        operation,
                    } => CheckedEnvironmentSupplies::Fairness(fairness_supply(
                        ids,
                        kind,
                        granularity,
                        context,
                        operation,
                    )?),
                    SuppliesEntry::Assumption(node) => {
                        CheckedEnvironmentSupplies::Assumption(admitted_id(ids, node)?)
                    }
                },
            })
        })
        .collect()
}

/// One scheduling constraint, its `kind` and `granularity` read from their
/// spellings.
#[string_edge]
fn fairness_supply(
    ids: &StructuralIds,
    kind: &str,
    granularity: &str,
    context: &NodeRef,
    operation: &str,
) -> Result<CheckedFairnessSupply, EmitRefusal> {
    Ok(CheckedFairnessSupply {
        kind: match kind {
            "weak" => CheckedFairnessKind::Weak,
            "strong" => CheckedFairnessKind::Strong,
            other => return Err(encoding(format!("fairness kind {other:?}"))),
        },
        granularity: match granularity {
            "whole" => CheckedFairnessGranularity::Whole,
            "each" => CheckedFairnessGranularity::Each,
            other => return Err(encoding(format!("fairness granularity {other:?}"))),
        },
        context: admitted_id(ids, context)?,
        operation: operation.into(),
    })
}

/// FSpec FR-469: `{term: "extension_form", definition, node_kind, clauses}`,
/// each clause a `binding` of the clause name to a `reference` to the node of
/// its checked value.
fn extension_term(
    ids: &StructuralIds,
    extension: &fsl_semantics::check::ExtensionTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::ExtensionForm {
        definition: CheckedArtifactRef {
            authority: extension.definition().authority().into(),
            identity: extension.definition().identity().into(),
        },
        node_kind: extension.node_kind().into(),
        clauses: extension
            .clauses()
            .iter()
            .map(|clause| {
                Ok(CheckedTerm::Binding {
                    name: clause.name().into(),
                    binder: None,
                    value: Box::new(CheckedTerm::Reference {
                        target: admitted_id(ids, clause.value())?,
                    }),
                })
            })
            .collect::<Result<_, EmitRefusal>>()?,
    })
}

#[implements("FR-093-AC-19")]
fn leaf_term(ids: &StructuralIds, leaf: &LeafTerm) -> Result<CheckedTerm, EmitRefusal> {
    Ok(match leaf {
        LeafTerm::Literal { ty, value } => literal_value(admitted_id(ids, ty)?, value)?,
        LeafTerm::Reference { target } => CheckedTerm::Reference {
            target: admitted_id(ids, target)?,
        },
        LeafTerm::DependencyReference { node } => {
            let key = node
                .admitted()
                .ok_or(EmitRefusal::UnresolvedNodeReference)?;
            CheckedTerm::DependencyReference {
                package: key.view().package().into(),
                node: node_id(ids, key),
            }
        }
    })
}

fn group_term(ids: &StructuralIds, group: &GroupTerm) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Aggregate {
        members: group
            .members
            .iter()
            .map(|member| match member {
                GroupMember::Leaf(leaf) => leaf_term(ids, leaf),
                GroupMember::Binding(binding) => Ok(CheckedTerm::Binding {
                    name: binding.name.as_str().into(),
                    binder: None,
                    value: Box::new(leaf_term(ids, &binding.value)?),
                }),
            })
            .collect::<Result<_, _>>()?,
        temporal_profile: None,
    })
}

fn tuple_term(ids: &StructuralIds, tuple: &TupleTerm) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Aggregate {
        members: tuple
            .members
            .iter()
            .map(|member| match member {
                TupleMember::Leaf(leaf) => leaf_term(ids, leaf),
                TupleMember::Group(group) => group_term(ids, group),
            })
            .collect::<Result<_, _>>()?,
        temporal_profile: None,
    })
}

/// Builds a [`MemberTerm`]'s checked term bottom-up. Only a binding whose
/// value is an aggregate has nested members; every other member is a leaf of
/// the walk.
struct MemberFold<'i, 't> {
    ids: &'i StructuralIds,
    members: PhantomData<&'t MemberTerm>,
}

impl<'t> fsl_foundation::walk::Fold for MemberFold<'_, 't> {
    type Node = &'t MemberTerm;
    /// The binding whose aggregate value the open node is building.
    type Frame = &'t Binding<BindingValue>;
    type Out = CheckedTerm;
    type Err = EmitRefusal;

    fn enter(
        &mut self,
        member: &'t MemberTerm,
        kids: &mut fsl_foundation::walk::Kids<'_, '_, &'t MemberTerm>,
    ) -> Result<fsl_foundation::walk::Entered<Self::Frame, CheckedTerm>, EmitRefusal> {
        use fsl_foundation::walk::Entered;
        let ids = self.ids;
        Ok(match member {
            MemberTerm::Leaf(leaf) => Entered::Done(leaf_term(ids, leaf)?),
            MemberTerm::Group(group) => Entered::Done(group_term(ids, group)?),
            MemberTerm::Binding(binding) => {
                let value = match &binding.value {
                    BindingValue::Leaf(leaf) => leaf_term(ids, leaf)?,
                    BindingValue::Group(group) => group_term(ids, group)?,
                    BindingValue::Tuple(tuple) => tuple_term(ids, tuple)?,
                    BindingValue::Aggregate(aggregate) => {
                        kids.extend(aggregate.members.iter());
                        return Ok(Entered::Open(binding));
                    }
                    BindingValue::ExecutionPoint(_) => {
                        return Err(encoding(
                            "execution point appears outside operation-anchor body",
                        ));
                    }
                };
                Entered::Done(checked_binding(ids, binding, value)?)
            }
        })
    }

    fn exit(
        &mut self,
        binding: &'t Binding<BindingValue>,
        members: &mut [CheckedTerm],
    ) -> Result<CheckedTerm, EmitRefusal> {
        let aggregate = CheckedTerm::Aggregate {
            members: members
                .iter_mut()
                .map(|member| core::mem::replace(member, CheckedTerm::aggregate(Vec::new())))
                .collect(),
            temporal_profile: None,
        };
        checked_binding(self.ids, binding, aggregate)
    }
}

/// `binding` as a checked binding of the already built `value`.
fn checked_binding(
    ids: &StructuralIds,
    binding: &Binding<BindingValue>,
    value: CheckedTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Binding {
        name: binding.name.as_str().into(),
        binder: binding
            .binder
            .as_ref()
            .map(|binder| admitted_id(ids, binder))
            .transpose()?,
        value: Box::new(value),
    })
}

fn member_term(ids: &StructuralIds, member: &MemberTerm) -> Result<CheckedTerm, EmitRefusal> {
    fsl_foundation::walk::fold(
        &mut MemberFold {
            ids,
            members: PhantomData,
        },
        member,
    )
}

#[implements("FR-093-AC-19")]
fn literal_value(type_id: CheckedNodeId, value: &LiteralValue) -> Result<CheckedTerm, EmitRefusal> {
    use serde_json::json;
    fn rational(value: &filament_exact::Rational) -> String {
        if value.is_integer() {
            value.numerator().to_string()
        } else {
            format!("{}/{}", value.numerator(), value.denominator())
        }
    }
    let (value_kind, value) = match value {
        LiteralValue::Boolean(value) => (LiteralKind::Boolean, json!(value)),
        LiteralValue::Integer(value) => (LiteralKind::Integer, json!(value.to_string())),
        LiteralValue::Count(value) => (LiteralKind::Integer, json!(value)),
        LiteralValue::Rational(value) => (LiteralKind::Rational, json!(rational(value))),
        LiteralValue::Decimal(value) => (LiteralKind::Decimal, json!(value)),
        LiteralValue::Float32Bits(value) => {
            (LiteralKind::Float32Bits, json!(format!("{value:08x}")))
        }
        LiteralValue::Float64Bits(value) => {
            (LiteralKind::Float64Bits, json!(format!("{value:016x}")))
        }
        LiteralValue::Quantity(value) => (LiteralKind::Quantity, json!(rational(value))),
        LiteralValue::ClockBound(value) => (LiteralKind::Quantity, json!(quantity_spelling(value))),
        LiteralValue::Text(value) => (LiteralKind::Text, json!(value)),
        LiteralValue::String(value) => (LiteralKind::String, json!(value)),
        LiteralValue::Reference(value) => (LiteralKind::Reference, json!(value)),
        LiteralValue::Uuid(value) => (LiteralKind::Uuid, json!(value.to_string())),
        LiteralValue::Timestamp(value) => (LiteralKind::Timestamp, json!(value.to_string())),
        LiteralValue::Bytes(value) => {
            return Ok(CheckedTerm::literal_bytes(type_id, value.as_str()));
        }
        LiteralValue::JsonObject(value) => {
            return Ok(CheckedTerm::literal_json_object(type_id, value.as_str()));
        }
        LiteralValue::None => (LiteralKind::None, serde_json::Value::Null),
        LiteralValue::Enum(value) => (LiteralKind::Enum, json!(value)),
    };
    Ok(CheckedTerm::Literal {
        type_id,
        value_kind,
        value: checked_literal_json(&value)?,
    })
}

fn application_operator(operator: Operator) -> ApplicationOperator {
    match operator {
        Operator::Call => ApplicationOperator::Call,
        Operator::Unary => ApplicationOperator::Unary,
        Operator::Binary => ApplicationOperator::Binary,
        Operator::Conditional => ApplicationOperator::Conditional,
        Operator::Let => ApplicationOperator::Let,
        Operator::Quantify => ApplicationOperator::Quantify,
        Operator::Collection => ApplicationOperator::Collection,
        Operator::Query => ApplicationOperator::Query,
        Operator::Convert => ApplicationOperator::Convert,
        Operator::Pre => ApplicationOperator::Pre,
        Operator::Present => ApplicationOperator::Present,
        Operator::Value => ApplicationOperator::Value,
        Operator::Deref => ApplicationOperator::Deref,
        Operator::PlaceRef => ApplicationOperator::PlaceRef,
        Operator::Slots => ApplicationOperator::Slots,
        Operator::Reaches => ApplicationOperator::Reaches,
        Operator::Temporal => ApplicationOperator::Temporal,
        Operator::TemporalFormula => ApplicationOperator::TemporalFormula,
        Operator::TemporalFairness => ApplicationOperator::TemporalFairness,
        Operator::ProtocolControl => ApplicationOperator::ProtocolControl,
        Operator::StateTransition => ApplicationOperator::StateTransition,
        Operator::StateClause => ApplicationOperator::StateClause,
        Operator::Claim => ApplicationOperator::Claim,
        Operator::Case => ApplicationOperator::Case,
    }
}

/// Contract IR FR-038-AC-644: the operation of an application, written from the typed
/// form and read back through the IR's strict reader.
#[implements("IR-FR-038-AC-644")]
fn operation_term(
    ids: &StructuralIds,
    operation: &fsl_semantics::check::Operation,
) -> Result<filament_contract_model::CheckedApplicationOperation, EmitRefusal> {
    use filament_contract_model as ir;
    let laws = |laws: &[OperationLaw]| -> Result<Vec<ir::CheckedOperationLaw>, EmitRefusal> {
        laws.iter()
            .map(|law| {
                Ok(ir::CheckedOperationLaw {
                    role: ir::LawRole::from_wire(law.role.as_str()).ok_or_else(|| {
                        encoding("an operation law role is outside the IR vocabulary")
                    })?,
                    definition: ir::CheckedArtifactRef {
                        authority: law.definition.authority.as_str().into(),
                        identity: law.definition.identity.as_str().into(),
                    },
                })
            })
            .collect()
    };
    let mode = |mode: Option<&fsl_semantics::check::OperationMode>| {
        mode.map(|mode| {
            let (kind, value) = match mode {
                fsl_semantics::check::OperationMode::Rounding(value) => {
                    ("rounding", value.as_str())
                }
                fsl_semantics::check::OperationMode::TextProfile(value) => {
                    ("text_profile", value.as_str())
                }
                fsl_semantics::check::OperationMode::Absence(value) => ("absence", value.as_str()),
            };
            Ok::<_, EmitRefusal>(ir::CheckedOperationMode {
                kind: ir::OperationModeKind::from_wire(kind).ok_or_else(|| {
                    encoding("an operation mode kind is outside the IR vocabulary")
                })?,
                value: value.into(),
            })
        })
        .transpose()
    };
    let leaves = operation
        .leaves()
        .iter()
        .map(|leaf| {
            let path = leaf
                .path
                .iter()
                .map(|segment| match segment {
                    fsl_semantics::check::LeafSegment::Field(name) => {
                        format!("field:{}", name.as_str()).into()
                    }
                    fsl_semantics::check::LeafSegment::Position(position) => {
                        format!("position:{position}").into()
                    }
                    fsl_semantics::check::LeafSegment::Inner => "inner".into(),
                    fsl_semantics::check::LeafSegment::Member(name) => {
                        format!("member:{}", name.as_str()).into()
                    }
                    fsl_semantics::check::LeafSegment::Recursion(depth) => {
                        format!("recursion:{depth}").into()
                    }
                })
                .collect::<Vec<Box<str>>>();
            Ok(ir::CheckedOperationLeaf {
                path,
                laws: laws(&leaf.laws)?,
                mode: mode(leaf.mode.as_ref())?,
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let (member, execution_point) = match operation.member() {
        Some(value) => {
            let (member, point) = member_value(ids, value)?;
            (Some(member), point)
        }
        None => (None, None),
    };
    ir::CheckedApplicationOperation::from_form(&ir::CheckedApplicationOperationForm {
        identity: operation.identity().into(),
        laws: laws(operation.laws())?,
        mode: mode(operation.mode())?,
        member,
        execution_point,
        leaves,
    })
    .map_err(encoding)
}

/// The typed member of an operation, with the state clause's execution point
/// that the wire writes inside the member (IR FR-038-AC-644; FR-105-AC-12 for
/// the point).
#[implements("IR-FR-038-AC-644", "FR-105-AC-12")]
#[implements("FR-212-AC-3")]
#[implements("FSpec-FR-828-AC-1", "FSpec-FR-828-AC-9", "FSpec-FR-322-AC-482")]
fn member_value(
    ids: &StructuralIds,
    member: &Member,
) -> Result<
    (
        filament_contract_model::CheckedOperationMember,
        Option<filament_contract_model::ExecutionPoint>,
    ),
    EmitRefusal,
> {
    use filament_contract_model as ir;
    let integer = |value: u64| filament_exact::Integer::from(value);
    let rational = |value: &filament_exact::Rational| ir::CheckedOperationRational {
        numerator: value.numerator().clone(),
        denominator: value.denominator().clone(),
    };
    let end = |closed: bool| {
        if closed {
            ir::CheckedIntervalEnd::Closed
        } else {
            ir::CheckedIntervalEnd::Open
        }
    };
    let mut point = None;
    let typed = match member {
        Member::Field {
            declaration,
            name,
            explicit_deref,
            population,
        } => ir::CheckedOperationMember::Field {
            declaration: node_id(ids, declaration),
            name: name.as_str().into(),
            read_form: explicit_deref.map(|explicit| {
                if explicit {
                    ir::CheckedFieldReadForm::ExplicitDeref
                } else {
                    ir::CheckedFieldReadForm::Bare
                }
            }),
            population: population
                .as_ref()
                .map(|population| node_id(ids, population)),
        },
        Member::Position {
            declaration,
            position,
        } => ir::CheckedOperationMember::Position {
            declaration: node_id(ids, declaration),
            position: integer(*position),
        },
        Member::StepIdentityComponent { name } => {
            ir::CheckedOperationMember::StepIdentityComponent {
                name: name.as_str().into(),
            }
        }
        Member::Element { declaration } => ir::CheckedOperationMember::Element {
            declaration: node_id(ids, declaration),
        },
        Member::RelationshipEnd {
            declaration,
            name,
            destination_type,
            population,
        } => ir::CheckedOperationMember::RelationshipEnd {
            declaration: node_id(ids, declaration),
            name: name.as_str().into(),
            destination_type: node_id(ids, destination_type),
            population: population
                .as_ref()
                .map(|population| node_id(ids, population)),
        },
        Member::Operation { declaration, name } => ir::CheckedOperationMember::Operation {
            declaration: node_id(ids, declaration),
            name: name.as_str().into(),
        },
        Member::History { declaration, name } => ir::CheckedOperationMember::History {
            declaration: node_id(ids, declaration),
            name: name.as_str().into(),
        },
        Member::TypeArgument { declaration, alias } => ir::CheckedOperationMember::TypeArgument {
            declaration: node_id(ids, declaration),
            alias: alias.as_ref().map(|alias| ir::CheckedTypeArgumentAlias {
                package: alias.package.as_str().into(),
                node: alias.node.as_str().into(),
            }),
        },
        Member::ProfileOperator { operator } => ir::CheckedOperationMember::ProfileOperator {
            operator: Some(operator.as_str().into()),
        },
        Member::StateClause {
            execution_point, ..
        } => {
            let clause = member
                .state_clause_wire_kind()
                .and_then(ir::StateClauseKind::from_wire)
                .ok_or_else(|| encoding("a state clause member has no checked wire kind"))?;
            point = execution_point.as_ref().map(|point| point.point().clone());
            ir::CheckedOperationMember::StateClause { clause }
        }
        Member::TemporalInterval { interval } => ir::CheckedOperationMember::TemporalInterval {
            interval: interval.map(|interval| ir::CheckedOperationInterval::Integer {
                lower: integer(interval.lower()),
                upper: match interval.upper() {
                    filament_semantic_value::bound::TemporalUpper::Finite(value) => {
                        Some(integer(value))
                    }
                    filament_semantic_value::bound::TemporalUpper::Open => None,
                },
            }),
        },
        Member::TimedInterval(timed) => ir::CheckedOperationMember::TemporalInterval {
            interval: Some(ir::CheckedOperationInterval::Timed {
                lower: rational(&timed.lower),
                upper: timed.upper.as_ref().map(rational),
                lower_end: end(timed.lower_closed),
                upper_end: end(timed.upper_closed),
            }),
        },
        Member::Fairness {
            kind,
            granularity,
            target,
        } => ir::CheckedOperationMember::Fairness {
            fairness_kind: match kind {
                filament_semantic_value::fairness::FairnessKind::Weak => {
                    ir::CheckedFairnessKind::Weak
                }
                filament_semantic_value::fairness::FairnessKind::Strong => {
                    ir::CheckedFairnessKind::Strong
                }
            },
            granularity: match granularity {
                filament_semantic_value::fairness::FairnessGranularity::Whole => {
                    ir::CheckedFairnessGranularity::Whole
                }
                filament_semantic_value::fairness::FairnessGranularity::Each => {
                    ir::CheckedFairnessGranularity::Each
                }
            },
            target: match target {
                fsl_semantics::value::FairnessTarget::Operation { declaration, name } => {
                    ir::CheckedFairnessTarget::Operation {
                        declaration: node_id(ids, declaration),
                        name: name.as_str().into(),
                    }
                }
                fsl_semantics::value::FairnessTarget::ProtocolRoot { node } => {
                    ir::CheckedFairnessTarget::ProtocolRoot {
                        node: node_id(ids, admitted(node)?),
                    }
                }
                fsl_semantics::value::FairnessTarget::AttemptNode { node } => {
                    ir::CheckedFairnessTarget::AttemptNode {
                        node: node_id(ids, node),
                    }
                }
                fsl_semantics::value::FairnessTarget::ParallelBranch { parallel, branch } => {
                    ir::CheckedFairnessTarget::ParallelBranch {
                        parallel: node_id(ids, parallel),
                        branch: branch.as_str().into(),
                    }
                }
                fsl_semantics::value::FairnessTarget::CompensationTemplate { node } => {
                    ir::CheckedFairnessTarget::CompensationTemplate {
                        node: node_id(ids, node),
                    }
                }
                fsl_semantics::value::FairnessTarget::HybridTransition { declaration, name } => {
                    ir::CheckedFairnessTarget::HybridTransition {
                        declaration: node_id(ids, declaration),
                        name: name.as_str().into(),
                    }
                }
            },
        },
    };
    Ok((typed, point))
}

/// FR-576: the `operation_bodies` rows of `graph`, sourced from the checked
/// body function of each operation. A body node or declaring node the package
/// does not carry makes the whole member unavailable, as for
/// [`operation_effects_are_carried`]; the rows are never partial.
fn operation_body_rows(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
) -> Option<Vec<OperationBodyRow>> {
    let carried: BTreeSet<&CheckedNodeId> = nodes.iter().map(|node| &node.node_id).collect();
    graph
        .operation_bodies()?
        .iter()
        .map(|row| {
            let body = match row.body {
                None => OperationBody::NoBody,
                Some(index) => {
                    let identity = graph.function_identity_at(index)?;
                    OperationBody::Function {
                        node: emitted_node_ids.get(&identity)?.clone(),
                    }
                }
            };
            let named = match &body {
                OperationBody::Function { node } => carried.contains(node),
                OperationBody::NoBody => true,
            };
            (named && carried.contains(&row.declaring)).then(|| OperationBodyRow {
                document: row.document.as_str().into(),
                declaring: row.declaring.clone(),
                operation: row.operation.as_str().into(),
                body,
            })
        })
        .collect()
}

/// Whether every node an `operation_effects` row names is a node of the
/// package. An omitted node (an unsupported form, or a node naming one) makes
/// the effect unavailable, and a present member must cover every operation, so
/// the whole member is then left out rather than refused by the reader
/// (FR-496).
fn operation_effects_are_carried(
    rows: &[filament_contract_model::CheckedOperationEffectRow],
    nodes: &[CheckedSemanticNodeV2],
) -> bool {
    let carried: BTreeSet<&CheckedNodeId> = nodes.iter().map(|node| &node.node_id).collect();
    rows.iter().all(|row| {
        let modified = row.effect.modifies.iter().map(|entry| match entry {
            CheckedFrameModification::Field { declaration, .. }
            | CheckedFrameModification::Relationship { declaration } => declaration,
        });
        std::iter::once(&row.declaring)
            .chain(modified)
            .chain(&row.effect.creates)
            .chain(&row.effect.deletes)
            .all(|id| carried.contains(id))
    })
}

fn frame_term(ids: &StructuralIds, frame: &FrameTerm) -> Result<CheckedTerm, EmitRefusal> {
    let modifies = frame
        .modifies
        .iter()
        .map(|entry| match entry {
            FrameModifies::Field(field) => Ok(CheckedFrameModification::Field {
                declaration: admitted_id(ids, &field.declaration())?,
                name: field.name().into(),
                scope: match field.scope() {
                    FrameScope::EveryObject => CheckedFieldScope::EveryObject,
                    FrameScope::Receiver => CheckedFieldScope::Receiver,
                },
            }),
            FrameModifies::Relationship(target) => Ok(CheckedFrameModification::Relationship {
                declaration: admitted_id(ids, target)?,
            }),
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let deletes_scoped = frame
        .deletes_scoped
        .iter()
        .map(|entry| match entry {
            FrameDeletesScoped::Receiver => CheckedScopedDeletion::Receiver,
            FrameDeletesScoped::Parameter(name) => CheckedScopedDeletion::Parameter {
                name: name.as_str().into(),
            },
        })
        .collect();
    Ok(CheckedTerm::Frame {
        modifies,
        creates: frame
            .creates
            .iter()
            .map(|reference| admitted_id(ids, reference))
            .collect::<Result<_, _>>()?,
        deletes: frame
            .deletes
            .iter()
            .map(|reference| admitted_id(ids, reference))
            .collect::<Result<_, _>>()?,
        deletes_scoped,
    })
}

fn abstraction_term(
    ids: &StructuralIds,
    abstraction: &fsl_semantics::check::AbstractionTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    let objects = abstraction
        .objects()
        .iter()
        .map(|object| {
            Ok(CheckedAbstractionObject {
                type_id: admitted_id(ids, object.ty())?,
                type_path: object
                    .rust_type()
                    .iter()
                    .map(|part| part.as_str().into())
                    .collect(),
                fields: object
                    .fields()
                    .map(|(name, rust_field)| CheckedAbstractionField {
                        name: name.into(),
                        field_ident: rust_field.into(),
                    })
                    .collect(),
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let populations = abstraction
        .populations()
        .iter()
        .map(|population| {
            Ok(CheckedAbstractionPopulation {
                population: admitted_id(ids, population.population())?,
                collection: population
                    .collection()
                    .iter()
                    .map(|part| part.as_str().into())
                    .collect(),
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let frames = abstraction
        .frames()
        .iter()
        .map(|frame| {
            Ok(CheckedAbstractionFrame {
                context: admitted_id(ids, frame.context())?,
                operation: frame.operation().into(),
                function: frame
                    .function()
                    .iter()
                    .map(|part| part.as_str().into())
                    .collect(),
                receiver: frame.receiver().into(),
                parameters: frame
                    .parameters()
                    .map(|(name, rust_parameter)| CheckedAbstractionParameter {
                        name: name.into(),
                        parameter_ident: rust_parameter.into(),
                    })
                    .collect(),
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    Ok(CheckedTerm::AbstractionRelation {
        objects,
        populations,
        frames,
    })
}

/// A structural node's admitted `owner` as the v2 wire writes it (FR-093).
fn wire_owner(owner: &Owner) -> CheckedNodeOwner {
    match owner {
        Owner::Source(subject) => CheckedNodeOwner::Source {
            authority: subject.authority().into(),
            identity: subject.identity().into(),
        },
        Owner::Model(subject) => CheckedNodeOwner::Model {
            identity: subject.identity().into(),
            node: subject.node().into(),
        },
        Owner::ModelRoot(subject) => CheckedNodeOwner::ModelRoot {
            identity: subject.identity().into(),
        },
    }
}

/// Whether the lock the emitter writes selects the owner `node` joins. A
/// node without a nominal payload (an enum member, a lowering-built unit or
/// dimension aside) joins trivially; a nominal node joins only when its
/// owner is the checked unit's `source`, the one lock entry it can always
/// join, or a model the unit selects (`models`, the identities of its
/// `model_root` nodes) (FR-322).
fn owner_is_locked(node: &SemanticNode, source: &RawSourceRef, models: &BTreeSet<&str>) -> bool {
    if node.nominal_payload().is_none() {
        return !matches!(node.semantic_form(), "dimension" | "unit");
    }
    // The declaring owner the payload retains is the truth; a payload built
    // without one (the timed path) joins by the node's own owner.
    match node.nominal_payload().and_then(NominalPayload::owner) {
        Some(NodeOwner::Model(subject)) => models.contains(subject.identity.as_str()),
        Some(owner) => matches!(
            owner,
            NodeOwner::Source(subject)
                if subject.authority == source.authority() && subject.identity == source.identity()
        ),
        None => match node.owner() {
            Some(Owner::Model(subject)) => models.contains(subject.identity()),
            owner => matches!(
                owner,
                Some(Owner::Source(subject))
                    if subject.authority() == source.authority()
                        && subject.identity() == source.identity()
            ),
        },
    }
}

/// Which candidates the wire omits, and why: an unsupported form, a
/// declaration without its occurrence, a nominal owner the lock does not
/// select, a name outside the graph, and then, transitively, a name of an
/// omitted node. The result is in candidate order.
///
/// Requirement records (FSpec FR-825) join the closure as well, read only
/// when some node is omitted (FR-062 "Packaging is all-or-nothing"). A
/// `value-validity` record belongs to one occurrence in its owner's body:
/// when a node it names other than its owner and application is omitted,
/// its owner is omitted, since that body cannot be written without the
/// occurrence's record. Its application, which several owners' records may
/// share, is omitted only once every record of it has an omitted owner, so a
/// written application always keeps a written record. Any other record's
/// claim node is omitted with a node the record names.
#[implements("FSpec-FR-322-AC-267")]
fn omissions(
    ids: &StructuralIds,
    candidates: &Candidates<'_>,
    source: &RawSourceRef,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    external: &HashSet<NodeKey>,
    models: &BTreeSet<&str>,
    record_names: &dyn Fn() -> Result<
        (
            Vec<value_validity_requirements::RecordNames>,
            value_validity_requirements::GuardRows,
        ),
        EmitRefusal,
    >,
) -> Result<Vec<(usize, OmittedNode)>, EmitRefusal> {
    let mut omitted: Vec<Option<OmissionCause>> = vec![None; candidates.order.len()];
    for (position, candidate) in candidates.values().enumerate() {
        omitted[position] = if candidates.unwritten_clauses.contains(&candidate.key) {
            Some(OmissionCause::NoClauseNode)
        } else if !candidate.form_is_supported(decodes) {
            Some(OmissionCause::UnsupportedForm {
                node_tag: candidate.node.node_tag(),
                semantic_form: candidate.node.semantic_form(),
            })
        } else if !candidate.declaration_matches_occurrences() {
            Some(OmissionCause::DeclarationOccurrenceMismatch)
        } else if !owner_is_locked(candidate.node, source, models) {
            Some(OmissionCause::UnlockedOwner)
        } else {
            // The least absent name: a node names few, and absent ones are
            // rarer still, so ordering them is cheap.
            candidate
                .names
                .iter()
                .filter(|name| !candidates.contains(name) && !external.contains(*name))
                .min()
                .map(|absent| OmissionCause::NamesAbsentNode(node_id(ids, absent)))
        };
    }
    let mut named_by: HashMap<&NodeKey, Vec<usize>> = HashMap::new();
    for (position, candidate) in candidates.values().enumerate() {
        for name in &candidate.names {
            named_by.entry(name).or_default().push(position);
        }
    }
    let mut pending: VecDeque<usize> = (0..omitted.len())
        .filter(|&position| omitted[position].is_some())
        .collect();
    // Each name a record holds, to the node its omission takes with it.
    let mut record_named_by: HashMap<NodeKey, Vec<usize>> = HashMap::new();
    // Each shared application, to the owners of its records; `None` once an
    // owner is no candidate, which is never omitted.
    let mut applications: BTreeMap<usize, Option<Vec<usize>>> = BTreeMap::new();
    // The shared guard rows: each row's children, the records ending at it and
    // the rows that guard each node, so an omitted guard takes the records of
    // its whole subtree with it, each row once.
    let mut row_children: Vec<Vec<usize>> = Vec::new();
    let mut row_targets: Vec<Vec<usize>> = Vec::new();
    let mut rows_guarding: HashMap<NodeKey, Vec<usize>> = HashMap::new();
    if !pending.is_empty() {
        let (records, guard_rows) = record_names()?;
        row_children.resize_with(guard_rows.rows.len(), Vec::new);
        row_targets.resize_with(guard_rows.rows.len(), Vec::new);
        for (row, (parent, guard)) in guard_rows.rows.into_iter().enumerate() {
            if let Some(parent) = parent {
                row_children[parent].push(row);
            }
            rows_guarding.entry(guard).or_default().push(row);
        }
        for record in records {
            let claim = candidates.index.get(&record.claim).copied();
            let target = match &record.owner {
                Some(owner) => {
                    let owner = candidates.index.get(owner).copied();
                    if let Some(application) = claim {
                        let owners = applications.entry(application).or_insert(Some(Vec::new()));
                        match (owners.as_mut(), owner) {
                            (Some(owners), Some(owner)) => owners.push(owner),
                            _ => *owners = None,
                        }
                    }
                    owner
                }
                None => claim,
            };
            let Some(target) = target else {
                continue;
            };
            for name in record.names {
                record_named_by.entry(name).or_default().push(target);
            }
            if let Some(row) = record.guards {
                row_targets[row].push(target);
            }
        }
    }
    let mut row_done = vec![false; row_children.len()];
    loop {
        while let Some(gone) = pending.pop_front() {
            let gone_key = &candidates.order[gone].key;
            for &dependent in named_by
                .get(gone_key)
                .into_iter()
                .chain(record_named_by.get(gone_key))
                .flatten()
            {
                if omitted[dependent].is_none() {
                    omitted[dependent] = Some(OmissionCause::NamesOmittedNode(
                        candidates.order[gone].id.clone(),
                    ));
                    pending.push_back(dependent);
                }
            }
            let mut rows: Vec<usize> = rows_guarding.get(gone_key).cloned().unwrap_or_default();
            while let Some(row) = rows.pop() {
                if std::mem::replace(&mut row_done[row], true) {
                    continue;
                }
                rows.extend(&row_children[row]);
                for &dependent in &row_targets[row] {
                    if omitted[dependent].is_none() {
                        omitted[dependent] = Some(OmissionCause::NamesOmittedNode(
                            candidates.order[gone].id.clone(),
                        ));
                        pending.push_back(dependent);
                    }
                }
            }
        }
        // An application whose every record lost its owner, named by its
        // least omitted owner.
        for (&application, owners) in &applications {
            let Some(owners) = owners else {
                continue;
            };
            if omitted[application].is_some()
                || owners.is_empty()
                || owners.iter().any(|&owner| omitted[owner].is_none())
            {
                continue;
            }
            let owner = owners.iter().min().copied().unwrap_or(application);
            omitted[application] = Some(OmissionCause::NamesOmittedNode(
                candidates.order[owner].id.clone(),
            ));
            pending.push_back(application);
        }
        if pending.is_empty() {
            break;
        }
    }
    Ok(omitted
        .into_iter()
        .enumerate()
        .filter_map(|(position, cause)| {
            cause.map(|cause| {
                let node = candidates.order[position].id.clone();
                (position, OmittedNode { node, cause })
            })
        })
        .collect())
}

/// The role a clause-profile law is selected under in the lock's
/// `profile_selections`, or `None` for a value law, which the lock selects in
/// `definition_selections` (FSpec FR-322).
fn profile_role(role: LawRole) -> Option<CheckedSelectionRole> {
    match role {
        LawRole::TemporalProfile => Some(CheckedSelectionRole::TemporalProfile),
        LawRole::ProtocolProfile => Some(CheckedSelectionRole::ProtocolProfile),
        LawRole::IntegerDivision | LawRole::IeeeProfile | LawRole::TextProfile => None,
    }
}

/// The written nodes' laws: the lock's `profile_selections` rows for the
/// clause-profile laws, each once in first-use order, and the value laws'
/// definitions for `definition_selections`.
fn split_laws(order: &[&Candidate<'_>]) -> (Vec<CheckedSelection>, Vec<DefinitionReference>) {
    let mut profiles: Vec<CheckedSelection> = Vec::new();
    let mut definitions = Vec::new();
    for law in order.iter().flat_map(|candidate| &candidate.laws) {
        match profile_role(law.role) {
            Some(role) => {
                let selection = CheckedSelection {
                    role,
                    definition: artifact(&law.definition),
                };
                if !profiles.contains(&selection) {
                    profiles.push(selection);
                }
            }
            None => definitions.push(law.definition.clone()),
        }
    }
    (profiles, definitions)
}

/// FR-218: a `protocol_reference` carrier whose bound target is no node the
/// wire writes -- absent from the graph, or omitted from it -- refuses the
/// whole emission, never an omission: the reference binds a key, and the key
/// names nothing.
fn stale_protocol_reference(
    ids: &StructuralIds,
    candidates: &Candidates<'_>,
    dropped: &HashSet<usize>,
) -> Result<(), EmitRefusal> {
    for candidate in candidates.values() {
        let node = candidate.node;
        let carrier = CheckedNodeKind::decode(candidate.tag, node.semantic_form())
            == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference));
        if !carrier {
            continue;
        }
        let BodyTerm::Leaf(LeafTerm::Reference { target }) = node.body() else {
            continue;
        };
        let target = admitted(target)?;
        let written = candidates
            .index
            .get(&target)
            .is_some_and(|position| !dropped.contains(position));
        if !written {
            return Err(EmitRefusal::StaleProtocolReference {
                reference: candidate.id.clone(),
                target: node_id(ids, &target),
            });
        }
    }
    Ok(())
}

/// Write every local dependency before the node that names it. Among nodes
/// ready to write, use ascending node id; emit each recursion group together
/// with its members in ascending `Candidate` `NodeKey` order.
fn graph_order<'c, 'g>(kept: &[&'c Candidate<'g>]) -> Vec<&'c Candidate<'g>> {
    let mut recursion_groups: HashMap<NodeKey, Vec<Option<&'c Candidate<'g>>>> = HashMap::new();
    for candidate in kept {
        let Some(recursion) = candidate.node.recursion() else {
            continue;
        };
        let members = recursion_groups
            .entry(recursion.anchor().clone())
            .or_insert_with(|| vec![None; recursion.size()]);
        if let Some(member) = members.get_mut(recursion.ordinal()) {
            *member = Some(*candidate);
        }
    }

    let mut units: Vec<(NodeKey, Vec<&'c Candidate<'g>>)> = Vec::new();
    let mut emitted_groups = HashSet::new();
    for candidate in kept {
        match candidate.node.recursion() {
            None => units.push((candidate.key.clone(), vec![*candidate])),
            Some(recursion) => {
                let group = recursion.anchor().clone();
                if emitted_groups.insert(group.clone()) {
                    if let Some(members) = recursion_groups.remove(&group) {
                        let mut members: Vec<_> = members.into_iter().flatten().collect();
                        members.sort_by(|left, right| left.key.cmp(&right.key));
                        if let Some(first) = members.iter().map(|member| &member.key).min() {
                            units.push((first.clone(), members));
                        }
                    }
                }
            }
        }
    }

    let unit_of: HashMap<NodeKey, usize> = units
        .iter()
        .enumerate()
        .flat_map(|(unit, (_, members))| {
            members.iter().map(move |member| (member.key.clone(), unit))
        })
        .collect();
    let mut dependents = vec![BTreeSet::new(); units.len()];
    let mut incoming = vec![0usize; units.len()];
    for (dependent, (_, members)) in units.iter().enumerate() {
        for member in members {
            for dependency in &member.names {
                let Some(&dependency_unit) = unit_of.get(dependency) else {
                    continue;
                };
                if dependency_unit != dependent && dependents[dependency_unit].insert(dependent) {
                    incoming[dependent] += 1;
                }
            }
        }
    }

    let mut ready: BTreeSet<(NodeKey, usize)> = units
        .iter()
        .enumerate()
        .filter(|(unit, _)| incoming[*unit] == 0)
        .map(|(unit, (key, _))| (key.clone(), unit))
        .collect();
    let mut order = Vec::with_capacity(kept.len());
    while let Some((_, unit)) = ready.pop_first() {
        if let Some((_, members)) = units.get(unit) {
            order.extend(members.iter().copied());
        }
        for dependent in dependents.get(unit).into_iter().flatten() {
            if let Some(count) = incoming.get_mut(*dependent) {
                *count -= 1;
                if *count == 0 {
                    if let Some((key, _)) = units.get(*dependent) {
                        ready.insert((key.clone(), *dependent));
                    }
                }
            }
        }
    }
    if order.len() == kept.len() {
        order
    } else {
        kept.to_vec()
    }
}

/// `reference` as the wire's `DefinitionRef`, `{authority, identity}`.
fn artifact(reference: &DefinitionReference) -> CheckedArtifactRef {
    CheckedArtifactRef {
        authority: reference.authority.as_str().into(),
        identity: reference.identity.as_str().into(),
    }
}

/// `source` as the wire's `RawSourceRef`: authority and identity.
fn source_artifact(source: &RawSourceRef) -> CheckedSourceRef {
    CheckedSourceRef {
        authority: source.authority().into(),
        identity: source.identity().into(),
    }
}

/// The lock's `edition` and `definition_selections` (FR-110 "Lock rows"):
/// the catalog's edition; then the header-selected layers and every layer
/// their `requires` closure names, in the lock's row order, and no layer
/// that requires a selected layer; then the qualification-catalog rows
/// FSpec FR-001 selects for those layers; then the complete-model and
/// complete-temporal lock rows when their layers are selected; then each law
/// definition the bodies name that is not already selected; then each
/// selected extension definition, ascending by `(authority, identity)`.
///
/// A unit whose header selects no layer selects the `always` rows: the
/// lock's `without_layer` rows are for a unit that selects layers none of
/// which is `filament.value.complete/v1`.
fn catalog_selections(
    layers: &[HeaderLayer],
    laws: &[DefinitionReference],
    extensions: &[filament_semantic_value::selection::DefinitionRef],
) -> (CheckedSelection, Vec<CheckedArtifactRef>) {
    // A law's `DefinitionRef` is also part of the application-node keys that
    // name the law.
    let edition = CheckedSelection {
        role: CheckedSelectionRole::Edition,
        definition: artifact(&DefinitionRole::Edition.reference()),
    };
    let closure = HeaderLayer::closure(layers);
    let qualification = if layers.is_empty() {
        fsl_semantics::value::always_roles()
    } else {
        fsl_semantics::value::qualification_roles(&closure)
    };
    let selected = closure
        .iter()
        .map(|layer| layer.reference())
        .chain(
            qualification
                .iter()
                .filter(|role| **role != DefinitionRole::Edition)
                .map(|role| role.reference()),
        )
        // FR-361 item 3: the complete-model lock's `package_selection.always`
        // rows, for a unit whose layers hold the model layer.
        .chain(
            closure
                .contains(&HeaderLayer::ModelComplete)
                .then(|| ModelRole::ALL.into_iter().map(ModelRole::reference))
                .into_iter()
                .flatten(),
        )
        .chain(
            closure
                .contains(&HeaderLayer::TemporalComplete)
                .then(|| TemporalRole::ALL.into_iter().map(TemporalRole::reference))
                .into_iter()
                .flatten(),
        )
        .chain(laws.iter().cloned())
        // FR-110 "Lock rows" item 3: the extensions, last, already ascending.
        .chain(extensions.iter().map(|extension| DefinitionReference {
            authority: extension.authority().to_owned(),
            identity: extension.identity().to_owned(),
        }));
    let mut definitions: Vec<CheckedArtifactRef> = Vec::new();
    for definition in selected {
        let definition = artifact(&definition);
        if !definitions.contains(&definition) {
            definitions.push(definition);
        }
    }
    (edition, definitions)
}

/// Every occurrence `check` recorded, by node, with its FR-322 role and the
/// location it was recorded at.
fn recorded_occurrences(
    graph: &CheckedGraph,
) -> Result<HashMap<NodeKey, Recorded<'_>>, EmitRefusal> {
    let mut by_node: HashMap<NodeKey, Recorded<'_>> = HashMap::new();
    for (key, origin, location) in graph.occurrences() {
        let occurrence = CheckedOccurrence {
            role: occurrence_role(&key, &origin)?,
            ordinal: origin.ordinal(),
        };
        let location = if graph.parameter_span(key.clone(), &origin).is_some() {
            RecordedLocation::Parameter(graph.occurrence_region(key.clone(), &origin))
        } else if let Some(region) = graph.clause_declaration_region(&key, &origin) {
            RecordedLocation::Declaration(location, region)
        } else {
            RecordedLocation::Expression(location)
        };
        by_node.entry(key).or_default().push((occurrence, location));
    }
    Ok(by_node)
}

/// Emit every authored related clause against its actual recorded control
/// occurrence and final full node id (FSpec FR-831). Canonical positions
/// were retained before lowering deduplicated the records.
#[ix_trace_rs::string_edge]
fn protocol_correlation_rows(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
) -> Result<Vec<ProtocolCorrelationRow>, EmitRefusal> {
    let mut rows = Vec::new();
    for protocol in graph.protocols() {
        let mut ordinals = BTreeMap::new();
        for clause in &protocol.slots.related {
            let source_ordinal = ordinals.entry(clause.node).or_insert(0u64);
            let key = graph
                .protocol_node_keys(&protocol.name)
                .and_then(|keys| keys.nodes.get(&clause.node))
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let control = emitted_node_ids
                .get(key)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let path = &protocol
                .controls
                .control(clause.node)
                .ok_or(EmitRefusal::SourceMapInvariant)?
                .path;
            let location = Location::root(
                filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                    name: fsl_semantics::check::protocol_site(
                        &protocol.name,
                        fsl_semantics::check::ProtocolSite::Control(path),
                    ),
                },
            );
            let mut recorded = graph
                .occurrences_at(&location)
                .iter()
                .filter(|(node, origin)| node == key && origin.role().as_str() == "declaration");
            let (_, origin) = recorded.next().ok_or(EmitRefusal::SourceMapInvariant)?;
            if recorded.next().is_some() {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            let occurrence = checked_occurrence(origin).ok_or(EmitRefusal::SourceMapInvariant)?;
            let mut entries = source_map.iter().filter(|entry| {
                entry.node_id == *control
                    && entry.role == occurrence.role
                    && entry.ordinal == occurrence.ordinal
            });
            let entry = entries.next().ok_or(EmitRefusal::SourceMapInvariant)?;
            if entries.next().is_some() || entry.regions.is_empty() {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            let alias = &protocol
                .relationships
                .get(clause.relationship)
                .ok_or(EmitRefusal::SourceMapInvariant)?
                .name;
            let canonical_index = clause
                .canonical_index()
                .and_then(|index| u64::try_from(index).ok())
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            rows.push(ProtocolCorrelationRow {
                control: control.clone(),
                occurrence,
                canonical_index,
                alias: alias.as_str().into(),
                source_ordinal: *source_ordinal,
            });
            *source_ordinal = source_ordinal
                .checked_add(1)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
        }
    }
    rows.sort_by(|left, right| {
        (&left.control, left.occurrence.ordinal, left.source_ordinal).cmp(&(
            &right.control,
            right.occurrence.ordinal,
            right.source_ordinal,
        ))
    });
    Ok(rows)
}

/// Joins each equality producer row to the exact occurrence and checked id
/// emitted for its application. The join starts from FSL's retained key and
/// expression location; it never reconstructs a key from a checked id.
#[cfg(test)]
fn equality_producer_emission_rows(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
) -> Result<Vec<EqualityProducerEmissionRow>, EmitRefusal> {
    equality_producer_emission_rows_excluding(
        graph,
        emitted_node_ids,
        source_map,
        &HashSet::new(),
        &BTreeSet::new(),
    )
}

#[implements("FR-940-AC-29", "NFR-141-AC-29")]
fn equality_producer_emission_rows_excluding(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
    omitted_nodes: &HashSet<NodeKey>,
    reset_equality_nodes: &BTreeSet<NodeKey>,
) -> Result<Vec<EqualityProducerEmissionRow>, EmitRefusal> {
    let producer_data = graph.equality_producer_data();
    let producer_identities = graph.equality_producer_identities();
    if producer_data.len() != producer_identities.len()
        || producer_data.keys().ne(producer_identities.keys())
    {
        let application = producer_data
            .keys()
            .next()
            .or_else(|| producer_identities.keys().next())
            .map(|(application, _)| application.clone())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        return Err(EmitRefusal::MissingEqualityIdentityContext { application });
    }
    if producer_identities.is_empty() {
        return Ok(Vec::new());
    }
    let expression_role = Role::new("expression");
    let mut occurrences_by_location: BTreeMap<(NodeKey, Location), Vec<(NodeKey, Origin)>> =
        BTreeMap::new();
    for (node, origin, location) in graph.occurrences() {
        if origin.role() == &expression_role {
            occurrences_by_location
                .entry((node.clone(), location.clone()))
                .or_default()
                .push((node.clone(), origin.clone()));
        }
    }
    let mut source_entries_by_occurrence: BTreeMap<
        (CheckedNodeId, CheckedOccurrenceRole, u64),
        Vec<&CheckedSourceMapEntry>,
    > = BTreeMap::new();
    for entry in source_map {
        source_entries_by_occurrence
            .entry((entry.node_id.clone(), entry.role.clone(), entry.ordinal))
            .or_default()
            .push(entry);
    }
    let package_sources: BTreeSet<_> = graph
        .sources()
        .into_iter()
        .chain(graph.mapped_original_source())
        .map(source_artifact)
        .collect();
    graph
        .equality_producer_identities()
        .iter()
        .filter(|((application, _), _)| {
            !omitted_nodes.contains(application) && !reset_equality_nodes.contains(application)
        })
        .map(|((application, expression_location), producer_identity)| {
            let Some(checked_node) = emitted_node_ids.get(application).cloned() else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            };
            let Some(producer_data) = producer_data
                .get(&(application.clone(), expression_location.clone()))
                .cloned()
            else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            };
            // A Boolean function body can also carry claim and declaration
            // occurrences at this same node and source location. Equality
            // producer identity belongs to its expression occurrence only.
            let Some(occurrences) =
                occurrences_by_location.get(&(application.clone(), expression_location.clone()))
            else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            };
            if occurrences.len() != 1 {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            }
            let (node, origin) = &occurrences[0];
            let occurrence =
                checked_occurrence(origin).ok_or_else(|| EmitRefusal::UnknownOccurrenceRole {
                    node: application.clone(),
                    role: origin.role().to_string(),
                })?;
            let Some(source_entries) = source_entries_by_occurrence.get(&(
                checked_node.clone(),
                occurrence.role.clone(),
                occurrence.ordinal,
            )) else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            };
            if source_entries.len() != 1 {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            }
            let source_map_entry = (*source_entries[0]).clone();
            if source_map_entry.regions.is_empty()
                || source_map_entry
                    .regions
                    .iter()
                    .any(|region| !package_sources.contains(&region.source))
            {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                });
            }
            Ok(EqualityProducerEmissionRow {
                application: application.clone(),
                checked_node,
                occurrence,
                location: filament_exact::Location::new(node.clone(), origin.clone()),
                source_map_entry,
                producer_identity: producer_identity.clone(),
                producer_data,
            })
        })
        .collect()
}

/// Resolves each enum witness key independently through the emitter's exact
/// structural-key map. Keeping this join in one helper lets tests exercise
/// source, lowered declaration, and member associations with distinct keys.
fn enum_member_node_ids(
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_declaration: &NodeKey,
    declaration: &NodeKey,
    member: &NodeKey,
    application: &NodeKey,
) -> Result<(CheckedNodeId, CheckedNodeId, CheckedNodeId), EmitRefusal> {
    let lookup = |key: &NodeKey| {
        emitted_node_ids.get(key).cloned().ok_or_else(|| {
            EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            }
        })
    };
    Ok((
        lookup(source_declaration)?,
        lookup(declaration)?,
        lookup(member)?,
    ))
}

#[implements("FR-495-AC-24")]
fn equality_fact_witness_rows(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    wire_nodes: &[CheckedSemanticNodeV2],
    rows: &[EqualityProducerEmissionRow],
) -> Result<Vec<EqualityFactWitnessRow>, EmitRefusal> {
    let graph_nodes = graph
        .semantic_graph()
        .nodes()
        .map(|node| (node.key(), node))
        .collect::<HashMap<_, _>>();
    let mut witnesses = Vec::new();
    let mut wire_nodes_by_id = None;
    for row in rows {
        let mut add = |key: &NodeKey,
                       fact: EqualityFactWitness,
                       value_type: Option<filament_exact::ValueType>| {
            // Original model keys name the selected document, while their
            // emitted structural nodes belong to this package. Locality is
            // established by that final node, not the opaque original key.
            let Some(structural_node) = emitted_node_ids.get(key).cloned() else {
                if key.package() != row.application().package() {
                    return Ok(());
                }
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            };
            let indexed = wire_nodes_by_id.get_or_insert_with(|| {
                let mut indexed = BTreeMap::new();
                for node in wire_nodes {
                    indexed.entry(&node.node_id).or_insert(node);
                }
                indexed
            });
            let Some(wire_node) = indexed.get(&structural_node) else {
                if key.package() != row.application().package() {
                    return Ok(());
                }
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            };
            let owner = wire_node.owner.clone();
            witnesses.push(EqualityFactWitnessRow {
                application: row.application().clone(),
                checked_application: row.checked_node().clone(),
                occurrence: row.occurrence().clone(),
                source_map_entry: row.source_map_entry().clone(),
                structural_key: key.clone(),
                structural_node,
                owner,
                value_type,
                fact,
                selected_for_emission: true,
            });
            Ok(())
        };

        let identity_type_nodes = row.producer_identity.operand_type_nodes();
        if identity_type_nodes.len() != row.producer_data.operand_type_facts().len() {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            });
        }
        for (identity_fact, producer_fact) in identity_type_nodes
            .iter()
            .zip(row.producer_data.operand_type_facts())
        {
            if identity_fact.operand_position != producer_fact.operand_position
                || identity_fact.role != producer_fact.role
                || identity_fact.operand_position >= 2
            {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            }
            add(
                &identity_fact.node,
                EqualityFactWitness::OperandType {
                    position: identity_fact.operand_position,
                    role: match identity_fact.role {
                        fsl_semantics::check::EqualityUnitOperandRole::Source => {
                            EqualityOperandTypeRole::Source
                        }
                        fsl_semantics::check::EqualityUnitOperandRole::ConversionTarget => {
                            EqualityOperandTypeRole::ConversionTarget
                        }
                    },
                },
                Some(producer_fact.value_type.clone()),
            )?;
        }
        if matches!(
            row.producer_data.schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            for (position, (ordinal, key)) in row
                .producer_identity
                .text_plan_type_nodes()
                .iter()
                .enumerate()
            {
                if position >= 2 {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                }
                let expected_role = if row.producer_data.authored_operands()[position]
                    .target()
                    .is_some()
                {
                    fsl_semantics::check::EqualityUnitOperandRole::ConversionTarget
                } else {
                    fsl_semantics::check::EqualityUnitOperandRole::Source
                };
                if *ordinal != position
                    || !identity_type_nodes.iter().any(|fact| {
                        fact.operand_position == position
                            && fact.role == expected_role
                            && fact.node == *key
                    })
                {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                }
                let mut typed_facts = identity_type_nodes
                    .iter()
                    .zip(row.producer_data.operand_type_facts())
                    .filter(|(identity_fact, _)| {
                        identity_fact.operand_position == position
                            && identity_fact.role == expected_role
                            && identity_fact.node == *key
                    });
                let Some((_, typed_fact)) = typed_facts.next() else {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                };
                if typed_facts.next().is_some() {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                }
                add(
                    key,
                    EqualityFactWitness::TextPlanType {
                        position,
                        role: match expected_role {
                            fsl_semantics::check::EqualityUnitOperandRole::Source => {
                                EqualityOperandTypeRole::Source
                            }
                            fsl_semantics::check::EqualityUnitOperandRole::ConversionTarget => {
                                EqualityOperandTypeRole::ConversionTarget
                            }
                        },
                    },
                    Some(typed_fact.value_type.clone()),
                )?;
            }
        }

        if row.producer_data.schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Enum
        {
            let enum_types = row
                .producer_data
                .operand_type_facts()
                .iter()
                .filter(|fact| matches!(fact.value_type, filament_exact::ValueType::Enum(_)))
                .map(|fact| &fact.value_type)
                .collect::<Vec<_>>();
            let Some(enum_type) = enum_types.first() else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            };
            if enum_types.iter().any(|other| *other != *enum_type) {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            }
            for (source_declaration, declaration, member, case, ordinal, ordered) in
                row.producer_identity.enum_member_facts()
            {
                let (source_declaration_node, declaration_node, member_node) =
                    enum_member_node_ids(
                        emitted_node_ids,
                        source_declaration,
                        declaration,
                        member,
                        row.application(),
                    )?;
                add(
                    member,
                    EqualityFactWitness::EnumMember {
                        source_declaration: source_declaration.clone(),
                        source_declaration_node,
                        declaration: declaration.clone(),
                        declaration_node,
                        member: member.clone(),
                        member_node,
                        case: case.clone(),
                        ordinal: *ordinal,
                        ordered: *ordered,
                    },
                    Some((*enum_type).clone()),
                )?;
            }
        }

        if row.producer_data.schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Quantity
        {
            let identity = row.producer_identity();
            for unit_fact in identity.unit_facts() {
                let Some(unit) = row.producer_data.units().get(unit_fact.unit_id.clone()) else {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                };
                let quantity_key = &unit_fact.structural_node;
                let exact_unit_key = match unit {
                    filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                        unit.key() == *quantity_key
                    }
                    filament_semantic_value::quantity::QuantityUnit::Compound(_) => {
                        graph_nodes.get(quantity_key).is_some_and(|node| {
                            WireForm::from_wire(node.semantic_form())
                                == Some(WireForm::CompoundUnit)
                        })
                    }
                };
                if !exact_unit_key {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                }
                let operand_position = unit_fact.operand_position;
                let role = match unit_fact.operand_role {
                    fsl_semantics::check::EqualityUnitOperandRole::Source => {
                        EqualityUnitRole::Source
                    }
                    fsl_semantics::check::EqualityUnitOperandRole::ConversionTarget => {
                        EqualityUnitRole::ConversionTarget
                    }
                };
                {
                    let type_id = emitted_node_ids.get(quantity_key).cloned().ok_or_else(|| {
                        EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        }
                    })?;
                    add(
                        quantity_key,
                        EqualityFactWitness::Unit {
                            unit_id: unit_fact.unit_id.clone(),
                            quantity_type: type_id,
                            operand_position,
                            role,
                        },
                        None,
                    )?;
                    for dimension in &unit_fact.dimensions {
                        let exact_role = match &unit {
                            filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                                match dimension.role {
                                    fsl_semantics::check::EqualityDimensionRole::UnitDimension => {
                                        dimension.node == unit.dimension_node()
                                            && dimension.ordinal == 0
                                    }
                                    fsl_semantics::check::EqualityDimensionRole::ConversionDimension => {
                                        unit_fact.conversion_edges.iter().any(|edge| {
                                            graph_nodes
                                                .get(&edge.target)
                                                .and_then(|node| node.nominal_payload())
                                                .is_some_and(|payload| matches!(
                                                    payload,
                                                    NominalPayload::Unit(target_unit)
                                                        if target_unit.dimension() == &dimension.node
                                                ))
                                        })
                                    }
                                    fsl_semantics::check::EqualityDimensionRole::BaseDimension => {
                                        unit_fact
                                            .dimension_terms
                                            .iter()
                                            .any(|term| term.base == dimension.node)
                                    }
                                    fsl_semantics::check::EqualityDimensionRole::CompoundBase => {
                                        false
                                    }
                                }
                            }
                            filament_semantic_value::quantity::QuantityUnit::Compound(compound) => {
                                dimension.role
                                    == fsl_semantics::check::EqualityDimensionRole::CompoundBase
                                    && compound
                                        .dimension()
                                        .exponents()
                                        .any(|(key, _)| key == dimension.node)
                            }
                        };
                        let exact_dimension = graph_nodes
                            .get(&dimension.node)
                            .and_then(|node| node.nominal_payload())
                            .is_some_and(|payload| matches!(payload, NominalPayload::Dimension(_)));
                        if dimension.unit_id != unit_fact.unit_id || !exact_dimension || !exact_role
                        {
                            return Err(EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            });
                        }
                        add(
                            &dimension.node,
                            EqualityFactWitness::DimensionDeclaration {
                                unit_id: unit_fact.unit_id.clone(),
                                operand_position,
                                role: dimension.role,
                                ordinal: dimension.ordinal,
                            },
                            None,
                        )?;
                        // A unit of a base dimension carries that dimension
                        // as its canonical base-dimension term. The IR
                        // equality reader joins this separately from the
                        // authored UnitDimension declaration row.
                        if dimension.role
                            == fsl_semantics::check::EqualityDimensionRole::UnitDimension
                            && matches!(
                                &unit,
                                filament_semantic_value::quantity::QuantityUnit::Declared(_)
                            )
                            && graph_nodes
                                .get(&dimension.node)
                                .and_then(|node| node.nominal_payload())
                                .and_then(|payload| match payload {
                                    NominalPayload::Dimension(dimension) => {
                                        Some(dimension.terms().is_empty())
                                    }
                                    _ => None,
                                })
                                == Some(true)
                        {
                            add(
                                &dimension.node,
                                EqualityFactWitness::DimensionDeclaration {
                                    unit_id: unit_fact.unit_id.clone(),
                                    operand_position,
                                    role:
                                        fsl_semantics::check::EqualityDimensionRole::BaseDimension,
                                    ordinal: 0,
                                },
                                None,
                            )?;
                        }
                    }
                    for term in &unit_fact.dimension_terms {
                        let exact_term = graph_nodes
                            .get(&term.declaration)
                            .and_then(|node| node.nominal_payload())
                            .and_then(|payload| match payload {
                                NominalPayload::Dimension(dimension) => {
                                    dimension.terms().get(term.ordinal)
                                }
                                _ => None,
                            })
                            .is_some_and(|(base, exponent)| {
                                base == &term.base && exponent == &term.exponent
                            });
                        if term.unit_id != unit_fact.unit_id || !exact_term {
                            return Err(EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            });
                        }
                        let base_node =
                            emitted_node_ids.get(&term.base).cloned().ok_or_else(|| {
                                EmitRefusal::MissingEqualityIdentityContext {
                                    application: row.application().clone(),
                                }
                            })?;
                        add(
                            &term.declaration,
                            EqualityFactWitness::DimensionTerm {
                                unit_id: unit_fact.unit_id.clone(),
                                operand_position,
                                ordinal: term.ordinal,
                                base: term.base.clone(),
                                base_node,
                                exponent: term.exponent.to_string().into_boxed_str(),
                            },
                            None,
                        )?;
                    }
                    for edge in &unit_fact.conversion_edges {
                        let exact_target = graph_nodes
                            .get(&edge.source)
                            .and_then(|node| node.nominal_payload())
                            .and_then(|payload| match payload {
                                NominalPayload::Unit(unit) => unit.target(),
                                _ => None,
                            })
                            .is_some_and(|target| target == &edge.target);
                        if edge.unit_id != unit_fact.unit_id || !exact_target {
                            return Err(EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            });
                        }
                        let Some(NominalPayload::Unit(payload)) = graph_nodes
                            .get(&edge.source)
                            .and_then(|node| node.nominal_payload())
                        else {
                            return Err(EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            });
                        };
                        let target_node =
                            emitted_node_ids.get(&edge.target).cloned().ok_or_else(|| {
                                EmitRefusal::MissingEqualityIdentityContext {
                                    application: row.application().clone(),
                                }
                            })?;
                        add(
                            &edge.source,
                            EqualityFactWitness::ConversionEdge {
                                unit_id: unit_fact.unit_id.clone(),
                                operand_position,
                                ordinal: edge.ordinal,
                                target: edge.target.clone(),
                                target_node,
                                scale: checked_rational(payload.factor()),
                                offset: checked_rational(payload.offset()),
                            },
                            None,
                        )?;
                    }
                }
            }
        }
    }
    Ok(witnesses)
}

/// Turns the checked equality decision and its exact occurrence witness into
/// FR-322's wire sidecar. The structural graph supplies operand type nodes;
/// the producer rows supply the schedule and occurrence-specific decision.
#[ix_trace_rs::string_edge]
fn checked_equality_term_data(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    selected_model_members: &[(
        NodeKey,
        NodeKey,
        filament_contract_model::SelectedModelEnumMemberRow,
    )],
    rows: &[EqualityProducerEmissionRow],
) -> Result<Option<filament_contract_model::CheckedTermDataV2>, EmitRefusal> {
    if rows.is_empty() {
        return Ok(None);
    }
    let graph_nodes = graph
        .semantic_graph()
        .nodes()
        .map(|node| (node.key(), node))
        .collect::<HashMap<_, _>>();
    let mut equality_decisions = Vec::with_capacity(rows.len());
    for row in rows {
        let Some(application) = graph_nodes.get(row.application()) else {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            });
        };
        let fsl_semantics::check::BodyTerm::Application(application_body) = application.body()
        else {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            });
        };
        let operation = application_body.operation.identity();
        let operator_matches = match (row.producer_data.schedule(), row.producer_data.operator()) {
            (filament_semantic_value::declaration::EqualitySchedule::Float, _) => {
                operation == "filament.op.ieee.numeric_equal"
            }
            (_, filament_semantic_value::declaration::EqualityOperator::Equal) => {
                OperationSuffix::of(operation) == Some(OperationSuffix::Eq)
            }
            (_, filament_semantic_value::declaration::EqualityOperator::NotEqual) => {
                OperationSuffix::of(operation) == Some(OperationSuffix::Ne)
            }
        };
        if !operator_matches || application_body.arguments.len() != 2 {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            });
        }
        let mut operands = Vec::with_capacity(2);
        let mut compared_type_keys = Vec::with_capacity(2);
        let mut quantity_type_keys = Vec::with_capacity(4);
        let checked_compared_type_keys = if matches!(
            row.producer_data.schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            let identity_types = row.producer_identity.text_plan_type_nodes();
            if identity_types.len() != 2
                || identity_types
                    .iter()
                    .enumerate()
                    .any(|(position, (ordinal, key))| {
                        *ordinal != position
                            || !graph_nodes.contains_key(key)
                            || !emitted_node_ids.contains_key(key)
                    })
            {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application.clone(),
                });
            }
            Some(
                identity_types
                    .iter()
                    .map(|(_, key)| key.clone())
                    .collect::<Vec<_>>(),
            )
        } else {
            None
        };
        for (position, authored) in row.producer_data.authored_operands().iter().enumerate() {
            let Some(fsl_semantics::check::MemberTerm::Leaf(operand)) =
                application_body.arguments.get(position)
            else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            };
            let (operand_node, lowered_compared_type_key) = match operand {
                fsl_semantics::check::LeafTerm::Reference { target } => {
                    let Some(operand_node) = target.admitted().and_then(|key| graph_nodes.get(key))
                    else {
                        return Err(EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        });
                    };
                    let compared_type_key = operand_node.semantic_type().ok_or_else(|| {
                        EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        }
                    })?;
                    (Some(*operand_node), compared_type_key)
                }
                fsl_semantics::check::LeafTerm::Literal { ty, .. } => {
                    let Some(ty) = ty.admitted() else {
                        return Err(EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        });
                    };
                    (None, ty.clone())
                }
                fsl_semantics::check::LeafTerm::DependencyReference { .. } => {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    });
                }
            };
            let compared_type_key = checked_compared_type_keys
                .as_ref()
                .and_then(|keys| keys.get(position))
                .cloned()
                .unwrap_or_else(|| lowered_compared_type_key.clone());
            compared_type_keys.push(compared_type_key.clone());
            let conversion_target_key = compared_type_key.clone();
            let mut source_type = match operand {
                fsl_semantics::check::LeafTerm::Literal { .. } => lowered_compared_type_key,
                fsl_semantics::check::LeafTerm::Reference { .. }
                | fsl_semantics::check::LeafTerm::DependencyReference { .. } => {
                    compared_type_key.clone()
                }
            };
            if authored.target().is_some() {
                if let Some(operand_node) = operand_node {
                    if let fsl_semantics::check::BodyTerm::Application(convert) =
                        operand_node.body()
                    {
                        if OperationSuffix::of(convert.operation.identity())
                            == Some(OperationSuffix::Convert)
                        {
                            let Some(fsl_semantics::check::MemberTerm::Leaf(
                                fsl_semantics::check::LeafTerm::Reference { target },
                            )) = convert.arguments.first()
                            else {
                                return Err(EmitRefusal::MissingEqualityIdentityContext {
                                    application: row.application().clone(),
                                });
                            };
                            let Some(source_node) =
                                target.admitted().and_then(|key| graph_nodes.get(key))
                            else {
                                return Err(EmitRefusal::MissingEqualityIdentityContext {
                                    application: row.application().clone(),
                                });
                            };
                            source_type = source_node.semantic_type().ok_or_else(|| {
                                EmitRefusal::MissingEqualityIdentityContext {
                                    application: row.application().clone(),
                                }
                            })?;
                        }
                    }
                }
            }
            let source_type_key = source_type;
            let source_type = emitted_node_ids
                .get(&source_type_key)
                .cloned()
                .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                })?;
            if row.producer_data.schedule()
                == filament_semantic_value::declaration::EqualitySchedule::Quantity
            {
                quantity_type_keys.push(source_type_key.clone());
                if authored.target().is_some() {
                    quantity_type_keys.push(compared_type_key);
                }
            }
            let conversion_target = if authored.target().is_some() {
                Some(
                    emitted_node_ids
                        .get(&conversion_target_key)
                        .cloned()
                        .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        })?,
                )
            } else {
                None
            };
            operands.push(filament_contract_model::CheckedEqualityOperandDecision {
                operand: u8::try_from(position).map_err(|_| EmitRefusal::SourceMapInvariant)?,
                source_type,
                conversion_target,
            });
        }
        let mut operands = operands.into_iter();
        let left = operands.next().ok_or(EmitRefusal::SourceMapInvariant)?;
        let right = operands.next().ok_or(EmitRefusal::SourceMapInvariant)?;
        let operator = if row.producer_data.schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Float
        {
            filament_contract_model::CheckedEqualityOperator::Equal
        } else {
            match row.producer_data.operator() {
                filament_semantic_value::declaration::EqualityOperator::Equal => {
                    filament_contract_model::CheckedEqualityOperator::Equal
                }
                filament_semantic_value::declaration::EqualityOperator::NotEqual => {
                    filament_contract_model::CheckedEqualityOperator::NotEqual
                }
            }
        };
        if matches!(
            row.producer_data.schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            let identity_types = row.producer_identity.text_plan_type_nodes();
            if identity_types.len() != 2
                || identity_types
                    .iter()
                    .enumerate()
                    .any(|(position, (ordinal, key))| {
                        *ordinal != position || compared_type_keys.get(position) != Some(key)
                    })
            {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application.clone(),
                });
            }
        }
        let schedule = match row.producer_data.schedule() {
            filament_semantic_value::declaration::EqualitySchedule::Float => {
                filament_contract_model::CheckedEqualitySchedule::Float
            }
            filament_semantic_value::declaration::EqualitySchedule::Text => {
                filament_contract_model::CheckedEqualitySchedule::Text
            }
            filament_semantic_value::declaration::EqualitySchedule::Enum => {
                filament_contract_model::CheckedEqualitySchedule::Enum
            }
            filament_semantic_value::declaration::EqualitySchedule::Quantity => {
                filament_contract_model::CheckedEqualitySchedule::Quantity
            }
            filament_semantic_value::declaration::EqualitySchedule::Plan => {
                filament_contract_model::CheckedEqualitySchedule::Plan
            }
        };
        let enum_members = if row.producer_data.schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Enum
        {
            equality_enum_members(
                &graph_nodes,
                emitted_node_ids,
                selected_model_members,
                &row.application,
                compared_type_keys
                    .first()
                    .ok_or(EmitRefusal::SourceMapInvariant)?,
                &row.producer_identity,
            )?
        } else {
            Vec::new()
        };
        let units = if row.producer_data.schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Quantity
        {
            equality_units(
                &graph_nodes,
                emitted_node_ids,
                &row.application,
                &row.producer_data,
                &row.producer_identity,
                quantity_type_keys,
            )?
        } else {
            Vec::new()
        };
        equality_decisions.push(filament_contract_model::CheckedEqualityDecision {
            application: row.checked_node().clone(),
            occurrence: row.occurrence().clone(),
            term_path: Vec::new(),
            operator,
            left,
            right,
            schedule,
            units,
            enum_members,
        });
    }
    Ok(Some(filament_contract_model::CheckedTermDataV2 {
        equality_decisions,
        protocol_locations: Vec::new(),
        dispatch_tables: Vec::new(),
        probabilistic_claims: Vec::new(),
        body_locations: Vec::new(),
        use_locations: None,
    }))
}

/// Convert the retained FR-150 identity without looking up a display name or
/// traversing the checked graph.
type SourceDeclarationKeys =
    fsl_semantics::model::clock_reference::normalization::SourceDeclarations;

fn checked_effective_id(
    identity: &filament_exact::EffectiveId,
    source_keys: &SourceDeclarationKeys,
) -> Result<CheckedEffectiveId, EmitRefusal> {
    let mut current = None;
    for original in identity.owner_chain() {
        let (package, node) =
            emitted_source_declaration_key(original.package(), original.node(), source_keys)?;
        current = Some(CheckedEffectiveId {
            owner_effective_type: current.map(Box::new),
            original: CheckedOriginalDeclarationId {
                package: package.into(),
                node: node.into(),
            },
        });
    }
    current.ok_or(EmitRefusal::SourceMapInvariant)
}

/// Checked composite declarations whose nodes can be emitted. A plan's
/// records belong to its isolated checking scope, alongside the unit's
/// ordinary types, and need the same producer identity rows.
#[implements("FSpec-FR-322-AC-480")]
fn emission_composites(
    graph: &CheckedGraph,
) -> impl Iterator<Item = &filament_semantic_value::declaration::CompositeDeclaration> {
    let mut seen = BTreeSet::new();
    graph
        .scope()
        .types()
        .composites()
        .filter(|declaration| {
            fsl_semantics::source::step_identity_kind(&declaration.key()).is_none()
        })
        .chain(
            graph
                .syntheses()
                .iter()
                .filter_map(|synthesis| synthesis.plan())
                .flat_map(|plan| {
                    let shape = plan.shape();
                    plan.scope()
                        .types()
                        .composites()
                        .filter(move |declaration| {
                            let key = declaration.key();
                            key == shape.plan
                                || key == shape.state
                                || key == shape.step
                                || key == shape.arguments
                                || shape.receiver_union.as_ref() == Some(&key)
                                || shape.objects.values().any(|object| object == &key)
                        })
                }),
        )
        .filter(move |declaration| seen.insert(declaration.key()))
}

/// Map the source model's private package identities to the identities that
/// its emitted SourceOwner nodes carry. The source package keys remain useful
/// during checking, but they are not available to a package reader.
fn source_declaration_key_rewrites(
    graph: &CheckedGraph,
) -> Result<SourceDeclarationKeys, EmitRefusal> {
    SourceDeclarationKeys::from_graph_with_composites(graph, emission_composites(graph))
        .map_err(|_| EmitRefusal::SourceMapInvariant)
}

/// The name a function body's rows carry: the checker's function name with a
/// source model's private package spelled as the package the emitted nodes
/// carry (FSpec FR-322), so no check-time alias reaches the bytes.
fn emitted_function_name(name: &str, source_keys: &SourceDeclarationKeys) -> String {
    source_keys.text(name)
}

/// Apply the source owner's declaration-key spelling to a key retained by S3.
fn emitted_source_declaration_key(
    package: &str,
    node: &str,
    source_keys: &SourceDeclarationKeys,
) -> Result<(String, String), EmitRefusal> {
    let normalized = source_keys
        .original_key(&filament_checked::key::DeclarationKey {
            package: package.to_owned(),
            node: node.to_owned(),
        })
        .map_err(|_| EmitRefusal::SourceMapInvariant)?;
    Ok((normalized.package, normalized.node))
}

/// Rewrite source declaration keys in the typed literals of an emitted clock
/// place. Those keys are producer-local S3 strings; the package names the
/// same declarations from their SourceOwner identities.
#[ix_trace_rs::string_edge]
fn rewrite_source_keys_in_clock_place(
    node: &mut CheckedSemanticNodeV2,
    source_keys: &SourceDeclarationKeys,
) -> Result<(), EmitRefusal> {
    #[ix_trace_rs::string_edge]
    fn rewrite_term(
        root: &mut CheckedTerm,
        source_keys: &SourceDeclarationKeys,
    ) -> Result<(), EmitRefusal> {
        // Each pending term carries the row's declaring type and the name of
        // the binding it is the value of, as the recursive form passed them.
        type Pending<'a> = (&'a mut CheckedTerm, Option<Rc<str>>, Option<&'a str>);
        let mut pending: Vec<Pending<'_>> = vec![(root, None, None)];
        while let Some((term, declaring, binding)) = pending.pop() {
            match term {
                CheckedTerm::Literal {
                    value_kind: LiteralKind::Text,
                    value,
                    ..
                } => {
                    if let Some(text) = value.as_str() {
                        let rewritten = match (binding, declaring.as_deref()) {
                            (Some("member_identity"), Some(declaring)) => source_keys
                                .member(declaring, text)
                                .map_err(|_| EmitRefusal::SourceMapInvariant)?,
                            _ => source_keys.text(text),
                        };
                        if rewritten != text {
                            *value = CheckedJson::from_serializable(&rewritten)
                                .map_err(|_| EmitRefusal::SourceMapInvariant)?;
                        }
                    }
                }
                CheckedTerm::Aggregate { members, .. } => {
                    let row_declaring = members.iter().find_map(|member| match member {
                        CheckedTerm::Binding { name, value, .. }
                            if name.as_ref() == "declaring_type" =>
                        {
                            match value.as_ref() {
                                CheckedTerm::Literal {
                                    value_kind: LiteralKind::Text,
                                    value,
                                    ..
                                } => value.as_str().map(Rc::<str>::from),
                                _ => None,
                            }
                        }
                        _ => None,
                    });
                    let declaring = row_declaring.or(declaring);
                    pending.extend(
                        members
                            .iter_mut()
                            .rev()
                            .map(|member| (member, declaring.clone(), binding)),
                    );
                }
                CheckedTerm::Binding { name, value, .. } => {
                    let name: &str = AsRef::as_ref(&*name);
                    pending.push((value, declaring, Some(name)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    if node.semantic_form.as_ref() == "clock_place" {
        rewrite_term(&mut node.body, source_keys)?;
    }
    Ok(())
}

/// Replace a clock-bearing union reset equality in its ordinary postcondition
/// projection with the Boolean identity. The timed model carries the reset
/// itself as a separate checked node; retaining the structural equality would
/// make a package reader interpret it as a forbidden clock-bearing value read.
struct ClockUnionResetProjection {
    equality_keys: BTreeSet<NodeKey>,
    use_regions: Vec<CheckedSourceRegion>,
}

type TimedModelsBySource<'a> =
    BTreeMap<(String, NodeKey), Vec<&'a fsl_semantics::check::TimedModel>>;

#[implements("FR-940-AC-29", "FR-480-AC-22")]
fn project_clock_union_resets(
    graph: &CheckedGraph,
    timed_models_by_source: &TimedModelsBySource<'_>,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    order: &[&Candidate<'_>],
    budget: &mut UseEmissionBudget,
) -> Result<ClockUnionResetProjection, EmitRefusal> {
    let mut reset_regions = BTreeSet::new();
    for source in graph.time_sources() {
        let timed_models = timed_models_by_source
            .get(&(source.model.clone(), source.model_node.clone()))
            .map(Vec::as_slice)
            .unwrap_or(&[]);
        for timed in timed_models {
            let Some(clauses) = timed.clause_nodes() else {
                continue;
            };
            for reset in &clauses.resets {
                fsl_semantics::check::SourceUseBudget::charge(
                    budget,
                    filament_contract_model::NativeJoinChargeKind::Work,
                    1,
                    fsl_semantics::check::SourceUseLocus::Root(reset_regions.len()),
                )?;
                let source = source
                    .declared_in
                    .as_ref()
                    .unwrap_or_else(|| graph.source());
                budget.text_copy(
                    source.authority(),
                    fsl_semantics::check::SourceUseLocus::Root(reset_regions.len()),
                )?;
                budget.text_copy(
                    source.identity(),
                    fsl_semantics::check::SourceUseLocus::Root(reset_regions.len()),
                )?;
                fsl_semantics::check::SourceUseBudget::charge(
                    budget,
                    filament_contract_model::NativeJoinChargeKind::Storage,
                    1,
                    fsl_semantics::check::SourceUseLocus::Root(reset_regions.len()),
                )?;
                reset_regions.insert((
                    source_artifact(source),
                    u64::try_from(reset.span.start).map_err(encoding)?,
                    u64::try_from(reset.span.end).map_err(encoding)?,
                ));
            }
        }
    }
    if reset_regions.is_empty() {
        return Ok(ClockUnionResetProjection {
            equality_keys: BTreeSet::new(),
            use_regions: Vec::new(),
        });
    }

    let mut identity_index = None;
    for (index, node) in nodes.iter().enumerate() {
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            fsl_semantics::check::SourceUseLocus::CanonicalNode(index),
        )?;
        if matches!(
            &node.body,
            CheckedTerm::Literal {
                value_kind: LiteralKind::Boolean,
                value,
                ..
            } if value.as_bool() == Some(true)
        ) {
            identity_index = Some(index);
            break;
        }
    }
    let Some(identity_index) = identity_index else {
        return Err(EmitRefusal::TimedModelWriterInvariant(
            "a clock reset has no Boolean identity term",
        ));
    };
    let identity = &nodes[identity_index];

    let mut variant_types = BTreeSet::new();
    let mut node_types = BTreeMap::new();
    for (index, node) in nodes.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        if node.semantic_form.as_ref() == "variant_type" {
            budget.node_copy(&node.node_id, locus)?;
            variant_types.insert(node.node_id.clone());
        }
        node_types.insert(&node.node_id, node);
    }
    let mut source_map_by_node: BTreeMap<CheckedNodeId, Vec<usize>> = BTreeMap::new();
    for (index, entry) in source_map.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        budget.node_copy(&entry.node_id, locus)?;
        source_map_by_node
            .entry(entry.node_id.clone())
            .or_default()
            .push(index);
    }
    let is_clock_union_reset = |node: &CheckedSemanticNodeV2| {
        if node.semantic_form.as_ref() != "binary" {
            return false;
        }
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &node.body
        else {
            return false;
        };
        if operation.identity() != Some("filament.op.structural.eq") {
            return false;
        }
        let Some(CheckedTerm::Reference { target }) = arguments.first() else {
            return false;
        };
        node_types
            .get(target)
            .is_some_and(|operand| variant_types.contains(&operand.semantic_type))
    };

    let mut reset_equalities = BTreeSet::new();
    for (index, node) in nodes.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        if !is_clock_union_reset(node) {
            continue;
        }
        let Some(indices) = source_map_by_node.get(&node.node_id) else {
            continue;
        };
        let mut has_regions = false;
        let mut all_regions_are_resets = true;
        for source_index in indices {
            fsl_semantics::check::SourceUseBudget::charge(
                budget,
                filament_contract_model::NativeJoinChargeKind::Work,
                1,
                fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
            )?;
            for region in &source_map[*source_index].regions {
                fsl_semantics::check::SourceUseBudget::charge(
                    budget,
                    filament_contract_model::NativeJoinChargeKind::Work,
                    1,
                    fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
                )?;
                budget.text_copy(
                    &region.source.authority,
                    fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
                )?;
                budget.text_copy(
                    &region.source.identity,
                    fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
                )?;
                has_regions = true;
                all_regions_are_resets &=
                    reset_regions.contains(&(region.source.clone(), region.start, region.end));
            }
        }
        if has_regions && all_regions_are_resets {
            fsl_semantics::check::SourceUseBudget::charge(
                budget,
                filament_contract_model::NativeJoinChargeKind::Storage,
                1,
                locus,
            )?;
            budget.node_copy(&node.node_id, locus)?;
            reset_equalities.insert(node.node_id.clone());
        }
    }
    let identity_form = identity.semantic_form.clone();
    let identity_tag = identity.node_tag.clone();
    let identity_type = identity.semantic_type.clone();
    let identity_body = identity.body.clone();
    fsl_semantics::check::SourceUseBudget::charge(
        budget,
        filament_contract_model::NativeJoinChargeKind::Work,
        1,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    fsl_semantics::check::SourceUseBudget::charge(
        budget,
        filament_contract_model::NativeJoinChargeKind::Storage,
        1,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    budget.text_copy(
        &identity_tag,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    budget.text_copy(
        &identity_form,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    budget.node_copy(
        &identity_type,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    let mut identity_dependencies = Vec::new();
    for dependency in &identity.dependencies {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        budget.node_copy(dependency, locus)?;
        identity_dependencies.push(dependency.clone());
    }
    for (index, node) in nodes.iter_mut().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        if reset_equalities.contains(&node.node_id) {
            fsl_semantics::check::SourceUseBudget::charge(
                budget,
                filament_contract_model::NativeJoinChargeKind::Work,
                1_u128.saturating_add(identity_dependencies.len() as u128),
                locus,
            )?;
            fsl_semantics::check::SourceUseBudget::charge(
                budget,
                filament_contract_model::NativeJoinChargeKind::Storage,
                1_u128.saturating_add(identity_dependencies.len() as u128),
                locus,
            )?;
            budget.text_copy(&identity_tag, locus)?;
            budget.text_copy(&identity_form, locus)?;
            budget.node_copy(&identity_type, locus)?;
            for dependency in &identity_dependencies {
                budget.node_copy(dependency, locus)?;
            }
            node.node_tag = identity_tag.clone();
            node.semantic_form = identity_form.clone();
            node.semantic_type = identity_type.clone();
            node.dependencies = identity_dependencies.clone();
            node.body = identity_body.clone();
        }
    }
    let mut key_by_id = BTreeMap::new();
    for (index, candidate) in order.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        budget.node_copy(&candidate.id, locus)?;
        key_by_id.insert(candidate.id.clone(), candidate.key.clone());
    }
    let mut equality_keys = BTreeSet::new();
    for (index, id) in reset_equalities.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::Root(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        let key = key_by_id
            .get(id)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        equality_keys.insert(key);
    }
    let mut use_regions = Vec::new();
    for (index, entry) in source_map.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        if !reset_equalities.contains(&entry.node_id) {
            continue;
        }
        for region in &entry.regions {
            fsl_semantics::check::SourceUseBudget::charge(
                budget,
                filament_contract_model::NativeJoinChargeKind::Work,
                1,
                locus,
            )?;
            budget.text_copy(&region.source.authority, locus)?;
            budget.text_copy(&region.source.identity, locus)?;
            if reset_regions.contains(&(region.source.clone(), region.start, region.end)) {
                budget.text_copy(region.source.authority.as_ref(), locus)?;
                budget.text_copy(region.source.identity.as_ref(), locus)?;
                fsl_semantics::check::SourceUseBudget::charge(
                    budget,
                    filament_contract_model::NativeJoinChargeKind::Storage,
                    1,
                    locus,
                )?;
                use_regions.push(region.clone());
            }
        }
    }
    let sort_work = (use_regions.len() as u128)
        .saturating_mul(usize::BITS.saturating_sub(use_regions.len().leading_zeros()) as u128);
    fsl_semantics::check::SourceUseBudget::charge(
        budget,
        filament_contract_model::NativeJoinChargeKind::Work,
        sort_work,
        fsl_semantics::check::SourceUseLocus::Root(0),
    )?;
    use_regions.sort_by(|left, right| {
        left.source
            .cmp(&right.source)
            .then(left.start.cmp(&right.start))
            .then(left.end.cmp(&right.end))
    });
    let mut merged_regions: Vec<CheckedSourceRegion> = Vec::new();
    for region in use_regions {
        let locus = fsl_semantics::check::SourceUseLocus::Root(merged_regions.len());
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        fsl_semantics::check::SourceUseBudget::charge(
            budget,
            filament_contract_model::NativeJoinChargeKind::Storage,
            1,
            locus,
        )?;
        if let Some(previous) = merged_regions
            .last_mut()
            .filter(|previous| previous.source == region.source && region.start <= previous.end)
        {
            previous.end = previous.end.max(region.end);
        } else {
            merged_regions.push(region);
        }
    }
    Ok(ClockUnionResetProjection {
        equality_keys,
        use_regions: merged_regions,
    })
}

/// Emit exact dispatch decisions retained while lowering each typed dispatch
/// application. The only joins here are producer keys to their emitted ids
/// and occurrence records.
#[implements("FR-494-AC-1", "FR-569-AC-11")]
fn checked_dispatch_tables(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
    source_keys: &SourceDeclarationKeys,
) -> Result<Vec<filament_contract_model::CheckedDispatchCandidateTable>, EmitRefusal> {
    let mut rows = Vec::with_capacity(graph.dispatch_producer_decisions().len());
    for ((application, location), decision) in graph.dispatch_producer_decisions() {
        let refusal = || EmitRefusal::MissingDispatchIdentityContext {
            application: application.clone(),
        };
        let checked_application = emitted_node_ids
            .get(application)
            .cloned()
            .ok_or_else(refusal)?;
        let mut occurrences = graph
            .occurrences()
            .filter(|(node, _, found_location)| node == application && *found_location == location);
        let Some((_, origin, _)) = occurrences.next() else {
            return Err(refusal());
        };
        if occurrences.next().is_some() {
            return Err(refusal());
        }
        let occurrence = checked_occurrence(&origin).ok_or_else(refusal)?;
        let mut source_rows = source_map.iter().filter(|entry| {
            entry.node_id == checked_application
                && entry.role == occurrence.role
                && entry.ordinal == occurrence.ordinal
        });
        let Some(source_row) = source_rows.next() else {
            return Err(refusal());
        };
        let expected_source = graph
            .region(location)
            .map(|region| source_artifact(region.source()))
            .ok_or_else(refusal)?;
        if source_rows.next().is_some()
            || source_row.regions.is_empty()
            || source_row
                .regions
                .iter()
                .any(|region| region.source != expected_source)
        {
            return Err(refusal());
        }
        let operation = filament_contract_model::CheckedSelectedOperationWitness {
            declaring: emitted_node_ids
                .get(&decision.declaring_node)
                .cloned()
                .ok_or_else(refusal)?,
            operation: decision.operation.selected_operation.as_str().into(),
        };
        let context = emitted_node_ids
            .get(&decision.context_node)
            .cloned()
            .ok_or_else(refusal)?;
        let mut candidates = Vec::with_capacity(decision.table.entries().len());
        for (selection_key, candidate) in decision.table.entries() {
            let operation_body = graph
                .function_identity_at(candidate.body)
                .and_then(|identity| emitted_node_ids.get(&identity).cloned())
                .ok_or_else(refusal)?;
            let effective_precondition = candidate
                .precondition
                .map(|index| {
                    graph
                        .function_identity_at(index)
                        .and_then(|identity| emitted_node_ids.get(&identity).cloned())
                        .ok_or_else(refusal)
                })
                .transpose()?;
            candidates.push(filament_contract_model::CheckedDispatchCandidate {
                selected_operation: operation.clone(),
                selection_key: checked_effective_id(selection_key, source_keys)?,
                operation_body,
                effective_precondition,
            });
        }
        rows.push(filament_contract_model::CheckedDispatchCandidateTable {
            application: checked_application,
            occurrence,
            operation,
            context,
            candidates,
        });
    }
    rows.sort_by(|left, right| {
        left.application
            .package
            .cmp(&right.application.package)
            .then_with(|| left.application.path.cmp(&right.application.path))
            .then_with(|| left.application.ordinal.cmp(&right.application.ordinal))
            .then_with(|| left.occurrence.cmp(&right.occurrence))
    });
    Ok(rows)
}

/// Borrow only the final producer's explicitly dropped candidate identities.
#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn original_omitted_use_keys<'a>(
    candidates: &'a Candidates<'_>,
    dropped: &HashSet<usize>,
    budget: &mut UseEmissionBudget,
) -> Result<Vec<&'a NodeKey>, EmitRefusal> {
    use fsl_semantics::check::{SourceUseBudget, SourceUseLocus};
    let locus = SourceUseLocus::Root(0);
    budget.charge(
        filament_contract_model::NativeJoinChargeKind::Work,
        1,
        locus,
    )?;
    let count = dropped.len();
    count
        .checked_mul(std::mem::size_of::<&NodeKey>())
        .ok_or(EmitRefusal::UseLocationSizeOverflow { locus })?;
    budget.metadata_items(count, locus)?;
    let mut keys = Vec::new();
    keys.try_reserve_exact(count)
        .map_err(|source| EmitRefusal::UseLocationEntryAllocation {
            additional: count as u128,
            source,
            locus,
        })?;
    for (position, candidate) in candidates.values().enumerate() {
        budget.charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            1,
            locus,
        )?;
        if dropped.contains(&position) {
            budget.charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                1,
                locus,
            )?;
            keys.push(&candidate.key);
        }
    }
    Ok(keys)
}

/// Combine the independently retained producer decision families into the
/// one FR-322 checked-term carrier.
#[allow(
    clippy::too_many_arguments,
    reason = "one internal combinator of the independently retained producer decision families"
)]
#[implements("FR-383-AC-38", "FR-531-AC-65", "FR-531-AC-68", "FR-940-AC-29")]
fn checked_term_data(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    selected_model_members: &[(
        NodeKey,
        NodeKey,
        filament_contract_model::SelectedModelEnumMemberRow,
    )],
    equality_rows: &[EqualityProducerEmissionRow],
    excluded_use_regions: &[CheckedSourceRegion],
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    source_keys: &SourceDeclarationKeys,
    canonical_keys: &[NodeKey],
    use_source_keys: &[NodeKey],
    timed_substitutions: &[(NodeKey, NodeKey)],
    omitted_use_keys: &[&NodeKey],
    regions: &impl Fn(&Location) -> Option<SourceRegion>,
    meter: &mut OutputMeter,
    use_budget: &mut impl use_locations::UseProducerBudget,
) -> Result<Option<filament_contract_model::CheckedTermDataV2>, EmitRefusal> {
    let mut term_data = checked_equality_term_data(
        graph,
        producer_node_ids,
        selected_model_members,
        equality_rows,
    )?
    .unwrap_or_default();
    meter.charge(&term_data.equality_decisions)?;
    term_data.dispatch_tables =
        checked_dispatch_tables(graph, emitted_node_ids, source_map, source_keys)?;
    meter.charge(&term_data.dispatch_tables)?;
    term_data.protocol_locations =
        protocol_locations::checked_protocol_locations(graph, producer_node_ids)?;
    meter.charge(&term_data.protocol_locations)?;
    term_data.probabilistic_claims = checked_probabilistic_claims(graph, producer_node_ids)?;
    meter.charge(&term_data.probabilistic_claims)?;
    // Location rows retain original S3 application keys, just as equality
    // does. Resolve them through the actual timed substitutions, without
    // adding aliases to the graph index used by reverse lookups.
    term_data.body_locations = body_locations::checked_body_locations(
        graph,
        producer_node_ids,
        nodes,
        source_keys,
        meter,
    )?;
    term_data.use_locations = Some(use_locations::checked_use_locations(
        graph,
        use_locations::UseGraph {
            nodes,
            canonical_keys,
            source_keys: use_source_keys,
            substitutions: timed_substitutions,
            omitted_keys: omitted_use_keys,
            source_map,
            excluded_regions: excluded_use_regions,
        },
        regions,
        meter,
        use_budget,
    )?);
    Ok((!term_data.equality_decisions.is_empty()
        || !term_data.protocol_locations.is_empty()
        || !term_data.dispatch_tables.is_empty()
        || !term_data.probabilistic_claims.is_empty()
        || !term_data.body_locations.is_empty()
        || term_data
            .use_locations
            .as_ref()
            .is_some_and(|rows| !rows.is_empty()))
    .then_some(term_data))
}

/// FR-498: one `{declaration, occurrence}` row per checked probabilistic
/// claim, naming the node and `claim` occurrence lowering keyed it at, in
/// ascending structural `NodeRef` order, then occurrence order. Nothing is
/// read from the claim's name, span or form.
fn checked_probabilistic_claims(
    graph: &CheckedGraph,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::CheckedProbabilisticClaim>, EmitRefusal> {
    let claims = graph.probabilistic_model().claims();
    let mut rows = Vec::with_capacity(claims.len());
    for claim in claims {
        let unkeyed = || EmitRefusal::UnkeyedProbabilisticClaim {
            claim: claim.name.clone(),
        };
        let occurrence = claim.occurrence().ok_or_else(unkeyed)?;
        let declaration = producer_node_ids
            .get(occurrence.node())
            .cloned()
            .ok_or_else(unkeyed)?;
        let occurrence = checked_occurrence(occurrence.origin()).ok_or_else(unkeyed)?;
        rows.push(filament_contract_model::CheckedProbabilisticClaim {
            declaration,
            occurrence,
        });
    }
    rows.sort_by(|left, right| {
        left.declaration
            .package
            .cmp(&right.declaration.package)
            .then_with(|| left.declaration.path.cmp(&right.declaration.path))
            .then_with(|| left.declaration.ordinal.cmp(&right.declaration.ordinal))
            .then_with(|| left.occurrence.cmp(&right.occurrence))
    });
    Ok(rows)
}

fn equality_enum_members(
    graph_nodes: &HashMap<NodeKey, &fsl_semantics::check::SemanticNode>,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    selected_model_members: &[(
        NodeKey,
        NodeKey,
        filament_contract_model::SelectedModelEnumMemberRow,
    )],
    application: &NodeKey,
    enum_type: &NodeKey,
    identity: &fsl_semantics::check::EqualityProducerIdentity,
) -> Result<Vec<filament_contract_model::CheckedEqualityEnumMember>, EmitRefusal> {
    let member_facts = identity
        .enum_member_facts()
        .iter()
        .filter(|(source_declaration, _, _, _, _, _)| source_declaration == enum_type)
        .collect::<Vec<_>>();
    if member_facts.is_empty() {
        return Err(EmitRefusal::MissingEqualityIdentityContext {
            application: application.clone(),
        });
    }
    member_facts
        .into_iter()
        .map(|(_, declaration, member, case, ordinal, ordered)| {
            let member_id = if let Some(member_node) = graph_nodes.get(member) {
                if member_node.semantic_type().as_ref() != Some(declaration)
                    || WireForm::from_wire(member_node.semantic_form()) != Some(WireForm::EnumValue)
                    || !matches!(
                        member_node.body(),
                        fsl_semantics::check::BodyTerm::Leaf(
                            fsl_semantics::check::LeafTerm::Literal {
                                value: fsl_semantics::check::LiteralValue::Enum(value),
                                ..
                            }
                        ) if value == case.as_ref()
                    )
                {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                }
                emitted_node_ids.get(member).cloned()
            } else {
                let selected = selected_model_members
                    .iter()
                    .filter(|(key, declaration_key, row)| {
                        key == member
                            && declaration_key == declaration
                            && row.member_key == *member
                            && row.case == *case
                    })
                    .collect::<Vec<_>>();
                if selected.len() != 1 {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                }
                Some(selected[0].2.structural_node.clone())
            }
            .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            })?;
            Ok(filament_contract_model::CheckedEqualityEnumMember {
                enum_type: emitted_node_ids.get(enum_type).cloned().ok_or_else(|| {
                    EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    }
                })?,
                member: member_id,
                case: case.clone(),
                ordinal: u64::try_from(*ordinal).map_err(|_| EmitRefusal::SourceMapInvariant)?,
                ordered: *ordered,
            })
        })
        .collect()
}

fn equality_units(
    graph_nodes: &HashMap<NodeKey, &fsl_semantics::check::SemanticNode>,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    application: &NodeKey,
    data: &fsl_semantics::check::EqualityProducerData,
    identity: &fsl_semantics::check::EqualityProducerIdentity,
    quantity_type_keys: Vec<NodeKey>,
) -> Result<Vec<filament_contract_model::CheckedResolvedEqualityUnit>, EmitRefusal> {
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    for quantity_type in quantity_type_keys {
        if !seen.insert(quantity_type.clone()) {
            continue;
        }
        let Some(quantity_node) = graph_nodes.get(&quantity_type) else {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            });
        };
        let unit_fact =
            equality_unit_identity_for_type(identity.unit_facts(), &quantity_type, application)?;
        let selected_id = unit_fact.unit_id.clone();
        if !identity.unit_ids().contains(&selected_id) {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            });
        }
        let selected_unit = data
            .units()
            .get(selected_id.clone())
            .cloned()
            .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            })?;
        let exact_unit_type = match &selected_unit {
            filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                unit.key() == quantity_type
            }
            filament_semantic_value::quantity::QuantityUnit::Compound(_) => {
                WireForm::from_wire(quantity_node.semantic_form()) == Some(WireForm::CompoundUnit)
            }
        };
        if !exact_unit_type {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            });
        }
        let unit_identity = unit_fact;
        let compound = match &selected_unit {
            filament_semantic_value::quantity::QuantityUnit::Compound(compound) => Some(compound),
            filament_semantic_value::quantity::QuantityUnit::Declared(_) => None,
        };
        let quantity_type_id = emitted_node_ids
            .get(&quantity_type)
            .cloned()
            .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            })?;
        let dimension_terms = selected_unit
            .dimension()
            .exponents()
            .map(|(dimension, exponent)| {
                if !unit_identity.dimensions.iter().any(|fact| {
                    fact.node == dimension
                        || unit_identity
                            .dimension_terms
                            .iter()
                            .any(|term| term.base == dimension)
                }) {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                }
                Ok(filament_contract_model::CheckedUnitDimensionTerm {
                    dimension: emitted_node_ids.get(&dimension).cloned().ok_or_else(|| {
                        EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?,
                    exponent: exponent.to_string().into_boxed_str(),
                })
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        let form = if let Some(compound) = compound {
            filament_contract_model::CheckedResolvedEqualityUnitForm::Compound {
                dimension_terms,
                terms: compound
                    .terms()
                    .map(|(root_unit, exponent)| {
                        Ok(filament_contract_model::CheckedCompoundEqualityUnitTerm {
                            root_unit: emitted_node_ids.get(&root_unit).cloned().ok_or_else(
                                || EmitRefusal::MissingEqualityIdentityContext {
                                    application: application.clone(),
                                },
                            )?,
                            exponent: exponent.to_string().into_boxed_str(),
                        })
                    })
                    .collect::<Result<Vec<_>, EmitRefusal>>()?,
            }
        } else {
            let filament_semantic_value::quantity::QuantityUnit::Declared(unit) = &selected_unit
            else {
                return Err(EmitRefusal::SourceMapInvariant);
            };
            let mut path = Vec::new();
            let mut current = unit.key();
            for (ordinal, edge) in unit.path().iter().enumerate() {
                let Some(node) = graph_nodes.get(&current) else {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                };
                let Some(fsl_semantics::value::nominal_payload::NominalPayload::Unit(payload)) =
                    node.nominal_payload()
                else {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                };
                let Some(target) = payload.target().cloned() else {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                };
                if !unit_identity.conversion_edges.iter().any(|fact| {
                    fact.source == current && fact.ordinal == ordinal && fact.target == target
                }) {
                    return Err(EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    });
                }
                path.push(filament_contract_model::CheckedUnitConversionEdge {
                    target: emitted_node_ids.get(&target).cloned().ok_or_else(|| {
                        EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?,
                    scale: checked_rational(edge.scale()),
                    offset: checked_rational(edge.offset()),
                });
                current = target;
            }
            filament_contract_model::CheckedResolvedEqualityUnitForm::Declared {
                // Every referenced declaration is backed by FSL's exact
                // check-stage identity row before its checked node id is used.
                dimension_node: emitted_node_ids
                    .get(&unit.dimension_node())
                    .cloned()
                    .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    })?,
                dimension_terms,
                root_unit: emitted_node_ids.get(&unit.root()).cloned().ok_or_else(|| {
                    EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    }
                })?,
                path,
            }
        };
        let unit_id = match compound {
            Some(_) => quantity_type_id.clone(),
            None => match &selected_unit {
                filament_semantic_value::quantity::QuantityUnit::Declared(unit) => emitted_node_ids
                    .get(&unit.key())
                    .cloned()
                    .ok_or_else(|| EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    })?,
                filament_semantic_value::quantity::QuantityUnit::Compound(_) => {
                    return Err(EmitRefusal::SourceMapInvariant);
                }
            },
        };
        if !identity.unit_ids().contains(&selected_id) {
            return Err(EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            });
        }
        rows.push(filament_contract_model::CheckedResolvedEqualityUnit {
            quantity_type: quantity_type_id,
            unit: unit_id,
            form,
        });
    }
    Ok(rows)
}

fn equality_unit_identity_for_type<'a>(
    facts: &'a [fsl_semantics::check::EqualityUnitIdentityFact],
    quantity_type: &NodeKey,
    application: &NodeKey,
) -> Result<&'a fsl_semantics::check::EqualityUnitIdentityFact, EmitRefusal> {
    let mut matching = facts
        .iter()
        .filter(|fact| fact.structural_node == *quantity_type);
    let Some(selected) = matching.next() else {
        return Err(EmitRefusal::MissingEqualityIdentityContext {
            application: application.clone(),
        });
    };
    if matching.any(|fact| fact.unit_id != selected.unit_id) {
        return Err(EmitRefusal::MissingEqualityIdentityContext {
            application: application.clone(),
        });
    }
    Ok(selected)
}

/// The source map of the written nodes, in graph order, and the raw sources
/// its regions name.
#[implements("FSpec-FR-322-AC-137")]
fn source_map(
    graph: &CheckedGraph,
    order: &[&Candidate<'_>],
    regions: &impl Fn(&Location) -> Option<SourceRegion>,
) -> Result<(Vec<CheckedSourceMapEntry>, BTreeSet<CheckedSourceRef>), EmitRefusal> {
    let mut entries = Vec::new();
    let mut sources = BTreeSet::new();
    for candidate in order {
        for (occurrence, location) in &candidate.occurrences {
            // FR-322 regions are non-empty half-open intervals: an empty
            // region places the occurrence nowhere.
            let region = match location {
                RecordedLocation::Expression(location) => candidate
                    .source_graph
                    .and_then(|graph| graph.region(location))
                    .or_else(|| regions(location)),
                RecordedLocation::Declaration(_, region) => Some(region.clone()),
                RecordedLocation::Parameter(region) => region.clone(),
                RecordedLocation::Captured(region) => Some(region.clone()),
            }
            .filter(|region| region.start() < region.end())
            .ok_or_else(|| EmitRefusal::UnlocatedOccurrence {
                node: candidate.node.key(),
                role: occurrence.role.clone(),
                ordinal: occurrence.ordinal,
            })?;
            let source = source_artifact(region.source());
            sources.insert(source.clone());
            let operator_region = CheckedSourceRegion {
                source,
                start: region.start(),
                end: region.end(),
            };
            // FSpec FR-322 "Authored temporal interval members": the written
            // interval site of this operator occurrence, captured at lowering.
            let temporal_intervals = match location {
                RecordedLocation::Expression(operator) => graph
                    .authored_temporal_interval(operator)
                    .map(|(site, source_ordinal)| {
                        let interval = regions(site)
                            .filter(|interval| interval.start() < interval.end())
                            .ok_or_else(|| EmitRefusal::UnlocatedOccurrence {
                                node: candidate.node.key(),
                                role: occurrence.role.clone(),
                                ordinal: occurrence.ordinal,
                            })?;
                        Ok::<_, EmitRefusal>(vec![
                            filament_contract_model::CheckedTemporalIntervalSource {
                                operator_region: operator_region.clone(),
                                region: CheckedSourceRegion {
                                    source: source_artifact(interval.source()),
                                    start: interval.start(),
                                    end: interval.end(),
                                },
                                source_ordinal,
                            },
                        ])
                    })
                    .transpose()?,
                _ => None,
            };
            entries.push(CheckedSourceMapEntry {
                node_id: candidate.id.clone(),
                role: occurrence.role.clone(),
                ordinal: occurrence.ordinal,
                regions: vec![operator_region],
                temporal_intervals,
            });
        }
    }
    Ok((entries, sources))
}

/// The exact typed source map represented by the just-built v2 entries.
#[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
fn inspection_source_map(
    ids: &StructuralIds,
    entries: &[CheckedSourceMapEntry],
    mut use_source_keys: Option<&mut Vec<NodeKey>>,
    original_roots: Option<&original_roots::OriginalRoots<'_>>,
    use_budget: &mut UseEmissionBudget,
) -> Result<PackageSourceMap, EmitRefusal> {
    let mut mapped = Vec::with_capacity(entries.len());
    // Known candidate roots retain their original native allocations. One
    // fallback memo shares every other entry's nested operands.
    let mut keys = ids.key_reader();
    for (index, entry) in entries.iter().enumerate() {
        let original = match original_roots {
            Some(roots) => roots.key(
                &entry.node_id,
                use_budget,
                fsl_semantics::check::SourceUseLocus::SourceMap(index),
            )?,
            None => None,
        };
        let node = match original {
            Some(key) => key,
            None => keys
                .key(&entry.node_id)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?,
        };
        if let Some(retained) = use_source_keys.as_deref_mut() {
            let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
            use fsl_semantics::check::SourceUseBudget;
            use_budget.charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                1,
                locus,
            )?;
            reserve_metadata_slot(retained, use_budget, locus)?;
            retained.push(node.clone());
        }
        let key = OccurrenceKey::new(
            node,
            Origin::new(
                Role::new(crate::checked_v2::role_spelling(&entry.role)),
                entry.ordinal,
            ),
        );
        let mut regions = Vec::with_capacity(entry.regions.len());
        for region in &entry.regions {
            let source = crate::checked_v2::raw_source_ref(&region.source)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?;
            regions.push(
                SourceRegion::new(source, region.start, region.end)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
            );
        }
        mapped.push((key, regions));
    }
    PackageSourceMap::from_entries(mapped).map_err(|_| EmitRefusal::SourceMapInvariant)
}

/// A refinement's V2 node (FSpec FR-375), its source-map entries and its
/// `refinement_step_rows` entries. Its `declaration` occurrence is at
/// `region`; a proof-eligible owner also has one `generated` occurrence per
/// step-simulation obligation, the initial one at `region` and the one of
/// `steps[i]` at that row's own region (FR-322-AC-87, AC-88). Every step
/// row has a sidecar entry at its region, eligible or not (FR-322-AC-129).
fn refinement_node(
    ids: &StructuralIds,
    graph: &CheckedGraph,
    refinement: &CheckedRefinement,
    region: &SourceRegion,
) -> Result<
    (
        CheckedSemanticNodeV2,
        Vec<CheckedSourceMapEntry>,
        Vec<CheckedRefinementStepRowRegion>,
    ),
    EmitRefusal,
> {
    let emission = refinement.v2_emission().map_err(|error| match error {
        fsl_semantics::check::RefinementV2EncodingError::MissingSubject
        | fsl_semantics::check::RefinementV2EncodingError::MissingRows => {
            EmitRefusal::RefinementSubjectNotEmitted
        }
        fsl_semantics::check::RefinementV2EncodingError::Body(_)
        | fsl_semantics::check::RefinementV2EncodingError::Term(_)
        | fsl_semantics::check::RefinementV2EncodingError::Identity(_) => {
            EmitRefusal::RefinementIdentityEncoding
        }
        fsl_semantics::check::RefinementV2EncodingError::Literal(_) => EmitRefusal::LiteralEncoding,
    })?;
    let concrete_node = node_id(
        ids,
        refinement
            .concrete_subject_node()
            .ok_or(EmitRefusal::RefinementSubjectNotEmitted)?,
    );
    let id = node_id(ids, emission.identity);
    let wire_region = |region: &SourceRegion| CheckedSourceRegion {
        source: source_artifact(region.source()),
        start: region.start(),
        end: region.end(),
    };
    let declaration_region = wire_region(region);
    let mut row_regions = Vec::with_capacity(emission.step_sources.len());
    let mut step_rows = Vec::with_capacity(emission.step_sources.len());
    for (ordinal, source) in emission.step_sources.iter().enumerate() {
        let row = graph
            .refinement_step_region(refinement, *source)
            .filter(|row| row.start() < row.end())
            .ok_or(EmitRefusal::UnlocatedRefinementDeclaration)?;
        let row = wire_region(&row);
        step_rows.push(CheckedRefinementStepRowRegion {
            node_id: id.clone(),
            ordinal: u64::try_from(ordinal).map_err(encoding)?,
            region: row.clone(),
        });
        row_regions.push(row);
    }
    let mut occurrences = vec![(
        CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        },
        declaration_region.clone(),
    )];
    if emission.proof_eligible {
        let generated = std::iter::once(declaration_region).chain(row_regions);
        for (ordinal, region) in generated.enumerate() {
            occurrences.push((
                CheckedOccurrence {
                    role: CheckedOccurrenceRole::Generated,
                    ordinal: u64::try_from(ordinal).map_err(encoding)?,
                },
                region,
            ));
        }
    }
    let source_entries = occurrences
        .iter()
        .map(|(occurrence, region)| CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: id.clone(),
            role: occurrence.role.clone(),
            ordinal: occurrence.ordinal,
            regions: vec![region.clone()],
        })
        .collect();
    Ok((
        CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id,
            schema_version: GRAPH_V2.into(),
            node_tag: CheckedNodeTag::Relation.as_wire().into(),
            semantic_form: "refinement".into(),
            semantic_type: concrete_node,
            dependencies: emission
                .dependencies
                .into_iter()
                .map(|key| node_id(ids, key))
                .collect(),
            occurrences: occurrences
                .into_iter()
                .map(|(occurrence, _)| occurrence)
                .collect(),
            recursion_group: None,
            declaration: None,
            owner: None,
            body: emission.body,
        },
        source_entries,
        step_rows,
    ))
}

/// FR-322 "Operand index segments": the `node` of a refinement's external
/// `{package, node}` key is a document-held id of that dependency's graph, so
/// each operand it holds is written as the index segment of the operand's node
/// there. A key whose path holds no operand is already in that form.
fn write_external_keys(
    ids: &StructuralIds,
    package: &CheckedPackage,
    limits: EmitLimits,
    foreign: &mut ForeignNodes,
    body: &mut CheckedTerm,
) -> Result<(), EmitRefusal> {
    use filament_contract_model::{
        CheckedNodePathSegment as Segment, RefinementAbstractClass, RefinementKey,
    };
    let CheckedTerm::Refinement {
        abstract_key,
        protocol,
        class_catalog,
        ..
    } = body
    else {
        return Ok(());
    };
    let mut written = vec![abstract_key.as_mut()];
    written.extend(protocol.as_deref_mut());
    for class in class_catalog
        .iter_mut()
        .flat_map(|catalog| &mut catalog.r#abstract)
    {
        if let RefinementAbstractClass::Declared {
            node, binder_types, ..
        } = class
        {
            written.push(node);
            written.extend(binder_types);
        }
    }
    let mut keys = ids.key_reader();
    for key in written {
        let RefinementKey::External(external) = key else {
            continue;
        };
        if !holds_segment(&external.node, |segment| {
            matches!(segment, Segment::Node(_))
        }) {
            continue;
        }
        let library = fsl_semantics::library::LibraryName::new(&*external.package)
            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
        let structural = keys
            .key(&external.node)
            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
        external.node = foreign.wire_id(package, &library, limits, &structural)?;
    }
    Ok(())
}

/// `origin`'s role as FR-322 spells it.
fn occurrence_role(node: &NodeKey, origin: &Origin) -> Result<CheckedOccurrenceRole, EmitRefusal> {
    crate::checked_v2::occurrence_role(origin.role().as_str()).ok_or_else(|| {
        EmitRefusal::UnknownOccurrenceRole {
            node: node.clone(),
            role: origin.role().to_string(),
        }
    })
}

/// `package`'s FR-322 direct `dependency_selections`, in ascending
/// UTF-8 byte order of identity.
fn dependency_selections(package: &CheckedPackage) -> Vec<CheckedDependencySelection> {
    package
        .direct_dependency_selections()
        .map(|(identity, _)| CheckedDependencySelection {
            identity: identity.as_str().into(),
        })
        .collect()
}

/// The caller-selected clocks used by this package's dependency closure, as
/// it linked each library, in ascending byte order of clock name.
#[implements("FR-640-AC-17")]
fn dependency_clock_selections(
    package: &CheckedPackage,
) -> Option<Vec<CheckedDependencyClockSelection>> {
    let mut selections = BTreeMap::new();
    let mut pending: Vec<_> = package.dependencies().iter().collect();
    while let Some((identity, dependency)) = pending.pop() {
        if let Some(emission) = package.dependency_emission(identity) {
            for binding in emission.temporal_rows().bindings() {
                if !is_model_binding_name(&binding.clock_name) {
                    selections
                        .entry(binding.clock_name.clone())
                        .or_insert_with(|| binding.clock.clone());
                }
            }
        }
        pending.extend(dependency.dependencies().iter());
    }
    (!selections.is_empty()).then(|| {
        selections
            .into_iter()
            .map(|(clock_name, clock)| CheckedDependencyClockSelection { clock_name, clock })
            .collect()
    })
}

fn encoding(error: impl std::fmt::Display) -> EmitRefusal {
    EmitRefusal::Encoding {
        reason: error.to_string(),
    }
}

/// The refusals every emission entry point raises before it builds anything:
/// a source object type has no node to write, which wins over a protocol
/// refusal that would need results to emit.
fn require_protocol_results_for_refusals(package: &CheckedPackage) -> Result<(), EmitRefusal> {
    if package.graph().protocol_refusals().is_empty() {
        Ok(())
    } else {
        Err(EmitRefusal::ProtocolResultsRequired)
    }
}

fn source_emission_cancel(
    package: &CheckedPackage,
    _limits: EmitLimits,
) -> Result<Cancel, EmitRefusal> {
    if package.source_use_owner().is_some() {
        return Err(EmitRefusal::SourceUseOwnerRequired);
    }
    Ok(Cancel::new())
}

/// Emit `package` as `filament.checked-package/v2` bytes (FR-322), placing each
/// occurrence at the region of the checked unit its location names
/// (`CheckedGraph::region`, FR-096).
///
/// A package emitted before (by this function or
/// [`emit_checked_with_cancel`]) returns its remembered emission, so a
/// dependency reached again, or a caller that emits what the lifecycle already
/// emitted, does not emit it twice. A successful abstraction binding changes
/// the package and drops that emission ([`CheckedPackage::bind_abstraction`]).
///
/// `limits` is the caller's ceiling on the package's canonical bytes
/// (`emit.output_bytes`); a remembered emission longer than it is refused
/// with [`EmitRefusal::OutputLimit`] in place of being returned.
pub fn emit_checked(package: &CheckedPackage, limits: EmitLimits) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    if let Some(emission) = package.remembered_emission() {
        return remembered_within(&emission, limits, package.graph());
    }
    let cancel = source_emission_cancel(package, limits)?;
    emit_checked_with_cancel(package, &cancel, limits)
}

/// The emission of the library `identity` that `package` linked
/// ([`CheckedPackage::dependency_emission`]), held to `limits` as
/// [`emit_checked`] holds a remembered one; `None` when `identity` is not in
/// the closure `package` linked.
#[implements("FR-640-AC-17")]
pub fn emit_linked_dependency(
    package: &CheckedPackage,
    identity: &fsl_semantics::library::LibraryName,
    limits: EmitLimits,
) -> Option<Result<Emission, EmitRefusal>> {
    let (graph, emission) = package.linked_dependency(identity)?;
    Some(remembered_within(emission, limits, graph))
}

/// A remembered `emission`, when its canonical bytes fit `limits`.
fn remembered_within(
    emission: &Emission,
    limits: EmitLimits,
    graph: &CheckedGraph,
) -> Result<Emission, EmitRefusal> {
    let actual = u64::try_from(emission.package().bytes().len()).unwrap_or(u64::MAX);
    if actual > limits.output_bytes {
        return Err(locate_output_limit(
            EmitRefusal::OutputLimit(output_limit(limits.output_bytes, u128::from(actual))),
            graph,
        ));
    }
    Ok(emission.clone())
}

/// Emit the checked graph without reading or populating `CheckedPackage`'s
/// remembered emission. Per-protocol results use this before deciding
/// whether the aggregate is admissible.
fn emit_checked_uncached(
    package: &CheckedPackage,
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let graph = package.graph();
    emit_package_inner(
        package,
        |location| graph.region(location),
        |_| None,
        cancel,
        &ir_decodes,
        &[],
        limits,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
}

/// Emit checked protocols independently and retain each protocol's result
/// when another protocol was refused by S3 (FR-383 AC-18, AC-28, AC-29).
/// The returned aggregate carries a package only when every protocol emits.
pub fn emit_checked_with_protocol_results(
    package: &CheckedPackage,
    limits: EmitLimits,
) -> Result<ProtocolEmission, EmitRefusal> {
    emit_checked_with_protocol_results_and_temporal_selections_and_cancel(
        package,
        &[],
        &source_emission_cancel(package, limits)?,
        limits,
    )
}

/// Fixture emission of protocol results through the package's retained
/// original source operation when it has one.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn emit_checked_with_protocol_results_for_fixture(
    package: &CheckedPackage,
    limits: EmitLimits,
) -> Result<ProtocolEmission, EmitRefusal> {
    if package.has_original_source_operation() {
        let mut operation = package.original_source_operation()?;
        let cancel = operation.cancel();
        operation.emit_protocol_results(&[], &cancel, limits)
    } else {
        emit_checked_with_protocol_results(package, limits)
    }
}

/// Emit each protocol independently while applying the package's explicit
/// temporal selections and polling the caller's cancellation handle.
pub fn emit_checked_with_protocol_results_and_temporal_selections_and_cancel(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<ProtocolEmission, EmitRefusal> {
    let mut probe = NoopEmitProbe;
    emit_checked_protocol_results_impl(package, selections, cancel, limits, &mut probe, None)
}

/// Test-support form of [`emit_checked_with_protocol_results_and_temporal_selections_and_cancel`]
/// with an explicit observer for this one emission.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub fn emit_checked_with_protocol_results_and_temporal_selections_and_cancel_with_probe(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
    probe: &mut dyn EmitProbe,
) -> Result<ProtocolEmission, EmitRefusal> {
    emit_checked_protocol_results_impl(package, selections, cancel, limits, probe, None)
}

#[implements("FR-869-AC-10")]
fn emit_checked_protocol_results_impl(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
    probe: &mut dyn EmitProbe,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<ProtocolEmission, EmitRefusal> {
    let graph = package.graph();
    let (emission, structural_nodes) = match emit_package_nodes(
        package,
        |location| graph.region(location),
        |_| None,
        cancel,
        &ir_decodes,
        selections,
        limits,
        !graph.protocol_order().is_empty() || probe.repeated_read_index_rewrite(),
        None,
        probe,
        source_owner,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
    {
        Ok((emission, nodes)) => (Some(emission), Some(nodes)),
        Err(EmitRefusal::NothingToEmit { .. }) if !graph.protocol_refusals().is_empty() => {
            (None, None)
        }
        Err(refusal) => return Err(refusal),
    };
    let ids = StructuralIds::default();
    let mut structural_nodes = structural_nodes;
    if let Some(nodes) = structural_nodes.as_mut() {
        read_index_segments(&ids, nodes, &mut Vec::new(), probe)?;
    }
    let mut results = Vec::with_capacity(graph.protocol_order().len());
    let mut first_refusal = None;
    let mut first_incomplete = None;
    for declaration in graph.protocol_order() {
        if let Some(refused) = graph
            .protocol_refusals()
            .iter()
            .find(|refused| refused.declaration == *declaration)
        {
            let refusal = refused
                .refusals
                .first()
                .cloned()
                .ok_or(EmitRefusal::ProtocolResultInvariant)?;
            if let fsl_semantics::check::CheckCause::ResourceExhausted(limit) = &*refusal.cause {
                if limit.kind == fsl_semantics::check::CheckingLimitKind::WorkBudget {
                    first_incomplete.get_or_insert_with(|| (**limit).clone());
                    results.push(ProtocolEmissionResult::Incomplete {
                        declaration: declaration.clone(),
                        limit: (**limit).clone(),
                    });
                    continue;
                }
            }
            first_refusal.get_or_insert_with(|| refusal.clone());
            results.push(ProtocolEmissionResult::Refused {
                declaration: declaration.clone(),
                source_index: refused.source_index,
                declaration_span: refused.declaration_span,
                refusal,
            });
            continue;
        }
        let keys = graph
            .protocol_node_keys(declaration)
            .ok_or(EmitRefusal::ProtocolResultInvariant)?;
        let clause_key = keys
            .clause
            .clone()
            .ok_or(EmitRefusal::ProtocolResultInvariant)?;
        let mut owned_ids = Vec::new();
        for key in keys
            .nodes
            .values()
            .chain(keys.channels.values())
            .chain(keys.roles.values())
            .chain(keys.compensations.values())
            .chain(keys.terminal.iter())
        {
            owned_ids.push(node_id(&ids, key));
        }
        owned_ids.push(node_id(&ids, &clause_key));
        let nodes = if let Some(structural_nodes) = structural_nodes.as_ref() {
            let nodes: Vec<serde_json::Value> = structural_nodes
                .iter()
                .filter(|node| owned_ids.contains(&node.node_id))
                .map(serde_json::to_value)
                .collect::<Result<_, _>>()
                .map_err(encoding)?;
            if !nodes.iter().any(|node| {
                node.get("semantic_form")
                    .and_then(serde_json::Value::as_str)
                    == Some("protocol_clause")
            }) {
                return Err(EmitRefusal::ProtocolResultInvariant);
            }
            nodes
        } else {
            return Err(EmitRefusal::ProtocolResultInvariant);
        };
        results.push(ProtocolEmissionResult::Emitted {
            declaration: declaration.clone(),
            clause_key,
            nodes,
        });
    }
    let aggregate = if let Some(primary) = first_refusal {
        ProtocolEmissionAggregate::Refused { primary }
    } else if let Some(primary) = first_incomplete {
        ProtocolEmissionAggregate::Incomplete { primary }
    } else {
        ProtocolEmissionAggregate::Emitted
    };
    let emission = match aggregate {
        ProtocolEmissionAggregate::Emitted => emission,
        ProtocolEmissionAggregate::Refused { .. }
        | ProtocolEmissionAggregate::Incomplete { .. } => None,
    };
    Ok(ProtocolEmission {
        results,
        aggregate,
        emission,
    })
}

/// Fixture emission of `package`: through its original source operation when
/// it carries a source-use owner, else as a plain link emits. A package that
/// carries an owner refuses raw [`emit_checked`] (FSpec FR-322-AC-666).
#[cfg(feature = "test-support")]
pub fn emit_checked_for_fixture(
    package: &CheckedPackage,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    if package.has_original_source_operation() {
        package.original_source_operation()?.emit_checked(limits)
    } else {
        emit_checked(package, limits)
    }
}

/// As [`emit_checked_for_fixture`], with explicit temporal clock selections.
#[cfg(feature = "test-support")]
pub fn emit_checked_with_temporal_selections_for_fixture(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    if package.has_original_source_operation() {
        package
            .original_source_operation()?
            .emit_with_temporal_selections(selections, limits)
    } else {
        emit_checked_with_temporal_selections(package, selections, limits)
    }
}

/// Emit a checked package with explicit clock configurations for every
/// temporal declaration whose selected profile requires one (FR-050,
/// FR-322-AC-294). Each selection is joined to the checked graph by its exact
/// source document and declaration byte span. The checked clause supplies the
/// clock name, and the emitter supplies its final structural declaration ID.
///
/// This entry point does not use or populate the package's remembered
/// emission: the explicit selections are part of this emission's identity.
pub fn emit_checked_with_temporal_selections(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    emit_checked_with_temporal_selections_and_cancel(
        package,
        selections,
        &source_emission_cancel(package, limits)?,
        limits,
    )
}

/// Emit with exact temporal selections while polling the caller's cancellation
/// handle at the same points as [`emit_checked_with_cancel`].
pub fn emit_checked_with_temporal_selections_and_cancel(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let graph = package.graph();
    emit_package_inner(
        package,
        |location| graph.region(location),
        |_| None,
        cancel,
        &ir_decodes,
        selections,
        limits,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
}

/// Emit an analysis request while retaining a complete canonical node graph
/// when only configured temporal clock selections are missing (FR-621).
/// The retained graph supports identity conversion and supplies no byte facts.
#[implements("FR-621-AC-31")]
pub fn emit_checked_for_analysis(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
) -> crate::AnalysisEmission {
    match source_emission_cancel(package, limits) {
        Ok(cancel) => emit_checked_for_analysis_with_cancel(package, selections, &cancel, limits),
        Err(refusal) => crate::AnalysisEmission::Refused(refusal),
    }
}

/// The analysis emission under the caller's cancellation handle.
#[implements("FR-621-AC-31", "FR-277-AC-16")]
pub fn emit_checked_for_analysis_with_cancel(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
) -> crate::AnalysisEmission {
    emit_checked_for_analysis_impl(package, selections, cancel, limits, None)
}

fn emit_checked_for_analysis_impl(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
    source_owner: Option<&mut UseEmissionBudget>,
) -> crate::AnalysisEmission {
    if let Err(refusal) = require_protocol_results_for_refusals(package) {
        return crate::AnalysisEmission::Refused(refusal);
    }
    let graph = package.graph();
    let mut retained = AnalysisGraphCapture::default();
    let result = emit_package_nodes(
        package,
        |location| graph.region(location),
        |_| None,
        cancel,
        &ir_decodes,
        selections,
        limits,
        false,
        Some(&mut retained),
        &mut NoopEmitProbe,
        source_owner,
    )
    .map(|(emission, _)| emission)
    .map_err(|refusal| locate_output_limit(refusal, graph));
    let result = result.map_err(|refusal| {
        if refusal.limit().is_some()
            || matches!(refusal.code(), Code::Cancelled | Code::ResourceExhausted)
        {
            refusal
        } else {
            retained.refusal.unwrap_or(refusal)
        }
    });
    match (result, retained.graph) {
        (Ok(emission), _) => crate::AnalysisEmission::Complete(emission),
        (Err(refusal @ EmitRefusal::MissingTemporalClockSelection { .. }), Some(graph)) => {
            crate::AnalysisEmission::GraphOnly { graph, refusal }
        }
        (Err(refusal), _) => crate::AnalysisEmission::Refused(refusal),
    }
}

#[derive(Default)]
struct AnalysisGraphCapture {
    graph: Option<crate::EmissionGraph>,
    refusal: Option<EmitRefusal>,
    unavailable: BTreeMap<NodeKey, EmitRefusal>,
}

/// [`emit_checked_with_temporal_selections_and_cancel`] for a library unit a
/// request compiles with its program (FR-099), remembering the emission. The
/// request's clock selections (FR-640) serve its library units too, so the
/// emission under them is the library's one package: its importers link
/// these bytes, and a later [`emit_checked`] of it returns them.
pub fn emit_dependency_with_temporal_selections_and_cancel(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let emission =
        emit_checked_with_temporal_selections_and_cancel(package, selections, cancel, limits)?;
    package.remember_emission(&emission);
    Ok(emission)
}

/// The metadata of a timed clause node with one `expression` occurrence,
/// keyed `id` until the emitter rekeys it.
fn clause_metadata(id: CheckedNodeId) -> TimedNodeMetadata {
    TimedNodeMetadata {
        node_id: id.clone(),
        schema_version: GRAPH_V2.into(),
        semantic_type: id,
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner: None,
    }
}

/// `span` as an emitted region's `(start, end)`.
fn span_region(span: fsl_foundation::Span) -> (u64, u64) {
    (span.start as u64, span.end as u64)
}

fn claim_binding(name: &str, value: CheckedTerm) -> CheckedTerm {
    CheckedTerm::Binding {
        name: name.into(),
        binder: None,
        value: Box::new(value),
    }
}

fn claim_aggregate(members: Vec<CheckedTerm>) -> CheckedTerm {
    CheckedTerm::Aggregate {
        members,
        temporal_profile: None,
    }
}

fn claim_literal(
    type_id: &CheckedNodeId,
    kind: LiteralKind,
    value: String,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Literal {
        type_id: type_id.clone(),
        value_kind: kind,
        value: checked_literal_json(&value)?,
    })
}

/// A literal's value as the checked-JSON handle the V2 term carries.
fn checked_literal_json(
    value: &impl serde::Serialize,
) -> Result<filament_contract_model::CheckedJson, EmitRefusal> {
    filament_contract_model::CheckedJson::from_serializable(value)
        .map_err(|_| EmitRefusal::LiteralEncoding)
}

fn claim_text(type_id: &CheckedNodeId, value: &str) -> Result<CheckedTerm, EmitRefusal> {
    claim_literal(type_id, LiteralKind::Text, value.to_owned())
}

fn claim_quantity(
    type_id: &CheckedNodeId,
    value: &filament_exact::Rational,
) -> Result<CheckedTerm, EmitRefusal> {
    claim_literal(type_id, LiteralKind::Quantity, quantity_spelling(value))
}

fn schedulability_claim_body(
    ids: &StructuralIds,
    task_set: &fsl_semantics::check::TaskSet,
    claim: &CheckedScheduleClaim,
    text_type: &CheckedNodeId,
    integer_type: &CheckedNodeId,
) -> Result<CheckedTerm, EmitRefusal> {
    let unit = task_set
        .unit
        .as_ref()
        .ok_or(EmitRefusal::SourceMapInvariant)?;
    let unit_type = node_id(ids, &unit.node);
    let (kind, policy, task, bound) = match &claim.claim {
        ScheduleClaim::Schedulable(policy) => (
            "schedulable",
            *policy,
            claim_aggregate(Vec::new()),
            claim_aggregate(Vec::new()),
        ),
        ScheduleClaim::Response { task, bound } => (
            "response",
            SchedulingPolicy::FixedPriority,
            claim_text(text_type, task)?,
            claim_quantity(&unit_type, bound)?,
        ),
    };
    let policy = match policy {
        SchedulingPolicy::FixedPriority => "fixed-priority",
        SchedulingPolicy::Edf => "edf",
        SchedulingPolicy::Amc => "amc",
    };
    let mut tasks = task_set.tasks.iter().collect::<Vec<_>>();
    tasks.sort_by(|left, right| left.name.cmp(&right.name));
    let tasks = tasks
        .into_iter()
        .map(|task| {
            let (arrival, period) = match &task.arrival {
                Arrival::Periodic { period } => ("periodic", period),
                Arrival::Sporadic { min_interarrival } => ("sporadic", min_interarrival),
            };
            let (wcet, wcet_hi) = match &task.wcet {
                Wcet::Single(wcet) => (wcet, claim_aggregate(Vec::new())),
                Wcet::Dual { lo, hi } => (lo, claim_quantity(&unit_type, hi)?),
            };
            let criticality = match task.criticality {
                fsl_semantics::check::Criticality::Lo => "lo",
                fsl_semantics::check::Criticality::Hi => "hi",
            };
            let priority = match task.priority {
                Some(value) => {
                    claim_literal(integer_type, LiteralKind::Integer, value.to_string())?
                }
                None => claim_aggregate(Vec::new()),
            };
            Ok(claim_aggregate(vec![
                claim_binding("name", claim_text(text_type, &task.name)?),
                claim_binding("arrival", claim_text(text_type, arrival)?),
                claim_binding("period", claim_quantity(&unit_type, period)?),
                claim_binding("deadline", claim_quantity(&unit_type, &task.deadline)?),
                claim_binding("bcet", claim_quantity(&unit_type, &task.bcet)?),
                claim_binding("wcet", claim_quantity(&unit_type, wcet)?),
                claim_binding("wcet_hi", wcet_hi),
                claim_binding("criticality", claim_text(text_type, criticality)?),
                claim_binding("priority", priority),
                claim_binding("jitter", claim_quantity(&unit_type, &task.jitter)?),
                claim_binding("blocking", claim_quantity(&unit_type, &task.blocking)?),
            ]))
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    Ok(claim_aggregate(vec![
        claim_binding("kind", claim_text(text_type, kind)?),
        claim_binding("policy", claim_text(text_type, policy)?),
        claim_binding("task", task),
        claim_binding("bound", bound),
        claim_binding("tasks", claim_aggregate(tasks)),
    ]))
}

/// The checked claims grouped by the node their normalized body keys. A
/// checked claim without a node key would be silently unemitted, so it is
/// refused as a broken invariant of the checker.
fn claims_by_node(
    claims: &[CheckedScheduleClaim],
) -> Result<BTreeMap<NodeKey, Vec<&CheckedScheduleClaim>>, EmitRefusal> {
    let mut by_node: BTreeMap<NodeKey, Vec<&CheckedScheduleClaim>> = BTreeMap::new();
    for claim in claims {
        let id = claim.node_id().ok_or(EmitRefusal::SourceMapInvariant)?;
        by_node.entry(id.clone()).or_default().push(claim);
    }
    Ok(by_node)
}

fn append_schedulability_claims(
    ids: &StructuralIds,
    graph: &CheckedGraph,
    task_sets: &CheckedTaskSets,
    source: &RawSourceRef,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
) -> Result<Vec<filament_contract_model::CheckedSchedulabilityClaimRow>, EmitRefusal> {
    let by_node = claims_by_node(task_sets.claims())?;
    if by_node.is_empty() {
        return Ok(Vec::new());
    }
    let mut nominal_nodes = graph.source_time_nominal_nodes().collect::<Vec<_>>();
    nominal_nodes.sort_by(|left, right| left.key.cmp(&right.key));
    for nominal in nominal_nodes {
        let id = node_id(ids, &nominal.key);
        if nodes.iter().any(|node| node.node_id == id) {
            continue;
        }
        let span = nominal.name_span().ok_or(EmitRefusal::SourceMapInvariant)?;
        let region = SourceRegion::new(source.clone(), span.start as u64, span.end as u64)
            .map_err(encoding)?;
        let owner = match &nominal.origin {
            TimeNominalOrigin::Source { owner, .. } => CheckedNodeOwner::Source {
                authority: owner.authority.as_str().into(),
                identity: owner.identity.as_str().into(),
            },
            TimeNominalOrigin::Model(_) => return Err(EmitRefusal::SourceMapInvariant),
        };
        let declaration = nominal.declaration().map(|segments| CheckedDeclaration {
            qualified_name: segments
                .iter()
                .map(|segment| segment.as_str().into())
                .collect(),
        });
        let semantic_type = if nominal.form == TimeNominalForm::Unit {
            nominal
                .dependencies
                .first()
                .map(|key| node_id(ids, key))
                .ok_or(EmitRefusal::SourceMapInvariant)?
        } else {
            id.clone()
        };
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        };
        source_map.push(CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: id.clone(),
            role: occurrence.role.clone(),
            ordinal: occurrence.ordinal,
            regions: vec![CheckedSourceRegion {
                source: source_artifact(source),
                start: region.start(),
                end: region.end(),
            }],
        });
        let body = nominal
            .nominal_payload()
            .map(|payload| nominal_term(ids, &nominal.key, payload, &BTreeSet::new()))
            .transpose()?
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let node = CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: CheckedNodeTag::ScalarType.as_wire().into(),
            semantic_form: nominal.form.as_str().into(),
            semantic_type,
            dependencies: nominal
                .dependencies
                .iter()
                .map(|key| node_id(ids, key))
                .collect(),
            occurrences: vec![occurrence],
            recursion_group: None,
            declaration,
            owner: Some(owner),
            body,
        };
        let at = nodes.partition_point(|existing| existing.node_id < node.node_id);
        nodes.insert(at, node);
    }
    let package = by_node
        .keys()
        .next()
        .ok_or(EmitRefusal::SourceMapInvariant)?
        .package();
    let text_type = node_id(
        ids,
        fsl_semantics::check::builtin_text_type_key(package).map_err(encoding)?,
    );
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(package).map_err(encoding)?,
    );
    let boolean_key = fsl_semantics::check::builtin_boolean_type_key(package).map_err(encoding)?;
    let boolean_type = node_id(ids, boolean_key);
    let span = by_node
        .values()
        .next()
        .and_then(|claims| claims.first())
        .ok_or(EmitRefusal::SourceMapInvariant)?
        .span;
    let generated_region =
        SourceRegion::new(source.clone(), span.start as u64, span.end as u64).map_err(encoding)?;
    let generated = CheckedSourceRegion {
        source: source_artifact(source),
        start: generated_region.start(),
        end: generated_region.end(),
    };
    push_scalar_type(nodes, source_map, &text_type, "text", &generated);
    push_scalar_type(nodes, source_map, &integer_type, "integer", &generated);
    push_scalar_type(nodes, source_map, &boolean_type, "boolean", &generated);
    let mut rows = Vec::new();
    for (key, claims) in by_node {
        let first = *claims.first().ok_or(EmitRefusal::SourceMapInvariant)?;
        let task_set = task_sets
            .task_set_of(first)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let id = node_id(ids, &key);
        let mut occurrences = claims
            .iter()
            .map(|claim| {
                claim
                    .occurrence()
                    .map(|occurrence| occurrence.origin().ordinal())
                    .ok_or(EmitRefusal::SourceMapInvariant)
            })
            .collect::<Result<Vec<_>, _>>()?;
        occurrences.sort_unstable();
        occurrences.dedup();
        for ordinal in &occurrences {
            let claim = claims
                .iter()
                .copied()
                .find(|claim| {
                    claim
                        .occurrence()
                        .is_some_and(|occurrence| occurrence.origin().ordinal() == *ordinal)
                })
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let region = SourceRegion::new(
                source.clone(),
                claim.span.start as u64,
                claim.span.end as u64,
            )
            .map_err(encoding)?;
            source_map.push(CheckedSourceMapEntry {
                temporal_intervals: None,
                node_id: id.clone(),
                role: CheckedOccurrenceRole::Claim,
                ordinal: *ordinal,
                regions: vec![CheckedSourceRegion {
                    source: source_artifact(source),
                    start: region.start(),
                    end: region.end(),
                }],
            });
            rows.push(filament_contract_model::CheckedSchedulabilityClaimRow {
                declaration: id.clone(),
                occurrence: *ordinal,
                task_set: claim.task_set.as_str().into(),
                release_bindings: if matches!(
                    &claim.claim,
                    fsl_semantics::check::ScheduleClaim::Schedulable(_)
                ) {
                    let mut bindings = task_sets
                        .releases()
                        .iter()
                        .filter(|release| release.task_set() == claim.task_set)
                        .map(|release| {
                            let operation = release.operation();
                            let selected_model_identity = operation.key().package.as_str();
                            let declaring_key = operation
                                .declaring_key()
                                .and_then(|key| {
                                    fsl_semantics::model::key::declaring_node_key(
                                        key,
                                        graph.package_name(),
                                    )
                                })
                                .ok_or(EmitRefusal::SourceMapInvariant)?;
                            Ok(
                                filament_contract_model::CheckedSchedulabilityReleaseBinding {
                                    task_name: release.task().into(),
                                    selected_model_identity: selected_model_identity.into(),
                                    operation_declaring_identity: node_id(ids, &declaring_key),
                                    operation_member: operation.name().into(),
                                },
                            )
                        })
                        .collect::<Result<Vec<_>, EmitRefusal>>()?;
                    bindings.sort_by(|left, right| {
                        let left_owner = &left.operation_declaring_identity;
                        let right_owner = &right.operation_declaring_identity;
                        (
                            &left.task_name,
                            &left.selected_model_identity,
                            &left_owner.package,
                            &left_owner.path,
                            left_owner.ordinal,
                            &left.operation_member,
                        )
                            .cmp(&(
                                &right.task_name,
                                &right.selected_model_identity,
                                &right_owner.package,
                                &right_owner.path,
                                right_owner.ordinal,
                                &right.operation_member,
                            ))
                    });
                    bindings
                } else {
                    Vec::new()
                },
                mode_switch_bindings: {
                    let mut bindings = task_sets
                        .mode_switches()
                        .iter()
                        .filter(|mode| mode.task_set() == claim.task_set)
                        .map(|mode| {
                            let operation = mode.operation();
                            let selected_model_identity = operation.key().package.as_str();
                            let declaring_key = operation
                                .declaring_key()
                                .and_then(|key| {
                                    fsl_semantics::model::key::declaring_node_key(
                                        key,
                                        graph.package_name(),
                                    )
                                })
                                .ok_or(EmitRefusal::SourceMapInvariant)?;
                            Ok(
                                filament_contract_model::CheckedSchedulabilityModeSwitchBinding {
                                    selected_model_identity: selected_model_identity.into(),
                                    operation_declaring_identity: node_id(ids, &declaring_key),
                                    operation_member: operation.name().into(),
                                },
                            )
                        })
                        .collect::<Result<Vec<_>, EmitRefusal>>()?;
                    bindings.sort_by(|left, right| {
                        let left_owner = &left.operation_declaring_identity;
                        let right_owner = &right.operation_declaring_identity;
                        (
                            &left.selected_model_identity,
                            &left_owner.package,
                            &left_owner.path,
                            left_owner.ordinal,
                            &left.operation_member,
                        )
                            .cmp(&(
                                &right.selected_model_identity,
                                &right_owner.package,
                                &right_owner.path,
                                right_owner.ordinal,
                                &right.operation_member,
                            ))
                    });
                    bindings
                },
            });
        }
        let node = CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: CheckedNodeTag::Claim.as_wire().into(),
            semantic_form: "schedulability".into(),
            semantic_type: boolean_type.clone(),
            dependencies: Vec::new(),
            occurrences: occurrences
                .iter()
                .map(|ordinal| CheckedOccurrence {
                    role: CheckedOccurrenceRole::Claim,
                    ordinal: *ordinal,
                })
                .collect(),
            recursion_group: None,
            declaration: None,
            owner: None,
            body: schedulability_claim_body(ids, task_set, first, &text_type, &integer_type)?,
        };
        let at = nodes.partition_point(|existing| existing.node_id < node.node_id);
        nodes.insert(at, node);
    }
    rows.sort_by(|left, right| {
        (&left.declaration, left.occurrence).cmp(&(&right.declaration, right.occurrence))
    });
    Ok(rows)
}

/// The wire comparison of a checked clock comparison.
fn clock_comparison(op: fsl_semantics::check::ClockOp) -> ClockComparison {
    use fsl_semantics::check::ClockOp;
    match op {
        ClockOp::Less => ClockComparison::Lt,
        ClockOp::LessOrEqual => ClockComparison::Le,
        ClockOp::Equal => ClockComparison::Eq,
        ClockOp::GreaterOrEqual => ClockComparison::Ge,
        ClockOp::Greater => ClockComparison::Gt,
    }
}

/// Add the node `metadata` stands for, or a further occurrence of an equal
/// node already written, located at `region`; returns the node's id.
fn occur(
    metadata: &mut TimedNodeMetadata,
    region: (u64, u64),
    regions: &mut BTreeMap<CheckedNodeId, Vec<(u64, u64)>>,
    fresh: bool,
) -> CheckedNodeId {
    if !fresh {
        let ordinal = metadata.occurrences.len() as u64;
        metadata.occurrences.push(CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal,
        });
    }
    regions
        .entry(metadata.node_id.clone())
        .or_default()
        .push(region);
    metadata.node_id.clone()
}

/// FSpec FR-322 "Clock-reading predicate expression": the root lists every
/// `clock_constraint` a claim's `clock_predicate` names. S3 wrote the node,
/// so it is emitted with the graph and only listed here; one equal to a
/// guard's or invariant's constraint is listed once, by that constraint, and
/// the two nodes merge once their ids are final.
#[implements("FR-254-AC-14")]
fn list_claim_constraints(
    ids: &StructuralIds,
    model: &mut CheckedTimedModel,
    claimed: &[(fsl_semantics::check::ConstraintNodes, NodeKey)],
    unit: &CheckedNodeId,
) -> Result<(), EmitRefusal> {
    use fsl_semantics::check::ConstraintTargetNodes;
    for (written, node) in claimed {
        let ConstraintTargetNodes::Place {
            clock,
            owner,
            slots,
        } = &written.target
        else {
            return Err(EmitRefusal::TimedModelWriterInvariant(
                "a claim constraint names a clock place",
            ));
        };
        let target = CheckedConstraintTarget::Place {
            place: model
                .clock_places
                .get(clock.index())
                .map(|place| place.metadata.node_id.clone())
                .ok_or(EmitRefusal::TimedModelWriterInvariant(
                    "a clause names a clock with no place",
                ))?,
            owner: node_id(ids, owner),
            slots: slots.iter().map(|key| node_id(ids, key)).collect(),
        };
        let comparison = clock_comparison(written.comparison);
        let bound = quantity_spelling(&written.bound);
        if model.constraints.iter().any(|held| {
            held.target == target && held.comparison == comparison && held.bound == bound
        }) {
            continue;
        }
        let mut metadata = clause_metadata(node_id(ids, node));
        metadata.occurrences.push(CheckedOccurrence {
            role: CheckedOccurrenceRole::Expression,
            ordinal: 0,
        });
        model.constraints.push(CheckedClockConstraint {
            metadata,
            target,
            comparison,
            bound,
            bound_type: unit.clone(),
        });
    }
    Ok(())
}

/// FSpec FR-322 "Clause nodes": the `clock_constraint`, `clock_guard`,
/// `clock_reset` and `time_invariant` nodes of `clauses` added to `model`,
/// each located at its own source span. `places` holds each clock's
/// `clock_place` by clock index and `unit` is the root's unit node. Clause
/// nodes of equal content are one node with one `expression` occurrence at
/// each source (FR-322: a node has one or more occurrences), listed once;
/// the root lists every constraint a part or an invariant names.
fn write_clauses(
    ids: &StructuralIds,
    model: &mut CheckedTimedModel,
    clauses: &fsl_semantics::check::TimedClauseNodes,
    places: &[CheckedNodeId],
    unit: &CheckedNodeId,
    placeholder: &dyn Fn(&str) -> Result<CheckedNodeId, EmitRefusal>,
    regions: &mut BTreeMap<CheckedNodeId, Vec<(u64, u64)>>,
) -> Result<(), EmitRefusal> {
    use fsl_semantics::check::{ConstraintTargetNodes, ResetTargetNodes};
    let place = |clock: fsl_semantics::check::ClockId| {
        places
            .get(clock.index())
            .cloned()
            .ok_or(EmitRefusal::TimedModelWriterInvariant(
                "a clause names a clock with no place",
            ))
    };
    let constraint = |model: &mut CheckedTimedModel,
                      regions: &mut BTreeMap<CheckedNodeId, Vec<(u64, u64)>>,
                      written: &fsl_semantics::check::ConstraintNodes|
     -> Result<CheckedNodeId, EmitRefusal> {
        let target = match &written.target {
            ConstraintTargetNodes::Place {
                clock,
                owner,
                slots,
            } => CheckedConstraintTarget::Place {
                place: place(*clock)?,
                owner: node_id(ids, owner),
                slots: slots.iter().map(|key| node_id(ids, key)).collect(),
            },
            ConstraintTargetNodes::Parameter {
                operation,
                parameter,
            } => CheckedConstraintTarget::Parameter {
                operation: node_id(ids, operation),
                parameter: parameter.clone(),
            },
        };
        let comparison = clock_comparison(written.comparison);
        let bound = quantity_spelling(&written.bound);
        let region = span_region(written.span);
        if let Some(held) = model.constraints.iter_mut().find(|held| {
            held.target == target && held.comparison == comparison && held.bound == bound
        }) {
            return Ok(occur(&mut held.metadata, region, regions, false));
        }
        let mut metadata = clause_metadata(placeholder(&format!(
            "constraint-{}",
            model.constraints.len()
        ))?);
        let id = occur(&mut metadata, region, regions, true);
        model.constraints.push(CheckedClockConstraint {
            metadata,
            target,
            comparison,
            bound,
            bound_type: unit.clone(),
        });
        Ok(id)
    };
    for guard in &clauses.guards {
        let mut parts = Vec::with_capacity(guard.parts.len());
        for part in &guard.parts {
            let mut constraints = Vec::with_capacity(part.constraints.len());
            for written in &part.constraints {
                let id = constraint(model, regions, written)?;
                if !constraints.contains(&id) {
                    constraints.push(id);
                }
            }
            parts.push(CheckedGuardPart {
                predicate: node_id(ids, &part.predicate),
                binders: part.binders.iter().map(|key| node_id(ids, key)).collect(),
                quantifier: None,
                constraints,
            });
        }
        let mut metadata = clause_metadata(placeholder(&format!("guard-{}", model.guards.len()))?);
        occur(&mut metadata, span_region(guard.span), regions, true);
        model.guards.push(CheckedClockGuard {
            metadata,
            operation: node_id(ids, &guard.operation),
            parts,
            point_anchor: guard.point_anchor.as_ref().map(|key| node_id(ids, key)),
        });
    }
    for invariant in &clauses.invariants {
        let mut bounds = Vec::with_capacity(invariant.bounds.len());
        for written in &invariant.bounds {
            let id = constraint(model, regions, written)?;
            if !bounds.contains(&id) {
                bounds.push(id);
            }
        }
        let predicate = node_id(ids, &invariant.predicate);
        let region = span_region(invariant.span);
        if let Some(held) = model.invariants.iter_mut().find(|held| {
            held.predicate == predicate
                && held.binders
                    == invariant
                        .binders
                        .iter()
                        .map(|key| node_id(ids, key))
                        .collect::<Vec<_>>()
                && held.bounds == bounds
        }) {
            occur(&mut held.metadata, region, regions, false);
            continue;
        }
        let mut metadata = clause_metadata(placeholder(&format!(
            "invariant-{}",
            model.invariants.len()
        ))?);
        occur(&mut metadata, region, regions, true);
        model.invariants.push(CheckedTimeInvariant {
            metadata,
            predicate,
            binders: invariant
                .binders
                .iter()
                .map(|key| node_id(ids, key))
                .collect(),
            bounds,
        });
    }
    for reset in &clauses.resets {
        let target = match &reset.target {
            ResetTargetNodes::Place {
                clock,
                owner,
                slots,
                binders,
                condition,
            } => CheckedResetTarget::Place {
                place: place(*clock)?,
                owner: node_id(ids, owner),
                slots: slots.iter().map(|key| node_id(ids, key)).collect(),
                binders: binders.iter().map(|key| node_id(ids, key)).collect(),
                condition: node_id(ids, condition),
            },
            ResetTargetNodes::Parameter { parameter } => CheckedResetTarget::Parameter {
                parameter: parameter.clone(),
            },
        };
        let operation = node_id(ids, &reset.operation);
        let point_anchor = reset.point_anchor.as_ref().map(|key| node_id(ids, key));
        let value = quantity_spelling(&reset.value);
        let region = span_region(reset.span);
        if let Some(held) = model.resets.iter_mut().find(|held| {
            held.operation == operation
                && held.point_anchor == point_anchor
                && held.target == target
                && held.value == value
        }) {
            occur(&mut held.metadata, region, regions, false);
            continue;
        }
        let mut metadata = clause_metadata(placeholder(&format!("reset-{}", model.resets.len()))?);
        occur(&mut metadata, region, regions, true);
        model.resets.push(CheckedClockReset {
            metadata,
            operation,
            target,
            value,
            value_type: unit.clone(),
            point_anchor,
        });
    }
    Ok(())
}

/// Add the built-in scalar type node `id` of `form` (FSpec FR-092) to
/// `nodes`, with a `generated` source-map entry at `region`, unless the
/// graph holds it already: a timed node's literal or selector type.
fn push_scalar_type(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    id: &CheckedNodeId,
    form: &str,
    region: &CheckedSourceRegion,
) {
    if nodes.iter().any(|node| node.node_id == *id) {
        return;
    }
    push_scalar_type_unchecked(nodes, source_map, id, form, region);
}

fn push_scalar_type_indexed(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    existing_node_ids: &mut BTreeSet<CheckedNodeId>,
    id: &CheckedNodeId,
    form: &str,
    region: &CheckedSourceRegion,
) {
    if !existing_node_ids.insert(id.clone()) {
        return;
    }
    push_scalar_type_unchecked(nodes, source_map, id, form, region);
}

fn push_scalar_type_unchecked(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    id: &CheckedNodeId,
    form: &str,
    region: &CheckedSourceRegion,
) {
    let occurrence = CheckedOccurrence {
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
    };
    source_map.push(CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: id.clone(),
        role: occurrence.role.clone(),
        ordinal: occurrence.ordinal,
        regions: vec![region.clone()],
    });
    nodes.push(CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: id.clone(),
        schema_version: GRAPH_V2.into(),
        node_tag: CheckedNodeTag::ScalarType.as_wire().into(),
        semantic_form: form.into(),
        semantic_type: id.clone(),
        dependencies: Vec::new(),
        occurrences: vec![occurrence],
        recursion_group: None,
        declaration: None,
        owner: None,
        body: CheckedTerm::Aggregate {
            members: Vec::new(),
            temporal_profile: None,
        },
    });
}

/// Replace every `NodeRef` of `data` equal to `old` with `new`: the identity
/// map `rekey_timed_model_nodes` applies to the graph, applied to the sidecar.
#[implements("FR-531-AC-65", "FR-531-AC-68")]
fn replace_term_data_node(
    data: &mut filament_contract_model::CheckedTermDataV2,
    changes: &[(CheckedNodeId, CheckedNodeId)],
    use_budget: Option<&mut UseEmissionBudget>,
) -> Result<(), EmitRefusal> {
    if let Some(budget) = use_budget {
        use fsl_semantics::check::SourceUseBudget;
        use use_locations::UseProducerBudget;
        for (index, row) in data.use_locations.iter().flatten().enumerate() {
            let locus = fsl_semantics::check::SourceUseLocus::OutputRow(index);
            for _ in changes {
                budget.charge(
                    filament_contract_model::NativeJoinChargeKind::Work,
                    1,
                    locus,
                )?;
            }
            for id in [&row.application, &row.root.declaration] {
                let mut current = id.clone();
                for (old, new) in changes {
                    if current == *old {
                        budget.node_copy(new, locus)?;
                        current = new.clone();
                    }
                }
            }
        }
    }
    map_term_data_node_ids(data, |id| {
        // Preserve the old sequential-replacement semantics while walking
        // the sidecar only once for this rekey pass.
        for (old, new) in changes {
            if id == old {
                *id = new.clone();
            }
        }
    });
    Ok(())
}

/// Rewrite checked-term node ids by structural-key lookup, visiting the
/// sidecar once regardless of the number of timed substitutions.
#[implements("FSpec-FR-322-AC-120")]
fn replace_term_data_nodes_by_key(
    data: &mut filament_contract_model::CheckedTermDataV2,
    changes: &NodeReplacements<'_>,
) {
    map_term_data_node_ids(data, |id| {
        if let Some(replacement) = mapped_node_id(id, changes) {
            *id = replacement;
        }
    });
}

/// Visit every typed node identity slot held by checked term data.
fn map_term_data_node_ids(
    data: &mut filament_contract_model::CheckedTermDataV2,
    mut fix: impl FnMut(&mut CheckedNodeId),
) {
    use filament_contract_model::{
        CheckedBodyLocationOrigin, CheckedResolvedEqualityUnitForm as UnitForm,
    };
    for row in &mut data.equality_decisions {
        fix(&mut row.application);
        for operand in [&mut row.left, &mut row.right] {
            fix(&mut operand.source_type);
            if let Some(target) = &mut operand.conversion_target {
                fix(target);
            }
        }
        for unit in &mut row.units {
            fix(&mut unit.quantity_type);
            fix(&mut unit.unit);
            match &mut unit.form {
                UnitForm::Declared {
                    dimension_node,
                    dimension_terms,
                    root_unit,
                    path,
                } => {
                    fix(dimension_node);
                    fix(root_unit);
                    dimension_terms
                        .iter_mut()
                        .for_each(|term| fix(&mut term.dimension));
                    path.iter_mut().for_each(|edge| fix(&mut edge.target));
                }
                UnitForm::Compound {
                    dimension_terms,
                    terms,
                } => {
                    dimension_terms
                        .iter_mut()
                        .for_each(|term| fix(&mut term.dimension));
                    terms.iter_mut().for_each(|term| fix(&mut term.root_unit));
                }
            }
        }
        for member in &mut row.enum_members {
            fix(&mut member.enum_type);
            fix(&mut member.member);
        }
    }
    for row in &mut data.protocol_locations {
        fix(&mut row.application);
    }
    for table in &mut data.dispatch_tables {
        fix(&mut table.application);
        fix(&mut table.operation.declaring);
        fix(&mut table.context);
        for candidate in &mut table.candidates {
            fix(&mut candidate.selected_operation.declaring);
            fix(&mut candidate.operation_body);
            if let Some(precondition) = &mut candidate.effective_precondition {
                fix(precondition);
            }
        }
    }
    for claim in &mut data.probabilistic_claims {
        fix(&mut claim.declaration);
    }
    for row in &mut data.body_locations {
        fix(&mut row.application);
        let CheckedBodyLocationOrigin::FunctionBody { function, .. } = &mut row.location.origin;
        fix(function);
    }
    for row in data.use_locations.iter_mut().flatten() {
        for id in [&mut row.application, &mut row.root.declaration] {
            fix(id);
        }
    }
}

/// Replace producer-local temporary timed identities with their structural
/// identities. Timed graph edges are acyclic, so each pass resolves another
/// level of references until every node and source-map entry agrees.
#[implements("FR-531-AC-68", "FSpec-FR-322-AC-120")]
fn rekey_timed_model_nodes(
    ids: &StructuralIds,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    term_data: &mut Option<filament_contract_model::CheckedTermDataV2>,
    use_budget: &mut UseEmissionBudget,
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let mut substitutions = Vec::new();
    let mut keys = ids.key_reader();
    let timed_count = nodes
        .iter()
        .filter(|node| {
            CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
        })
        .count();
    for _ in 0..=timed_count.saturating_mul(timed_count).max(1) {
        let mut changes = Vec::new();
        for node in nodes.iter_mut().filter(|node| {
            CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
        }) {
            node.dependencies = body_reference_targets(&node.body);
            let new = timed_model_node_id(ids, &mut keys, node)?;
            if new != node.node_id {
                changes.push((node.node_id.clone(), new));
            }
        }
        if changes.is_empty() {
            return Ok(substitutions);
        }
        apply_renames(
            &mut keys,
            changes,
            nodes,
            source_map,
            term_data,
            &mut substitutions,
            Some(&mut *use_budget),
        )?;
    }
    Err(EmitRefusal::TimedModelWriterInvariant(
        "timed-node identity propagation did not converge",
    ))
}

/// Rename each node of `changes` (old id, new id) wherever the graph names
/// it. FR-322 "Operand index segments": a node whose own path holds a renamed
/// node as an operand is renamed with it, so every operand stays a node of the
/// graph.
#[implements("FR-531-AC-68", "FSpec-FR-322-AC-120")]
fn apply_renames(
    keys: &mut StructuralKeys,
    mut changes: Vec<(CheckedNodeId, CheckedNodeId)>,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    term_data: &mut Option<filament_contract_model::CheckedTermDataV2>,
    substitutions: &mut Vec<(NodeKey, NodeKey)>,
    use_budget: Option<&mut UseEmissionBudget>,
) -> Result<(), EmitRefusal> {
    // Several changed operands may meet at one node (for example, a slot
    // domain and its presence predicate). Rebuild each target from its
    // original candidate so no first rewrite hides a later operand.
    let seeds = changes.clone();
    let seed_map = keyed_node_replacements(&seeds);
    let mut settled = false;
    for _ in 0..=nodes.len() {
        let previous = changes.clone();
        let previous_map = keyed_node_replacements(&previous);
        let mut change_positions: BTreeMap<CheckedNodeId, usize> = changes
            .iter()
            .enumerate()
            .map(|(index, (old, _))| (old.clone(), index))
            .collect();
        for node in nodes.iter() {
            let candidate = seed_map
                .get(&node.node_id)
                .map(|(_, replacement)| *replacement)
                .unwrap_or(&node.node_id);
            let replacement = with_keyed_operands(candidate, &previous_map);
            let rekeyed = replacement.as_ref().unwrap_or(candidate);
            if rekeyed != &node.node_id {
                let rekeyed = replacement.unwrap_or_else(|| candidate.clone());
                match change_positions.get(&node.node_id).copied() {
                    Some(index) => changes[index].1 = rekeyed,
                    None => {
                        change_positions.insert(node.node_id.clone(), changes.len());
                        changes.push((node.node_id.clone(), rekeyed));
                    }
                }
            }
        }
        if changes == previous {
            settled = true;
            break;
        }
    }
    if !settled {
        return Err(EmitRefusal::TimedModelWriterInvariant(
            "timed-node operand propagation did not converge",
        ));
    }
    let keyed_changes = keyed_node_replacements(&changes);
    for (old, new) in &changes {
        substitutions.push((
            keys.key(old).map_err(|_| EmitRefusal::SourceMapInvariant)?,
            keys.key(new).map_err(|_| EmitRefusal::SourceMapInvariant)?,
        ));
    }
    for node in nodes.iter_mut() {
        node.map_node_ids(|id| mapped_node_id(id, &keyed_changes));
    }
    for entry in source_map.iter_mut() {
        if let Some(replacement) = mapped_node_id(&entry.node_id, &keyed_changes) {
            entry.node_id = replacement;
        }
    }
    if let Some(data) = term_data.as_mut() {
        if let Some(budget) = use_budget {
            replace_term_data_node(data, &changes, Some(budget))?;
        } else {
            replace_term_data_nodes_by_key(data, &keyed_changes);
        }
    }
    Ok(())
}

/// FSpec FR-322 "Clock-reading predicate expression": put each
/// `clock_predicate`'s constraints and parts in their declared order, which
/// reads final constraint ids, and give the node the id its ordered body
/// derives (FR-322 "Structural identity"). Returns the keys renamed.
#[implements("FR-254-AC-14")]
fn settle_clock_predicates(
    ids: &StructuralIds,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let settled =
        timed_order::order_clock_predicates(nodes, source_map).map_err(EmitRefusal::TimedOrder)?;
    let mut keys = ids.key_reader();
    let mut changes = Vec::with_capacity(settled.len());
    for (at, parts) in settled {
        let node = nodes.get_mut(at).ok_or(EmitRefusal::SourceMapInvariant)?;
        node.dependencies = body_reference_targets(&node.body);
        let mut keyed = Vec::with_capacity(parts.len());
        for part in &parts {
            let members = part
                .iter()
                .map(|reference| admitted_key(&mut keys, reference))
                .collect::<Result<Vec<_>, _>>()?;
            keyed.push(members);
        }
        let operands = fsl_semantics::check::clock_predicate_operands(
            keyed
                .iter()
                .filter_map(|members| members.split_first())
                .map(|(predicate, constraints)| (predicate, constraints.iter().collect())),
        );
        let key = fsl_semantics::check::derived_node_key(
            node.node_id.package.as_ref(),
            NodeTag::Expression,
            &node.semantic_form,
            operands,
            // A predicate is its content; S3's ordinal follows lowering order.
            0,
        )
        .map_err(encoding)?;
        let new = node_id(ids, &key);
        if new != node.node_id {
            changes.push((node.node_id.clone(), new));
        }
    }
    let mut substitutions = Vec::new();
    if !changes.is_empty() {
        apply_renames(
            &mut keys,
            changes,
            nodes,
            source_map,
            &mut None,
            &mut substitutions,
            None,
        )?;
    }
    order_dependencies(nodes, EmitRefusal::TimedModelWriterInvariant)?;
    Ok(substitutions)
}

/// FSpec FR-322: a node's `dependencies` ascend by the structural keys of
/// the nodes they name. A renamed entry changes the structural key of every
/// node that holds it as an operand (a call of the entry), so the order of a
/// node depending on two such calls can change; each list is sorted again by
/// the final keys. A list naming a node this graph does not hold (a dependency
/// package's node, which no rename reaches) keeps its order. Both re-encoding
/// writers (the monitor plan and the timed models) share this function; each
/// names its own invariant refusal.
fn order_dependencies(
    nodes: &mut [CheckedSemanticNodeV2],
    invariant: fn(&'static str) -> EmitRefusal,
) -> Result<(), EmitRefusal> {
    let graph =
        fsl_semantics::check::wire_id::WireGraph::new(nodes.iter().map(|node| &node.node_id))
            .map_err(|_| invariant("the writer's graph ids resolve"))?;
    for node in nodes.iter_mut() {
        let Ok(mut keyed) = node
            .dependencies
            .iter()
            .map(|id| graph.key(id).map(|key| (key, id.clone())))
            .collect::<Result<Vec<_>, _>>()
        else {
            continue;
        };
        keyed.sort_by(|(left, _), (right, _)| left.cmp(right));
        node.dependencies = keyed.into_iter().map(|(_, id)| id).collect();
    }
    Ok(())
}

/// The key `key` has now: the timed writer gives a `clock_constraint`, the
/// `clock_predicate` holding it and the claim naming that one new ids after
/// S3 keyed them (`renamed`, oldest first).
#[implements("FR-254-AC-14")]
fn current_key<'k>(renamed: &'k [(NodeKey, NodeKey)], key: &'k NodeKey) -> &'k NodeKey {
    renamed.iter().fold(
        key,
        |current, (old, new)| {
            if current == old {
                new
            } else {
                current
            }
        },
    )
}

/// Resolve original producer keys only through the timed substitutions the
/// writer actually applied. The shared index keeps its one key per final node
/// so consumers that reverse it never choose between identity aliases.
fn producer_node_ids_after_timed_rekey(
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    substitutions: &[(NodeKey, NodeKey)],
) -> Result<HashMap<NodeKey, CheckedNodeId>, EmitRefusal> {
    let mut producer_ids = emitted.clone();
    for (old, new) in substitutions.iter().rev() {
        let final_id = producer_ids
            .get(new)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        producer_ids.insert(old.clone(), final_id);
    }
    Ok(producer_ids)
}

type NodeReplacements<'a> = BTreeMap<&'a CheckedNodeId, (usize, &'a CheckedNodeId)>;

/// Index an immutable replacement snapshot, retaining the last duplicate old ID.
#[implements("FSpec-FR-322-AC-120")]
fn keyed_node_replacements(changes: &[(CheckedNodeId, CheckedNodeId)]) -> NodeReplacements<'_> {
    changes
        .iter()
        .enumerate()
        .map(|(index, (old, new))| (old, (index, new)))
        .collect()
}

/// Resolve one exact node-id replacement chain by checked node id.
#[implements("FSpec-FR-322-AC-120")]
fn mapped_node_id(id: &CheckedNodeId, changes: &NodeReplacements<'_>) -> Option<CheckedNodeId> {
    let mut current = id;
    let mut next_index = 0;
    for _ in 0..=changes.len() {
        let Some((index, replacement)) = changes.get(current) else {
            break;
        };
        // The prior implementation visited replacements once in their
        // original order. Only a later entry may rewrite this result again.
        if *index < next_index {
            break;
        }
        current = replacement;
        next_index = *index + 1;
    }
    (current != id).then(|| current.clone())
}

/// Replace each direct operand using keyed substitutions, or `None` when the
/// id holds no changed operand.
#[implements("FSpec-FR-322-AC-120")]
fn with_keyed_operands(
    id: &CheckedNodeId,
    changes: &NodeReplacements<'_>,
) -> Option<CheckedNodeId> {
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let mut path: Option<Vec<Segment>> = None;
    for (at, segment) in id.path.iter().enumerate() {
        let replacement = match segment {
            Segment::Node(operand) => mapped_node_id(operand, changes),
            Segment::Name(_)
            | Segment::Index(_)
            | Segment::Operand(_)
            | Segment::Dependency { .. } => None,
        };
        if let Some(replacement) = replacement {
            let path = path.get_or_insert_with(|| {
                let mut path = Vec::with_capacity(id.path.len());
                path.extend_from_slice(&id.path[..at]);
                path
            });
            path.push(Segment::Node(std::sync::Arc::new(replacement)));
        } else if let Some(path) = &mut path {
            path.push(segment.clone());
        }
    }
    path.map(|path| CheckedNodeId {
        package: id.package.clone(),
        path,
        ordinal: id.ordinal,
    })
}

/// The FSpec FR-322 producer identity for a timed node. Declared roots keep
/// their qualified declaration path; derived forms flatten their typed body
/// operands after the family and form path segments.
fn timed_model_node_id(
    ids: &StructuralIds,
    keys: &mut StructuralKeys,
    node: &CheckedSemanticNodeV2,
) -> Result<CheckedNodeId, EmitRefusal> {
    if node.recursion_group.is_some() {
        return Err(EmitRefusal::TimedModelWriterInvariant(
            "timed nodes cannot belong to a recursion group",
        ));
    }
    let package = node.node_id.package.as_ref();
    // A claim's `clock_constraint` is emitted under the key S3 gave it, whose
    // ordinal follows lowering order. A constraint is its content (FSpec
    // FR-322 "Clause nodes"), so it takes no ordinal.
    let ordinal =
        fsl_semantics::check::timed_node_ordinal(node.semantic_form.as_ref(), node.node_id.ordinal);
    let key = if let Some(declaration) = &node.declaration {
        fsl_semantics::check::node_path::declared_path(
            declaration
                .qualified_name
                .iter()
                .map(|part| part.to_string())
                .collect::<Vec<_>>(),
        )
        .and_then(|path| fsl_semantics::check::node_path::node_key(package, path, ordinal))
    } else {
        let mut operands = Vec::new();
        timed_body_operands(keys, &node.body, &mut operands)?;
        fsl_semantics::check::derived_node_key(
            package,
            NodeTag::TimedModel,
            &node.semantic_form,
            operands,
            ordinal,
        )
    }
    .map_err(encoding)?;
    Ok(node_id(ids, key))
}

/// Append the literal values, binding names and reference identities of a
/// closed timed body in body order. An IR-validated timed node uses these four
/// term shapes only; any other shape is an internal producer disagreement.
fn timed_body_operands(
    keys: &mut StructuralKeys,
    term: &CheckedTerm,
    operands: &mut Vec<PathSegment>,
) -> Result<(), EmitRefusal> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term {
            CheckedTerm::Aggregate { members, .. } => pending.extend(members.iter().rev()),
            CheckedTerm::Binding { name, value, .. } => {
                fsl_semantics::check::push_timed_binding(operands, name.as_ref());
                pending.push(value);
            }
            CheckedTerm::Reference { target } => {
                fsl_semantics::check::push_timed_reference(operands, &admitted_key(keys, target)?);
            }
            CheckedTerm::Literal { type_id, value, .. } => {
                let type_node = admitted_key(keys, type_id)?;
                let text = value
                    .as_str()
                    .map(str::to_owned)
                    .or_else(|| value.number_text().map(str::to_owned))
                    .ok_or(EmitRefusal::LiteralEncoding)?;
                fsl_semantics::check::push_timed_literal(operands, &type_node, &text);
            }
            _ => {
                return Err(EmitRefusal::TimedModelWriterInvariant(
                    "timed body has a term outside the closed path grammar",
                ));
            }
        }
    }
    Ok(())
}

/// FSpec FR-322 `model_root`, FR-322-AC-132 and AC-134: append one self-typed
/// root and generated source-map entry per selected domain package, in
/// selection order. Each generated occurrence uses its selected model's
/// source region.
fn append_model_roots<'a>(
    ids: &StructuralIds,
    roots: impl Iterator<
        Item = (
            (
                &'a filament_checked::model::domain_package::DomainPackageRef,
                NodeKey,
            ),
            Option<SourceRegion>,
        ),
    >,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
) -> Result<(), EmitRefusal> {
    for ((selection, key), region) in roots {
        let root = model_root_node(ids, selection, key);
        let region = region.ok_or(EmitRefusal::SourceMapInvariant)?;
        source_map.push(CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: root.node_id.clone(),
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
            regions: vec![CheckedSourceRegion {
                source: source_artifact(region.source()),
                start: region.start(),
                end: region.end(),
            }],
        });
        nodes.push(root);
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-137")]
#[ix_trace_rs::string_edge]
fn move_model_roots_to_end(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
) {
    let root_ids: BTreeSet<_> = nodes
        .iter()
        .filter(|node| {
            node.node_tag.as_ref() == CheckedNodeTag::Model.as_wire()
                && node.semantic_form.as_ref() == "model_root"
        })
        .map(|node| node.node_id.clone())
        .collect();
    if root_ids.is_empty() {
        return;
    }

    let mut other_nodes = Vec::with_capacity(nodes.len());
    let mut roots = Vec::with_capacity(root_ids.len());
    for node in nodes.drain(..) {
        if root_ids.contains(&node.node_id) {
            roots.push(node);
        } else {
            other_nodes.push(node);
        }
    }
    other_nodes.extend(roots);
    *nodes = other_nodes;

    let mut other_entries = Vec::with_capacity(source_map.len());
    let mut root_entries = Vec::with_capacity(root_ids.len());
    for entry in source_map.drain(..) {
        if root_ids.contains(&entry.node_id) {
            root_entries.push(entry);
        } else {
            other_entries.push(entry);
        }
    }
    other_entries.extend(root_entries);
    *source_map = other_entries;
}

/// The owner spelling a row names for a source-declared node: the original
/// document when the primary body is embedded in one, else the owner itself
/// (FR-096-AC-1; the node `owner` and the rows must agree).
fn owner_spelling<'a>(
    graph: &'a CheckedGraph,
    authority: &'a str,
    identity: &'a str,
) -> (&'a str, &'a str) {
    match graph.mapped_original_source() {
        Some(original)
            if authority == graph.source().authority() && identity == graph.source().identity() =>
        {
            (original.authority(), original.identity())
        }
        _ => (authority, identity),
    }
}

/// FSpec FR-096-AC-1 and Contract IR FR-038-AC-155: for a body embedded in a
/// document, every location resolves under the document, and a source-owned
/// declaration's region names its owner's source. The writer therefore maps a
/// body-source region through the native embedding to the original document
/// and names that document as the owner of each body-source node. A region
/// the embedding splits has no original region and refuses.
#[implements("FR-096-AC-1", "FSpec-FR-322-AC-665")]
fn map_embedded_body_to_original(
    graph: &CheckedGraph,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    sources: &mut BTreeSet<CheckedSourceRef>,
) -> Result<(), EmitRefusal> {
    let Some(original) = graph.mapped_original_source() else {
        return Ok(());
    };
    let body = source_artifact(graph.source());
    let original = source_artifact(original);
    for entry in source_map.iter_mut() {
        for region in &mut entry.regions {
            if region.source != body {
                continue;
            }
            let span = fsl_foundation::Span {
                start: usize::try_from(region.start).map_err(encoding)?,
                end: usize::try_from(region.end).map_err(encoding)?,
            };
            let mapped = graph
                .mapped_body_region(span)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            *region = CheckedSourceRegion {
                source: source_artifact(mapped.source()),
                start: mapped.start(),
                end: mapped.end(),
            };
        }
    }
    for node in nodes {
        if let Some(CheckedNodeOwner::Source {
            authority,
            identity,
        }) = node.owner.as_mut()
        {
            if *authority == body.authority && *identity == body.identity {
                authority.clone_from(&original.authority);
                identity.clone_from(&original.identity);
            }
        }
    }
    sources.insert(original);
    Ok(())
}

/// FR-322 / contract-ir model occurrence rule: each model-owned declaration
/// node carries one generated occurrence at its selected model root region.
/// Type references discovered while emitting a declaration do not create
/// additional occurrences on that declaration node.
#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-322-AC-485")]
fn normalize_model_declaration_occurrences(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut Vec<CheckedSourceMapEntry>,
) -> Result<(), EmitRefusal> {
    let mut root_regions = BTreeMap::new();
    let mut roots = nodes
        .iter()
        .filter(|node| {
            node.node_tag.as_ref() == CheckedNodeTag::Model.as_wire()
                && node.semantic_form.as_ref() == "model_root"
                && matches!(
                    node.owner.as_ref(),
                    Some(CheckedNodeOwner::ModelRoot { .. })
                )
        })
        .peekable();
    let mut generated_entries = BTreeMap::new();
    if roots.peek().is_some() {
        for entry in source_map
            .iter()
            .filter(|entry| entry.role == CheckedOccurrenceRole::Generated && entry.ordinal == 0)
        {
            generated_entries
                .entry(&entry.node_id)
                .and_modify(|(_, duplicate)| *duplicate = true)
                .or_insert((entry, false));
        }
    }
    for root in roots {
        let Some(CheckedNodeOwner::ModelRoot { identity }) = root.owner.as_ref() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some((entry, duplicate)) = generated_entries.get(&root.node_id) else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        if *duplicate
            || root_regions
                .insert(identity.to_string(), entry.regions.clone())
                .is_some()
        {
            return Err(EmitRefusal::SourceMapInvariant);
        }
    }
    drop(generated_entries);

    let mut updates: Vec<ModelOccurrenceUpdate<'_>> = Vec::new();
    let mut update_positions = BTreeMap::new();
    for node in nodes.iter_mut().filter(|node| {
        matches!(node.node_tag.as_ref(), "model" | "relation")
            && matches!(node.owner.as_ref(), Some(CheckedNodeOwner::Model { .. }))
    }) {
        let Some(CheckedNodeOwner::Model { identity, .. }) = node.owner.as_ref() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some(regions) = root_regions.get(identity.as_ref()).cloned() else {
            apply_model_occurrence_updates(source_map, &mut updates, &update_positions);
            return Err(EmitRefusal::SourceMapInvariant);
        };
        node.occurrences = vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }];
        let position = *update_positions.entry(&node.node_id).or_insert_with(|| {
            let position = updates.len();
            updates.push(ModelOccurrenceUpdate {
                node_id: &node.node_id,
                regions: Vec::new(),
                inserted: false,
            });
            position
        });
        updates[position].regions = regions;
    }
    apply_model_occurrence_updates(source_map, &mut updates, &update_positions);
    Ok(())
}

struct ModelOccurrenceUpdate<'a> {
    node_id: &'a CheckedNodeId,
    regions: Vec<CheckedSourceRegion>,
    inserted: bool,
}

/// Keep the first original row and append missing rows in node encounter order.
#[implements("FSpec-FR-322-AC-485")]
fn apply_model_occurrence_updates(
    source_map: &mut Vec<CheckedSourceMapEntry>,
    updates: &mut [ModelOccurrenceUpdate<'_>],
    positions: &BTreeMap<&CheckedNodeId, usize>,
) {
    if updates.is_empty() {
        return;
    }
    source_map.retain_mut(|entry| {
        let Some(&position) = positions.get(&entry.node_id) else {
            return true;
        };
        let update = &mut updates[position];
        if update.inserted {
            return false;
        }
        entry.role = CheckedOccurrenceRole::Generated;
        entry.ordinal = 0;
        entry.regions.clone_from(&update.regions);
        update.inserted = true;
        true
    });
    for update in updates.iter_mut().filter(|update| !update.inserted) {
        source_map.push(CheckedSourceMapEntry {
            temporal_intervals: None,
            node_id: update.node_id.clone(),
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
            regions: std::mem::take(&mut update.regions),
        });
    }
}

/// The `model_root` node for one selection row, under the key the check
/// derived (`CheckedGraph::model_roots`), the key a refinement over the model
/// names.
fn model_root_node(
    ids: &StructuralIds,
    selection: &filament_checked::model::domain_package::DomainPackageRef,
    key: NodeKey,
) -> CheckedSemanticNodeV2 {
    let id = node_id(ids, key);
    CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: id.clone(),
        schema_version: GRAPH_V2.into(),
        node_tag: CheckedNodeTag::Model.as_wire().into(),
        semantic_form: "model_root".into(),
        semantic_type: id,
        dependencies: Vec::new(),
        occurrences: vec![CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        }],
        recursion_group: None,
        declaration: None,
        owner: Some(CheckedNodeOwner::ModelRoot {
            identity: selection.identity.as_str().into(),
        }),
        body: CheckedTerm::Aggregate {
            members: Vec::new(),
            temporal_profile: None,
        },
    }
}

/// The unique structural reference targets directly named by a body.
fn body_reference_targets(body: &CheckedTerm) -> Vec<CheckedNodeId> {
    let mut targets = body
        .reference_targets()
        .into_iter()
        .cloned()
        .collect::<Vec<_>>();
    targets.sort();
    targets.dedup();
    targets
}

/// The checked primitive type used by an existing literal of `kind`.
fn literal_type(nodes: &[CheckedSemanticNodeV2], kind: &str) -> Option<CheckedNodeId> {
    nodes
        .iter()
        .find_map(|node| crate::term_scan::first_literal_type(&node.body, kind))
}

/// The checked timed models `source` times. Two units may bind one model
/// alias to two packages (FR-480 "Selections and imports"), so a time
/// source names its models through the model node, never the alias.
#[cfg(test)]
pub(crate) fn timed_models_of<'g>(
    graph: &'g fsl_semantics::CheckedGraph,
    source: &'g fsl_semantics::check::ModelTimeSource,
) -> impl Iterator<Item = &'g fsl_semantics::check::TimedModel> {
    graph
        .timed_models()
        .iter()
        .filter(move |timed| timed.is_timed_by(source))
}

/// Each source reaches this counter once, in the time-source vector's order.
#[implements("FR-480-AC-22")]
fn next_timed_root_ordinal<'a>(ordinals: &mut BTreeMap<&'a str, usize>, alias: &'a str) -> usize {
    let next = ordinals.entry(alias).or_default();
    let ordinal = *next;
    // A count is bounded by the enclosing source Vec's length.
    *next += 1;
    ordinal
}

/// Emit a complete admitted package using typed timed models for its timed
/// nodes. The base package supplies the already-checked non-timed graph,
/// lock, source map, capability report and diagnostics; every timed node is
/// rewritten from `models` in its original graph position. The supplied
/// models must cover the base package's timed-node identities exactly.
///
/// Timed-node identities are recomputed from their written bodies, dependent
/// timed references and source-map entries are updated, and the package
/// identity is recomputed before the IR encoder writes the package.
#[implements("FSpec-FR-322-AC-120", "FSpec-FR-415-AC-17")]
pub fn emit_timed_models(
    base: &CheckedPackageV2,
    models: &[CheckedTimedModel],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let artifact_identity = base
        .lock()
        .sources
        .first()
        .ok_or(EmitRefusal::SourceMapInvariant)
        .and_then(|source| {
            crate::checked_v2::raw_source_ref(source).map_err(|_| EmitRefusal::SourceMapInvariant)
        })?;
    let ids = &StructuralIds::default();
    let expected = base
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| {
            CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel)
        })
        .map(|node| node.node_id.clone())
        .collect::<BTreeSet<_>>();
    let mut timed = BTreeMap::new();
    for model in models {
        let written = model
            .write_nodes()
            .map_err(EmitRefusal::TimedModelWriterInvariant)?;
        for node in written {
            if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::TimedModel) {
                return Err(EmitRefusal::TimedModelNodeSetMismatch);
            }
            // Equal declarations share one node (FR-322), so each model
            // writes its copy; a repeat is accepted only when it equals the
            // node already held.
            match timed.entry(node.node_id.clone()) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(node);
                }
                std::collections::btree_map::Entry::Occupied(held) => {
                    if *held.get() != node {
                        return Err(EmitRefusal::TimedModelNodeSetMismatch);
                    }
                }
            }
        }
    }
    if expected != timed.keys().cloned().collect() {
        return Err(EmitRefusal::TimedModelNodeSetMismatch);
    }

    let mut nodes = base
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| {
            if CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel) {
                timed
                    .remove(&node.node_id)
                    .ok_or(EmitRefusal::TimedModelNodeSetMismatch)
            } else {
                Ok(node.clone())
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !timed.is_empty() {
        return Err(EmitRefusal::TimedModelNodeSetMismatch);
    }

    let lock = base.lock().clone();
    let mut source_map = base.source_map().to_vec();
    let mut probe = NoopEmitProbe;
    read_index_segments(ids, &mut nodes, &mut source_map, &mut probe)?;
    let use_cancel = Cancel::new();
    let mut use_budget = UseEmissionBudget::new(limits, &use_cancel);
    let mut checked_term_data = base
        .checked_term_data()
        .map(|data| use_budget.copy_term_data(data))
        .transpose()?;
    rekey_timed_model_nodes(
        ids,
        &mut nodes,
        &mut source_map,
        &mut checked_term_data,
        &mut use_budget,
    )?;
    let inspection_source_map =
        inspection_source_map(ids, &source_map, None, None, &mut use_budget)?;
    write_index_segments(
        IndexSegmentInput {
            ids,
            nodes: &mut nodes,
            source_map: &mut source_map,
            step_rows: &mut [],
            schedulability_rows: &mut [],
            interned_aliases: &HashMap::new(),
            foreign: &ForeignNodes::default(),
        },
        &mut probe,
        None,
    )?;
    order_dependencies(&mut nodes, EmitRefusal::TimedModelWriterInvariant)?;
    let (requirement_rows, path_condition_frames, renumbered, synthetics) =
        value_validity_requirements::carry_rows(base, &mut nodes, &mut source_map)?;
    if let Some(data) = &mut checked_term_data {
        value_validity_requirements::ordinals::relabel_term_data_with_budget(
            &renumbered,
            &synthetics,
            data,
            &mut use_budget,
        )?;
    }
    let operand_rows = write_operand_slots(&mut nodes, limits)?;
    let semantic_graph = CheckedSemanticGraphV2 {
        graph_version: base.graph().graph_version().into(),
        nodes,
        operand_rows,
    };
    // The base's genuine invariant table keeps its absence or completeness:
    // no invariant node is a timed node, so its rows name the same nodes here.
    let type_invariant_forms = use_budget.traversal(|budget| {
        base.type_invariant_forms_with_budget(budget)
            .map_err(|failure| EmitRefusal::TypeInvariantCarry(failure.to_string()))
            .map(|forms| {
                forms.map(|forms| {
                    forms
                        .into_iter()
                        .map(|form| form.row.clone())
                        .collect::<Vec<_>>()
                })
            })
    })?;
    let capability_report = base.capability_report().to_vec();
    let diagnostics = base.diagnostics().clone();
    let operation_effects = base.operation_effects().map(|rows| {
        rows.map(|row| filament_contract_model::CheckedOperationEffectRow {
            document: row.document().into(),
            declaring: row.declaring().clone(),
            operation: row.operation().into(),
            effect: row.effect().clone(),
            provenance: row.provenance().clone(),
        })
        .collect::<Vec<_>>()
    });
    let correlation_rows = match base.protocol_correlation_provenance() {
        ProtocolCorrelationProvenance::Complete(table) => Some(
            table
                .groups()
                .flat_map(|group| group.clauses().iter().cloned())
                .collect::<Vec<_>>(),
        ),
        ProtocolCorrelationProvenance::Unavailable(_) => None,
    };
    let package = EmittedPackage::new(base.name(), &lock, |name| {
        encode_checked_package_v2_with_type_invariant_forms(
            name,
            &lock,
            &semantic_graph,
            CheckedPackageSourceCorrespondenceRef {
                source_map: &source_map,
                refinement_step_rows: None,
            },
            CheckedPackageSidecarsRef {
                checked_term_data: checked_term_data.as_ref(),
                temporal_bindings: base.temporal_bindings(),
                temporal_clause_names: base.temporal_clause_names(),
                claim_names: base.claim_names(),
                operation_effects: operation_effects.as_deref(),
                schedulability_claims: None,
                operation_bodies: base.operation_body_rows(),
            },
            (!requirement_rows.is_empty()).then_some(requirement_rows.as_slice()),
            correlation_rows.as_deref(),
            (!path_condition_frames.is_empty()).then_some(path_condition_frames.as_slice()),
            type_invariant_forms.as_deref(),
            &capability_report,
            &diagnostics,
            limits.canonical(),
        )
        .map_err(EmitRefusal::from)
    })?;
    Ok(Emission {
        package,
        artifact_identity,
        omitted: Vec::new(),
        evidence: own_evidence(&lock),
        capability_report,
        source_map: Arc::new(inspection_source_map),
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
        identity_row_selection: identity_rows::IdentityRowSelection::default(),
        equality_producer_identity_rows: Vec::new(),
        equality_fact_witness_rows: Vec::new(),
        retained_nodes: RetainedNodes::of(&semantic_graph),
        temporal_binding_rows: TemporalBindingRows::default(),
        temporal_rows: TemporalRows::default(),
    }
    .with_identity_row_selection(&[]))
}

/// [`emit_checked`] under the caller's [`Cancel`] handle, polled once at
/// entry and at every node it writes (FR-276). A cancelled handle stops the
/// emitter with [`EmitRefusal::Cancelled`] and writes no bytes. It always
/// emits, so every node is polled; the emission it returns is remembered for
/// [`emit_checked`].
pub fn emit_checked_with_cancel(
    package: &CheckedPackage,
    cancel: &Cancel,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let emission = emit_checked_uncached(package, cancel, limits)?;
    package.remember_emission(&emission);
    Ok(emission)
}

/// Emit a checked package while sending test observations to this explicit
/// per-emission probe. Available only to test-support dependents.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub fn emit_checked_with_probe(
    package: &CheckedPackage,
    limits: EmitLimits,
    probe: &mut crate::test_support::EmissionProbe,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let graph = package.graph();
    emit_package_inner_with_probe(
        package,
        |location| graph.region(location),
        |_| None,
        &source_emission_cancel(package, limits)?,
        EmitPackagePlan {
            decodes: &ir_decodes,
            temporal_selections: &[],
            limits,
        },
        probe,
        None,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
}

/// Emit `package` as `filament.checked-package/v2` bytes (FR-322). `regions`
/// places each occurrence `check` recorded (see the module doc). The entry
/// point for a package built from forms that carry no spans, whose caller
/// places every occurrence itself.
pub fn emit_package(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let graph = package.graph();
    emit_package_inner(
        package,
        regions,
        |_| None,
        &source_emission_cancel(package, limits)?,
        &ir_decodes,
        &[],
        limits,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
}

/// Emit a checked package with caller-placed source regions and explicit
/// temporal clock selections. The table is joined to the checked source and
/// declaration spans before any bytes are encoded.
pub fn emit_package_with_temporal_selections(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    selections: &[TemporalClockSelection],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let graph = package.graph();
    emit_package_inner(
        package,
        regions,
        |_| None,
        &source_emission_cancel(package, limits)?,
        &ir_decodes,
        selections,
        limits,
    )
    .map_err(|refusal| locate_output_limit(refusal, graph))
}

/// As [`emit_package`], but lets a caller force a specific node's wire
/// encoding to fail in place of writing it, in graph order
/// ([`emit_package_inner`]'s `nodes` step): the injectable failure point
/// FR-105-AC-6 requires to prove that node emission is all-or-nothing.
/// No non-test caller exists; this compiles into no non-test
/// build (`#[cfg(any(test, feature = "test-support"))]`), and
/// `emit_package`/`emit_checked` never pass a `fault` that fires. Only this
/// module's own tests call it directly; a dependent crate's tests go through
/// [`emit_checked_with_fault`], the `test-support`-gated public wrapper
/// below, so a private `fn` is enough here.
#[cfg(any(test, feature = "test-support"))]
fn emit_package_with_fault(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    emit_package_inner(
        package,
        regions,
        fault,
        &source_emission_cancel(package, limits)?,
        &ir_decodes,
        &[],
        limits,
    )
}

/// As [`emit_package`], but against an IR whose v2 vocabulary `decodes`
/// describes in place of the one this build links: a node whose tag and form
/// it refuses is omitted with [`OmissionCause::UnsupportedForm`], together
/// with every node that names it (FR-320-AC-2). Only this module's own tests
/// call it.
#[cfg(test)]
fn emit_package_decoding(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    emit_package_inner(
        package,
        regions,
        |_| None,
        &source_emission_cancel(package, limits)?,
        decodes,
        &[],
        limits,
    )
}

/// As [`emit_checked`], but lets a caller force a specific node's wire
/// encoding to fail, by [`CheckedNodeId`] (FR-105-AC-6). Public only
/// under `test-support`, so it never reaches a shipped build: a dependent
/// crate's own tests (e.g. fsl-replay's frame-node fixtures) enable the
/// feature only from a `[dev-dependencies]` edge, which
/// `no_shipped_dependency_enables_test_support` checks.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn emit_checked_with_fault(
    package: &CheckedPackage,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    require_protocol_results_for_refusals(package)?;
    let graph = package.graph();
    emit_package_with_fault(package, |location| graph.region(location), fault, limits)
}

/// Fixture emission for [`emit_checked_with_fault`], using the retained
/// original source operation when the checked package has one.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn emit_checked_with_fault_for_fixture(
    package: &CheckedPackage,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    if package.has_original_source_operation() {
        package
            .original_source_operation()?
            .emit_checked_with_fault(fault, limits)
    } else {
        emit_checked_with_fault(package, fault, limits)
    }
}

/// The [`CheckedNodeId`] [`emit_checked_with_fault`]'s `fault` closure
/// receives for the graph node `key` names ([`node_id`]'s own conversion),
/// so a dependent crate's test can target one specific node (e.g. a
/// `frame` node found via [`fsl_semantics::check::SemanticNode::key`])
/// without reimplementing the conversion. Public only under `test-support`;
/// see [`emit_checked_with_fault`].
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub fn checked_node_id_of(key: &NodeKey) -> CheckedNodeId {
    fsl_semantics::check::wire_id::structural_id(key)
}

/// Whether IR's v2 vocabulary has the form `semantic_form` under `tag`.
fn ir_decodes(tag: CheckedNodeTag, semantic_form: &str) -> bool {
    CheckedNodeKind::decode(tag, semantic_form).is_some()
}

/// Every node of `graph` read for the wire, ascending by key, and each
/// key's position.
///
/// The graph yields its nodes in key order already ranked, so no two keys
/// are compared here: comparing two keys that share a deep operand chain
/// costs the chain's depth.
struct Candidates<'g> {
    order: Vec<Candidate<'g>>,
    index: HashMap<NodeKey, usize>,
    // Original CW-05 compiler facts, consumed by the same omission closure.
    unwritten_clauses: HashSet<NodeKey>,
}

struct InternedNode<'g> {
    node: &'g SemanticNode,
    graph: &'g CheckedGraph,
    /// Local identity used when this dependency node is interned into the
    /// composing graph.
    key: NodeKey,
    /// Identity under which the checked dependency graph recorded the node.
    source_key: NodeKey,
    occurrences: Recorded<'g>,
}

impl<'g> Candidates<'g> {
    #[implements("FSpec-FR-322-AC-267")]
    fn new(order: Vec<Candidate<'g>>) -> Self {
        let index = (0..)
            .zip(&order)
            .map(|(position, candidate)| (candidate.key.clone(), position))
            .collect();
        Self {
            order,
            index,
            unwritten_clauses: HashSet::new(),
        }
    }

    fn contains(&self, key: &NodeKey) -> bool {
        self.index.contains_key(key)
    }

    fn get(&self, key: &NodeKey) -> Option<&Candidate<'g>> {
        self.index.get(key).and_then(|index| self.order.get(*index))
    }

    fn values(&self) -> std::slice::Iter<'_, Candidate<'g>> {
        self.order.iter()
    }
}

#[ix_trace_rs::string_edge]
#[implements("FSpec-FR-322-AC-137")]
#[implements("FSpec-FR-322-AC-267")]
fn candidates_of<'g>(
    ids: &StructuralIds,
    foreign: &ForeignNodes,
    graph: &'g CheckedGraph,
    abstraction: Option<&'g AbstractionNodes>,
    declared_forms: &'g [(SemanticNode, Location)],
    interned: &[InternedNode<'g>],
) -> Result<Candidates<'g>, EmitRefusal> {
    let mut recorded = recorded_occurrences(graph)?;
    // CW-05 is an original compiler product: keep the presence expression,
    // without publishing its declaration as a separate clause node.
    let unwritten_clauses: HashSet<NodeKey> = graph
        .state_clauses()
        .iter()
        .filter(|clause| !clause.has_package_clause_node())
        .map(|clause| clause.identity())
        .collect();
    let local: HashSet<NodeKey> = graph
        .semantic_graph()
        .nodes()
        .map(|node| node.key())
        .chain(abstraction.iter().flat_map(|nodes| {
            std::iter::once(nodes.relation())
                .chain(nodes.support())
                .map(|node| node.key())
        }))
        .chain(declared_forms.iter().map(|(node, _)| node.key()))
        .chain(interned.iter().map(|interned| interned.node.key()))
        .collect();
    let mut candidates: Vec<Candidate<'g>> = graph
        .semantic_graph()
        .nodes()
        .map(|node| {
            let occurrences = recorded.remove(&node.key()).unwrap_or_default();
            Candidate::of(ids, foreign, &local, node, occurrences)
        })
        .collect::<Result<_, _>>()?;
    let interned_aliases: HashMap<&NodeKey, &NodeKey> = interned
        .iter()
        .map(|interned| (&interned.source_key, &interned.key))
        .collect();
    for interned in interned {
        // The importing graph may already contain the same local identity
        // (notably built-in scalar nodes). In that case the imported source
        // key resolves to the existing local node; emitting a second node
        // with that identity would make the graph ambiguous.
        if candidates
            .iter()
            .any(|candidate| candidate.key == interned.key)
        {
            continue;
        }
        let mut candidate = Candidate::of(
            ids,
            foreign,
            &local,
            interned.node,
            interned.occurrences.clone(),
        )?;
        candidate.names = std::mem::take(&mut candidate.names)
            .into_iter()
            .map(|name| {
                interned_aliases
                    .get(&name)
                    .map_or(name.clone(), |alias| (*alias).clone())
            })
            .collect();
        candidate.key = interned.key.clone();
        candidate.id = node_id(ids, &interned.key);
        candidate.source_graph = Some(interned.graph);
        let at = candidates.partition_point(|existing| existing.key < candidate.key);
        candidates.insert(at, candidate);
    }
    let graph_keys: HashSet<NodeKey> = candidates.iter().map(|c| c.key.clone()).collect();
    // FSpec FR-451: the relation node has one `declaration` occurrence per
    // declaration it was read from; the nodes it names that the graph does not
    // hold are `generated`, at the first.
    if let Some(nodes) = abstraction {
        // The few abstraction nodes the graph does not hold go in at their
        // place in key order.
        let mut added: HashSet<NodeKey> = HashSet::new();
        let mut add =
            |node: &'g SemanticNode, occurrences: Recorded<'g>| -> Result<_, EmitRefusal> {
                let key = node.key();
                if graph_keys.contains(&key) || !added.insert(key.clone()) {
                    return Ok(());
                }
                let candidate = Candidate::of(ids, foreign, &local, node, occurrences)?;
                let at = candidates.partition_point(|existing| existing.key < candidate.key);
                candidates.insert(at, candidate);
                Ok(())
            };
        let declared = (0_u64..)
            .zip(nodes.sites())
            .map(|(ordinal, site)| {
                (
                    CheckedOccurrence {
                        role: CheckedOccurrenceRole::Declaration,
                        ordinal,
                    },
                    RecordedLocation::Expression(site),
                )
            })
            .collect();
        add(nodes.relation(), declared)?;
        for node in nodes.support() {
            let generated = nodes
                .sites()
                .first()
                .map(|site| {
                    (
                        CheckedOccurrence {
                            role: CheckedOccurrenceRole::Generated,
                            ordinal: 0,
                        },
                        RecordedLocation::Expression(site),
                    )
                })
                .into_iter()
                .collect();
            add(node, generated)?;
        }
    }
    // FSpec FR-490/491: these nodes have one declaration occurrence.
    // Composition members additionally retain their own authored regions,
    // numbered in canonical body-array order.
    for (node, location) in declared_forms {
        let mut declared = vec![(
            CheckedOccurrence {
                role: CheckedOccurrenceRole::Declaration,
                ordinal: 0,
            },
            RecordedLocation::Expression(location),
        )];
        if node.semantic_form() == "component_composition" {
            let regions = graph
                .composition_member_regions(&node.key())
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            declared.extend((0_u64..).zip(regions).map(|(ordinal, region)| {
                (
                    CheckedOccurrence {
                        role: CheckedOccurrenceRole::Generated,
                        ordinal,
                    },
                    RecordedLocation::Captured(region),
                )
            }));
        }
        let candidate = Candidate::of(ids, foreign, &local, node, declared)?;
        let at = candidates.partition_point(|existing| existing.key < candidate.key);
        candidates.insert(at, candidate);
    }
    let mut candidates = Candidates::new(candidates);
    candidates.unwritten_clauses = unwritten_clauses;
    Ok(candidates)
}

/// The temporal profile the lock selects for the clock-reading control nodes
/// actually written into `nodes` (FSpec FR-464 "Profiles and laws": the lock
/// selects a `temporal_profile` for an `await` or `compensate` node). A
/// protocol whose controls are not emitted, for want of a protocol profile or
/// a refused construct, selects nothing, so the package identity of a unit
/// that writes no such node is unchanged. The lock holds one row per role
/// (FR-322), so the first emitted node's profile in source order is the one
/// selected. QSL-1127 adds `compensate` templates to the same trigger.
fn clock_control_profile(
    graph: &CheckedGraph,
    nodes: &[CheckedSemanticNodeV2],
) -> Option<TemporalProfile> {
    let awaits = graph.protocols().iter().flat_map(|protocol| {
        protocol.awaits.iter().filter_map(move |awaited| {
            let control = protocol.controls.control(awaited.node)?;
            let mut path = vec![protocol.name.as_str(), "run"];
            path.extend(control.path.iter().map(String::as_str));
            Some((path, awaited.profile?))
        })
    });
    let compensations = graph.protocols().iter().flat_map(|protocol| {
        protocol
            .obligations
            .compensations
            .iter()
            .filter_map(move |template| {
                let profile = template.temporal_profile?;
                Some((
                    vec![protocol.name.as_str(), "compensate", template.name.as_str()],
                    profile,
                ))
            })
    });
    awaits
        .chain(compensations)
        .find(|(path, _)| {
            nodes.iter().any(|node| {
                is_control_node(node)
                    || is_compensation_node(node)
                        && node.declaration.as_ref().is_some_and(|declaration| {
                            declaration
                                .qualified_name
                                .iter()
                                .map(AsRef::as_ref)
                                .eq(path.iter().copied())
                        })
            })
        })
        .map(|(_, profile)| profile)
}

/// Keep the temporal semantics of emitted probability claims in the
/// existing lock selection rows; an unused profile alias selects nothing.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
fn select_probability_formula_profiles(
    graph: &CheckedGraph,
    profiles: &mut Vec<filament_contract_model::CheckedSelection>,
) {
    let definitions = graph
        .probabilistic_model()
        .claims()
        .iter()
        .filter_map(|claim| {
            (claim.bounded_measure()
                || matches!(
                    &claim.form,
                    fsl_semantics::check::ProbForm::LongRunFraction { .. }
                        | fsl_semantics::check::ProbForm::Probability {
                            event: fsl_semantics::check::Event::Formula { .. },
                            ..
                        }
                ))
            .then_some((claim.profile.authority(), claim.profile.identity()))
        })
        .collect::<std::collections::BTreeSet<_>>();
    for (authority, identity) in definitions {
        let selection = filament_contract_model::CheckedSelection {
            role: filament_contract_model::CheckedSelectionRole::TemporalProfile,
            definition: filament_contract_model::CheckedArtifactRef {
                authority: authority.into(),
                identity: identity.into(),
            },
        };
        if !profiles.contains(&selection) {
            profiles.push(selection);
        }
    }
}

/// Whether a written node is a protocol `control`, decoded through IR's closed
/// vocabulary rather than compared by spelling.
fn is_control_node(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Protocol(ProtocolForm::Control))
}

/// Whether a written node is a protocol compensation template.
fn is_compensation_node(node: &CheckedSemanticNodeV2) -> bool {
    CheckedNodeTag::from_wire(&node.node_tag)
        .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
        == Some(CheckedNodeKind::Protocol(ProtocolForm::Compensation))
}

/// The body shared by [`emit_package`] and [`emit_package_with_fault`].
/// `fault` runs against each node's id, in graph order, just before that
/// node would be written; every production call site is `emit_package`,
/// which passes `|_| None`, so this behaves exactly as `emit_package`
/// always has for every non-test caller.
fn emit_package_inner(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    cancel: &Cancel,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    temporal_selections: &[TemporalClockSelection],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let mut probe = NoopEmitProbe;
    emit_package_inner_with_probe(
        package,
        regions,
        fault,
        cancel,
        EmitPackagePlan {
            decodes,
            temporal_selections,
            limits,
        },
        &mut probe,
        None,
    )
}

#[derive(Clone, Copy)]
struct EmitPackagePlan<'a> {
    decodes: &'a dyn Fn(CheckedNodeTag, &str) -> bool,
    temporal_selections: &'a [TemporalClockSelection],
    limits: EmitLimits,
}

#[implements("FR-1052-AC-17")]
fn emit_package_inner_with_probe(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    cancel: &Cancel,
    plan: EmitPackagePlan<'_>,
    probe: &mut dyn EmitProbe,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<Emission, EmitRefusal> {
    emit_package_nodes(
        package,
        regions,
        fault,
        cancel,
        plan.decodes,
        plan.temporal_selections,
        plan.limits,
        false,
        None,
        probe,
        source_owner,
    )
    .map(|(emission, _)| emission)
}

/// The emitted graph's typed nodes, with document-held operand indices, as
/// [`emit_checked`] encodes them. Only tests read typed nodes beside the
/// bytes; an [`Emission`] does not retain them.
#[cfg(test)]
pub(crate) fn emitted_document_nodes(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    limits: EmitLimits,
) -> Result<Vec<CheckedSemanticNodeV2>, EmitRefusal> {
    if package.has_original_source_operation() {
        return package
            .original_source_operation()?
            .document_nodes(regions, limits);
    }
    let mut probe = NoopEmitProbe;
    emit_package_nodes(
        package,
        regions,
        |_| None,
        &source_emission_cancel(package, limits)?,
        &ir_decodes,
        &[],
        limits,
        true,
        None,
        &mut probe,
        None,
    )
    .map(|(_, nodes)| nodes)
}

/// [`emit_package_inner`], also returning the typed graph nodes with
/// document-held operand indices when `keep_nodes` is set (empty otherwise).
/// The emission itself never holds them: a caller that reads typed nodes
/// (the per-protocol results) takes them here and drops them when done.
#[implements(
    "FSpec-FR-322-AC-137",
    "FSpec-FR-322-AC-553",
    "FR-621-AC-31",
    "FR-277-AC-16"
)]
#[allow(clippy::too_many_arguments)]
#[implements(
    "FR-940-AC-58",
    "FR-940-AC-29",
    "FR-531-AC-65",
    "FR-531-AC-67",
    "FR-531-AC-68",
    "NFR-141-AC-29"
)]
#[implements(
    "FR-530-AC-11",
    "FR-230-AC-32",
    "FR-254-AC-14",
    "FR-480-AC-22",
    "FSpec-FR-825-AC-3"
)]
fn emit_package_nodes(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    cancel: &Cancel,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    temporal_selections: &[TemporalClockSelection],
    limits: EmitLimits,
    keep_nodes: bool,
    mut retained_graph: Option<&mut AnalysisGraphCapture>,
    probe: &mut dyn EmitProbe,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<(Emission, Vec<CheckedSemanticNodeV2>), EmitRefusal> {
    let mut local_budget;
    let mut use_budget = if let Some(owner) = source_owner {
        if !owner.prepared_for(package.graph()) {
            return Err(EmitRefusal::SourceUseOwnerRequired);
        }
        if !owner.matches_context(limits, cancel) {
            return Err(EmitRefusal::SourceUseContextChanged);
        }
        owner
    } else {
        if package.source_use_owner().is_some() {
            return Err(EmitRefusal::SourceUseOwnerRequired);
        }
        local_budget = UseEmissionBudget::new(limits, cancel);
        &mut local_budget
    };
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockGraphTemporal));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockSelection));
    let ids_table = StructuralIds::default();
    let ids = &ids_table;
    let denied = || {
        cancel
            .poll()
            .then(|| cancel.cause())
            .flatten()
            .map(|cause| EmitRefusal::Cancelled { cause })
    };
    if let Some(refusal) = denied() {
        return Err(refusal);
    }
    let graph = package.graph();
    let source_keys = source_declaration_key_rewrites(graph)?;
    let mut timed_models_by_source: TimedModelsBySource<'_> = BTreeMap::new();
    for timed in graph.timed_models() {
        timed_models_by_source
            .entry((timed.model().to_owned(), timed.model_node().clone()))
            .or_default()
            .push(timed);
    }
    // FSpec FR-490, FR-491: each guarantee and composition declaration is a
    // `correspondence` node beside the graph's own.
    let declared_forms: Vec<(SemanticNode, Location)> = graph
        .implementation_guarantees()
        .iter()
        .map(|guarantee| guarantee.semantic_node())
        .chain(
            graph
                .compositions()
                .iter()
                .map(|composition| composition.semantic_node()),
        )
        .collect();
    // FSpec FR-491: a component's subject and clauses are nodes of a
    // dependency, whose operands this package names by their position there.
    let mut foreign = ForeignNodes::of(package, limits)?;
    let abstraction = package
        .abstraction()
        .map(|relation| graph.abstraction_nodes(relation))
        .transpose()
        .map_err(EmitRefusal::Abstraction)?;
    let interned = interned_component_operands(package, graph, abstraction.as_ref(), &foreign)?;
    let candidates = candidates_of(
        ids,
        &foreign,
        graph,
        abstraction.as_ref(),
        &declared_forms,
        &interned,
    )?;
    let operation_references = graph.operation_contract_reference_resolver();
    let OmissionPlan {
        selected_dimension_packages,
        causes: omitted_causes,
        keys: omitted_keys,
        dropped,
        mut omitted,
    } = plan_omissions(ids, package, &candidates, decodes, &operation_references)?;
    let kept: Vec<&Candidate<'_>> = candidates
        .values()
        .enumerate()
        .filter(|(position, _)| !dropped.contains(position))
        .map(|(_, candidate)| candidate)
        .collect();
    if kept.is_empty() && graph.refinements().is_empty() && graph.task_sets().claims().is_empty() {
        return Err(EmitRefusal::NothingToEmit { omitted });
    }
    let order = graph_order(&kept);
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockSelection));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockWireNodes));
    let emitted_keys: HashSet<NodeKey> =
        kept.iter().map(|candidate| candidate.key.clone()).collect();
    let selected_row_drafts = SelectedRowDrafts::of(ids, graph, &emitted_keys);
    let (mut source_map, mut sources) = source_map(graph, &order, &regions)?;
    sources.extend(graph.sources().into_iter().map(source_artifact));
    let wire_nodes =
        order
            .iter()
            .map(
                |candidate| match denied().or_else(|| fault(&candidate.id)) {
                    Some(refusal) => Err(refusal),
                    None => {
                        candidate.wire_node(ids, &selected_dimension_packages, &|index, key| {
                            match index {
                                Some(index) => graph.function_check_mode(index),
                                None => graph.probabilistic_model().reward_function_check_mode(key),
                            }
                        })
                    }
                },
            )
            .collect::<Result<Vec<_>, _>>()?;
    let mut nodes = wire_nodes;
    let clock_union_reset_projection = project_clock_union_resets(
        graph,
        &timed_models_by_source,
        &mut nodes,
        &source_map,
        &order,
        &mut use_budget,
    )?;
    for node in &mut nodes {
        rewrite_source_keys_in_clock_place(node, &source_keys)?;
    }
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockWireNodes));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockTimedAssembly));
    let EmittedRefinements {
        refinements: emitted_refinements,
        ids: emitted_refinement_ids,
        mut step_rows,
    } = append_refinement_nodes(
        ids,
        package,
        limits,
        &mut foreign,
        &mut nodes,
        &mut source_map,
        &mut sources,
    )?;
    let mut timed_substitutions: Vec<(NodeKey, NodeKey)> = Vec::new();
    if !graph.time_sources().is_empty() {
        let mut known_nominals = BTreeSet::new();
        let mut existing_node_ids: BTreeSet<CheckedNodeId> =
            nodes.iter().map(|node| node.node_id.clone()).collect();
        let mut clock_place_nodes: BTreeMap<
            CheckedNodeId,
            Result<CheckedClockPlace, &'static str>,
        > = BTreeMap::new();
        for node in &nodes {
            clock_place_nodes.insert(node.node_id.clone(), CheckedClockPlace::project(node));
        }
        let text_type = match literal_type(&nodes, "text") {
            Some(id) => id,
            None => node_id(
                ids,
                fsl_semantics::check::builtin_text_type_key(graph.package_name())
                    .map_err(encoding)?,
            ),
        };
        let rational_type = node_id(
            ids,
            fsl_semantics::check::builtin_rational_type_key(graph.package_name())
                .map_err(encoding)?,
        );
        let mut root_ordinals = BTreeMap::new();
        for (index, source) in graph.time_sources().iter().enumerate() {
            let source_timed_models = timed_models_by_source
                .get(&(source.model.clone(), source.model_node.clone()))
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let placeholder = |kind: &str| {
                fsl_semantics::check::structural_node_key(
                    graph.package_name(),
                    vec![PathSegment::Text(format!("timed-pending-{kind}-{index}"))],
                    0,
                )
                .map(|key| node_id(ids, key))
                .map_err(encoding)
            };
            // Two units may bind one alias to two packages, each timing its own
            // model: the roots share one declared name, so the ordinal among
            // the sources of that alias tells them apart. The first (and, with
            // one package, the only) root keeps ordinal 0.
            let root_ordinal = next_timed_root_ordinal(&mut root_ordinals, &source.model) as u64;
            let root_id = fsl_semantics::check::structural_node_key(
                graph.package_name(),
                vec![PathSegment::Text(format!("timed-pending-root-{index}"))],
                root_ordinal,
            )
            .map(|key| node_id(ids, key))
            .map_err(encoding)?;
            let unit_source = source
                .declared_in
                .clone()
                .unwrap_or_else(|| graph.source().clone());
            let mut model = CheckedTimedModel::from_checked_time_source(
                source,
                placeholder("source")?,
                root_id,
                CheckedNodeOwner::Source {
                    authority: unit_source.authority().into(),
                    identity: unit_source.identity().into(),
                },
                text_type.clone(),
                rational_type.clone(),
                &source.model,
            )
            .ok_or(EmitRefusal::TimedModelWriterInvariant(
                "checked tick source has no operation anchor",
            ))?;
            let source_region = SourceRegion::new(
                unit_source.clone(),
                source.span.start as u64,
                source.span.end as u64,
            )
            .map_err(encoding)?;
            let generated = CheckedSourceRegion {
                source: source_artifact(&unit_source),
                start: source_region.start(),
                end: source_region.end(),
            };
            push_scalar_type_indexed(
                &mut nodes,
                &mut source_map,
                &mut existing_node_ids,
                &text_type,
                "text",
                &generated,
            );
            if matches!(
                &source.source,
                fsl_semantics::check::TimeSourceKind::Tick { .. }
            ) {
                push_scalar_type_indexed(
                    &mut nodes,
                    &mut source_map,
                    &mut existing_node_ids,
                    &rational_type,
                    "rational",
                    &generated,
                );
            }
            // FSpec FR-322 "Timed-model nodes": the template `clock_place`
            // of each clock path, which S3 wrote so that a `presence_read`
            // names it, read back from its emitted node.
            let integer_type = node_id(
                ids,
                fsl_semantics::check::builtin_integer_type_key(graph.package_name())
                    .map_err(encoding)?,
            );
            model.clock_places = source_timed_models
                .iter()
                .flat_map(|timed| timed.place_nodes())
                .map(|key| {
                    let id = node_id(ids, key);
                    let written = clock_place_nodes.get(&id).ok_or(
                        EmitRefusal::TimedModelWriterInvariant("a clock place S3 wrote is emitted"),
                    )?;
                    written
                        .clone()
                        .map_err(EmitRefusal::TimedModelWriterInvariant)
                })
                .collect::<Result<_, _>>()?;
            // FSpec FR-322 "Timed-model nodes": one `urgency` node for each
            // `urgent` declaration, in declared order (FR-322 "Aggregate
            // order"), each located at its declaration so that its order key
            // is its own region. S3 refuses a model whose `urgent when`
            // predicate it has not lowered (FR-230-AC-50), so each `when`
            // here names its predicate's expression node. Declarations of
            // equal content are one node (its key is its content) with one
            // `expression` occurrence at each declaration (FR-322: every node
            // has one or more source occurrences); the root lists it once.
            let mut regions_of: BTreeMap<CheckedNodeId, Vec<(u64, u64)>> = BTreeMap::new();
            let mut declared = Vec::new();
            for timed in source_timed_models {
                for (at, urgency) in timed.urgency().iter().enumerate() {
                    let id = placeholder(&format!("urgency-{at}"))?;
                    let metadata = TimedNodeMetadata {
                        node_id: id.clone(),
                        schema_version: GRAPH_V2.into(),
                        semantic_type: id.clone(),
                        dependencies: Vec::new(),
                        occurrences: vec![CheckedOccurrence {
                            role: CheckedOccurrenceRole::Expression,
                            ordinal: 0,
                        }],
                        recursion_group: None,
                        declaration: None,
                        owner: None,
                    };
                    let node = match urgency {
                        fsl_semantics::check::Urgency::When { .. } => CheckedUrgency::When {
                            metadata,
                            predicate: timed
                                .urgency_predicate_node(at)
                                .map(|key| node_id(ids, key))
                                .ok_or(EmitRefusal::TimedModelWriterInvariant(
                                    "an emitted `urgent when` has a lowered predicate",
                                ))?,
                        },
                        fsl_semantics::check::Urgency::Operation { operation_name, .. } => {
                            CheckedUrgency::Operation {
                                metadata,
                                model: model.model.clone(),
                                operation_name: operation_name.clone(),
                            }
                        }
                    };
                    let span = urgency.span();
                    declared.push(((span.start as u64, span.end as u64), node));
                }
            }
            declared.sort_by_key(|(region, _)| *region);
            let mut urgencies: Vec<CheckedUrgency> = Vec::new();
            for (region, node) in declared {
                let same = urgencies
                    .iter_mut()
                    .find(|written| match (&**written, &node) {
                        (
                            CheckedUrgency::When { predicate, .. },
                            CheckedUrgency::When {
                                predicate: other, ..
                            },
                        ) => predicate == other,
                        (
                            CheckedUrgency::Operation {
                                model,
                                operation_name,
                                ..
                            },
                            CheckedUrgency::Operation {
                                model: other_model,
                                operation_name: other_name,
                                ..
                            },
                        ) => model == other_model && operation_name == other_name,
                        _ => false,
                    });
                let (written, metadata) = match same {
                    Some(written) => {
                        let metadata = match written {
                            CheckedUrgency::When { metadata, .. }
                            | CheckedUrgency::Operation { metadata, .. } => metadata,
                        };
                        let ordinal = metadata.occurrences.len() as u64;
                        metadata.occurrences.push(CheckedOccurrence {
                            role: CheckedOccurrenceRole::Expression,
                            ordinal,
                        });
                        (true, metadata.node_id.clone())
                    }
                    None => {
                        let id = match &node {
                            CheckedUrgency::When { metadata, .. }
                            | CheckedUrgency::Operation { metadata, .. } => {
                                metadata.node_id.clone()
                            }
                        };
                        (false, id)
                    }
                };
                regions_of.entry(metadata).or_default().push(region);
                if !written {
                    urgencies.push(node);
                }
            }
            model.urgencies = urgencies;
            let unit_node = model.source.unit.clone();
            // FSpec FR-322 "Clause nodes": the guards, resets, invariants
            // and constraints S3 lowered, each located at its own source.
            if let Some(clauses) = source_timed_models
                .first()
                .copied()
                .and_then(fsl_semantics::check::TimedModel::clause_nodes)
            {
                let places: Vec<CheckedNodeId> = model
                    .clock_places
                    .iter()
                    .map(|place| place.metadata.node_id.clone())
                    .collect();
                let unit = model.source.unit.clone();
                write_clauses(
                    ids,
                    &mut model,
                    clauses,
                    &places,
                    &unit,
                    &placeholder,
                    &mut regions_of,
                )?;
            }
            if let Some(timed) = source_timed_models.first().copied() {
                list_claim_constraints(ids, &mut model, timed.claim_constraints(), &unit_node)?;
            }
            if !model.clock_places.is_empty() {
                push_scalar_type_indexed(
                    &mut nodes,
                    &mut source_map,
                    &mut existing_node_ids,
                    &integer_type,
                    "integer",
                    &generated,
                );
                model.literal_types.integer = Some(integer_type);
            }
            for nominal in &source.nominal_nodes {
                write_time_nominal(
                    ids,
                    graph,
                    nominal,
                    &source_region,
                    &mut nodes,
                    &mut source_map,
                    &mut known_nominals,
                )?;
            }
            for node in model
                .write_nodes()
                .map_err(EmitRefusal::TimedModelWriterInvariant)?
            {
                // A clock place is S3's node, emitted with the graph.
                if existing_node_ids.contains(&node.node_id) {
                    continue;
                }
                if node.occurrences.is_empty() {
                    return Err(EmitRefusal::TimedModelWriterInvariant(
                        "timed nodes must retain their source occurrence",
                    ));
                }
                let regions = regions_of.get(&node.node_id);
                for (at, occurrence) in node.occurrences.iter().enumerate() {
                    let (start, end) = regions
                        .and_then(|regions| regions.get(at))
                        .copied()
                        .unwrap_or((source_region.start(), source_region.end()));
                    source_map.push(CheckedSourceMapEntry {
                        temporal_intervals: None,
                        node_id: node.node_id.clone(),
                        role: occurrence.role.clone(),
                        ordinal: occurrence.ordinal,
                        regions: vec![CheckedSourceRegion {
                            source: source_artifact(&unit_source),
                            start,
                            end,
                        }],
                    });
                }
                existing_node_ids.insert(node.node_id.clone());
                nodes.push(node);
            }
        }
        drop(known_nominals);
        #[cfg(any(test, feature = "test-support"))]
        probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockTimedRekey));
        timed_substitutions.extend(emit_time_source_models(
            ids,
            graph,
            &timed_models_by_source,
            &mut nodes,
            &mut source_map,
            &mut use_budget,
        )?);
        #[cfg(any(test, feature = "test-support"))]
        probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockTimedRekey));
        #[cfg(test)]
        probe.event(EmitProbeEvent::TypedGraph(&nodes, &source_map));
    }
    // FSpec FR-370: a `duration` window typed by a model-owned time unit
    // names that unit's nodes, which S3 does not lower; each is written once,
    // located at the clause that names it.
    let mut duration_nominals = BTreeSet::new();
    for temporal in graph.temporal_clauses() {
        let mut model_nodes = temporal.clause().duration_window_model_nodes().peekable();
        if model_nodes.peek().is_none() {
            continue;
        }
        let location = graph
            .occurrence(temporal.identity(), temporal.claim())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let region = graph
            .region(location)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        for nominal in model_nodes {
            write_time_nominal(
                ids,
                graph,
                nominal,
                &region,
                &mut nodes,
                &mut source_map,
                &mut duration_nominals,
            )?;
        }
    }
    drop(duration_nominals);
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockTimedAssembly));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockModelRows));
    append_model_roots(
        ids,
        graph
            .model_roots()
            .zip(graph.model_root_locations().iter().map(&regions)),
        &mut nodes,
        &mut source_map,
    )?;
    // The meter charges the canonical rows that are written below.
    let mut meter = OutputMeter::new(limits);
    let correspondence_nodes = model_correspondence::append(
        ids,
        graph,
        &regions,
        &mut nodes,
        &mut source_map,
        &mut meter,
    )?;
    normalize_model_declaration_occurrences(&mut nodes, &mut source_map)?;
    probabilistic::append_probabilistic_nodes(ids, graph, &mut nodes, &mut source_map)?;
    probabilistic::write_claim_bodies(
        ids,
        graph,
        &timed_substitutions,
        &mut nodes,
        &mut source_map,
    )?;
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockModelRows));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockClaimsProfiles));
    let mut schedulability_claim_rows = append_schedulability_claims(
        ids,
        graph,
        graph.task_sets(),
        graph.source(),
        &mut nodes,
        &mut source_map,
    )?;
    // Use the recorded expression placement that supplies an application's
    // source-map occurrence, falling back to the checked occurrence span for
    // claim-role records such as operation contracts.
    let value_validity_region = |claim: &OccurrenceKey| {
        candidates
            .get(claim.node())
            .and_then(|candidate| candidate.expression_region(claim.origin().ordinal(), &regions))
            .or_else(|| graph.occurrence_region(claim.node().clone(), claim.origin()))
    };
    let value_validity = value_validity_requirements::append(
        ids,
        graph,
        &operation_references,
        &mut nodes,
        &mut source_map,
        &value_validity_region,
        &omitted_causes,
        &timed_substitutions,
    )?;
    omitted.extend(value_validity.omitted.iter().cloned());
    omitted.sort_by(|left, right| left.node.cmp(&right.node));
    // FSpec FR-322-AC-137: selected-model roots and their source-map entries
    // follow every other emitted node and source-map entry.
    move_model_roots_to_end(&mut nodes, &mut source_map);
    map_embedded_body_to_original(graph, &mut nodes, &mut source_map, &mut sources)?;
    let (profile_selections, laws) =
        lock_profile_selections(graph, &order, &emitted_refinements, &nodes);

    let (edition, definition_selections) =
        catalog_selections(graph.header_layers(), &laws, graph.extension_selections());
    let root = DefinitionRole::Root.identity();
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::PreLockClaimsProfiles,
    ));
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::PreLockGraphTemporal));
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::Lock));
    let lock = CheckedPackageLockV2 {
        sources: sources.into_iter().collect(),
        edition: edition.clone(),
        profile_selections: profile_selections.clone(),
        definition_selections: definition_selections.clone(),
        required_features: vec![root.into()],
        dependency_selections: dependency_selections(package),
        refinement_internals: None,
        dependency_clock_selections: dependency_clock_selections(package),
    };
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::Lock));

    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::Inspection));
    // Retain the exact native correspondence while the IDs are still structural.
    // Packages without consuming roots need no additional producer index.
    let has_consuming_roots = graph
        .use_location_roots()
        .next_root(&mut use_budget)
        .map_err(source_use_refusal)?
        .is_some();
    let original_roots = if has_consuming_roots {
        Some(original_roots::OriginalRoots::new(&order, &mut use_budget)?)
    } else {
        None
    };
    let mut use_source_keys = Vec::new();
    let inspection_source_map = inspection_source_map(
        ids,
        &source_map,
        has_consuming_roots.then_some(&mut use_source_keys),
        original_roots.as_ref(),
        &mut use_budget,
    )?;
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::Inspection));

    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::Index));
    let interned_aliases: HashMap<NodeKey, NodeKey> = interned
        .iter()
        .map(|interned| (interned.source_key.clone(), interned.key.clone()))
        .collect();
    let (emitted_node_ids, canonical_keys) = write_index_segments(
        IndexSegmentInput {
            ids,
            nodes: &mut nodes,
            source_map: &mut source_map,
            step_rows: &mut step_rows,
            schedulability_rows: &mut schedulability_claim_rows,
            interned_aliases: &interned_aliases,
            foreign: &foreign,
        },
        probe,
        original_roots
            .as_ref()
            .map(|roots| (roots, &mut *use_budget)),
    )?;
    drop(original_roots);
    let correspondence_views_by_id = correspondence_nodes
        .into_iter()
        .map(|(key, view)| {
            emitted_node_ids
                .get(&key)
                .cloned()
                .map(|id| (id, view))
                .ok_or(EmitRefusal::SourceMapInvariant)
        })
        .collect::<Result<BTreeMap<_, _>, _>>()?;
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::Index));
    // The source map is complete and is written verbatim into the package, so
    // its canonical bytes are a floor on the package's. Charge them, and each
    // typed row section below as it is built, rather than after the final
    // encode.
    meter.charge(&source_map)?;
    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::ProducerTemporalClaimTerm,
    ));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::ProducerIdentityMap));
    let producer_node_ids =
        producer_node_ids_after_timed_rekey(&emitted_node_ids, &timed_substitutions)?;
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::ProducerIdentityMap));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::ProducerTemporalRows));
    let temporal_rows = temporal_binding_rows(
        graph,
        &emitted_node_ids,
        &producer_node_ids,
        &nodes,
        &source_map,
        temporal_selections,
        retained_graph.as_deref_mut(),
    );
    let missing_selection = retained_graph
        .as_ref()
        .and_then(|retained| retained.refusal.clone());
    let WrittenTemporalRows {
        bindings: temporal_bindings,
        names: temporal_clause_names,
        keyed: temporal_binding_rows,
        refs: temporal_clause_refs,
    } = temporal_rows?;
    meter.charge(&temporal_bindings)?;
    meter.charge(&temporal_clause_names)?;
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::ProducerTemporalRows));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::ProducerClaimNames));
    let claim_names = claim_name_rows(
        graph,
        ids,
        &emitted_node_ids,
        &producer_node_ids,
        &nodes,
        &source_map,
    )?;
    meter.charge(&claim_names)?;
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::ProducerClaimNames));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::ProducerEqualityRows));
    let mut equality_producer_identity_rows = equality_producer_emission_rows_excluding(
        graph,
        &producer_node_ids,
        &source_map,
        &omitted_keys,
        &clock_union_reset_projection.equality_keys,
    )?;
    let mut equality_fact_witness_rows = equality_fact_witness_rows(
        graph,
        &producer_node_ids,
        &nodes,
        &equality_producer_identity_rows,
    )?;
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::ProducerEqualityRows));
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::ProducerCheckedTermData,
    ));
    let omitted_use_keys = if has_consuming_roots && !dropped.is_empty() {
        original_omitted_use_keys(&candidates, &dropped, &mut use_budget)?
    } else {
        Vec::new()
    };
    let mut checked_term_data = checked_term_data(
        graph,
        &emitted_node_ids,
        &producer_node_ids,
        &selected_row_drafts.model_enum_members,
        &equality_producer_identity_rows,
        &clock_union_reset_projection.use_regions,
        &nodes,
        &source_map,
        &source_keys,
        &canonical_keys,
        &use_source_keys,
        &timed_substitutions,
        &omitted_use_keys,
        &regions,
        &mut meter,
        &mut use_budget,
    )?;
    drop(omitted_use_keys);
    if value_validity.renumbering.renumbers() {
        let mut row_ids = emitted_node_ids.clone();
        row_ids.extend(
            producer_node_ids
                .iter()
                .map(|(key, id)| (key.clone(), id.clone())),
        );
        if let Some(data) = &mut checked_term_data {
            value_validity
                .renumbering
                .relabel_term_data(&row_ids, data, &mut use_budget)?;
        }
        value_validity.renumbering.relabel_equality_rows(
            &row_ids,
            &mut equality_producer_identity_rows,
            &mut equality_fact_witness_rows,
            &source_map,
        );
    }
    let (use_work, use_storage) = use_budget.consumed();
    probe.use_location_spend(use_work, use_storage);
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::ProducerCheckedTermData,
    ));
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::ProducerTemporalClaimTerm,
    ));

    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::SourceRequirementOperand,
    ));
    let ResolvedSelectedRows {
        operation_members: selected_operation_member_rows,
        tuple_declarations: selected_tuple_declaration_rows,
        model_enum_declarations: selected_model_enum_declaration_rows,
        model_enum_members: selected_model_enum_member_rows,
    } = selected_row_drafts.resolve(&emitted_node_ids)?;
    let selected_source_unit_rows = graph
        .source_unit_nodes()
        .filter_map(|unit| {
            let structural_node = emitted_node_ids.get(&unit.key)?.clone();
            let TimeNominalOrigin::Source { owner, .. } = &unit.origin else {
                return None;
            };
            Some(filament_contract_model::SelectedSourceUnitRow::new(
                structural_node,
                owner_spelling(graph, owner.authority.as_str(), owner.identity.as_str()).0,
                owner_spelling(graph, owner.authority.as_str(), owner.identity.as_str()).1,
                unit.declaration()?
                    .iter()
                    .map(|segment| segment.as_str().into())
                    .collect(),
                filament_exact::UnitId::declared(unit.key.clone()),
            ))
        })
        .collect();
    let (selected_enum_declaration_rows, selected_enum_member_rows) =
        source_enum_rows(graph, &emitted_node_ids)?;
    let selected_model_enum_shape_rows = model_enum_shape_rows(graph, &emitted_node_ids)?;
    let selected_model_union_rows = model_union_rows(graph, &emitted_node_ids)?;
    let selected_source_union_rows = source_union_rows(graph, &emitted_node_ids)?;
    let selected_source_record_rows = source_record_rows(graph, &emitted_node_ids)?;
    let (selected_source_object_rows, source_object_member_facts, source_object_operations) =
        source_object_rows(graph, &emitted_node_ids)?;
    let selected_source_operation_rows = source_operation_rows(graph, &emitted_node_ids)?;
    let selected_source_tuple_rows = source_tuple_rows(graph, &emitted_node_ids)?;
    let relation_rows =
        model_relation_requirements::rows(graph, &emitted_node_ids, &emitted_refinement_ids)?;
    let requirement_rows = value_validity_requirements::rows(
        ids,
        graph,
        &operation_references,
        &producer_node_ids,
        &value_validity,
        &relation_rows,
        &omitted_causes,
        &timed_substitutions,
    )?;
    value_validity_requirements::renumber_records(&requirement_rows, &mut nodes, &mut source_map)?;
    meter.charge(&requirement_rows)?;
    let path_condition_frames =
        value_validity_requirements::frame_rows(ids, &producer_node_ids, &value_validity.frames)?;
    let type_invariant_forms = type_invariants::rows(graph, &producer_node_ids)?;
    if let Some(rows) = &type_invariant_forms {
        meter.charge(rows)?;
    }
    let selected_source_collection_rows = source_collection_rows(graph, &emitted_node_ids)?;
    let operation_effects = graph
        .operation_effects()
        .filter(|rows| operation_effects_are_carried(rows, &nodes));
    let operation_body_rows = operation_body_rows(graph, &emitted_node_ids, &nodes);
    let correlation_rows = protocol_correlation_rows(graph, &producer_node_ids, &source_map)?;
    let streaming_views = nodes
        .iter()
        .map(|node| correspondence_views_by_id.get(&node.node_id).copied())
        .collect::<Vec<_>>();
    let operand_rows = write_operand_slots_with_probe(&mut nodes, limits, probe)?;
    // Requirement ordinals and operand rows are now final. An analysis-only
    // graph keeps this complete order; no partial package bytes are encoded.
    if let Some(refusal) = missing_selection {
        if let Some(retained) = retained_graph {
            retain_refused_graph(
                retained,
                &nodes,
                &operand_rows,
                &producer_node_ids,
                cancel,
                &mut use_budget,
                probe,
            )?;
        }
        return Err(refusal);
    }
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::SourceRequirementOperand,
    ));
    let selected_exact_declaration_rows = graph.selected_exact_declaration_rows().to_vec();
    let selected_exact_field_rows = graph.selected_exact_field_rows().to_vec();
    let TypedGraph {
        semantic_graph,
        document_node_graph,
        retained_nodes,
        graph_node_count,
    } = assemble_typed_graph(
        nodes,
        streaming_views,
        operand_rows,
        keep_nodes
            || !selected_exact_declaration_rows.is_empty()
            || !selected_exact_field_rows.is_empty(),
    )?;
    let capability_report = [CheckedCapability {
        feature: root.into(),
        disposition: CheckedCapabilityDisposition::Available,
    }];
    let diagnostics = CheckedDiagnosticsV2 {
        catalog: diagnostics_catalog(),
        entries: Vec::new(),
    };
    let mut evidence = own_evidence(&lock);
    supply_extension_definitions(&mut evidence, graph, &order)?;
    // The checked-graph candidates, the structural-id tables and the
    // producer joins are emission-only: release them before the encoder's
    // working set is allocated, so the two never coexist.
    drop((
        order,
        operation_references,
        kept,
        emitted_keys,
        dropped,
        omitted_keys,
        omitted_causes,
    ));
    drop((
        emitted_node_ids,
        producer_node_ids,
        value_validity.records,
        relation_rows,
    ));
    drop((candidates, foreign));
    drop((declared_forms, source_keys));
    drop(ids_table);
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::FinalEncode));
    let package = EmittedPackage::new(graph.package_name(), &lock, |name| {
        encode_checked_package_v2_with_type_invariant_forms(
            name,
            &lock,
            &semantic_graph,
            CheckedPackageSourceCorrespondenceRef {
                source_map: &source_map,
                refinement_step_rows: (!step_rows.is_empty()).then_some(step_rows.as_slice()),
            },
            CheckedPackageSidecarsRef {
                checked_term_data: checked_term_data.as_ref(),
                temporal_bindings: (!temporal_bindings.is_empty())
                    .then_some(temporal_bindings.as_slice()),
                temporal_clause_names: (!temporal_clause_names.is_empty())
                    .then_some(temporal_clause_names.as_slice()),
                claim_names: (!claim_names.is_empty()).then_some(claim_names.as_slice()),
                operation_effects,
                operation_bodies: operation_body_rows.as_deref(),
                schedulability_claims: (!schedulability_claim_rows.is_empty())
                    .then_some(schedulability_claim_rows.as_slice()),
            },
            (!requirement_rows.is_empty()).then_some(requirement_rows.as_slice()),
            Some(&correlation_rows),
            (!path_condition_frames.is_empty()).then_some(path_condition_frames.as_slice()),
            type_invariant_forms.as_deref(),
            &capability_report,
            &diagnostics,
            limits.canonical(),
        )
        .map_err(EmitRefusal::from)
    })?;
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::FinalEncode));

    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::RetainedPostEncode));
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::RetainedSummary));
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::RetainedSummary));

    // The typed nodes outlive the bytes only for a caller that reads them,
    // or for the identity-row selection when the acquisition selected
    // exact rows; otherwise they are dropped here, before the package is
    // returned and remembered.
    #[cfg(any(test, feature = "test-support"))]
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::RetainedDisposition));
    let document = match document_node_graph {
        Some(graph) => document_nodes(graph, probe)?,
        None => Vec::new(),
    };
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::RetainedDisposition));
    probe.event(EmitProbeEvent::RetainedCounts(S4RetainedCounts {
        graph_node_count,
        exact_declaration_count: selected_exact_declaration_rows.len(),
        exact_field_count: selected_exact_field_rows.len(),
        keep_nodes,
        document_node_count: document.len(),
    }));

    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::RetainedEmissionAssembly,
    ));
    let emission = Emission {
        package,
        artifact_identity: graph.source().clone(),
        omitted,
        evidence,
        capability_report: capability_report.to_vec(),
        source_map: Arc::new(inspection_source_map),
        selected_operation_member_rows,
        selected_tuple_declaration_rows,
        selected_source_unit_rows,
        selected_model_enum_declaration_rows,
        selected_model_enum_member_rows,
        selected_enum_declaration_rows,
        selected_enum_member_rows,
        selected_source_union_rows,
        selected_source_record_rows,
        selected_source_object_rows,
        source_object_member_facts,
        source_object_operations,
        selected_source_operation_rows,
        selected_source_tuple_rows,
        selected_model_enum_shape_rows,
        selected_model_union_rows,
        selected_source_collection_rows,
        selected_exact_declaration_rows,
        selected_exact_field_rows,
        identity_row_selection: identity_rows::IdentityRowSelection::default(),
        equality_producer_identity_rows,
        equality_fact_witness_rows,
        retained_nodes,
        temporal_binding_rows,
        temporal_rows: TemporalRows {
            clauses: temporal_clause_refs,
            profile_selections: lock.profile_selections,
            bindings: temporal_bindings,
        },
    };
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::RetainedEmissionAssembly,
    ));
    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::RetainedIdentitySelection,
    ));
    let emission = emission.with_identity_row_selection(&document);
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::RetainedIdentitySelection,
    ));
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::RetainedPostEncode));
    Ok((emission, if keep_nodes { document } else { Vec::new() }))
}

/// The typed graph the encoder reads, with the facts retained beside it.
struct TypedGraph<'a> {
    semantic_graph: CheckedSemanticGraphV2<model_correspondence::StreamingBody<'a>>,
    document_node_graph: Option<CheckedSemanticGraphV2>,
    retained_nodes: RetainedNodes,
    graph_node_count: usize,
}

/// Streams model-correspondence bodies into the typed nodes and assembles the
/// graph the encoder reads. `keep_document` retains a copy for document nodes.
/// `#[string_edge]`: a node's `text` or `integer` semantic form selects the
/// literal kind its streamed body is typed by.
#[string_edge]
fn assemble_typed_graph<'a>(
    nodes: Vec<CheckedSemanticNodeV2>,
    streaming_views: Vec<Option<&'a fsl_semantics::model::normalize::EffectiveView>>,
    operand_rows: Vec<Vec<CheckedOperandEntry>>,
    keep_document: bool,
) -> Result<TypedGraph<'a>, EmitRefusal> {
    let type_kinds = nodes
        .iter()
        .filter(|node| {
            CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::ScalarType)
        })
        .filter_map(|node| {
            let kind = match node.semantic_form.as_ref() {
                "text" => LiteralKind::Text,
                "integer" => LiteralKind::Integer,
                _ => return None,
            };
            Some((node.node_id.clone(), kind))
        })
        .collect::<BTreeMap<_, _>>();
    let document_node_graph = keep_document.then(|| CheckedSemanticGraphV2 {
        graph_version: GRAPH_V2.into(),
        nodes: nodes.clone(),
        operand_rows: operand_rows.clone(),
    });
    let retained_nodes = RetainedNodes::of_nodes(&nodes);
    let graph_node_count = nodes.len();
    let mut nodes = nodes
        .into_iter()
        .zip(streaming_views)
        .map(|(node, view)| {
            let CheckedSemanticNodeV2 {
                node_id,
                schema_version,
                node_tag,
                semantic_form,
                semantic_type,
                dependencies,
                occurrences,
                recursion_group,
                declaration,
                owner,
                owner_model,
                check_mode,
                body,
            } = node;
            let body = model_correspondence::streaming_body(body, view, &type_kinds)?;
            Ok(CheckedSemanticNodeV2 {
                node_id,
                schema_version,
                node_tag,
                semantic_form,
                semantic_type,
                dependencies,
                occurrences,
                recursion_group,
                declaration,
                owner,
                owner_model,
                check_mode,
                body,
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    // The collection reuses the typed nodes' larger allocation.
    nodes.shrink_to_fit();
    let semantic_graph = CheckedSemanticGraphV2 {
        graph_version: GRAPH_V2.into(),
        nodes,
        operand_rows,
    };
    Ok(TypedGraph {
        semantic_graph,
        document_node_graph,
        retained_nodes,
        graph_node_count,
    })
}

/// An analysis-only graph keeps the complete order and the unavailable causes
/// re-keyed to the final canonical keys; no partial package bytes are encoded.
#[implements("FR-277-AC-16")]
fn retain_refused_graph(
    retained: &mut AnalysisGraphCapture,
    nodes: &[CheckedSemanticNodeV2],
    operand_rows: &[Vec<CheckedOperandEntry>],
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    cancel: &Cancel,
    use_budget: &mut UseEmissionBudget,
    probe: &mut dyn EmitProbe,
) -> Result<(), EmitRefusal> {
    let node_ids = nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect::<Vec<_>>();
    let wire = fsl_semantics::check::wire_id::WireGraph::with_operand_rows(&node_ids, operand_rows)
        .map_err(|_| EmitRefusal::SourceMapInvariant)?;
    let mut final_unavailable = BTreeMap::new();
    for (key, cause) in std::mem::take(&mut retained.unavailable) {
        if let Some(id) = producer_node_ids.get(&key) {
            let canonical = wire.key(id).map_err(|_| EmitRefusal::SourceMapInvariant)?;
            final_unavailable.insert(canonical, cause.clone());
        }
        final_unavailable.insert(key, cause);
    }
    let indexed = crate::EmissionGraph::from_emitted_nodes(
        wire,
        final_unavailable,
        nodes,
        cancel,
        use_budget,
    );
    let (work, storage) = use_budget.consumed();
    probe.use_location_spend(work, storage);
    retained.graph = Some(indexed?);
    Ok(())
}

/// Adds `selection` unless the lock already selects it.
fn push_selection(selections: &mut Vec<CheckedSelection>, selection: CheckedSelection) {
    if !selections.contains(&selection) {
        selections.push(selection);
    }
}

/// The agent-ix profile selection of `role` named by `identity`.
fn agent_ix_selection(role: CheckedSelectionRole, identity: &str) -> CheckedSelection {
    CheckedSelection {
        role,
        definition: CheckedArtifactRef {
            authority: "agent-ix".into(),
            identity: identity.into(),
        },
    }
}

/// The profile selections and laws the lock names: each selected composition,
/// temporal, clock-control, probability, trace-set and assurance profile.
#[implements("FR-530-AC-11")]
fn lock_profile_selections(
    graph: &CheckedGraph,
    order: &[&Candidate<'_>],
    emitted_refinements: &[&fsl_semantics::check::CheckedRefinement],
    nodes: &[CheckedSemanticNodeV2],
) -> (Vec<CheckedSelection>, Vec<DefinitionReference>) {
    let (mut profile_selections, mut laws) = split_laws(order);
    for composition in graph.compositions() {
        if let Some(profile) = composition.composition_profile() {
            push_selection(
                &mut profile_selections,
                CheckedSelection {
                    role: CheckedSelectionRole::CompositionProfile,
                    definition: CheckedArtifactRef {
                        authority: profile.authority().into(),
                        identity: profile.identity().into(),
                    },
                },
            );
        }
    }
    for refinement in emitted_refinements {
        push_selection(
            &mut profile_selections,
            agent_ix_selection(
                CheckedSelectionRole::TemporalProfile,
                refinement.profile().selection.identity.as_str(),
            ),
        );
    }
    // A clock-reading control node needs the lock to select a temporal
    // profile (FSpec FR-464 "Profiles and laws").
    if let Some(profile) = clock_control_profile(graph, nodes) {
        push_selection(
            &mut profile_selections,
            agent_ix_selection(CheckedSelectionRole::TemporalProfile, profile.identity()),
        );
    }
    select_probability_formula_profiles(graph, &mut profile_selections);
    // A finite trace-set clause names its profile in its body aggregate, so the
    // lock selects that same profile here for the member to resolve against.
    for hyper in graph.finite_hyper_clauses() {
        push_selection(
            &mut profile_selections,
            CheckedSelection {
                role: CheckedSelectionRole::TemporalProfile,
                definition: profile_definition(hyper.profile()),
            },
        );
    }
    // The IEEE trigger includes a declared float with no IEEE application.
    // Keep the selected, admitted policy even when no node needs its law.
    if let Some(profile) = graph.scope().ieee_profile_selection() {
        laws.push(profile.definition().clone());
    }
    if graph.assurance_profile_selected() {
        push_selection(
            &mut profile_selections,
            agent_ix_selection(
                CheckedSelectionRole::AssuranceProfile,
                fsl_semantics::check::AssuranceProfile::Certified.identity(),
            ),
        );
    }
    (profile_selections, laws)
}

/// What one time source's emission reads and never changes.
#[derive(Clone, Copy)]
struct TimedSourceContext<'a, 'g> {
    ids: &'a StructuralIds,
    graph: &'a CheckedGraph,
    timed_models_by_source:
        &'a BTreeMap<(String, NodeKey), Vec<&'g fsl_semantics::check::TimedModel>>,
    clock_place_nodes: &'a BTreeMap<CheckedNodeId, Result<CheckedClockPlace, &'static str>>,
    text_type: &'a CheckedNodeId,
    rational_type: &'a CheckedNodeId,
}

/// The typed graph a time source's nodes are appended to.
struct TimedGraphParts<'a> {
    nodes: &'a mut Vec<CheckedSemanticNodeV2>,
    source_map: &'a mut Vec<CheckedSourceMapEntry>,
    existing_node_ids: &'a mut BTreeSet<CheckedNodeId>,
    known_nominals: &'a mut BTreeSet<CheckedNodeId>,
}

/// FSpec FR-322 "Timed-model nodes": writes every time source's timed model,
/// then rekeys, merges and orders the timed aggregates. Returns the key
/// substitutions the rekeying made.
fn emit_time_source_models(
    ids: &StructuralIds,
    graph: &CheckedGraph,
    timed_models_by_source: &BTreeMap<(String, NodeKey), Vec<&fsl_semantics::check::TimedModel>>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    use_budget: &mut UseEmissionBudget,
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let mut timed_substitutions = Vec::new();
    let mut known_nominals = BTreeSet::new();
    let mut existing_node_ids: BTreeSet<CheckedNodeId> =
        nodes.iter().map(|node| node.node_id.clone()).collect();
    let mut clock_place_nodes: BTreeMap<CheckedNodeId, Result<CheckedClockPlace, &'static str>> =
        BTreeMap::new();
    for node in nodes.iter() {
        clock_place_nodes.insert(node.node_id.clone(), CheckedClockPlace::project(node));
    }
    let text_type = match literal_type(&nodes, "text") {
        Some(id) => id,
        None => node_id(
            ids,
            fsl_semantics::check::builtin_text_type_key(graph.package_name()).map_err(encoding)?,
        ),
    };
    let rational_type = node_id(
        ids,
        fsl_semantics::check::builtin_rational_type_key(graph.package_name()).map_err(encoding)?,
    );
    for (index, source) in graph.time_sources().iter().enumerate() {
        write_time_source(
            TimedSourceContext {
                ids,
                graph,
                timed_models_by_source,
                clock_place_nodes: &clock_place_nodes,
                text_type: &text_type,
                rational_type: &rational_type,
            },
            index,
            source,
            TimedGraphParts {
                nodes: &mut *nodes,
                source_map: &mut *source_map,
                existing_node_ids: &mut existing_node_ids,
                known_nominals: &mut known_nominals,
            },
        )?;
    }
    timed_substitutions.extend(rekey_timed_model_nodes(
        ids, nodes, source_map, &mut None, use_budget,
    )?);
    merge_equal_timed_nodes(nodes, source_map)?;
    // FSpec FR-322 "Aggregate order": the lists are written in declared
    // order, which reads the nodes' regions and structure alone, and
    // the nodes whose lists moved are rekeyed.
    if timed_order::order_timed_aggregates(nodes, &source_map).map_err(EmitRefusal::TimedOrder)? {
        timed_substitutions.extend(rekey_timed_model_nodes(
            ids, nodes, source_map, &mut None, use_budget,
        )?);
        merge_equal_timed_nodes(nodes, source_map)?;
    }
    timed_substitutions.extend(settle_clock_predicates(ids, nodes, source_map)?);
    Ok(timed_substitutions)
}

/// One time source's timed model nodes, scalar types and source-map entries.
fn write_time_source(
    cx: TimedSourceContext<'_, '_>,
    index: usize,
    source: &fsl_semantics::check::ModelTimeSource,
    parts: TimedGraphParts<'_>,
) -> Result<(), EmitRefusal> {
    let TimedSourceContext {
        ids,
        graph,
        timed_models_by_source,
        clock_place_nodes,
        text_type,
        rational_type,
    } = cx;
    let TimedGraphParts {
        nodes,
        source_map,
        existing_node_ids,
        known_nominals,
    } = parts;
    let source_timed_models = timed_models_by_source
        .get(&(source.model.clone(), source.model_node.clone()))
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let placeholder = |kind: &str| {
        fsl_semantics::check::structural_node_key(
            graph.package_name(),
            vec![PathSegment::Text(format!("timed-pending-{kind}-{index}"))],
            0,
        )
        .map(|key| node_id(ids, key))
        .map_err(encoding)
    };
    // Two units may bind one alias to two packages, each timing its own
    // model: the roots share one declared name, so the ordinal among
    // the sources of that alias tells them apart. The first (and, with
    // one package, the only) root keeps ordinal 0.
    let root_ordinal = graph.time_sources()[..index]
        .iter()
        .filter(|earlier| earlier.model == source.model)
        .count() as u64;
    let root_id = fsl_semantics::check::structural_node_key(
        graph.package_name(),
        vec![PathSegment::Text(format!("timed-pending-root-{index}"))],
        root_ordinal,
    )
    .map(|key| node_id(ids, key))
    .map_err(encoding)?;
    let unit_source = source
        .declared_in
        .clone()
        .unwrap_or_else(|| graph.source().clone());
    let mut model = CheckedTimedModel::from_checked_time_source(
        source,
        placeholder("source")?,
        root_id,
        CheckedNodeOwner::Source {
            authority: unit_source.authority().into(),
            identity: unit_source.identity().into(),
        },
        text_type.clone(),
        rational_type.clone(),
        &source.model,
    )
    .ok_or(EmitRefusal::TimedModelWriterInvariant(
        "checked tick source has no operation anchor",
    ))?;
    let source_region = SourceRegion::new(
        unit_source.clone(),
        source.span.start as u64,
        source.span.end as u64,
    )
    .map_err(encoding)?;
    let generated = CheckedSourceRegion {
        source: source_artifact(&unit_source),
        start: source_region.start(),
        end: source_region.end(),
    };
    push_scalar_type_indexed(
        nodes,
        source_map,
        existing_node_ids,
        text_type,
        "text",
        &generated,
    );
    if matches!(
        &source.source,
        fsl_semantics::check::TimeSourceKind::Tick { .. }
    ) {
        push_scalar_type_indexed(
            nodes,
            source_map,
            existing_node_ids,
            rational_type,
            "rational",
            &generated,
        );
    }
    // FSpec FR-322 "Timed-model nodes": the template `clock_place`
    // of each clock path, which S3 wrote so that a `presence_read`
    // names it, read back from its emitted node.
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(graph.package_name()).map_err(encoding)?,
    );
    model.clock_places = source_timed_models
        .iter()
        .flat_map(|timed| timed.place_nodes())
        .map(|key| {
            let id = node_id(ids, key);
            let written =
                clock_place_nodes
                    .get(&id)
                    .ok_or(EmitRefusal::TimedModelWriterInvariant(
                        "a clock place S3 wrote is emitted",
                    ))?;
            written
                .clone()
                .map_err(EmitRefusal::TimedModelWriterInvariant)
        })
        .collect::<Result<_, _>>()?;
    // FSpec FR-322 "Timed-model nodes": one `urgency` node for each
    // `urgent` declaration, in declared order (FR-322 "Aggregate
    // order"), each located at its declaration so that its order key
    // is its own region. S3 refuses a model whose `urgent when`
    // predicate it has not lowered (FR-230-AC-50), so each `when`
    // here names its predicate's expression node. Declarations of
    // equal content are one node (its key is its content) with one
    // `expression` occurrence at each declaration (FR-322: every node
    // has one or more source occurrences); the root lists it once.
    let mut regions_of: BTreeMap<CheckedNodeId, Vec<(u64, u64)>> = BTreeMap::new();
    let mut declared = Vec::new();
    for timed in source_timed_models {
        for (at, urgency) in timed.urgency().iter().enumerate() {
            let id = placeholder(&format!("urgency-{at}"))?;
            let metadata = TimedNodeMetadata {
                node_id: id.clone(),
                schema_version: GRAPH_V2.into(),
                semantic_type: id.clone(),
                dependencies: Vec::new(),
                occurrences: vec![CheckedOccurrence {
                    role: CheckedOccurrenceRole::Expression,
                    ordinal: 0,
                }],
                recursion_group: None,
                declaration: None,
                owner: None,
            };
            let node = match urgency {
                fsl_semantics::check::Urgency::When { .. } => CheckedUrgency::When {
                    metadata,
                    predicate: timed
                        .urgency_predicate_node(at)
                        .map(|key| node_id(ids, key))
                        .ok_or(EmitRefusal::TimedModelWriterInvariant(
                            "an emitted `urgent when` has a lowered predicate",
                        ))?,
                },
                fsl_semantics::check::Urgency::Operation { operation_name, .. } => {
                    CheckedUrgency::Operation {
                        metadata,
                        model: model.model.clone(),
                        operation_name: operation_name.clone(),
                    }
                }
            };
            let span = urgency.span();
            declared.push(((span.start as u64, span.end as u64), node));
        }
    }
    declared.sort_by_key(|(region, _)| *region);
    let mut urgencies: Vec<CheckedUrgency> = Vec::new();
    for (region, node) in declared {
        let same = urgencies
            .iter_mut()
            .find(|written| match (&**written, &node) {
                (
                    CheckedUrgency::When { predicate, .. },
                    CheckedUrgency::When {
                        predicate: other, ..
                    },
                ) => predicate == other,
                (
                    CheckedUrgency::Operation {
                        model,
                        operation_name,
                        ..
                    },
                    CheckedUrgency::Operation {
                        model: other_model,
                        operation_name: other_name,
                        ..
                    },
                ) => model == other_model && operation_name == other_name,
                _ => false,
            });
        let (written, metadata) = match same {
            Some(written) => {
                let metadata = match written {
                    CheckedUrgency::When { metadata, .. }
                    | CheckedUrgency::Operation { metadata, .. } => metadata,
                };
                let ordinal = metadata.occurrences.len() as u64;
                metadata.occurrences.push(CheckedOccurrence {
                    role: CheckedOccurrenceRole::Expression,
                    ordinal,
                });
                (true, metadata.node_id.clone())
            }
            None => {
                let id = match &node {
                    CheckedUrgency::When { metadata, .. }
                    | CheckedUrgency::Operation { metadata, .. } => metadata.node_id.clone(),
                };
                (false, id)
            }
        };
        regions_of.entry(metadata).or_default().push(region);
        if !written {
            urgencies.push(node);
        }
    }
    model.urgencies = urgencies;
    let unit_node = model.source.unit.clone();
    // FSpec FR-322 "Clause nodes": the guards, resets, invariants
    // and constraints S3 lowered, each located at its own source.
    if let Some(clauses) = source_timed_models
        .first()
        .copied()
        .and_then(fsl_semantics::check::TimedModel::clause_nodes)
    {
        let places: Vec<CheckedNodeId> = model
            .clock_places
            .iter()
            .map(|place| place.metadata.node_id.clone())
            .collect();
        let unit = model.source.unit.clone();
        write_clauses(
            ids,
            &mut model,
            clauses,
            &places,
            &unit,
            &placeholder,
            &mut regions_of,
        )?;
    }
    if let Some(timed) = timed_models_of(graph, source).next() {
        list_claim_constraints(ids, &mut model, timed.claim_constraints(), &unit_node)?;
    }
    if !model.clock_places.is_empty() {
        push_scalar_type_indexed(
            nodes,
            source_map,
            existing_node_ids,
            &integer_type,
            "integer",
            &generated,
        );
        model.literal_types.integer = Some(integer_type);
    }
    for nominal in &source.nominal_nodes {
        write_time_nominal(
            ids,
            graph,
            nominal,
            &source_region,
            nodes,
            source_map,
            known_nominals,
        )?;
    }
    for node in model
        .write_nodes()
        .map_err(EmitRefusal::TimedModelWriterInvariant)?
    {
        // A clock place is S3's node, emitted with the graph.
        if existing_node_ids.contains(&node.node_id) {
            continue;
        }
        if node.occurrences.is_empty() {
            return Err(EmitRefusal::TimedModelWriterInvariant(
                "timed nodes must retain their source occurrence",
            ));
        }
        let regions = regions_of.get(&node.node_id);
        for (at, occurrence) in node.occurrences.iter().enumerate() {
            let (start, end) = regions
                .and_then(|regions| regions.get(at))
                .copied()
                .unwrap_or((source_region.start(), source_region.end()));
            source_map.push(CheckedSourceMapEntry {
                node_id: node.node_id.clone(),
                role: occurrence.role.clone(),
                ordinal: occurrence.ordinal,
                regions: vec![CheckedSourceRegion {
                    source: source_artifact(&unit_source),
                    start,
                    end,
                }],
                temporal_intervals: None,
            });
        }
        existing_node_ids.insert(node.node_id.clone());
        nodes.push(node);
    }
    Ok(())
}

/// The refinements written beside the graph's own nodes.
struct EmittedRefinements<'g> {
    refinements: Vec<&'g fsl_semantics::check::CheckedRefinement>,
    ids: HashMap<OccurrenceKey, CheckedNodeId>,
    step_rows: Vec<filament_contract_model::CheckedRefinementStepRowRegion>,
}

/// Writes each refinement node in node-id order with its source-map entries,
/// and orders the step sidecar by owner node id, then ordinal (FR-322).
fn append_refinement_nodes<'g>(
    ids: &StructuralIds,
    package: &'g CheckedPackage,
    limits: EmitLimits,
    foreign: &mut ForeignNodes,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    sources: &mut BTreeSet<CheckedSourceRef>,
) -> Result<EmittedRefinements<'g>, EmitRefusal> {
    let graph = package.graph();
    let mut emitted_refinements = Vec::new();
    let mut emitted_refinement_ids = HashMap::new();
    let mut step_rows = Vec::new();
    for refinement in graph.refinements() {
        if !refinement.v2_emittable() {
            return Err(EmitRefusal::RefinementNotEmitted);
        }
        let region = graph
            .refinement_declaration_region(refinement)
            .filter(|region| region.start() < region.end())
            .ok_or(EmitRefusal::UnlocatedRefinementDeclaration)?;
        let (mut node, entries, rows) = refinement_node(ids, graph, refinement, &region)?;
        let occurrence = refinement
            .requirement_occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        if emitted_refinement_ids
            .insert(occurrence.clone(), node.node_id.clone())
            .is_some()
        {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        write_external_keys(ids, package, limits, foreign, &mut node.body)?;
        step_rows.extend(rows);
        let insertion = nodes.partition_point(|existing| existing.node_id < node.node_id);
        nodes.insert(insertion, node.clone());
        source_map.extend(entries);
        sources.insert(source_artifact(region.source()));
        emitted_refinements.push(refinement);
    }
    // FR-322: the sidecar is ordered by owner node id, then ordinal.
    step_rows
        .sort_by(|left, right| (&left.node_id, left.ordinal).cmp(&(&right.node_id, right.ordinal)));
    Ok(EmittedRefinements {
        refinements: emitted_refinements,
        ids: emitted_refinement_ids,
        step_rows,
    })
}

/// The selected-row sidecars known before structural ids are final: each is
/// keyed by the node key its row anchors to.
struct SelectedRowDrafts {
    operation_members: Vec<(NodeKey, filament_contract_model::SelectedOperationMemberRow)>,
    tuple_declarations: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    model_enum_declarations: Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    model_enum_members: Vec<(
        NodeKey,
        NodeKey,
        filament_contract_model::SelectedModelEnumMemberRow,
    )>,
}

/// The selected-row sidecars resolved to the final structural ids.
struct ResolvedSelectedRows {
    operation_members: Vec<filament_contract_model::SelectedOperationMemberRow>,
    tuple_declarations: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
    model_enum_declarations: Vec<filament_contract_model::SelectedModelEnumDeclarationRow>,
    model_enum_members: Vec<filament_contract_model::SelectedModelEnumMemberRow>,
}

impl SelectedRowDrafts {
    /// The drafts of every row whose anchor is an emitted node.
    fn of(ids: &StructuralIds, graph: &CheckedGraph, emitted_keys: &HashSet<NodeKey>) -> Self {
        let operation_members: Vec<(NodeKey, filament_contract_model::SelectedOperationMemberRow)> =
            graph
                .semantic_graph()
                .selected_operation_members()
                .filter(|(anchor, _)| emitted_keys.contains(*anchor))
                .map(|(anchor, member)| {
                    (
                        anchor.clone(),
                        filament_contract_model::SelectedOperationMemberRow {
                            anchor: node_id(ids, anchor),
                            selected_document: member.selected_document.clone(),
                            declaring_form: member.declaring_form,
                            original_model_identity: member.original_model_identity.clone(),
                            original_operation_identity: member.original_operation_identity.clone(),
                            selected_operation_identity: member.selected_operation_identity.clone(),
                        },
                    )
                })
                .collect();
        let tuple_declarations: Vec<filament_contract_model::SelectedTupleDeclarationRow> = graph
            .selected_tuple_declaration_rows()
            .iter()
            .filter(|row| emitted_keys.contains(&row.node_key))
            .cloned()
            .collect();
        let model_enum_declarations: Vec<filament_contract_model::SelectedModelEnumDeclarationRow> =
            graph
                .semantic_graph()
                .selected_model_enum_declarations()
                .filter(|(key, _)| emitted_keys.contains(*key))
                .map(|(key, selected)| {
                    filament_contract_model::SelectedModelEnumDeclarationRow::new(
                        node_id(ids, key),
                        selected.selected_document.clone(),
                        selected.original_identity.clone(),
                        key.clone(),
                    )
                })
                .collect();
        let model_enum_members: Vec<(
            NodeKey,
            NodeKey,
            filament_contract_model::SelectedModelEnumMemberRow,
        )> = graph
            .semantic_graph()
            .selected_model_enum_members()
            .filter(|(key, _)| emitted_keys.contains(*key))
            .map(|(key, selected)| {
                (
                    key.clone(),
                    selected.declaration_key.clone(),
                    filament_contract_model::SelectedModelEnumMemberRow::new(
                        node_id(ids, key),
                        node_id(ids, &selected.declaration_key),
                        selected.selected_document.clone(),
                        selected.enum_original_identity.clone(),
                        selected.member_original_identity.clone(),
                        selected.case.clone(),
                        key.clone(),
                    ),
                )
            })
            .collect();
        Self {
            operation_members,
            tuple_declarations,
            model_enum_declarations,
            model_enum_members,
        }
    }

    /// Joins each draft to its node's final structural id.
    fn resolve(
        self,
        emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    ) -> Result<ResolvedSelectedRows, EmitRefusal> {
        let selected_operation_member_rows = self
            .operation_members
            .into_iter()
            .map(|(key, mut row)| {
                row.anchor = emitted_node_ids
                    .get(&key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                Ok(row)
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        let selected_tuple_declaration_rows = self
            .tuple_declarations
            .into_iter()
            .map(|mut row| {
                row.structural_node = emitted_node_ids
                    .get(&row.node_key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                Ok(row)
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        let selected_model_enum_declaration_rows = self
            .model_enum_declarations
            .into_iter()
            .map(|mut row| {
                row.structural_node = emitted_node_ids
                    .get(&row.node_key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                Ok(row)
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        let selected_model_enum_member_rows = self
            .model_enum_members
            .into_iter()
            .map(|(key, declaration_key, mut row)| {
                row.structural_node = emitted_node_ids
                    .get(&key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                row.declaration_node = emitted_node_ids
                    .get(&declaration_key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                Ok(row)
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        Ok(ResolvedSelectedRows {
            operation_members: selected_operation_member_rows,
            tuple_declarations: selected_tuple_declaration_rows,
            model_enum_declarations: selected_model_enum_declaration_rows,
            model_enum_members: selected_model_enum_member_rows,
        })
    }
}

/// Which candidates the emitter omits and why, and the dimension packages
/// the model selections name.
struct OmissionPlan<'p> {
    selected_dimension_packages: BTreeSet<&'p str>,
    causes: HashMap<NodeKey, OmissionCause>,
    keys: HashSet<NodeKey>,
    dropped: HashSet<usize>,
    omitted: Vec<OmittedNode>,
}

/// Decides the omissions among `candidates` and refuses a stale protocol
/// reference to a dropped candidate.
fn plan_omissions<'p, 'g>(
    ids: &StructuralIds,
    package: &'p CheckedPackage,
    candidates: &Candidates<'_>,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    operation_references: &OperationContractReferenceResolver<'g>,
) -> Result<OmissionPlan<'p>, EmitRefusal> {
    let graph = package.graph();
    // Nodes the emitter writes beside the graph's own: each model root, and
    // each model-owned time unit node a `duration` window is typed by.
    let mut external: HashSet<NodeKey> = graph
        .model_roots()
        .map(|(_, key)| key)
        .chain(graph.temporal_clauses().iter().flat_map(|temporal| {
            temporal
                .clause()
                .duration_window_model_nodes()
                .map(|nominal| nominal.key.clone())
        }))
        .collect();
    let mut selected_models: BTreeSet<&str> = graph
        .model_roots()
        .map(|(selection, _)| selection.identity.as_str())
        .collect();
    let mut selected_dimension_packages: BTreeSet<&str> = graph
        .model_selections()
        .iter()
        .map(|selection| selection.identity.as_str())
        .collect();
    collect_dependency_model_selections(
        package,
        &mut selected_models,
        &mut selected_dimension_packages,
        &mut external,
    );
    let omitted = omissions(
        ids,
        candidates,
        graph.source(),
        decodes,
        &external,
        &selected_models,
        &|| value_validity_requirements::record_names(graph, operation_references),
    )?;
    let causes: HashMap<NodeKey, OmissionCause> = omitted
        .iter()
        .map(|(position, omission)| {
            (
                candidates.order[*position].key.clone(),
                omission.cause.clone(),
            )
        })
        .collect();
    let keys = causes.keys().cloned().collect::<HashSet<_>>();
    let dropped: HashSet<usize> = omitted.iter().map(|(position, _)| *position).collect();
    let omitted: Vec<OmittedNode> = omitted.into_iter().map(|(_, omission)| omission).collect();
    stale_protocol_reference(ids, candidates, &dropped)?;
    Ok(OmissionPlan {
        selected_dimension_packages,
        causes,
        keys,
        dropped,
        omitted,
    })
}

/// FR-092 "Source enum identity rows": one declaration row per emitted
/// source-owned enum and one member row per emitted case, joined to the final
/// structural ids. The declaration row holds the admitted binding's checked
/// `EnumShape` and each member row the shape's variant at its case's rank,
/// read from the binding and never rebuilt from keys. A declaration bound
/// twice is one row; an emitted declaration whose case node is not emitted
/// is a writer fault.
pub(crate) fn source_enum_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<
    (
        Vec<filament_contract_model::SelectedEnumDeclarationRow>,
        Vec<filament_contract_model::SelectedEnumMemberRow>,
    ),
    EmitRefusal,
> {
    let semantic = graph.semantic_graph();
    let mut declarations = std::collections::BTreeMap::new();
    let mut members = std::collections::BTreeMap::new();
    let plan_enums = graph
        .syntheses()
        .iter()
        .filter_map(|synthesis| synthesis.plan())
        .map(|plan| &plan.shape().operation_enum);
    for binding in graph.scope().enums().iter().chain(plan_enums) {
        let key = binding.declaration.key();
        let Some(structural_node) = emitted.get(&key) else {
            continue;
        };
        if declarations.contains_key(&key) {
            continue;
        }
        let declaration = semantic
            .source_enum_declaration(&key)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let shape = binding.shape();
        let variants: Vec<filament_exact::VariantId> = shape.variants().cloned().collect();
        if variants.len() != binding.members.len() {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        for (member, variant) in binding.members.iter().zip(variants) {
            let member_key = member.member();
            let node = emitted
                .get(&member_key)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            members.insert(
                member_key.clone(),
                filament_contract_model::SelectedEnumMemberRow::new(
                    node.clone(),
                    owner_spelling(
                        graph,
                        declaration.owner.authority(),
                        declaration.owner.identity(),
                    )
                    .0,
                    owner_spelling(
                        graph,
                        declaration.owner.authority(),
                        declaration.owner.identity(),
                    )
                    .1,
                    structural_node.clone(),
                    declaration.qualified_declaration.clone(),
                    member.case(),
                    member_key,
                    variant,
                ),
            );
        }
        declarations.insert(
            key.clone(),
            filament_contract_model::SelectedEnumDeclarationRow::new(
                structural_node.clone(),
                owner_spelling(
                    graph,
                    declaration.owner.authority(),
                    declaration.owner.identity(),
                )
                .0,
                owner_spelling(
                    graph,
                    declaration.owner.authority(),
                    declaration.owner.identity(),
                )
                .1,
                declaration.qualified_declaration.clone(),
                key,
                shape,
            ),
        );
    }
    Ok((
        declarations.into_values().collect(),
        members.into_values().collect(),
    ))
}

/// FR-092 "Source union identity rows": one row per emitted source-owned
/// union, joined to its final structural id. Each sealed member is the one
/// the check minted (read from the checked type environment, never rebuilt)
/// and carries the final ids of its payload type nodes in position order,
/// read from the union node's own member bindings. A union the unit declares
/// but no emitted node reaches has no row; an emitted union whose members or
/// payload nodes cannot be joined is a writer fault.
fn source_union_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::SelectedSourceUnionRow>, EmitRefusal> {
    use filament_semantic_value::declaration::CompositeShape;

    let mut rows = Vec::new();
    for declaration in emission_composites(graph) {
        let CompositeShape::Union(declared) = declaration.shape() else {
            continue;
        };
        let sealed = declared
            .iter()
            .map(|member| member.member().ok_or(EmitRefusal::SourceMapInvariant))
            .collect::<Result<Vec<_>, _>>()?;
        let Some(settled_key) = sealed.first().map(|member| member.declaration().clone()) else {
            continue;
        };
        let (Some(node), Some(structural_node)) = (
            graph.semantic_graph().node(settled_key.clone()),
            emitted.get(&settled_key),
        ) else {
            continue;
        };
        let (Some(Owner::Source(owner)), Some(qualified)) = (node.owner(), node.declaration())
        else {
            continue;
        };
        let payloads = node
            .union_member_payload_nodes()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let members = union_member_rows(
            declared,
            &sealed,
            payloads,
            emitted,
            graph.source_clock_members(&declaration.key()),
        )?;
        rows.push(filament_contract_model::SelectedSourceUnionRow::new(
            structural_node.clone(),
            owner_spelling(graph, owner.authority(), owner.identity()).0,
            owner_spelling(graph, owner.authority(), owner.identity()).1,
            qualified
                .iter()
                .map(|segment| segment.as_str().into())
                .collect(),
            declaration.key(),
            settled_key,
            members,
        ));
    }
    Ok(rows)
}

/// One row per emitted selected model union (a payload-bearing variant
/// type), joined to its final structural id. The sealed members are the ones
/// the check minted, read from the checked type environment and never
/// rebuilt; ranks are the cases' canonical byte order; positions, original
/// case identities and payload nodes are the lowering's retained facts. A
/// union whose composite, sealed members or payload nodes cannot be joined is
/// a writer fault; a union no emitted node names has no row.
fn model_union_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::SelectedModelUnionRow>, EmitRefusal> {
    use filament_contract_model::{
        SelectedModelUnionCaseRow as CaseRow, SelectedModelUnionPayload as Payload,
    };
    use filament_semantic_value::declaration::CompositeShape;
    use fsl_semantics::check::SelectedModelUnionPayload as Retained;

    let semantic = graph.semantic_graph();
    let mut rows = Vec::new();
    for (node_key, selected) in semantic.selected_model_unions() {
        let Some(structural_node) = emitted.get(node_key) else {
            continue;
        };
        let declaration = graph
            .scope()
            .types()
            .composite(node_key.clone())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let CompositeShape::Union(declared) = declaration.shape() else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        if declared.len() != selected.cases.len() {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        let mut settled_key = None;
        let mut cases = Vec::with_capacity(declared.len());
        for (rank, (member, case)) in declared.iter().zip(&selected.cases).enumerate() {
            let sealed = member.member().ok_or(EmitRefusal::SourceMapInvariant)?;
            if sealed.identifier() != case.name.as_ref() {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            settled_key.get_or_insert_with(|| sealed.declaration().clone());
            let payload = match &case.payload {
                Retained::None => Payload::None,
                Retained::Clock => Payload::Clock {
                    payload_type: "ix://filament/native/Clock".into(),
                },
                Retained::Data {
                    node,
                    original_type,
                } => Payload::Data {
                    node: emitted
                        .get(node)
                        .cloned()
                        .ok_or(EmitRefusal::SourceMapInvariant)?,
                    original_type: original_type.clone(),
                },
            };
            cases.push(CaseRow {
                rank: u64::try_from(rank).map_err(|_| EmitRefusal::SourceMapInvariant)?,
                position: u64::try_from(case.position)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
                name: case.name.clone(),
                original_case: filament_exact::OriginalDeclarationKey::new(
                    selected.selected_document.as_ref(),
                    case.original_identity.as_ref(),
                ),
                member: sealed.clone(),
                payload,
            });
        }
        rows.push(filament_contract_model::SelectedModelUnionRow {
            structural_node: structural_node.clone(),
            selected_document: selected.selected_document.clone(),
            type_handle: declaration.key(),
            settled_key: settled_key.ok_or(EmitRefusal::SourceMapInvariant)?,
            cases,
        });
    }
    Ok(rows)
}

/// FR-092 "Source record identity rows": one row per emitted source-owned
/// record, joined to its final structural id. Declared names, presence and
/// field types come from the checked declaration; binding names and type
/// nodes come from the emitted record node; the two are joined by position.
fn source_record_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<SelectedSourceRecordRow>, EmitRefusal> {
    source_record_rows_over(graph, emitted, emission_composites(graph))
}

/// [`source_record_rows`] over the record declarations `declarations`. An
/// emitted source record node that no declaration of `declarations` joins to,
/// a declared record whose node is absent from the graph or is a source
/// composite without an owner or declaration, and a binding list or type node
/// that cannot be joined are writer faults; a record node that was not
/// emitted, and a model-owned record, have no row.
fn source_record_rows_over<'d>(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declarations: impl Iterator<Item = &'d filament_semantic_value::declaration::CompositeDeclaration>,
) -> Result<Vec<SelectedSourceRecordRow>, EmitRefusal> {
    use filament_semantic_value::declaration::CompositeShape;

    let semantic = graph.semantic_graph();
    let mut rows = Vec::new();
    for declaration in declarations {
        let CompositeShape::Record(declared) = declaration.shape() else {
            continue;
        };
        let Some(node_key) = semantic.composite_node(&declaration.key()) else {
            continue;
        };
        let node = semantic
            .node(node_key.clone())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        if node.node_tag() != NodeTag::CompositeType {
            // A selected model record uses its model-owned node.
            continue;
        }
        let (Some(Owner::Source(owner)), Some(qualified)) = (node.owner(), node.declaration())
        else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(node_key) else {
            continue;
        };
        let bindings = node
            .record_member_nodes()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let members = record_member_rows(
            declared,
            bindings,
            emitted,
            graph.source_clock_members(&declaration.key()),
        )?;
        rows.push((
            node_key.clone(),
            SelectedSourceRecordRow {
                structural_node: structural_node.clone(),
                source_authority: owner_spelling(graph, owner.authority(), owner.identity())
                    .0
                    .into(),
                source_identity: owner_spelling(graph, owner.authority(), owner.identity())
                    .1
                    .into(),
                qualified_declaration: qualified
                    .iter()
                    .map(|segment| segment.as_str().into())
                    .collect(),
                record_key: declaration.key(),
                members,
            },
        ));
    }
    let rowed: std::collections::BTreeSet<&NodeKey> = rows.iter().map(|(key, _)| key).collect();
    let unmatched = semantic.nodes().any(|node| {
        node.node_tag() == NodeTag::CompositeType
            && matches!(node.owner(), Some(Owner::Source(_)))
            && node
                .record_member_nodes()
                .is_some_and(|bindings| !bindings.is_empty())
            && emitted.contains_key(&node.key())
            && !rowed.contains(&node.key())
    });
    if unmatched {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    rows.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(rows.into_iter().map(|(_, row)| row).collect())
}

/// The source-object rows, the checked member facts and the own-operation
/// entries of each, aligned one-for-one.
type SourceObjectRows = (
    Vec<filament_contract_model::SelectedSourceObjectRow>,
    Vec<Vec<SourceObjectMemberFacts>>,
    Vec<Vec<SourceObjectOperationFacts>>,
);

/// FR-569 "Source-object identity rows": one row for each emitted source
/// object node, joined to its checked declaration, effective body bindings,
/// normalized supertypes and populations.
#[ix_trace_rs::string_edge]
fn source_object_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<SourceObjectRows, EmitRefusal> {
    use filament_contract_model::{SelectedSourceObjectMember, SelectedSourcePopulation};

    let semantic = graph.semantic_graph();
    // The package records, indexed once: each object type by key and each
    // field by its owner, so a row's lookups do not rescan every record.
    let mut object_records = std::collections::BTreeMap::new();
    let mut fields_by_owner: std::collections::BTreeMap<_, Vec<_>> =
        std::collections::BTreeMap::new();
    for record in graph
        .source_packages()
        .iter()
        .flat_map(|package| &package.records)
    {
        match record {
            fsl_semantics::model::domain_package::DomainPackageRecord::ObjectType(object) => {
                object_records.insert(&object.key, object);
            }
            fsl_semantics::model::domain_package::DomainPackageRecord::FieldMember(field) => {
                fields_by_owner.entry(&field.owner).or_default().push(field);
            }
            _ => {}
        }
    }
    let mut rows = Vec::new();
    for node in semantic.nodes() {
        if node.node_tag() != NodeTag::Model || node.semantic_form() != "object_type" {
            continue;
        }
        let Some(Owner::Source(owner)) = node.owner() else {
            continue;
        };
        let Some(declaration) = graph.resolve_declaration(node.key()) else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(&node.key()) else {
            continue;
        };
        let Some(source_identity) = node.declaration().and_then(|name| name.last()) else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some(identity_fields) = graph.source_object_identity_fields().get(declaration) else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let object = *object_records
            .get(declaration)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let object_type = graph
            .scope()
            .types()
            .object_types()
            .find(|object_type| graph.object_type_key(object_type.key()) == Some(declaration))
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let attributes = graph
            .scope()
            .types()
            .attributes(object_type.key())
            .ok_or(EmitRefusal::SourceMapInvariant)?
            .iter()
            .collect::<Vec<_>>();
        let source_members = node
            .source_object_member_nodes()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        if source_members.len() != attributes.len() {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        // The effective view's owners, inherited types first in `extends`
        // order and the type itself last: a field's place in the view is its
        // owner's rank, then its declared position (FR-569 "Source-object
        // identity rows").
        let owner_chain = fsl_semantics::check::source_object_owner_chain(
            |key| {
                object_records
                    .get(key)
                    .map(|found| found.supertypes.as_slice())
            },
            &object.key,
        );
        let mut placed: Vec<(
            (usize, usize),
            SelectedSourceObjectMember,
            SourceObjectMemberFacts,
        )> = Vec::with_capacity(source_members.len());
        let mut bound: Vec<&str> = Vec::with_capacity(source_members.len());
        for (name, target, optional) in source_members {
            // The body's binding names are exactly the view's field names,
            // each once.
            if bound.contains(&name) {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            bound.push(name);
            // The body binds the view order; the scope lists an object's own
            // fields before its supertypes', so each binding finds its
            // attribute by name.
            let attribute = attributes
                .iter()
                .find(|attribute| attribute.field().name() == name)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let field = attribute.field();
            if optional != (field.presence() == filament_exact::Presence::Optional) {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            let field_owner = graph
                .object_type_key(attribute.owner())
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let declared = fields_by_owner
                .get(field_owner)
                .and_then(|fields| {
                    fields
                        .iter()
                        .find(|record| record.key.node.rsplit('/').next() == Some(name))
                })
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let rank = owner_chain
                .iter()
                .position(|owner| **owner == declared.owner)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            placed.push((
                (rank, declared.position),
                SelectedSourceObjectMember::data(
                    name,
                    emitted
                        .get(&target)
                        .cloned()
                        .ok_or(EmitRefusal::SourceMapInvariant)?,
                    optional,
                ),
                SourceObjectMemberFacts {
                    original_member_identity: declared.key.node.as_str().into(),
                    admitted_name: name.into(),
                    presence: field.presence(),
                    value_type: Some(field.value_type().clone()),
                },
            ));
        }
        // FR-569-AC-17: a field typed `Clock`, alone or in a collection, has
        // no type node; its entry renders the type as FSpec FR-789 does.
        for (rank, record) in owner_chain.iter().enumerate().flat_map(|(rank, owner)| {
            fields_by_owner
                .get(*owner)
                .into_iter()
                .flatten()
                .map(move |record| (rank, *record))
        }) {
            if !matches!(
                record.value_type,
                fsl_semantics::model::domain_package::ValueTypeRef::Clock
            ) {
                continue;
            }
            let name = record
                .key
                .node
                .rsplit('/')
                .next()
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let optional = record.presence == filament_exact::Presence::Optional;
            let collections = collection_layers(&record.multiplicity);
            let rendering = fsl_semantics::check::clock_field_member_type(record);
            let mut member = SelectedSourceObjectMember::clock(name, rendering);
            member.collections = collections;
            member.optional = optional;
            placed.push((
                (rank, record.position),
                member,
                SourceObjectMemberFacts {
                    original_member_identity: record.key.node.as_str().into(),
                    admitted_name: name.into(),
                    presence: record.presence,
                    value_type: None,
                },
            ));
        }
        // The data entries keep their order within the view.
        let data_order = |placed: &[(
            (usize, usize),
            SelectedSourceObjectMember,
            SourceObjectMemberFacts,
        )]| {
            placed
                .iter()
                .filter(|(_, member, _)| member.type_node.is_some())
                .map(|(_, member, _)| member.name.clone())
                .collect::<Vec<_>>()
        };
        let before = data_order(&placed);
        placed.sort_by_key(|(place, ..)| *place);
        if data_order(&placed) != before {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        let (members, member_facts): (Vec<_>, Vec<_>) = placed
            .into_iter()
            .map(|(_, member, facts)| (member, facts))
            .unzip();
        let supertypes = object
            .supertypes
            .iter()
            .map(|supertype| {
                let node = source_node_for_declaration(graph, supertype)
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                emitted
                    .get(&node.key())
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        let populations = graph
            .source_packages()
            .iter()
            .flat_map(|package| &package.records)
            .filter_map(|record| match record {
                fsl_semantics::model::domain_package::DomainPackageRecord::Population(
                    population,
                ) if population.member_types.contains(&object.key) => {
                    source_identity_segment(&population.key.package, &population.key.node).map(
                        |name| SelectedSourcePopulation {
                            name: name.into(),
                            symmetric: population.symmetric,
                        },
                    )
                }
                _ => None,
            })
            .collect();
        let mut operations = Vec::new();
        let mut row_operations = Vec::new();
        for record in graph
            .source_packages()
            .iter()
            .flat_map(|package| &package.records)
        {
            let fsl_semantics::model::domain_package::DomainPackageRecord::OperationMember(
                operation,
            ) = record
            else {
                continue;
            };
            if operation.owner != object.key {
                continue;
            }
            let name = operation
                .key
                .node
                .strip_prefix(&format!("{}/", operation.owner.node))
                .filter(|name| !name.is_empty() && !name.contains('/'))
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let operation_name = name;
            let identity: Box<str> = format!("{}::{name}", source_identity.as_str()).into();
            let query = operation.result.is_some() && operation.effect.is_empty();
            let parameter_prefix = format!("{}/", operation.key.node);
            let clock_parameters = operation
                .parameters
                .iter()
                .filter(|parameter| {
                    parameter.value_type
                        == fsl_semantics::model::domain_package::ValueTypeRef::Clock
                })
                .map(|parameter| {
                    parameter
                        .key
                        .node
                        .strip_prefix(&parameter_prefix)
                        .filter(|name| !name.is_empty() && !name.contains('/'))
                        .map(Box::<str>::from)
                        .ok_or(EmitRefusal::SourceMapInvariant)
                })
                .collect::<Result<Vec<_>, _>>()?;
            // FSpec FR-610 "Identity rows": a data entry for a parameter whose
            // type has a node, a clock entry (the type's rendering) for one
            // whose type has none.
            let parameters = operation
                .parameters
                .iter()
                .map(|parameter| {
                    let name = parameter
                        .key
                        .node
                        .strip_prefix(&parameter_prefix)
                        .filter(|name| !name.is_empty() && !name.contains('/'))
                        .ok_or(EmitRefusal::SourceMapInvariant)?;
                    let node = graph
                        .source_parameter_node(&node.key(), operation_name, name)
                        .and_then(|key| emitted.get(key))
                        .or_else(|| {
                            parameter
                                .value_type
                                .as_package()
                                .and_then(|key| {
                                    fsl_semantics::model::key::object_type_node_key(key).ok()
                                })
                                .and_then(|key| emitted.get(&key))
                        });
                    Ok(match node {
                        Some(node) => SelectedSourceObjectMember::data(
                            name,
                            node.clone(),
                            parameter.presence == filament_exact::Presence::Optional,
                        ),
                        None => {
                            let collections = collection_layers(&parameter.multiplicity);
                            let element = parameter.value_type.to_string();
                            let rendering = match collections.first() {
                                Some(layer) => {
                                    let wrapper =
                                        crate::source_model_read::collection_wrapper(&layer.kind)
                                            .ok_or(EmitRefusal::SourceMapInvariant)?;
                                    // The wrapper encloses the element's spelling, and the
                                    // `resolved:` marker leads the whole rendering.
                                    match element.strip_prefix("resolved:") {
                                        Some(element) => {
                                            format!("resolved:{wrapper}<{element}>")
                                        }
                                        None => format!("{wrapper}<{element}>"),
                                    }
                                }
                                None => element,
                            };
                            let mut member = SelectedSourceObjectMember::clock(name, rendering);
                            member.collections = collections;
                            member
                        }
                    })
                })
                .collect::<Result<Vec<_>, EmitRefusal>>()?;
            operations.push(SourceObjectOperationFacts {
                identity: identity.clone(),
                query,
            });
            row_operations.push(filament_contract_model::SelectedSourceObjectOperation {
                identity,
                query,
                clock_parameters,
                parameters,
            });
        }
        rows.push((
            filament_contract_model::SelectedSourceObjectRow {
                structural_node: structural_node.clone(),
                source_authority: owner_spelling(graph, owner.authority(), owner.identity())
                    .0
                    .into(),
                source_identity: source_identity.as_str().into(),
                is_abstract: object.abstract_type,
                supertypes,
                identity_fields: identity_fields
                    .iter()
                    .map(|field| field.as_str().into())
                    .collect(),
                members,
                populations,
                operations: row_operations,
            },
            member_facts,
            operations,
        ));
    }
    rows.sort_by(|left, right| left.0.structural_node.cmp(&right.0.structural_node));
    let mut selected = Vec::with_capacity(rows.len());
    let mut member_facts = Vec::with_capacity(rows.len());
    let mut operations = Vec::with_capacity(rows.len());
    for (row, members, own_operations) in rows {
        selected.push(row);
        member_facts.push(members);
        operations.push(own_operations);
    }
    Ok((selected, member_facts, operations))
}

/// FR-390 source-operation identity rows, for checked anchors whose declared
/// operation belongs to a source object type.
#[implements("FR-390-AC-70")]
fn source_operation_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::SelectedSourceOperationRow>, EmitRefusal> {
    let mut rows = Vec::new();
    for operation in declared_source_operations(graph) {
        let structural_node = emitted
            .get(&operation.anchor)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let owner = operation
            .owner(graph)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        rows.push(filament_contract_model::SelectedSourceOperationRow {
            source_authority: owner_spelling(graph, owner.authority(), owner.identity())
                .0
                .into(),
            source_identity: format!("{}::{}", operation.type_name, operation.operation_name)
                .into(),
            anchor_id: structural_node.clone(),
            structural_node,
        });
    }
    rows.sort_by(|left, right| left.anchor_id.cmp(&right.anchor_id));
    Ok(rows)
}

/// FR-092 "Source tuple identity rows": one row per emitted source-owned
/// tuple, joined to its final structural id. Positions come from the checked
/// declaration (type) and the lowered tuple node (type node), joined by
/// ordinal.
fn source_tuple_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::SelectedSourceTupleRow>, EmitRefusal> {
    source_tuple_rows_over(graph, emitted, emission_composites(graph))
}

/// [`source_tuple_rows`] over the declarations `declarations`. An emitted
/// source tuple node that no declaration of `declarations` joins to, a
/// declared tuple whose node is absent or is a source composite without an
/// owner or declaration, and a position list or type node that cannot be
/// joined are writer faults; a tuple node that was not emitted has no row.
fn source_tuple_rows_over<'d>(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declarations: impl Iterator<Item = &'d filament_semantic_value::declaration::CompositeDeclaration>,
) -> Result<Vec<filament_contract_model::SelectedSourceTupleRow>, EmitRefusal> {
    use filament_semantic_value::declaration::CompositeShape;

    let semantic = graph.semantic_graph();
    let mut rows = Vec::new();
    for declaration in declarations {
        let CompositeShape::Tuple(declared) = declaration.shape() else {
            continue;
        };
        let Some(node_key) = semantic.composite_node(&declaration.key()) else {
            continue;
        };
        let node = semantic
            .node(node_key.clone())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        if node.node_tag() != NodeTag::CompositeType {
            continue;
        }
        let (Some(Owner::Source(owner)), Some(qualified)) = (node.owner(), node.declaration())
        else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(node_key) else {
            continue;
        };
        let nodes = node
            .tuple_position_nodes()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let positions = tuple_position_rows(
            declared,
            nodes,
            emitted,
            graph.source_clock_members(&declaration.key()),
        )?;
        rows.push((
            node_key.clone(),
            filament_contract_model::SelectedSourceTupleRow {
                structural_node: structural_node.clone(),
                source_authority: owner_spelling(graph, owner.authority(), owner.identity())
                    .0
                    .into(),
                source_identity: owner_spelling(graph, owner.authority(), owner.identity())
                    .1
                    .into(),
                qualified_declaration: qualified
                    .iter()
                    .map(|segment| segment.as_str().into())
                    .collect(),
                type_handle: declaration.key(),
                positions,
            },
        ));
    }
    let rowed: std::collections::BTreeSet<&NodeKey> = rows.iter().map(|(key, _)| key).collect();
    let unmatched = semantic.nodes().any(|node| {
        node.node_tag() == NodeTag::CompositeType
            && matches!(node.owner(), Some(Owner::Source(_)))
            && node
                .tuple_position_nodes()
                .is_some_and(|nodes| !nodes.is_empty())
            && emitted.contains_key(&node.key())
            && !rowed.contains(&node.key())
    });
    if unmatched {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    rows.sort_by(|(left, _), (right, _)| left.cmp(right));
    Ok(rows.into_iter().map(|(_, row)| row).collect())
}

/// The position entries of one tuple row, joining the declared position
/// types to the tuple node's references by ordinal. A reference list that
/// disagrees with the declaration in count, or names a type node that was not
/// emitted, is a writer fault.
fn tuple_position_rows(
    declared: &[filament_exact::ValueType],
    nodes: Vec<NodeKey>,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    clock: Option<&fsl_semantics::check::SourceClockMembers>,
) -> Result<Vec<filament_contract_model::SelectedTuplePositionRow>, EmitRefusal> {
    if nodes.len() != declared.len() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    let mut data = declared.iter().zip(nodes);
    let mut data_position = |ordinal: u64| {
        let (value_type, key) = data.next().ok_or(EmitRefusal::SourceMapInvariant)?;
        Ok::<_, EmitRefusal>(filament_contract_model::SelectedTuplePositionRow {
            ordinal,
            type_node: Some(
                emitted
                    .get(&key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?,
            ),
            value_type: Some(value_type.clone()),
            member_type: None,
            collections: Vec::new(),
        })
    };
    // FSpec FR-367 "Member entries": a clock position has no node, and the
    // ordinals count the authored positions, clocks included.
    let authored: Vec<Option<&fsl_semantics::check::SourceClockEntry>> = match clock {
        Some(fsl_semantics::check::SourceClockMembers::Tuple(positions)) => {
            positions.iter().map(Option::as_ref).collect()
        }
        _ => vec![None; declared.len()],
    };
    let mut rows = Vec::with_capacity(authored.len());
    for (ordinal, entry) in (0_u64..).zip(authored) {
        rows.push(match entry {
            Some(entry) => filament_contract_model::SelectedTuplePositionRow {
                ordinal,
                type_node: None,
                value_type: None,
                member_type: Some(entry.member_type.as_str().into()),
                collections: clock_layers(entry),
            },
            None => data_position(ordinal)?,
        });
    }
    if data.next().is_some() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    Ok(rows)
}

/// FR-092 "Model enum shape rows": one row per emitted model-owned enum
/// declaration, holding the checker's `EnumShape` and each case's variant,
/// joined to the final declaration and case node ids, cases in the shape's
/// canonical order. A declaration whose case set differs from its shape, a
/// case whose variant is not at its rank, or a case node that was not emitted
/// is a writer fault.
fn model_enum_shape_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<SelectedModelEnumShapeRow>, EmitRefusal> {
    let semantic = graph.semantic_graph();
    let mut rows = Vec::new();
    for (key, declaration) in semantic.selected_model_enum_declarations() {
        let Some(structural_node) = emitted.get(key) else {
            return Err(EmitRefusal::SourceMapInvariant);
        };
        let variants: Vec<filament_exact::VariantId> =
            declaration.shape.variants().cloned().collect();
        let mut members: Vec<_> = semantic
            .selected_model_enum_members()
            .filter(|(_, member)| &member.declaration_key == key)
            .collect();
        if members.len() != variants.len() {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        members.sort_by_key(|(_, member)| {
            variants
                .iter()
                .position(|variant| variant == &member.variant)
                .unwrap_or(usize::MAX)
        });
        let cases = members
            .into_iter()
            .zip(&variants)
            .map(|((member_key, member), variant)| {
                if &member.variant != variant {
                    return Err(EmitRefusal::SourceMapInvariant);
                }
                Ok(SelectedModelEnumShapeCaseRow {
                    case: member.case.clone(),
                    structural_node: emitted
                        .get(member_key)
                        .cloned()
                        .ok_or(EmitRefusal::SourceMapInvariant)?,
                    member_key: member_key.clone(),
                    member_original_identity: member.member_original_identity.clone(),
                    variant: variant.clone(),
                })
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        rows.push(SelectedModelEnumShapeRow {
            structural_node: structural_node.clone(),
            node_key: key.clone(),
            selected_document: declaration.selected_document.clone(),
            original_identity: declaration.original_identity.clone(),
            shape: declaration.shape.clone(),
            cases,
        });
    }
    Ok(rows)
}

/// FR-092 "Source collection rows": one row per emitted collection type node,
/// pairing it with the checker's collection type and the emitted element
/// node. A collection whose node is not emitted has no row.
fn source_collection_rows(
    graph: &CheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<SelectedSourceCollectionRow>, EmitRefusal> {
    let semantic = graph.semantic_graph();
    semantic
        .source_collections()
        .filter_map(|(key, collection)| Some((collection, emitted.get(key)?)))
        .map(|(collection, structural_node)| {
            // A collection node's body is one bare reference, its element; a
            // map's is its `key` then `value` bindings.
            let base =
                semantic
                    .node(collection.base.clone())
                    .and_then(|node| match collection.key {
                        None => node.tuple_position_nodes(),
                        Some(_) => node.map_operand_nodes(),
                    });
            collection_row(structural_node, collection, base, emitted)
        })
        .collect()
}

/// One collection row joined to `emitted`. A value type that is neither a
/// collection nor a map, a key node on a collection or none on a map, a base
/// node that does not reference exactly the element (a map's: the key, then
/// the value), and a node that was not emitted are writer faults.
fn collection_row(
    structural_node: &CheckedNodeId,
    collection: &fsl_semantics::check::SourceCollection,
    base_references: Option<Vec<NodeKey>>,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<SelectedSourceCollectionRow, EmitRefusal> {
    let expected: Vec<NodeKey> = match (&collection.value_type, &collection.key) {
        (filament_exact::ValueType::Collection(_), None) => vec![collection.element.clone()],
        (filament_exact::ValueType::Map(_), Some(key)) => {
            vec![key.clone(), collection.element.clone()]
        }
        _ => return Err(EmitRefusal::SourceMapInvariant),
    };
    if base_references.as_deref() != Some(expected.as_slice()) {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    let node = |key: &NodeKey| {
        emitted
            .get(key)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)
    };
    Ok(SelectedSourceCollectionRow {
        structural_node: structural_node.clone(),
        base_node: node(&collection.base)?,
        element_node: node(&collection.element)?,
        key_node: collection.key.as_ref().map(node).transpose()?,
        value_type: collection.value_type.clone(),
    })
}

/// The collection layers of a clock entry the checker retained, in the
/// contract model's row type.
fn clock_layers(
    entry: &fsl_semantics::check::SourceClockEntry,
) -> Vec<filament_contract_model::SelectedClockCollectionLayer> {
    entry
        .collections
        .iter()
        .map(
            |(kind, minimum, maximum)| filament_contract_model::SelectedClockCollectionLayer {
                kind: kind.as_str().into(),
                minimum: minimum.as_str().into(),
                maximum: maximum.as_str().into(),
            },
        )
        .collect()
}

/// The presence a clock entry declares.
fn clock_presence(entry: &fsl_semantics::check::SourceClockEntry) -> filament_exact::Presence {
    if entry.optional {
        filament_exact::Presence::Optional
    } else {
        filament_exact::Presence::Required
    }
}

/// The member entries of one record row, joining the declared fields to the
/// record node's bindings position by position and keeping both the declared
/// name and the node's binding name. A binding list that disagrees with the
/// declaration in member count, or that permutes the declared names, or names a type node that was not emitted, is
/// a writer fault.
fn record_member_rows(
    declared: &[filament_semantic_value::declaration::FieldDeclaration],
    bindings: Vec<(&str, NodeKey)>,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    clock: Option<&fsl_semantics::check::SourceClockMembers>,
) -> Result<Vec<SelectedSourceRecordMemberRow>, EmitRefusal> {
    if bindings.len() != declared.len() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    // A rename to a name outside the declared set is legal; the same names in
    // another order are not, since position would then pair a declared field
    // with another field's binding.
    let mut declared_names: Vec<&str> = declared.iter().map(|field| field.name()).collect();
    let mut binding_names: Vec<&str> = bindings.iter().map(|(name, _)| *name).collect();
    let in_declared_order = declared_names.iter().eq(binding_names.iter());
    declared_names.sort_unstable();
    binding_names.sort_unstable();
    if declared_names == binding_names && !in_declared_order {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    let mut data = declared.iter().zip(bindings);
    let data_row = |field: &filament_semantic_value::declaration::FieldDeclaration,
                    name: &str,
                    type_key: NodeKey|
     -> Result<SelectedSourceRecordMemberRow, EmitRefusal> {
        Ok(SelectedSourceRecordMemberRow {
            original_member_identity: field.name().into(),
            admitted_name: name.into(),
            presence: field.presence(),
            type_node: Some(
                emitted
                    .get(&type_key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?,
            ),
            value_type: Some(field.value_type().clone()),
            member_type: None,
            collections: Vec::new(),
        })
    };
    let Some(fsl_semantics::check::SourceClockMembers::Record(authored)) = clock else {
        return data
            .map(|(field, (name, type_key))| data_row(field, name, type_key))
            .collect();
    };
    // The authored order interleaves the clock entries, which have no node,
    // with the data members, which are the node's bindings in order.
    let mut rows = Vec::with_capacity(authored.len());
    for (name, entry) in authored {
        match entry {
            Some(entry) => rows.push(SelectedSourceRecordMemberRow {
                original_member_identity: name.as_str().into(),
                admitted_name: name.as_str().into(),
                presence: clock_presence(entry),
                type_node: None,
                value_type: None,
                member_type: Some(entry.member_type.as_str().into()),
                collections: clock_layers(entry),
            }),
            None => {
                let (field, (binding, type_key)) =
                    data.next().ok_or(EmitRefusal::SourceMapInvariant)?;
                rows.push(data_row(field, binding, type_key)?);
            }
        }
    }
    if data.next().is_some() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    Ok(rows)
}

/// The member entries of one union row: the sealed members, the payload node
/// ids and the payload types, joined position by position. A payload list
/// that disagrees with the declaration in member count, member name or
/// payload count, or names a node that was not emitted, is a writer fault.
fn union_member_rows(
    declared: &[filament_semantic_value::declaration::UnionMemberDeclaration],
    sealed: &[&filament_exact::UnionMember],
    payloads: Vec<(&str, Vec<NodeKey>)>,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    clock: Option<&fsl_semantics::check::SourceClockMembers>,
) -> Result<Vec<filament_contract_model::SelectedUnionMemberRow>, EmitRefusal> {
    if payloads.len() != declared.len() {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    declared
        .iter()
        .zip(sealed)
        .zip(payloads)
        .map(|((declared, sealed), (name, payload))| {
            if name != sealed.identifier() || payload.len() != declared.positions().len() {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            let payload_nodes = payload
                .iter()
                .map(|key| {
                    emitted
                        .get(key)
                        .cloned()
                        .ok_or(EmitRefusal::SourceMapInvariant)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let mut row = filament_contract_model::SelectedUnionMemberRow::new(
                (*sealed).clone(),
                payload_nodes,
                declared.positions().to_vec(),
            );
            // FSpec FR-367 "Member entries": a clock payload position has no
            // node; its entry is keyed by its ordinal in the declared payload.
            if let Some(fsl_semantics::check::SourceClockMembers::Union(cases)) = clock {
                let authored = cases
                    .iter()
                    .find(|(case, _)| case.as_str() == name)
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
                for (ordinal, entry) in (0_u64..).zip(&authored.1) {
                    if let Some(entry) = entry {
                        row.clock_payload.push(
                            filament_contract_model::SelectedUnionClockPayloadRow {
                                ordinal,
                                presence: clock_presence(entry),
                                member_type: entry.member_type.as_str().into(),
                                collections: clock_layers(entry),
                            },
                        );
                    }
                }
            }
            Ok(row)
        })
        .collect()
}

/// The temporal profile `clock`'s alternative configures.
fn clock_profile(
    clock: &filament_contract_model::ClockConfiguration,
) -> fsl_semantics::check::TemporalProfile {
    use filament_contract_model::ClockConfiguration;
    use fsl_semantics::check::TemporalProfile;

    match clock {
        ClockConfiguration::EventPosition { .. } => TemporalProfile::EventPositionFalseExtension,
        ClockConfiguration::FixedSample { .. } => TemporalProfile::FixedSampleFalseExtension,
        ClockConfiguration::TimestampedEvent { .. } => {
            TemporalProfile::TimestampedEventFiniteWindow
        }
        ClockConfiguration::Timed { .. } => TemporalProfile::Timed,
    }
}

/// The definition a lock's `profile_selections` row names for `profile`.
fn profile_definition(
    profile: fsl_semantics::check::TemporalProfile,
) -> filament_contract_model::CheckedArtifactRef {
    filament_contract_model::CheckedArtifactRef {
        authority: "agent-ix".into(),
        identity: profile.identity().into(),
    }
}

/// Refuses a selection whose clock alternative is not the declaration's
/// profile's, or whose selected definition identity is not the one the
/// declaration's `temporal_profile` law names.
fn check_selected_definition(
    source_ref: &RawSourceRef,
    span: fsl_foundation::Span,
    profile: fsl_semantics::check::TemporalProfile,
    selection: &TemporalClockSelection,
) -> Result<(), EmitRefusal> {
    if clock_profile(&selection.clock) != profile {
        return Err(EmitRefusal::TemporalClockProfileMismatch {
            source_ref: source_ref.clone(),
            span,
            profile: profile.identity(),
        });
    }
    if selection.definition != profile_definition(profile) {
        return Err(EmitRefusal::InvalidTemporalClockValue {
            source_ref: source_ref.clone(),
            span,
            field: "definition",
        });
    }
    Ok(())
}

/// The text of the clock argument of the body wrapper of the hyper clause whose
/// `hyperproperty` node is `hyper` (FR-488 "Clause names and clock bindings").
pub fn hyper_clock_name<'g>(graph: &'g CheckedGraph, hyper: &NodeKey) -> Option<&'g str> {
    let wrapper = hyper_wrapper(graph, hyper).ok()?;
    match graph.semantic_graph().node(wrapper)?.body() {
        BodyTerm::Application(application) => match application.arguments.get(1)? {
            MemberTerm::Leaf(LeafTerm::Literal {
                value: LiteralValue::Text(name),
                ..
            }) => Some(name.as_str()),
            _ => None,
        },
        _ => None,
    }
}

/// The wrapper node a hyper clause's `body` member references.
pub fn hyper_wrapper(graph: &CheckedGraph, hyper: &NodeKey) -> Result<NodeKey, EmitRefusal> {
    let hyper_node = graph
        .semantic_graph()
        .node(hyper.clone())
        .ok_or(EmitRefusal::SourceMapInvariant)?;
    let BodyTerm::Aggregate(aggregate) = hyper_node.body() else {
        return Err(EmitRefusal::SourceMapInvariant);
    };
    aggregate
        .members
        .iter()
        .find_map(|member| {
            let MemberTerm::Binding(binding) = member else {
                return None;
            };
            if !is_body_binding(&binding.name) {
                return None;
            }
            let BindingValue::Leaf(LeafTerm::Reference { target }) = &binding.value else {
                return None;
            };
            target.admitted().cloned()
        })
        .ok_or(EmitRefusal::SourceMapInvariant)
}

fn canonical_clock_integer(value: &str) -> Option<i64> {
    let parsed = value.parse::<i64>().ok()?;
    (parsed.to_string() == value).then_some(parsed)
}

fn canonical_clock_number(
    number: &filament_contract_model::ClockExactNumber,
    positive: bool,
) -> bool {
    use filament_contract_model::ClockExactNumber;

    match number {
        ClockExactNumber::Integer { decimal } => {
            canonical_clock_integer(decimal).is_some_and(|value| !positive || value > 0)
        }
        ClockExactNumber::Rational {
            numerator,
            denominator,
        } => {
            let Some(numerator) = canonical_clock_integer(numerator) else {
                return false;
            };
            let Some(denominator) = canonical_clock_integer(denominator) else {
                return false;
            };
            if denominator <= 0 || (positive && numerator <= 0) {
                return false;
            }
            let mut left = numerator.unsigned_abs();
            let mut right = denominator as u64;
            while right != 0 {
                (left, right) = (right, left % right);
            }
            left == 1
        }
    }
}

fn temporal_clock_invalid_field(
    clock_name: &str,
    clock: &filament_contract_model::ClockConfiguration,
) -> Option<&'static str> {
    if !filament_semantic_value::selection::valid_selection_identity(clock_name) {
        return Some("clock_name");
    }
    clock_configuration_invalid_field(clock)
}

/// The first member of `clock` that is empty, oversized, noncanonical or
/// outside its declared range (a non-positive `period`, a non-reduced
/// rational); `None` for a well-formed configuration.
pub fn clock_configuration_invalid_field(
    clock: &filament_contract_model::ClockConfiguration,
) -> Option<&'static str> {
    use filament_contract_model::ClockConfiguration;

    let valid_name =
        |value: &str| filament_semantic_value::selection::valid_selection_identity(value);
    match clock {
        ClockConfiguration::EventPosition { sequence_authority } => {
            (!valid_name(sequence_authority)).then_some("sequence_authority")
        }
        ClockConfiguration::FixedSample {
            epoch,
            period,
            unit,
        } => {
            if !canonical_clock_number(epoch, false) {
                Some("epoch")
            } else if !canonical_clock_number(period, true) {
                Some("period")
            } else if !valid_name(unit) {
                Some("unit")
            } else {
                None
            }
        }
        ClockConfiguration::TimestampedEvent { timestamp_unit } => {
            (!valid_name(timestamp_unit)).then_some("timestamp_unit")
        }
        ClockConfiguration::Timed { unit } => (!valid_name(unit)).then_some("unit"),
    }
}

/// Write the nominal dimension or unit node `nominal` a timed construct
/// names, unless the graph already holds it: a source node located at its
/// declaration, a model-owned node with an empty body, no declaration and a
/// `generated` occurrence at `generated` (FR-322 "Model-owned members").
/// `known_nominals` holds positive results only within one append-only phase.
#[implements("FSpec-FR-322-AC-1", "FSpec-FR-322-AC-105")]
fn write_time_nominal(
    ids: &StructuralIds,
    graph: &CheckedGraph,
    nominal: &fsl_semantics::check::TimeNominalNode,
    generated: &SourceRegion,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    known_nominals: &mut BTreeSet<CheckedNodeId>,
) -> Result<(), EmitRefusal> {
    let id = node_id(ids, &nominal.key);
    if known_nominals.contains(&id) {
        return Ok(());
    }
    if nodes.iter().any(|node| node.node_id == id) {
        known_nominals.insert(id);
        return Ok(());
    }
    let declaration = nominal.declaration().map(|segments| CheckedDeclaration {
        qualified_name: segments
            .iter()
            .map(|segment| segment.as_str().into())
            .collect(),
    });
    let (owner, source_owned) = match &nominal.origin {
        TimeNominalOrigin::Source { owner, .. } => (
            CheckedNodeOwner::Source {
                authority: owner.authority.as_str().into(),
                identity: owner.identity.as_str().into(),
            },
            true,
        ),
        TimeNominalOrigin::Model(subject) => (
            CheckedNodeOwner::Model {
                identity: subject.identity.as_str().into(),
                node: subject.node.as_str().into(),
            },
            false,
        ),
    };
    let body = if source_owned {
        match (nominal.form, nominal.nominal_payload()) {
            (TimeNominalForm::Dimension, Some(payload @ NominalPayload::Dimension(_)))
            | (TimeNominalForm::Unit, Some(payload @ NominalPayload::Unit(_))) => {
                nominal_term(ids, &nominal.key, payload, &BTreeSet::new())?
            }
            _ => {
                return Err(EmitRefusal::TimedModelWriterInvariant(
                    "a source-owned timed nominal must carry its typed body",
                ));
            }
        }
    } else {
        CheckedTerm::Aggregate {
            members: Vec::new(),
            temporal_profile: None,
        }
    };
    let semantic_type = if nominal.form == TimeNominalForm::Unit {
        nominal
            .dependencies
            .first()
            .map(|key| node_id(ids, key))
            .ok_or(EmitRefusal::TimedModelWriterInvariant(
                "a unit node must name its dimension",
            ))?
    } else {
        id.clone()
    };
    // A model-owned node carries no declaration, so it is
    // `generated` (like a `model_root`); every node has at
    // least one occurrence.
    let occurrence = CheckedOccurrence {
        role: if source_owned {
            CheckedOccurrenceRole::Declaration
        } else {
            CheckedOccurrenceRole::Generated
        },
        ordinal: 0,
    };
    // FR-322: a source nominal's occurrence is located at its
    // own declaration; a model-owned node has no source form,
    // so its `generated` occurrence takes `generated`, the
    // region of the construct that names it.
    let region = match nominal.name_span() {
        Some(span) => {
            let declaring = match &nominal.origin {
                TimeNominalOrigin::Source { owner, .. } => {
                    RawSourceRef::new(owner.authority.as_str(), owner.identity.as_str())
                        .map_err(|_| EmitRefusal::SourceMapInvariant)?
                }
                TimeNominalOrigin::Model(_) => graph.source().clone(),
            };
            SourceRegion::new(declaring, span.start as u64, span.end as u64).map_err(encoding)?
        }
        None => generated.clone(),
    };
    source_map.push(CheckedSourceMapEntry {
        temporal_intervals: None,
        node_id: id.clone(),
        role: occurrence.role.clone(),
        ordinal: occurrence.ordinal,
        regions: vec![CheckedSourceRegion {
            source: source_artifact(region.source()),
            start: region.start(),
            end: region.end(),
        }],
    });
    nodes.push(CheckedSemanticNodeV2 {
        owner_model: None,
        check_mode: None,
        node_id: id.clone(),
        schema_version: GRAPH_V2.into(),
        node_tag: CheckedNodeTag::ScalarType.as_wire().into(),
        semantic_form: nominal.form.as_str().into(),
        semantic_type,
        dependencies: nominal
            .dependencies
            .iter()
            .map(|key| node_id(ids, key))
            .collect(),
        occurrences: vec![occurrence],
        recursion_group: None,
        declaration,
        owner: Some(owner),
        body,
    });
    known_nominals.insert(id);
    Ok(())
}

fn validate_temporal_clock(
    source_ref: &RawSourceRef,
    span: fsl_foundation::Span,
    clock_name: &str,
    clock: &filament_contract_model::ClockConfiguration,
) -> Result<(), EmitRefusal> {
    if let Some(field) = temporal_clock_invalid_field(clock_name, clock) {
        return Err(EmitRefusal::InvalidTemporalClockValue {
            source_ref: source_ref.clone(),
            span,
            field,
        });
    }
    Ok(())
}

/// Whether `node` is claim-bearing (FSpec FR-322 "Claim declaration names"):
/// a `state`/`state_clause`, `relation`/`refinement`,
/// `correspondence`/`component_composition` or `claim` node.
#[ix_trace_rs::string_edge]
fn claim_bearing(node: &CheckedSemanticNodeV2) -> bool {
    let (tag, form) = (node.node_tag.as_ref(), node.semantic_form.as_ref());
    (tag == CheckedNodeTag::State.as_wire() && form == "state_clause")
        || (tag == CheckedNodeTag::Relation.as_wire() && form == "refinement")
        || (tag == CheckedNodeTag::Correspondence.as_wire() && form == "component_composition")
        || tag == CheckedNodeTag::Claim.as_wire()
}

/// FSpec FR-322 "Claim declaration names": one `claim_names` row for each
/// `declaration` or `claim` occurrence through which a source declaration
/// introduces a `state`/`state_clause`, `relation`/`refinement` or `claim`
/// node, with the declared name, its package-local path and the whole
/// declaration's region, sorted by node then occurrence. The rows are
/// written from the checked unit's declarations, never derived from a
/// region, a node path or the clause body.
#[ix_trace_rs::string_edge]
fn claim_name_rows(
    graph: &CheckedGraph,
    ids: &StructuralIds,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
) -> Result<Vec<filament_contract_model::ClaimNameRow>, EmitRefusal> {
    // Each claim-bearing declaration: its own occurrence, name and span.
    let mut sites: Vec<(OccurrenceKey, &str, fsl_foundation::Span)> = Vec::new();
    for clause in graph.state_clauses() {
        sites.push((
            OccurrenceKey::new(clause.identity(), clause.claim().clone()),
            clause.name(),
            clause.declaration_span(),
        ));
    }
    for refinement in graph.refinements() {
        let occurrence = refinement
            .requirement_occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        sites.push((
            occurrence.clone(),
            refinement.name(),
            refinement.declaration_span(),
        ));
    }
    for claim in graph.state_graph_claims() {
        let occurrence = claim.occurrence().ok_or(EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), claim.name(), claim.span()));
    }
    for claim in graph.probabilistic_model().claims() {
        let occurrence = claim.occurrence().ok_or(EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), claim.name.as_str(), claim.span));
    }
    for claim in graph.task_sets().claims() {
        // A claim whose task set did not convert has no node.
        if let Some(occurrence) = claim.occurrence() {
            sites.push((occurrence, claim.name.as_str(), claim.span));
        }
    }
    for relation in graph.step_relations() {
        if let Some(occurrence) = relation.occurrence() {
            sites.push((occurrence.clone(), relation.name(), relation.span()));
        }
    }
    // FSpec FR-322 "Rows of one declaration": a hyper clause's name is on its
    // `hyperproperty` node; its body wrapper has no name row.
    for hyper in graph.hyper_clauses() {
        let occurrence = hyper
            .assembled_occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), hyper.name(), hyper.span()));
    }
    // A finite-trace hyper clause is likewise one `hyperproperty` claim node.
    for hyper in graph.finite_hyper_clauses() {
        let occurrence = hyper.occurrence().ok_or(EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), hyper.name(), hyper.span()));
    }
    // The other occurrences one declaration introduces (a step relation's
    // `declaration` occurrence, a derived conjunction's `claim` occurrence
    // per contributing clause) are recorded at that declaration's own
    // location, so each carries its name and region.
    let mut located: BTreeMap<Location, Vec<(&str, fsl_foundation::Span)>> = BTreeMap::new();
    for (occurrence, name, span) in &sites {
        if let Some(location) = graph.occurrence(occurrence.node().clone(), occurrence.origin()) {
            located
                .entry(location.clone())
                .or_default()
                .push((*name, *span));
        }
    }
    let keys: BTreeMap<&CheckedNodeId, &NodeKey> =
        emitted_node_ids.iter().map(|(key, id)| (id, key)).collect();
    let mut nodes_by_id: BTreeMap<CheckedNodeId, &CheckedSemanticNodeV2> = BTreeMap::new();
    for node in nodes {
        nodes_by_id.entry(node.node_id.clone()).or_insert(node);
    }
    let mut source_entries_by_occurrence: BTreeMap<
        (CheckedNodeId, CheckedOccurrenceRole, u64),
        Vec<&CheckedSourceMapEntry>,
    > = BTreeMap::new();
    for entry in source_map {
        source_entries_by_occurrence
            .entry((entry.node_id.clone(), entry.role.clone(), entry.ordinal))
            .or_default()
            .push(entry);
    }
    let mut rows = Vec::with_capacity(sites.len());
    let mut row = |declaration: CheckedNodeId,
                   occurrence: CheckedOccurrence,
                   name: &str,
                   span: fsl_foundation::Span|
     -> Result<(), EmitRefusal> {
        let named_node = nodes_by_id.get(&declaration).copied();
        let start = u64::try_from(span.start).map_err(encoding)?;
        let end = u64::try_from(span.end).map_err(encoding)?;
        let declaration_region = if named_node.is_some_and(|node| {
            node.node_tag.as_ref() == CheckedNodeTag::Correspondence.as_wire()
                && node.semantic_form.as_ref() == "component_composition"
        }) {
            // The declaration occurrence already carries the complete region
            // mapped to its actual source, including an embedding's offset.
            source_entries_by_occurrence
                .get(&(
                    declaration.clone(),
                    occurrence.role.clone(),
                    occurrence.ordinal,
                ))
                .and_then(|entries| entries.first().copied())
                .and_then(|entry| match entry.regions.as_slice() {
                    [region] => Some(region.clone()),
                    _ => None,
                })
                .ok_or(EmitRefusal::SourceMapInvariant)?
        } else {
            source_entries_by_occurrence
                .get(&(
                    declaration.clone(),
                    occurrence.role.clone(),
                    occurrence.ordinal,
                ))
                .and_then(|entries| entries.first().copied())
                .and_then(|entry| entry.regions.first())
                .map(|region| {
                    graph.mapped_body_region(span).map_or_else(
                        || CheckedSourceRegion {
                            source: region.source.clone(),
                            start,
                            end,
                        },
                        |mapped| CheckedSourceRegion {
                            source: source_artifact(mapped.source()),
                            start: mapped.start(),
                            end: mapped.end(),
                        },
                    )
                })
                .ok_or(EmitRefusal::SourceMapInvariant)?
        };
        // FSpec FR-322 "Hyper clause source unit": a `hyperproperty` row names
        // the locked source unit that declares the clause; no other row does.
        let source_unit = named_node
            .filter(|node| {
                CheckedNodeTag::from_wire(&node.node_tag)
                    .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
                    == Some(CheckedNodeKind::Claim(
                        filament_contract_model::ClaimForm::Hyperproperty,
                    ))
            })
            .map(|_| declaration_region.source.clone());
        rows.push(filament_contract_model::ClaimNameRow {
            declaration_region,
            source_unit,
            declaration,
            occurrence,
            name: name.into(),
            qualified_name: vec![name.into()],
        });
        Ok(())
    };
    let mut named: BTreeSet<(CheckedNodeId, CheckedOccurrence)> = BTreeSet::new();
    for composition in graph.compositions() {
        let declaration = producer_node_ids
            .get(composition.node())
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        };
        named.insert((declaration.clone(), occurrence.clone()));
        row(
            declaration,
            occurrence,
            composition.name(),
            composition.spans().declaration,
        )?;
    }
    for synthesis in graph.synthesis_claims() {
        let declaration = producer_node_ids
            .get(synthesis.node())
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Declaration,
            ordinal: 0,
        };
        named.insert((declaration.clone(), occurrence.clone()));
        row(declaration, occurrence, synthesis.name(), synthesis.span())?;
    }
    for (occurrence, name, span) in &sites {
        let Some(declaration) = producer_node_ids.get(occurrence.node()).cloned() else {
            continue;
        };
        let occurrence = CheckedOccurrence {
            role: occurrence_role(occurrence.node(), occurrence.origin())?,
            ordinal: occurrence.origin().ordinal(),
        };
        named.insert((declaration.clone(), occurrence.clone()));
        row(declaration, occurrence, name, *span)?;
    }
    for node in nodes.iter().filter(|node| claim_bearing(node)) {
        let Some(key) = keys.get(&node.node_id) else {
            continue;
        };
        for occurrence in &node.occurrences {
            let role = match occurrence.role {
                CheckedOccurrenceRole::Declaration => "declaration",
                CheckedOccurrenceRole::Claim => "claim",
                _ => continue,
            };
            if named.contains(&(node.node_id.clone(), occurrence.clone())) {
                continue;
            }
            let origin =
                filament_exact::Origin::new(filament_exact::Role::new(role), occurrence.ordinal);
            let Some(location) = graph.occurrence((*key).clone(), &origin) else {
                continue;
            };
            if let Some((name, span)) = located.get(location).and_then(|rows| rows.first()) {
                row(node.node_id.clone(), occurrence.clone(), name, *span)?;
            }
        }
    }
    // The reader orders rows by the declaration's resolved structural key
    // (`CheckedNodeId::cmp` with every operand expanded), then occurrence.
    // That is neither the graph position nor the order of the package-local
    // ids the rows carry, so each row is ranked by its resolved id. Every
    // row's declaration was taken from an emitted node, so a miss is an
    // emitter fault, not an ordering to guess.
    let mut ranked = Vec::with_capacity(rows.len());
    for row in rows {
        let key = keys
            .get(&row.declaration)
            .ok_or(EmitRefusal::UnresolvedNodeReference)?;
        ranked.push((node_id(ids, *key), row));
    }
    ranked.sort_by(|(left_id, left), (right_id, right)| {
        (left_id, &left.occurrence).cmp(&(right_id, &right.occurrence))
    });
    let mut rows: Vec<_> = ranked.into_iter().map(|(_, row)| row).collect();
    rows.dedup_by(|later, earlier| {
        later.declaration == earlier.declaration && later.occurrence == earlier.occurrence
    });
    Ok(rows)
}

type SourceOccurrenceIndex<'a> =
    BTreeMap<(&'a CheckedNodeId, &'a CheckedOccurrenceRole, u64), &'a CheckedSourceMapEntry>;

/// A name row's `declaration_region` (FSpec FR-322 "Clause declaration
/// regions"): the whole declaration's span, under the source of the
/// occurrence's own `source_map` region.
#[implements("FSpec-FR-322-AC-460")]
fn declaration_region<'a>(
    graph: &CheckedGraph,
    source_map: &'a [CheckedSourceMapEntry],
    index: &mut Option<SourceOccurrenceIndex<'a>>,
    declaration: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    span: fsl_foundation::Span,
) -> Result<CheckedSourceRegion, EmitRefusal> {
    // An embedded body's span resolves under the original document, shifted by
    // the embedding (FR-096-AC-1).
    if let Some(mapped) = graph.mapped_body_region(span) {
        return Ok(CheckedSourceRegion {
            source: source_artifact(mapped.source()),
            start: mapped.start(),
            end: mapped.end(),
        });
    }
    let entries = index.get_or_insert_with(|| {
        let mut entries = BTreeMap::new();
        for entry in source_map {
            entries
                .entry((&entry.node_id, &entry.role, entry.ordinal))
                .or_insert(entry);
        }
        entries
    });
    let source = entries
        .get(&(declaration, &occurrence.role, occurrence.ordinal))
        .and_then(|entry| entry.regions.first())
        .map(|region| region.source.clone())
        .ok_or(EmitRefusal::SourceMapInvariant)?;
    Ok(CheckedSourceRegion {
        source,
        start: u64::try_from(span.start).map_err(encoding)?,
        end: u64::try_from(span.end).map_err(encoding)?,
    })
}

/// The `claim` occurrence `ordinal`.
fn claim_occurrence(ordinal: u64) -> CheckedOccurrence {
    CheckedOccurrence {
        role: CheckedOccurrenceRole::Claim,
        ordinal,
    }
}

/// The temporal rows one emission writes.
struct WrittenTemporalRows {
    bindings: Vec<filament_contract_model::TemporalBinding>,
    names: Vec<filament_contract_model::TemporalClauseName>,
    keyed: TemporalBindingRows,
    refs: Vec<TemporalClauseRef>,
}

#[implements("FR-640-AC-15", "FR-621-AC-31", "FSpec-FR-322-AC-460")]
fn temporal_binding_rows(
    graph: &CheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    selections: &[TemporalClockSelection],
    capture: Option<&mut AnalysisGraphCapture>,
) -> Result<WrittenTemporalRows, EmitRefusal> {
    use fsl_semantics::check::TemporalProfile;

    #[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
    enum MissingClockKind {
        CompensationTemplate,
        Await,
        Other,
    }

    let mut selected = BTreeMap::new();
    for selection in selections {
        let key = (
            selection.source.clone(),
            selection.declaration_span.start,
            selection.declaration_span.end,
            selection.trace.clone(),
        );
        if selected.insert(key, selection).is_some() {
            return Err(EmitRefusal::DuplicateTemporalClockSelection {
                source_ref: selection.source.clone(),
                span: selection.declaration_span,
            });
        }
    }

    let mut source_occurrences = None;
    let mut rows = Vec::new();
    let mut keyed = TemporalBindingRows::default();
    let mut keyed_names = Vec::new();
    let mut refs = Vec::new();
    let mut missing = Vec::new();
    for (position, temporal) in graph.temporal_clauses().iter().enumerate() {
        let clause = temporal.clause();
        let profile = clause.profile();
        let declaration_key = temporal.identity();
        let declaration = producer_node_ids
            .get(&declaration_key)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        keyed.declarations.push((
            declaration_key.clone(),
            temporal.claim().ordinal(),
            declaration.clone(),
        ));
        refs.push(TemporalClauseRef {
            declaration: declaration.clone(),
            occurrence: temporal.claim().ordinal(),
            clause: position,
        });
        keyed_names.push((
            declaration_key,
            filament_contract_model::TemporalClauseName {
                declaration_region: declaration_region(
                    graph,
                    source_map,
                    &mut source_occurrences,
                    &declaration,
                    &claim_occurrence(temporal.claim().ordinal()),
                    clause.span(),
                )?,
                declaration,
                occurrence: temporal.claim().ordinal(),
                name: clause.name().into(),
            },
        ));
        // A timed clause over a record trace subject binds its clock role
        // through a `timed` configuration (FR-640, FR-933); over a model it
        // binds `model-time` and writes no row.
        let trace_subject_timed = profile == TemporalProfile::Timed
            && !matches!(clause.over().1, filament_exact::ValueType::Reference(_));
        if !trace_subject_timed
            && !matches!(
                profile,
                TemporalProfile::EventPositionFalseExtension
                    | TemporalProfile::FixedSampleFalseExtension
                    | TemporalProfile::TimestampedEventFiniteWindow
            )
        {
            continue;
        }
        let location = graph
            .occurrence(temporal.identity(), temporal.claim())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let region = graph
            .region(location)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let source = region.source().clone();
        let span = clause.span();
        let key = (source.clone(), span.start, span.end, None);
        let Some(selection) = selected.remove(&key) else {
            missing.push((
                MissingClockKind::Other,
                source,
                span,
                format!("bounded temporal rule `{}`", clause.name()),
                temporal.identity(),
            ));
            continue;
        };
        check_selected_definition(&source, span, profile, selection)?;
        let clock = &selection.clock;
        validate_temporal_clock(&source, span, clause.clock(), clock)?;
        // FSpec FR-370 "Window aggregate atom": a `duration` window's bounds
        // are quantities of the clause's clock unit, the `scalar_type`/`unit`
        // node named by the selected `timestamp_unit` (FR-337 "Aggregate
        // formula emission").
        if let filament_contract_model::ClockConfiguration::TimestampedEvent { timestamp_unit } =
            clock
        {
            if clause
                .duration_window_units()
                .any(|unit| !fsl_semantics::check::is_clock_unit_node(unit, timestamp_unit))
            {
                return Err(EmitRefusal::InvalidTemporalClockValue {
                    source_ref: source.clone(),
                    span,
                    field: "timestamp_unit",
                });
            }
        }
        let declaration_key = temporal.identity();
        let declaration = producer_node_ids
            .get(&declaration_key)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let row = filament_contract_model::TemporalBinding {
            declaration,
            occurrence: temporal.claim().ordinal(),
            clock_name: clause.clock().into(),
            clock: clock.clone(),
            source_unit: Some(source_artifact(&source)),
            trace: None,
        };
        keyed.rows.push((declaration_key, row.clone()));
        rows.push(row);
    }

    for hyper in graph.hyper_clauses() {
        let occurrence = hyper
            .assembled_occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        // FSpec FR-322 "Temporal clause names": the body wrapper has no name
        // row; the clause is named on its `hyperproperty` node's
        // `claim_names` row.
        let profile = hyper.profile();
        if !matches!(
            profile,
            TemporalProfile::EventPositionFalseExtension
                | TemporalProfile::FixedSampleFalseExtension
                | TemporalProfile::TimestampedEventFiniteWindow
        ) {
            continue;
        }
        let location = graph
            .occurrence(occurrence.node().clone(), occurrence.origin())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let region = graph
            .region(location)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let source = region.source().clone();
        let span = hyper.span();
        let clock_name =
            hyper_clock_name(graph, occurrence.node()).ok_or(EmitRefusal::SourceMapInvariant)?;
        // FSpec FR-322 "Hyper clause rows": the rows are keyed on the
        // `hyperproperty` node at its `claim` occurrence, one per quantifier
        // in quantifier order, never on the body wrapper. Each trace selects
        // its own clock configuration (FR-640).
        let declaration = producer_node_ids
            .get(occurrence.node())
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        for quantifier in hyper.quantifiers() {
            let key = (
                source.clone(),
                span.start,
                span.end,
                Some(Box::<str>::from(quantifier.variable.as_str())),
            );
            let Some(selection) = selected.remove(&key) else {
                missing.push((
                    MissingClockKind::Other,
                    source.clone(),
                    span,
                    format!(
                        "bounded temporal rule `{}` trace `{}`",
                        hyper.name(),
                        quantifier.variable
                    ),
                    occurrence.node().clone(),
                ));
                continue;
            };
            check_selected_definition(&source, span, profile, selection)?;
            let clock = &selection.clock;
            validate_temporal_clock(&source, span, clock_name, clock)?;
            let row = filament_contract_model::TemporalBinding {
                declaration: declaration.clone(),
                occurrence: occurrence.origin().ordinal(),
                clock_name: clock_name.into(),
                clock: clock.clone(),
                source_unit: None,
                trace: Some(quantifier.variable.as_str().into()),
            };
            keyed.rows.push((occurrence.node().clone(), row.clone()));
            rows.push(row);
        }
    }

    for hyper in graph.finite_hyper_clauses() {
        let profile = hyper.profile();
        if !matches!(
            profile,
            TemporalProfile::EventPositionFalseExtension
                | TemporalProfile::FixedSampleFalseExtension
                | TemporalProfile::TimestampedEventFiniteWindow
        ) {
            continue;
        }
        let identity = hyper
            .identity()
            .ok_or(EmitRefusal::SourceMapInvariant)?
            .clone();
        let occurrence = hyper.occurrence().ok_or(EmitRefusal::SourceMapInvariant)?;
        let location = graph
            .occurrence(occurrence.node().clone(), occurrence.origin())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let region = graph
            .region(location)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let source = region.source().clone();
        let span = hyper.span();
        let key = (source.clone(), span.start, span.end, None);
        let Some(selection) = selected.remove(&key) else {
            missing.push((
                MissingClockKind::Other,
                source,
                span,
                format!("bounded temporal rule `{}`", hyper.name()),
                identity.clone(),
            ));
            continue;
        };
        check_selected_definition(&source, span, profile, selection)?;
        let clock = &selection.clock;
        let clock_name = hyper.domain_clock();
        validate_temporal_clock(&source, span, clock_name, clock)?;
        let declaration = producer_node_ids
            .get(&identity)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let claim_ordinal = occurrence.origin().ordinal();
        keyed
            .declarations
            .push((identity.clone(), claim_ordinal, declaration.clone()));
        for quantifier in hyper.quantifiers() {
            let row = filament_contract_model::TemporalBinding {
                declaration: declaration.clone(),
                occurrence: claim_ordinal,
                clock_name: clock_name.into(),
                clock: clock.clone(),
                source_unit: None,
                trace: Some(quantifier.variable.clone().into()),
            };
            keyed.rows.push((identity.clone(), row.clone()));
            rows.push(row);
        }
    }

    // FSpec FR-464: an `await` control reads a clock, so it gets one binding
    // row at its own declaration locus, alongside temporal clauses and
    // compensation templates.
    for protocol in graph.protocols() {
        let source = graph.source().clone();
        let Some(keys) = graph.protocol_node_keys(&protocol.name) else {
            continue;
        };
        for awaited in &protocol.awaits {
            let Some(profile) = awaited.profile else {
                continue;
            };
            if profile == TemporalProfile::InfiniteTrace {
                continue;
            }
            let span = awaited.span;
            let key = (source.clone(), span.start, span.end, None);
            let Some(selection) = selected.remove(&key) else {
                if profile != TemporalProfile::Timed {
                    let name = format!("await {}::{}", protocol.name, awaited.name);
                    let node = keys
                        .nodes
                        .get(&awaited.node)
                        .ok_or(EmitRefusal::SourceMapInvariant)?;
                    missing.push((
                        MissingClockKind::Await,
                        source.clone(),
                        span,
                        name,
                        node.clone(),
                    ));
                }
                continue;
            };
            check_selected_definition(&source, span, profile, selection)?;
            let clock = &selection.clock;
            validate_temporal_clock(&source, span, awaited.clock.as_str(), clock)?;
            // A `timed` protocol clock is checked and takes no row.
            if profile == TemporalProfile::Timed {
                continue;
            }
            let node_key = keys
                .nodes
                .get(&awaited.node)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let declaration = producer_node_ids
                .get(node_key)
                .cloned()
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let node = nodes
                .iter()
                .find(|node| node.node_id == declaration)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            for ordinal in node
                .occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
                .map(|occurrence| occurrence.ordinal)
            {
                let row = filament_contract_model::TemporalBinding {
                    declaration: declaration.clone(),
                    occurrence: ordinal,
                    clock_name: awaited.clock.as_str().into(),
                    clock: clock.clone(),
                    source_unit: None,
                    trace: None,
                };
                keyed.rows.push((node_key.clone(), row.clone()));
                rows.push(row);
            }
        }
    }

    // FSpec FR-322-AC-305: a `compensate` node reads a clock too, so it is
    // keyed by its own node identity, named by the template's clock text,
    // and shares the one array with the clause rows. Its profile is the one
    // its `using` alias selects; a `timed` template's selection is checked and
    // takes no row, and an infinite-trace template reads no clock.
    let compensation_nodes: HashMap<Vec<&str>, &CheckedNodeId> = nodes
        .iter()
        .filter(|node| is_compensation_node(node))
        .filter_map(|node| {
            let declaration = node.declaration.as_ref()?;
            let path = declaration
                .qualified_name
                .iter()
                .map(AsRef::as_ref)
                .collect();
            Some((path, &node.node_id))
        })
        .collect();
    let key_of_id: BTreeMap<&CheckedNodeId, &NodeKey> =
        emitted_node_ids.iter().map(|(key, id)| (id, key)).collect();
    for protocol in graph.protocols() {
        let source = graph.source().clone();
        for template in &protocol.obligations.compensations {
            let Some(profile) = template.temporal_profile else {
                continue;
            };
            if profile == TemporalProfile::InfiniteTrace {
                continue;
            }
            let path = [protocol.name.as_str(), "compensate", template.name.as_str()];
            let Some(declaration) = compensation_nodes.get(path.as_slice()).copied().cloned()
            else {
                continue;
            };
            let span = template.span;
            let key = (source.clone(), span.start, span.end, None);
            let Some(selection) = selected.remove(&key) else {
                if profile != TemporalProfile::Timed {
                    missing.push((
                        MissingClockKind::CompensationTemplate,
                        source.clone(),
                        span,
                        format!("compensate template `{}::{}`", protocol.name, template.name),
                        (*key_of_id
                            .get(&declaration)
                            .ok_or(EmitRefusal::SourceMapInvariant)?)
                        .clone(),
                    ));
                }
                continue;
            };
            check_selected_definition(&source, span, profile, selection)?;
            let clock = &selection.clock;
            validate_temporal_clock(&source, span, template.clock.as_str(), clock)?;
            // A `timed` protocol clock is checked and takes no row.
            if profile == TemporalProfile::Timed {
                continue;
            }
            let node_key = key_of_id
                .get(&declaration)
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            for node in nodes.iter().filter(|node| node.node_id == declaration) {
                for ordinal in node
                    .occurrences
                    .iter()
                    .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
                    .map(|occurrence| occurrence.ordinal)
                {
                    let row = filament_contract_model::TemporalBinding {
                        declaration: declaration.clone(),
                        occurrence: ordinal,
                        clock_name: template.clock.as_str().into(),
                        clock: clock.clone(),
                        source_unit: None,
                        trace: None,
                    };
                    keyed.rows.push(((*node_key).clone(), row.clone()));
                    rows.push(row);
                }
            }
        }
    }

    if let Some(((source_ref, start, end, _trace), _)) = selected.into_iter().next() {
        return Err(EmitRefusal::SurplusTemporalClockSelection {
            source_ref,
            span: fsl_foundation::Span { start, end },
        });
    }
    missing.sort_by_key(|(kind, _, _, _, _)| *kind);
    let first = missing
        .first()
        .map(
            |(_, source_ref, span, declaration, _)| EmitRefusal::MissingTemporalClockSelection {
                declaration: declaration.clone(),
                source_ref: source_ref.clone(),
                span: *span,
            },
        );
    if let Some(capture) = capture {
        for (_, source_ref, span, declaration, node) in missing {
            capture
                .unavailable
                .entry(node)
                .or_insert(EmitRefusal::MissingTemporalClockSelection {
                    declaration,
                    source_ref,
                    span,
                });
        }
        capture.refusal = first;
    } else if let Some(first) = first {
        return Err(first);
    }
    keyed.rows.sort_by(|(left_key, left), (right_key, right)| {
        (left_key, left.occurrence).cmp(&(right_key, right.occurrence))
    });
    rows.clear();
    rows.extend(keyed.rows.iter().map(|(_, row)| row.clone()));
    refs.sort_by(|left, right| {
        (&left.declaration, left.occurrence).cmp(&(&right.declaration, right.occurrence))
    });
    // A hybrid claim is a temporal clause node too (FR-447), and its
    // declared name belongs to its claim occurrence like any clause's.
    for site in graph.hybrid_claim_sites() {
        let declaration = producer_node_ids
            .get(&site.identity)
            .cloned()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        keyed_names.push((
            site.identity.clone(),
            filament_contract_model::TemporalClauseName {
                declaration_region: declaration_region(
                    graph,
                    source_map,
                    &mut source_occurrences,
                    &declaration,
                    &claim_occurrence(site.claim.ordinal()),
                    site.span,
                )?,
                declaration,
                occurrence: site.claim.ordinal(),
                name: site.name.as_str().into(),
            },
        ));
    }
    keyed_names.sort_by(|(left_key, left), (right_key, right)| {
        (left_key, left.occurrence).cmp(&(right_key, right.occurrence))
    });
    let names = keyed_names.into_iter().map(|(_, row)| row).collect();
    Ok(WrittenTemporalRows {
        bindings: rows,
        names,
        keyed,
        refs,
    })
}

/// The ids `node` holds that this emitter can reach through IR's public
/// types: its own id, `semantic_type`, `owner_model`, `dependencies`, and
/// every id of a body term with public members (reference targets, literal
/// and result types, frame nodes, and the terms of
/// aggregates, bindings, extension clauses and operation anchors). A member
/// declaration or population an operation record names is a dependency
/// (FR-093 rule 2). An id held anywhere else stays structural, and IR's
/// encoder then refuses the package, so a gap fails loudly, never silently.
/// Foreign dependency references retain their dependency graph's IDs.
fn reachable_ids(node: &mut CheckedSemanticNodeV2) -> Vec<&mut CheckedNodeId> {
    let CheckedSemanticNodeV2 {
        node_id,
        semantic_type,
        owner_model,
        dependencies,
        body,
        ..
    } = node;
    let mut ids = vec![node_id, semantic_type];
    ids.extend(owner_model.iter_mut());
    ids.extend(dependencies.iter_mut());
    let mut pending = vec![body];
    while let Some(term) = pending.pop() {
        match term {
            CheckedTerm::Literal { type_id, .. } => ids.push(type_id),
            CheckedTerm::Reference { target } => ids.push(target),
            CheckedTerm::Application {
                result_type,
                arguments,
                ..
            } => {
                ids.push(result_type);
                pending.extend(arguments.iter_mut());
            }
            CheckedTerm::Aggregate { members, .. } => pending.extend(members.iter_mut()),
            CheckedTerm::Binding { value, .. } => pending.push(value),
            CheckedTerm::Frame {
                creates, deletes, ..
            } => ids.extend(creates.iter_mut().chain(deletes.iter_mut())),
            CheckedTerm::ExtensionForm { clauses, .. } => pending.extend(clauses.iter_mut()),
            CheckedTerm::OperationAnchorBody(body) => pending.extend(body.members.iter_mut()),
            CheckedTerm::ImplementationGuarantee {
                clause,
                relation,
                progress,
                environment,
                ..
            } => {
                ids.extend([clause, relation]);
                ids.extend(progress.iter_mut().map(|entry| &mut entry.context));
                environment_ids(environment, &mut ids);
            }
            CheckedTerm::ComponentComposition {
                components,
                guarantees,
                relies,
                liveness_dependencies,
                supplies,
                environment,
                ..
            } => {
                ids.extend(components.iter_mut().map(|entry| &mut entry.subject));
                ids.extend(guarantees.iter_mut().map(|entry| &mut entry.clause));
                for premise in relies.iter_mut().chain(liveness_dependencies.iter_mut()) {
                    ids.extend([&mut premise.guarantee.clause, &mut premise.on.clause]);
                }
                ids.extend(supplies.iter_mut().map(|entry| &mut entry.context));
                environment_ids(environment, &mut ids);
            }
            CheckedTerm::ModelCorrespondence { literal_types, .. } => {
                ids.extend(literal_types.iter_mut());
            }
            _ => {}
        }
    }
    ids
}

/// The node ids an `environment` list holds.
fn environment_ids<'a>(
    environment: &'a mut [CheckedEnvironmentEntry],
    ids: &mut Vec<&'a mut CheckedNodeId>,
) {
    ids.extend(
        environment
            .iter_mut()
            .map(|entry| match &mut entry.supplies {
                CheckedEnvironmentSupplies::Fairness(supply) => &mut supply.context,
                CheckedEnvironmentSupplies::Assumption(node) => node,
            }),
    );
}

/// Model-correspondence members in the FSL emitter carry only scalar values;
/// its graph references are the literal type table and root fields. Visit those
/// in canonical object-key order so the large literal body needs no temporary
/// canonical byte buffer.
#[implements("FSpec-FR-322-AC-280", "FR-869-AC-10")]
fn model_correspondence_operand_entries(
    node: &CheckedSemanticNodeV2,
) -> Option<Vec<CheckedOperandEntry>> {
    let CheckedTerm::ModelCorrespondence {
        literal_types,
        members,
    } = &node.body
    else {
        return None;
    };
    if members
        .iter()
        .any(|member| member.value.as_str().is_none() && member.value.number_text().is_none())
    {
        return None;
    }

    use filament_contract_model::CheckedNodePathSegment as Segment;
    let mut entries = Vec::new();
    let mut seen = HashSet::new();
    for id in literal_types
        .iter()
        .chain(node.dependencies.iter())
        .chain(std::iter::once(&node.node_id))
        .chain(node.owner_model.iter())
        .chain(std::iter::once(&node.semantic_type))
    {
        for segment in &id.path {
            let entry = match segment {
                Segment::Index(index) => CheckedOperandEntry::Node(*index),
                Segment::Dependency { package, node } => {
                    CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                        package: package.clone(),
                        node: *node,
                    })
                }
                _ => continue,
            };
            if seen.insert(entry.clone()) {
                entries.push(entry);
            }
        }
    }
    Some(entries)
}

/// Write every node-held operand of `nodes` as an operand slot (FR-322): slot
/// `k` of a node names the `k`th distinct graph index its canonical bytes
/// hold, in byte order, and the returned row of that node lists those
/// indices. On entry, every node-held operand uses a document index.
///
/// # Errors
///
/// Returns the canonical output-limit failure or an identity invariant refusal.
/// Earlier nodes may already be rewritten on failure; discard that conversion.
#[implements("FSpec-FR-322-AC-280", "FR-869-AC-10")]
pub fn write_operand_slots(
    nodes: &mut [CheckedSemanticNodeV2],
    limits: EmitLimits,
) -> Result<Vec<Vec<CheckedOperandEntry>>, EmitRefusal> {
    write_operand_slots_with_probe(nodes, limits, &mut NoopEmitProbe)
}

fn write_operand_slots_with_probe(
    nodes: &mut [CheckedSemanticNodeV2],
    limits: EmitLimits,
    probe: &mut dyn EmitProbe,
) -> Result<Vec<Vec<CheckedOperandEntry>>, EmitRefusal> {
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let mut rows = Vec::with_capacity(nodes.len());
    for node in nodes.iter_mut() {
        let row = if let Some(entries) = model_correspondence_operand_entries(node) {
            probe.event(EmitProbeEvent::OperandNodeBuffer(0));
            entries
        } else {
            let bytes = filament_canonical::to_vec(&*node, limits.canonical())?;
            probe.event(EmitProbeEvent::OperandNodeBuffer(bytes.len()));
            let mut seen = HashSet::new();
            operand_entries(&bytes, limits)?
                .into_iter()
                .filter(|entry| seen.insert(entry.clone()))
                .collect()
        };
        let slots = row
            .iter()
            .cloned()
            .enumerate()
            .map(|(slot, entry)| {
                let slot = u64::try_from(slot).map_err(|_| EmitRefusal::SourceMapInvariant)?;
                Ok((entry, slot))
            })
            .collect::<Result<HashMap<_, _>, EmitRefusal>>()?;
        let mut changes = BTreeMap::new();
        for id in reachable_ids(node) {
            let old = id.clone();
            let mut new = old.clone();
            for segment in &mut new.path {
                let entry = match segment {
                    Segment::Index(index) => CheckedOperandEntry::Node(*index),
                    Segment::Dependency { package, node } => CheckedOperandEntry::Dependency(
                        filament_contract_model::CheckedDependencyOperand {
                            package: package.clone(),
                            node: *node,
                        },
                    ),
                    _ => continue,
                };
                let slot = slots.get(&entry).ok_or(EmitRefusal::SourceMapInvariant)?;
                *segment = Segment::Operand(*slot);
            }
            if old != new
                && changes
                    .insert(old, new.clone())
                    .is_some_and(|previous| previous != new)
            {
                return Err(EmitRefusal::SourceMapInvariant);
            }
        }
        if probe.repeated_operand_rewrite() {
            for (old, new) in changes {
                node.replace_node_id(&old, &new);
            }
        } else {
            node.map_node_ids(|id| {
                #[cfg(feature = "test-support")]
                probe.event(EmitProbeEvent::NodeIdSlotVisited);
                changes.get(id).cloned()
            });
        }
        rows.push(row);
    }
    Ok(rows)
}

fn operand_entries(
    bytes: &[u8],
    limits: EmitLimits,
) -> Result<Vec<CheckedOperandEntry>, EmitRefusal> {
    fsl_semantics::check::wire_id::canonical_operand_entries(bytes, limits.output_bytes)
        .map_err(|_| EmitRefusal::SourceMapInvariant)
}

/// Retain document-held IDs for producer joins and subsequent rewrites.
#[implements("FR-869-AC-11")]
pub(crate) fn document_nodes(
    mut graph: CheckedSemanticGraphV2,
    probe: &mut dyn EmitProbe,
) -> Result<Vec<CheckedSemanticNodeV2>, EmitRefusal> {
    use filament_contract_model::{CheckedNodePathSegment as Segment, CheckedOperandEntry};
    #[cfg(feature = "test-support")]
    let mut diagnostics = DocumentNodeDiagnostics::default();
    let repeated_reference = probe.repeated_compile_index_rewrites();
    for (node, row) in graph.nodes.iter_mut().zip(&graph.operand_rows) {
        if repeated_reference {
            let mut changes = Vec::new();
            for id in reachable_ids(node) {
                #[cfg(feature = "test-support")]
                {
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(1 + id.path.len());
                }
                let old = id.clone();
                for segment in &mut id.path {
                    if let Segment::Operand(slot) = segment {
                        #[cfg(feature = "test-support")]
                        {
                            diagnostics.operand_row_lookups =
                                diagnostics.operand_row_lookups.saturating_add(1);
                            diagnostics.linear_work_units =
                                diagnostics.linear_work_units.saturating_add(1);
                        }
                        let entry = usize::try_from(*slot)
                            .ok()
                            .and_then(|slot| row.get(slot))
                            .ok_or(EmitRefusal::SourceMapInvariant)?;
                        *segment = match entry {
                            CheckedOperandEntry::Node(index) => Segment::Index(*index),
                            CheckedOperandEntry::Dependency(operand) => Segment::Dependency {
                                package: operand.package.clone(),
                                node: operand.node,
                            },
                        };
                    }
                }
                if old != *id {
                    changes.push((old, id.clone()));
                }
            }
            #[cfg(feature = "test-support")]
            let change_count = changes.len();
            for (old, new) in changes {
                node.replace_node_id(&old, &new);
            }
            #[cfg(feature = "test-support")]
            {
                let mut node_id_slots = 0_usize;
                let mut node_path_units = 0_usize;
                node.map_node_ids(|id| {
                    node_id_slots = node_id_slots.saturating_add(1);
                    node_path_units = node_path_units.saturating_add(id.path.len());
                    None
                });
                diagnostics.one_pass_id_slots =
                    diagnostics.one_pass_id_slots.saturating_add(node_id_slots);
                let one_pass_slot_work = node_id_slots.saturating_add(node_path_units);
                diagnostics.linear_work_units = diagnostics
                    .linear_work_units
                    .saturating_add(one_pass_slot_work);
                diagnostics.repeated_scan_work_units = diagnostics
                    .repeated_scan_work_units
                    .saturating_add(one_pass_slot_work.saturating_mul(change_count));
                diagnostics.changed_ids = diagnostics.changed_ids.saturating_add(change_count);
            }
        } else {
            #[cfg(feature = "test-support")]
            let mut node_id_slots = 0_usize;
            #[cfg(feature = "test-support")]
            let mut changed_ids = 0_usize;
            let mut invalid_operand = false;
            node.map_node_ids(|id| {
                #[cfg(feature = "test-support")]
                {
                    node_id_slots = node_id_slots.saturating_add(1);
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(1 + id.path.len());
                }
                let mut replacement = id.clone();
                for segment in &mut replacement.path {
                    if let Segment::Operand(slot) = segment {
                        #[cfg(feature = "test-support")]
                        {
                            diagnostics.operand_row_lookups =
                                diagnostics.operand_row_lookups.saturating_add(1);
                            diagnostics.linear_work_units =
                                diagnostics.linear_work_units.saturating_add(1);
                        }
                        let Some(entry) =
                            usize::try_from(*slot).ok().and_then(|slot| row.get(slot))
                        else {
                            invalid_operand = true;
                            return None;
                        };
                        *segment = match entry {
                            CheckedOperandEntry::Node(index) => Segment::Index(*index),
                            CheckedOperandEntry::Dependency(operand) => Segment::Dependency {
                                package: operand.package.clone(),
                                node: operand.node,
                            },
                        };
                    }
                }
                if replacement != *id {
                    #[cfg(feature = "test-support")]
                    {
                        changed_ids = changed_ids.saturating_add(1);
                    }
                    Some(replacement)
                } else {
                    None
                }
            });
            if invalid_operand {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            #[cfg(feature = "test-support")]
            {
                diagnostics.one_pass_id_slots =
                    diagnostics.one_pass_id_slots.saturating_add(node_id_slots);
                diagnostics.changed_ids = diagnostics.changed_ids.saturating_add(changed_ids);
            }
        }
    }
    #[cfg(feature = "test-support")]
    probe.event(EmitProbeEvent::DocumentNodeDiagnostics(diagnostics));
    Ok(graph.nodes)
}

/// What an [`Emission`] keeps of its typed nodes once their bytes are
/// written. The typed nodes themselves are not kept: each is several times
/// its encoded size, and they would stay resident for as long as the
/// package remembers its emission (QSL-2894).
#[derive(Clone, Debug)]
pub(crate) struct RetainedNodes {
    /// The number of nodes the bytes write.
    node_count: usize,
    /// Each `function` node's id exactly as the bytes spell it (operand-slot
    /// segments) and its recorded `check_mode` spelling, in node order.
    function_modes: Arc<[(CheckedNodeId, Option<&'static str>)]>,
}

impl RetainedNodes {
    /// What is retained of `graph`, whose nodes hold operand-slot segments:
    /// the form [`write_operand_slots`] leaves and the bytes are encoded from.
    fn of(graph: &CheckedSemanticGraphV2) -> Self {
        Self::of_nodes(&graph.nodes)
    }

    fn of_nodes(nodes: &[CheckedSemanticNodeV2]) -> Self {
        let function_modes: Vec<_> = nodes
            .iter()
            .filter(|node| {
                CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::Function)
            })
            .map(|node| {
                (
                    node.node_id.clone(),
                    node.check_mode.map(|mode| mode.as_str()),
                )
            })
            .collect();
        Self {
            node_count: nodes.len(),
            function_modes: function_modes.into(),
        }
    }
}

/// Whether `id` holds a segment `holds` matches.
fn holds_segment(
    id: &CheckedNodeId,
    holds: impl Fn(&filament_contract_model::CheckedNodePathSegment) -> bool,
) -> bool {
    id.path.iter().any(holds)
}

/// Maximum serialized dependency graph bytes retained by one emission. The
/// `WireGraph` index is proportional to its checked-package graph document;
/// limiting the combined source bytes therefore bounds retained graph memory
/// independently of the number of dependencies.
const MAX_FOREIGN_WIRE_GRAPH_CACHE_BYTES: u64 = 16 * 1024 * 1024;

/// The nodes of a package's dependencies by their position in the graph of
/// the dependency that holds them (FSpec FR-491): the form in which the
/// package names an operand of a dependency's node, without holding a copy of
/// that node.
#[derive(Default)]
struct ForeignNodes {
    positions: HashMap<NodeKey, Vec<(Box<str>, u64)>>,
    graphs: BTreeMap<fsl_semantics::library::LibraryName, fsl_semantics::check::wire_id::WireGraph>,
    graph_source_bytes: u64,
    graph_cache_limit: u64,
}

impl ForeignNodes {
    /// Retain a parsed graph only while the aggregate encoded graph size
    /// stays within this emission's cache budget.
    fn retain_graph(
        &mut self,
        identity: fsl_semantics::library::LibraryName,
        graph: fsl_semantics::check::wire_id::WireGraph,
        graph_source_bytes: u64,
    ) -> bool {
        if graph_source_bytes
            > self
                .graph_cache_limit
                .saturating_sub(self.graph_source_bytes)
        {
            return false;
        }
        self.graph_source_bytes += graph_source_bytes;
        self.graphs.insert(identity, graph);
        true
    }

    /// Positions for dependency nodes used by compositions. Refinement wire
    /// graphs are loaded lazily and kept only when a refinement uses them.
    #[implements("FR-640-AC-17")]
    fn of(package: &CheckedPackage, limits: EmitLimits) -> Result<Self, EmitRefusal> {
        let mut foreign = Self {
            graph_cache_limit: limits.output_bytes.min(MAX_FOREIGN_WIRE_GRAPH_CACHE_BYTES),
            ..Self::default()
        };
        if package.graph().compositions().is_empty() {
            return Ok(foreign);
        }
        for identity in package.dependencies().keys() {
            // Every direct dependency has a selection and emitted snapshot
            // before link_with constructs the importing package.
            let emission = emit_linked_dependency(package, identity, limits)
                .ok_or(EmitRefusal::SourceMapInvariant)??;
            // Read the dependency's wire order from its own bytes, held by the
            // link-time emission to `limits.output_bytes`.
            // Retain only the positions needed by composition operands.
            let graph = fsl_semantics::check::wire_id::WireGraph::of_package_bytes(
                emission.package().bytes(),
            )
            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
            for (at, key) in (0_u64..).zip(graph.keys()) {
                foreign
                    .positions
                    .entry(key.clone())
                    .or_default()
                    .push((identity.as_str().into(), at));
            }
        }
        Ok(foreign)
    }

    /// Whether `key` is a node of a dependency.
    fn holds(&self, key: &NodeKey) -> bool {
        self.positions.contains_key(key)
    }

    /// The dependency position segment naming `key`.
    #[implements("FSpec-FR-322-AC-137")]
    fn position(
        &self,
        key: &NodeKey,
        preferred_package: Option<&str>,
    ) -> Option<filament_contract_model::CheckedNodePathSegment> {
        self.positions.get(key).and_then(|positions| {
            let (package, node) = preferred_package
                .and_then(|preferred| {
                    positions
                        .iter()
                        .find(|(package, _)| package.as_ref() == preferred)
                })
                .or_else(|| {
                    positions
                        .iter()
                        .min_by(|(left, _), (right, _)| left.as_bytes().cmp(right.as_bytes()))
                })?;
            Some(
                filament_contract_model::CheckedNodePathSegment::Dependency {
                    package: package.clone().into(),
                    node: *node,
                },
            )
        })
    }

    /// The dependency node's exact wire id, parsing each emitted dependency
    /// at most once even when several refinements refer to it.
    #[implements("FR-640-AC-17")]
    fn wire_id(
        &mut self,
        package: &CheckedPackage,
        identity: &fsl_semantics::library::LibraryName,
        limits: EmitLimits,
        key: &NodeKey,
    ) -> Result<CheckedNodeId, EmitRefusal> {
        if !self.graphs.contains_key(identity) {
            if !package.dependencies().contains_key(identity) {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            let emission = emit_linked_dependency(package, identity, limits)
                .ok_or(EmitRefusal::SourceMapInvariant)??;
            let graph_bytes = emission.package().bytes();
            let graph_source_bytes =
                u64::try_from(graph_bytes.len()).map_err(|_| EmitRefusal::SourceMapInvariant)?;
            let graph = fsl_semantics::check::wire_id::WireGraph::of_package_bytes(graph_bytes)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?;
            let wire_id = graph
                .wire_id(key)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?;
            self.retain_graph(identity.clone(), graph, graph_source_bytes);
            return Ok(wire_id);
        }
        self.graphs
            .get(identity)
            .ok_or(EmitRefusal::SourceMapInvariant)?
            .wire_id(key)
            .map_err(|_| EmitRefusal::SourceMapInvariant)
    }
}

#[implements("FR-356-AC-14")]
fn add_key_operands(key: &NodeKey, package: &str, operands: &mut BTreeMap<NodeKey, Box<str>>) {
    // A preseeded operand can still have unseen descendants. Track expansion
    // separately from the output map, and retain path order on the heap.
    let mut expanded = HashSet::new();
    let mut pending = vec![key.path().into_iter()];
    while let Some(segments) = pending.last_mut() {
        let Some(segment) = segments.next() else {
            pending.pop();
            continue;
        };
        if let PathSegment::Node(operand) = segment {
            operands
                .entry(operand.clone())
                .or_insert_with(|| package.into());
            if expanded.insert(operand.clone()) {
                pending.push(operand.path().into_iter());
            }
        }
    }
}

#[implements("FSpec-FR-322-AC-137")]
fn add_target_body_operands(
    package: &CheckedPackage,
    key: &NodeKey,
    preferred_package: &str,
    operands: &mut BTreeMap<NodeKey, Box<str>>,
) -> Result<(), EmitRefusal> {
    add_key_operands(key, preferred_package, operands);
    if let Some((_, node)) = find_component_operand(package, preferred_package, key) {
        let BodyNames {
            dependencies,
            annotations,
            ..
        } = BodyNames::of(node.body())?;
        for dependency in dependencies.into_iter().chain(annotations) {
            add_key_operands(&dependency, preferred_package, operands);
            operands
                .entry(dependency)
                .or_insert_with(|| preferred_package.into());
        }
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-137")]
fn add_clause_operands(
    package: &CheckedPackage,
    clause: &fsl_semantics::check::ClauseEntry,
    packages: &HashMap<&str, &str>,
    operands: &mut BTreeMap<NodeKey, Box<str>>,
) -> Result<(), EmitRefusal> {
    if let (Some(preferred_package), Some(key)) = (
        packages.get(clause.component()).copied(),
        clause.clause().admitted(),
    ) {
        add_target_body_operands(package, key, preferred_package, operands)?;
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-137")]
fn component_operand_requirements(
    package: &CheckedPackage,
    graph: &CheckedGraph,
) -> Result<BTreeMap<NodeKey, Box<str>>, EmitRefusal> {
    let mut operands = BTreeMap::new();
    for composition in graph.compositions() {
        let term = composition.term();
        let packages: HashMap<&str, &str> = term
            .components()
            .iter()
            .map(|component| (component.name(), component.package()))
            .collect();
        for component in term.components() {
            if let Some(key) = component.subject().admitted() {
                add_target_body_operands(package, key, component.package(), &mut operands)?;
            }
        }
        for clause in term.guarantees() {
            add_clause_operands(package, clause, &packages, &mut operands)?;
        }
        for premise in term.relies().iter().chain(term.liveness_dependencies()) {
            add_clause_operands(package, premise.guarantee(), &packages, &mut operands)?;
            add_clause_operands(package, premise.on(), &packages, &mut operands)?;
        }
    }
    Ok(operands)
}

#[implements("FR-099-AC-7")]
fn find_in_dependency_closure<'g>(
    package: &'g CheckedPackage,
    key: &NodeKey,
) -> Option<(&'g CheckedGraph, &'g SemanticNode)> {
    // Depth-first pre-order over an explicit stack of the dependency
    // iterators: each dependency's own graph is tried before its closure and
    // before the next sibling, so the first match is the one the recursive
    // walk returned. A package already searched without a match has no match
    // on a second visit, so a revisit is skipped.
    let mut seen: HashSet<*const CheckedPackage> = HashSet::new();
    let mut stack = vec![package.dependencies().values()];
    while let Some(dependencies) = stack.last_mut() {
        let Some(dependency) = dependencies.next() else {
            stack.pop();
            continue;
        };
        let graph = dependency.graph();
        if let Some(node) = graph.semantic_graph().node(key.clone()) {
            return Some((graph, node));
        }
        if seen.insert(std::ptr::from_ref(&**dependency)) {
            stack.push(dependency.dependencies().values());
        }
    }
    None
}

fn find_component_operand<'g>(
    package: &'g CheckedPackage,
    preferred_package: &str,
    key: &NodeKey,
) -> Option<(&'g CheckedGraph, &'g SemanticNode)> {
    if let Some((_, dependency)) = package
        .dependencies()
        .iter()
        .find(|(identity, _)| identity.as_str() == preferred_package)
    {
        if let Some(found) = find_in_dependency_closure(dependency, key) {
            return Some(found);
        }
    }
    find_in_dependency_closure(package, key)
}

/// Re-key a dependency operand when the composition writer has to intern it
/// into the importing graph. Preserve the producer's path and ordinal so the
/// strict reader can recompute the identity from the copied node's content.
#[implements("FSpec-FR-322-AC-137")]
fn component_operand_local_key(
    package: &str,
    source_key: &NodeKey,
) -> Result<NodeKey, EmitRefusal> {
    fsl_semantics::check::structural_node_key(
        package,
        source_key.path().to_vec(),
        source_key.ordinal(),
    )
    .map_err(encoding)
}

#[implements("FSpec-FR-322-AC-137")]
fn interned_component_operands<'g>(
    package: &'g CheckedPackage,
    graph: &'g CheckedGraph,
    abstraction: Option<&'g AbstractionNodes>,
    foreign: &ForeignNodes,
) -> Result<Vec<InternedNode<'g>>, EmitRefusal> {
    let mut local: HashSet<NodeKey> = graph
        .semantic_graph()
        .nodes()
        .map(SemanticNode::key)
        .chain(graph.model_roots().map(|(_, key)| key))
        .chain(graph.temporal_clauses().iter().flat_map(|temporal| {
            temporal
                .clause()
                .duration_window_model_nodes()
                .map(|nominal| nominal.key.clone())
        }))
        .chain(abstraction.iter().flat_map(|nodes| {
            std::iter::once(nodes.relation())
                .chain(nodes.support())
                .map(SemanticNode::key)
        }))
        .collect();
    local.extend(
        graph
            .compositions()
            .iter()
            .map(|composition| composition.semantic_node().0.key()),
    );
    let mut pending = component_operand_requirements(package, graph)?;
    let mut interned = BTreeMap::new();
    while let Some((key, preferred_package)) = pending.pop_first() {
        if local.contains(&key) || foreign.holds(&key) {
            continue;
        }
        let Some((source_graph, node)) = find_component_operand(package, &preferred_package, &key)
        else {
            continue;
        };
        local.insert(key.clone());
        add_key_operands(&key, &preferred_package, &mut pending);
        let BodyNames {
            dependencies,
            annotations,
            ..
        } = BodyNames::of(node.body())?;
        for name in dependencies.into_iter().chain(annotations) {
            pending
                .entry(name)
                .or_insert_with(|| preferred_package.clone());
        }
        if let Some(nominal) = node.nominal_payload() {
            match nominal {
                NominalPayload::Enum(_) => {}
                NominalPayload::Dimension(dimension) => {
                    for (base, _) in dimension.terms() {
                        pending
                            .entry(base.clone())
                            .or_insert_with(|| preferred_package.clone());
                    }
                }
                NominalPayload::Unit(unit) => {
                    pending
                        .entry(unit.dimension().clone())
                        .or_insert_with(|| preferred_package.clone());
                    if let Some(target) = unit.target() {
                        pending
                            .entry(target.clone())
                            .or_insert_with(|| preferred_package.clone());
                    }
                }
                NominalPayload::DimensionEquivalence(equivalence) => {
                    for dimension in equivalence.dimensions() {
                        pending
                            .entry(dimension.clone())
                            .or_insert_with(|| preferred_package.clone());
                    }
                }
            }
        }
        if let Some(semantic_type) = node.semantic_type() {
            pending
                .entry(semantic_type.clone())
                .or_insert_with(|| preferred_package.clone());
        }
        if let Some(owner_model) = node.owner_model() {
            pending
                .entry(owner_model.clone())
                .or_insert_with(|| preferred_package.clone());
        }
        interned.insert(key, (source_graph, node));
    }
    interned
        .into_iter()
        .map(|(key, (source_graph, node))| {
            let mut occurrences = recorded_occurrences(source_graph)?
                .remove(&key)
                .unwrap_or_default();
            if occurrences.is_empty() {
                return Err(EmitRefusal::SourceMapInvariant);
            }
            Ok(InternedNode {
                node,
                graph: source_graph,
                key: component_operand_local_key(graph.package_name(), &key)?,
                source_key: key,
                occurrences: std::mem::take(&mut occurrences),
            })
        })
        .collect()
}

#[implements("FR-099-AC-7")]
fn collect_dependency_model_selections<'g>(
    package: &'g CheckedPackage,
    selected: &mut BTreeSet<&'g str>,
    dimensions: &mut BTreeSet<&'g str>,
    external: &mut HashSet<NodeKey>,
) {
    // An explicit stack, so a dependency chain of any length is walked on a
    // constant native stack (FR-099-AC-7). The collected sets are
    // idempotent, so a package reached twice is walked once.
    let mut seen: HashSet<*const CheckedPackage> = HashSet::new();
    let mut pending = vec![package];
    while let Some(package) = pending.pop() {
        if !seen.insert(std::ptr::from_ref(package)) {
            continue;
        }
        let graph = package.graph();
        external.extend(graph.model_roots().map(|(_, key)| key));
        selected.extend(
            graph
                .model_roots()
                .map(|(selection, _)| selection.identity.as_str()),
        );
        dimensions.extend(
            graph
                .model_selections()
                .iter()
                .map(|selection| selection.identity.as_str()),
        );
        pending.extend(package.dependencies().values().map(|dep| &**dep));
    }
}

/// The mutable graph data and lookup tables used by the index writer.
struct IndexSegmentInput<'a> {
    ids: &'a StructuralIds,
    nodes: &'a mut [CheckedSemanticNodeV2],
    source_map: &'a mut [CheckedSourceMapEntry],
    step_rows: &'a mut [filament_contract_model::CheckedRefinementStepRowRegion],
    schedulability_rows: &'a mut [filament_contract_model::CheckedSchedulabilityClaimRow],
    interned_aliases: &'a HashMap<NodeKey, NodeKey>,
    foreign: &'a ForeignNodes,
}

/// The package whose graph resolves each component-scoped subject or clause
/// id written by a composition node.
#[implements("FSpec-FR-322-AC-137")]
fn component_target_packages(
    ids: &mut fsl_semantics::check::wire_id::StructuralKeys,
    node: &CheckedSemanticNodeV2,
) -> Result<HashMap<NodeKey, Box<str>>, EmitRefusal> {
    let CheckedTerm::ComponentComposition {
        components,
        guarantees,
        relies,
        liveness_dependencies,
        ..
    } = &node.body
    else {
        return Ok(HashMap::new());
    };
    let mut packages_by_component = HashMap::with_capacity(components.len());
    let mut targets = HashMap::new();
    for component in components {
        packages_by_component.insert(component.name.as_ref(), component.package.as_ref());
        targets.insert(
            ids.key(&component.subject)
                .map_err(|_| EmitRefusal::SourceMapInvariant)?,
            component.package.clone(),
        );
    }
    let mut add_clause =
        |clause: &filament_contract_model::CheckedComponentClause| -> Result<(), EmitRefusal> {
            let package = packages_by_component
                .get(clause.component.as_ref())
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            targets.insert(
                ids.key(&clause.clause)
                    .map_err(|_| EmitRefusal::SourceMapInvariant)?,
                (*package).into(),
            );
            Ok(())
        };
    for clause in guarantees {
        add_clause(clause)?;
    }
    for premise in relies.iter().chain(liveness_dependencies) {
        add_clause(&premise.guarantee)?;
        add_clause(&premise.on)?;
    }
    Ok(targets)
}

/// FR-322 "Operand index segments": rewrite every structural id the package
/// holds into its wire form, each operand node written as the index segment
/// `{"node": i}` of that node in `nodes`, whose order is now final.
/// Returns each emitted node's final wire id, keyed by its original structural
/// key, for producer rows that must name those same admitted nodes.
///
/// Linear in the package: each node's key is rebuilt once, sharing the key
/// of every operand allocation ([`StructuralKeys`]), and each id a node
/// reaches ([`reachable_ids`]) is rewritten in place. Other node-held IDs are
/// substituted by one pass over the typed node. Original-root guards inspect
/// direct fields only; no comparison walks two shared operand chains.
///
/// [`StructuralKeys`]: fsl_semantics::check::wire_id::StructuralKeys
#[implements(
    "FSpec-FR-322-AC-278",
    "FR-869-AC-11",
    "FR-531-AC-65",
    "FR-531-AC-67",
    "FR-531-AC-68",
    "NFR-141-AC-29"
)]
fn write_index_segments(
    input: IndexSegmentInput<'_>,
    probe: &mut dyn EmitProbe,
    mut original_roots: Option<(&original_roots::OriginalRoots<'_>, &mut UseEmissionBudget)>,
) -> Result<(HashMap<NodeKey, CheckedNodeId>, Vec<NodeKey>), EmitRefusal> {
    let IndexSegmentInput {
        ids,
        nodes,
        source_map,
        step_rows,
        schedulability_rows,
        interned_aliases,
        foreign,
    } = input;
    let has_foreign_positions = !foreign.positions.is_empty();
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let is_operand = |segment: &Segment| matches!(segment, Segment::Node(_));
    // `write_external_keys` has already converted foreign dependency
    // operands to document indices. StructuralKeys only decodes source
    // identities, so leave those complete foreign wire IDs in place; any
    // remaining `Node` segment still follows the structural rewrite below.
    let is_preindexed_foreign = |id: &CheckedNodeId, holder: &CheckedNodeId| {
        id.package != holder.package
            && id
                .path
                .iter()
                .any(|segment| matches!(segment, Segment::Index(_)))
            && !id.path.iter().any(is_operand)
    };
    // Retain the encoder's original operand keys. Rebuilding an independent
    // key table makes every later source-key equality walk its full depth.
    let mut keys = ids.key_reader();
    let invariant = |_| EmitRefusal::SourceMapInvariant;
    // The graph-key vector keeps its existing ordinary collect policy. Only
    // the new guarded root-index operations use the producer allowance here.
    let graph_keys = nodes
        .iter()
        .enumerate()
        .map(|(index, node)| {
            let original = match original_roots.as_mut() {
                Some((roots, budget)) => roots.key(
                    &node.node_id,
                    budget,
                    fsl_semantics::check::SourceUseLocus::CanonicalNode(index),
                )?,
                None => None,
            };
            match original {
                Some(key) => Ok(key),
                None => keys.key(&node.node_id).map_err(invariant),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let index: HashMap<&NodeKey, u64> = graph_keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at as u64))
        .collect();
    let wire_of = |keys: &mut fsl_semantics::check::wire_id::StructuralKeys,
                   holder: &CheckedNodeId,
                   id: &CheckedNodeId,
                   preferred_package: Option<&str>,
                   allow_dependency_positions: bool|
     -> Result<CheckedNodeId, EmitRefusal> {
        // An interned node reference has become a node of this graph, so its
        // package and path must both use the local identity. Rewriting only
        // its operand segments would leave a dependency package paired with
        // local graph indices, which IR correctly refuses.
        let source_identity = keys.key(id).map_err(invariant)?;
        let local_id = interned_aliases
            .get(&source_identity)
            .map(|alias| node_id(ids, alias))
            .unwrap_or_else(|| id.clone());
        let path = local_id
            .path
            .iter()
            .map(|segment| match segment {
                Segment::Node(operand) => {
                    let source_key = keys.key(operand).map_err(invariant)?;
                    let key = interned_aliases.get(&source_key).unwrap_or(&source_key);
                    index
                        .get(key)
                        .map(|at| Segment::Index(*at))
                        .or_else(|| {
                            allow_dependency_positions
                                .then(|| foreign.position(&source_key, preferred_package))
                                .flatten()
                        })
                        .ok_or_else(|| EmitRefusal::OperandNotInGraph {
                            node: Box::new(holder.clone()),
                            operand: Box::new((**operand).clone()),
                        })
                }
                other => Ok(other.clone()),
            })
            .collect::<Result<_, _>>()?;
        Ok(CheckedNodeId {
            package: local_id.package.clone(),
            path,
            ordinal: id.ordinal,
        })
    };
    // The memo holds every operand allocation it keyed, so rewriting ids in
    // place never reuses an address it has seen.
    let mut graph_wire: HashMap<NodeKey, CheckedNodeId> = HashMap::with_capacity(nodes.len());
    #[cfg(feature = "test-support")]
    let mut diagnostics = WriteIndexDiagnostics::default();
    let repeated_reference = probe.repeated_compile_index_rewrites();
    for (node, key) in nodes.iter_mut().zip(&graph_keys) {
        let holder = node.node_id.clone();
        let target_packages = component_target_packages(&mut keys, node)?;
        if repeated_reference {
            #[cfg(any(test, feature = "test-support"))]
            {
                let mut seen: HashSet<NodeKey> = HashSet::new();
                let mut changes: Vec<(CheckedNodeId, CheckedNodeId)> = Vec::new();
                for id in reachable_ids(node) {
                    #[cfg(feature = "test-support")]
                    {
                        diagnostics.linear_work_units = diagnostics
                            .linear_work_units
                            .saturating_add(1 + id.path.len());
                    }
                    if is_preindexed_foreign(id, &holder) {
                        continue;
                    }
                    let id_key = keys.key(id).map_err(invariant)?;
                    if holds_segment(id, is_operand) || interned_aliases.contains_key(&id_key) {
                        #[cfg(feature = "test-support")]
                        for operand in id.path.iter().filter_map(|segment| match segment {
                            Segment::Node(operand) => Some(operand),
                            _ => None,
                        }) {
                            diagnostics.structural_key_lookups =
                                diagnostics.structural_key_lookups.saturating_add(2);
                            diagnostics.linear_work_units = diagnostics
                                .linear_work_units
                                .saturating_add(2 + 2 * operand.path.len());
                        }
                        let new = wire_of(
                            &mut keys,
                            &holder,
                            id,
                            target_packages.get(&id_key).map(|package| package.as_ref()),
                            has_foreign_positions && key != &id_key,
                        )?;
                        if seen.insert(keys.key(id).map_err(invariant)?) {
                            changes.push((id.clone(), new.clone()));
                        }
                        *id = new;
                    }
                }
                // IR's substitution reaches IDs nested in closed records,
                // views, nominal bodies and refinement bodies.
                for (old, new) in &changes {
                    node.replace_node_id(old, new);
                }
                #[cfg(feature = "test-support")]
                {
                    let mut node_id_slots = 0_usize;
                    let mut node_path_units = 0_usize;
                    node.map_node_ids(|id| {
                        node_id_slots = node_id_slots.saturating_add(1);
                        node_path_units = node_path_units.saturating_add(id.path.len());
                        None
                    });
                    diagnostics.one_pass_id_slots =
                        diagnostics.one_pass_id_slots.saturating_add(node_id_slots);
                    let one_pass_slot_work = node_id_slots.saturating_add(node_path_units);
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(one_pass_slot_work);
                    diagnostics.repeated_scan_work_units = diagnostics
                        .repeated_scan_work_units
                        .saturating_add(one_pass_slot_work.saturating_mul(changes.len()));
                    diagnostics.changed_ids = diagnostics.changed_ids.saturating_add(changes.len());
                }
            }
        } else {
            #[cfg(feature = "test-support")]
            let mut node_id_slots = 0_usize;
            #[cfg(feature = "test-support")]
            let mut changed_ids = 0_usize;
            let mut refusal = None;
            node.map_node_ids(|id| {
                #[cfg(feature = "test-support")]
                {
                    node_id_slots = node_id_slots.saturating_add(1);
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(1 + id.path.len());
                }
                if is_preindexed_foreign(id, &holder) {
                    return None;
                }
                let id_key = match keys.key(id) {
                    Ok(key) => key,
                    Err(_) => {
                        refusal = Some(EmitRefusal::SourceMapInvariant);
                        return None;
                    }
                };
                if !holds_segment(id, is_operand) && !interned_aliases.contains_key(&id_key) {
                    return None;
                }
                #[cfg(feature = "test-support")]
                for operand in id.path.iter().filter_map(|segment| match segment {
                    Segment::Node(operand) => Some(operand),
                    _ => None,
                }) {
                    diagnostics.structural_key_lookups =
                        diagnostics.structural_key_lookups.saturating_add(2);
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(2 + 2 * operand.path.len());
                }
                match wire_of(
                    &mut keys,
                    &holder,
                    id,
                    target_packages.get(&id_key).map(|package| package.as_ref()),
                    has_foreign_positions && key != &id_key,
                ) {
                    Ok(replacement) => {
                        #[cfg(feature = "test-support")]
                        {
                            changed_ids = changed_ids.saturating_add(1);
                        }
                        Some(replacement)
                    }
                    Err(error) => {
                        refusal = Some(error);
                        None
                    }
                }
            });
            if let Some(error) = refusal {
                return Err(error);
            }
            #[cfg(feature = "test-support")]
            {
                diagnostics.one_pass_id_slots =
                    diagnostics.one_pass_id_slots.saturating_add(node_id_slots);
                diagnostics.changed_ids = diagnostics.changed_ids.saturating_add(changed_ids);
            }
        }
        graph_wire.insert(key.clone(), node.node_id.clone());
    }
    {
        let mut sidecar = |id: &mut CheckedNodeId| -> Result<(), EmitRefusal> {
            #[cfg(feature = "test-support")]
            {
                diagnostics.linear_work_units = diagnostics
                    .linear_work_units
                    .saturating_add(1 + id.path.len());
            }
            if holds_segment(id, is_operand) {
                #[cfg(feature = "test-support")]
                {
                    diagnostics.structural_key_lookups =
                        diagnostics.structural_key_lookups.saturating_add(2);
                    diagnostics.linear_work_units = diagnostics
                        .linear_work_units
                        .saturating_add(2 + 2 * id.path.len());
                }
                let key = keys.key(id).map_err(invariant)?;
                *id = graph_wire
                    .get(&key)
                    .cloned()
                    .ok_or(EmitRefusal::SourceMapInvariant)?;
            }
            Ok(())
        };
        for entry in source_map.iter_mut() {
            sidecar(&mut entry.node_id)?;
        }
        for row in step_rows.iter_mut() {
            sidecar(&mut row.node_id)?;
        }
        for row in schedulability_rows {
            sidecar(&mut row.declaration)?;
        }
    }
    #[cfg(feature = "test-support")]
    probe.event(EmitProbeEvent::WriteIndexDiagnostics(diagnostics));
    Ok((graph_wire, graph_keys))
}

/// The inverse of [`write_index_segments`] over an admitted package's nodes:
/// every wire id each node reaches is replaced, in that node, by the
/// structural id of the node it names, so the emitter's identity work
/// compares structural keys.
#[implements("FR-869-AC-10")]
fn read_index_segments(
    ids: &StructuralIds,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    probe: &mut dyn EmitProbe,
) -> Result<(), EmitRefusal> {
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let is_index = |segment: &Segment| matches!(segment, Segment::Index(_));
    let graph =
        fsl_semantics::check::wire_id::WireGraph::new(nodes.iter().map(|node| &node.node_id))
            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
    let structural = |id: &CheckedNodeId| {
        graph
            .key(id)
            .map(|key| node_id(ids, &key))
            .map_err(|_| EmitRefusal::SourceMapInvariant)
    };
    let repeated_read = probe.repeated_read_index_rewrite();
    for node in nodes.iter_mut() {
        if repeated_read {
            let mut changes = Vec::new();
            for id in reachable_ids(node) {
                probe.event(EmitProbeEvent::ReadIndexWork(1 + id.path.len()));
                if holds_segment(id, is_index) {
                    probe.event(EmitProbeEvent::ReadIndexWork(1 + id.path.len()));
                    changes.push((id.clone(), structural(id)?));
                }
            }
            for (old, new) in changes {
                // `replace_node_id` scans the node's ID slots for each old
                // ID. Count those visits with the same traversal the bulk
                // rewrite uses, then account for the replacement scan.
                node.map_node_ids(|_| {
                    probe.event(EmitProbeEvent::ReadIndexWork(1));
                    None
                });
                node.replace_node_id(&old, &new);
            }
            continue;
        }
        let mut invalid_index = false;
        node.map_node_ids(|id| {
            #[cfg(feature = "test-support")]
            probe.event(EmitProbeEvent::ReadIndexWork(1 + id.path.len()));
            if invalid_index || !holds_segment(id, is_index) {
                return None;
            }
            #[cfg(feature = "test-support")]
            probe.event(EmitProbeEvent::ReadIndexWork(1 + id.path.len()));
            match structural(id) {
                Ok(new) => Some(new),
                Err(_) => {
                    invalid_index = true;
                    None
                }
            }
        });
        if invalid_index {
            return Err(EmitRefusal::SourceMapInvariant);
        }
    }
    for entry in source_map.iter_mut() {
        #[cfg(feature = "test-support")]
        probe.event(EmitProbeEvent::ReadIndexWork(1 + entry.node_id.path.len()));
        if holds_segment(&entry.node_id, is_index) {
            #[cfg(feature = "test-support")]
            probe.event(EmitProbeEvent::ReadIndexWork(1 + entry.node_id.path.len()));
            entry.node_id = structural(&entry.node_id)?;
        }
    }
    Ok(())
}

/// FR-354 "Reading": each held extension definition that an `extension` node
/// of the package names, under its `DefinitionRef`, with exactly its two
/// FR-467 members. Reader input only; no package byte depends on it.
fn supply_extension_definitions(
    evidence: &mut CheckedPackageEvidence,
    graph: &CheckedGraph,
    order: &[&Candidate<'_>],
) -> Result<(), EmitRefusal> {
    for (selection, definition) in graph
        .extension_selections()
        .iter()
        .zip(graph.extension_definitions())
    {
        let named = order.iter().any(|candidate| {
            matches!(
                candidate.node.body(),
                BodyTerm::Extension(extension) if extension.definition() == selection
            )
        });
        if named {
            evidence
                .insert_extension_definition(
                    CheckedArtifactRef {
                        authority: selection.authority().into(),
                        identity: selection.identity().into(),
                    },
                    definition.clone(),
                )
                .map_err(encoding)?;
        }
    }
    Ok(())
}

/// The evidence IR's reader needs to read this emission back: each of the
/// lock's required features, declared as supported.
fn own_evidence(lock: &CheckedPackageLockV2) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    for feature in &lock.required_features {
        evidence.support_feature(feature.clone());
    }
    evidence
}

mod model_correspondence;
mod model_relation_requirements;
mod probabilistic;
mod selected_rows;
mod type_invariants;
mod value_validity_requirements;

#[cfg(test)]
pub(crate) mod tests;

mod clock_selection;
pub(crate) mod equality_reader;
/// ADR-014 §4 (TC-440): FSL's extent classification agrees with
/// IR's `requires-bound` at the pinned IR revision.
#[cfg(test)]
mod extent_agreement;
pub use clock_selection::{
    clock_kind, is_model_binding_name, profile_clock_kind, ClockSelectionCause,
    ClockSelectionDeclaration, ClockSelectionRefusal,
};
pub(crate) mod body_locations;
mod id_map;
mod identity_rows;
mod location_paths;
mod original_roots;
mod source_operation;
mod use_budget;
pub use source_operation::SourceEmissionOperation;
mod use_locations;
use use_budget::source_use_refusal;
pub use use_budget::UseEmissionBudget;
pub(crate) use use_locations::{
    heap_order as order_metadata, reserve_slot as reserve_metadata_slot, UseProducerBudget,
};
mod monitor_plan;
pub(crate) mod protocol_locations;
pub use monitor_plan::{declaration_less_function_id, emit_monitor_plan_over, MonitorPlanWire};
mod reference_sets;
mod timed_order;
pub use timed_order::OrderFault as TimedOrderFault;

/// The collection layer of a source operation parameter whose multiplicity is
/// not exactly one value (FR-789 "Rendering"): the kind its ordering and
/// uniqueness spell and its bounds, so a reader rebuilds the multiplicity the
/// rendering of the element type does not carry. A single-valued parameter has
/// no layer.
fn collection_layers(
    multiplicity: &fsl_semantics::model::domain_package::Multiplicity,
) -> Vec<filament_contract_model::SelectedClockCollectionLayer> {
    if multiplicity.lower == 1 && multiplicity.upper == Some(1) {
        return Vec::new();
    }
    let kind = match (multiplicity.ordered, multiplicity.unique) {
        (true, false) => "sequence",
        (false, true) => "set",
        (true, true) => "ordered_set",
        (false, false) => "bag",
    };
    vec![filament_contract_model::SelectedClockCollectionLayer {
        kind: kind.into(),
        minimum: multiplicity.lower.to_string().into(),
        maximum: multiplicity
            .upper
            .map_or_else(|| "unbounded".into(), |upper| upper.to_string().into()),
    }]
}

/// FSpec FR-322 "Timed-model nodes" and "Every node has one or more exact
/// source occurrences": derived timed nodes of equal content are one node, so
/// two declarations that write one body (two `time` declarations of one kind
/// and unit, or `urgent when` over one predicate) are one node with one
/// occurrence per declaration. A repeated id is merged only when the nodes are
/// derived (no declaration) and equal apart from `occurrences`; any other
/// repeat is a producer disagreement. The kept node's entries are numbered per
/// role in ascending (source identity, start, end) order, as the urgency path
/// orders its declarations.
pub(crate) fn merge_equal_timed_nodes(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut [CheckedSourceMapEntry],
) -> Result<(), EmitRefusal> {
    let mut first_at: BTreeMap<CheckedNodeId, usize> = BTreeMap::new();
    let mut repeated: BTreeSet<CheckedNodeId> = BTreeSet::new();
    for (at, node) in nodes.iter().enumerate() {
        if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::TimedModel) {
            continue;
        }
        match first_at.get(&node.node_id) {
            None => {
                first_at.insert(node.node_id.clone(), at);
            }
            Some(&held) => {
                let mut left = nodes[held].clone();
                let mut right = node.clone();
                left.occurrences.clear();
                right.occurrences.clear();
                if left != right || node.declaration.is_some() {
                    return Err(EmitRefusal::TimedModelWriterInvariant(
                        "unequal or declared timed nodes share one id",
                    ));
                }
                repeated.insert(node.node_id.clone());
            }
        }
    }
    if repeated.is_empty() {
        return Ok(());
    }
    // Keep the first node of each repeated id; drop the equal later ones.
    let mut kept: BTreeSet<CheckedNodeId> = BTreeSet::new();
    nodes.retain(|node| !repeated.contains(&node.node_id) || kept.insert(node.node_id.clone()));
    for id in &repeated {
        let mut entries: Vec<&mut CheckedSourceMapEntry> = source_map
            .iter_mut()
            .filter(|entry| entry.node_id == *id)
            .collect();
        let order_key = |entry: &CheckedSourceMapEntry| {
            entry
                .regions
                .iter()
                .map(|region| (region.source.identity.clone(), region.start, region.end))
                .min()
        };
        entries.sort_by_cached_key(|entry| order_key(entry));
        let mut next: BTreeMap<&'static str, u64> = BTreeMap::new();
        let mut occurrences = Vec::with_capacity(entries.len());
        for entry in entries {
            let counter = next
                .entry(crate::checked_v2::role_spelling(&entry.role))
                .or_default();
            entry.ordinal = *counter;
            *counter += 1;
            occurrences.push(CheckedOccurrence {
                role: entry.role.clone(),
                ordinal: entry.ordinal,
            });
        }
        if let Some(node) = nodes.iter_mut().find(|node| node.node_id == *id) {
            node.occurrences = occurrences;
        }
    }
    Ok(())
}
