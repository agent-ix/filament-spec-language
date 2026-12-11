// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared package records used by the reader and writer paths.

use crate::EmittedPackage;
use alloc::{string::String, vec::Vec};
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    CheckedCapability, CheckedNodeId, CheckedNodeOwner, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedPackageEvidence, CheckedPackageHostAllocationFailed, CheckedPackageRefusal,
    CheckedPackageRefusalCode, CheckedRational, CheckedSourceMapEntry,
};
use filament_exact::Cancel;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, With};
use fsl_foundation::diagnostic::Locus;
use fsl_foundation::source::provenance::{InvalidProvenance, PackageSourceMap, RawSourceRef};
use fsl_foundation::Code;
use fsl_semantics::check::{AbstractionNodeRefusal, NodeTag};
use fsl_semantics::library::{LibraryName, LibraryRefusal};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// The declaration kind of a retained source identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EmissionIdentityKind {
    /// A declared temporal clause, excluding hyper body wrappers.
    Temporal,
    /// A state-graph claim.
    StateGraph,
    /// An assembled hyper claim.
    Hyper,
}

/// Identity-only metadata from one final emitted declaration.
#[derive(Clone)]
pub struct EmissionIdentity {
    pub(crate) kind: EmissionIdentityKind,
    pub(crate) over: Option<NodeKey>,
}

impl EmissionIdentity {
    #[implements("FR-621-AC-31")]
    pub(crate) fn new(kind: EmissionIdentityKind, over: Option<NodeKey>) -> Self {
        Self { kind, over }
    }

    /// The declaration's actual emitted `over` parameter identity, if any.
    #[implements("FR-621-AC-31")]
    pub fn over(&self) -> Option<&NodeKey> {
        self.over.as_ref()
    }
}

/// The FR-531 member facts retained for each source-object member while its
/// IR witness is reduced to name, target node and optionality. A source-object
/// identity row constructor needs these exact checked facts to write
/// `identities.json` without rebuilding member identity from display text.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectMemberFacts {
    /// The exact original declaration identity of the field.
    #[cfg(feature = "test-support")]
    pub original_member_identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) original_member_identity: Box<str>,
    /// The admitted member name.
    #[cfg(feature = "test-support")]
    pub admitted_name: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) admitted_name: Box<str>,
    /// The field's checked required/optional presence.
    #[cfg(feature = "test-support")]
    pub presence: filament_exact::Presence,
    #[cfg(not(feature = "test-support"))]
    pub(crate) presence: filament_exact::Presence,
    /// The field's checked original value type; `None` for a clock entry,
    /// which has no Exact value type.
    #[cfg(feature = "test-support")]
    pub value_type: Option<filament_exact::ValueType>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) value_type: Option<filament_exact::ValueType>,
}

/// One operation a source object type itself declares, as its FR-569
/// "Source-object identity rows" `operations` entry carries it. The IR row
/// type has no operations member, so these ride beside the rows, aligned
/// one-for-one with them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceObjectOperationFacts {
    /// The operation's source identity, `<type>::<operation>`.
    #[cfg(feature = "test-support")]
    pub identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) identity: Box<str>,
    /// Whether the operation is a query: it has a result and an empty effect.
    #[cfg(feature = "test-support")]
    pub query: bool,
    #[cfg(not(feature = "test-support"))]
    pub(crate) query: bool,
}

/// ADR-013 O-22: IR refused the artifact's contract version.
/// `unknown_wire`/`unsupported-wire`, naming the version IR read and the one
/// this reader admits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedWire {
    /// The `contract_version` IR read.
    #[cfg(feature = "test-support")]
    pub actual: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) actual: Box<str>,
}

impl CatalogCoded for UnsupportedWire {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("unknown_wire", "unsupported-wire")
    }

    /// The catalog row's payload: the actual selected wire and the expected
    /// one (FR-096).
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([
            ("actual", self.actual.to_string()),
            (
                "expected",
                filament_contract_model::CHECKED_PACKAGE_V2.to_owned(),
            ),
        ]))
    }
}

/// Why an admitted wire's `source_map` did not convert into a
/// [`PackageSourceMap`](fsl_foundation::source::provenance::PackageSourceMap).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceMapDefect {
    /// An admitted source-map node id could not become a structural key.
    #[error("source-map node id is not a structural key")]
    NodeId,
    /// A region, its source reference or the map itself refused.
    #[error(transparent)]
    Provenance(#[from] InvalidProvenance),
}

/// Why the reader could not admit the offered bytes (ADR-011 §4). Distinct
/// from a [`fsl_foundation::diagnostic::LimitExceeded`]: a refusal names a
/// defect in the input, never a resource ceiling (FR-322-AC-9).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum V2ReadRefusal {
    /// IR refused the contract version (ADR-013 O-22), located at the
    /// artifact's `/contract_version`.
    #[error("unsupported contract version {:?}", wire.actual)]
    UnsupportedVersion {
        /// The version IR read.
        wire: UnsupportedWire,
        /// `Locus::Artifact` at IR's pointer, `/contract_version`.
        locus: Box<Locus>,
    },
    /// Strict checked-package admission refused the wire.
    #[error("checked-package/v2 wire refused ({refusal:?})")]
    Envelope {
        /// Shared reader refusal.
        refusal: Box<CheckedPackageRefusal>,
        /// `Locus::Artifact` at IR's pointer; `None` when IR refused the
        /// bytes at no value (malformed JSON, non-canonical bytes).
        locus: Option<Box<Locus>>,
    },
    /// `library` refused the structural import view derived from an admitted
    /// package's declaration names and node identities.
    #[error(transparent)]
    Structural(Box<LibraryRefusal>),
    /// The admitted wire claims a different name from the source manifest.
    #[error("checked package name {actual:?} differs from selected library {expected}")]
    IdentityMismatch {
        /// The library identity requested by the import.
        expected: LibraryName,
        /// The name carried by the admitted wire.
        actual: Box<str>,
        /// The FR-001 artifact locus of the package name that disagreed.
        locus: Box<Locus>,
    },
    /// An admitted wire's `source_map` did not convert into the package
    /// source map (ADR-013 O-12).
    #[error("source map conversion failed: {0}")]
    SourceMap(#[from] SourceMapDefect),
    /// A broken invariant between IR's reader and this one (ADR-013 T-4).
    #[error("internal fault: {} broke {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// The host refused storage the strict reader had already admitted.
    #[error(
        "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
        .0.stage,
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(CheckedPackageHostAllocationFailed),
}

/// A native denial with the stage's original ceiling and attempted charge.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{limit}: {native}")]
pub struct NativeJoinLimitError {
    /// The native refusal, including its structural locus and admitted work.
    #[source]
    #[cfg(feature = "test-support")]
    pub native: crate::NativeJoinFailure,
    #[cfg(not(feature = "test-support"))]
    pub(crate) native: crate::NativeJoinFailure,
    /// The stage limit with its configured bound and attempted total.
    #[cfg(feature = "test-support")]
    pub limit: fsl_foundation::diagnostic::LimitExceeded,
    #[cfg(not(feature = "test-support"))]
    pub(crate) limit: fsl_foundation::diagnostic::LimitExceeded,
}

impl filament_semantic_value::catalog::CatalogCoded for NativeJoinLimitError {
    fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        self.limit.catalog_code()
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        self.limit.catalog_fields()
    }
}

/// One node the wire omits, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OmittedNode {
    /// The omitted node.
    #[cfg(feature = "test-support")]
    pub node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) node: CheckedNodeId,
    /// Why it is omitted.
    #[cfg(feature = "test-support")]
    pub cause: OmissionCause,
    #[cfg(not(feature = "test-support"))]
    pub(crate) cause: OmissionCause,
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
    #[error("per-protocol refusals require a protocol-results emission")]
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
    TimedOrder(#[source] OrderFault),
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
    MonitorBaseRefused(#[source] Box<V2ReadRefusal>),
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

impl From<filament_canonical::Error> for EmitRefusal {
    fn from(error: filament_canonical::Error) -> Self {
        match error {
            filament_canonical::Error::Limit(limit) => {
                Self::OutputLimit(fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::EmitOutputBytes,
                    limit.bound,
                    u128::from(limit.required).min(u128::from(limit.bound) + 1),
                ))
            }
            other => Self::Encoding {
                reason: other.to_string(),
            },
        }
    }
}

/// Why a request's clock selections, keyed by clock name, do not fit the
/// program's clock-bearing declarations (FR-640 "Behavior").
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ClockSelectionCause {
    /// A declaration needs a configuration and the selection has no member
    /// for its clock name.
    MissingClockSelection,
    /// A member names a clock no declaration taking its configuration from
    /// the selection writes.
    UnusedClockSelection,
    /// A member's `kind` is not the one a declaration's profile reads.
    ClockKindMismatch,
    /// A member is named `model-steps` or `model-time`, which bind a model
    /// subject's steps or time and are never a configurable clock role.
    ReservedClockName,
    /// A `timed` member's `unit` names no unit the program unit declares
    /// (FR-933).
    UnknownClockUnit,
    /// A `timed` member's `unit` is a unit of another dimension than `Time`
    /// (FR-933).
    ClockUnitDimension,
}

impl ClockSelectionCause {
    /// The cause tag the refusal's `details.cause` carries.
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::MissingClockSelection => "missing-clock-selection",
            Self::UnusedClockSelection => "unused-clock-selection",
            Self::ClockKindMismatch => "clock-kind-mismatch",
            Self::ReservedClockName => "reserved-clock-name",
            Self::UnknownClockUnit => "unknown-clock-unit",
            Self::ClockUnitDimension => "clock-unit-dimension",
        }
    }
}

/// The declaration a [`ClockSelectionRefusal`] is at fault for, when one
/// declaration is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockSelectionDeclaration {
    /// The declaration's authored name.
    #[cfg(feature = "test-support")]
    pub name: String,
    #[cfg(not(feature = "test-support"))]
    pub(crate) name: String,
    /// The declaration's temporal profile.
    #[cfg(feature = "test-support")]
    pub profile: TemporalProfile,
    #[cfg(not(feature = "test-support"))]
    pub(crate) profile: TemporalProfile,
}

/// FR-640: a clock selection keyed by clock name that does not fit the
/// program. The message names the clock and the `clocks` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockSelectionRefusal {
    /// Why the selection does not fit.
    #[cfg(feature = "test-support")]
    pub cause: ClockSelectionCause,
    #[cfg(not(feature = "test-support"))]
    pub(crate) cause: ClockSelectionCause,
    /// The clock name at fault.
    #[cfg(feature = "test-support")]
    pub clock: String,
    #[cfg(not(feature = "test-support"))]
    pub(crate) clock: String,
    /// The one declaration at fault, for a missing or mismatched selection.
    #[cfg(feature = "test-support")]
    pub declaration: Option<ClockSelectionDeclaration>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) declaration: Option<ClockSelectionDeclaration>,
    /// The kind of the supplied configuration, for a mismatch.
    #[cfg(feature = "test-support")]
    pub supplied: Option<&'static str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) supplied: Option<&'static str>,
    /// The configured unit, for an unknown or non-time unit.
    #[cfg(feature = "test-support")]
    pub unit: Option<String>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) unit: Option<String>,
}

impl core::fmt::Display for ClockSelectionRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let clock = &self.clock;
        let declaration = self.declaration.as_ref();
        let name = declaration.map_or("a temporal declaration", |at| at.name.as_str());
        let profile = declaration.map_or("its profile", |at| at.profile.identity());
        match self.cause {
            ClockSelectionCause::MissingClockSelection => write!(
                f,
                "clock \"{clock}\" used by {name} under {profile} has no configuration; \
                 add \"{clock}\" to the request's clocks member"
            ),
            ClockSelectionCause::UnusedClockSelection => write!(
                f,
                "the clocks member \"{clock}\" names a clock no temporal declaration uses"
            ),
            ClockSelectionCause::ClockKindMismatch => {
                let expected = declaration
                    .and_then(|at| match at.profile {
                        TemporalProfile::EventPositionFalseExtension => Some("event_position"),
                        TemporalProfile::FixedSampleFalseExtension => Some("fixed_sample"),
                        TemporalProfile::TimestampedEventFiniteWindow => Some("timestamped_event"),
                        TemporalProfile::Timed => Some("timed"),
                        TemporalProfile::InfiniteTrace => None,
                    })
                    .unwrap_or("no");
                let supplied = self.supplied.unwrap_or("different");
                write!(
                    f,
                    "clock \"{clock}\" is a {supplied} configuration but {name} uses \
                     {profile}, which needs {expected}"
                )
            }
            ClockSelectionCause::UnknownClockUnit => write!(
                f,
                "clock \"{clock}\" used by {name} under {profile} names the unit \"{}\", \
                 which the program unit does not declare",
                self.unit.as_deref().unwrap_or("")
            ),
            ClockSelectionCause::ClockUnitDimension => write!(
                f,
                "clock \"{clock}\" used by {name} under {profile} names the unit \"{}\", \
                 which is not a unit of the dimension Time",
                self.unit.as_deref().unwrap_or("")
            ),
            ClockSelectionCause::ReservedClockName => write!(
                f,
                "clock \"{clock}\" is a model binding name; a trace-subject clock role \
                 cannot be named model-steps or model-time, and a model subject's binding \
                 comes from the model"
            ),
        }
    }
}

/// Why an order key cannot be built.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum OrderFault {
    /// A reference names no node of the graph.
    #[error("an ordered timed member references a node the graph does not hold")]
    Dangling,
    /// A member node has no source region.
    #[error("an ordered timed member has no source region")]
    Unlocated,
    /// A node's body is not the closed form its key reads.
    #[error("an ordered timed member's body is not its closed form")]
    Malformed,
    /// Two members of one aggregate have one order key.
    #[error("two members of a timed aggregate have one order key")]
    EqualKeys,
}

/// has no `MemberId`; only model records carry one.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceRecordRow {
    /// The record declaration's emitted `composite_type` node.
    #[cfg(feature = "test-support")]
    pub structural_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) structural_node: CheckedNodeId,
    /// Authority of the selected raw source.
    #[cfg(feature = "test-support")]
    pub source_authority: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) source_authority: Box<str>,
    /// Identity of the selected raw source.
    #[cfg(feature = "test-support")]
    pub source_identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) source_identity: Box<str>,
    /// Original qualified declaration segments in that source.
    #[cfg(feature = "test-support")]
    pub qualified_declaration: Vec<Box<str>>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) qualified_declaration: Vec<Box<str>>,
    /// The checked declaration's key, which every `ValueType::Composite` of
    /// the record carries.
    #[cfg(feature = "test-support")]
    pub record_key: NodeKey,
    #[cfg(not(feature = "test-support"))]
    pub(crate) record_key: NodeKey,
    /// Every member in declaration order, unselected members included.
    #[cfg(feature = "test-support")]
    pub members: Vec<SelectedSourceRecordMemberRow>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) members: Vec<SelectedSourceRecordMemberRow>,
}

/// One member of a [`SelectedSourceRecordRow`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceRecordMemberRow {
    /// The declared field name, read from the checked declaration.
    #[cfg(feature = "test-support")]
    pub original_member_identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) original_member_identity: Box<str>,
    /// The record node's binding name, read from the emitted node.
    #[cfg(feature = "test-support")]
    pub admitted_name: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) admitted_name: Box<str>,
    /// The declared presence, never inferred from an `Option` type.
    #[cfg(feature = "test-support")]
    pub presence: filament_exact::Presence,
    #[cfg(not(feature = "test-support"))]
    pub(crate) presence: filament_exact::Presence,
    /// The emitted type node the binding references; `None` for a clock
    /// entry, which has no node (FR-367 "Member entries").
    #[cfg(feature = "test-support")]
    pub type_node: Option<CheckedNodeId>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) type_node: Option<CheckedNodeId>,
    /// The checked field type after presence handling; `None` exactly for a
    /// clock entry.
    #[cfg(feature = "test-support")]
    pub value_type: Option<filament_exact::ValueType>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) value_type: Option<filament_exact::ValueType>,
    /// The FSpec FR-789 rendering of a clock entry's type; `None` for a data
    /// entry.
    #[cfg(feature = "test-support")]
    pub member_type: Option<Box<str>>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) member_type: Option<Box<str>>,
    /// The collection layers of a clock entry, outermost first.
    #[cfg(feature = "test-support")]
    pub collections: Vec<filament_contract_model::SelectedClockCollectionLayer>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) collections: Vec<filament_contract_model::SelectedClockCollectionLayer>,
}

/// anonymous, so the row has a node and no declaration or source owner.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedSourceCollectionRow {
    /// The collection type's emitted node: the `collection_bounds` domain of a
    /// bounded collection, otherwise the collection composite node itself.
    #[cfg(feature = "test-support")]
    pub structural_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) structural_node: CheckedNodeId,
    /// The emitted collection composite node holding the element reference.
    #[cfg(feature = "test-support")]
    pub base_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) base_node: CheckedNodeId,
    /// The emitted element type node the base references; a map's value
    /// type node.
    #[cfg(feature = "test-support")]
    pub element_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) element_node: CheckedNodeId,
    /// A map's emitted key type node, which the base references before the
    /// value; `None` for every other collection.
    #[cfg(feature = "test-support")]
    pub key_node: Option<CheckedNodeId>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) key_node: Option<CheckedNodeId>,
    /// The checker's `ValueType::Collection` or `ValueType::Map`, kind,
    /// element and bound included.
    #[cfg(feature = "test-support")]
    pub value_type: filament_exact::ValueType,
    #[cfg(not(feature = "test-support"))]
    pub(crate) value_type: filament_exact::ValueType,
}

/// the id exists.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClauseRef {
    /// The emitted clause node.
    #[cfg(feature = "test-support")]
    pub declaration: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) declaration: CheckedNodeId,
    /// The claim occurrence ordinal of this declaration.
    #[cfg(feature = "test-support")]
    pub occurrence: u64,
    #[cfg(not(feature = "test-support"))]
    pub(crate) occurrence: u64,
    /// The position of the clause in the checked graph's temporal clauses.
    #[cfg(feature = "test-support")]
    pub clause: usize,
    #[cfg(not(feature = "test-support"))]
    pub(crate) clause: usize,
}

/// The temporal rows of an emission, exactly as written (FR-337, FR-515).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TemporalRows {
    pub(crate) clauses: Vec<TemporalClauseRef>,
    pub(crate) profile_selections: Vec<filament_contract_model::CheckedSelection>,
    pub(crate) bindings: Vec<filament_contract_model::TemporalBinding>,
}

/// "Authentication").
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TemporalBindingRows {
    pub(crate) rows: Vec<(NodeKey, filament_contract_model::TemporalBinding)>,
    pub(crate) declarations: Vec<(NodeKey, u64, filament_contract_model::CheckedNodeId)>,
}

/// One model-owned enum (a variant type of a selected domain model)'s checked
/// variant shape, joined to the final emitted declaration and case nodes
/// (FR-092 "Model enum shape rows"). It carries the checker's
/// [`filament_exact::EnumShape`] and each case's [`filament_exact::VariantId`] with
/// the original model identities, and derives no variant from a node key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumShapeRow {
    /// The variant type declaration's emitted node.
    #[cfg(feature = "test-support")]
    pub structural_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) structural_node: CheckedNodeId,
    /// The checked declaration's key, which every enum type of it carries.
    #[cfg(feature = "test-support")]
    pub node_key: NodeKey,
    #[cfg(not(feature = "test-support"))]
    pub(crate) node_key: NodeKey,
    /// The selected domain model document.
    #[cfg(feature = "test-support")]
    pub selected_document: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) selected_document: Box<str>,
    /// The declaration's original IR identity in that document.
    #[cfg(feature = "test-support")]
    pub original_identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) original_identity: Box<str>,
    /// The checked shape: the ordered flag and the canonical variant sequence.
    #[cfg(feature = "test-support")]
    pub shape: filament_exact::EnumShape,
    #[cfg(not(feature = "test-support"))]
    pub(crate) shape: filament_exact::EnumShape,
    /// Every case in the shape's canonical order.
    #[cfg(feature = "test-support")]
    pub cases: Vec<SelectedModelEnumShapeCaseRow>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) cases: Vec<SelectedModelEnumShapeCaseRow>,
}

/// One case of a [`SelectedModelEnumShapeRow`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectedModelEnumShapeCaseRow {
    /// The selected case label.
    #[cfg(feature = "test-support")]
    pub case: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) case: Box<str>,
    /// The case's emitted member node.
    #[cfg(feature = "test-support")]
    pub structural_node: CheckedNodeId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) structural_node: CheckedNodeId,
    /// The case's checked member key.
    #[cfg(feature = "test-support")]
    pub member_key: NodeKey,
    #[cfg(not(feature = "test-support"))]
    pub(crate) member_key: NodeKey,
    /// The case's original IR identity in the selected document.
    #[cfg(feature = "test-support")]
    pub member_original_identity: Box<str>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) member_original_identity: Box<str>,
    /// The checked variant the shape holds at this case's rank.
    #[cfg(feature = "test-support")]
    pub variant: filament_exact::VariantId,
    #[cfg(not(feature = "test-support"))]
    pub(crate) variant: filament_exact::VariantId,
}

/// One clock configuration selected for an exact checked temporal declaration
/// or quantified hyper trace. The emitter obtains the clock name and
/// structural declaration identity from the checked graph; this selection
/// supplies only the independent typed clock configuration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TemporalClockSelection {
    /// The exact source document containing the checked declaration.
    #[cfg(feature = "test-support")]
    pub source: fsl_foundation::source::provenance::RawSourceRef,
    #[cfg(not(feature = "test-support"))]
    pub(crate) source: fsl_foundation::source::provenance::RawSourceRef,
    /// The declaration's exact half-open source byte span.
    #[cfg(feature = "test-support")]
    pub declaration_span: fsl_foundation::Span,
    #[cfg(not(feature = "test-support"))]
    pub(crate) declaration_span: fsl_foundation::Span,
    /// The independently selected typed clock configuration.
    #[cfg(feature = "test-support")]
    pub clock: filament_contract_model::ClockConfiguration,
    #[cfg(not(feature = "test-support"))]
    pub(crate) clock: filament_contract_model::ClockConfiguration,
    /// The selected temporal definition identity. Emission requires it to
    /// equal the declaration's `temporal_profile` law, which the lock's
    /// `profile_selections` row names (FSpec FR-322 "Temporal clock
    /// bindings"); the wire carries no second copy.
    #[cfg(feature = "test-support")]
    pub definition: filament_contract_model::CheckedArtifactRef,
    #[cfg(not(feature = "test-support"))]
    pub(crate) definition: filament_contract_model::CheckedArtifactRef,
    /// The quantified hyper trace this model-derived selection serves.
    /// Configurable clock-role selections are unscoped.
    #[cfg(feature = "test-support")]
    pub trace: Option<Box<str>>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) trace: Option<Box<str>>,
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
    pub(crate) identity_row_selection: IdentityRowSelection,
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

/// final checked id. These rows do not claim that the IR reader admits them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityFactWitnessRow {
    pub(crate) application: NodeKey,
    pub(crate) checked_application: CheckedNodeId,
    pub(crate) occurrence: CheckedOccurrence,
    pub(crate) source_map_entry: CheckedSourceMapEntry,
    pub(crate) structural_key: NodeKey,
    pub(crate) structural_node: CheckedNodeId,
    pub(crate) owner: Option<CheckedNodeOwner>,
    pub(crate) value_type: Option<filament_exact::ValueType>,
    pub(crate) fact: EqualityFactWitness,
    // Derived eligibility in this final emission, not an admission claim. It
    // avoids building a temporary identity index in the budgeted row adapter.
    pub(crate) selected_for_emission: bool,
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

/// and exact occurrence. This is in-memory producer data, not wire data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EqualityProducerEmissionRow {
    pub(crate) application: NodeKey,
    pub(crate) checked_node: CheckedNodeId,
    pub(crate) occurrence: CheckedOccurrence,
    pub(crate) location: filament_exact::Location,
    pub(crate) source_map_entry: CheckedSourceMapEntry,
    pub(crate) producer_identity: fsl_semantics::check::EqualityProducerIdentity,
    pub(crate) producer_data: fsl_semantics::check::EqualityProducerData,
}

/// package remembers its emission (QSL-2894).
#[derive(Clone, Debug)]
#[doc(hidden)]
pub struct RetainedNodes {
    /// The number of nodes the bytes write.
    pub(crate) node_count: usize,
    /// Each `function` node's id exactly as the bytes spell it (operand-slot
    /// segments) and its recorded `check_mode` spelling, in node order.
    pub(crate) function_modes: Arc<[(CheckedNodeId, Option<&'static str>)]>,
}

impl RetainedNodes {
    /// The retained checked function modes in package graph order.
    pub fn function_modes(
        &self,
    ) -> &[(filament_contract_model::CheckedNodeId, Option<&'static str>)] {
        &self.function_modes
    }
}

#[derive(Clone, Debug, Default)]
#[doc(hidden)]
pub struct IdentityRowSelection {
    pub(crate) declarations: Vec<usize>,
    pub(crate) fields: Vec<usize>,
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
            | Self::UseLocationSizeOverflow { .. } => Code::ResourceExhausted,
            Self::UseLocationInvariant { .. }
            | Self::SourceUseOwnerRequired
            | Self::SourceUseContextChanged
            | Self::SourceUseOwnerPoisoned => Code::RuntimeInvariant,
            Self::UseLocationLimit { .. } => Code::StageLimitExceeded,
            Self::ProbabilisticModelNotEmitted { .. } => Code::UnsupportedConstruct,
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
            Self::ProbabilisticModelNotEmitted { .. } => Some("not-yet-implemented"),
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
            Self::UseLocationAllocation { .. } | Self::UseLocationEntryAllocation { .. } => {
                Some("allocation-failed")
            }
            Self::UseLocationSizeOverflow { .. } => Some("size-overflow"),
            Self::UseLocationInvariant { .. }
            | Self::SourceUseOwnerRequired
            | Self::SourceUseContextChanged
            | Self::SourceUseOwnerPoisoned => None,
        }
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
            .field(
                "temporal_binding_row_count",
                &temporal_binding_rows.declarations.len(),
            )
            .field("temporal_rows", temporal_rows)
            .finish()
    }
}

impl std::fmt::Debug for Emission {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        scoped(f, self)
    }
}

/// Maps IR's closed I04 refusal-code vocabulary onto this crate's own FR-010
/// codes. Exhaustive on purpose: a new IR variant must be triaged here
/// rather than silently falling into a catch-all bucket. A contract-version
/// refusal is `unknown_wire` (ADR-013 O-22). Non-canonical bytes are the
/// native catalog's own `noncanonical_wire` (FSpec FR-271, FR-056), shared
/// with intake's refusal of a model document number with no exact RFC 8785
/// spelling. Every other envelope-shape code (malformed wire, duplicate or
/// unknown member) collapses to the crate's own
/// pre-existing `Code::InvalidPackage`, exactly as `UnsupportedNodeTag`
/// already does -- no per-IR-variant `Code` is minted to mirror IR's own
/// closed vocabulary (team decision, no-copy rule). IR's full
/// `CheckedPackageRefusal` (code, loci, cause, locus) is still carried
/// whole in [`V2ReadRefusal::Envelope`] for callers that want more than
/// this coarse `Code`.
///
#[must_use]
pub(crate) fn checked_package_refusal_code(code: CheckedPackageRefusalCode) -> Code {
    match code {
        CheckedPackageRefusalCode::UnknownContractVersion => Code::UnknownWire,
        CheckedPackageRefusalCode::NoncanonicalWire => Code::NoncanonicalWire,
        CheckedPackageRefusalCode::MalformedWire
        | CheckedPackageRefusalCode::DuplicateMember
        | CheckedPackageRefusalCode::UnknownMember
        | CheckedPackageRefusalCode::UnsupportedNodeTag
        | CheckedPackageRefusalCode::InvalidSemanticGraph
        | CheckedPackageRefusalCode::InvalidPackage => Code::InvalidPackage,
        CheckedPackageRefusalCode::UnknownRequiredCapability => Code::UnknownRequiredFeature,
        CheckedPackageRefusalCode::InvalidSourceMap => Code::InvalidSourceMap,
        CheckedPackageRefusalCode::MissingDeclaration => Code::MissingDeclaration,
        CheckedPackageRefusalCode::AmbiguousDeclaration => Code::AmbiguousDeclaration,
        CheckedPackageRefusalCode::InvalidModelBinding => Code::InvalidModelBinding,
        CheckedPackageRefusalCode::IllTyped => Code::IllTyped,
        CheckedPackageRefusalCode::WrongSnapshot => Code::WrongSnapshot,
        CheckedPackageRefusalCode::MissingImport => Code::MissingImport,
        CheckedPackageRefusalCode::UnknownProfile => Code::UnknownProfile,
        CheckedPackageRefusalCode::UnsupportedConstruct => Code::UnsupportedConstruct,
        CheckedPackageRefusalCode::InvalidTimedModel => Code::InvalidTimedModel,
    }
}

impl V2ReadRefusal {
    /// The FR-010 stable code.
    pub fn code(&self) -> Code {
        match self {
            Self::UnsupportedVersion { .. } => Code::UnknownWire,
            Self::Envelope { refusal, .. } => checked_package_refusal_code(refusal.code),
            Self::Structural(refusal) => refusal.code(),
            Self::IdentityMismatch { .. } => Code::InvalidPackage,
            Self::SourceMap(_) => Code::InvalidSourceMap,
            Self::Fault(_) | Self::HostAllocationFailed(_) => Code::RuntimeInvariant,
        }
    }

    /// Where in the artifact the refusal was raised (FR-096). `None` for an
    /// IR refusal at no value and for structural/source-map refusals raised
    /// after the native artifact read.
    pub fn locus(&self) -> Option<&Locus> {
        match self {
            Self::UnsupportedVersion { locus, .. } => Some(locus),
            Self::Envelope { locus, .. } => locus.as_deref(),
            Self::IdentityMismatch { locus, .. } => Some(locus),
            Self::Structural(_)
            | Self::SourceMap(_)
            | Self::Fault(_)
            | Self::HostAllocationFailed(_) => None,
        }
    }

    /// The O-17 record of an unsupported contract version: code
    /// `unknown_wire`/`unsupported-wire`, the `actual` and `expected`
    /// versions, and its locus. `None` for every other refusal, whose
    /// catalog mapping is IR conformance work (ADR-013 O-17).
    #[cfg(any(test, feature = "test-support"))]
    pub fn unsupported_wire_record(&self) -> Option<fsl_foundation::diagnostic::RefusalRecord> {
        match self {
            Self::UnsupportedVersion { wire, locus } => {
                fsl_foundation::diagnostic::refusal_record(wire, Some((**locus).clone()))
            }
            _ => None,
        }
    }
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

impl TemporalBindingRows {
    /// The retained checked clause keys, occurrence ordinals and emitted
    /// declaration identities, borrowed in their original row order.
    ///
    /// Callers with an explicit work allowance can charge each comparison
    /// before searching, without copying or reconstructing this table.
    pub fn declaration_rows(&self) -> &[(NodeKey, u64, filament_contract_model::CheckedNodeId)] {
        &self.declarations
    }

    /// The exact retained temporal binding rows in their original order.
    pub fn rows(&self) -> &[(NodeKey, filament_contract_model::TemporalBinding)] {
        &self.rows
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

impl EqualityFactWitnessRow {
    /// Whether this original equality fact belongs to the final emitted node set.
    pub fn selected_for_emission(&self) -> bool {
        self.selected_for_emission
    }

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
