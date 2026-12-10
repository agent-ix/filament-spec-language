// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared package records used by the reader and writer paths.

use alloc::{string::String, vec::Vec};
use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    CheckedNodeId, CheckedOccurrenceRole, CheckedPackageHostAllocationFailed, CheckedPackageRefusal,
};
use filament_exact::Cancel;
use filament_exact::NodeKey;
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::diagnostic::Locus;
use fsl_foundation::source::provenance::InvalidProvenance;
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

/// ADR-013 O-22: IR refused the artifact's contract version.
/// `unknown_wire`/`unsupported-wire`, naming the version IR read and the one
/// this reader admits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedWire {
    /// The `contract_version` IR read.
    pub actual: Box<str>,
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
    pub native: crate::NativeJoinFailure,
    /// The stage limit with its configured bound and attempted total.
    pub limit: fsl_foundation::diagnostic::LimitExceeded,
}

/// One source preparation and its later emissions share this original owner.
/// Its implementation lives with the package writer.
pub struct UseEmissionBudget {
    pub(crate) ledger: filament_contract_model::NativeJoinBudget,
    pub(crate) cancel: Cancel,
    pub(crate) first_denial: Option<fsl_semantics::check::SourceUseLocus>,
    pub(crate) prepared_graph: Option<fsl_semantics::check::SourceUseIdentity>,
    pub(crate) retention_grant: Option<Arc<Mutex<UseEmissionBudget>>>,
}

impl UseEmissionBudget {
    #[implements("FR-531-AC-68")]
    /// Create the caller's original allowance and share its cancellation identity.
    /// This owner is created before source capture and moved into prepared linking.
    pub fn new(limits: crate::EmitLimits, cancel: &Cancel) -> Self {
        Self {
            ledger: filament_contract_model::NativeJoinBudget::new(
                limits.use_location_work_units,
                limits.use_location_storage,
            ),
            cancel: cancel.clone(),
            first_denial: None,
            prepared_graph: None,
            retention_grant: None,
        }
    }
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
    MonitorBaseRefused(#[source] Box<crate::read::V2ReadRefusal>),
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
    pub const fn as_str(self) -> &'static str {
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
    pub name: String,
    /// The declaration's temporal profile.
    pub profile: TemporalProfile,
}

/// FR-640: a clock selection keyed by clock name that does not fit the
/// program. The message names the clock and the `clocks` member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockSelectionRefusal {
    /// Why the selection does not fit.
    pub cause: ClockSelectionCause,
    /// The clock name at fault.
    pub clock: String,
    /// The one declaration at fault, for a missing or mismatched selection.
    pub declaration: Option<ClockSelectionDeclaration>,
    /// The kind of the supplied configuration, for a mismatch.
    pub supplied: Option<&'static str>,
    /// The configured unit, for an unknown or non-time unit.
    pub unit: Option<String>,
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
