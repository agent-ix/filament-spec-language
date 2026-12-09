// SPDX-License-Identifier: AGPL-3.0-or-later
//! The I2 reader for admitted checked-package/v2 bytes (FSpec FR-322).
//!
//! Contract IR parses and validates the envelope, graph, lock, source map
//! and diagnostics. This layer checks the requested library name against the
//! admitted package name, projects its structural node identities into
//! `NodeKey`, and constructs the import view and package source map. It
//! returns staged refusals with IR's loci and the caller's exact limits.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_contract_model::{
    read_checked_package, CheckedOccurrenceRole, CheckedPackageDispatchResult,
    CheckedPackageEvidence, CheckedPackageIncomplete, CheckedPackageLimit,
    CheckedPackageReadLimits, CheckedPackageRefusal, CheckedPackageRefusalCode, CheckedPackageV2,
    CheckedSourceMapEntry, CheckedSourceRef, CheckedSourceRegion, CHECKED_PACKAGE_V2,
};

use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::node_table::{scoped, DebugTable, DebugWith, With};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::{
    Code, JsonPointer, LimitExceeded, Locus, RefusalRecord, StageFailure, Staged,
};
use fsl_foundation::source::provenance::{
    InvalidProvenance, PackageSourceMap, RawSourceRef, SourceRegion,
};
use fsl_foundation::{Setting, SettingLimits, DEFAULT_I2_READ_STORAGE_BYTES};
use fsl_semantics::check::wire_id::{WireGraph, WireIdError};
use fsl_semantics::library::{ImportView, LibraryName, LibraryPackage, LibraryRefusal};
use fsl_semantics::model::intake::ModelPackageInput;

use crate::checked::{CheckedPackage, EmitLimits};
use crate::emit::{emit, Emission, EmitRefusal, TemporalClockSelection};
use filament_exact::{NodeKey, Origin, Role};

mod clause_root;
mod hybrid;
mod hyper_root;
mod model_correspondence;
mod schedulability_root;
mod state_graph_root;
mod terminal;
#[cfg(test)]
pub(crate) mod tests;
mod timed_model;

pub(crate) use clause_root::emitted_identity as emitted_clause_identity;
pub(crate) use clause_root::resolve_clause_root_base;
pub use clause_root::{clause_roots, resolve_clause_root, ClauseRoot, ClauseRootUnresolved};
#[cfg(test)]
pub(crate) use hybrid::value_type_of as hybrid_value_type_of;
pub(crate) use hybrid::{
    decimal_range_type, decimal_range_type_using, float_rounding_type, float_rounding_type_using,
};
pub use hybrid::{read_hybrids, HybridRead, HybridReadError, ReadHybridClaim, ReadHybridModel};
pub(crate) use hyper_root::{
    emitted_identity as emitted_hyper_identity, emitted_wrapper as emitted_hyper_wrapper,
};
pub use hyper_root::{hyper_roots, resolve_hyper_root, HyperRoot, HyperRootUnresolved};
pub use schedulability_root::{
    resolve_schedulability_root, schedulability_roots, SchedulabilityRoot,
};
pub(crate) use state_graph_root::emitted_identity as emitted_state_graph_identity;
pub use state_graph_root::{
    resolve_state_graph_root, state_graph_roots, StateGraphKind, StateGraphRoot,
};
pub use terminal::{
    read_terminal, read_terminals, resolve_terminals, PackageTerminal, PackageTerminalDeclaration,
    ReadTerminal, ReadTerminalDeclaration, TerminalResolveRefusal,
};
pub(crate) use timed_model::ClockPlaces;
pub use timed_model::{
    CheckedClockConstraint, CheckedClockGuard, CheckedClockPlace, CheckedClockReset,
    CheckedConstraintTarget, CheckedGuardPart, CheckedGuardQuantifier, CheckedResetTarget,
    CheckedTimeInvariant, CheckedTimeSource, CheckedTimeSourceKind, CheckedTimedModel,
    CheckedUrgency, ClockComparison, ClockPathStep, ResolvedClockPathStep, TimedLiteralTypes,
    TimedModelError, TimedNodeMetadata,
};

/// A test's view of one [`read_checked_package_v2`] outcome, T-4's
/// `Result` unpacked so a test matches every arm by pattern.
#[cfg(test)]
#[derive(Debug, Eq, PartialEq)]
pub(crate) enum Read {
    /// The read admitted the bytes.
    Verified {
        /// See [`V2Read::package`].
        package: ImportView,
        /// See [`V2Read::source_map`].
        source_map: PackageSourceMap,
        /// See [`V2Read::effective_limits`].
        effective_limits: V2ReadLimits,
        /// The complete IR-admitted graph retained by the reader.
        admitted: Arc<CheckedPackageV2>,
        /// Typed timed-model projections reconstructed from the admitted graph.
        timed_models: Vec<CheckedTimedModel>,
    },
    /// `StageFailure::Refused`.
    Refused(V2ReadRefusal),
    /// `StageFailure::Limit`.
    Limit(LimitExceeded),
    /// `StageFailure::Cancelled`.
    Cancelled(filament_exact::CancelCause),
    /// `StageFailure::Fault`.
    Fault(filament_semantic_value::catalog::InternalFault),
}

/// [`read_checked_package_v2`], viewed as a [`Read`].
#[cfg(test)]
pub(crate) fn read_v2(
    bytes: &[u8],
    identity: LibraryName,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
) -> Read {
    match read_checked_package_v2(bytes, identity, limits, evidence) {
        Ok(staged) => {
            let V2Read {
                package,
                source_map,
                effective_limits,
                admitted,
                timed_models,
            } = staged.into_value();
            Read::Verified {
                package,
                source_map,
                effective_limits,
                admitted,
                timed_models,
            }
        }
        Err(StageFailure::Refused(refusal)) => Read::Refused(refusal),
        Err(StageFailure::RefusedWithPayload(refusal, _)) => Read::Refused(*refusal),
        Err(StageFailure::Limit(limit)) => Read::Limit(limit),
        Err(StageFailure::LimitWithPayload(limit, _)) => Read::Limit(limit),
        Err(StageFailure::Cancelled(cause)) => Read::Cancelled(cause),
        Err(StageFailure::Fault(fault)) => Read::Fault(fault),
    }
}

/// Every ceiling of one `read_checked_package_v2` call (see the module
/// doc's "Ceilings" section). Each field is used exactly as the caller
/// supplies it: an implementation ceiling is not a domain bound (NFR-001).
/// There is no depth ceiling (FR-264). Every field is named by its `i2.*`
/// setting (FR-255). The type has no `Default`: the
/// native-join storage ceiling is the caller's to state (FR-531, FR-358), so
/// [`Self::bounded`] takes it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct V2ReadLimits {
    /// Offered bytes, checked here and handed to IR as its `bytes`
    /// (`i2.input_bytes`). Defaults to 16 MiB.
    pub artifact_bytes: usize,
    /// IR's semantic-graph node ceiling (`i2.nodes`).
    pub nodes: u64,
    /// IR's graph dependency-edge ceiling (`i2.edges`).
    pub edges: u64,
    /// IR's combined semantic-occurrence and source-map-entry ceiling
    /// (`i2.occurrences`).
    pub occurrences: u64,
    /// IR's diagnostic-entry ceiling (`i2.diagnostics`).
    pub diagnostics: u64,
    /// IR's semantic-term validation-visit ceiling (`i2.work_units`). The
    /// native identity joins of one pass share this as their work ceiling.
    pub work: u64,
    /// The logical-storage ceiling the native identity joins of one pass
    /// share (FR-358): owned containers, rows, keys, handles and copied
    /// bytes, not allocator bytes and not [`Self::artifact_bytes`]. It is
    /// required and raised by `i2.native_join_storage`.
    pub storage: u64,
    /// Heap bytes requested by strict V2 reads (`i2.read_storage_bytes`).
    /// Defaults to the published 16 MiB when an outer caller uses
    /// [`Self::bounded`].
    pub read_storage_bytes: u64,
}

/// The finite work and logical-storage ceilings of one pass of native
/// identity joins (FR-358), for an outer entry that owns no reader limits.
/// The type has no `Default`: every constructor states both ceilings.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NativeJoinLimits {
    /// Native inspection and validation steps.
    pub work: u64,
    /// Logical ownership units: containers, rows, keys, handles and copied
    /// bytes.
    pub storage: u64,
}

impl NativeJoinLimits {
    /// The original configured ceilings of the caller's budget, including
    /// charges admitted before the current join.
    #[must_use]
    pub fn from_budget(budget: &filament_contract_model::NativeJoinBudget) -> Self {
        Self::new(budget.work_limit(), budget.storage_limit())
    }

    /// Map an exhausted native join using this pass's original ceilings and
    /// the budget's first unpaid charge. A bound retained by the owner refusal
    /// remains authoritative.
    /// Returns `None` for a non-budget error or a budget without a recorded
    /// unpaid charge. `native` and `budget` must come from the same pass.
    pub fn refusal(
        self,
        native: impl Into<crate::NativeJoinFailure>,
        budget: &filament_contract_model::NativeJoinBudget,
    ) -> Option<crate::NativeJoinLimitError> {
        let native = native.into();
        let setting = native.setting()?;
        let unpaid = budget.first_unpaid()?;
        let (bound, consumed) = match unpaid.kind {
            filament_contract_model::NativeJoinChargeKind::Work => {
                (self.work, budget.consumed().work)
            }
            filament_contract_model::NativeJoinChargeKind::Storage => {
                (self.storage, budget.consumed().storage)
            }
        };
        let bound = match native.native() {
            crate::NativeJoinFailure::Projection(error) => error.configured_bound.unwrap_or(bound),
            crate::NativeJoinFailure::Rows(error) => error.configured_bound().unwrap_or(bound),
            crate::NativeJoinFailure::Equality(_)
            | crate::NativeJoinFailure::Limit(_)
            | crate::NativeJoinFailure::SourceEnum(_)
            | crate::NativeJoinFailure::UnitDefinitions { .. }
            | crate::NativeJoinFailure::PopulationCatalog { .. } => bound,
        };
        let actual = u128::from(consumed).saturating_add(unpaid.amount);
        Some(crate::NativeJoinLimitError {
            native,
            limit: fsl_foundation::diagnostic::LimitExceeded::new(setting, bound, actual),
        })
    }

    /// Limits of `work` steps and `storage` units.
    #[must_use]
    pub const fn new(work: u64, storage: u64) -> Self {
        Self { work, storage }
    }

    /// A new budget of these limits for one pass. The pass entry calls this
    /// once and threads the same budget through every join (FR-358).
    #[must_use]
    pub fn budget(self) -> filament_contract_model::NativeJoinBudget {
        filament_contract_model::NativeJoinBudget::new(self.work, self.storage)
    }
}

impl V2ReadLimits {
    /// The reader's ceilings at IR's bounded reader limits and 16 MiB of
    /// input, with the caller's native-join `storage` ceiling.
    #[must_use]
    pub fn bounded(storage: u64) -> Self {
        let ir = CheckedPackageReadLimits::bounded();
        Self {
            artifact_bytes: 16_777_216,
            nodes: ir.nodes,
            edges: ir.edges,
            occurrences: ir.occurrences,
            diagnostics: ir.diagnostics,
            work: ir.work,
            storage,
            read_storage_bytes: DEFAULT_I2_READ_STORAGE_BYTES,
        }
    }

    /// Explicit finite limits for a fixture: IR's bounded reader limits and a
    /// native-join storage ceiling of 2^24 logical units. Public only under
    /// `test-support` (and in this crate's tests); a production entry states
    /// its own ceilings through [`Self::bounded`].
    #[cfg(any(test, feature = "test-support"))]
    #[must_use]
    pub fn fixture() -> Self {
        Self::bounded(1 << 24)
    }

    /// The native-join limits of a pass over a package read under these
    /// limits: [`Self::work`] and [`Self::storage`] (FR-358).
    #[must_use]
    pub const fn native_join_limits(&self) -> NativeJoinLimits {
        NativeJoinLimits::new(self.work, self.storage)
    }

    /// The native-join and strict-read budget of a pass over a package read
    /// under these limits; every join and read charge shares this value.
    #[must_use]
    #[implements("FR-255-AC-51")]
    pub fn native_join_budget(&self) -> filament_contract_model::NativeJoinBudget {
        self.native_join_limits()
            .budget()
            .with_read_storage_limit(self.read_storage_bytes)
    }

    /// These limits with the native-join storage ceiling set to `bound`.
    #[must_use]
    pub const fn with_storage(mut self, bound: u64) -> Self {
        self.storage = bound;
        self
    }

    /// These limits with `i2.read_storage_bytes` set to `bound`.
    #[implements("FR-255-AC-51")]
    #[must_use]
    pub const fn with_read_storage_bytes(mut self, bound: u64) -> Self {
        self.read_storage_bytes = bound;
        self
    }

    /// These limits with `i2.input_bytes` set to `bound`.
    #[must_use]
    pub const fn with_artifact_bytes(mut self, bound: usize) -> Self {
        self.artifact_bytes = bound;
        self
    }

    /// These limits with `i2.nodes` set to `bound`.
    #[must_use]
    pub const fn with_nodes(mut self, bound: u64) -> Self {
        self.nodes = bound;
        self
    }

    /// These limits with `i2.edges` set to `bound`.
    #[must_use]
    pub const fn with_edges(mut self, bound: u64) -> Self {
        self.edges = bound;
        self
    }

    /// These limits with `i2.occurrences` set to `bound`.
    #[must_use]
    pub const fn with_occurrences(mut self, bound: u64) -> Self {
        self.occurrences = bound;
        self
    }

    /// These limits with `i2.diagnostics` set to `bound`.
    #[must_use]
    pub const fn with_diagnostics(mut self, bound: u64) -> Self {
        self.diagnostics = bound;
        self
    }

    /// These limits with `i2.work_units` set to `bound`.
    #[must_use]
    pub const fn with_work(mut self, bound: u64) -> Self {
        self.work = bound;
        self
    }

    /// The ceilings IR's reader receives: every field passed through
    /// unchanged.
    #[must_use]
    pub fn for_ir(self) -> CheckedPackageReadLimits {
        CheckedPackageReadLimits {
            bytes: u64::try_from(self.artifact_bytes).unwrap_or(u64::MAX),
            nodes: self.nodes,
            edges: self.edges,
            occurrences: self.occurrences,
            diagnostics: self.diagnostics,
            work: self.work,
        }
    }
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
            ("expected", CHECKED_PACKAGE_V2.to_owned()),
        ]))
    }
}

/// Why the reader could not admit the offered bytes (ADR-011 §4). Distinct
/// from a [`LimitExceeded`]: a refusal names a defect in the input, never a
/// resource ceiling (FR-322-AC-9).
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
    /// Strict checked-package admission refused the wire, carrying the shared
    /// closed refusal code, the pointer of the value it refused, and (where
    /// IR determined one) the paired cause tag and offending node key.
    /// Covers envelope-shape, canonical-form, semantic-graph
    /// and lock refusals -- every I04 refusal this slice does not classify
    /// more specifically than IR itself already does. `malformed_wire`,
    /// `duplicate_member` and `unknown_member`
    /// all name defects in the wire's own envelope shape and share
    /// `Code::InvalidPackage`; `noncanonical_wire` is the native catalog's
    /// own code (FSpec FR-271) and maps to `Code::NoncanonicalWire`. This
    /// crate does not mirror IR's own closed refusal-code vocabulary with a
    /// duplicate set of variants (team decision, no-copy rule).
    #[error("checked-package/v2 wire refused ({refusal:?})")]
    Envelope {
        /// Shared reader refusal, including FSL's plan-candidate type rule.
        /// Boxed: this refusal is the largest payload, and
        /// every read's `Result` carries this type.
        refusal: Box<CheckedPackageRefusal>,
        /// `Locus::Artifact` at IR's pointer; `None` when IR refused the
        /// bytes at no value (malformed JSON, non-canonical bytes).
        locus: Option<Box<Locus>>,
    },
    /// `library` refused the structural import view derived from an admitted
    /// package's declaration names and node identities.
    /// Boxed: `LibraryRefusal` is the largest refusal, and every read's
    /// `Result` carries this type.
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
    /// source map (ADR-013 O-12). IR's reader has already validated the
    /// map, so this names a disagreement between IR's admission and this
    /// crate's own provenance types, not a second admission decision.
    #[error("source map conversion failed: {0}")]
    SourceMap(#[from] SourceMapDefect),
    /// A broken invariant between IR's reader and this one (ADR-013 T-4):
    /// IR reported a pointer that is not RFC 6901 text.
    #[error("internal fault: {} broke {}", .0.stage(), .0.invariant())]
    Fault(InternalFault),
    /// The host refused storage the strict reader had already admitted; this
    /// is a tool failure, not a defect or limit of the package.
    #[error(
        "host allocation failed during {:?}: requested {} bytes after {} bytes were admitted",
        .0.stage,
        .0.requested,
        .0.consumed
    )]
    HostAllocationFailed(filament_contract_model::CheckedPackageHostAllocationFailed),
}

/// Why an admitted wire's `source_map` did not convert into a
/// [`PackageSourceMap`].
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum SourceMapDefect {
    /// An admitted source-map node id could not become a structural key.
    #[error("source-map node id is not a structural key")]
    NodeId,
    /// A region, its source reference or the map itself refused.
    #[error(transparent)]
    Provenance(#[from] InvalidProvenance),
}

/// ADR-013 O-07: an occurrence role's FR-322 wire spelling, which the
/// kernel `Role` carries.
pub(crate) fn role_spelling(role: &CheckedOccurrenceRole) -> &'static str {
    match role {
        CheckedOccurrenceRole::Declaration => "declaration",
        CheckedOccurrenceRole::Type => "type",
        CheckedOccurrenceRole::Expression => "expression",
        CheckedOccurrenceRole::Anchor => "anchor",
        CheckedOccurrenceRole::Claim => "claim",
        CheckedOccurrenceRole::Generated => "generated",
    }
}

/// Every FR-322 occurrence role.
const OCCURRENCE_ROLES: [CheckedOccurrenceRole; 6] = [
    CheckedOccurrenceRole::Declaration,
    CheckedOccurrenceRole::Type,
    CheckedOccurrenceRole::Expression,
    CheckedOccurrenceRole::Anchor,
    CheckedOccurrenceRole::Claim,
    CheckedOccurrenceRole::Generated,
];

/// The occurrence role `spelling` names, the inverse of `role_spelling`.
pub fn occurrence_role(spelling: &str) -> Option<CheckedOccurrenceRole> {
    OCCURRENCE_ROLES
        .into_iter()
        .find(|role| role_spelling(role) == spelling)
}

pub(crate) fn raw_source_ref(source: &CheckedSourceRef) -> Result<RawSourceRef, SourceMapDefect> {
    Ok(RawSourceRef::new(&*source.authority, &*source.identity)?)
}

pub(crate) fn source_region(region: &CheckedSourceRegion) -> Result<SourceRegion, SourceMapDefect> {
    Ok(SourceRegion::new(
        raw_source_ref(&region.source)?,
        region.start,
        region.end,
    )?)
}

fn occurrence(
    graph: &WireGraph,
    entry: &CheckedSourceMapEntry,
) -> Result<(OccurrenceKey, Vec<SourceRegion>), SourceMapDefect> {
    let node = graph
        .key(&entry.node_id)
        .map_err(|_| SourceMapDefect::NodeId)?;
    let origin = Origin::new(Role::new(role_spelling(&entry.role)), entry.ordinal);
    let regions = entry
        .regions
        .iter()
        .map(source_region)
        .collect::<Result<_, _>>()?;
    Ok((OccurrenceKey::new(node, origin), regions))
}

/// The rebuilt structural keys of an admitted package's graph (FR-322
/// "Operand index segments"): every id the package holds resolves its index
/// segments against this graph.
pub(crate) fn wire_graph(package: &CheckedPackageV2) -> Result<WireGraph, WireIdError> {
    #[cfg(test)]
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(count.get() + 1));
    let graph = package.resolved_graph();
    let ids: Vec<_> = graph
        .nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect();
    WireGraph::with_operand_rows(&ids, &graph.operand_rows)
}

/// Rebuild the same admitted graph through the caller-funded original codec.
/// Borrow node ids directly; no clone or intermediate id vector precedes
/// admission. The caller retains its original first work/storage/cancel stop.
pub(crate) fn wire_graph_with(
    package: &CheckedPackageV2,
    budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized),
) -> Result<WireGraph, fsl_semantics::check::wire_id::WireGraphPreparationError> {
    #[cfg(test)]
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(count.get() + 1));
    let graph = package.resolved_graph();
    WireGraph::try_with_operand_rows(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        budget,
    )
}

#[cfg(any(test, feature = "test-support"))]
thread_local! {
    static STRICT_READ_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many strict I2 reads ([`read_checked_package_v2_at`]) this thread has
/// started.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn strict_read_count() -> usize {
    STRICT_READ_COUNT.with(std::cell::Cell::get)
}

#[cfg(test)]
thread_local! {
    static WIRE_GRAPH_BUILD_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_wire_graph_build_count() {
    WIRE_GRAPH_BUILD_COUNT.with(|count| count.set(0));
}

#[cfg(test)]
pub(crate) fn wire_graph_build_count() -> usize {
    WIRE_GRAPH_BUILD_COUNT.with(std::cell::Cell::get)
}

/// Exact unit identity carried by one admitted compound-unit type node.
pub(crate) fn compound_unit(
    package: &CheckedPackageV2,
    id: &filament_contract_model::CheckedNodeId,
) -> Option<filament_exact::UnitId> {
    let graph = wire_graph(package).ok()?;
    compound_unit_using(package, id, &graph, None)
        .ok()
        .flatten()
}

/// Borrow this preparation's existing structural graph and original scalar
/// parts. UnitId::compound only moves the admitted canonical terms; it does
/// not normalize, sort or validate algebra.
pub(crate) fn compound_unit_using(
    package: &CheckedPackageV2,
    id: &filament_contract_model::CheckedNodeId,
    graph: &WireGraph,
    caller: Option<&dyn crate::reader_protocol_projection::ReaderProvision>,
) -> Result<Option<filament_exact::UnitId>, crate::reader_protocol_projection::TypeError> {
    use crate::reader_protocol_projection::TypeError;
    use filament_contract_model::{CheckedBindingNameKind, CheckedLiteralValue, CheckedTerm};
    let work = |units| -> Result<(), TypeError> {
        match caller {
            Some(caller) => caller.work(units).map_err(|_| TypeError::Preparation),
            None => Ok(()),
        }
    };
    let mut found = None;
    for node in &package.resolved_graph().nodes {
        work(1)?;
        let same = match caller {
            Some(caller) => caller
                .compare_ids(&node.node_id, id)
                .map_err(|_| TypeError::Preparation)?
                .is_eq(),
            None => node.node_id == *id,
        };
        if same {
            work(node.node_tag.len())?;
            work(node.semantic_form.len())?;
            if crate::wire_form::has_form(
                node,
                crate::wire_form::WireTag::ScalarType,
                crate::wire_form::WireForm::CompoundUnit,
            ) {
                found = Some(node);
                break;
            }
        }
    }
    let Some(node) = found else {
        return Ok(None);
    };
    let CheckedTerm::Aggregate { members, .. } = &node.body else {
        return Ok(None);
    };
    let mut terms = Vec::new();
    for member in members {
        work(1)?;
        let CheckedTerm::Aggregate { members, .. } = member else {
            return Ok(None);
        };
        let mut unit = None;
        let mut exponent = None;
        for member in members {
            work(1)?;
            let CheckedTerm::Binding { name, value, .. } = member else {
                return Ok(None);
            };
            work(name.as_ref().len())?;
            match name.kind() {
                CheckedBindingNameKind::Other("unit") => {
                    let CheckedTerm::Reference { target } = value.as_ref() else {
                        return Ok(None);
                    };
                    unit = match caller {
                        Some(caller) => Some(
                            caller
                                .key(graph, target)
                                .map_err(|_| TypeError::Preparation)?,
                        ),
                        None => graph.key(target).ok(),
                    };
                }
                CheckedBindingNameKind::Other("exponent") => {
                    let literal = match caller {
                        Some(caller) => caller
                            .literal_read(value)
                            .map_err(|_| TypeError::Preparation)?,
                        None => value.literal_read(),
                    };
                    let Some(literal) = literal else {
                        return Ok(None);
                    };
                    let CheckedLiteralValue::Integer(value) = literal.value else {
                        return Ok(None);
                    };
                    exponent = Some(value);
                }
                _ => return Ok(None),
            }
        }
        let (Some(unit), Some(exponent)) = (unit, exponent) else {
            return Ok(None);
        };
        if let Some(caller) = caller {
            caller.work(1).map_err(|_| TypeError::Preparation)?;
            caller
                .storage(std::mem::size_of::<(
                    filament_exact::NodeKey,
                    filament_exact::Integer,
                )>())
                .map_err(|_| TypeError::Preparation)?;
            caller
                .allocation(terms.try_reserve_exact(1))
                .map_err(|_| TypeError::Preparation)?;
        }
        terms.push((unit, exponent));
    }
    Ok(Some(filament_exact::UnitId::compound(terms)))
}

/// ADR-013 O-12, C-14: the package source map of an admitted wire's
/// `source_map`, keyed by the O-07 occurrence key.
fn package_source_map(
    graph: &WireGraph,
    entries: &[CheckedSourceMapEntry],
) -> Result<PackageSourceMap, SourceMapDefect> {
    let entries = entries
        .iter()
        .map(|entry| occurrence(graph, entry))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(PackageSourceMap::from_entries(entries)?)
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
    #[allow(
        dead_code,
        reason = "no production caller yet: unused pending ADR-011 §4's round trip (QSL-347); until then only this module's own tests call it"
    )]
    pub(crate) fn unsupported_wire_record(&self) -> Option<RefusalRecord> {
        match self {
            Self::UnsupportedVersion { wire, locus } => {
                fsl_foundation::diagnostic::refusal_record(wire, Some((**locus).clone()))
            }
            _ => None,
        }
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
pub fn checked_package_refusal_code(code: CheckedPackageRefusalCode) -> Code {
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

/// FR-255: the one mapping from each field to its setting.
impl SettingLimits for V2ReadLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (
                Setting::I2InputBytes,
                u64::try_from(self.artifact_bytes).unwrap_or(u64::MAX),
            ),
            (Setting::I2Nodes, self.nodes),
            (Setting::I2Edges, self.edges),
            (Setting::I2Occurrences, self.occurrences),
            (Setting::I2Diagnostics, self.diagnostics),
            (Setting::I2WorkUnits, self.work),
            (Setting::I2NativeJoinStorage, self.storage),
            (Setting::I2ReadStorageBytes, self.read_storage_bytes),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        match setting {
            Setting::I2InputBytes => {
                self.artifact_bytes = usize::try_from(bound).unwrap_or(usize::MAX);
            }
            Setting::I2Nodes => self.nodes = bound,
            Setting::I2Edges => self.edges = bound,
            Setting::I2Occurrences => self.occurrences = bound,
            Setting::I2Diagnostics => self.diagnostics = bound,
            Setting::I2WorkUnits => self.work = bound,
            Setting::I2NativeJoinStorage => self.storage = bound,
            Setting::I2ReadStorageBytes => self.read_storage_bytes = bound,
            _ => return false,
        }
        true
    }
}

/// The setting that raises each of IR's reader limits (FR-255's `i2.*`
/// rows).
pub(crate) const fn limit_setting(kind: CheckedPackageLimit) -> Setting {
    match kind {
        CheckedPackageLimit::Bytes => Setting::I2InputBytes,
        CheckedPackageLimit::Nodes => Setting::I2Nodes,
        CheckedPackageLimit::Edges => Setting::I2Edges,
        CheckedPackageLimit::Occurrences => Setting::I2Occurrences,
        CheckedPackageLimit::Diagnostics => Setting::I2Diagnostics,
        CheckedPackageLimit::Work => Setting::I2WorkUnits,
    }
}

/// IR reported a pointer that is not RFC 6901 text.
const IR_POINTER_FAULT: InternalFault = InternalFault::new("I2", "ir-pointer-is-rfc-6901");

/// The loci named by a supplied artifact's reader refusals.
struct Artifact {
    identity: RawSourceRef,
}

impl Artifact {
    fn new(identity: RawSourceRef) -> Self {
        Self { identity }
    }

    /// `Locus::Artifact` at `pointer`.
    fn at(&self, pointer: JsonPointer) -> Locus {
        Locus::Artifact {
            identity: self.identity.clone(),
            pointer,
        }
    }

    /// `Locus::Artifact` at the pointer IR reported, or `None` when IR
    /// reported none. IR builds every pointer as RFC 6901 text, the grammar
    /// [`JsonPointer`] parses, so a pointer that does not parse is a broken
    /// invariant between IR and this reader, never a property of the bytes.
    fn at_ir(
        &self,
        pointer: Option<&filament_contract_model::JsonPointer>,
    ) -> Result<Option<Locus>, InternalFault> {
        let Some(pointer) = pointer else {
            return Ok(None);
        };
        match pointer.as_str().parse() {
            Ok(pointer) => Ok(Some(self.at(pointer))),
            Err(invalid) => {
                debug_assert!(false, "IR reported a non-RFC-6901 pointer: {invalid}");
                Err(IR_POINTER_FAULT)
            }
        }
    }
}

/// An I2 read that admitted canonical v2 bytes and matched the requested
/// library name to the package's manifest name (FR-087-AC-1, AC-3).
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct V2Read {
    /// The admitted package's structural exports.
    pub(crate) package: ImportView,
    /// The package source map (ADR-013 O-12), read from the wire's
    /// `source_map`.
    pub(crate) source_map: PackageSourceMap,
    /// The ceilings this read enforced: the caller's [`V2ReadLimits`] as
    /// given.
    pub(crate) effective_limits: V2ReadLimits,
    /// IR's admitted package, supplied to a later read whose
    /// `dependency_selections` name it.
    pub(crate) admitted: Arc<CheckedPackageV2>,
    /// Typed timed-model projections reconstructed from the admitted graph.
    pub(crate) timed_models: Vec<CheckedTimedModel>,
}

/// Debug writes every node key of the import view and the source map under
/// one table, so each node is written once.
impl DebugWith for V2Read {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let V2Read {
            package,
            source_map,
            effective_limits,
            admitted,
            timed_models,
        } = self;
        f.debug_struct("V2Read")
            .field("package", &With(package, table))
            .field("source_map", &With(source_map, table))
            .field("effective_limits", effective_limits)
            .field("admitted", admitted)
            .field("timed_models", timed_models)
            .finish()
    }
}

impl std::fmt::Debug for V2Read {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        scoped(f, self)
    }
}

/// I2's own outcome, ADR-013 T-4's stage result (FR-322-AC-9): a verified
/// package, a refusal of the input, or a reached limit with no partial
/// package.
pub(crate) type V2ReadOutcome = Result<Staged<V2Read>, StageFailure<V2ReadRefusal>>;

/// A refused read.
fn refused(refusal: V2ReadRefusal) -> V2ReadOutcome {
    Err(StageFailure::Refused(refusal))
}

/// Read and verify `bytes` as a `filament.checked-package/v2` artifact claiming
/// library identity `identity` (ADR-011 §4 I2, all three verified-binding
/// conditions). A wire artifact carries no library identity of its own --
/// that is an FR-307 source-level fact the caller already knows (the import
/// declaration, or the compiled unit's own manifest) -- so it is supplied
/// here rather than read from the bytes.
/// `evidence` supplies selected domain package documents, admitted
/// dependency packages and supported features. The caller supplies the
/// package's expected library name from its manifest or import declaration.
pub(crate) fn read_checked_package_v2_at(
    bytes: &[u8],
    identity: LibraryName,
    artifact_identity: RawSourceRef,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
) -> V2ReadOutcome {
    #[cfg(any(test, feature = "test-support"))]
    STRICT_READ_COUNT.with(|count| count.set(count.get() + 1));
    if bytes.len() > limits.artifact_bytes {
        // No locus: the byte ceiling refuses before the artifact is decoded.
        return Err(StageFailure::Limit(LimitExceeded::new(
            Setting::I2InputBytes,
            u64::try_from(limits.artifact_bytes).unwrap_or(u64::MAX),
            u128::try_from(bytes.len()).unwrap_or(u128::MAX),
        )));
    }
    match read_checked_package(bytes, limits.for_ir(), evidence) {
        CheckedPackageDispatchResult::AdmittedV2(package) => {
            if package.name() != identity.as_str() {
                return refused(V2ReadRefusal::IdentityMismatch {
                    expected: identity,
                    actual: package.name().into(),
                    locus: Box::new(Locus::Artifact {
                        identity: artifact_identity,
                        pointer: "/name".parse().expect("static pointer is valid"),
                    }),
                });
            }
            if let Some(refusal) = crate::bare_synthesis::plan_candidate_refusal(&package) {
                let locus = Artifact::new(artifact_identity)
                    .at_ir(refusal.loci.first().and_then(|locus| locus.path.as_ref()));
                return match locus {
                    Ok(locus) => refused(V2ReadRefusal::Envelope {
                        refusal: Box::new(refusal),
                        locus: locus.map(Box::new),
                    }),
                    Err(fault) => refused(V2ReadRefusal::Fault(fault)),
                };
            }
            let timed_models = match CheckedTimedModel::from_admitted(&package) {
                Ok(models) => models,
                Err(invariant) => {
                    return refused(V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        invariant.invariant(),
                    )));
                }
            };
            let model_correspondence = match model_correspondence::read(&package) {
                Ok(rows) => rows,
                Err(()) => {
                    return refused(V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        "admitted-model-correspondence-has-closed-preimage-shape",
                    )));
                }
            };
            let graph = match wire_graph(&package) {
                Ok(graph) => graph,
                Err(_) => {
                    return refused(V2ReadRefusal::Fault(InternalFault::new(
                        "I2",
                        "admitted-node-ids-rebuild-structural-keys",
                    )));
                }
            };
            let mut exports = Vec::new();
            for (node, key) in package.resolved_graph().nodes.iter().zip(graph.keys()) {
                let Some(declaration) = &node.declaration else {
                    continue;
                };
                let name = declaration
                    .qualified_name
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<&str>>()
                    .join("::");
                exports.push((name, key.clone()));
            }
            let source_map = match package_source_map(&graph, package.source_map()) {
                Ok(source_map) => source_map,
                Err(defect) => return refused(defect.into()),
            };
            let candidate = LibraryPackage {
                library: identity,
                imports: Vec::new(),
                exports,
                model_correspondence,
            };
            match ImportView::of(&candidate) {
                Ok(view) => Ok(Staged::new(V2Read {
                    package: view,
                    source_map,
                    effective_limits: limits,
                    admitted: Arc::from(package),
                    timed_models,
                })),
                Err(refusal) => refused(V2ReadRefusal::Structural(Box::new(refusal))),
            }
        }
        CheckedPackageDispatchResult::Refused(mut refusal) => {
            crate::bare_synthesis::locate_plan_candidate_refusal(bytes, &mut refusal);
            let artifact = Artifact::new(artifact_identity);
            let locus =
                match artifact.at_ir(refusal.loci.first().and_then(|locus| locus.path.as_ref())) {
                    Ok(locus) => locus.map(Box::new),
                    Err(fault) => return refused(V2ReadRefusal::Fault(fault)),
                };
            refused(match (refusal.code, &refusal.contract_version, locus) {
                (CheckedPackageRefusalCode::UnknownContractVersion, Some(actual), Some(locus)) => {
                    V2ReadRefusal::UnsupportedVersion {
                        wire: UnsupportedWire {
                            actual: actual.clone(),
                        },
                        locus,
                    }
                }
                (_, _, locus) => V2ReadRefusal::Envelope {
                    refusal: Box::new(refusal),
                    locus,
                },
            })
        }
        CheckedPackageDispatchResult::CatalogUnavailable(_) => refused(V2ReadRefusal::Fault(
            InternalFault::new("I2", "operation-catalog-unavailable"),
        )),
        // The host refused an allocation the read had admitted: a tool fault,
        // not a judgement of the package.
        CheckedPackageDispatchResult::HostAllocationFailed(failure) => {
            refused(V2ReadRefusal::HostAllocationFailed(failure))
        }
        CheckedPackageDispatchResult::Incomplete(CheckedPackageIncomplete {
            limit_kind: kind,
            limit,
            consumed,
            path,
        }) => match Artifact::new(artifact_identity).at_ir(path.as_ref()) {
            Ok(locus) => Err(StageFailure::Limit(
                LimitExceeded::new(limit_setting(kind), limit, u128::from(consumed)).at(locus),
            )),
            Err(fault) => refused(V2ReadRefusal::Fault(fault)),
        },
    }
}

/// Test-only convenience for fixtures whose bytes have no FR-001 caller
/// binding. Production reads must use [`read_checked_package_v2_at`].
#[cfg(test)]
pub(crate) fn read_checked_package_v2(
    bytes: &[u8],
    identity: LibraryName,
    limits: V2ReadLimits,
    evidence: &CheckedPackageEvidence,
) -> V2ReadOutcome {
    read_checked_package_v2_at(
        bytes,
        identity,
        fixture_artifact_identity(),
        limits,
        evidence,
    )
}

#[cfg(test)]
pub(crate) fn fixture_artifact_identity() -> RawSourceRef {
    RawSourceRef::new("fsl-package-test", "fixture").expect("static identity is valid")
}

/// Why [`read_import_view`] built no import view (ADR-015 D-1 step 6).
#[derive(Debug, thiserror::Error)]
pub enum ImportViewRefusal {
    /// The package, or a package of its dependency closure, did not emit
    /// complete v2 bytes: the emitter refused (`Some`), or would omit nodes
    /// (`None`).
    #[error("the package {package} does not emit a complete checked package")]
    Emission {
        /// The library identity of the package that did not emit.
        package: LibraryName,
        /// The emitter's refusal, or `None` when the emission omits nodes.
        refusal: Option<Box<EmitRefusal>>,
    },
    /// A closure entry names a library no package of the closure has.
    /// A broken invariant of `CheckedPackage::link_with`, which records
    /// only recomputed ids of packages it holds.
    #[error("the dependency {identity} is not held by the closure")]
    UnheldDependency {
        /// The closure entry's identity.
        identity: LibraryName,
    },
    /// Evidence supplied for `package` conflicts with evidence already held
    /// under the same key.
    #[error("the evidence for {package} conflicts: {conflict}")]
    Evidence {
        /// The library identity whose evidence conflicted.
        package: LibraryName,
        /// The typed conflict, naming the exact key.
        conflict: filament_contract_model::CheckedPackageEvidenceInsertionError,
    },
    /// The I2 read of the package, or of a package of its closure, refused
    /// or reached a ceiling.
    #[error("the I2 read of {package} refused: {}", read_message(refusal))]
    Read {
        /// The library identity of the package whose read refused.
        package: LibraryName,
        /// The read's refusal or reached ceiling.
        refusal: Box<StageFailure<V2ReadRefusal>>,
    },
}

/// A readable account of an I2 read's refusal or reached ceiling.
fn read_message(refusal: &StageFailure<V2ReadRefusal>) -> String {
    match refusal {
        StageFailure::Refused(refusal) => refusal.to_string(),
        StageFailure::RefusedWithPayload(refusal, _) => refusal.to_string(),
        StageFailure::Limit(limit) => limit.to_string(),
        StageFailure::LimitWithPayload(limit, _) => limit.to_string(),
        StageFailure::Cancelled(cause) => format!("cancelled ({cause:?})"),
        StageFailure::Fault(fault) => {
            format!("internal fault ({}, {})", fault.stage(), fault.invariant())
        }
    }
}

impl ImportViewRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::Emission {
                refusal: Some(refusal),
                ..
            } => refusal.code(),
            Self::Emission { refusal: None, .. } => Code::UnsupportedProjection,
            Self::UnheldDependency { .. } | Self::Evidence { .. } => Code::RuntimeInvariant,
            Self::Read { refusal, .. } => match refusal.as_ref() {
                StageFailure::Refused(refusal) => refusal.code(),
                StageFailure::RefusedWithPayload(refusal, _) => refusal.code(),
                StageFailure::Limit(_) => Code::StageLimitExceeded,
                StageFailure::LimitWithPayload(_, _) => Code::StageLimitExceeded,
                StageFailure::Cancelled(_) => Code::Cancelled,
                StageFailure::Fault(_) => Code::RuntimeInvariant,
            },
        }
    }
}

/// ADR-015 D-1 step 6: read `package`'s `emission` through the I2
/// reader under the expected `identity`, into an [`ImportView`]. The lock is checked against the
/// emission's own evidence of the artifacts it compiled against, against
/// `domain_packages` (FR-056's package input, by identity) for
/// its `model_root` nodes, and against the admitted package of every entry
/// of its `dependency_selections` (FSpec FR-322-AC-36): taken from
/// `admitted`, by library name, where an earlier read admitted it, and
/// otherwise read the same way from the closure `package` holds. Every
/// package this read admits, `package` among them, is added to `admitted`
/// for the next read. Every read runs under `limits`, the caller's `i2.*`
/// ceilings.
///
/// The artifact evidence is vacuous by construction: it is the emission's
/// own record of what it compiled against, so it cannot disagree with the
/// lock. The authority for a library is its source compile (ADR-015 D-1);
/// this read only turns the emitted bytes into the view E3 resolves
/// against, through the one verified-binding path (ADR-011 §4).
pub fn read_import_view(
    package: &CheckedPackage,
    emission: &Emission,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    admitted: &mut AdmittedPackages,
    limits: V2ReadLimits,
    emit: EmitLimits,
) -> Result<ImportView, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let mut reader = ClosureReader {
        held,
        domain_packages,
        admitted: std::mem::take(&mut admitted.0),
        limits,
        emit,
    };
    let read = reader.read_emitted(package, emission, identity.clone());
    admitted.0 = reader.admitted;
    let read = read?;
    admitted.0.insert(identity, Arc::clone(&read.admitted));
    Ok(read.package)
}

/// Emit `package`, admit those bytes and its dependency closure through the
/// I2 reader, and retain the successful read for evaluator use.
pub fn read_evaluation_package<'package>(
    package: &'package CheckedPackage,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    // A package that carries its original prepared source owner is emitted by
    // an explicit independent operation: this read supplies its own owner under
    // `emit`, borrows the retained captures and pays its own traversal.
    let emitted = if package.has_original_source_operation() {
        let mut owner = crate::UseEmissionBudget::new(emit, &filament_exact::Cancel::new());
        package
            .source_emission_operation(&mut owner)
            .and_then(|mut operation| operation.emit(&crate::EmitRequest::new(emit)))
    } else {
        crate::emit(package, &crate::EmitRequest::new(emit))
    };
    let emission = emitted.map_err(|refusal| ImportViewRefusal::Emission {
        package: identity.clone(),
        refusal: Some(Box::new(refusal)),
    })?;
    read_evaluation_emission(
        package,
        &emission,
        identity,
        domain_packages,
        limits,
        emit,
        SourceWitnessSupplier::new(&emission),
    )
}

/// The native identity witness a reader-backed evaluation view projects over
/// (FR-390 "Evaluation witness supply"). `None` is a missing witness; the
/// reader validates a supplied one against the admitted package, so the
/// supplier asserts nothing about its own rows.
#[derive(Debug)]
pub struct EvaluationWitnesses {
    /// The complete selected identities, or `None` when the supplier has none.
    pub identities: Option<filament_contract_model::SelectedExactIdentities>,
}

/// Why a supplier could not produce its witness.
#[derive(Debug)]
pub enum WitnessSupplyFailure {
    /// The caller's native work or storage allowance was consumed.
    Exhausted(Box<filament_contract_model::ExactTypeProjectionError>),
    /// Producer row materialization was denied inline before an allocation.
    Rows(crate::NativeRowError),
    /// The supplier's own rows do not join the package it was built with.
    Fault,
}

/// Where a reader-backed evaluation view gets its identity witness (FR-390).
pub trait EvaluationWitnessSupplier {
    /// The witnesses for `admitted`, charged to `budget`. Runs after the I2
    /// read admitted the package.
    ///
    /// # Errors
    ///
    /// [`WitnessSupplyFailure`] when the supplier cannot produce its witness.
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure>;
}

/// The supplier of the source route: the identity rows `emission` carries.
#[derive(Debug)]
pub struct SourceWitnessSupplier {
    emission: Emission,
}

impl SourceWitnessSupplier {
    /// The supplier over the rows `emission` carries.
    pub fn new(emission: &Emission) -> Self {
        Self {
            emission: emission.clone(),
        }
    }
}

impl EvaluationWitnessSupplier for SourceWitnessSupplier {
    fn supply(
        &self,
        admitted: &CheckedPackageV2,
        budget: &mut filament_contract_model::NativeJoinBudget,
    ) -> Result<EvaluationWitnesses, WitnessSupplyFailure> {
        let exhausted = |error: filament_contract_model::ExactTypeProjectionError| {
            if fsl_semantics::model::intake::is_native_budget_denial(&error) {
                WitnessSupplyFailure::Exhausted(Box::new(error))
            } else {
                WitnessSupplyFailure::Fault
            }
        };
        let rows =
            self.emission
                .identity_rows(admitted, budget)
                .map_err(|refusal| match refusal {
                    crate::IdentityFileRefusal::Native(native) => exhausted(*native),
                    crate::IdentityFileRefusal::Rows(rows) => WitnessSupplyFailure::Rows(rows),
                    _ => WitnessSupplyFailure::Fault,
                })?;
        let identities = rows
            .selected(admitted, budget)
            .map_err(|refusal| match refusal {
                crate::IdentityJoinFailure::Exhausted(denial) => exhausted(*denial),
                crate::IdentityJoinFailure::Witness(_) => WitnessSupplyFailure::Fault,
                crate::IdentityJoinFailure::Rows(denial) => WitnessSupplyFailure::Rows(denial),
            })?;
        // Identity rows already carry source tuples. Complete the selection
        // with model tuples and source units. Source enum rows use the same
        // identity-file join as the bytes route.
        let identities = identities
            .with_admitted_type_rows(
                admitted,
                self.emission.selected_tuple_declaration_rows(),
                self.emission.selected_source_unit_rows(),
                budget,
            )
            .map_err(exhausted)?;
        Ok(EvaluationWitnesses {
            identities: Some(identities),
        })
    }
}

/// Admit `emission`, the bytes `package` was emitted to (with the clock
/// selections of its temporal clauses, FR-050), and its dependency closure
/// through the I2 reader, and retain the successful read for evaluator use.
///
/// Refuses [`ImportViewRefusal::Emission`] for an emission that omits a node.
pub fn read_evaluation_emission<'package>(
    package: &'package CheckedPackage,
    emission: &Emission,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
    witnesses: impl EvaluationWitnessSupplier + 'package,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    let mut reader = ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emit,
    };
    let read = reader.read_emitted(package, emission, identity.clone())?;
    let mut closure = reader.admitted;
    closure.insert(identity.clone(), Arc::clone(&read.admitted));
    let reader_nodes = reader_node_keys(&read.admitted).map_err(|_| ImportViewRefusal::Read {
        package: identity,
        refusal: Box::new(StageFailure::Fault(InternalFault::new(
            "FR-390",
            "admitted-reader-graph-has-structural-keys",
        ))),
    })?;
    let admitted_identity = LibraryName::of_package(&read.admitted);
    Ok(AdmittedPackageRead {
        source: package,
        emission: emission.clone(),
        witnesses: Box::new(witnesses),
        read,
        dependencies: AdmittedPackages(closure),
        reader_nodes,
        identity: admitted_identity,
    })
}

/// A run's strict read of a source package's own emission, borrowed by a later
/// lookup in place of emitting and reading that package a second time. Only
/// [`Self::new`] makes one, from the read itself, so the admitted package is
/// always paired with the package that emitted it; the caller states the
/// domain packages and clock selections it was read with.
#[derive(Clone, Copy)]
pub struct SourceRead<'a> {
    source: &'a CheckedPackage,
    admitted: &'a CheckedPackageV2,
    emitted_bytes: usize,
    domain_packages: &'a ModelPackageInput,
    selections: &'a [TemporalClockSelection],
    limits: V2ReadLimits,
}

impl<'a> SourceRead<'a> {
    /// The borrow of `read`, which was read against `domain_packages` and
    /// whose bytes were emitted under `selections`.
    pub fn new(
        read: &'a AdmittedPackageRead<'_>,
        domain_packages: &'a ModelPackageInput,
        selections: &'a [TemporalClockSelection],
    ) -> Self {
        Self {
            source: read.source(),
            admitted: read.admitted(),
            emitted_bytes: read.canonical_bytes().len(),
            domain_packages,
            selections,
            limits: read.effective_limits(),
        }
    }

    /// The admitted package.
    pub fn admitted(&self) -> &'a CheckedPackageV2 {
        self.admitted
    }

    /// The admitted package, when emitting `package` under `selections` and
    /// `emit` and reading those bytes back would repeat this read: the same
    /// package, domain packages (by identity of the borrowed input) and clock
    /// selections, bytes within `emit.output_bytes` and the same `i2.*`
    /// limits. The native-join storage ceiling is not compared,
    /// since a node lookup performs no native join. `None` otherwise, and the
    /// caller reads its own, so each of its limits still applies.
    pub fn admitted_for(
        &self,
        package: &CheckedPackage,
        domain_packages: &ModelPackageInput,
        selections: &[TemporalClockSelection],
        emit: EmitLimits,
    ) -> Option<&'a CheckedPackageV2> {
        let asked = V2ReadLimits {
            storage: self.limits.storage,
            ..emit.read_limits()
        };
        let fits = u64::try_from(self.emitted_bytes).is_ok_and(|bytes| bytes <= emit.output_bytes);
        (std::ptr::eq(self.source, package)
            && std::ptr::eq(self.domain_packages, domain_packages)
            && self.selections == selections
            && self.limits == asked
            && fits)
            .then_some(self.admitted)
    }
}

/// A successful I2 read retained with the package that emitted its bytes.
///
/// This is the only constructor path for a reader-backed evaluation view;
/// callers cannot pair an admitted IR graph with an unrelated FSL package.
pub struct AdmittedPackageRead<'package> {
    source: &'package CheckedPackage,
    emission: Emission,
    /// The supplier view creation asks for the identity witness, on the
    /// same native budget as the validation and projection that follow.
    witnesses: Box<dyn EvaluationWitnessSupplier + 'package>,
    read: V2Read,
    dependencies: AdmittedPackages,
    reader_nodes: std::collections::HashSet<NodeKey>,
    /// The admitted package's identity, read from its `name()` and never
    /// from the source package (FR-940 `identity`).
    identity: LibraryName,
}

impl AdmittedPackageRead<'_> {
    /// The structural exports admitted for this package.
    pub fn import_view(&self) -> &ImportView {
        &self.read.package
    }

    /// The admitted package the reader returned for these bytes.
    pub fn admitted(&self) -> &CheckedPackageV2 {
        &self.read.admitted
    }

    /// The exact canonical checked-package/v2 bytes this reader admitted.
    ///
    /// The bytes come from the retained emission used by the strict reader;
    /// callers cannot pair this read with a separately supplied byte slice.
    pub fn canonical_bytes(&self) -> &[u8] {
        self.emission.package().bytes()
    }

    /// The admitted package's identity (FR-940 `identity`).
    pub(crate) fn admitted_identity(&self) -> &LibraryName {
        &self.identity
    }

    /// The in-process package whose emission these bytes are.
    pub fn source(&self) -> &CheckedPackage {
        self.source
    }

    /// The emission the strict reader admitted: its v2 bytes are the ones
    /// this read holds, which a provider request carries (FSpec FR-331
    /// `request.package`).
    pub fn emission(&self) -> &Emission {
        &self.emission
    }

    /// The source map retained from the successful I2 read.
    pub fn source_map(&self) -> &PackageSourceMap {
        &self.read.source_map
    }

    /// The exact ceilings enforced by the successful I2 read.
    pub fn effective_limits(&self) -> V2ReadLimits {
        self.read.effective_limits
    }

    /// Every package admitted from this package's dependency closure,
    /// including the root package.
    pub fn admitted_packages(&self) -> &AdmittedPackages {
        &self.dependencies
    }

    /// Create the evaluation view over this successful I2 read. Every
    /// protocol slot of the package is projected here, once (FR-390). A slot
    /// walk whose applications and `protocol_locations` rows do not pair, or
    /// whose expression has no projection, refuses the whole view.
    pub fn evaluation_view(
        &self,
    ) -> Result<
        crate::evaluation_view::AdmittedEvaluationView<'_>,
        crate::evaluation_view::ViewFailure,
    > {
        use crate::evaluation_view::ViewFailure;
        use crate::reader_protocol_projection::{project_package, PackageRefusal};
        let source_nodes: Vec<_> = self
            .source
            .graph()
            .semantic_graph()
            .nodes()
            .map(|node| node.key())
            .collect();
        if !fsl_semantics::check::node_keys_within(&source_nodes, &self.reader_nodes) {
            return Err(ViewFailure::ReaderSourceMismatch(InternalFault::new(
                "FR-390",
                "reader-evaluation-view-retains-source-nodes",
            )));
        }
        let limits = self.read.effective_limits;
        let mut budget = limits.native_join_budget();
        let fault = || {
            ViewFailure::Fault(InternalFault::new(
                "FR-390",
                "reader-selected-identities-are-admitted",
            ))
        };
        let exhausted = |native, budget: &filament_contract_model::NativeJoinBudget| match limits
            .native_join_limits()
            .refusal(native, budget)
        {
            Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
            None => fault(),
        };
        let witness = |refusal: crate::bare::IdentityWitnessRefusal| {
            ViewFailure::Unsupported(Box::new(
                crate::reader_protocol_projection::UnsupportedView::witness(
                    self.emission.package.name(),
                    refusal.into(),
                ),
            ))
        };
        let supplied = match self.witnesses.supply(&self.read.admitted, &mut budget) {
            Ok(supplied) => supplied,
            Err(WitnessSupplyFailure::Exhausted(native)) => {
                return Err(exhausted(*native, &budget));
            }
            Err(WitnessSupplyFailure::Rows(rows)) => {
                return Err(match limits.native_join_limits().refusal(rows, &budget) {
                    Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
                    None => fault(),
                });
            }
            Err(WitnessSupplyFailure::Fault) => return Err(fault()),
        };
        let Some(supplied) = &supplied.identities else {
            return Err(witness(crate::bare::IdentityWitnessRefusal::Missing));
        };
        let identities = supplied
            .validate_and_rebind(&self.read.admitted, &mut budget)
            .map_err(|refusal| {
                use filament_contract_model::ExactTypeProjectionErrorCode as Code;
                match refusal.code {
                    Code::ExhaustedWork | Code::ExhaustedStorage => exhausted(refusal, &budget),
                    Code::ForeignNode
                    | Code::MismatchedIdentityWitness
                    | Code::ConflictingIdentityWitness => {
                        witness(crate::bare::IdentityWitnessRefusal::Foreign)
                    }
                    Code::UnknownNode
                    | Code::UnavailableIdentityWitness
                    | Code::IncompleteIdentityWitness
                    | Code::UnresolvedSelectedDeclaration => {
                        witness(crate::bare::IdentityWitnessRefusal::Unknown)
                    }
                    // A code the whole-witness validation does not produce.
                    Code::UnsupportedExactType => fault(),
                }
            })?;
        let mut held = BTreeMap::new();
        hold_closure(self.source, &mut held);
        let dependencies = held
            .iter()
            .map(|(identity, (_, linked))| {
                let admitted = self.dependencies.package(identity).ok_or_else(fault)?;
                let emission = linked.ok_or_else(fault)?;
                Ok((admitted, emission))
            })
            .collect::<Result<Vec<_>, ViewFailure>>()?;
        let slots = project_package(
            &self.read.admitted,
            &self.emission,
            self.emission.package.name(),
            self.slot_requests(),
            identities,
            &dependencies,
            &mut budget,
        )
        .map_err(|refusal| match refusal {
            PackageRefusal::Unsupported(view) => ViewFailure::Unsupported(Box::new(view)),
            PackageRefusal::Fault(fault) => ViewFailure::Fault(fault),
            PackageRefusal::Exhausted(native) => {
                match limits.native_join_limits().refusal(native, &budget) {
                    Some(denial) => ViewFailure::Exhausted(Box::new(denial)),
                    None => fault(),
                }
            }
        })?;
        Ok(crate::evaluation_view::AdmittedEvaluationView::reader(
            self, slots,
        ))
    }

    /// Every slot of every emitted protocol, as FR-383's site-name registry
    /// lists it, with its root, origin name and binders in local-slot order.
    /// The source package selects the slots and names their binders; their
    /// expressions come from the admitted graph alone.
    fn slot_requests(&self) -> Vec<crate::reader_protocol_projection::SlotRequest> {
        let graph = self.source.graph();
        let mut requests = Vec::new();
        let mut seen = BTreeSet::new();
        for protocol in graph.protocols() {
            let Some(keys) = graph.protocol_node_keys(&protocol.name) else {
                continue;
            };
            for body in crate::emit::protocol_locations::slot_bodies(protocol) {
                let location = body.root().location();
                let (Some(origin), Some(root)) = (
                    crate::protocol_selection::slot_origin(body),
                    crate::protocol_selection::root_node(self.source, body),
                ) else {
                    continue;
                };
                if !self.reader_nodes.contains(&root) || !seen.insert(location) {
                    continue;
                }
                let binders = keys
                    .expressions
                    .iter()
                    .find(|expression| expression.location == *location)
                    .map(|expression| {
                        expression
                            .binders
                            .iter()
                            .map(|binder| binder.node.clone())
                            .collect()
                    })
                    .unwrap_or_default();
                requests.push(crate::reader_protocol_projection::SlotRequest {
                    root,
                    origin: origin.to_owned(),
                    binders,
                    level_offset: 0,
                });
            }
        }
        requests
    }

    pub(crate) fn source_package(&self) -> &CheckedPackage {
        self.source
    }

    pub(crate) fn has_node(&self, node: &NodeKey) -> bool {
        self.reader_nodes.contains(node)
    }
}

fn reader_node_keys(
    package: &CheckedPackageV2,
) -> Result<std::collections::HashSet<NodeKey>, WireIdError> {
    let graph = wire_graph(package)?;
    package
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| graph.key(&node.node_id))
        .collect()
}

/// The packages [`read_import_view`] calls have admitted, by library name:
/// one compile's reads share it, so each package of the closure is read
/// once.
#[derive(Debug, Default)]
pub struct AdmittedPackages(BTreeMap<LibraryName, Arc<CheckedPackageV2>>);

impl AdmittedPackages {
    /// Share an already authenticated library without re-reading or copying
    /// its graph. Handoff persistence retains this same acquisition.
    pub fn shared_package(&self, name: &LibraryName) -> Option<Arc<CheckedPackageV2>> {
        self.0.get(name).map(Arc::clone)
    }
    /// The package a [`read_import_view`] call admitted at `name`.
    pub fn package(&self, name: &LibraryName) -> Option<&CheckedPackageV2> {
        self.0.get(name).map(Arc::as_ref)
    }
}

/// Supply `evidence` with the admitted package of every entry of
/// `package`'s `dependency_selections`, each read as [`read_import_view`]
/// reads it under `limits`, with the supplied `domain_packages`: for a caller
/// that reads `package`'s own bytes itself.
pub fn supply_closure(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
    evidence: &mut CheckedPackageEvidence,
) -> Result<(), ImportViewRefusal> {
    let mut held = BTreeMap::new();
    hold_closure(package, &mut held);
    ClosureReader {
        held,
        domain_packages,
        admitted: BTreeMap::new(),
        limits,
        emit,
    }
    .supply(package, evidence)
}

/// One library of a closure: its checked package, and the emission the
/// closure's root linked it at.
type HeldLibrary<'p> = (&'p CheckedPackage, Option<&'p Emission>);

/// Every library of `root`'s dependency closure, by recomputed library name,
/// as `root` linked it.
#[implements("FR-640-AC-17")]
fn hold_closure<'p>(root: &'p CheckedPackage, held: &mut BTreeMap<LibraryName, HeldLibrary<'p>>) {
    let mut pending = vec![root];
    while let Some(package) = pending.pop() {
        for (id, dependency) in package.dependencies() {
            let library = (&**dependency, root.dependency_emission(id));
            if held.insert(id.clone(), library).is_none() {
                pending.push(dependency);
            }
        }
    }
}

/// One [`read_import_view`] call's reads: each package of the closure is
/// admitted at most once.
struct ClosureReader<'p> {
    held: BTreeMap<LibraryName, HeldLibrary<'p>>,
    domain_packages: &'p fsl_semantics::model::intake::ModelPackageInput,
    admitted: BTreeMap<LibraryName, Arc<CheckedPackageV2>>,
    limits: V2ReadLimits,
    emit: EmitLimits,
}

impl ClosureReader<'_> {
    /// `package` read under `identity` from the emission it was linked at,
    /// emitted when none was, with its closure's admitted packages supplied
    /// first.
    fn read(
        &mut self,
        package: &CheckedPackage,
        linked: Option<&Emission>,
        identity: LibraryName,
    ) -> Result<V2Read, ImportViewRefusal> {
        let fresh;
        let emission = match linked {
            Some(emission) => emission,
            None => {
                fresh = emit(package, &crate::EmitRequest::new(self.emit)).map_err(|refusal| {
                    ImportViewRefusal::Emission {
                        package: identity.clone(),
                        refusal: Some(Box::new(refusal)),
                    }
                })?;
                &fresh
            }
        };
        self.read_emitted(package, emission, identity)
    }

    /// `package`'s `emission`, read under `identity`, with its closure's
    /// admitted packages supplied first.
    fn read_emitted(
        &mut self,
        package: &CheckedPackage,
        emission: &Emission,
        identity: LibraryName,
    ) -> Result<V2Read, ImportViewRefusal> {
        if !emission.omitted().is_empty() {
            return Err(ImportViewRefusal::Emission {
                package: identity,
                refusal: None,
            });
        }
        let mut evidence = emission.evidence.clone();
        for (selected, document) in self.domain_packages.iter() {
            evidence
                .insert_domain_package_document(selected.as_str(), document.to_json_bytes())
                .map_err(|conflict| ImportViewRefusal::Evidence {
                    package: identity.clone(),
                    conflict,
                })?;
        }
        self.supply(package, &mut evidence)?;
        read_checked_package_v2_at(
            emission.package.bytes(),
            identity.clone(),
            package.graph().source().clone(),
            self.limits,
            &evidence,
        )
        .map(Staged::into_value)
        .map_err(|refusal| ImportViewRefusal::Read {
            package: identity,
            refusal: Box::new(refusal),
        })
    }

    /// Supply `evidence` with the admitted package of every direct selection
    /// in `package`'s lock.
    fn supply(
        &mut self,
        package: &CheckedPackage,
        evidence: &mut CheckedPackageEvidence,
    ) -> Result<(), ImportViewRefusal> {
        self.admit_closure(package)?;
        for (dependency, _) in package.direct_dependency_selections() {
            let admitted = self.admitted.get(dependency).ok_or_else(|| {
                ImportViewRefusal::UnheldDependency {
                    identity: dependency.clone(),
                }
            })?;
            evidence
                .insert_dependency_package(dependency.as_str(), Arc::clone(admitted))
                .map_err(|conflict| ImportViewRefusal::Evidence {
                    package: dependency.clone(),
                    conflict,
                })?;
        }
        Ok(())
    }

    /// Admits every package of `package`'s closure, each read once and only
    /// after the packages it depends on, over an explicit stack so a
    /// dependency chain of any length reads on a constant native stack
    /// (ADR-030 D-1).
    fn admit_closure(&mut self, package: &CheckedPackage) -> Result<(), ImportViewRefusal> {
        // (library identity, whether its dependencies are queued)
        let mut pending: Vec<(LibraryName, bool)> = package
            .direct_dependency_selections()
            .rev()
            .map(|(identity, _)| (identity.clone(), false))
            .collect();
        while let Some((identity, expanded)) = pending.pop() {
            if self.admitted.contains_key(&identity) {
                continue;
            }
            let (held, linked) =
                *self
                    .held
                    .get(&identity)
                    .ok_or_else(|| ImportViewRefusal::UnheldDependency {
                        identity: identity.clone(),
                    })?;
            if !expanded {
                pending.push((identity, true));
                for (dependency, _) in held.direct_dependency_selections().rev() {
                    if !self.admitted.contains_key(dependency) {
                        pending.push((dependency.clone(), false));
                    }
                }
                continue;
            }
            let read = self.read(held, linked, identity.clone())?;
            self.admitted.insert(identity, read.admitted);
        }
        Ok(())
    }
}
