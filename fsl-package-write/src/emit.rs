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
    sync::{Arc, RwLock},
};

use filament_contract_model::{
    encode_checked_package_v2_with_protocol_requirement_occurrences, ApplicationOperator,
    CheckedAbstractionConstructor, CheckedAbstractionConversion, CheckedAbstractionField,
    CheckedAbstractionFieldSelector, CheckedAbstractionFrame, CheckedAbstractionIdentity,
    CheckedAbstractionObject,
    CheckedAbstractionOutcome, CheckedAbstractionParameter, CheckedAbstractionPopulation,
    CheckedAbstractionRelationship, CheckedArtifactRef, CheckedCapability,
    CheckedCapabilityDisposition, CheckedComponentClause, CheckedCompositionComponent,
    CheckedCompositionPremise, CheckedDeclaration, CheckedDeclaredNodeId,
    CheckedDependencyClockSelection, CheckedDependencyOperand, CheckedDependencySelection,
    CheckedDiagnosticsV2, CheckedDimensionOperand, CheckedEffectiveId, CheckedEnvironmentEntry,
    CheckedEnvironmentSupplies, CheckedFairnessGranularity, CheckedFairnessKind,
    CheckedFairnessSupply, CheckedFieldScope, CheckedFrameModification, CheckedGuaranteeMeasure,
    CheckedGuaranteeProgress, CheckedJson, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedNodeTag, CheckedOccurrence, CheckedOccurrenceRole, CheckedOperandEntry,
    CheckedOperationAnchorBody, CheckedOriginalDeclarationId, CheckedPackageEvidence,
    CheckedPackageLockV2, CheckedPackageNodeRef, CheckedPackageSidecarsRef,
    CheckedPackageSourceCorrespondenceRef, CheckedPackageV2, CheckedRational,
    CheckedRefinementStepRowRegion, CheckedScopedDeletion, CheckedSelection, CheckedSelectionRole,
    CheckedSemanticGraphV2, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRef,
    CheckedSourceRegion, CheckedTerm, DimensionTerm, LiteralKind, ModelForm, NominalBody,
    ProtocolCorrelationProvenance, ProtocolCorrelationRow, ProtocolForm, ScalarTypeForm, StateForm,
    TimedModelForm,
    ValueForm,
};

use self::node_index::{NodeIndex, WrittenGraph};
use crate::wire_id::{StructuralIds, StructuralKeys};
use filament_checked::model::probabilistic::{CheckedProbabilisticModel, Event, ProbForm};
use filament_checked::model::refinement::CheckedRefinement;
use filament_checked::model::semantic_graph::Operator;
use filament_checked::model::task::{
    Arrival, CheckedScheduleClaim, CheckedTaskSet, CheckedTaskSets, ScheduleClaim,
    SchedulingPolicy, Wcet,
};
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Bounds, Cancel, NodeKey, Origin, PathSegment, Role, Stop, StorageBudget};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::{PackageSourceMap, RawSourceRef, SourceRegion};
use fsl_foundation::Code;
use fsl_package_base::internal::checked_package as checked_data;
use fsl_semantics::check::quantity_spelling;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    AbstractionNodes, Binding, BindingValue, BodyTerm, DeclaringForm,
    FrameDeletesScoped, FrameModifies, FrameScope, FrameTerm, GroupMember, GroupTerm, LawRole,
    LeafTerm, LiteralValue, MeasureEntry, MemberTerm, NodeRef, NodeTag, OperationLaw, Owner,
    SemanticNode, SuppliesEntry, TimeNominalForm, TimeNominalOrigin, TupleMember, TupleTerm,
};
use fsl_semantics::source::RefinementFacts;
use fsl_semantics::value::nominal_payload::NominalPayload;
use fsl_semantics::value::{
    native_diagnostics_catalog, DefinitionReference, DefinitionRole, HeaderLayer, Member,
    ModelRole, NodeOwner, TemporalRole,
};
use ix_trace_rs::string_edge;

pub(crate) use super::TemporalClockSelection;
use super::CheckedPackage;
use crate::checked::Import;
use crate::operation_rows::{operation_body_rows, operation_effect_rows};
use crate::read::{
    AdmittedPackages, CheckedConstraintTarget, CheckedGuardPart,
    CheckedResetTarget, ClockComparison, ClockConstraintNode, ClockGuardNode, ClockResetNode,
    ImportViewRefusal, TimeInvariantNode, TimedModelNodes, TimedNodeMetadata, UrgencyNode,
};
use crate::refinement_body::refinement_body;
#[cfg(feature = "test-support")]
use crate::test_support::{DocumentNodeDiagnostics, WriteIndexDiagnostics};
#[cfg(any(test, feature = "test-support"))]
use crate::test_support::{EmitProbe, EmitProbeEvent, S4Phase, S4RetainedCounts};
use crate::{LinkRefusal, ResolvedDependency};
use crate::{SourceObjectMemberFacts, SourceObjectOperationFacts};
use fsl_package_base::EmitLimits;
use fsl_package_base::V2ReadLimits;
use fsl_package_read::source_operation::{
    declared_source_operations, source_identity_segment, source_node_for_declaration,
};
use fsl_package_read::source_read::{AdmittedPackageRead, EvaluationWitnessSupplier};
use fsl_semantics::library::{ImportView, LibraryName};
use time_source_lookup::{projected_clock_places, TimeSourceLookup, TimedClockPlaces};

/// Link a source graph with the exact owner its emissions run under.
/// Source checking without this preparation remains valid for evaluation.
/// Later emissions retain this owner's ledger prefix, native work/storage
/// limits and cancellation identity. They do not reconstruct its allowance.
///
/// # Errors
/// Refuses an owner from another original source check.
#[cfg(feature = "std")]
#[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
pub fn link_prepared(
    graph: SourceCheckedGraph,
    mut owner: crate::UseEmissionBudget,
) -> Result<CheckedPackage, EmitRefusal> {
    if !owner.prepared_for(&graph) {
        return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
    }
    owner.reserve_source_grant()?;
    let mut package = CheckedPackage::link(graph);
    checked_data::set_source_use_owner(&mut package, owner.shared_state());
    Ok(package)
}

/// Whether `package` was linked from a prepared source owner.
#[cfg(feature = "std")]
#[must_use]
pub fn has_original_source_operation(package: &CheckedPackage) -> bool {
    checked_data::source_use_owner(package).is_some()
}

/// Explicitly resume the original source preparation/emission operation.
/// Repeated passes keep its cumulative consumption and first denial.
///
/// # Errors
/// Refuses absent, foreign, or poisoned original ownership.
#[cfg(feature = "std")]
#[implements("FSpec-FR-322-AC-666")]
pub fn original_source_operation(
    package: &CheckedPackage,
) -> Result<crate::SourceEmissionOperation<'_>, EmitRefusal> {
    crate::SourceEmissionOperation::original(package)
}

/// Open an independent caller-owned E4 operation by borrowing authenticated
/// immutable source captures.
///
/// # Errors
/// Refuses absent/foreign capture ownership or rebinding a caller's owner.
#[cfg(feature = "std")]
#[implements("FSpec-FR-322-AC-666")]
pub fn source_emission_operation<'a>(
    package: &'a CheckedPackage,
    owner: &'a mut crate::UseEmissionBudget,
) -> Result<crate::SourceEmissionOperation<'a>, EmitRefusal> {
    crate::SourceEmissionOperation::caller(package, owner)
}

/// The E4 link step with a dependency closure (ADR-011 §2.1 E4, §4
/// dependency binding): `graph` linked with each import's checked package.
/// The closure takes the imports and every dependency's own closure; two
/// selections of one library name unify only when their canonical bytes are
/// equal (FR-307).
///
/// # Errors
/// Returns the original link refusal without a partial package.
#[cfg(feature = "std")]
#[implements("FR-640-AC-17")]
pub fn link_with(
    graph: SourceCheckedGraph,
    imports: Vec<Import>,
    emit: EmitLimits,
) -> Result<CheckedPackage, LinkRefusal> {
    let mut dependencies: BTreeMap<LibraryName, Arc<CheckedPackage>> = BTreeMap::new();
    let mut selections: BTreeMap<LibraryName, ResolvedDependency> = BTreeMap::new();
    let mut dependency_emissions = BTreeMap::new();
    let direct_imports = imports
        .iter()
        .map(|import| import.identity.clone())
        .collect();
    for import in imports {
        let linked = check_dependency_emission(&import, emit)?;
        let direct = checked_data::direct_selection(Arc::clone(&import.package));
        let transitive =
            checked_data::selections(&import.package)
                .iter()
                .map(|(identity, resolved)| {
                    (
                        identity.clone(),
                        checked_data::via_selection(&import, resolved),
                        checked_data::link_snapshot::<request::LinkSnapshot>(&import.package)
                            .and_then(|snapshot| snapshot.0.get(identity))
                            .cloned(),
                    )
                });
        let entries: Vec<_> = core::iter::once((import.identity.clone(), direct, Some(linked)))
            .chain(transitive)
            .collect();
        for (identity, resolved, linked) in entries {
            unify(
                &mut selections,
                &mut dependency_emissions,
                identity,
                resolved,
                linked,
            )?;
        }
        dependencies.insert(import.identity, import.package);
    }
    Ok(checked_data::linked(
        graph,
        dependencies,
        selections,
        request::LinkSnapshot(dependency_emissions),
        direct_imports,
    ))
}

/// Link imports and retain the owner of this original prepared source check.
///
/// # Errors
/// Preserves ordinary linking failures. A caller must prepare this exact graph.
#[cfg(feature = "std")]
#[implements("FSpec-FR-322-AC-665", "FSpec-FR-322-AC-666")]
pub fn link_with_prepared(
    graph: SourceCheckedGraph,
    imports: Vec<Import>,
    emit: EmitLimits,
    mut owner: crate::UseEmissionBudget,
) -> Result<CheckedPackage, LinkRefusal> {
    if !owner.prepared_for(&graph) {
        return Err(LinkRefusal::SourceUseOwnerRequired);
    }
    owner
        .reserve_source_grant()
        .map_err(LinkRefusal::SourceCapture)?;
    let mut package = link_with(graph, imports, emit)?;
    checked_data::set_source_use_owner(&mut package, owner.shared_state());
    Ok(package)
}

/// Reuse or emit complete bytes for the selected graph under its imported name.
#[cfg(feature = "std")]
#[implements("FR-640-AC-17")]
fn check_dependency_emission(
    import: &Import,
    emit: EmitLimits,
) -> Result<Arc<Emission>, LinkRefusal> {
    let emission = match remembered_emission(&import.package) {
        Some(emission) => emission,
        None => {
            let emitted = if checked_data::source_use_owner(&import.package).is_some() {
                original_source_operation(&import.package)
                    .and_then(|mut operation| operation.emit(&crate::EmitRequest::new(emit)))
            } else {
                crate::emit(&import.package, &crate::EmitRequest::new(emit))
            };
            emitted.map_err(|refusal| LinkRefusal::DependencyEmission {
                identity: import.identity.clone(),
                refusal: Some(Box::new(refusal)),
            })?
        }
    };
    if !emission.omitted().is_empty() {
        return Err(LinkRefusal::DependencyEmission {
            identity: import.identity.clone(),
            refusal: None,
        });
    }
    if emission.package().name() != import.identity.as_str() {
        return Err(LinkRefusal::IdentityMismatch {
            expected: import.identity.clone(),
            actual: emission.package().name().into(),
        });
    }
    Ok(emission)
}

/// Add one library of the closure: its selection, and the emission it was
/// linked at. One identity reached twice unifies only when both hold the same
/// canonical bytes (FR-307).
#[cfg(feature = "std")]
#[implements("FR-640-AC-17")]
fn unify(
    selections: &mut BTreeMap<LibraryName, ResolvedDependency>,
    emissions: &mut BTreeMap<LibraryName, Arc<Emission>>,
    identity: LibraryName,
    resolved: ResolvedDependency,
    linked: Option<Arc<Emission>>,
) -> Result<(), LinkRefusal> {
    if let Some(existing) = selections.get(&identity) {
        let held = emissions.get(&identity).map(|held| held.package().bytes());
        return if held == linked.as_deref().map(|linked| linked.package().bytes()) {
            Ok(())
        } else {
            Err(LinkRefusal::ConflictingDefinition {
                selections: Box::new([existing.clone(), resolved]),
                identity,
            })
        };
    }
    let linked = linked.ok_or_else(|| LinkRefusal::DependencyEmission {
        identity: identity.clone(),
        refusal: None,
    })?;
    emissions.insert(identity.clone(), linked);
    selections.insert(identity, resolved);
    Ok(())
}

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
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) trait EmitProbe {
    fn repeated_operand_rewrite(&self) -> bool {
        false
    }
    fn repeated_read_index_rewrite(&self) -> bool {
        false
    }
    fn repeated_compile_index_rewrites(&self) -> bool {
        false
    }
    fn event(&mut self, event: EmitProbeEvent<'_>);
}

/// A borrowed observer observes as the one it borrows.
impl<T: EmitProbe + ?Sized> EmitProbe for &mut T {
    fn repeated_operand_rewrite(&self) -> bool {
        (**self).repeated_operand_rewrite()
    }
    fn repeated_read_index_rewrite(&self) -> bool {
        (**self).repeated_read_index_rewrite()
    }
    fn repeated_compile_index_rewrites(&self) -> bool {
        (**self).repeated_compile_index_rewrites()
    }
    fn event(&mut self, event: EmitProbeEvent<'_>) {
        (**self).event(event);
    }
}

pub(crate) struct NoopEmitProbe;
impl EmitProbe for NoopEmitProbe {
    fn event(&mut self, _event: EmitProbeEvent<'_>) {}
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(missing_docs)]
#[cfg(not(any(test, feature = "test-support")))]
pub(crate) enum S4Phase {
    PreLockGraphTemporal,
    Lock,
    Inspection,
    Index,
    ProducerTemporalClaimTerm,
    SourceRequirementOperand,
    FinalEncode,
    RetainedPostEncode,
    RetainedSummary,
    RetainedDisposition,
    RetainedEmissionAssembly,
    RetainedIdentitySelection,
}

/// Retained-path counts for interpreting the S4 subphase timings.
#[derive(Clone, Copy, Debug, Default)]
#[cfg(not(any(test, feature = "test-support")))]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub(crate) struct S4RetainedCounts {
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
#[cfg(not(any(test, feature = "test-support")))]
#[cfg_attr(
    not(any(test, feature = "test-support")),
    allow(
        dead_code,
        reason = "read only by test-support observers; shipped builds pass NoopEmitProbe"
    )
)]
pub(crate) enum EmitProbeEvent<'a> {
    NodeIdSlotVisited,
    ReadIndexWork(usize),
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

/// Build the writer's temporal clock selection from its typed source clock.
pub fn temporal_clock_selection(
    source: fsl_foundation::source::provenance::RawSourceRef,
    declaration_span: fsl_foundation::Span,
    clock: filament_contract_model::ClockConfiguration,
) -> TemporalClockSelection {
    let definition = profile_definition(clock_profile(&clock));
    fsl_package_base::internal::temporal_clock_selection(
        source,
        declaration_span,
        clock,
        definition,
        None,
    )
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

/// The bounds and the storage budget one emission step admits its work under,
/// passed together so a step names them once.
#[derive(Clone, Copy)]
struct Admission<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

/// The package an emission step reads and the limits it emits under.
#[derive(Clone, Copy)]
struct PackageLimits<'g> {
    package: &'g CheckedPackage,
    limits: EmitLimits,
}

/// The node rows and source-map entries an emission step appends to.
struct RowSink<'a> {
    nodes: &'a mut Vec<CheckedSemanticNodeV2>,
    source_map: &'a mut Vec<CheckedSourceMapEntry>,
}

/// A scalar type node to push: its id, its form name and its source region.
struct ScalarTypeNode<'a> {
    id: &'a CheckedNodeId,
    form: &'a str,
    region: &'a CheckedSourceRegion,
}

/// The place node of each clock and the unit node a timed model's clauses
/// are written against.
#[derive(Clone, Copy)]
struct ClockPlaces<'a> {
    places: &'a [CheckedNodeId],
    unit: &'a CheckedNodeId,
}

/// The rows a rename rewrites in place.
struct RenamedRows<'a> {
    nodes: &'a mut [CheckedSemanticNodeV2],
    source_map: &'a mut [CheckedSourceMapEntry],
    term_data: &'a mut Option<filament_contract_model::CheckedTermDataV2>,
}

/// The emitted node id of each node key, and the id its producer assigned.
#[derive(Clone, Copy)]
struct NodeIdMaps<'a> {
    emitted: &'a HashMap<NodeKey, CheckedNodeId>,
    producer: &'a HashMap<NodeKey, CheckedNodeId>,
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
struct OutputSteps {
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

impl OutputSteps {
    fn new(limits: EmitLimits) -> Self {
        Self {
            bound: fsl_package_base::internal::emit_limit_values(&limits).0,
            charged: 0,
        }
    }

    fn over(&self) -> EmitRefusal {
        fsl_package_base::EmitRefusal::OutputLimit(output_limit(
            self.bound,
            u128::from(self.bound).saturating_add(1),
        ))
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
            Err(fsl_package_base::EmitRefusal::OutputLimit(_)) => Err(self.over()),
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
fn locate_output_limit(
    refusal: EmitRefusal,
    graph: &SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> EmitRefusal {
    let fsl_package_base::EmitRefusal::OutputLimit(limit) = refusal else {
        return refusal;
    };
    if limit.locus().is_some() {
        return fsl_package_base::EmitRefusal::OutputLimit(limit);
    }
    let first = match graph.occurrences(bounds, storage) {
        Ok(mut occurrences) => occurrences.next(),
        Err(stop) => return stop.into(),
    };
    let locus = match first
        .map(|(node, origin, _)| filament_exact::Location::construct(node, origin, bounds, storage))
        .transpose()
    {
        Ok(location) => location.map(fsl_foundation::diagnostic::Locus::Occurrence),
        Err(stop) => return stop.into(),
    };
    fsl_package_base::EmitRefusal::OutputLimit(limit.at(locus))
}

pub use fsl_package_base::internal::source::{ProtocolEmissionAggregate, ProtocolEmissionResult};

/// Per-protocol results and the aggregate emission decision.
pub struct ProtocolEmission<'a> {
    results: Vec<ProtocolEmissionResult<'a>>,
    aggregate: ProtocolEmissionAggregate<'a>,
    emission: Option<Emission>,
}

impl ProtocolEmission<'_> {
    /// Protocol results in source declaration order.
    pub fn results(&self) -> &[ProtocolEmissionResult<'_>] {
        &self.results
    }

    /// The aggregate admission result.
    pub fn aggregate(&self) -> &ProtocolEmissionAggregate<'_> {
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
            ProtocolEmissionResult::Refused { refusal, .. } => Some(*refusal),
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
        .ok_or(fsl_package_base::EmitRefusal::UnresolvedNodeReference)
}

/// The structural kernel key of an id this emitter built, which holds no
/// index segment, read through the task's key memo. An id read from a
/// package resolves against that package's graph instead
/// ([`crate::wire_id::WireGraph::key`]).
fn admitted_key(
    keys: &mut StructuralKeys,
    id: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, EmitRefusal> {
    keys.key(id, bounds, storage)
        .map_err(|error| wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant))
}

/// A key conversion's refusal: a stop stays the caller's stop, and any other
/// failure is `otherwise`.
fn wire_id_refusal(error: crate::wire_id::WireIdError, otherwise: EmitRefusal) -> EmitRefusal {
    match error {
        crate::wire_id::WireIdError::Stopped(stop) => stop.into(),
        _ => otherwise,
    }
}

/// The Contract IR occurrence `origin` names, as [`emit`] writes it
/// on a node. `None` for a role FR-322 does not name.
pub fn checked_occurrence(origin: &Origin) -> Option<CheckedOccurrence> {
    Some(CheckedOccurrence {
        role: producer_occurrence_role(origin)?,
        ordinal: origin.ordinal(),
    })
}

pub(super) fn occurrence_has_role(origin: &Origin, role: CheckedOccurrenceRole) -> bool {
    origin.role().as_str() == role.as_wire()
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
    source_graph: Option<&'g SourceCheckedGraph>,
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
                    reward_function_check_mode(graph.checked().probabilistic_model(), &self.key)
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
        bounds: &Bounds,
        storage: &StorageBudget,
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
                    let value = fsl_foundation::node_wire::node_key_to_json(
                        group.anchor(),
                        bounds,
                        storage,
                    )?;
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
            body: checked_body(ids, node, self.tag, selected_models, bounds, storage)?,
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    // A model-owned nominal node's values are read from the selected
    // document: its body is the empty aggregate (FR-322 "Model-owned
    // members"). Other nominal nodes are emitted from their payload.
    if let (Some(nominal), false) = (
        node.nominal_payload(),
        matches!(node.owner(), Some(Owner::Model(_))),
    ) {
        return nominal_term(ids, &node.key(), nominal, selected_models, bounds, storage);
    }
    let BodyTerm::Aggregate(aggregate) = node.body() else {
        return checked_term(ids, node.body(), bounds, storage);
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
                    member_term(ids, context, bounds, storage)?,
                    member_term(ids, operation, bounds, storage)?,
                    member_term(ids, frame, bounds, storage)?,
                ],
                execution_point: Some(point.point().clone()),
            },
        )));
    }
    checked_term(ids, node.body(), bounds, storage)
}

fn checked_rational(
    value: &filament_exact::Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedRational, Stop> {
    Ok(CheckedRational {
        numerator: value.numerator().to_decimal_text(bounds, storage)?.as_str().into(),
        denominator: value.denominator().to_decimal_text(bounds, storage)?.as_str().into(),
    })
}

/// Convert admitted nominal facts without reading an identity back out of a
/// structural key. Enum ordering and conversion factors are payload facts.
fn nominal_term(
    ids: &StructuralIds,
    node: &NodeKey,
    payload: &NominalPayload,
    selected_models: &BTreeSet<&str>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
                .map(|(base, exponent)| {
                    Ok(DimensionTerm {
                        dimension_node_id: node_id(ids, base),
                        exponent: exponent.to_decimal_text(bounds, storage)?.as_str().into(),
                    })
                })
                .collect::<Result<_, Stop>>()?;
            NominalBody::try_dimension(dimension.is_base(), terms)
        }
        NominalPayload::Unit(unit) => NominalBody::try_unit(
            node_id(ids, unit.dimension()),
            unit.target().map(|key| node_id(ids, key)),
            checked_rational(unit.factor(), bounds, storage)?,
            checked_rational(unit.offset(), bounds, storage)?,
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
                        fsl_package_base::EmitRefusal::ForeignDimensionOperand {
                            node: Box::new(node_id(ids, node)),
                            operand: Box::new(node_id(ids, operand)),
                        }
                    })?;
                    Ok(CheckedDimensionOperand::Package(CheckedPackageNodeRef {
                        package: operand.package().into(),
                        node: declared,
                    }))
                } else {
                    Err(fsl_package_base::EmitRefusal::ForeignDimensionOperand {
                        node: Box::new(node_id(ids, node)),
                        operand: Box::new(node_id(ids, operand)),
                    })
                }
            });
            NominalBody::try_dimension_equivalence(
                [first?, second?],
                checked_rational(equivalence.scale(), bounds, storage)?,
            )
        }
    };
    Ok(CheckedTerm::NominalBody(Box::new(body.map_err(encoding)?)))
}

#[implements("FR-383-AC-70")]
fn checked_term(
    ids: &StructuralIds,
    term: &BodyTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    match term {
        BodyTerm::Leaf(leaf) => leaf_term(ids, leaf, bounds, storage),
        BodyTerm::Aggregate(aggregate) => Ok(CheckedTerm::Aggregate {
            members: aggregate
                .members
                .iter()
                .map(|value| member_term(ids, value, bounds, storage))
                .collect::<Result<_, _>>()?,
            temporal_profile: aggregate.temporal_profile.map(profile_definition),
        }),
        BodyTerm::Application(application) => {
            let mut arguments = application
                .arguments
                .iter()
                .map(|value| member_term(ids, value, bounds, storage))
                .collect::<Result<Vec<_>, _>>()?;
            if application.operator == Operator::ProtocolControl {
                if let Some(Member::ProfileOperator { operator }) = application.operation.member() {
                    reference_sets::order_protocol_sets(operator.as_str(), &mut arguments)?;
                }
            }
            Ok(CheckedTerm::Application {
                operator: application_operator(application.operator),
                operation: operation_term(ids, &application.operation, bounds, storage)?,
                result_type: admitted_id(ids, &application.result_type)?,
                arguments,
                temporal_profile: application.temporal_profile.map(profile_definition),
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
fn leaf_term(
    ids: &StructuralIds,
    leaf: &LeafTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(match leaf {
        LeafTerm::Literal { ty, value } => {
            literal_value(admitted_id(ids, ty)?, value, bounds, storage)?
        }
        LeafTerm::Reference { target } => CheckedTerm::Reference {
            target: admitted_id(ids, target)?,
        },
        LeafTerm::DependencyReference { node } => {
            let key = node
                .admitted()
                .ok_or(fsl_package_base::EmitRefusal::UnresolvedNodeReference)?;
            CheckedTerm::DependencyReference {
                package: key.view().package().into(),
                node: node_id(ids, key),
            }
        }
    })
}

fn group_term(
    ids: &StructuralIds,
    group: &GroupTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Aggregate {
        members: group
            .members
            .iter()
            .map(|member| match member {
                GroupMember::Leaf(leaf) => leaf_term(ids, leaf, bounds, storage),
                GroupMember::Binding(binding) => Ok(CheckedTerm::Binding {
                    name: binding.name.as_str().into(),
                    binder: None,
                    value: Box::new(leaf_term(ids, &binding.value, bounds, storage)?),
                }),
            })
            .collect::<Result<_, _>>()?,
        temporal_profile: None,
    })
}

fn tuple_term(
    ids: &StructuralIds,
    tuple: &TupleTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    Ok(CheckedTerm::Aggregate {
        members: tuple
            .members
            .iter()
            .map(|member| match member {
                TupleMember::Leaf(leaf) => leaf_term(ids, leaf, bounds, storage),
                TupleMember::Group(group) => group_term(ids, group, bounds, storage),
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
    bounds: &'i Bounds,
    storage: &'i StorageBudget,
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
        let (ids, bounds, storage) = (self.ids, self.bounds, self.storage);
        Ok(match member {
            MemberTerm::Leaf(leaf) => Entered::Done(leaf_term(ids, leaf, bounds, storage)?),
            MemberTerm::Group(group) => Entered::Done(group_term(ids, group, bounds, storage)?),
            MemberTerm::Binding(binding) => {
                let value = match &binding.value {
                    BindingValue::Leaf(leaf) => leaf_term(ids, leaf, bounds, storage)?,
                    BindingValue::Group(group) => group_term(ids, group, bounds, storage)?,
                    BindingValue::Tuple(tuple) => tuple_term(ids, tuple, bounds, storage)?,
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

fn member_term(
    ids: &StructuralIds,
    member: &MemberTerm,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    fsl_foundation::walk::fold(
        &mut MemberFold {
            ids,
            bounds,
            storage,
            members: PhantomData,
        },
        member,
    )
}

#[implements("FR-093-AC-19")]
fn literal_value(
    type_id: CheckedNodeId,
    value: &LiteralValue,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    use serde_json::json;
    fn rational(
        value: &filament_exact::Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<String, Stop> {
        let numerator = value.numerator().to_decimal_text(bounds, storage)?;
        if value.is_integer() {
            return Ok(numerator.as_str().into());
        }
        let denominator = value.denominator().to_decimal_text(bounds, storage)?;
        Ok(format!("{numerator}/{denominator}"))
    }
    let (value_kind, value) = match value {
        LiteralValue::Boolean(value) => (LiteralKind::Boolean, json!(value)),
        LiteralValue::Integer(value) => (
            LiteralKind::Integer,
            json!(value.to_decimal_text(bounds, storage)?.as_str()),
        ),
        LiteralValue::Count(value) => (LiteralKind::Integer, json!(value)),
        LiteralValue::Rational(value) => (
            LiteralKind::Rational,
            json!(rational(value, bounds, storage)?),
        ),
        LiteralValue::Decimal(value) => (LiteralKind::Decimal, json!(value)),
        LiteralValue::Float32Bits(value) => {
            (LiteralKind::Float32Bits, json!(format!("{value:08x}")))
        }
        LiteralValue::Float64Bits(value) => {
            (LiteralKind::Float64Bits, json!(format!("{value:016x}")))
        }
        LiteralValue::Quantity(value) => (
            LiteralKind::Quantity,
            json!(rational(value, bounds, storage)?),
        ),
        LiteralValue::ClockBound(value) => (
            LiteralKind::Quantity,
            json!(quantity_spelling(value, bounds, storage)?),
        ),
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
#[implements("IR-FR-038-AC-644", "FR-105-AC-20")]
fn operation_term(
    ids: &StructuralIds,
    operation: &fsl_semantics::check::Operation,
    bounds: &Bounds,
    storage: &StorageBudget,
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
    let (mut member, execution_point) = match operation.member() {
        Some(value) => {
            let (member, point) = member_value(ids, value, bounds, storage)?;
            (Some(member), point)
        }
        None => (None, None),
    };
    if let Some(ir::CheckedOperationMember::StateClause {
        imported_operation, ..
    }) = &mut member
    {
        *imported_operation = operation
            .imported_operation_position()
            .map(|position| ir::CheckedImportedOperationClause { position });
    }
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    (
        filament_contract_model::CheckedOperationMember,
        Option<filament_contract_model::ExecutionPoint>,
    ),
    EmitRefusal,
> {
    use filament_contract_model as ir;
    let admit = |value: filament_exact::Integer| {
        let value = ir::CheckedOperationInteger::new(value, bounds, storage)?;
        filament_exact::StorageBox::admitted(value, bounds, storage)
    };
    let integer = |value: u64| admit(filament_exact::Integer::from(value));
    let rational = |value: &filament_exact::Rational| -> Result<_, Stop> {
        Ok(ir::CheckedOperationRational {
            numerator: admit(value.numerator().checked_copy(bounds, storage)?)?,
            denominator: admit(value.denominator().checked_copy(bounds, storage)?)?,
        })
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
            position: integer(*position)?,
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
            ir::CheckedOperationMember::StateClause {
                clause,
                imported_operation: None,
            }
        }
        Member::TemporalInterval { interval } => ir::CheckedOperationMember::TemporalInterval {
            interval: interval
                .map(|interval| -> Result<_, Stop> {
                    Ok(ir::CheckedOperationInterval::Integer {
                        lower: integer(interval.lower())?,
                        upper: match interval.upper() {
                            filament_semantic_value::bound::TemporalUpper::Finite(value) => {
                                Some(integer(value)?)
                            }
                            filament_semantic_value::bound::TemporalUpper::Open => None,
                        },
                    })
                })
                .transpose()?,
        },
        Member::TimedInterval(timed) => ir::CheckedOperationMember::TemporalInterval {
            interval: Some(ir::CheckedOperationInterval::Timed {
                lower: rational(&timed.lower)?,
                upper: timed.upper.as_ref().map(|upper| rational(upper)).transpose()?,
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

fn adapter_path(path: &fsl_semantics::check::RustPath) -> Vec<Box<str>> {
    path.as_str().split("::").map(Into::into).collect()
}

fn abstraction_term(
    ids: &StructuralIds,
    abstraction: &fsl_semantics::check::AbstractionTerm,
) -> Result<CheckedTerm, EmitRefusal> {
    let mut temporary_view_ids = BTreeMap::new();
    let mut temporary_view_ordinal = 0_u64;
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
                identity: object.identity().map(|field| CheckedAbstractionIdentity {
                    field: field.into(),
                }),
                constructor: object
                    .adapters()
                    .constructor
                    .as_ref()
                    .map(|(path, arguments)| CheckedAbstractionConstructor {
                        path: adapter_path(path),
                        arguments: arguments.iter().map(|arg| arg.as_str().into()).collect(),
                    }),
                fields: object
                    .field_names()
                    .map(|(name, rust_field)| {
                        let getter = object
                            .adapters()
                            .getters
                            .iter()
                            .find(|(field, _)| field.as_str() == name);
                        let selector = match (rust_field, getter) {
                            (Some(field), None) => {
                                CheckedAbstractionFieldSelector::Field(field.into())
                            }
                            (None, Some((_, getter))) => {
                                CheckedAbstractionFieldSelector::Getter(adapter_path(getter))
                            }
                            _ => return Err(EmitRefusal::SourceMapInvariant),
                        };
                        let view_data = wire_value_view(
                            ids,
                            object
                                .field_view(name)
                                .ok_or(EmitRefusal::SourceMapInvariant)?,
                            &mut temporary_view_ids,
                            &mut temporary_view_ordinal,
                        )?;
                        let view = serde_json::from_value(view_data)
                            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
                        Ok(CheckedAbstractionField {
                            name: name.into(),
                            selector,
                            conversion: object
                                .adapters()
                                .conversions
                                .iter()
                                .find(|(field, _)| field.as_str() == name)
                                .map(|(_, [forward, inverse])| CheckedAbstractionConversion {
                                    forward: adapter_path(forward),
                                    inverse: adapter_path(inverse),
                                }),
                            view,
                        })
                    })
                    .collect::<Result<_, EmitRefusal>>()?,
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
    let relationships = abstraction
        .relationships()
        .iter()
        .map(|relationship| {
            Ok(CheckedAbstractionRelationship {
                relationship: admitted_id(ids, relationship.relationship())?,
                collection: relationship
                    .collection()
                    .iter()
                    .map(|part| part.as_str().into())
                    .collect(),
                source: relationship.source().into(),
                target: relationship.target().into(),
                source_position: relationship.source_position().map(Into::into),
                target_position: relationship.target_position().map(Into::into),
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
                outcomes: frame.adapters().outcomes.as_ref().map(|outcomes| {
                    outcomes
                        .iter()
                        .map(|(path, tag)| CheckedAbstractionOutcome {
                            path: path.iter().map(|segment| segment.as_str().into()).collect(),
                            tag: tag.as_str().into(),
                        })
                        .collect()
                }),
                type_arguments: frame
                    .adapters()
                    .type_arguments
                    .as_ref()
                    .map(|paths| paths.iter().map(adapter_path).collect()),
                effects: frame.adapters().effects.as_ref().map(|effects| {
                    effects
                        .iter()
                        .map(|effect| effect.as_str().into())
                        .collect()
                }),
                executor: frame.adapters().executor.as_ref().map(adapter_path),
                parameters: frame
                    .parameters()
                    .map(|(name, rust_parameter)| {
                        let view_data = wire_value_view(
                            ids,
                            frame
                                .parameter_view(name)
                                .ok_or(EmitRefusal::SourceMapInvariant)?,
                            &mut temporary_view_ids,
                            &mut temporary_view_ordinal,
                        )?;
                        let view = serde_json::from_value(view_data)
                            .map_err(|_| EmitRefusal::SourceMapInvariant)?;
                        Ok(CheckedAbstractionParameter {
                            name: name.into(),
                            parameter_ident: rust_parameter.into(),
                            view,
                        })
                    })
                    .collect::<Result<_, EmitRefusal>>()?,
                result_view: frame
                    .result_view()
                    .map(|value_view| {
                        let view_data = wire_value_view(
                            ids,
                            value_view,
                            &mut temporary_view_ids,
                            &mut temporary_view_ordinal,
                        )?;
                        serde_json::from_value(view_data)
                            .map_err(|_| EmitRefusal::SourceMapInvariant)
                    })
                    .transpose()?,
            })
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    let mut term = CheckedTerm::AbstractionRelation {
        objects,
        populations,
        relationships,
        frames,
    };
    term.map_node_ids(|id| {
        Some(
            temporary_view_ids
                .get(id)
                .cloned()
                .unwrap_or_else(|| id.clone()),
        )
    });
    Ok(term)
}

fn wire_value_view(
    ids: &StructuralIds,
    view: &fsl_semantics::check::ValueViewEntry,
    temporary_ids: &mut BTreeMap<CheckedNodeId, CheckedNodeId>,
    next_ordinal: &mut u64,
) -> Result<serde_json::Value, EmitRefusal> {
    let type_node = view
        .type_node()
        .admitted()
        .ok_or(EmitRefusal::UnresolvedNodeReference)?;
    let temporary_id: CheckedNodeId = serde_json::from_value(serde_json::json!({
        "package": "fsl-value-view-temporary",
        "path": [format!("view-{}", *next_ordinal)],
        "ordinal": 0,
    }))
    .map_err(|_| EmitRefusal::SourceMapInvariant)?;
    *next_ordinal = next_ordinal
        .checked_add(1)
        .ok_or(EmitRefusal::SourceMapInvariant)?;
    temporary_ids.insert(temporary_id.clone(), node_id(ids, type_node));
    let type_id = serde_json::to_value(temporary_id)
        .map_err(|_| EmitRefusal::SourceMapInvariant)?;
    let members = view
        .members()
        .map(|(name, rust_name, nested)| {
            Ok(serde_json::json!({
                "name": name,
                "rust_name": rust_name,
                "view": wire_value_view(ids, nested, temporary_ids, next_ordinal)?,
            }))
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    Ok(serde_json::json!({
        "type": type_id,
        "members": members,
    }))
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
                (
                    position,
                    fsl_package_base::internal::omitted_node(node, cause),
                )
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
            return Err(fsl_package_base::EmitRefusal::StaleProtocolReference {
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
fn recorded_occurrences<'g>(
    graph: &'g SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<HashMap<NodeKey, Recorded<'g>>, EmitRefusal> {
    let mut by_node: HashMap<NodeKey, Recorded<'g>> = HashMap::new();
    for (key, origin, location) in graph.occurrences(bounds, storage)? {
        let occurrence = CheckedOccurrence {
            role: checked_occurrence_role(&key, &origin)?,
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

/// The entries of `source_map` on each of `nodes`, in source-map order, from
/// one pass over it.
fn entries_of<'e>(
    nodes: impl Iterator<Item = &'e CheckedNodeId>,
    source_map: &'e [CheckedSourceMapEntry],
) -> BTreeMap<&'e CheckedNodeId, Vec<&'e CheckedSourceMapEntry>> {
    let mut entries: BTreeMap<_, Vec<_>> = nodes.map(|node| (node, Vec::new())).collect();
    if !entries.is_empty() {
        for entry in source_map {
            if let Some(held) = entries.get_mut(&entry.node_id) {
                held.push(entry);
            }
        }
    }
    entries
}

/// The one entry of `node` at `occurrence`; `None` when there is none or more
/// than one.
fn entry_of<'e>(
    entries: &BTreeMap<&'e CheckedNodeId, Vec<&'e CheckedSourceMapEntry>>,
    node: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
) -> Option<&'e CheckedSourceMapEntry> {
    let mut found = entries
        .get(node)?
        .iter()
        .filter(|entry| entry.role == occurrence.role && entry.ordinal == occurrence.ordinal);
    let entry = found.next()?;
    found.next().is_none().then_some(*entry)
}

/// Emit every authored related clause against its actual recorded control
/// occurrence and final full node id (FSpec FR-831). Canonical positions
/// were retained before lowering deduplicated the records.
#[ix_trace_rs::string_edge]
fn protocol_correlation_rows(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
) -> Result<Vec<ProtocolCorrelationRow>, EmitRefusal> {
    let mut rows = Vec::new();
    for protocol in graph.checked().protocols() {
        let mut ordinals = BTreeMap::new();
        for clause in protocol.slots().related() {
            let source_ordinal = ordinals.entry(clause.node()).or_insert(0u64);
            let key = graph
                .checked()
                .protocol_node_keys(protocol.name())
                .and_then(|keys| keys.nodes().get(&clause.node()))
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let control = emitted_node_ids
                .get(key)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let path = protocol
                .controls()
                .control(clause.node())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
                .path();
            let location = Location::root(
                filament_semantic_value::location::ExpressionOwner::TypeDeclaration {
                    name: fsl_semantics::check::protocol_site(
                        protocol.name(),
                        fsl_semantics::check::ProtocolSite::Control(path),
                    ),
                },
            );
            let mut recorded = graph
                .checked()
                .occurrences()
                .at(&location)
                .iter()
                .filter(|(node, origin)| node == key && origin.role().as_str() == "declaration");
            let (_, origin) = recorded
                .next()
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            if recorded.next().is_some() {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            let occurrence = checked_occurrence(origin)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let alias = protocol
                .relationships()
                .get(clause.relationship())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
                .name();
            let canonical_index = clause
                .canonical_index()
                .and_then(|index| u64::try_from(index).ok())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            rows.push(ProtocolCorrelationRow {
                control: control.clone(),
                occurrence,
                canonical_index,
                alias: alias.into(),
                source_ordinal: *source_ordinal,
            });
            *source_ordinal = source_ordinal
                .checked_add(1)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        }
    }
    let entries = entries_of(rows.iter().map(|row| &row.control), source_map);
    for row in &rows {
        if entry_of(&entries, &row.control, &row.occurrence)
            .is_none_or(|entry| entry.regions.is_empty())
        {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
    }
    drop(entries);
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
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<EqualityProducerEmissionRow>, EmitRefusal> {
    equality_producer_emission_rows_excluding(
        graph,
        emitted_node_ids,
        source_map,
        &HashSet::new(),
        &BTreeSet::new(),
        bounds,
        storage,
    )
}

#[implements("FR-940-AC-29", "NFR-141-AC-29")]
fn equality_producer_emission_rows_excluding(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
    omitted_nodes: &HashSet<NodeKey>,
    reset_equality_nodes: &BTreeSet<NodeKey>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        return Err(fsl_package_base::EmitRefusal::MissingEqualityIdentityContext { application });
    }
    if producer_identities.is_empty() {
        return Ok(Vec::new());
    }
    let expression_role = Role::construct("expression".into(), bounds, storage)?;
    // The order of two keys can walk a deep operand chain, so only the
    // equality applications are indexed, by the key's stored hash.
    let applications: HashSet<&NodeKey> = producer_identities
        .keys()
        .map(|(application, _)| application)
        .collect();
    let mut occurrences_by_location: HashMap<(NodeKey, Location), Vec<(NodeKey, Origin)>> =
        HashMap::new();
    for (node, origin, location) in graph.occurrences(bounds, storage)? {
        if origin.role() == &expression_role && applications.contains(&node) {
            occurrences_by_location
                .entry((node.clone(), location.clone()))
                .or_default()
                .push((node.clone(), origin.clone()));
        }
    }
    let entries_by_application = entries_of(
        applications
            .iter()
            .filter_map(|application| emitted_node_ids.get(*application)),
        source_map,
    );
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
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            };
            let Some(producer_data) = producer_data
                .get(&(application.clone(), expression_location.clone()))
                .map(|data| data.checked_copy(bounds, storage))
                .transpose()?
            else {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            };
            // A Boolean function body can also carry claim and declaration
            // occurrences at this same node and source location. Equality
            // producer identity belongs to its expression occurrence only.
            let Some(occurrences) =
                occurrences_by_location.get(&(application.clone(), expression_location.clone()))
            else {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            };
            if occurrences.len() != 1 {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            }
            let (node, origin) = &occurrences[0];
            let occurrence = checked_occurrence(origin).ok_or_else(|| {
                fsl_package_base::EmitRefusal::UnknownOccurrenceRole {
                    node: application.clone(),
                    role: origin.role().to_string(),
                }
            })?;
            let Some(source_map_entry) =
                entry_of(&entries_by_application, &checked_node, &occurrence).cloned()
            else {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            };
            if source_map_entry.regions.is_empty()
                || source_map_entry
                    .regions
                    .iter()
                    .any(|region| !package_sources.contains(&region.source))
            {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    },
                );
            }
            Ok(fsl_package_base::internal::equality_producer_emission_row(
                application.clone(),
                checked_node,
                occurrence,
                filament_exact::Location::construct(node.clone(), origin.clone(), bounds, storage)?,
                source_map_entry,
                producer_identity.checked_copy(bounds, storage)?,
                producer_data,
            ))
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
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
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

fn push_equality_fact_witness(
    row: &EqualityProducerEmissionRow,
    key: &NodeKey,
    fact: EqualityFactWitness,
    value_type: Option<Arc<filament_exact::ValueType>>,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    wire_nodes: &[CheckedSemanticNodeV2],
    witnesses: &mut Vec<EqualityFactWitnessRow>,
) -> Result<(), EmitRefusal> {
    let Some(structural_node) = emitted_node_ids.get(key).cloned() else {
        if key.package() != row.application().package() {
            return Ok(());
        }
        return Err(
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            },
        );
    };
    let Some(wire_node) = wire_nodes
        .iter()
        .find(|node| node.node_id == structural_node)
    else {
        if key.package() != row.application().package() {
            return Ok(());
        }
        return Err(
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                application: row.application().clone(),
            },
        );
    };
    witnesses.push(fsl_package_base::internal::equality_fact_witness_row(
        row.application().clone(),
        row.checked_node().clone(),
        row.occurrence().clone(),
        row.source_map_entry().clone(),
        key.clone(),
        structural_node,
        wire_node.owner.clone(),
        value_type,
        fact,
        true,
    ));
    Ok(())
}

fn validated_equality_operand_types(
    row: &EqualityProducerEmissionRow,
) -> Result<&[fsl_semantics::check::EqualityOperandTypeIdentity], EmitRefusal> {
    let identity_type_nodes = row.producer_identity().operand_type_nodes();
    let producer_facts = row.producer_data().operand_type_facts();
    let missing = || fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
        application: row.application().clone(),
    };
    if identity_type_nodes.len() != producer_facts.len()
        || identity_type_nodes
            .iter()
            .zip(producer_facts)
            .any(|(identity_fact, producer_fact)| {
                identity_fact.operand_position != producer_fact.operand_position
                    || identity_fact.role != producer_fact.role
                    || identity_fact.operand_position >= 2
            })
    {
        return Err(missing());
    }
    Ok(identity_type_nodes)
}

#[implements("FSpec-FR-322-AC-288")]
fn equality_fact_witness_rows(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    wire_nodes: &[CheckedSemanticNodeV2],
    rows: &[EqualityProducerEmissionRow],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<EqualityFactWitnessRow>, EmitRefusal> {
    let graph_nodes = graph
        .semantic_graph()
        .nodes()
        .map(|node| (node.key(), node))
        .collect::<HashMap<_, _>>();
    let mut witnesses = Vec::new();
    for row in rows {
        let identity_type_nodes = validated_equality_operand_types(row)?;
        for (identity_fact, producer_fact) in identity_type_nodes
            .iter()
            .zip(row.producer_data().operand_type_facts())
        {
            push_equality_fact_witness(
                row,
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
                Some(Arc::new(producer_fact.value_type.checked_copy(bounds, storage)?)),
                emitted_node_ids,
                wire_nodes,
                &mut witnesses,
            )?;
        }
        if matches!(
            row.producer_data().schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            let Some(BodyTerm::Application(application)) =
                graph_nodes.get(row.application()).map(|node| node.body())
            else {
                return Err(EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                });
            };
            for (position, (ordinal, key)) in row
                .producer_identity()
                .text_plan_type_nodes()
                .iter()
                .enumerate()
            {
                if position >= 2 {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                let expected_role = if application
                    .arguments
                    .get(position)
                    .and_then(|operand| equality_operand_conversion(operand, &graph_nodes))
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
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                let mut typed_facts = identity_type_nodes
                    .iter()
                    .zip(row.producer_data().operand_type_facts())
                    .filter(|(identity_fact, _)| {
                        identity_fact.operand_position == position
                            && identity_fact.role == expected_role
                            && identity_fact.node == *key
                    });
                let Some((_, typed_fact)) = typed_facts.next() else {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                };
                if typed_facts.next().is_some() {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                push_equality_fact_witness(
                    row,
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
                    Some(Arc::new(typed_fact.value_type.checked_copy(bounds, storage)?)),
                    emitted_node_ids,
                    wire_nodes,
                    &mut witnesses,
                )?;
            }
        }

        if row.producer_data().schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Enum
        {
            let enum_types = row
                .producer_data()
                .operand_type_facts()
                .iter()
                .filter(|fact| matches!(fact.value_type, filament_exact::ValueType::Enum(_)))
                .map(|fact| &fact.value_type)
                .collect::<Vec<_>>();
            let Some(enum_type) = enum_types.first() else {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    },
                );
            };
            if enum_types.iter().any(|other| *other != *enum_type) {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    },
                );
            }
            for (source_declaration, declaration, member, case, ordinal, ordered) in
                row.producer_identity().enum_member_facts()
            {
                let (source_declaration_node, declaration_node, member_node) =
                    enum_member_node_ids(
                        emitted_node_ids,
                        source_declaration,
                        declaration,
                        member,
                        row.application(),
                    )?;
                push_equality_fact_witness(
                    row,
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
                    Some(Arc::new(enum_type.checked_copy(bounds, storage)?)),
                    emitted_node_ids,
                    wire_nodes,
                    &mut witnesses,
                )?;
            }
        }

        if row.producer_data().schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Quantity
        {
            quantity_equality_witness_rows(
                row,
                &graph_nodes,
                emitted_node_ids,
                wire_nodes,
                &mut witnesses,
                bounds,
                storage,
            )?;
        }
    }
    Ok(witnesses)
}

/// Emit the quantity unit and dimension witnesses joined from checker identities.
#[implements("FSpec-FR-322-AC-288")]
fn quantity_equality_witness_rows(
    row: &EqualityProducerEmissionRow,
    graph_nodes: &HashMap<NodeKey, &SemanticNode>,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    wire_nodes: &[CheckedSemanticNodeV2],
    witnesses: &mut Vec<EqualityFactWitnessRow>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    let identity = row.producer_identity();
    for unit_fact in identity.unit_facts() {
        let Some(unit) = row.producer_data().units().get(unit_fact.unit_id.clone()) else {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        };
        let quantity_key = &unit_fact.structural_node;
        let exact_unit_key = match unit {
            filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                unit.key() == *quantity_key
            }
            filament_semantic_value::quantity::QuantityUnit::Compound(_) => graph_nodes
                .get(quantity_key)
                .is_some_and(|node| node.semantic_form() == ScalarTypeForm::CompoundUnit.as_wire()),
        };
        if !exact_unit_key {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        }
        let operand_position = unit_fact.operand_position;
        let role = match unit_fact.operand_role {
            fsl_semantics::check::EqualityUnitOperandRole::Source => EqualityUnitRole::Source,
            fsl_semantics::check::EqualityUnitOperandRole::ConversionTarget => {
                EqualityUnitRole::ConversionTarget
            }
        };
        {
            let type_id = emitted_node_ids.get(quantity_key).cloned().ok_or_else(|| {
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                }
            })?;
            push_equality_fact_witness(
                row,
                quantity_key,
                EqualityFactWitness::Unit {
                    unit_id: unit_fact.unit_id.clone(),
                    quantity_type: type_id,
                    operand_position,
                    role,
                },
                None,
                emitted_node_ids,
                wire_nodes,
                witnesses,
            )?;
            for dimension in &unit_fact.dimensions {
                let exact_role = match &unit {
                    filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                        match dimension.role {
                            fsl_semantics::check::EqualityDimensionRole::UnitDimension => {
                                dimension.node == unit.dimension_node() && dimension.ordinal == 0
                            }
                            fsl_semantics::check::EqualityDimensionRole::ConversionDimension => {
                                unit_fact.conversion_edges.iter().any(|edge| {
                                    graph_nodes
                                        .get(&edge.target)
                                        .and_then(|node| node.nominal_payload())
                                        .is_some_and(|payload| {
                                            matches!(
                                                payload,
                                                NominalPayload::Unit(target_unit)
                                                    if target_unit.dimension() == &dimension.node
                                            )
                                        })
                                })
                            }
                            fsl_semantics::check::EqualityDimensionRole::BaseDimension => unit_fact
                                .dimension_terms
                                .iter()
                                .any(|term| term.base == dimension.node),
                            fsl_semantics::check::EqualityDimensionRole::CompoundBase => false,
                        }
                    }
                    filament_semantic_value::quantity::QuantityUnit::Compound(compound) => {
                        dimension.role == fsl_semantics::check::EqualityDimensionRole::CompoundBase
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
                if dimension.unit_id != unit_fact.unit_id || !exact_dimension || !exact_role {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                push_equality_fact_witness(
                    row,
                    &dimension.node,
                    EqualityFactWitness::DimensionDeclaration {
                        unit_id: unit_fact.unit_id.clone(),
                        operand_position,
                        role: dimension.role,
                        ordinal: dimension.ordinal,
                    },
                    None,
                    emitted_node_ids,
                    wire_nodes,
                    witnesses,
                )?;
                // A unit of a base dimension carries that dimension
                // as its canonical base-dimension term. The IR
                // equality reader joins this separately from the
                // authored UnitDimension declaration row.
                if dimension.role == fsl_semantics::check::EqualityDimensionRole::UnitDimension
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
                    push_equality_fact_witness(
                        row,
                        &dimension.node,
                        EqualityFactWitness::DimensionDeclaration {
                            unit_id: unit_fact.unit_id.clone(),
                            operand_position,
                            role: fsl_semantics::check::EqualityDimensionRole::BaseDimension,
                            ordinal: 0,
                        },
                        None,
                        emitted_node_ids,
                        wire_nodes,
                        witnesses,
                    )?;
                }
            }
            for term in &unit_fact.dimension_terms {
                let exact_term = graph_nodes
                    .get(&term.declaration)
                    .and_then(|node| node.nominal_payload())
                    .and_then(|payload| match payload {
                        NominalPayload::Dimension(dimension) => dimension.terms().get(term.ordinal),
                        _ => None,
                    })
                    .is_some_and(|(base, exponent)| {
                        base == &term.base && exponent == &term.exponent
                    });
                if term.unit_id != unit_fact.unit_id || !exact_term {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                let base_node = emitted_node_ids.get(&term.base).cloned().ok_or_else(|| {
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    }
                })?;
                push_equality_fact_witness(
                    row,
                    &term.declaration,
                    EqualityFactWitness::DimensionTerm {
                        unit_id: unit_fact.unit_id.clone(),
                        operand_position,
                        ordinal: term.ordinal,
                        base: term.base.clone(),
                        base_node,
                        exponent: term.exponent.to_decimal_text(bounds, storage)?.as_str().into(),
                    },
                    None,
                    emitted_node_ids,
                    wire_nodes,
                    witnesses,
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
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
                let Some(NominalPayload::Unit(payload)) = graph_nodes
                    .get(&edge.source)
                    .and_then(|node| node.nominal_payload())
                else {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                };
                let target_node = emitted_node_ids.get(&edge.target).cloned().ok_or_else(|| {
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    }
                })?;
                push_equality_fact_witness(
                    row,
                    &edge.source,
                    EqualityFactWitness::ConversionEdge {
                        unit_id: unit_fact.unit_id.clone(),
                        operand_position,
                        ordinal: edge.ordinal,
                        target: edge.target.clone(),
                        target_node,
                        scale: checked_rational(payload.factor(), bounds, storage)?,
                        offset: checked_rational(payload.offset(), bounds, storage)?,
                    },
                    None,
                    emitted_node_ids,
                    wire_nodes,
                    witnesses,
                )?;
            }
        }
    }
    Ok(())
}

/// The conversions recognized by IR's equality operand projection.
fn equality_operand_conversion<'a>(
    operand: &MemberTerm,
    graph_nodes: &HashMap<NodeKey, &'a SemanticNode>,
) -> Option<&'a fsl_semantics::check::ApplicationTerm> {
    let MemberTerm::Leaf(LeafTerm::Reference { target }) = operand else {
        return None;
    };
    let BodyTerm::Application(convert) = graph_nodes.get(target.admitted()?)?.body() else {
        return None;
    };
    matches!(
        convert.operation.identity(),
        "filament.op.numeric.convert" | "filament.op.quantity.convert"
    )
    .then_some(convert)
}

/// Turns the checked equality decision and its exact occurrence witness into
/// FR-322's wire sidecar. The structural graph supplies operand type nodes;
/// the producer rows supply the schedule and occurrence-specific decision.
#[ix_trace_rs::string_edge]
fn checked_equality_term_data(
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    selected_model_members: &[(
        NodeKey,
        NodeKey,
        filament_contract_model::SelectedModelEnumMemberRow,
    )],
    rows: &[EqualityProducerEmissionRow],
    bounds: &Bounds,
    storage: &StorageBudget,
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
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        };
        let fsl_semantics::check::BodyTerm::Application(application_body) = application.body()
        else {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        };
        let operation = application_body.operation.identity();
        let operator_matches = match (
            row.producer_data().schedule(),
            row.producer_data().operator(),
        ) {
            (filament_semantic_value::declaration::EqualitySchedule::Float, _) => {
                operation == "filament.op.ieee.numeric_equal"
            }
            (_, filament_semantic_value::declaration::EqualityOperator::Equal) => {
                operation.ends_with(".eq")
            }
            (_, filament_semantic_value::declaration::EqualityOperator::NotEqual) => {
                operation.ends_with(".ne")
            }
        };
        if !operator_matches || application_body.arguments.len() != 2 {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        }
        let mut operands = Vec::with_capacity(2);
        let mut compared_type_keys = Vec::with_capacity(2);
        let mut quantity_type_keys = Vec::with_capacity(4);
        let checked_compared_type_keys = if matches!(
            row.producer_data().schedule(),
            filament_semantic_value::declaration::EqualitySchedule::Text
                | filament_semantic_value::declaration::EqualitySchedule::Plan
        ) {
            let identity_types = row.producer_identity().text_plan_type_nodes();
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
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    },
                );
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
        for (position, argument) in application_body.arguments.iter().enumerate() {
            let MemberTerm::Leaf(operand) = argument else {
                return Err(
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    },
                );
            };
            let lowered_compared_type_key = match operand {
                fsl_semantics::check::LeafTerm::Reference { target } => {
                    let Some(operand_node) = target.admitted().and_then(|key| graph_nodes.get(key))
                    else {
                        return Err(
                            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            },
                        );
                    };
                    let compared_type_key = operand_node.semantic_type().ok_or_else(|| {
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        }
                    })?;
                    compared_type_key
                }
                fsl_semantics::check::LeafTerm::Literal { ty, .. } => {
                    let Some(ty) = ty.admitted() else {
                        return Err(
                            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                                application: row.application().clone(),
                            },
                        );
                    };
                    ty.clone()
                }
                fsl_semantics::check::LeafTerm::DependencyReference { .. } => {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: row.application().clone(),
                        },
                    );
                }
            };
            let compared_type_key = checked_compared_type_keys
                .as_ref()
                .and_then(|keys| keys.get(position))
                .cloned()
                .unwrap_or_else(|| lowered_compared_type_key.clone());
            compared_type_keys.push(compared_type_key.clone());
            let mut source_type_key = match operand {
                fsl_semantics::check::LeafTerm::Literal { .. } => lowered_compared_type_key,
                fsl_semantics::check::LeafTerm::Reference { .. }
                | fsl_semantics::check::LeafTerm::DependencyReference { .. } => {
                    compared_type_key.clone()
                }
            };
            let conversion_target = if let Some(convert) =
                equality_operand_conversion(argument, &graph_nodes)
            {
                let missing = || EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                };
                source_type_key = match convert.arguments.as_slice() {
                    [MemberTerm::Leaf(LeafTerm::Reference { target })] => target
                        .admitted()
                        .and_then(|key| graph_nodes.get(key))
                        .and_then(|node| node.semantic_type()),
                    [MemberTerm::Leaf(LeafTerm::Literal { ty, .. })] => ty.admitted().cloned(),
                    _ => None,
                }
                .ok_or_else(missing)?;
                Some(
                    emitted_node_ids
                        .get(&compared_type_key)
                        .cloned()
                        .ok_or_else(missing)?,
                )
            } else {
                None
            };
            let source_type = emitted_node_ids
                .get(&source_type_key)
                .cloned()
                .ok_or_else(
                    || fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: row.application().clone(),
                    },
                )?;
            if row.producer_data().schedule()
                == filament_semantic_value::declaration::EqualitySchedule::Quantity
            {
                quantity_type_keys.push(source_type_key.clone());
                if conversion_target.is_some() {
                    quantity_type_keys.push(compared_type_key);
                }
            }
            operands.push(filament_contract_model::CheckedEqualityOperandDecision {
                operand: u8::try_from(position)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                source_type,
                conversion_target,
            });
        }
        let mut operands = operands.into_iter();
        let left = operands
            .next()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let right = operands
            .next()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let (operator, schedule) = checked_equality_wire_metadata(row, &compared_type_keys)?;
        let enum_members = if row.producer_data().schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Enum
        {
            equality_enum_members(
                &graph_nodes,
                emitted_node_ids,
                selected_model_members,
                row.application(),
                compared_type_keys
                    .first()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                row.producer_identity(),
            )?
        } else {
            Vec::new()
        };
        let units = if row.producer_data().schedule()
            == filament_semantic_value::declaration::EqualitySchedule::Quantity
        {
            equality_units(
                &graph_nodes,
                emitted_node_ids,
                row.application(),
                row.producer_data(),
                row.producer_identity(),
                quantity_type_keys,
                Admission { bounds, storage },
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
        clause_population_bounds: Vec::new(),
        clause_population_domains: Vec::new(),
        selected_function_names: None,
        use_locations: None,
    }))
}

#[implements("FSpec-FR-322-AC-288")]
fn checked_equality_wire_metadata(
    row: &EqualityProducerEmissionRow,
    compared_type_keys: &[NodeKey],
) -> Result<
    (
        filament_contract_model::CheckedEqualityOperator,
        filament_contract_model::CheckedEqualitySchedule,
    ),
    EmitRefusal,
> {
    let operator = if row.producer_data().schedule()
        == filament_semantic_value::declaration::EqualitySchedule::Float
    {
        filament_contract_model::CheckedEqualityOperator::Equal
    } else {
        match row.producer_data().operator() {
            filament_semantic_value::declaration::EqualityOperator::Equal => {
                filament_contract_model::CheckedEqualityOperator::Equal
            }
            filament_semantic_value::declaration::EqualityOperator::NotEqual => {
                filament_contract_model::CheckedEqualityOperator::NotEqual
            }
        }
    };
    if matches!(
        row.producer_data().schedule(),
        filament_semantic_value::declaration::EqualitySchedule::Text
            | filament_semantic_value::declaration::EqualitySchedule::Plan
    ) {
        let identity_types = row.producer_identity().text_plan_type_nodes();
        if identity_types.len() != 2
            || identity_types
                .iter()
                .enumerate()
                .any(|(position, (ordinal, key))| {
                    *ordinal != position || compared_type_keys.get(position) != Some(key)
                })
        {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: row.application().clone(),
                },
            );
        }
    }
    let schedule = match row.producer_data().schedule() {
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
    Ok((operator, schedule))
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
    current.ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
}

/// Checked composite declarations whose nodes can be emitted. A plan's
/// records belong to its isolated checking scope, alongside the unit's
/// ordinary types, and need the same producer identity rows.
#[implements("FSpec-FR-322-AC-480")]
fn emission_composites(
    graph: &SourceCheckedGraph,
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
                .filter_map(|synthesis| synthesis.plan().zip(synthesis.plan_facts()))
                .flat_map(|(plan, facts)| {
                    let shape = plan.shape();
                    facts
                        .scope()
                        .types()
                        .composites()
                        .filter(move |declaration| {
                            let key = declaration.key();
                            key == *shape.plan()
                                || key == *shape.state()
                                || key == *shape.step()
                                || key == *shape.arguments()
                                || shape.receiver_union() == Some(&key)
                                || shape.objects().values().any(|object| object == &key)
                        })
                }),
        )
        .filter(move |declaration| seen.insert(declaration.key()))
}

/// Map the source model's private package identities to the identities that
/// its emitted SourceOwner nodes carry. The source package keys remain useful
/// during checking, but they are not available to a package reader.
fn source_declaration_key_rewrites(
    graph: &SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SourceDeclarationKeys, EmitRefusal> {
    fsl_semantics::check::source_declarations_from_graph_with_composites(
        graph,
        emission_composites(graph),
        bounds,
        storage,
    )?
    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)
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
        .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                            _ => source_keys.text(text),
                        };
                        if rewritten != text {
                            *value = CheckedJson::from_serializable(&rewritten)
                                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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

#[implements("FR-940-AC-29")]
fn project_clock_union_resets(
    graph: &SourceCheckedGraph,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    order: &[&Candidate<'_>],
    budget: &mut UseEmissionBudget,
) -> Result<ClockUnionResetProjection, EmitRefusal> {
    let mut reset_regions = BTreeSet::new();
    for source in graph.time_sources() {
        for timed in timed_models_of(graph, source) {
            let Some(clauses) = timed.clause_nodes() else {
                continue;
            };
            for reset in &clauses.resets {
                fsl_semantics::check::SourceUseBudget::visit(
                    budget,
                    1,
                    fsl_semantics::check::SourceUseLocus::Root(reset_regions.len()),
                )?;
                let source = source
                    .declared_in
                    .as_ref()
                    .unwrap_or_else(|| graph.source());
                use_locations::admit_text(budget, source.authority())?;
                use_locations::admit_text(budget, source.identity())?;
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
        fsl_semantics::check::SourceUseBudget::visit(
            budget,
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
        return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
            "a clock reset has no Boolean identity term",
        ));
    };
    let identity = &nodes[identity_index];

    let mut variant_types = BTreeSet::new();
    let mut node_types = BTreeMap::new();
    for (index, node) in nodes.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        if node.semantic_form.as_ref() == "variant_type" {
            variant_types.insert(node.node_id.clone());
        }
        node_types.insert(&node.node_id, node);
    }
    let mut source_map_by_node: BTreeMap<CheckedNodeId, Vec<usize>> = BTreeMap::new();
    for (index, entry) in source_map.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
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
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        if !is_clock_union_reset(node) {
            continue;
        }
        let Some(indices) = source_map_by_node.get(&node.node_id) else {
            continue;
        };
        let mut has_regions = false;
        let mut all_regions_are_resets = true;
        for source_index in indices {
            fsl_semantics::check::SourceUseBudget::visit(
                budget,
                1,
                fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
            )?;
            for region in &source_map[*source_index].regions {
                fsl_semantics::check::SourceUseBudget::visit(
                    budget,
                    1,
                    fsl_semantics::check::SourceUseLocus::SourceMap(*source_index),
                )?;
                use_locations::admit_text(budget, &region.source.authority)?;
                use_locations::admit_text(budget, &region.source.identity)?;
                has_regions = true;
                all_regions_are_resets &=
                    reset_regions.contains(&(region.source.clone(), region.start, region.end));
            }
        }
        if has_regions && all_regions_are_resets {
            reset_equalities.insert(node.node_id.clone());
        }
    }
    let identity_form = identity.semantic_form.clone();
    let identity_tag = identity.node_tag.clone();
    let identity_type = identity.semantic_type.clone();
    let identity_body = identity.body.clone();
    fsl_semantics::check::SourceUseBudget::visit(
        budget,
        1,
        fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index),
    )?;
    use_locations::admit_text(budget, &identity_tag)?;
    use_locations::admit_text(budget, &identity_form)?;
    let mut identity_dependencies = Vec::new();
    for dependency in &identity.dependencies {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(identity_index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        identity_dependencies.push(dependency.clone());
    }
    for (index, node) in nodes.iter_mut().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::CanonicalNode(index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        if reset_equalities.contains(&node.node_id) {
            fsl_semantics::check::SourceUseBudget::visit(
                budget,
                1_u128.saturating_add(identity_dependencies.len() as u128),
                locus,
            )?;
            use_locations::admit_text(budget, &identity_tag)?;
            use_locations::admit_text(budget, &identity_form)?;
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
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        key_by_id.insert(candidate.id.clone(), candidate.key.clone());
    }
    let mut equality_keys = BTreeSet::new();
    for (index, id) in reset_equalities.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::Root(index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        let key = key_by_id
            .get(id)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        equality_keys.insert(key);
    }
    let mut use_regions = Vec::new();
    for (index, entry) in source_map.iter().enumerate() {
        let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
        if !reset_equalities.contains(&entry.node_id) {
            continue;
        }
        for region in &entry.regions {
            fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
            use_locations::admit_text(budget, &region.source.authority)?;
            use_locations::admit_text(budget, &region.source.identity)?;
            if reset_regions.contains(&(region.source.clone(), region.start, region.end)) {
                use_locations::admit_text(budget, region.source.authority.as_ref())?;
                use_locations::admit_text(budget, region.source.identity.as_ref())?;
                use_regions.push(region.clone());
            }
        }
    }
    let sort_work = (use_regions.len() as u128)
        .saturating_mul(usize::BITS.saturating_sub(use_regions.len().leading_zeros()) as u128);
    fsl_semantics::check::SourceUseBudget::visit(
        budget,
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
        fsl_semantics::check::SourceUseBudget::visit(budget, 1, locus)?;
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
    graph: &SourceCheckedGraph,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    source_map: &[CheckedSourceMapEntry],
    source_keys: &SourceDeclarationKeys,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::CheckedDispatchCandidateTable>, EmitRefusal> {
    let mut rows = Vec::with_capacity(graph.dispatch_producer_decisions().len());
    for ((application, location), decision) in graph.dispatch_producer_decisions() {
        let refusal = || fsl_package_base::EmitRefusal::MissingDispatchIdentityContext {
            application: application.clone(),
        };
        let checked_application = emitted_node_ids
            .get(application)
            .cloned()
            .ok_or_else(refusal)?;
        let mut occurrences = graph
            .occurrences(bounds, storage)?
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
                .function_identity_at(candidate.body())
                .and_then(|identity| emitted_node_ids.get(&identity).cloned())
                .ok_or_else(refusal)?;
            let effective_precondition = candidate
                .precondition()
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
    budget.visit(1, locus)?;
    let count = dropped.len();
    count
        .checked_mul(std::mem::size_of::<&NodeKey>())
        .ok_or(fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus })?;
    let mut keys = Vec::new();
    keys.try_reserve_exact(count).map_err(|source| {
        fsl_package_base::EmitRefusal::UseLocationEntryAllocation {
            additional: count as u128,
            source,
            locus,
        }
    })?;
    for (position, candidate) in candidates.values().enumerate() {
        budget.visit(1, locus)?;
        if dropped.contains(&position) {
            budget.visit(1, locus)?;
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
    graph: &SourceCheckedGraph,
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
    omitted_nodes: &HashSet<NodeKey>,
    omitted_use_keys: &[&NodeKey],
    regions: &impl Fn(&Location) -> Option<SourceRegion>,
    meter: &mut OutputSteps,
    use_budget: &mut impl use_locations::UseProducerBudget,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<filament_contract_model::CheckedTermDataV2>, EmitRefusal> {
    let mut term_data = checked_equality_term_data(
        graph,
        producer_node_ids,
        selected_model_members,
        equality_rows,
        bounds,
        storage,
    )?
    .unwrap_or_default();
    meter.charge(&term_data.equality_decisions)?;
    term_data.dispatch_tables =
        checked_dispatch_tables(graph, emitted_node_ids, source_map, source_keys, bounds, storage)?;
    meter.charge(&term_data.dispatch_tables)?;
    term_data.protocol_locations =
        protocol_locations::checked_protocol_locations(graph, producer_node_ids, bounds, storage)?;
    meter.charge(&term_data.protocol_locations)?;
    term_data.probabilistic_claims = checked_probabilistic_claims(graph, producer_node_ids)?;
    meter.charge(&term_data.probabilistic_claims)?;
    // Location rows retain original S3 application keys, just as equality
    // does. Resolve them through the actual timed substitutions, without
    // adding aliases to the graph index used by reverse lookups.
    let (locations, names) = body_locations::checked_body_locations(
        graph,
        producer_node_ids,
        nodes,
        &term_data.dispatch_tables,
        source_keys,
        meter,
        Admission { bounds, storage },
    )?;
    term_data.body_locations = locations;
    if !names.is_empty() {
        meter.charge(&names)?;
        term_data.selected_function_names = Some(names);
    }
    retain_clause_population_rows(
        graph,
        producer_node_ids,
        nodes,
        canonical_keys,
        omitted_nodes,
        &mut term_data,
    )?;
    meter.charge(&term_data.clause_population_bounds)?;
    meter.charge(&term_data.clause_population_domains)?;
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
        || !term_data.clause_population_bounds.is_empty()
        || term_data
            .use_locations
            .as_ref()
            .is_some_and(|rows| !rows.is_empty()))
    .then_some(term_data))
}

#[implements(
    "FR-380-AC-6",
    "FSpec-FR-322-AC-676",
    "FSpec-FR-322-AC-677",
    "FSpec-FR-322-AC-682",
    "FSpec-FR-322-AC-683"
)]
fn retain_clause_population_rows(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
    canonical_keys: &[NodeKey],
    omitted: &HashSet<NodeKey>,
    data: &mut filament_contract_model::CheckedTermDataV2,
) -> Result<(), EmitRefusal> {
    use filament_contract_model::{
        CheckedClausePopulationBound, CheckedClausePopulationBounds, CheckedClausePopulationDomain,
        CheckedClausePopulationDomains,
    };
    let invariant = || fsl_package_base::EmitRefusal::SourceMapInvariant;
    let keys: BTreeMap<_, _> = nodes
        .iter()
        .zip(canonical_keys)
        .map(|(node, key)| (&node.node_id, key))
        .collect();
    // FR-322 clause population rows name populations of selected model
    // documents only. A unit's own source package (FR-569) is not one.
    let source_models: BTreeSet<&str> = graph
        .source_packages()
        .iter()
        .map(|package| package.model_selection.identity.as_str())
        .collect();
    let mut rows = Vec::new();
    for (authority, census, populations, census_populations) in graph.clause_populations() {
        let (key, origin) = authority.ok_or_else(invariant)?;
        // A clause the package omits has no occurrence to carry a group.
        if omitted.contains(key) {
            continue;
        }
        let clause = emitted.get(key).ok_or_else(invariant)?;
        let occurrence = checked_occurrence(origin).ok_or_else(invariant)?;
        let mut domains = Vec::new();
        let mut finite = Vec::new();
        // FR-569: a skipped population must not take an authored bound with it.
        if let Some(entry) = populations.iter().chain(census_populations).find(|entry| {
            entry.bound.is_some() && source_models.contains(entry.declaration.package.as_str())
        }) {
            return Err(
                fsl_package_base::EmitRefusal::SourcePopulationBoundNotEmitted {
                    population: entry.declaration.node.as_str().into(),
                },
            );
        }
        for entry in census_populations {
            let model = entry.declaration.package.as_str();
            let population = entry.declaration.node.as_str();
            if census && !source_models.contains(model) {
                domains.push(CheckedClausePopulationDomain {
                    model: model.into(),
                    population: population.into(),
                    maximum: entry
                        .bound
                        .as_ref()
                        .map(|(_, maximum, _)| maximum.to_string().into()),
                });
            }
        }
        for entry in populations {
            let model = entry.declaration.package.as_str();
            let population = entry.declaration.node.as_str();
            if let Some((_, _, bound)) = &entry.bound {
                finite.push(CheckedClausePopulationBound {
                    model: model.into(),
                    population: population.into(),
                    bound: emitted.get(bound).ok_or_else(invariant)?.clone(),
                });
            }
        }
        domains.sort_by(|left, right| (&left.model, &left.population).cmp(&(&right.model, &right.population)));
        let bounds = CheckedClausePopulationBounds {
            clause: clause.clone(),
            occurrence: occurrence.clone(),
            bounds: finite,
        };
        let census = census.then(|| CheckedClausePopulationDomains {
            clause: clause.clone(),
            occurrence,
            domains,
        });
        rows.push((*keys.get(clause).ok_or_else(invariant)?, bounds, census));
    }
    rows.sort_by(|(left, left_row, _), (right, right_row, _)| {
        (left, &left_row.occurrence).cmp(&(right, &right_row.occurrence))
    });
    for (_, bounds, census) in rows {
        data.clause_population_bounds.push(bounds);
        data.clause_population_domains.extend(census);
    }
    Ok(())
}

/// The mode the reward function `function` was checked under; the provider
/// model has no such lookup, so the rewards are read directly.
fn reward_function_check_mode(
    model: &CheckedProbabilisticModel,
    function: &NodeKey,
) -> Option<filament_semantic_value::checking::CheckMode> {
    model
        .rewards()
        .iter()
        .find(|reward| reward.function() == Some(function))
        .and_then(|reward| reward.function_mode())
}

/// FR-498: one `{declaration, occurrence}` row per checked probabilistic
/// claim, naming the node and `claim` occurrence lowering keyed it at, in
/// ascending structural `NodeRef` order, then occurrence order. Nothing is
/// read from the claim's name, span or form.
fn checked_probabilistic_claims(
    graph: &SourceCheckedGraph,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<filament_contract_model::CheckedProbabilisticClaim>, EmitRefusal> {
    let claims = graph.checked().probabilistic_model().claims();
    let mut rows = Vec::with_capacity(claims.len());
    for claim in claims {
        let unkeyed = || fsl_package_base::EmitRefusal::UnkeyedProbabilisticClaim {
            claim: claim.name().to_owned(),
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
        return Err(
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            },
        );
    }
    member_facts
        .into_iter()
        .map(|(_, declaration, member, case, ordinal, ordered)| {
            let member_id = if let Some(member_node) = graph_nodes.get(member) {
                if member_node.semantic_type().as_ref() != Some(declaration)
                    || member_node.semantic_form() != ValueForm::EnumValue.as_wire()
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
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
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
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                }
                Some(selected[0].2.structural_node.clone())
            }
            .ok_or_else(|| {
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                }
            })?;
            Ok(filament_contract_model::CheckedEqualityEnumMember {
                enum_type: emitted_node_ids.get(enum_type).cloned().ok_or_else(|| {
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    }
                })?,
                member: member_id,
                case: case.clone(),
                ordinal: u64::try_from(*ordinal)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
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
    admission: Admission<'_>,
) -> Result<Vec<filament_contract_model::CheckedResolvedEqualityUnit>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let mut rows = Vec::new();
    let mut seen = BTreeSet::new();
    for quantity_type in quantity_type_keys {
        if !seen.insert(quantity_type.clone()) {
            continue;
        }
        let Some(quantity_node) = graph_nodes.get(&quantity_type) else {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            );
        };
        let unit_fact =
            equality_unit_identity_for_type(identity.unit_facts(), &quantity_type, application)?;
        let selected_id = unit_fact.unit_id.clone();
        if !identity.unit_ids().contains(&selected_id) {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            );
        }
        let selected_unit = data
            .units()
            .get(selected_id.clone())
            .ok_or_else(
                || fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            )?;
        let exact_unit_type = match &selected_unit {
            filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                unit.key() == quantity_type
            }
            filament_semantic_value::quantity::QuantityUnit::Compound(_) => {
                quantity_node.semantic_form() == ScalarTypeForm::CompoundUnit.as_wire()
            }
        };
        if !exact_unit_type {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            );
        }
        let unit_identity = unit_fact;
        let compound = match &selected_unit {
            filament_semantic_value::quantity::QuantityUnit::Compound(compound) => Some(compound),
            filament_semantic_value::quantity::QuantityUnit::Declared(_) => None,
        };
        let quantity_type_id = emitted_node_ids
            .get(&quantity_type)
            .cloned()
            .ok_or_else(
                || fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            )?;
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
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                }
                Ok(filament_contract_model::CheckedUnitDimensionTerm {
                    dimension: emitted_node_ids.get(&dimension).cloned().ok_or_else(|| {
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?,
                    exponent: exponent.to_decimal_text(bounds, storage)?.as_str().into(),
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
                                || fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                                    application: application.clone(),
                                },
                            )?,
                            exponent: exponent.to_decimal_text(bounds, storage)?.as_str().into(),
                        })
                    })
                    .collect::<Result<Vec<_>, EmitRefusal>>()?,
            }
        } else {
            let filament_semantic_value::quantity::QuantityUnit::Declared(unit) = &selected_unit
            else {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            };
            let mut path = Vec::new();
            let mut current = unit.key();
            for (ordinal, edge) in unit.path().iter().enumerate() {
                let Some(node) = graph_nodes.get(&current) else {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                };
                let Some(fsl_semantics::value::nominal_payload::NominalPayload::Unit(payload)) =
                    node.nominal_payload()
                else {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                };
                let Some(target) = payload.target().cloned() else {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                };
                if !unit_identity.conversion_edges.iter().any(|fact| {
                    fact.source == current && fact.ordinal == ordinal && fact.target == target
                }) {
                    return Err(
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        },
                    );
                }
                path.push(filament_contract_model::CheckedUnitConversionEdge {
                    target: emitted_node_ids.get(&target).cloned().ok_or_else(|| {
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?,
                    scale: checked_rational(edge.scale(), bounds, storage)?,
                    offset: checked_rational(edge.offset(), bounds, storage)?,
                });
                current = target;
            }
            filament_contract_model::CheckedResolvedEqualityUnitForm::Declared {
                // Every referenced declaration is backed by FSL's exact
                // check-stage identity row before its checked node id is used.
                dimension_node: emitted_node_ids
                    .get(&unit.dimension_node())
                    .cloned()
                    .ok_or_else(|| {
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?,
                dimension_terms,
                root_unit: emitted_node_ids.get(&unit.root()).cloned().ok_or_else(|| {
                    fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                        application: application.clone(),
                    }
                })?,
                path,
            }
        };
        let unit_id = match compound {
            Some(_) => quantity_type_id.clone(),
            None => match &selected_unit {
                filament_semantic_value::quantity::QuantityUnit::Declared(unit) => {
                    emitted_node_ids.get(&unit.key()).cloned().ok_or_else(|| {
                        fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                            application: application.clone(),
                        }
                    })?
                }
                filament_semantic_value::quantity::QuantityUnit::Compound(_) => {
                    return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
                }
            },
        };
        if !identity.unit_ids().contains(&selected_id) {
            return Err(
                fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                    application: application.clone(),
                },
            );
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
        return Err(
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            },
        );
    };
    if matching.any(|fact| fact.unit_id != selected.unit_id) {
        return Err(
            fsl_package_base::EmitRefusal::MissingEqualityIdentityContext {
                application: application.clone(),
            },
        );
    }
    Ok(selected)
}

/// The source map of the written nodes, in graph order, and the raw sources
/// its regions name.
#[implements("FSpec-FR-322-AC-137")]
fn source_map(
    graph: &SourceCheckedGraph,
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
            .ok_or_else(|| fsl_package_base::EmitRefusal::UnlocatedOccurrence {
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
                            .ok_or_else(|| fsl_package_base::EmitRefusal::UnlocatedOccurrence {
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
    let (bounds, storage) = execution(use_budget);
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
            None => keys.key(&entry.node_id, &bounds, &storage).map_err(|error| {
                wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant)
            })?,
        };
        if let Some(retained) = use_source_keys.as_deref_mut() {
            let locus = fsl_semantics::check::SourceUseLocus::SourceMap(index);
            use fsl_semantics::check::SourceUseBudget;
            use_budget.visit(1, locus)?;
            reserve_metadata_slot(retained, use_budget, locus)?;
            retained.push(node.clone());
        }
        let role = Role::construct(entry.role.as_wire().into(), &bounds, &storage)?;
        let key = OccurrenceKey::new(
            node,
            Origin::construct(role, entry.ordinal, &bounds, &storage)?,
        );
        let mut regions = Vec::with_capacity(entry.regions.len());
        for region in &entry.regions {
            let source = crate::read::source_read::raw_source_ref(&region.source)
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            regions.push(
                SourceRegion::new(source, region.start, region.end)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
            );
        }
        mapped.push((key, regions));
    }
    PackageSourceMap::from_entries(mapped)
        .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)
}

/// A refinement's V2 node (FSpec FR-375), its source-map entries and its
/// `refinement_step_rows` entries. Its `declaration` occurrence is at
/// `region`; a proof-eligible owner also has one `generated` occurrence per
/// step-simulation obligation, the initial one at `region` and the one of
/// `steps[i]` at that row's own region (FR-322-AC-87, AC-88). Every step
/// row has a sidecar entry at its region, eligible or not (FR-322-AC-129).
#[implements("FR-322-AC-87", "FR-322-AC-88")]
fn refinement_node(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    refinement: &CheckedRefinement,
    facts: &RefinementFacts,
    region: &SourceRegion,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<
    (
        CheckedSemanticNodeV2,
        Vec<CheckedSourceMapEntry>,
        Vec<CheckedRefinementStepRowRegion>,
    ),
    EmitRefusal,
> {
    let emission = refinement_body(refinement, facts, bounds, storage)?;
    let proof_eligible =
        emission.proof_eligible && !refinement_has_unmapped_clock_field(graph, refinement, facts);
    let concrete_node = node_id(
        ids,
        refinement
            .concrete_subject()
            .ok_or(fsl_package_base::EmitRefusal::RefinementSubjectNotEmitted)?,
    );
    let id = node_id(ids, &emission.identity);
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
            .refinement_step_region(refinement, facts, *source)
            .filter(|row| row.start() < row.end())
            .ok_or(fsl_package_base::EmitRefusal::UnlocatedRefinementDeclaration)?;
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
    if proof_eligible {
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
                .iter()
                .map(|key| node_id(ids, key))
                .collect(),
            occurrences: occurrences
                .into_iter()
                .map(|(occurrence, _)| occurrence)
                .collect(),
            recursion_group: None,
            declaration: None,
            owner: None,
            body: emission.body.clone(),
        },
        source_entries,
        step_rows,
    ))
}

/// S3's refinement facts omit clock fields from `hidden`, because clocks are
/// places rather than ordinary object attributes. The checked-package reader
/// still considers those fields when deciding whether a refinement may carry
/// generated proof occurrences. Keep the writer's source map on that same
/// boundary: an unmapped abstract clock field makes the refinement
/// ineligible for generated occurrences.
#[implements("FR-322-AC-87")]
fn refinement_has_unmapped_clock_field(
    graph: &SourceCheckedGraph,
    refinement: &CheckedRefinement,
    facts: &RefinementFacts,
) -> bool {
    let selection = facts.abstract_model_selection();
    let Some(view) = graph
        .selected_model_views()
        .values()
        .find(|view| view.domain_package().model_selection.identity == selection.identity)
    else {
        return false;
    };

    refinement.objects().iter().any(|object| {
        let mut owners = BTreeSet::from([object.abstract_type().clone()]);
        let mut pending = vec![object.abstract_type().clone()];
        while let Some(owner) = pending.pop() {
            for supertype in view.model_index().direct_supertypes(&owner) {
                if owners.insert(supertype.clone()) {
                    pending.push(supertype.clone());
                }
            }
        }

        view.domain_package().records.iter().any(|record| {
            let fsl_semantics::model::domain_package::DomainPackageRecord::FieldMember(field) =
                record
            else {
                return false;
            };
            matches!(
                &field.value_type,
                fsl_semantics::model::domain_package::ValueTypeRef::Clock
            ) && owners.contains(&field.owner)
                && !object
                    .fields()
                    .iter()
                    .any(|mapping| mapping.field() == &field.key)
        })
    })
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
    admission: Admission<'_>,
    use_budget: &UseEmissionBudget,
) -> Result<(), EmitRefusal> {
    let Admission { bounds, storage } = admission;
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
            .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let structural = keys.key(&external.node, bounds, storage).map_err(|error| {
            wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant)
        })?;
        external.node = foreign.wire_id(package, &library, limits, &structural, use_budget)?;
    }
    Ok(())
}

/// `origin`'s role as FR-322 spells it.
fn checked_occurrence_role(
    node: &NodeKey,
    origin: &Origin,
) -> Result<CheckedOccurrenceRole, EmitRefusal> {
    producer_occurrence_role(origin).ok_or_else(|| {
        fsl_package_base::EmitRefusal::UnknownOccurrenceRole {
            node: node.clone(),
            role: origin.role().to_string(),
        }
    })
}

/// The producer's own mapping from an origin role to the wire role (ADR-044:
/// the producer calls no `from_wire`).
#[ix_trace_rs::string_edge]
fn producer_occurrence_role(origin: &Origin) -> Option<CheckedOccurrenceRole> {
    match origin.role().as_str() {
        "declaration" => Some(CheckedOccurrenceRole::Declaration),
        "type" => Some(CheckedOccurrenceRole::Type),
        "expression" => Some(CheckedOccurrenceRole::Expression),
        "anchor" => Some(CheckedOccurrenceRole::Anchor),
        "claim" => Some(CheckedOccurrenceRole::Claim),
        "generated" => Some(CheckedOccurrenceRole::Generated),
        _ => None,
    }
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
        if let Some(emission) = dependency_emission(package, identity) {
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
    fsl_package_base::EmitRefusal::Encoding {
        reason: error.to_string(),
    }
}

/// The refusals every emission entry point raises before it builds anything:
/// a source object type has no node to write, which wins over a protocol
/// refusal that would need results to emit.
fn require_protocol_results_for_refusals(package: &CheckedPackage) -> Result<(), EmitRefusal> {
    if package.checker_record().protocol_refusals().is_empty() {
        Ok(())
    } else {
        Err(fsl_package_base::EmitRefusal::ProtocolResultsRequired)
    }
}

fn source_emission_cancel(
    package: &CheckedPackage,
    _limits: EmitLimits,
) -> Result<Cancel, EmitRefusal> {
    if checked_data::source_use_owner(package).is_some() {
        return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
    }
    Ok(Cancel::new())
}

/// A remembered `emission`, when its canonical bytes fit `limits`.
fn remembered_within(
    emission: &Arc<Emission>,
    limits: EmitLimits,
    graph: &SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Arc<Emission>, EmitRefusal> {
    let actual = u64::try_from(
        fsl_package_base::EmittedPackage::bytes(fsl_package_base::Emission::package(emission))
            .len(),
    )
    .unwrap_or(u64::MAX);
    if actual > fsl_package_base::internal::emit_limit_values(&limits).0 {
        return Err(locate_output_limit(
            fsl_package_base::EmitRefusal::OutputLimit(output_limit(
                fsl_package_base::internal::emit_limit_values(&limits).0,
                u128::from(actual),
            )),
            graph,
            bounds,
            storage,
        ));
    }
    Ok(Arc::clone(emission))
}

/// Emit checked protocols independently and retain each protocol's result
/// when another protocol was refused by S3 (FR-383 AC-18, AC-28, AC-29).
/// The returned aggregate carries a package only when every protocol emits.
#[implements("FR-869-AC-10")]
fn emit_checked_protocol_results_impl<'a>(
    package: &'a CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
    probe: &mut dyn EmitProbe,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<ProtocolEmission<'a>, EmitRefusal> {
    let graph = package.checker_record();
    let mut local_budget = None;
    let operation = source_owner.is_some();
    let use_budget = use_owner(package, cancel, limits, source_owner, &mut local_budget)?;
    let (bounds, storage) = execution(use_budget);
    let (emission, structural_nodes) = match emit_package_nodes_in(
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
        use_budget,
        operation,
    )
    {
        Ok((emission, nodes)) => (Some(emission), Some(nodes)),
        Err(fsl_package_base::EmitRefusal::NothingToEmit { .. })
            if !graph.protocol_refusals().is_empty() =>
        {
            (None, None)
        }
        Err(refusal) => return Err(refusal),
    };
    let ids = StructuralIds::default();
    let mut structural_nodes = structural_nodes;
    if let Some(nodes) = structural_nodes.as_mut() {
        read_index_segments(&ids, nodes, &mut Vec::new(), probe, &bounds, &storage)?;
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
                .ok_or(fsl_package_base::EmitRefusal::ProtocolResultInvariant)?;
            if let fsl_semantics::check::CheckCause::ResourceExhausted(limit) = &*refusal.cause {
                if limit.kind == fsl_semantics::check::CheckingLimitKind::StepBudget {
                    first_incomplete.get_or_insert_with(|| (**limit).clone());
                    results.push(ProtocolEmissionResult::Incomplete {
                        declaration: declaration.clone(),
                        limit: (**limit).clone(),
                    });
                    continue;
                }
            }
            first_refusal.get_or_insert(refusal);
            results.push(ProtocolEmissionResult::Refused {
                declaration: declaration.clone(),
                source_index: refused.source_index,
                declaration_span: refused.declaration_span,
                refusal,
            });
            continue;
        }
        let keys = graph
            .checked()
            .protocol_node_keys(declaration)
            .ok_or(fsl_package_base::EmitRefusal::ProtocolResultInvariant)?;
        let clause_key = keys
            .clause()
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::ProtocolResultInvariant)?;
        let mut owned_ids = BTreeSet::new();
        for key in keys
            .nodes()
            .values()
            .chain(keys.channels().values())
            .chain(keys.roles().values())
            .chain(keys.compensations().values())
            .chain(keys.terminal())
        {
            owned_ids.insert(node_id(&ids, key));
        }
        owned_ids.insert(node_id(&ids, &clause_key));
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
                return Err(fsl_package_base::EmitRefusal::ProtocolResultInvariant);
            }
            nodes
        } else {
            return Err(fsl_package_base::EmitRefusal::ProtocolResultInvariant);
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

fn emit_checked_for_analysis_impl(
    package: &CheckedPackage,
    selections: &[TemporalClockSelection],
    cancel: &Cancel,
    limits: EmitLimits,
    source_owner: Option<&mut UseEmissionBudget>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
) -> fsl_package_base::AnalysisEmission {
    if let Err(refusal) = require_protocol_results_for_refusals(package) {
        return fsl_package_base::AnalysisEmission::Refused(refusal);
    }
    let graph = package.checker_record();
    let mut retained = AnalysisGraphCapture::default();
    let result = emit_package_nodes(
        package,
        |location| graph.region(location),
        fault,
        cancel,
        &ir_decodes,
        selections,
        limits,
        false,
        Some(&mut retained),
        &mut NoopEmitProbe,
        source_owner,
    )
    .map(|(emission, _)| emission);
    let result = result.map_err(|refusal| {
        if refusal.limit().is_some()
            || matches!(refusal, fsl_package_base::EmitRefusal::Stopped(_))
            || matches!(refusal.code(), Code::Cancelled | Code::ResourceExhausted)
        {
            refusal
        } else {
            retained.refusal.unwrap_or(refusal)
        }
    });
    match (result, retained.graph) {
        (Ok(emission), _) => fsl_package_base::AnalysisEmission::Complete(emission),
        (
            Err(refusal @ fsl_package_base::EmitRefusal::MissingTemporalClockSelection { .. }),
            Some(graph),
        ) => fsl_package_base::AnalysisEmission::GraphOnly { graph, refusal },
        (Err(refusal), _) => fsl_package_base::AnalysisEmission::Refused(refusal),
    }
}

#[derive(Default)]
struct AnalysisGraphCapture {
    graph: Option<fsl_package_base::EmissionGraph>,
    refusal: Option<EmitRefusal>,
    unavailable: BTreeMap<NodeKey, EmitRefusal>,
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
        .map_err(|_| fsl_package_base::EmitRefusal::LiteralEncoding)
}

fn claim_text(type_id: &CheckedNodeId, value: &str) -> Result<CheckedTerm, EmitRefusal> {
    claim_literal(type_id, LiteralKind::Text, value.to_owned())
}

fn claim_quantity(
    type_id: &CheckedNodeId,
    value: &filament_exact::Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    claim_literal(type_id, LiteralKind::Quantity, quantity_spelling(value, bounds, storage)?)
}

fn schedulability_claim_body(
    ids: &StructuralIds,
    task_set: &CheckedTaskSet,
    claim: &CheckedScheduleClaim,
    text_type: &CheckedNodeId,
    integer_type: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedTerm, EmitRefusal> {
    let unit_node = task_set
        .unit_node()
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    let unit_type = node_id(ids, unit_node);
    let (kind, policy, task, bound) = match claim.claim() {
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
            claim_quantity(&unit_type, bound, bounds, storage)?,
        ),
    };
    let policy = match policy {
        SchedulingPolicy::FixedPriority => "fixed-priority",
        SchedulingPolicy::Edf => "edf",
        SchedulingPolicy::Amc => "amc",
    };
    let mut tasks = task_set.tasks().iter().collect::<Vec<_>>();
    tasks.sort_by(|left, right| left.name().cmp(right.name()));
    let tasks = tasks
        .into_iter()
        .map(|task| {
            let (arrival, period) = match task.arrival() {
                Arrival::Periodic { period } => ("periodic", period),
                Arrival::Sporadic { min_interarrival } => ("sporadic", min_interarrival),
            };
            let (wcet, wcet_hi) = match task.wcet() {
                Wcet::Single(wcet) => (wcet, claim_aggregate(Vec::new())),
                Wcet::Dual { lo, hi } => (lo, claim_quantity(&unit_type, hi, bounds, storage)?),
            };
            let criticality = match task.criticality() {
                filament_checked::model::task::Criticality::Lo => "lo",
                filament_checked::model::task::Criticality::Hi => "hi",
            };
            let priority = match task.priority() {
                Some(value) => {
                    claim_literal(integer_type, LiteralKind::Integer, value.to_string())?
                }
                None => claim_aggregate(Vec::new()),
            };
            Ok(claim_aggregate(vec![
                claim_binding("name", claim_text(text_type, task.name())?),
                claim_binding("arrival", claim_text(text_type, arrival)?),
                claim_binding("period", claim_quantity(&unit_type, period, bounds, storage)?),
                claim_binding(
                    "deadline",
                    claim_quantity(&unit_type, task.deadline(), bounds, storage)?,
                ),
                claim_binding("bcet", claim_quantity(&unit_type, task.bcet(), bounds, storage)?),
                claim_binding("wcet", claim_quantity(&unit_type, wcet, bounds, storage)?),
                claim_binding("wcet_hi", wcet_hi),
                claim_binding("criticality", claim_text(text_type, criticality)?),
                claim_binding("priority", priority),
                claim_binding(
                    "jitter",
                    claim_quantity(&unit_type, task.jitter(), bounds, storage)?,
                ),
                claim_binding(
                    "blocking",
                    claim_quantity(&unit_type, task.blocking(), bounds, storage)?,
                ),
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

type ClaimsByNode<'a> = BTreeMap<NodeKey, Vec<(usize, &'a CheckedScheduleClaim)>>;

/// The checked claims grouped by the node their normalized body keys. A
/// checked claim without a node key would be silently unemitted, so it is
/// refused as a broken invariant of the checker.
fn claims_by_node(claims: &[CheckedScheduleClaim]) -> Result<ClaimsByNode<'_>, EmitRefusal> {
    let mut by_node = ClaimsByNode::new();
    for (index, claim) in claims.iter().enumerate() {
        let id = claim
            .node()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        by_node.entry(id.clone()).or_default().push((index, claim));
    }
    Ok(by_node)
}

/// Select the model identity from the authenticated declaring node's owner.
#[implements("FSpec-FR-322-AC-300")]
fn schedulability_binding_model_identity<'a>(
    graph: &'a SourceCheckedGraph,
    declaring: &NodeKey,
) -> Result<&'a str, EmitRefusal> {
    let owner = graph
        .semantic_graph()
        .node(declaring.clone())
        .and_then(SemanticNode::owner)
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    match owner {
        Owner::Source(subject) => Ok(subject.identity()),
        Owner::Model(subject) => Ok(subject.identity()),
        Owner::ModelRoot(_) => Err(fsl_package_base::EmitRefusal::SourceMapInvariant),
    }
}

#[implements("FSpec-FR-322-AC-300", "FSpec-FR-322-AC-529", "FSpec-FR-322-AC-530")]
fn append_schedulability_claims(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    task_sets: &CheckedTaskSets,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    admission: Admission<'_>,
) -> Result<Vec<filament_contract_model::CheckedSchedulabilityClaimRow>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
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
        let span = nominal
            .name_span()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let declaring = match &nominal.origin {
            TimeNominalOrigin::Source { owner, .. } => {
                RawSourceRef::new(owner.authority.as_str(), owner.identity.as_str())
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?
            }
            TimeNominalOrigin::Model(_) => {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant)
            }
        };
        let region = graph
            .owned_region(&declaring, span)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let owner = match &nominal.origin {
            TimeNominalOrigin::Source { owner, .. } => CheckedNodeOwner::Source {
                authority: owner.authority.as_str().into(),
                identity: owner.identity.as_str().into(),
            },
            TimeNominalOrigin::Model(_) => unreachable!("model origin returned above"),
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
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
                source: source_artifact(region.source()),
                start: region.start(),
                end: region.end(),
            }],
        });
        let body = nominal
            .nominal_payload()
            .map(|payload| {
                nominal_term(ids, &nominal.key, payload, &BTreeSet::new(), bounds, storage)
            })
            .transpose()?
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
        .package();
    let text_type = node_id(
        ids,
        fsl_semantics::check::builtin_text_type_key(package, bounds, storage)?,
    );
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(package, bounds, storage)?,
    );
    let boolean_key = fsl_semantics::check::builtin_boolean_type_key(package, bounds, storage)?;
    let boolean_type = node_id(ids, boolean_key);
    let claim_span = |index: usize| {
        graph
            .task_set_facts()
            .claim_span(index)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
    };
    let span = by_node
        .values()
        .next()
        .and_then(|claims| claims.first())
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
        .and_then(|(index, _)| claim_span(*index))?;
    let generated_owner = by_node
        .values()
        .next()
        .and_then(|claims| claims.first())
        .and_then(|(_, claim)| graph.source_owner(claim.name()))
        .unwrap_or(graph.source());
    let generated_region = graph
        .owned_region(generated_owner, span)
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    let generated = CheckedSourceRegion {
        source: source_artifact(generated_region.source()),
        start: generated_region.start(),
        end: generated_region.end(),
    };
    let mut graph_parts = WrittenGraph::new(nodes, source_map);
    graph_parts.push_scalar_type(&text_type, "text", &generated);
    graph_parts.push_scalar_type(&integer_type, "integer", &generated);
    graph_parts.push_scalar_type(&boolean_type, "boolean", &generated);
    let mut rows = Vec::new();
    for (key, claims) in by_node {
        let (_, first) = *claims
            .first()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let task_set = task_sets
            .task_set_of(first)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let id = node_id(ids, &key);
        let mut occurrences = claims
            .iter()
            .map(|(_, claim)| claim.occurrence())
            .collect::<Vec<_>>();
        occurrences.sort_unstable();
        occurrences.dedup();
        for ordinal in &occurrences {
            let (claim_index, claim) = claims
                .iter()
                .copied()
                .find(|(_, claim)| claim.occurrence() == *ordinal)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let claim_span = claim_span(claim_index)?;
            let owner = graph.source_owner(claim.name()).unwrap_or(graph.source());
            let region = graph
                .owned_region(owner, claim_span)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            source_map.push(CheckedSourceMapEntry {
                temporal_intervals: None,
                node_id: id.clone(),
                role: CheckedOccurrenceRole::Claim,
                ordinal: *ordinal,
                regions: vec![CheckedSourceRegion {
                    source: source_artifact(region.source()),
                    start: region.start(),
                    end: region.end(),
                }],
            });
            rows.push(filament_contract_model::CheckedSchedulabilityClaimRow {
                declaration: id.clone(),
                occurrence: *ordinal,
                task_set: claim.task_set().into(),
                release_bindings: if matches!(claim.claim(), ScheduleClaim::Schedulable(_)) {
                    let mut bindings = task_sets
                        .releases()
                        .iter()
                        .filter(|release| release.task_set() == claim.task_set())
                        .map(|release| {
                            let operation = release.operation();
                            let declaring_key = operation
                                .declaring_key()
                                .map(|key| {
                                    fsl_semantics::model::key::declaring_node_key(
                                        key,
                                        graph.checked().package_name(),
                                        bounds,
                                        storage,
                                    )
                                })
                                .transpose()?
                                .flatten()
                                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                            let selected_model_identity =
                                schedulability_binding_model_identity(graph, &declaring_key)?;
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
                        .filter(|mode| mode.task_set() == claim.task_set())
                        .map(|mode| {
                            let operation = mode.operation();
                            let declaring_key = operation
                                .declaring_key()
                                .map(|key| {
                                    fsl_semantics::model::key::declaring_node_key(
                                        key,
                                        graph.checked().package_name(),
                                        bounds,
                                        storage,
                                    )
                                })
                                .transpose()?
                                .flatten()
                                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                            let selected_model_identity =
                                schedulability_binding_model_identity(graph, &declaring_key)?;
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
            body: schedulability_claim_body(
                ids,
                task_set,
                first,
                &text_type,
                &integer_type,
                bounds,
                storage,
            )?,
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
fn clock_comparison(op: filament_checked::model::task::ClockOp) -> ClockComparison {
    use filament_checked::model::task::ClockOp;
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
    model: &mut TimedModelNodes,
    claimed: &[(fsl_semantics::check::ConstraintNodes, NodeKey)],
    unit: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    use fsl_semantics::check::ConstraintTargetNodes;
    for (written, node) in claimed {
        let ConstraintTargetNodes::Place {
            clock,
            owner,
            slots,
        } = &written.target
        else {
            return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                "a claim constraint names a clock place",
            ));
        };
        let target = CheckedConstraintTarget::Place {
            place: model
                .clock_places
                .get(clock.index())
                .map(|place| place.metadata.node_id.clone())
                .ok_or(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                    "a clause names a clock with no place",
                ))?,
            owner: node_id(ids, owner),
            slots: slots.iter().map(|key| node_id(ids, key)).collect(),
        };
        let comparison = clock_comparison(written.comparison);
        let bound = quantity_spelling(&written.bound, bounds, storage)?;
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
        model.constraints.push(ClockConstraintNode {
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
#[implements("FR-230-AC-70")]
#[implements("FSpec-FR-322-AC-570")]
fn write_clauses(
    ids: &StructuralIds,
    model: &mut TimedModelNodes,
    clauses: &fsl_semantics::check::TimedClauseNodes,
    clocks: ClockPlaces<'_>,
    placeholder: &dyn Fn(&str) -> Result<CheckedNodeId, EmitRefusal>,
    regions: &mut BTreeMap<CheckedNodeId, Vec<(u64, u64)>>,
    admission: Admission<'_>,
) -> Result<(), EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let ClockPlaces { places, unit } = clocks;
    use fsl_semantics::check::{ConstraintTargetNodes, ResetTargetNodes};
    let place = |clock: filament_checked::model::timed::ClockId| {
        places.get(clock.index()).cloned().ok_or(
            fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                "a clause names a clock with no place",
            ),
        )
    };
    let constraint = |model: &mut TimedModelNodes,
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
        let bound = quantity_spelling(&written.bound, bounds, storage)?;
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
        model.constraints.push(ClockConstraintNode {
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
                quantifier: part.quantifier.map(|quantifier| match quantifier {
                    fsl_semantics::check::QuantifierKind::Forall => crate::read::CheckedGuardQuantifier::Each,
                    fsl_semantics::check::QuantifierKind::Exists => crate::read::CheckedGuardQuantifier::Some,
                }),
                families: Vec::new(),
                constraints,
            });
        }
        let mut metadata = clause_metadata(placeholder(&format!("guard-{}", model.guards.len()))?);
        occur(&mut metadata, span_region(guard.span), regions, true);
        model.guards.push(ClockGuardNode {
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
        model.invariants.push(TimeInvariantNode {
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
        let value = quantity_spelling(&reset.value, bounds, storage)?;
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
        model.resets.push(ClockResetNode {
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

#[implements("FSpec-FR-322-AC-120")]
fn push_scalar_type_indexed(
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    existing_node_ids: &mut HashSet<NodeKey>,
    keys: &mut StructuralKeys,
    node: ScalarTypeNode<'_>,
    admission: Admission<'_>,
) -> Result<(), EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let ScalarTypeNode { id, form, region } = node;
    if !existing_node_ids.insert(admitted_key(keys, id, bounds, storage)?) {
        return Ok(());
    }
    push_scalar_type_unchecked(nodes, source_map, id, form, region);
    Ok(())
}

/// Add the built-in scalar type node `id` of `form` (FSpec FR-092) to
/// `nodes`, with a `generated` source-map entry at `region`.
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
        for (index, row) in data.use_locations.iter().flatten().enumerate() {
            let locus = fsl_semantics::check::SourceUseLocus::OutputRow(index);
            for _ in changes {
                budget.visit(1, locus)?;
            }
            for id in [&row.application, &row.root.declaration] {
                let mut current = id.clone();
                for (old, new) in changes {
                    if current == *old {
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
fn replace_term_data_nodes_by_key(
    data: &mut filament_contract_model::CheckedTermDataV2,
    changes: &BTreeMap<CheckedNodeId, (usize, CheckedNodeId)>,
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
    for row in data.selected_function_names.iter_mut().flatten() {
        fix(&mut row.function);
    }
    for row in &mut data.clause_population_bounds {
        fix(&mut row.clause);
        for entry in &mut row.bounds {
            fix(&mut entry.bound);
        }
    }
    for row in &mut data.clause_population_domains {
        fix(&mut row.clause);
    }
    for row in data.use_locations.iter_mut().flatten() {
        for id in [&mut row.application, &mut row.root.declaration] {
            fix(id);
        }
    }
}

/// Replace producer-local temporary timed identities with their structural
/// identities. Resolve timed dependencies first, then propagate the complete
/// substitution set through the graph and sidecars once.
#[implements("FR-531-AC-68", "FSpec-FR-322-AC-120")]
#[implements("FSpec-FR-322-AC-570")]
fn rekey_timed_model_nodes(
    ids: &StructuralIds,
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut [CheckedSourceMapEntry],
    term_data: &mut Option<filament_contract_model::CheckedTermDataV2>,
    use_budget: &mut UseEmissionBudget,
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let (bounds, storage) = execution(use_budget);
    let (bounds, storage) = (&bounds, &storage);
    let mut keys = ids.key_reader();
    let timed_indices: Vec<usize> = nodes
        .iter()
        .enumerate()
        .filter_map(|(index, node)| {
            (CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel))
                .then_some(index)
        })
        .collect();
    let timed_position_by_id: BTreeMap<CheckedNodeId, usize> = timed_indices
        .iter()
        .enumerate()
        .map(|(position, &index)| (nodes[index].node_id.clone(), position))
        .collect();
    let mut dependents = vec![Vec::new(); timed_indices.len()];
    let mut unresolved_dependencies = vec![0usize; timed_indices.len()];
    for (position, &index) in timed_indices.iter().enumerate() {
        for dependency in body_reference_targets(&nodes[index].body) {
            if let Some(&dependency_position) = timed_position_by_id.get(&dependency) {
                dependents[dependency_position].push(position);
                unresolved_dependencies[position] += 1;
            }
        }
    }
    let mut ready = VecDeque::new();
    for (position, &unresolved) in unresolved_dependencies.iter().enumerate() {
        if unresolved == 0 {
            ready.push_back(position);
        }
    }
    let mut order = Vec::with_capacity(timed_indices.len());
    while let Some(position) = ready.pop_front() {
        order.push(position);
        for &dependent in &dependents[position] {
            unresolved_dependencies[dependent] -= 1;
            if unresolved_dependencies[dependent] == 0 {
                ready.push_back(dependent);
            }
        }
    }
    if order.len() != timed_indices.len() {
        return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
            "timed-node identity dependencies are cyclic",
        ));
    }

    let mut changes = Vec::new();
    let mut replacements = BTreeMap::new();
    for position in order {
        let node = &mut nodes[timed_indices[position]];
        let old = node.node_id.clone();
        node.map_node_ids(|id| mapped_node_id(id, &replacements));
        node.dependencies = body_reference_targets(&node.body);
        let new = timed_model_node_id(ids, &mut keys, node, bounds, storage)?;
        node.node_id = new.clone();
        if new != old {
            replacements.insert(old.clone(), (changes.len(), new.clone()));
            changes.push((old, new));
        }
    }
    if changes.is_empty() {
        return Ok(Vec::new());
    }

    let mut substitutions = Vec::new();
    apply_renames(
        &mut keys,
        changes,
        RenamedRows {
            nodes,
            source_map,
            term_data,
        },
        &mut substitutions,
        Some(use_budget),
        Admission { bounds, storage },
    )?;
    Ok(substitutions)
}

/// Rename each node of `changes` (old id, new id) wherever the graph names
/// it. FR-322 "Operand index segments": a node whose own path holds a renamed
/// node as an operand is renamed with it, so every operand stays a node of the
/// graph.
#[implements("FR-531-AC-68")]
fn apply_renames(
    keys: &mut StructuralKeys,
    mut changes: Vec<(CheckedNodeId, CheckedNodeId)>,
    rows: RenamedRows<'_>,
    substitutions: &mut Vec<(NodeKey, NodeKey)>,
    use_budget: Option<&mut UseEmissionBudget>,
    admission: Admission<'_>,
) -> Result<(), EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let RenamedRows {
        nodes,
        source_map,
        term_data,
    } = rows;
    // Several changed operands may meet at one node (for example, a slot
    // domain and its presence predicate). Rebuild each target from its
    // original candidate so no first rewrite hides a later operand.
    let seed_map = keyed_node_replacements(&changes);
    let node_positions: BTreeMap<CheckedNodeId, usize> = nodes
        .iter()
        .enumerate()
        .map(|(index, node)| (node.node_id.clone(), index))
        .collect();
    let mut dependents = vec![Vec::new(); nodes.len()];
    let mut unresolved = vec![0usize; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        let mut dependencies = BTreeSet::new();
        for id in core::iter::once(&node.node_id).chain(
            seed_map
                .get(&node.node_id)
                .map(|(_, replacement)| replacement),
        ) {
            for segment in &id.path {
                if let filament_contract_model::CheckedNodePathSegment::Node(operand) = segment {
                    if let Some(&dependency) = node_positions.get(operand.as_ref()) {
                        if dependency != index {
                            dependencies.insert(dependency);
                        }
                    }
                }
            }
        }
        unresolved[index] = dependencies.len();
        for dependency in dependencies {
            dependents[dependency].push(index);
        }
    }
    let mut ready = VecDeque::new();
    for (index, &count) in unresolved.iter().enumerate() {
        if count == 0 {
            ready.push_back(index);
        }
    }
    let mut order = Vec::with_capacity(nodes.len());
    while let Some(index) = ready.pop_front() {
        order.push(index);
        for &dependent in &dependents[index] {
            unresolved[dependent] -= 1;
            if unresolved[dependent] == 0 {
                ready.push_back(dependent);
            }
        }
    }
    if order.len() != nodes.len() {
        return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
            "node identity dependencies are cyclic",
        ));
    }
    let mut change_positions: BTreeMap<CheckedNodeId, usize> = changes
        .iter()
        .enumerate()
        .map(|(index, (old, _))| (old.clone(), index))
        .collect();
    let mut settled_changes = seed_map;
    for index in order {
        let node = &nodes[index];
        let mut rekeyed = settled_changes
            .get(&node.node_id)
            .map(|(_, replacement)| replacement)
            .unwrap_or(&node.node_id)
            .clone();
        if let Some(replacement) = with_keyed_operands(&rekeyed, &settled_changes) {
            rekeyed = replacement;
        }
        if rekeyed != node.node_id {
            match change_positions.get(&node.node_id).copied() {
                Some(position) => changes[position].1 = rekeyed.clone(),
                None => {
                    change_positions.insert(node.node_id.clone(), changes.len());
                    changes.push((node.node_id.clone(), rekeyed.clone()));
                }
            }
            settled_changes.insert(
                node.node_id.clone(),
                (change_positions[&node.node_id], rekeyed),
            );
        }
    }
    let keyed_changes = keyed_node_replacements(&changes);
    for (old, new) in &changes {
        substitutions.push((
            admitted_key(keys, old, bounds, storage)?,
            admitted_key(keys, new, bounds, storage)?,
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let settled = timed_order::order_clock_predicates(nodes, source_map, bounds, storage)?;
    let mut keys = ids.key_reader();
    let mut changes = Vec::with_capacity(settled.len());
    for (at, parts) in settled {
        let node = nodes
            .get_mut(at)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        node.dependencies = body_reference_targets(&node.body);
        let mut keyed = Vec::with_capacity(parts.len());
        for part in &parts {
            let members = part
                .iter()
                .map(|reference| admitted_key(&mut keys, reference, bounds, storage))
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
            bounds,
            storage,
        )?;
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
            RenamedRows {
                nodes,
                source_map,
                term_data: &mut None,
            },
            &mut substitutions,
            None,
            Admission { bounds, storage },
        )?;
    }
    order_source_dependencies(
        ids,
        nodes,
        fsl_package_base::EmitRefusal::TimedModelWriterInvariant,
        bounds,
        storage,
    )?;
    Ok(substitutions)
}

/// FSpec FR-322: a node's `dependencies` ascend by the structural keys of
/// the nodes they name. A renamed entry changes the structural key of every
/// node that holds it as an operand (a call of the entry), so the order of a
/// node depending on two such calls can change; each list is sorted again by
/// the final keys. A list with any unresolved identity keeps its complete
/// original order. Both document re-encoding writers (the monitor plan and
/// the timed models) use this decoder, with their own invariant refusal.
#[implements("FSpec-FR-322-AC-266")]
fn order_dependencies(
    nodes: &mut [CheckedSemanticNodeV2],
    invariant: fn(&'static str) -> EmitRefusal,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    let graph = dependency_order_graph(nodes, invariant, bounds, storage)?;
    order_dependency_lists(nodes, |id| graph.key(id, bounds, storage))?;
    Ok(())
}

/// Source dependency lists retain structural identities until index encoding.
/// Bodies can already hold foreign wire IDs, so this reader applies only to
/// dependencies. Keep the producer's operand memo through the whole pass.
#[implements("FR-356-AC-5", "FSpec-FR-322-AC-266")]
fn order_source_dependencies(
    ids: &StructuralIds,
    nodes: &mut [CheckedSemanticNodeV2],
    invariant: fn(&'static str) -> EmitRefusal,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    dependency_order_graph(nodes, invariant, bounds, storage)?;
    let mut keys = ids.key_reader();
    order_dependency_lists(nodes, |id| keys.key(id, bounds, storage))?;
    Ok(())
}

/// Both ordering routes validate own IDs through the same invariant boundary.
#[implements("FSpec-FR-322-AC-266")]
fn dependency_order_graph(
    nodes: &[CheckedSemanticNodeV2],
    invariant: fn(&'static str) -> EmitRefusal,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<crate::wire_id::WireGraph, EmitRefusal> {
    crate::wire_id::WireGraph::new(nodes.iter().map(|node| &node.node_id), bounds, storage)
        .map_err(|error| wire_id_refusal(error, invariant("the writer's graph ids resolve")))
}

#[implements("FSpec-FR-322-AC-266")]
fn order_dependency_lists(
    nodes: &mut [CheckedSemanticNodeV2],
    mut key_of: impl FnMut(&CheckedNodeId) -> Result<NodeKey, crate::wire_id::WireIdError>,
) -> Result<(), Stop> {
    for node in nodes.iter_mut() {
        let keyed = node
            .dependencies
            .iter()
            .map(|id| key_of(id).map(|key| (key, id.clone())))
            .collect::<Result<Vec<_>, _>>();
        // An unresolved dependency keeps its list; a stop is the caller's.
        let mut keyed = match keyed {
            Ok(keyed) => keyed,
            Err(crate::wire_id::WireIdError::Stopped(stop)) => return Err(stop),
            Err(_) => continue,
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        producer_ids.insert(old.clone(), final_id);
    }
    Ok(producer_ids)
}

/// Index old node ids once so graph references use ordered lookup rather
/// than a scan over all substitutions.
fn keyed_node_replacements(
    changes: &[(CheckedNodeId, CheckedNodeId)],
) -> BTreeMap<CheckedNodeId, (usize, CheckedNodeId)> {
    changes
        .iter()
        .enumerate()
        .map(|(index, (old, new))| (old.clone(), (index, new.clone())))
        .collect()
}

/// Resolve one exact node-id replacement chain by checked node id.
fn mapped_node_id(
    id: &CheckedNodeId,
    changes: &BTreeMap<CheckedNodeId, (usize, CheckedNodeId)>,
) -> Option<CheckedNodeId> {
    let mut current = id.clone();
    let mut next_index = 0;
    for _ in 0..=changes.len() {
        let Some((index, replacement)) = changes.get(&current) else {
            break;
        };
        // The prior implementation visited replacements once in their
        // original order. Only a later entry may rewrite this result again.
        if *index < next_index {
            break;
        }
        current = replacement.clone();
        next_index = *index + 1;
    }
    (current != *id).then_some(current)
}

/// Replace each direct operand using keyed substitutions, or `None` when the
/// id holds no changed operand.
fn with_keyed_operands(
    id: &CheckedNodeId,
    changes: &BTreeMap<CheckedNodeId, (usize, CheckedNodeId)>,
) -> Option<CheckedNodeId> {
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let mut changed = false;
    let path = id
        .path
        .iter()
        .map(|segment| match segment {
            Segment::Node(operand) => match mapped_node_id(operand, changes) {
                Some(replacement) => {
                    changed = true;
                    Segment::Node(std::sync::Arc::new(replacement))
                }
                None => segment.clone(),
            },
            other => other.clone(),
        })
        .collect();
    changed.then(|| CheckedNodeId {
        package: id.package.clone(),
        path,
        ordinal: id.ordinal,
    })
}

/// The FSpec FR-322 producer identity for a timed node. Declared roots keep
/// their qualified declaration path; derived forms flatten their typed body
/// operands after the family and form path segments.
#[implements("FR-093-CON-2", "FR-531-AC-68", "FSpec-FR-322-AC-120")]
#[implements("FSpec-FR-322-AC-570")]
fn timed_model_node_id(
    ids: &StructuralIds,
    keys: &mut StructuralKeys,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CheckedNodeId, EmitRefusal> {
    if node.recursion_group.is_some() {
        return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
            "timed nodes cannot belong to a recursion group",
        ));
    }
    if node.declaration.is_some() {
        return Ok(node.node_id.clone());
    }
    let package = node.node_id.package.as_ref();
    // A claim's `clock_constraint` is emitted under the key S3 gave it, whose
    // ordinal follows lowering order. A constraint is its content (FSpec
    // FR-322 "Clause nodes"), so it takes no ordinal.
    let ordinal =
        fsl_semantics::check::timed_node_ordinal(node.semantic_form.as_ref(), node.node_id.ordinal);
    let mut operands = Vec::new();
    if TimedModelForm::from_wire(&node.semantic_form) != Some(TimedModelForm::Guard)
        || !scoped_guard_operands(keys, &node.body, &mut operands, bounds, storage)?
    {
        timed_body_operands(keys, &node.body, &mut operands, bounds, storage)?;
    }
    let key = fsl_semantics::check::derived_node_key(
        package,
        NodeTag::TimedModel,
        &node.semantic_form,
        operands,
        ordinal,
        bounds,
        storage,
    )?;
    Ok(node_id(ids, key))
}

/// The guard-only recursive suffix leaves legacy guard identities untouched.
#[implements("FSpec-FR-322-AC-570", "FR-356-AC-14")]
fn scoped_guard_operands(
    keys: &mut StructuralKeys,
    body: &CheckedTerm,
    operands: &mut Vec<PathSegment>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, EmitRefusal> {
    const BAD: EmitRefusal = fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
        "scoped guard identity has a term outside its closed grammar",
    );
    #[implements("FSpec-FR-322-AC-570")]
    fn members(term: &CheckedTerm) -> Result<&[CheckedTerm], EmitRefusal> {
        match term {
            CheckedTerm::Aggregate { members, .. } => Ok(members),
            _ => Err(BAD),
        }
    }
    #[implements("FSpec-FR-322-AC-570")]
    fn optional<'a>(term: &'a CheckedTerm, name: &str) -> Option<&'a CheckedTerm> {
        members(term).ok()?.iter().find_map(|term| match term {
            CheckedTerm::Binding {
                name: held, value, ..
            } if held.as_ref() == name => Some(value.as_ref()),
            _ => None,
        })
    }
    #[implements("FSpec-FR-322-AC-570")]
    fn bound<'a>(term: &'a CheckedTerm, name: &str) -> Result<&'a CheckedTerm, EmitRefusal> {
        optional(term, name).ok_or(BAD)
    }
    #[implements("FSpec-FR-322-AC-570")]
    fn text(term: &CheckedTerm) -> Result<&str, EmitRefusal> {
        let CheckedTerm::Literal { value, .. } = term else {
            return Err(BAD);
        };
        value.as_str().ok_or(BAD)
    }
    #[implements("FSpec-FR-322-AC-570")]
    fn word(value: impl ToString) -> PathSegment {
        PathSegment::Text(value.to_string())
    }

    let mut operand = |term: &CheckedTerm| -> Result<PathSegment, EmitRefusal> {
        let CheckedTerm::Reference { target } = term else {
            return Err(BAD);
        };
        Ok(PathSegment::Node(admitted_key(keys, target, bounds, storage)?))
    };
    let parts = members(bound(body, "parts")?)?;
    if !parts
        .iter()
        .any(|part| optional(part, "families").is_some())
    {
        return Ok(false);
    }
    operands.extend([
        word("operation"),
        operand(bound(body, "operation")?)?,
        word("parts"),
        word("predicate"),
    ]);
    for part in parts {
        operands.push(operand(bound(part, "predicate")?)?);
        for constraint in members(part)?
            .iter()
            .filter(|term| matches!(term, CheckedTerm::Reference { .. }))
        {
            operands.push(operand(constraint)?);
        }
    }
    if let Some(anchor) = optional(body, "point_anchor") {
        operands.extend([word("point_anchor"), operand(anchor)?]);
    }
    for (index, part) in parts.iter().enumerate() {
        if let Some(quantifier) = optional(part, "quantifier") {
            operands.extend([word("quantifier"), word(index), word(text(quantifier)?)]);
        }
    }
    operands.push(word("families"));
    enum Step<'a> {
        Outer(usize, &'a CheckedTerm),
        Family(usize, &'a CheckedTerm),
        Child(usize, &'a CheckedTerm),
        EndPart,
        EndFamily,
    }
    let mut pending: Vec<_> = parts
        .iter()
        .enumerate()
        .rev()
        .filter_map(|(index, part)| {
            optional(part, "families").map(|families| Step::Outer(index, families))
        })
        .collect();
    while let Some(step) = pending.pop() {
        match step {
            Step::EndPart => operands.push(word("end_part")),
            Step::EndFamily => operands.push(word("end_family")),
            Step::Outer(index, families) => {
                operands.extend([word("part"), word(index)]);
                pending.extend(
                    members(families)?
                        .iter()
                        .enumerate()
                        .rev()
                        .map(|(index, family)| Step::Family(index, family)),
                );
            }
            Step::Family(index, family) => {
                operands.extend([
                    word("family"),
                    word(index),
                    word("domain"),
                    operand(bound(family, "domain")?)?,
                    word("binders"),
                ]);
                for binder in members(bound(family, "binders")?)? {
                    operands.push(operand(binder)?);
                }
                operands.extend([
                    word("quantifier"),
                    word(text(bound(family, "quantifier")?)?),
                    word("parts"),
                ]);
                pending.push(Step::EndFamily);
                pending.extend(
                    members(bound(family, "parts")?)?
                        .iter()
                        .enumerate()
                        .rev()
                        .map(|(index, part)| Step::Child(index, part)),
                );
            }
            Step::Child(index, part) => {
                operands.extend([
                    word("part"),
                    word(index),
                    word("predicate"),
                    operand(bound(part, "predicate")?)?,
                    word("constraints"),
                ]);
                for constraint in members(part)?
                    .iter()
                    .filter(|term| matches!(term, CheckedTerm::Reference { .. }))
                {
                    operands.push(operand(constraint)?);
                }
                pending.push(Step::EndPart);
                if let Some(families) = optional(part, "families") {
                    operands.push(word("families"));
                    pending.extend(
                        members(families)?
                            .iter()
                            .enumerate()
                            .rev()
                            .map(|(index, family)| Step::Family(index, family)),
                    );
                }
            }
        }
    }
    Ok(true)
}

/// Append the literal values, binding names and reference identities of a
/// closed timed body in body order. An IR-validated timed node uses these four
/// term shapes only; any other shape is an internal producer disagreement.
#[implements("FSpec-FR-322-AC-570")]
fn timed_body_operands(
    keys: &mut StructuralKeys,
    term: &CheckedTerm,
    operands: &mut Vec<PathSegment>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
                fsl_semantics::check::push_timed_reference(
                    operands,
                    &admitted_key(keys, target, bounds, storage)?,
                );
            }
            CheckedTerm::Literal { type_id, value, .. } => {
                let type_node = admitted_key(keys, type_id, bounds, storage)?;
                let text = value
                    .as_str()
                    .map(str::to_owned)
                    .or_else(|| value.number_text().map(str::to_owned))
                    .ok_or(fsl_package_base::EmitRefusal::LiteralEncoding)?;
                fsl_semantics::check::push_timed_literal(operands, &type_node, &text);
            }
            _ => {
                return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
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
        let region = region.ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
    graph: &'a SourceCheckedGraph,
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
    graph: &SourceCheckedGraph,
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
#[implements("FR-322-AC-87")]
fn normalize_model_declaration_occurrences(
    nodes: &mut [CheckedSemanticNodeV2],
    source_map: &mut Vec<CheckedSourceMapEntry>,
) -> Result<(), EmitRefusal> {
    let generated = CheckedOccurrence {
        role: CheckedOccurrenceRole::Generated,
        ordinal: 0,
    };
    let is_root = |node: &&CheckedSemanticNodeV2| {
        node.node_tag.as_ref() == CheckedNodeTag::Model.as_wire()
            && node.semantic_form.as_ref() == "model_root"
            && matches!(
                node.owner.as_ref(),
                Some(CheckedNodeOwner::ModelRoot { .. })
            )
    };
    let entries = entries_of(
        nodes.iter().filter(is_root).map(|root| &root.node_id),
        source_map,
    );
    let mut root_regions = BTreeMap::new();
    for root in nodes.iter().filter(is_root) {
        let Some(CheckedNodeOwner::ModelRoot { identity }) = root.owner.as_ref() else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let Some(entry) = entry_of(&entries, &root.node_id, &generated) else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        if root_regions
            .insert(identity.to_string(), entry.regions.clone())
            .is_some()
        {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
    }
    drop(entries);

    // Each model-owned node's regions, and whether its one entry is written.
    let mut owned: BTreeMap<CheckedNodeId, (Vec<CheckedSourceRegion>, bool)> = BTreeMap::new();
    let mut order = Vec::new();
    for node in nodes.iter_mut().filter(|node| {
        matches!(node.node_tag.as_ref(), "model" | "relation")
            && matches!(node.owner.as_ref(), Some(CheckedNodeOwner::Model { .. }))
            && !(node.node_tag.as_ref() == CheckedNodeTag::Relation.as_wire()
                && node.semantic_form.as_ref() == "refinement")
    }) {
        let Some(CheckedNodeOwner::Model { identity, .. }) = node.owner.as_ref() else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let regions = root_regions
            .get(identity.as_ref())
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        node.occurrences = vec![generated.clone()];
        if owned
            .insert(node.node_id.clone(), (regions, false))
            .is_none()
        {
            order.push(node.node_id.clone());
        }
    }
    if owned.is_empty() {
        return Ok(());
    }
    source_map.retain_mut(|entry| {
        let Some((regions, written)) = owned.get_mut(&entry.node_id) else {
            return true;
        };
        if std::mem::replace(written, true) {
            return false;
        }
        entry.role = CheckedOccurrenceRole::Generated;
        entry.ordinal = 0;
        entry.regions.clone_from(regions);
        true
    });
    for node_id in order {
        if let Some((regions, false)) = owned.remove(&node_id) {
            source_map.push(CheckedSourceMapEntry {
                temporal_intervals: None,
                node_id,
                role: CheckedOccurrenceRole::Generated,
                ordinal: 0,
                regions,
            });
        }
    }
    Ok(())
}

/// The `model_root` node for one selection row, under the key the check
/// derived (`SourceCheckedGraph::model_roots`), the key a refinement over the model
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
    nodes.iter().find_map(|node| {
        fsl_package_base::internal::term_scan::first_literal_type(&node.body, kind)
    })
}

/// The checked timed models `source` times. Two units may bind one model
/// alias to two packages (FR-480 "Selections and imports"), so a time
/// source names its models through the model node, never the alias.
pub(crate) fn timed_models_of<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    source: &'g fsl_semantics::source::ModelTimeSource,
) -> impl Iterator<Item = TimedModelRef<'g>> {
    graph
        .checked()
        .timed_models()
        .iter()
        .zip(graph.timed_model_facts())
        .filter(move |(timed, _)| fsl_semantics::check::timed_by(timed, source))
        .map(|(model, facts)| TimedModelRef { model, facts })
}

/// One checked timed model with the facts the checker keeps beside it,
/// index-aligned in the graph.
#[derive(Clone, Copy)]
pub(crate) struct TimedModelRef<'g> {
    model: &'g filament_checked::model::timed::CheckedTimedModel,
    facts: &'g fsl_semantics::source::TimedModelFacts,
}

impl<'g> TimedModelRef<'g> {
    fn place_nodes(&self) -> &'g [NodeKey] {
        self.model.place_nodes()
    }

    fn urgency(&self) -> &'g [filament_checked::model::timed::CheckedUrgency] {
        self.model.urgency()
    }

    fn urgency_facts(&self) -> &'g [fsl_semantics::source::UrgencyFacts] {
        self.facts.urgency()
    }

    fn urgency_predicate_node(&self, index: usize) -> Option<NodeKey> {
        self.facts.urgency_predicate_node(index)
    }

    fn clause_nodes(&self) -> Option<&'g fsl_semantics::check::TimedClauseNodes> {
        self.facts.clause_nodes()
    }

    fn claim_constraints(&self) -> &'g [(fsl_semantics::check::ConstraintNodes, NodeKey)] {
        self.facts.claim_constraints()
    }
}

/// Emit a complete admitted package using typed timed models for its timed
/// nodes. The base package supplies the already-checked non-timed graph,
/// lock, source map, capability report and diagnostics; every timed node is
/// rewritten from `models` in its original graph position. The supplied
/// models must cover the base package's timed-node identities exactly and
/// preserve the admitted declarations on those identities.
///
/// Derived timed-node identities are recomputed from their written bodies, dependent
/// timed references and source-map entries are updated, and the package
/// identity is recomputed before the IR encoder writes the package.
#[implements("FR-093-CON-2", "FSpec-FR-322-AC-21", "FSpec-FR-322-AC-120", "FSpec-FR-415-AC-17")]
#[implements("FSpec-FR-322-AC-568", "FSpec-FR-322-AC-570")]
pub fn emit_timed_models(
    base: &CheckedPackageV2,
    models: &[TimedModelNodes],
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    let artifact_identity = base
        .lock()
        .sources
        .first()
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
        .and_then(|source| {
            crate::read::source_read::raw_source_ref(source)
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)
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
        let written = timed_model::write_nodes(model).map_err(|error| {
            fsl_package_base::EmitRefusal::TimedModelWriterInvariant(error.invariant())
        })?;
        for node in written {
            if CheckedNodeTag::from_wire(&node.node_tag) != Some(CheckedNodeTag::TimedModel) {
                return Err(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch);
            }
            match timed.entry(node.node_id.clone()) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(node);
                }
                std::collections::btree_map::Entry::Occupied(held) => {
                    timed_model::check_repeated_node(held.get(), &node)?;
                }
            }
        }
    }
    if expected != timed.keys().cloned().collect() {
        return Err(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch);
    }

    let mut nodes = base
        .resolved_graph()
        .nodes
        .iter()
        .map(|node| {
            if CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::TimedModel) {
                let replacement = timed
                    .remove(&node.node_id)
                    .ok_or(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch)?;
                if replacement.declaration != node.declaration {
                    return Err(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch);
                }
                Ok(replacement)
            } else {
                Ok(node.clone())
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    if !timed.is_empty() {
        return Err(fsl_package_base::EmitRefusal::TimedModelNodeSetMismatch);
    }

    let lock = base.lock().clone();
    let mut source_map = base.source_map().to_vec();
    let mut probe = NoopEmitProbe;
    let use_cancel = Cancel::new();
    let mut use_budget = UseEmissionBudget::new(limits, &use_cancel);
    let (bounds, storage) = execution(&use_budget);
    let (bounds, storage) = (&bounds, &storage);
    read_index_segments(ids, &mut nodes, &mut source_map, &mut probe, bounds, storage)?;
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
        bounds,
        storage,
    )?;
    order_dependencies(
        &mut nodes,
        fsl_package_base::EmitRefusal::TimedModelWriterInvariant,
        bounds,
        storage,
    )?;
    let (requirement_rows, path_condition_frames, renumbered, synthetics) =
        value_validity_requirements::carry_rows(
            base,
            &mut nodes,
            &mut source_map,
            bounds,
            storage,
        )?;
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
    let (bounds, storage) = execution(&use_budget);
    let type_invariant_forms = base
        .type_invariant_forms_bounded(&bounds, &storage)
        .map_err(|failure| match failure {
            filament_contract_model::CheckedReferenceTraversalError::Budget(stop) => {
                fsl_package_base::EmitRefusal::Stopped(Box::new(stop))
            }
            filament_contract_model::CheckedReferenceTraversalError::Allocation {
                requested,
            } => fsl_package_base::EmitRefusal::TypeInvariantCarry(format!(
                "invariant table allocation of {requested} bytes failed"
            )),
        })?
        .map(|forms| {
            forms
                .iter()
                .map(|form| form.row.clone())
                .collect::<Vec<_>>()
        });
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
    let protocol_requirements = protocol_requirements::carried_rows(base, &mut use_budget)?;
    let package = fsl_package_base::internal::emitted_package(base.name(), &lock, |name| {
        encode_checked_package_v2_with_protocol_requirement_occurrences(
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
            protocol_requirements.as_deref(),
            &capability_report,
            &diagnostics,
            fsl_package_base::internal::canonical_limits(limits),
        )
        .map_err(fsl_package_base::EmitRefusal::from)
    })?;
    let selected_rows: fsl_package_base::internal::SelectedEmissionRows = (
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let parts = fsl_package_base::internal::EmissionParts::new(
        package,
        artifact_identity,
        Vec::new(),
        own_evidence(&lock),
        capability_report,
        Arc::new(inspection_source_map),
    )
    .selected_rows(selected_rows)
    .identity_row_selection(IdentityRowSelection::default())
    .retained_nodes(retained_nodes(&semantic_graph));
    Ok(identity_rows::with_identity_row_selection(
        fsl_package_base::internal::emission(parts),
        &[],
    ))
}

/// [`emit`] against an IR whose v2 vocabulary `decodes` describes in place of
/// the one this build links: a node whose tag and form it refuses is omitted
/// with [`OmissionCause::UnsupportedForm`], together with every node that
/// names it (FR-320-AC-2). Only this module's own tests call it.
#[cfg(test)]
fn emit_package_decoding(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    limits: EmitLimits,
) -> Result<Emission, EmitRefusal> {
    emit_package_inner_with_probe(
        package,
        regions,
        |_| None,
        &source_emission_cancel(package, limits)?,
        EmitPackagePlan {
            decodes,
            temporal_selections: &[],
            limits,
        },
        &mut NoopEmitProbe,
        None,
    )
}

/// The [`CheckedNodeId`] a request's `fault` closure receives for the graph
/// node `key` names ([`node_id`]'s own conversion), so a dependent crate's
/// test can target one specific node (e.g. a `frame` node found via
/// [`fsl_semantics::check::SemanticNode::key`]) without reimplementing the
/// conversion. Public only under `test-support`.
#[cfg(any(test, feature = "test-support"))]
#[doc(hidden)]
pub fn checked_node_id_of(key: &NodeKey) -> CheckedNodeId {
    crate::wire_id::structural_id(key)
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
    graph: &'g SourceCheckedGraph,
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
    graph: &'g SourceCheckedGraph,
    abstraction: Option<&'g AbstractionNodes>,
    declared_forms: &'g [(SemanticNode, Location)],
    interned: &[InternedNode<'g>],
    admission: Admission<'_>,
) -> Result<Candidates<'g>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let mut recorded = recorded_occurrences(graph, bounds, storage)?;
    // CW-05 is an original compiler product: keep the presence expression,
    // without publishing its declaration as a separate clause node.
    let unwritten_clauses: HashSet<NodeKey> = graph
        .checked()
        .state_clauses()
        .iter()
        .filter(|clause| !graph.state_clause_has_package_node(clause))
        .map(|clause| clause.identity().clone())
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
    let mut held: HashSet<NodeKey> = if interned.is_empty() {
        HashSet::new()
    } else {
        candidates
            .iter()
            .map(|candidate| candidate.key.clone())
            .collect()
    };
    for interned in interned {
        // The importing graph may already contain the same local identity
        // (notably built-in scalar nodes). In that case the imported source
        // key resolves to the existing local node; emitting a second node
        // with that identity would make the graph ambiguous.
        if held.contains(&interned.key) {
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
        held.insert(interned.key.clone());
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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

/// Keep the temporal semantics of emitted probability claims in the
/// existing lock selection rows; an unused profile alias selects nothing.
#[implements("FR-940-AC-39", "FR-940-AC-58")]
fn select_probability_formula_profiles(
    graph: &SourceCheckedGraph,
    profiles: &mut Vec<filament_contract_model::CheckedSelection>,
) -> Result<(), EmitRefusal> {
    let definitions = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .enumerate()
        .filter(|(_, claim)| {
            fsl_semantics::check::claim_bounded_measure(claim)
                || matches!(
                    claim.form(),
                    ProbForm::LongRunFraction { .. }
                        | ProbForm::Probability {
                            event: Event::Formula { .. },
                            ..
                        }
                )
        })
        .map(|(index, _)| {
            let profile = graph
                .probabilistic_facts()
                .claim(index)
                .and_then(|facts| facts.profile())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            Ok((profile.authority(), profile.identity()))
        })
        .collect::<Result<std::collections::BTreeSet<_>, EmitRefusal>>()?;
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
    Ok(())
}

/// Whether a written node is a protocol control.
#[cfg(test)]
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
/// [`emit`] encodes them. Only tests read typed nodes beside the
/// bytes; an [`Emission`] does not retain them.
#[cfg(test)]
pub(crate) fn emitted_document_nodes(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    limits: EmitLimits,
) -> Result<Vec<CheckedSemanticNodeV2>, EmitRefusal> {
    if crate::has_original_source_operation(package) {
        return crate::original_source_operation(package)?.document_nodes(regions, limits);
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

#[implements("FR-530-AC-11")]
/// FSpec FR-490, FR-491: each guarantee and composition declaration is a
/// `correspondence` node beside the graph's own.
fn declared_forms_for_emission(
    graph: &SourceCheckedGraph,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(SemanticNode, Location)>, Stop> {
    graph
        .implementation_guarantees()
        .iter()
        .map(|guarantee| Ok(guarantee.semantic_node()))
        .chain(
            graph
                .compositions()
                .iter()
                .map(|composition| composition.semantic_node(bounds, storage)),
        )
        .collect()
}

/// [`emit_package_inner_with_probe`], also returning the typed graph nodes with
/// document-held operand indices when `keep_nodes` is set (empty otherwise).
/// The emission itself never holds them: a caller that reads typed nodes
/// (the per-protocol results) takes them here and drops them when done.
///
/// The emission runs under the value bounds and live storage owner of its
/// one use budget. A refusal over the output ceiling gets the package's first
/// occurrence as its locus, except a failure injected by `fault` outside a
/// source operation, which is returned as the fault wrote it.
#[allow(clippy::too_many_arguments)]
fn emit_package_nodes(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    cancel: &Cancel,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    temporal_selections: &[TemporalClockSelection],
    limits: EmitLimits,
    keep_nodes: bool,
    retained_graph: Option<&mut AnalysisGraphCapture>,
    probe: &mut dyn EmitProbe,
    source_owner: Option<&mut UseEmissionBudget>,
) -> Result<(Emission, Vec<CheckedSemanticNodeV2>), EmitRefusal> {
    let mut local_budget = None;
    let operation = source_owner.is_some();
    let use_budget = use_owner(package, cancel, limits, source_owner, &mut local_budget)?;
    emit_package_nodes_in(
        package,
        regions,
        fault,
        cancel,
        decodes,
        temporal_selections,
        limits,
        keep_nodes,
        retained_graph,
        probe,
        use_budget,
        operation,
    )
}

/// The use budget an emission runs under: the operation's prepared owner, or
/// a local one when the package has no owner.
fn use_owner<'b>(
    package: &CheckedPackage,
    cancel: &Cancel,
    limits: EmitLimits,
    source_owner: Option<&'b mut UseEmissionBudget>,
    local_budget: &'b mut Option<UseEmissionBudget>,
) -> Result<&'b mut UseEmissionBudget, EmitRefusal> {
    if let Some(owner) = source_owner {
        if !owner.prepared_for(package.checker_record()) {
            return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
        }
        if !owner.matches_context(limits, cancel) {
            return Err(fsl_package_base::EmitRefusal::SourceUseContextChanged);
        }
        Ok(owner)
    } else {
        if checked_data::source_use_owner(package).is_some() {
            return Err(fsl_package_base::EmitRefusal::SourceUseOwnerRequired);
        }
        Ok(local_budget.insert(UseEmissionBudget::new(limits, cancel)))
    }
}

/// [`emit_package_nodes`] under the resolved `use_budget`; `operation` says
/// it is an operation's prepared owner.
#[allow(clippy::too_many_arguments)]
fn emit_package_nodes_in(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
    fault: impl Fn(&CheckedNodeId) -> Option<EmitRefusal>,
    cancel: &Cancel,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
    temporal_selections: &[TemporalClockSelection],
    limits: EmitLimits,
    keep_nodes: bool,
    retained_graph: Option<&mut AnalysisGraphCapture>,
    probe: &mut dyn EmitProbe,
    use_budget: &mut UseEmissionBudget,
    operation: bool,
) -> Result<(Emission, Vec<CheckedSemanticNodeV2>), EmitRefusal> {
    let (bounds, storage) = execution(use_budget);
    let injected = core::cell::Cell::new(false);
    let fault = |node: &CheckedNodeId| {
        let refusal = fault(node);
        injected.set(injected.get() || refusal.is_some());
        refusal
    };
    emit_package_nodes_with(
        package,
        regions,
        fault,
        cancel,
        decodes,
        temporal_selections,
        limits,
        keep_nodes,
        retained_graph,
        probe,
        use_budget,
        &bounds,
        &storage,
    )
    .map_err(|refusal| {
        if injected.get() && !operation {
            refusal
        } else {
            locate_output_limit(refusal, package.checker_record(), &bounds, &storage)
        }
    })
}

/// The emission's value bounds and live storage owner: the ones its use
/// budget holds. Both handles are shared.
fn execution(budget: &UseEmissionBudget) -> (Bounds, StorageBudget) {
    use filament_contract_model::CheckedTraversalBudget;
    (budget.bounds().clone(), budget.storage().clone())
}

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
#[implements("FR-530-AC-11")]
#[implements("FR-531-AC-84")]
#[implements("FR-1064-AC-10", "FSpec-FR-322-AC-667")]
#[implements("FSpec-FR-322-AC-120")]
fn emit_package_nodes_with(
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
    mut use_budget: &mut UseEmissionBudget,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(Emission, Vec<CheckedSemanticNodeV2>), EmitRefusal> {
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::PreLockGraphTemporal));
    let ids_table = StructuralIds::default();
    let ids = &ids_table;
    let denied = || {
        cancel
            .poll()
            .then(|| cancel.cause())
            .flatten()
            .map(|cause| fsl_package_base::EmitRefusal::Cancelled { cause })
    };
    if let Some(refusal) = denied() {
        return Err(refusal);
    }
    let graph = package.checker_record();
    let source_keys = source_declaration_key_rewrites(graph, bounds, storage)?;
    let mut timed_models_by_source: BTreeMap<(String, NodeKey), Vec<TimedModelRef<'_>>> =
        BTreeMap::new();
    for (model, facts) in graph
        .checked()
        .timed_models()
        .iter()
        .zip(graph.timed_model_facts())
    {
        timed_models_by_source
            .entry((model.model().to_owned(), model.model_node().clone()))
            .or_default()
            .push(TimedModelRef { model, facts });
    }
    let declared_forms = declared_forms_for_emission(graph, bounds, storage)?;
    // FSpec FR-491: a component's subject and clauses are nodes of a
    // dependency, whose operands this package names by their position there.
    let mut foreign = ForeignNodes::of(package, limits, use_budget)?;
    let abstraction = package
        .abstraction()
        .map(|relation| graph.abstraction_nodes(relation, bounds, storage))
        .transpose()?
        .transpose()
        .map_err(fsl_package_base::EmitRefusal::Abstraction)?;
    let interned = interned_component_operands(
        package,
        graph,
        abstraction.as_ref(),
        &foreign,
        bounds,
        storage,
    )?;
    let candidates = candidates_of(
        ids,
        &foreign,
        graph,
        abstraction.as_ref(),
        &declared_forms,
        &interned,
        Admission { bounds, storage },
    )?;
    let OmissionPlan {
        selected_dimension_packages,
        causes: omitted_causes,
        keys: omitted_keys,
        dropped,
        mut omitted,
    } = plan_omissions(ids, package, &candidates, decodes)?;
    let kept: Vec<&Candidate<'_>> = candidates
        .values()
        .enumerate()
        .filter(|(position, _)| !dropped.contains(position))
        .map(|(_, candidate)| candidate)
        .collect();
    if kept.is_empty()
        && graph.checked().refinements().is_empty()
        && graph.inductions().is_empty()
        && graph.checked().task_sets().claims().is_empty()
    {
        return Err(fsl_package_base::EmitRefusal::NothingToEmit { omitted });
    }
    let order = graph_order(&kept);
    let emitted_keys: HashSet<NodeKey> =
        kept.iter().map(|candidate| candidate.key.clone()).collect();
    let selected_row_drafts =
        SelectedRowDrafts::of(ids, graph, package.selected_rows().tuples(), &emitted_keys);
    let (mut source_map, mut sources) = source_map(graph, &order, &regions)?;
    sources.extend(graph.sources().into_iter().map(source_artifact));
    let wire_nodes =
        order
            .iter()
            .map(
                |candidate| match denied().or_else(|| fault(&candidate.id)) {
                    Some(refusal) => Err(refusal),
                    None => {
                        candidate.wire_node(
                            ids,
                            &selected_dimension_packages,
                            &|index, key| match index {
                                Some(index) => graph.function_check_mode(index),
                                None => reward_function_check_mode(
                                    graph.checked().probabilistic_model(),
                                    key,
                                ),
                            },
                            bounds,
                            storage,
                        )
                    }
                },
            )
            .collect::<Result<Vec<_>, _>>()?;
    let mut nodes = wire_nodes;
    induction::append(
        ids,
        graph,
        &emitted_keys,
        &mut nodes,
        &mut source_map,
        &mut sources,
        Admission { bounds, storage },
    )?;
    let clock_union_reset_projection =
        project_clock_union_resets(graph, &mut nodes, &source_map, &order, use_budget)?;
    for node in &mut nodes {
        rewrite_source_keys_in_clock_place(node, &source_keys)?;
    }
    let EmittedRefinements {
        refinements: emitted_refinements,
        ids: emitted_refinement_ids,
        mut step_rows,
    } = append_refinement_nodes(
        ids,
        PackageLimits { package, limits },
        &mut foreign,
        RowSink {
            nodes: &mut nodes,
            source_map: &mut source_map,
        },
        &mut sources,
        Admission { bounds, storage },
        use_budget,
    )?;
    let mut timed_substitutions: Vec<(NodeKey, NodeKey)> = Vec::new();
    if !graph.time_sources().is_empty() {
        let mut lookup = TimeSourceLookup::new(
            ids,
            &nodes,
            timed_models_by_source
                .values()
                .flatten()
                .flat_map(|timed| timed.place_nodes()),
            bounds,
            storage,
        )?;
        let text_type = match literal_type(&nodes, "text") {
            Some(id) => id,
            None => node_id(
                ids,
                fsl_semantics::check::builtin_text_type_key(
                    graph.checked().package_name(),
                    bounds,
                    storage,
                )?,
            ),
        };
        let rational_type = node_id(
            ids,
            fsl_semantics::check::builtin_rational_type_key(
                graph.checked().package_name(),
                bounds,
                storage,
            )?,
        );
        time_source_nodes::append_time_source_nodes(time_source_nodes::TimeSourceNodeRequest {
            ids,
            graph,
            timed_models_by_source: &timed_models_by_source,
            existing_node_ids: &mut lookup.existing_node_ids,
            keys: &mut lookup.keys,
            clock_place_nodes: &lookup.clock_place_nodes,
            text_type: &text_type,
            rational_type: &rational_type,
            nodes: &mut nodes,
            source_map: &mut source_map,
            bounds,
            storage,
        })?;
        drop(lookup);
        timed_substitutions.extend(emit_time_source_models(
            ids,
            graph,
            &timed_models_by_source,
            &mut nodes,
            &mut source_map,
            use_budget,
            Admission { bounds, storage },
        )?);
        #[cfg(test)]
        probe.event(EmitProbeEvent::TypedGraph(&nodes, &source_map));
    }
    // FSpec FR-370: a `duration` window typed by a model-owned time unit
    // names that unit's nodes, which S3 does not lower; each is written once,
    // located at the clause that names it.
    let mut index = NodeIndex::default();
    for (temporal, facts) in graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
    {
        let mut model_nodes =
            fsl_semantics::source::duration_window_model_nodes(temporal.clause(), facts).peekable();
        if model_nodes.peek().is_none() {
            continue;
        }
        let location = graph
            .checked()
            .occurrences()
            .resolve(&temporal.identity().clone(), temporal.claim())
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let region = graph
            .region(location)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        for nominal in model_nodes {
            if index
                .position(&nodes, &node_id(ids, &nominal.key))
                .is_some()
            {
                continue;
            }
            write_time_nominal(
                ids,
                graph,
                nominal,
                &region,
                &mut nodes,
                &mut source_map,
                Admission { bounds, storage },
            )?;
        }
    }
    append_model_roots(
        ids,
        graph
            .model_roots()
            .zip(graph.model_root_locations().iter().map(&regions)),
        &mut nodes,
        &mut source_map,
    )?;
    // The meter charges the canonical rows that are written below.
    let mut meter = OutputSteps::new(limits);
    let correspondence_nodes = model_correspondence::append(
        ids,
        graph,
        &regions,
        &mut nodes,
        &mut source_map,
        &mut meter,
        Admission { bounds, storage },
    )?;
    normalize_model_declaration_occurrences(&mut nodes, &mut source_map)?;
    probabilistic::append_probabilistic_nodes(
        ids,
        graph,
        &mut nodes,
        &mut source_map,
        bounds,
        storage,
    )?;
    probabilistic::write_claim_bodies(
        ids,
        graph,
        &timed_substitutions,
        &mut nodes,
        &mut source_map,
        bounds,
        storage,
    )?;
    let mut schedulability_claim_rows = append_schedulability_claims(
        ids,
        graph,
        graph.checked().task_sets(),
        &mut nodes,
        &mut source_map,
        Admission { bounds, storage },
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
        &mut nodes,
        &mut source_map,
        &value_validity_region,
        value_validity_requirements::Omissions {
            omitted: &omitted_causes,
            renamed: &timed_substitutions,
        },
        Admission { bounds, storage },
    )?;
    omitted.extend(value_validity.omitted.iter().cloned());
    omitted.sort_by(|left, right| {
        fsl_package_base::internal::omitted_node_fields(left)
            .0
            .cmp(fsl_package_base::internal::omitted_node_fields(right).0)
    });
    // FSpec FR-322-AC-137: selected-model roots and their source-map entries
    // follow every other emitted node and source-map entry.
    move_model_roots_to_end(&mut nodes, &mut source_map);
    map_embedded_body_to_original(graph, &mut nodes, &mut source_map, &mut sources)?;
    let (profile_selections, laws) =
        lock_profile_selections(graph, &order, &emitted_refinements, &nodes)?;

    let (edition, definition_selections) =
        catalog_selections(graph.header_layers(), &laws, graph.extension_selections());
    let root = DefinitionRole::Root.identity();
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
        Some(original_roots::OriginalRoots::new(&order, use_budget)?)
    } else {
        None
    };
    let mut use_source_keys = Vec::new();
    let inspection_source_map = inspection_source_map(
        ids,
        &source_map,
        has_consuming_roots.then_some(&mut use_source_keys),
        original_roots.as_ref(),
        use_budget,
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
        bounds,
        storage,
    )?;
    drop(original_roots);
    let correspondence_views_by_id = correspondence_nodes
        .into_iter()
        .map(|(key, view)| {
            emitted_node_ids
                .get(&key)
                .cloned()
                .map(|id| (id, view))
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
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
    if let Some(refusal) = denied() {
        return Err(refusal);
    }
    let producer_node_ids =
        producer_node_ids_after_timed_rekey(&emitted_node_ids, &timed_substitutions)?;
    let temporal_rows = temporal_binding_rows(
        graph,
        NodeIdMaps {
            emitted: &emitted_node_ids,
            producer: &producer_node_ids,
        },
        &nodes,
        &source_map,
        temporal_selections,
        retained_graph.as_deref_mut(),
        Admission { bounds, storage },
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
    let claim_names = claim_name_rows(
        graph,
        ids,
        &emitted_node_ids,
        &producer_node_ids,
        &nodes,
        &source_map,
        Admission { bounds, storage },
    )?;
    meter.charge(&claim_names)?;
    let mut equality_producer_identity_rows = equality_producer_emission_rows_excluding(
        graph,
        &producer_node_ids,
        &source_map,
        &omitted_keys,
        &clock_union_reset_projection.equality_keys,
        bounds,
        storage,
    )?;
    let mut equality_fact_witness_rows = equality_fact_witness_rows(
        graph,
        &producer_node_ids,
        &nodes,
        &equality_producer_identity_rows,
        bounds,
        storage,
    )?;
    let omitted_use_keys = if has_consuming_roots && !dropped.is_empty() {
        original_omitted_use_keys(&candidates, &dropped, use_budget)?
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
        &omitted_keys,
        &omitted_use_keys,
        &regions,
        &mut meter,
        &mut use_budget,
        bounds,
        storage,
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
                .relabel_term_data(&row_ids, data, use_budget)?;
        }
        value_validity.renumbering.relabel_equality_rows(
            &row_ids,
            &mut equality_producer_identity_rows,
            &mut equality_fact_witness_rows,
            &source_map,
            bounds,
            storage,
        )?;
    }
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
                filament_exact::UnitId::Declared(unit.key.clone()),
            ))
        })
        .collect();
    let (selected_enum_declaration_rows, selected_enum_member_rows) =
        source_enum_rows(graph, &emitted_node_ids)?;
    let selected_model_enum_shape_rows = model_enum_shape_rows(graph, &emitted_node_ids)?;
    let selected_model_union_rows = model_union_rows(graph, &emitted_node_ids, bounds, storage)?;
    let selected_source_union_rows = source_union_rows(graph, &emitted_node_ids, bounds, storage)?;
    let selected_source_record_rows =
        source_record_rows(graph, &emitted_node_ids, bounds, storage)?;
    let (selected_source_object_rows, source_object_member_facts, source_object_operations) =
        source_object_rows(graph, &emitted_node_ids, bounds, storage)?;
    let selected_source_operation_rows =
        source_operation_rows(graph, &emitted_node_ids, bounds, storage)?;
    let selected_source_tuple_rows =
        source_tuple_rows(graph, &emitted_node_ids, bounds, storage)?;
    let relation_rows =
        model_relation_requirements::rows(graph, &emitted_node_ids, &emitted_refinement_ids)?;
    let requirement_rows = value_validity_requirements::rows(
        ids,
        graph,
        &producer_node_ids,
        &value_validity,
        &relation_rows,
        value_validity_requirements::Omissions {
            omitted: &omitted_causes,
            renamed: &timed_substitutions,
        },
        Admission { bounds, storage },
    )?;
    value_validity_requirements::renumber_records(&requirement_rows, &mut nodes, &mut source_map)?;
    meter.charge(&requirement_rows)?;
    let path_condition_frames =
        value_validity_requirements::frame_rows(
            ids,
            &producer_node_ids,
            &value_validity.frames,
            bounds,
            storage,
        )?;
    let type_invariant_forms = type_invariants::rows(graph, &producer_node_ids)?;
    if let Some(rows) = &type_invariant_forms {
        meter.charge(rows)?;
    }
    let selected_source_collection_rows =
        source_collection_rows(graph, &emitted_node_ids, bounds, storage)?;
    let operation_effects = graph
        .operation_effects()
        .and_then(|frames| operation_effect_rows(frames, &nodes));
    let operation_body_rows = operation_body_rows(graph, &emitted_node_ids, &nodes);
    let correlation_rows = protocol_correlation_rows(graph, &producer_node_ids, &source_map)?;
    let protocol_requirements = protocol_requirements::rows(graph, &producer_node_ids, use_budget)?;
    if !protocol_requirements.is_empty() {
        meter.charge(&protocol_requirements)?;
    }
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
                use_budget,
            )?;
        }
        return Err(refusal);
    }
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::SourceRequirementOperand,
    ));
    let selected_exact_declaration_rows = package.selected_rows().declarations().to_vec();
    let selected_exact_field_rows = package.selected_rows().fields().to_vec();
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
        Admission { bounds, storage },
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
    let package = fsl_package_base::internal::emitted_package(
        graph.checked().package_name(),
        &lock,
        |name| {
            encode_checked_package_v2_with_protocol_requirement_occurrences(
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
                    operation_effects: operation_effects.as_deref(),
                    operation_bodies: operation_body_rows.as_deref(),
                    schedulability_claims: (!schedulability_claim_rows.is_empty())
                        .then_some(schedulability_claim_rows.as_slice()),
                },
                (!requirement_rows.is_empty()).then_some(requirement_rows.as_slice()),
                Some(&correlation_rows),
                (!path_condition_frames.is_empty()).then_some(path_condition_frames.as_slice()),
                type_invariant_forms.as_deref(),
                (!protocol_requirements.is_empty()).then_some(protocol_requirements.as_slice()),
                &capability_report,
                &diagnostics,
                fsl_package_base::internal::canonical_limits(limits),
            )
            .map_err(|error| {
                semantic_graph
                    .nodes
                    .iter()
                    .find_map(|node| node.body.stopped())
                    .map_or_else(
                        || fsl_package_base::EmitRefusal::from(error),
                        |stop| fsl_package_base::EmitRefusal::from(stop.clone()),
                    )
            })
        },
    )?;
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::FinalEncode));

    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::RetainedPostEncode));
    probe.event(EmitProbeEvent::PhaseStarted(S4Phase::RetainedSummary));
    probe.event(EmitProbeEvent::PhaseFinished(S4Phase::RetainedSummary));

    // The typed nodes outlive the bytes only for a caller that reads them,
    // or for the identity-row selection when the acquisition selected
    // exact rows; otherwise they are dropped here, before the package is
    // returned and remembered.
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
    // A cancel here is the emitter's cancellation, as at its other checkpoints.
    if let Some(refusal) = denied() {
        return Err(refusal);
    }
    let selected_rows: fsl_package_base::internal::SelectedEmissionRows = (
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
    );
    let temporal_rows = fsl_package_base::internal::temporal_rows(
        temporal_clause_refs,
        lock.profile_selections,
        temporal_bindings,
    );
    let parts = fsl_package_base::internal::EmissionParts::new(
        package,
        graph.source().clone(),
        omitted,
        evidence,
        capability_report.to_vec(),
        Arc::new(inspection_source_map),
    )
    .with_model_aliases(model_aliases::retain(graph, use_budget)?)
    .selected_rows(selected_rows)
    .identity_row_selection(IdentityRowSelection::default())
    .equality_rows(equality_producer_identity_rows, equality_fact_witness_rows)
    .retained_nodes(retained_nodes)
    .temporal_rows(temporal_binding_rows, temporal_rows);
    let emission = fsl_package_base::internal::emission(parts);
    probe.event(EmitProbeEvent::PhaseFinished(
        S4Phase::RetainedEmissionAssembly,
    ));
    probe.event(EmitProbeEvent::PhaseStarted(
        S4Phase::RetainedIdentitySelection,
    ));
    let emission = identity_rows::with_identity_row_selection(emission, &document);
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
    admission: Admission<'_>,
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
    let retained_nodes = retained_nodes_for_nodes(&nodes);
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
            let body = model_correspondence::streaming_body(
                body,
                view,
                &type_kinds,
                admission,
            )?;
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
    use_budget: &mut UseEmissionBudget,
) -> Result<(), EmitRefusal> {
    let (bounds, storage) = execution(use_budget);
    let node_ids = nodes
        .iter()
        .map(|node| node.node_id.clone())
        .collect::<Vec<_>>();
    let invariant = || fsl_package_base::EmitRefusal::SourceMapInvariant;
    let wire =
        crate::wire_id::WireGraph::with_operand_rows(&node_ids, operand_rows, &bounds, &storage)
            .map_err(|error| wire_id_refusal(error, invariant()))?;
    let mut final_unavailable = BTreeMap::new();
    for (key, cause) in std::mem::take(&mut retained.unavailable) {
        if let Some(id) = producer_node_ids.get(&key) {
            let canonical = wire
                .key(id, &bounds, &storage)
                .map_err(|error| wire_id_refusal(error, invariant()))?;
            final_unavailable.insert(canonical, cause.clone());
        }
        final_unavailable.insert(key, cause);
    }
    let indexed = crate::analysis_emission::from_emitted_nodes(
        wire,
        final_unavailable,
        nodes,
        use_budget,
    );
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
#[implements("FR-383-AC-70")]
fn lock_profile_selections(
    graph: &SourceCheckedGraph,
    order: &[&Candidate<'_>],
    emitted_refinements: &[(&CheckedRefinement, &RefinementFacts)],
    nodes: &[CheckedSemanticNodeV2],
) -> Result<(Vec<CheckedSelection>, Vec<DefinitionReference>), EmitRefusal> {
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
    for (_, facts) in emitted_refinements {
        push_selection(
            &mut profile_selections,
            agent_ix_selection(
                CheckedSelectionRole::TemporalProfile,
                facts.profile().selection.identity.as_str(),
            ),
        );
    }
    // Cover each emitted control's own governing selection, including profiles
    // whose controls need no clock row. Unemitted declarations select nothing.
    for node in nodes {
        if let CheckedTerm::Application {
            temporal_profile: Some(definition),
            ..
        } = &node.body
        {
            if !profile_selections.iter().any(|selection| {
                selection.role == CheckedSelectionRole::TemporalProfile
                    && selection.definition == *definition
            }) {
                push_selection(
                    &mut profile_selections,
                    CheckedSelection {
                        role: CheckedSelectionRole::TemporalProfile,
                        definition: definition.clone(),
                    },
                );
            }
        }
    }
    select_probability_formula_profiles(graph, &mut profile_selections)?;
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
    Ok((profile_selections, laws))
}

/// What one time source's emission reads and never changes.
#[derive(Clone, Copy)]
struct TimedSourceContext<'a, 'g> {
    ids: &'a StructuralIds,
    graph: &'a SourceCheckedGraph,
    timed_models_by_source: &'a BTreeMap<(String, NodeKey), Vec<TimedModelRef<'g>>>,
    clock_place_nodes: &'a TimedClockPlaces,
    text_type: &'a CheckedNodeId,
    rational_type: &'a CheckedNodeId,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

/// The typed graph a time source's nodes are appended to.
struct TimedGraphParts<'a> {
    nodes: &'a mut Vec<CheckedSemanticNodeV2>,
    source_map: &'a mut Vec<CheckedSourceMapEntry>,
    existing_node_ids: &'a mut HashSet<NodeKey>,
    keys: &'a mut StructuralKeys,
}

/// FSpec FR-322 "Timed-model nodes": writes every time source's timed model,
/// then rekeys, merges and orders the timed aggregates. Returns the key
/// substitutions the rekeying made.
#[implements("FSpec-FR-322-AC-120")]
fn emit_time_source_models(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    timed_models_by_source: &BTreeMap<(String, NodeKey), Vec<TimedModelRef<'_>>>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    use_budget: &mut UseEmissionBudget,
    admission: Admission<'_>,
) -> Result<Vec<(NodeKey, NodeKey)>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let mut timed_substitutions = Vec::new();
    let mut lookup = TimeSourceLookup::new(
        ids,
        nodes,
        timed_models_by_source
            .values()
            .flatten()
            .flat_map(|timed| timed.place_nodes()),
        bounds,
        storage,
    )?;
    let text_type = match literal_type(nodes, "text") {
        Some(id) => id,
        None => node_id(
            ids,
            fsl_semantics::check::builtin_text_type_key(
                graph.checked().package_name(),
                bounds,
                storage,
            )?,
        ),
    };
    let rational_type = node_id(
        ids,
        fsl_semantics::check::builtin_rational_type_key(
            graph.checked().package_name(),
            bounds,
            storage,
        )?,
    );
    for (index, source) in graph.time_sources().iter().enumerate() {
        write_time_source(
            TimedSourceContext {
                ids,
                graph,
                timed_models_by_source,
                clock_place_nodes: &lookup.clock_place_nodes,
                text_type: &text_type,
                rational_type: &rational_type,
                bounds,
                storage,
            },
            index,
            source,
            TimedGraphParts {
                nodes: &mut *nodes,
                source_map: &mut *source_map,
                existing_node_ids: &mut lookup.existing_node_ids,
                keys: &mut lookup.keys,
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
    if timed_order::order_timed_aggregates(nodes, source_map, bounds, storage)? {
        timed_substitutions.extend(rekey_timed_model_nodes(
            ids, nodes, source_map, &mut None, use_budget,
        )?);
        merge_equal_timed_nodes(nodes, source_map)?;
    }
    timed_substitutions.extend(settle_clock_predicates(ids, nodes, source_map, bounds, storage)?);
    Ok(timed_substitutions)
}

/// The wire ID of the declared root retained for this checked time source.
#[implements("FR-093-CON-2")]
fn time_source_root_id(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    index: usize,
) -> Result<CheckedNodeId, EmitRefusal> {
    let key = graph
        .time_source_root_key(index)
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
        .map_err(|stop| EmitRefusal::from(stop.clone()))?;
    Ok(node_id(ids, key.clone()))
}

/// One time source's timed model nodes, scalar types and source-map entries.
#[implements("FR-093-CON-2", "FSpec-FR-322-AC-120")]
fn write_time_source(
    cx: TimedSourceContext<'_, '_>,
    index: usize,
    source: &fsl_semantics::source::ModelTimeSource,
    parts: TimedGraphParts<'_>,
) -> Result<(), EmitRefusal> {
    let TimedSourceContext {
        ids,
        graph,
        timed_models_by_source,
        clock_place_nodes,
        text_type,
        rational_type,
        bounds,
        storage,
    } = cx;
    let TimedGraphParts {
        nodes,
        source_map,
        existing_node_ids,
        keys,
    } = parts;
    let source_timed_models = timed_models_by_source
        .get(&(source.model.clone(), source.model_node.clone()))
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    let placeholder = |kind: &str| {
        fsl_semantics::check::structural_node_key(
            graph.checked().package_name(),
            vec![PathSegment::Text(format!("timed-pending-{kind}-{index}"))],
            0,
            bounds,
            storage,
        )
        .map(|key| node_id(ids, key))
        .map_err(EmitRefusal::from)
    };
    let root_id = time_source_root_id(ids, graph, index)?;
    let unit_source = source
        .declared_in
        .clone()
        .unwrap_or_else(|| graph.source().clone());
    let mut model = timed_model::from_checked_time_source(
        source,
        placeholder("source")?,
        root_id,
        CheckedNodeOwner::Source {
            authority: unit_source.authority().into(),
            identity: unit_source.identity().into(),
        },
        text_type.clone(),
        rational_type.clone(),
        Admission { bounds, storage },
    )?;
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
        keys,
        ScalarTypeNode {
            id: text_type,
            form: "text",
            region: &generated,
        },
        Admission { bounds, storage },
    )?;
    if matches!(&source.source, TimeSourceKind::Tick { .. }) {
        push_scalar_type_indexed(
            nodes,
            source_map,
            existing_node_ids,
            keys,
            ScalarTypeNode {
                id: rational_type,
                form: "rational",
                region: &generated,
            },
            Admission { bounds, storage },
        )?;
    }
    // FSpec FR-322 "Timed-model nodes": the template `clock_place`
    // of each clock path, which S3 wrote so that a `presence_read`
    // names it, read back from its emitted node.
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(
            graph.checked().package_name(),
            bounds,
            storage,
        )?,
    );
    model.clock_places = projected_clock_places(
        source_timed_models
            .iter()
            .flat_map(|timed| timed.place_nodes()),
        clock_place_nodes,
    )?;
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
                filament_checked::model::timed::CheckedUrgency::When { .. } => UrgencyNode::When {
                    metadata,
                    predicate: timed
                        .urgency_predicate_node(at)
                        .map(|key| node_id(ids, key))
                        .ok_or(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
                            "an emitted `urgent when` has a lowered predicate",
                        ))?,
                },
                filament_checked::model::timed::CheckedUrgency::Operation {
                    operation_name,
                    ..
                } => UrgencyNode::Operation {
                    metadata,
                    model: model.model.clone(),
                    operation_name: operation_name.clone(),
                },
            };
            let span = timed.urgency_facts()[at].span();
            declared.push(((span.start as u64, span.end as u64), node));
        }
    }
    declared.sort_by_key(|(region, _)| *region);
    let mut urgencies: Vec<UrgencyNode> = Vec::new();
    for (region, node) in declared {
        let same = urgencies
            .iter_mut()
            .find(|written| match (&**written, &node) {
                (
                    UrgencyNode::When { predicate, .. },
                    UrgencyNode::When {
                        predicate: other, ..
                    },
                ) => predicate == other,
                (
                    UrgencyNode::Operation {
                        model,
                        operation_name,
                        ..
                    },
                    UrgencyNode::Operation {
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
                    UrgencyNode::When { metadata, .. }
                    | UrgencyNode::Operation { metadata, .. } => metadata,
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
                    UrgencyNode::When { metadata, .. }
                    | UrgencyNode::Operation { metadata, .. } => metadata.node_id.clone(),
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
        .and_then(|timed| timed.clause_nodes())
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
            ClockPlaces {
                places: &places,
                unit: &unit,
            },
            &placeholder,
            &mut regions_of,
            Admission { bounds, storage },
        )?;
    }
    if let Some(timed) = timed_models_of(graph, source).next() {
        list_claim_constraints(
            ids,
            &mut model,
            timed.claim_constraints(),
            &unit_node,
            bounds,
            storage,
        )?;
    }
    if !model.clock_places.is_empty() {
        push_scalar_type_indexed(
            nodes,
            source_map,
            existing_node_ids,
            keys,
            ScalarTypeNode {
                id: &integer_type,
                form: "integer",
                region: &generated,
            },
            Admission { bounds, storage },
        )?;
        model.literal_types.integer = Some(integer_type);
    }
    for nominal in &source.nominal_nodes {
        if !existing_node_ids.insert(nominal.key.clone()) {
            continue;
        }
        write_time_nominal(
            ids,
            graph,
            nominal,
            &source_region,
            nodes,
            source_map,
            Admission { bounds, storage },
        )?;
    }
    for node in timed_model::write_nodes(&model).map_err(|error| {
        fsl_package_base::EmitRefusal::TimedModelWriterInvariant(error.invariant())
    })? {
        // The first timed pass already wrote and checked the declared roots.
        // A clock place is S3's node, emitted with the graph.
        let key = admitted_key(keys, &node.node_id, bounds, storage)?;
        if existing_node_ids.contains(&key) {
            continue;
        }
        if node.occurrences.is_empty() {
            return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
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
        existing_node_ids.insert(key);
        nodes.push(node);
    }
    Ok(())
}

/// The refinements written beside the graph's own nodes.
struct EmittedRefinements<'g> {
    refinements: Vec<(&'g CheckedRefinement, &'g RefinementFacts)>,
    ids: HashMap<OccurrenceKey, CheckedNodeId>,
    step_rows: Vec<filament_contract_model::CheckedRefinementStepRowRegion>,
}

/// Writes each refinement node in node-id order with its source-map entries,
/// and orders the step sidecar by owner node id, then ordinal (FR-322).
fn append_refinement_nodes<'g>(
    ids: &StructuralIds,
    scope: PackageLimits<'g>,
    foreign: &mut ForeignNodes,
    rows: RowSink<'_>,
    sources: &mut BTreeSet<CheckedSourceRef>,
    admission: Admission<'_>,
    use_budget: &UseEmissionBudget,
) -> Result<EmittedRefinements<'g>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let PackageLimits { package, limits } = scope;
    let RowSink { nodes, source_map } = rows;
    let graph = package.checker_record();
    let mut emitted_refinements = Vec::new();
    let mut emitted_refinement_ids = HashMap::new();
    let mut step_rows = Vec::new();
    for (refinement, facts) in graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
    {
        if !facts.v2_emittable() {
            return Err(fsl_package_base::EmitRefusal::RefinementNotEmitted);
        }
        let region = graph
            .refinement_declaration_region(refinement, facts)
            .filter(|region| region.start() < region.end())
            .ok_or(fsl_package_base::EmitRefusal::UnlocatedRefinementDeclaration)?;
        let (mut node, entries, rows) =
            refinement_node(ids, graph, refinement, facts, &region, bounds, storage)?;
        let occurrence = facts
            .requirement_occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        if emitted_refinement_ids
            .insert(occurrence.clone(), node.node_id.clone())
            .is_some()
        {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
        write_external_keys(
            ids,
            package,
            limits,
            foreign,
            &mut node.body,
            Admission { bounds, storage },
            use_budget,
        )?;
        step_rows.extend(rows);
        let insertion = nodes.partition_point(|existing| existing.node_id < node.node_id);
        nodes.insert(insertion, node.clone());
        source_map.extend(entries);
        sources.insert(source_artifact(region.source()));
        emitted_refinements.push((refinement, facts));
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
    fn of(
        ids: &StructuralIds,
        graph: &SourceCheckedGraph,
        tuples: &[filament_contract_model::SelectedTupleDeclarationRow],
        emitted_keys: &HashSet<NodeKey>,
    ) -> Self {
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
                            declaring_form: match member.declaring_form {
                                DeclaringForm::ObjectType => ModelForm::ObjectType,
                                DeclaringForm::SystemsInterface => ModelForm::SystemsInterface,
                                DeclaringForm::StateMachine => ModelForm::StateMachine,
                                DeclaringForm::Process => ModelForm::Process,
                            },
                            original_model_identity: member.original_model_identity.clone(),
                            original_operation_identity: member.original_operation_identity.clone(),
                            selected_operation_identity:
                                filament_contract_model::SelectedOperationIdentity::new(
                                    member.declaring.clone(),
                                    member.operation.clone(),
                                ),
                        },
                    )
                })
                .collect();
        let tuple_declarations: Vec<filament_contract_model::SelectedTupleDeclarationRow> = tuples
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
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                row.declaration_node = emitted_node_ids
                    .get(&declaration_key)
                    .cloned()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
fn plan_omissions<'p>(
    ids: &StructuralIds,
    package: &'p CheckedPackage,
    candidates: &Candidates<'_>,
    decodes: &dyn Fn(CheckedNodeTag, &str) -> bool,
) -> Result<OmissionPlan<'p>, EmitRefusal> {
    let graph = package.checker_record();
    // Nodes the emitter writes beside the graph's own: each model root, and
    // each model-owned time unit node a `duration` window is typed by.
    let mut external: HashSet<NodeKey> = graph
        .model_roots()
        .map(|(_, key)| key)
        .chain(
            graph
                .checked()
                .temporal_clauses()
                .iter()
                .zip(graph.temporal_clause_facts())
                .flat_map(|(temporal, facts)| {
                    fsl_semantics::source::duration_window_model_nodes(temporal.clause(), facts)
                        .map(|nominal| nominal.key.clone())
                }),
        )
        .collect();
    let mut selected_models: BTreeSet<&str> = graph
        .model_roots()
        .map(|(selection, _)| selection.identity.as_str())
        .collect();
    let mut selected_dimension_packages: BTreeSet<&str> = graph
        .checked()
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
        &|| value_validity_requirements::record_names(graph),
    )?;
    let causes: HashMap<NodeKey, OmissionCause> = omitted
        .iter()
        .map(|(position, omission)| {
            (
                candidates.order[*position].key.clone(),
                fsl_package_base::internal::omitted_node_fields(omission)
                    .1
                    .clone(),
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
    graph: &SourceCheckedGraph,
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
        .filter_map(|synthesis| synthesis.plan_facts())
        .map(|facts| facts.operation_enum());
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let shape = binding.shape();
        let variants: Vec<filament_exact::VariantId> = shape.variants().cloned().collect();
        if variants.len() != binding.members.len() {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
        for (member, variant) in binding.members.iter().zip(variants) {
            let member_key = member.member();
            let node = emitted
                .get(&member_key)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedSourceUnionRow>, EmitRefusal> {
    use filament_semantic_value::declaration::CompositeShape;

    let mut rows = Vec::new();
    for declaration in emission_composites(graph) {
        let CompositeShape::Union(declared) = declaration.shape() else {
            continue;
        };
        let sealed = declared
            .iter()
            .map(|member| {
                member
                    .member()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
            })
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let members = union_member_rows(
            declared,
            &sealed,
            payloads,
            emitted,
            graph.source_clock_members(&declaration.key()),
            bounds,
            storage,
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            .composite(node_key, bounds, storage)?
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let CompositeShape::Union(declared) = declaration.shape() else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        if declared.len() != selected.cases.len() {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
        let mut settled_key = None;
        let mut cases = Vec::with_capacity(declared.len());
        for (rank, (member, case)) in declared.iter().zip(&selected.cases).enumerate() {
            let sealed = member
                .member()
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            if sealed.identifier() != case.name.as_ref() {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                    original_type: Arc::new(original_type.checked_copy(bounds, storage)?),
                },
            };
            cases.push(CaseRow {
                rank: u64::try_from(rank)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                position: u64::try_from(case.position)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                name: case.name.clone(),
                original_case: filament_exact::OriginalDeclarationKey::construct(
                    selected.selected_document.as_ref().into(),
                    case.original_identity.as_ref().into(),
                    bounds,
                    storage,
                )?,
                member: sealed.clone(),
                payload,
            });
        }
        rows.push(filament_contract_model::SelectedModelUnionRow {
            structural_node: structural_node.clone(),
            selected_document: selected.selected_document.clone(),
            type_handle: declaration.key(),
            settled_key: settled_key.ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<SelectedSourceRecordRow>, EmitRefusal> {
    source_record_rows_over(graph, emitted, emission_composites(graph), bounds, storage)
}

/// [`source_record_rows`] over the record declarations `declarations`. An
/// emitted source record node that no declaration of `declarations` joins to,
/// a declared record whose node is absent from the graph or is a source
/// composite without an owner or declaration, and a binding list or type node
/// that cannot be joined are writer faults; a record node that was not
/// emitted, and a model-owned record, have no row.
fn source_record_rows_over<'d>(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declarations: impl Iterator<Item = &'d filament_semantic_value::declaration::CompositeDeclaration>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        if node.node_tag() != NodeTag::CompositeType {
            // A selected model record uses its model-owned node.
            continue;
        }
        let (Some(Owner::Source(owner)), Some(qualified)) = (node.owner(), node.declaration())
        else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(node_key) else {
            continue;
        };
        let bindings = node
            .record_member_nodes()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let members = record_member_rows(
            declared,
            bindings,
            emitted,
            graph.source_clock_members(&declaration.key()),
            bounds,
            storage,
        )?;
        rows.push((
            node_key.clone(),
            fsl_package_base::internal::source_record_row(
                structural_node.clone(),
                owner_spelling(graph, owner.authority(), owner.identity())
                    .0
                    .into(),
                owner_spelling(graph, owner.authority(), owner.identity())
                    .1
                    .into(),
                qualified
                    .iter()
                    .map(|segment| segment.as_str().into())
                    .collect(),
                declaration.key(),
                members,
            ),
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
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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

/// The object type of `graph`'s scope that `declaration` declares.
fn object_type_declared<'g>(
    graph: &'g SourceCheckedGraph,
    declaration: &filament_checked::key::DeclarationKey,
) -> Result<&'g filament_semantic_value::declaration::ObjectTypeDeclaration, EmitRefusal> {
    let checked = graph.checked();
    let mut declared = graph.scope().types().object_types();
    declared
        .find(|object_type| checked.object_type_key(&object_type.key()) == Some(declaration))
        .ok_or(EmitRefusal::SourceMapInvariant)
}

/// FR-569 "Source-object identity rows": one row for each emitted source
/// object node, joined to its checked declaration, effective body bindings,
/// normalized supertypes and populations.
#[ix_trace_rs::string_edge]
fn source_object_rows(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
        let Some(declaration) = graph.checked().resolve_declaration(&node.key()) else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(&node.key()) else {
            continue;
        };
        let Some(source_identity) = node.declaration().and_then(|name| name.last()) else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let Some(identity_fields) = graph.source_object_identity_fields().get(declaration) else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let object = *object_records
            .get(declaration)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let object_type = object_type_declared(graph, declaration)?;
        let attributes = graph
            .scope()
            .types()
            .attributes(object_type.key())
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
            .iter()
            .collect::<Vec<_>>();
        let source_members = node
            .source_object_member_nodes()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        if source_members.len() != attributes.len() {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            bound.push(name);
            // The body binds the view order; the scope lists an object's own
            // fields before its supertypes', so each binding finds its
            // attribute by name.
            let attribute = attributes
                .iter()
                .find(|attribute| attribute.field().name() == name)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let field = attribute.field();
            if optional != (field.presence() == filament_exact::Presence::Optional) {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            let field_owner = graph
                .checked()
                .object_type_key(&attribute.owner())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let declared = fields_by_owner
                .get(field_owner)
                .and_then(|fields| {
                    fields
                        .iter()
                        .find(|record| record.key.node.rsplit('/').next() == Some(name))
                })
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let rank = owner_chain
                .iter()
                .position(|owner| **owner == declared.owner)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            placed.push((
                (rank, declared.position),
                SelectedSourceObjectMember::data(
                    name,
                    emitted
                        .get(&target)
                        .cloned()
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                    optional,
                ),
                fsl_package_base::internal::source_object_member_facts_row(
                    declared.key.node.as_str().into(),
                    name.into(),
                    field.presence(),
                    Some(Arc::new(field.value_type().checked_copy(bounds, storage)?)),
                ),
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let optional = record.presence == filament_exact::Presence::Optional;
            let collections = collection_layers(&record.multiplicity);
            let rendering = fsl_semantics::check::clock_field_member_type(record);
            let mut member = SelectedSourceObjectMember::clock(name, rendering);
            member.collections = collections;
            member.optional = optional;
            placed.push((
                (rank, record.position),
                member,
                fsl_package_base::internal::source_object_member_facts_row(
                    record.key.node.as_str().into(),
                    name.into(),
                    record.presence,
                    None,
                ),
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
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                emitted
                    .get(&node.key())
                    .cloned()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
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
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                    let declared = graph
                        .source_parameter_node(&node.key(), operation_name, name)
                        .and_then(|key| emitted.get(key));
                    let node = match (declared, parameter.value_type.as_package()) {
                        (Some(node), _) => Some(node),
                        (None, Some(key)) => emitted.get(
                            &fsl_semantics::model::key::object_type_node_key(key, bounds, storage)?,
                        ),
                        (None, None) => None,
                    };
                    Ok(match node {
                        Some(node) => SelectedSourceObjectMember::data(
                            name,
                            node.clone(),
                            parameter.presence == filament_exact::Presence::Optional,
                        ),
                        None => {
                            let collections = collection_layers(&parameter.multiplicity);
                            let element = parameter.value_type.identity(bounds, storage)?;
                            let rendering = match collections.first() {
                                Some(layer) => {
                                    let wrapper =
                                        crate::read::source_model_read::collection_wrapper(
                                            &layer.kind,
                                        )
                                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
            operations.push(
                fsl_package_base::internal::source_object_operation_facts_row(
                    identity.clone(),
                    query,
                ),
            );
            row_operations.push(filament_contract_model::SelectedSourceObjectOperation {
                identity,
                query,
                clock_parameters,
                parameters,
                result: None,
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedSourceOperationRow>, EmitRefusal> {
    let mut rows = Vec::new();
    for operation in declared_source_operations(graph, bounds, storage)? {
        let structural_node = emitted
            .get(&operation.anchor)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let owner = operation
            .owner(graph)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedSourceTupleRow>, EmitRefusal> {
    source_tuple_rows_over(graph, emitted, emission_composites(graph), bounds, storage)
}

/// [`source_tuple_rows`] over the declarations `declarations`. An emitted
/// source tuple node that no declaration of `declarations` joins to, a
/// declared tuple whose node is absent or is a source composite without an
/// owner or declaration, and a position list or type node that cannot be
/// joined are writer faults; a tuple node that was not emitted has no row.
fn source_tuple_rows_over<'d>(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    declarations: impl Iterator<Item = &'d filament_semantic_value::declaration::CompositeDeclaration>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        if node.node_tag() != NodeTag::CompositeType {
            continue;
        }
        let (Some(Owner::Source(owner)), Some(qualified)) = (node.owner(), node.declaration())
        else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let Some(structural_node) = emitted.get(node_key) else {
            continue;
        };
        let nodes = node
            .tuple_position_nodes()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let positions = tuple_position_rows(
            declared,
            nodes,
            emitted,
            graph.source_clock_members(&declaration.key()),
            bounds,
            storage,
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
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedTuplePositionRow>, EmitRefusal> {
    if nodes.len() != declared.len() {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    let mut data = declared.iter().zip(nodes);
    let mut data_position = |ordinal: u64| {
        let (value_type, key) = data
            .next()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        Ok::<_, EmitRefusal>(filament_contract_model::SelectedTuplePositionRow {
            ordinal,
            type_node: Some(
                emitted
                    .get(&key)
                    .cloned()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
            ),
            value_type: Some(Arc::new(value_type.checked_copy(bounds, storage)?)),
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
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
) -> Result<Vec<SelectedModelEnumShapeRow>, EmitRefusal> {
    let semantic = graph.semantic_graph();
    let mut rows = Vec::new();
    for (key, declaration) in semantic.selected_model_enum_declarations() {
        let Some(structural_node) = emitted.get(key) else {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        };
        let variants: Vec<filament_exact::VariantId> =
            declaration.shape.variants().cloned().collect();
        let mut members: Vec<_> = semantic
            .selected_model_enum_members()
            .filter(|(_, member)| &member.declaration_key == key)
            .collect();
        if members.len() != variants.len() {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
                    return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
                }
                Ok(fsl_package_base::internal::model_enum_shape_case_row(
                    member.case.clone(),
                    emitted
                        .get(member_key)
                        .cloned()
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
                    member_key.clone(),
                    member.member_original_identity.clone(),
                    variant.clone(),
                ))
            })
            .collect::<Result<Vec<_>, EmitRefusal>>()?;
        rows.push(fsl_package_base::internal::model_enum_shape_row(
            structural_node.clone(),
            key.clone(),
            declaration.selected_document.clone(),
            declaration.original_identity.clone(),
            declaration.shape.clone(),
            cases,
        ));
    }
    Ok(rows)
}

/// FR-092 "Source collection rows": one row per emitted collection type node,
/// pairing it with the checker's collection type and the emitted element
/// node. A collection whose node is not emitted has no row.
fn source_collection_rows(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            collection_row(structural_node, collection, base, emitted, bounds, storage)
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SelectedSourceCollectionRow, EmitRefusal> {
    let expected: Vec<NodeKey> = match (&collection.value_type, &collection.key) {
        (filament_exact::ValueType::Collection(_), None) => vec![collection.element.clone()],
        (filament_exact::ValueType::Map(_), Some(key)) => {
            vec![key.clone(), collection.element.clone()]
        }
        _ => return Err(fsl_package_base::EmitRefusal::SourceMapInvariant),
    };
    if base_references.as_deref() != Some(expected.as_slice()) {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    let node = |key: &NodeKey| {
        emitted
            .get(key)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
    };
    Ok(fsl_package_base::internal::source_collection_row(
        structural_node.clone(),
        node(&collection.base)?,
        node(&collection.element)?,
        collection.key.as_ref().map(node).transpose()?,
        Arc::new(collection.value_type.checked_copy(bounds, storage)?),
    ))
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<SelectedSourceRecordMemberRow>, EmitRefusal> {
    if bindings.len() != declared.len() {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    let mut data = declared.iter().zip(bindings);
    let data_row = |field: &filament_semantic_value::declaration::FieldDeclaration,
                    name: &str,
                    type_key: NodeKey|
     -> Result<SelectedSourceRecordMemberRow, EmitRefusal> {
        Ok(fsl_package_base::internal::source_record_member_row(
            field.name().into(),
            name.into(),
            field.presence(),
            Some(
                emitted
                    .get(&type_key)
                    .cloned()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
            ),
            Some(Arc::new(field.value_type().checked_copy(bounds, storage)?)),
            None,
            Vec::new(),
        ))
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
            Some(entry) => rows.push(fsl_package_base::internal::source_record_member_row(
                name.as_str().into(),
                name.as_str().into(),
                clock_presence(entry),
                None,
                None,
                Some(entry.member_type.as_str().into()),
                clock_layers(entry),
            )),
            None => {
                let (field, (binding, type_key)) = data
                    .next()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                rows.push(data_row(field, binding, type_key)?);
            }
        }
    }
    if data.next().is_some() {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<filament_contract_model::SelectedUnionMemberRow>, EmitRefusal> {
    if payloads.len() != declared.len() {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    declared
        .iter()
        .zip(sealed)
        .zip(payloads)
        .map(|((declared, sealed), (name, payload))| {
            if name != sealed.identifier() || payload.len() != declared.positions().len() {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            let payload_nodes = payload
                .iter()
                .map(|key| {
                    emitted
                        .get(key)
                        .cloned()
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let mut row = filament_contract_model::SelectedUnionMemberRow::new(
                (*sealed).clone(),
                payload_nodes,
                declared
                    .positions()
                    .iter()
                    .map(|position| position.checked_copy(bounds, storage))
                    .collect::<Result<Vec<_>, _>>()?,
            );
            // FSpec FR-367 "Member entries": a clock payload position has no
            // node; its entry is keyed by its ordinal in the declared payload.
            if let Some(fsl_semantics::check::SourceClockMembers::Union(cases)) = clock {
                let authored = cases
                    .iter()
                    .find(|(case, _)| case.as_str() == name)
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
) -> filament_checked::model::temporal::TemporalProfile {
    use filament_checked::model::temporal::TemporalProfile;
    use filament_contract_model::ClockConfiguration;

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
    profile: filament_checked::model::temporal::TemporalProfile,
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
    profile: filament_checked::model::temporal::TemporalProfile,
    selection: &TemporalClockSelection,
) -> Result<(), EmitRefusal> {
    let (clock, definition, _, _, _) =
        fsl_package_base::internal::temporal_clock_selection_fields(selection);
    if clock_profile(clock) != profile {
        return Err(
            fsl_package_base::EmitRefusal::TemporalClockProfileMismatch {
                source_ref: source_ref.clone(),
                span,
                profile: profile.identity(),
            },
        );
    }
    if *definition != profile_definition(profile) {
        return Err(fsl_package_base::EmitRefusal::InvalidTemporalClockValue {
            source_ref: source_ref.clone(),
            span,
            field: "definition",
        });
    }
    Ok(())
}

/// The text of the clock argument of the body wrapper of the hyper clause whose
/// `hyperproperty` node is `hyper` (FR-488 "Clause names and clock bindings").
pub fn hyper_clock_name<'g>(graph: &'g SourceCheckedGraph, hyper: &NodeKey) -> Option<&'g str> {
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
pub fn hyper_wrapper(graph: &SourceCheckedGraph, hyper: &NodeKey) -> Result<NodeKey, EmitRefusal> {
    let hyper_node = graph
        .semantic_graph()
        .node(hyper.clone())
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    let BodyTerm::Aggregate(aggregate) = hyper_node.body() else {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)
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

/// Write the nominal dimension or unit node `nominal` a timed construct
/// names, which the graph does not hold yet: a source node located at its
/// declaration, a model-owned node with an empty body, no declaration and a
/// `generated` occurrence at `generated` (FR-322 "Model-owned members").
fn write_time_nominal(
    ids: &StructuralIds,
    graph: &SourceCheckedGraph,
    nominal: &fsl_semantics::check::TimeNominalNode,
    generated: &SourceRegion,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    admission: Admission<'_>,
) -> Result<(), EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let id = node_id(ids, &nominal.key);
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
                nominal_term(ids, &nominal.key, payload, &BTreeSet::new(), bounds, storage)?
            }
            _ => {
                return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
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
            .ok_or(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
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
                        .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?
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
    Ok(())
}

fn validate_temporal_clock(
    source_ref: &RawSourceRef,
    span: fsl_foundation::Span,
    clock_name: &str,
    clock: &filament_contract_model::ClockConfiguration,
) -> Result<(), EmitRefusal> {
    if let Some(field) = temporal_clock_invalid_field(clock_name, clock) {
        return Err(fsl_package_base::EmitRefusal::InvalidTemporalClockValue {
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
    graph: &SourceCheckedGraph,
    ids: &StructuralIds,
    emitted_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    producer_node_ids: &HashMap<NodeKey, CheckedNodeId>,
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    admission: Admission<'_>,
) -> Result<Vec<filament_contract_model::ClaimNameRow>, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    // Each claim-bearing declaration: its own occurrence, name and span.
    let mut sites: Vec<(OccurrenceKey, &str, fsl_foundation::Span)> = Vec::new();
    for clause in graph.checked().state_clauses() {
        sites.push((
            OccurrenceKey::new(clause.identity().clone(), clause.claim().clone()),
            clause.name(),
            graph
                .state_clause_declaration_span(clause)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?,
        ));
    }
    for (refinement, facts) in graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
    {
        let occurrence = facts
            .requirement_occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        sites.push((
            occurrence.clone(),
            refinement.name(),
            facts.declaration_span(),
        ));
    }
    for (claim, facts) in graph
        .checked()
        .state_graph_claims()
        .iter()
        .zip(graph.state_graph_claim_facts())
    {
        let occurrence = claim
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), claim.name(), facts.span()));
    }
    for (claim, facts) in graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .zip(graph.probabilistic_facts().claims())
    {
        let occurrence = claim
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), claim.name(), facts.span()));
    }
    for (index, claim) in graph.checked().task_sets().claims().iter().enumerate() {
        // A claim whose task set did not convert has no node.
        let occurrence =
            fsl_semantics::source::schedule_claim_occurrence(claim, bounds, storage)?;
        if let Some(occurrence) = occurrence {
            let span = graph
                .task_set_facts()
                .claim_span(index)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            sites.push((occurrence, claim.name(), span));
        }
    }
    for (relation, facts) in graph
        .checked()
        .step_relations()
        .iter()
        .zip(graph.step_relation_facts())
    {
        if let Some(occurrence) = relation.occurrence() {
            sites.push((occurrence.clone(), relation.name(), facts.span()));
        }
    }
    // FSpec FR-322 "Rows of one declaration": a hyper clause's name is on its
    // `hyperproperty` node; its body wrapper has no name row.
    for (hyper, facts) in graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
    {
        let occurrence = hyper
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), hyper.name(), facts.span()));
    }
    // A finite-trace hyper clause is likewise one `hyperproperty` claim node.
    for hyper in graph.finite_hyper_clauses() {
        let occurrence = hyper
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        sites.push((occurrence.clone(), hyper.name(), hyper.span()));
    }
    // The other occurrences one declaration introduces (a step relation's
    // `declaration` occurrence, a derived conjunction's `claim` occurrence
    // per contributing clause) are recorded at that declaration's own
    // location, so each carries its name and region.
    let mut located: BTreeMap<Location, Vec<(&str, fsl_foundation::Span)>> = BTreeMap::new();
    for (occurrence, name, span) in &sites {
        if let Some(location) = graph
            .checked()
            .occurrences()
            .resolve(&occurrence.node().clone(), occurrence.origin())
        {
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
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
                    (region.source == source_artifact(graph.source())
                        || graph
                            .mapped_original_source()
                            .is_some_and(|original| region.source == source_artifact(original)))
                        .then(|| graph.mapped_body_region(span))
                        .flatten()
                        .map_or_else(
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
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
            role: checked_occurrence_role(occurrence.node(), occurrence.origin())?,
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
                CheckedOccurrenceRole::Declaration | CheckedOccurrenceRole::Claim => {
                    occurrence.role.as_wire()
                }
                _ => continue,
            };
            if named.contains(&(node.node_id.clone(), occurrence.clone())) {
                continue;
            }
            let role = Role::construct(role.into(), bounds, storage)?;
            let origin = Origin::construct(role, occurrence.ordinal, bounds, storage)?;
            let Some(location) = graph
                .checked()
                .occurrences()
                .resolve(&(*key).clone(), &origin)
            else {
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
            .ok_or(fsl_package_base::EmitRefusal::UnresolvedNodeReference)?;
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

/// A name row's `declaration_region` (FSpec FR-322 "Clause declaration
/// regions"): the whole declaration's span, under the source of the
/// occurrence's own `source_map` region.
fn declaration_region(
    graph: &SourceCheckedGraph,
    source_map: &[CheckedSourceMapEntry],
    declaration: &CheckedNodeId,
    occurrence: &CheckedOccurrence,
    span: fsl_foundation::Span,
) -> Result<CheckedSourceRegion, EmitRefusal> {
    let source = source_map
        .iter()
        .find(|entry| {
            entry.node_id == *declaration
                && entry.role == occurrence.role
                && entry.ordinal == occurrence.ordinal
        })
        .and_then(|entry| entry.regions.first())
        .cloned()
        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
    // An embedded body's span resolves under the original document only when
    // the occurrence is owned by the primary body.
    if source.source == source_artifact(graph.source())
        || graph
            .mapped_original_source()
            .is_some_and(|original| source.source == source_artifact(original))
    {
        if let Some(mapped) = graph.mapped_body_region(span) {
            return Ok(CheckedSourceRegion {
                source: source_artifact(mapped.source()),
                start: mapped.start(),
                end: mapped.end(),
            });
        }
    }
    Ok(CheckedSourceRegion {
        source: source.source,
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

/// Where `check` recorded the occurrence `origin` of `node`.
fn recorded_location<'g>(
    graph: &'g SourceCheckedGraph,
    node: &NodeKey,
    origin: &filament_exact::Origin,
) -> Result<&'g Location, EmitRefusal> {
    let occurrences = graph.checked().occurrences();
    occurrences
        .resolve(node, origin)
        .ok_or(EmitRefusal::SourceMapInvariant)
}

#[implements("FR-640-AC-15", "FR-621-AC-31")]
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum MissingClockKind {
    CompensationTemplate,
    Await,
    Other,
}

type TemporalSelectionKey = (
    fsl_foundation::source::provenance::RawSourceRef,
    usize,
    usize,
    Option<Box<str>>,
);

#[implements("FR-621-AC-31")]
fn selected_clock_selections(
    selections: &[TemporalClockSelection],
) -> Result<BTreeMap<TemporalSelectionKey, &TemporalClockSelection>, EmitRefusal> {
    let mut selected = BTreeMap::new();
    for selection in selections {
        let (_, _, source, declaration_span, trace) =
            fsl_package_base::internal::temporal_clock_selection_fields(selection);
        let key = (
            source.clone(),
            declaration_span.start,
            declaration_span.end,
            trace.map(Box::<str>::from),
        );
        if selected.insert(key, selection).is_some() {
            return Err(
                fsl_package_base::EmitRefusal::DuplicateTemporalClockSelection {
                    source_ref: source.clone(),
                    span: declaration_span,
                },
            );
        }
    }
    Ok(selected)
}

fn temporal_aux_indexes<'a>(
    nodes: &'a [CheckedSemanticNodeV2],
    emitted_node_ids: &'a HashMap<NodeKey, CheckedNodeId>,
) -> (
    HashMap<Vec<&'a str>, &'a CheckedNodeId>,
    BTreeMap<&'a CheckedNodeId, &'a NodeKey>,
) {
    let compensation_nodes = nodes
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
    let key_of_id = emitted_node_ids.iter().map(|(key, id)| (id, key)).collect();
    (compensation_nodes, key_of_id)
}

fn temporal_binding_rows(
    graph: &SourceCheckedGraph,
    node_ids: NodeIdMaps<'_>,
    nodes: &[CheckedSemanticNodeV2],
    source_map: &[CheckedSourceMapEntry],
    selections: &[TemporalClockSelection],
    capture: Option<&mut AnalysisGraphCapture>,
    admission: Admission<'_>,
) -> Result<WrittenTemporalRows, EmitRefusal> {
    let Admission { bounds, storage } = admission;
    let NodeIdMaps {
        emitted: emitted_node_ids,
        producer: producer_node_ids,
    } = node_ids;
    use filament_checked::model::temporal::TemporalProfile;

    let mut selected = selected_clock_selections(selections)?;

    let mut rows = Vec::new();
    let mut keyed = TemporalBindingRows::default();
    let mut keyed_names = Vec::new();
    let mut refs = Vec::new();
    let mut missing = Vec::new();
    let checked = graph.checked();
    for (position, temporal) in checked.temporal_clauses().iter().enumerate() {
        let clause = temporal.clause();
        let facts = &graph.temporal_clause_facts()[position];
        let profile = clause.profile();
        let declaration_key = temporal.identity().clone();
        let declaration = producer_node_ids
            .get(&declaration_key)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
            .1
            .push((
                declaration_key.clone(),
                temporal.claim().ordinal(),
                declaration.clone(),
            ));
        refs.push(fsl_package_base::internal::temporal_clause_ref(
            declaration.clone(),
            temporal.claim().ordinal(),
            position,
        ));
        keyed_names.push((
            declaration_key,
            filament_contract_model::TemporalClauseName {
                declaration_region: declaration_region(
                    graph,
                    source_map,
                    &declaration,
                    &claim_occurrence(temporal.claim().ordinal()),
                    facts.span(),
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
        let location = recorded_location(graph, temporal.identity(), temporal.claim())?;
        let region = graph
            .region(location)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let source = region.source().clone();
        let span = facts.span();
        let key = (source.clone(), span.start, span.end, None);
        let Some(selection) = selected.remove(&key) else {
            missing.push((
                MissingClockKind::Other,
                source,
                span,
                format!("bounded temporal rule `{}`", clause.name()),
                temporal.identity().clone(),
            ));
            continue;
        };
        check_selected_definition(&source, span, profile, selection)?;
        let clock = fsl_package_base::internal::temporal_clock_selection_fields(selection).0;
        validate_temporal_clock(&source, span, clause.clock(), clock)?;
        // FSpec FR-370 "Window aggregate atom": a `duration` window's bounds
        // are quantities of the clause's clock unit, the `scalar_type`/`unit`
        // node named by the selected `timestamp_unit` (FR-337 "Aggregate
        // formula emission").
        if let filament_contract_model::ClockConfiguration::TimestampedEvent { timestamp_unit } =
            clock
        {
            let mut off_clock = false;
            for unit in fsl_semantics::source::duration_window_units(clause) {
                if !fsl_semantics::check::is_clock_unit_node(
                    unit,
                    timestamp_unit,
                    bounds,
                    storage,
                )? {
                    off_clock = true;
                    break;
                }
            }
            if off_clock {
                return Err(fsl_package_base::EmitRefusal::InvalidTemporalClockValue {
                    source_ref: source.clone(),
                    span,
                    field: "timestamp_unit",
                });
            }
        }
        let declaration_key = temporal.identity().clone();
        let declaration = producer_node_ids
            .get(&declaration_key)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let row = filament_contract_model::TemporalBinding {
            declaration,
            occurrence: temporal.claim().ordinal(),
            clock_name: clause.clock().into(),
            clock: clock.clone(),
            source_unit: Some(source_artifact(&source)),
            trace: None,
        };
        fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
            .0
            .push((declaration_key, row.clone()));
        rows.push(row);
    }

    for (hyper, facts) in checked
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
    {
        let occurrence = hyper
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
        let location = recorded_location(graph, occurrence.node(), occurrence.origin())?;
        let region = graph
            .region(location)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let source = region.source().clone();
        let span = facts.span();
        let clock_name = hyper_clock_name(graph, occurrence.node())
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        // FSpec FR-322 "Hyper clause rows": the rows are keyed on the
        // `hyperproperty` node at its `claim` occurrence, one per quantifier
        // in quantifier order, never on the body wrapper. Each trace selects
        // its own clock configuration (FR-640).
        let declaration = producer_node_ids
            .get(occurrence.node())
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        for quantifier in hyper.quantifiers() {
            let key = (
                source.clone(),
                span.start,
                span.end,
                Some(Box::<str>::from(quantifier.variable())),
            );
            let Some(selection) = selected.remove(&key) else {
                missing.push((
                    MissingClockKind::Other,
                    source.clone(),
                    span,
                    format!(
                        "bounded temporal rule `{}` trace `{}`",
                        hyper.name(),
                        quantifier.variable()
                    ),
                    occurrence.node().clone(),
                ));
                continue;
            };
            check_selected_definition(&source, span, profile, selection)?;
            let clock = fsl_package_base::internal::temporal_clock_selection_fields(selection).0;
            validate_temporal_clock(&source, span, clock_name, clock)?;
            let row = filament_contract_model::TemporalBinding {
                declaration: declaration.clone(),
                occurrence: occurrence.origin().ordinal(),
                clock_name: clock_name.into(),
                clock: clock.clone(),
                source_unit: None,
                trace: Some(quantifier.variable().into()),
            };
            fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
                .0
                .push((occurrence.node().clone(), row.clone()));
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
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
            .clone();
        let occurrence = hyper
            .occurrence()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let location = recorded_location(graph, occurrence.node(), occurrence.origin())?;
        let region = graph
            .region(location)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
        let clock = fsl_package_base::internal::temporal_clock_selection_fields(selection).0;
        let clock_name = hyper.domain_clock();
        validate_temporal_clock(&source, span, clock_name, clock)?;
        let declaration = producer_node_ids
            .get(&identity)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        let claim_ordinal = occurrence.origin().ordinal();
        fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
            .1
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
            fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
                .0
                .push((identity.clone(), row.clone()));
            rows.push(row);
        }
    }

    // FSpec FR-464: an `await` control reads a clock, so it gets one binding
    // row at its own declaration locus, alongside temporal clauses and
    // compensation templates.
    for (protocol, protocol_facts) in checked.protocols().iter().zip(graph.protocol_facts()) {
        let source = graph.source().clone();
        let Some(keys) = checked.protocol_node_keys(protocol.name()) else {
            continue;
        };
        for (await_index, awaited) in protocol.awaits().iter().enumerate() {
            let Some(profile) = awaited.profile() else {
                continue;
            };
            if profile == TemporalProfile::InfiniteTrace {
                continue;
            }
            let span = protocol_facts
                .await_span(await_index)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let key = (source.clone(), span.start, span.end, None);
            let Some(selection) = selected.remove(&key) else {
                if profile != TemporalProfile::Timed {
                    let name = format!("await {}::{}", protocol.name(), awaited.name());
                    let node = keys
                        .nodes()
                        .get(&awaited.node())
                        .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
            let clock = fsl_package_base::internal::temporal_clock_selection_fields(selection).0;
            validate_temporal_clock(&source, span, awaited.clock(), clock)?;
            // A `timed` protocol clock is checked and takes no row.
            if profile == TemporalProfile::Timed {
                continue;
            }
            let node_key = keys
                .nodes()
                .get(&awaited.node())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let declaration = producer_node_ids
                .get(node_key)
                .cloned()
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let node = nodes
                .iter()
                .find(|node| node.node_id == declaration)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            for ordinal in node
                .occurrences
                .iter()
                .filter(|occurrence| occurrence.role == CheckedOccurrenceRole::Declaration)
                .map(|occurrence| occurrence.ordinal)
            {
                let row = filament_contract_model::TemporalBinding {
                    declaration: declaration.clone(),
                    occurrence: ordinal,
                    clock_name: awaited.clock().into(),
                    clock: clock.clone(),
                    source_unit: None,
                    trace: None,
                };
                fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
                    .0
                    .push((node_key.clone(), row.clone()));
                rows.push(row);
            }
        }
    }

    // FSpec FR-322-AC-305: a `compensate` node reads a clock too, so it is
    // keyed by its own node identity, named by the template's clock text,
    // and shares the one array with the clause rows. Its profile is the one
    // its `using` alias selects; a `timed` template's selection is checked and
    // takes no row, and an infinite-trace template reads no clock.
    let (compensation_nodes, key_of_id) = temporal_aux_indexes(nodes, emitted_node_ids);
    for (protocol, protocol_facts) in checked.protocols().iter().zip(graph.protocol_facts()) {
        let source = graph.source().clone();
        for (template_index, template) in protocol.obligations().compensations().iter().enumerate()
        {
            let Some(profile) = template.temporal_profile() else {
                continue;
            };
            if profile == TemporalProfile::InfiniteTrace {
                continue;
            }
            let path = [protocol.name(), "compensate", template.name()];
            let Some(declaration) = compensation_nodes.get(path.as_slice()).copied().cloned()
            else {
                continue;
            };
            let span = protocol_facts
                .compensation_span(template_index)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let key = (source.clone(), span.start, span.end, None);
            let Some(selection) = selected.remove(&key) else {
                if profile != TemporalProfile::Timed {
                    missing.push((
                        MissingClockKind::CompensationTemplate,
                        source.clone(),
                        span,
                        format!(
                            "compensate template `{}::{}`",
                            protocol.name(),
                            template.name()
                        ),
                        (*key_of_id
                            .get(&declaration)
                            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?)
                        .clone(),
                    ));
                }
                continue;
            };
            check_selected_definition(&source, span, profile, selection)?;
            let clock = fsl_package_base::internal::temporal_clock_selection_fields(selection).0;
            validate_temporal_clock(&source, span, template.clock(), clock)?;
            // A `timed` protocol clock is checked and takes no row.
            if profile == TemporalProfile::Timed {
                continue;
            }
            let node_key = key_of_id
                .get(&declaration)
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                        clock_name: template.clock().into(),
                        clock: clock.clone(),
                        source_unit: None,
                        trace: None,
                    };
                    fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
                        .0
                        .push(((*node_key).clone(), row.clone()));
                    rows.push(row);
                }
            }
        }
    }

    if let Some(((source_ref, start, end, _trace), _)) = selected.into_iter().next() {
        return Err(
            fsl_package_base::EmitRefusal::SurplusTemporalClockSelection {
                source_ref,
                span: fsl_foundation::Span { start, end },
            },
        );
    }
    missing.sort_by_key(|(kind, _, _, _, _)| *kind);
    let first = missing
        .first()
        .map(|(_, source_ref, span, declaration, _)| {
            fsl_package_base::EmitRefusal::MissingTemporalClockSelection {
                declaration: declaration.clone(),
                source_ref: source_ref.clone(),
                span: *span,
            }
        });
    if let Some(capture) = capture {
        for (_, source_ref, span, declaration, node) in missing {
            capture.unavailable.entry(node).or_insert(
                fsl_package_base::EmitRefusal::MissingTemporalClockSelection {
                    declaration,
                    source_ref,
                    span,
                },
            );
        }
        capture.refusal = first;
    } else if let Some(first) = first {
        return Err(first);
    }
    fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
        .0
        .sort_by(|(left_key, left), (right_key, right)| {
            (left_key, left.occurrence).cmp(&(right_key, right.occurrence))
        });
    rows.clear();
    rows.extend(
        fsl_package_base::internal::temporal_binding_rows_parts_mut(&mut keyed)
            .0
            .iter()
            .map(|(_, row)| row.clone()),
    );
    refs.sort_by(|left, right| {
        fsl_package_base::internal::temporal_clause_ref_fields(left).cmp(
            &fsl_package_base::internal::temporal_clause_ref_fields(right),
        )
    });
    // A hybrid claim is a temporal clause node too (FR-447), and its
    // declared name belongs to its claim occurrence like any clause's.
    for site in graph.hybrid_claim_sites() {
        let declaration = producer_node_ids
            .get(&site.identity)
            .cloned()
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        keyed_names.push((
            site.identity.clone(),
            filament_contract_model::TemporalClauseName {
                declaration_region: declaration_region(
                    graph,
                    source_map,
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
            let bytes = filament_canonical::to_vec(
                &*node,
                fsl_package_base::internal::canonical_limits(limits),
            )?;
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
                let slot = u64::try_from(slot)
                    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                let slot = slots
                    .get(&entry)
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
                *segment = Segment::Operand(*slot);
            }
            if old != new
                && changes
                    .insert(old, new.clone())
                    .is_some_and(|previous| previous != new)
            {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
    crate::wire_id::canonical_operand_entries(
        bytes,
        fsl_package_base::internal::emit_limit_values(&limits).0,
    )
    .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)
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
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
                        .saturating_add(1 + id.path.len());
                }
                let old = id.clone();
                for segment in &mut id.path {
                    if let Segment::Operand(slot) = segment {
                        #[cfg(feature = "test-support")]
                        {
                            diagnostics.operand_row_lookups =
                                diagnostics.operand_row_lookups.saturating_add(1);
                            diagnostics.linear_steps =
                                diagnostics.linear_steps.saturating_add(1);
                        }
                        let entry = usize::try_from(*slot)
                            .ok()
                            .and_then(|slot| row.get(slot))
                            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
                diagnostics.linear_steps = diagnostics
                    .linear_steps
                    .saturating_add(one_pass_slot_work);
                diagnostics.repeated_scan_steps = diagnostics
                    .repeated_scan_steps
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
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
                        .saturating_add(1 + id.path.len());
                }
                let mut replacement = id.clone();
                for segment in &mut replacement.path {
                    if let Segment::Operand(slot) = segment {
                        #[cfg(feature = "test-support")]
                        {
                            diagnostics.operand_row_lookups =
                                diagnostics.operand_row_lookups.saturating_add(1);
                            diagnostics.linear_steps =
                                diagnostics.linear_steps.saturating_add(1);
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
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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

/// What is retained of `graph`, whose nodes hold operand-slot segments:
/// the form [`write_operand_slots`] leaves and the bytes are encoded from.
pub(crate) fn retained_nodes(graph: &CheckedSemanticGraphV2) -> RetainedNodes {
    retained_nodes_for_nodes(&graph.nodes)
}

pub(crate) fn retained_nodes_for_nodes(nodes: &[CheckedSemanticNodeV2]) -> RetainedNodes {
    let function_modes: Vec<_> = nodes
        .iter()
        .filter(|node| CheckedNodeTag::from_wire(&node.node_tag) == Some(CheckedNodeTag::Function))
        .map(|node| {
            (
                node.node_id.clone(),
                node.check_mode.map(|mode| mode.as_str()),
            )
        })
        .collect();
    fsl_package_base::internal::retained_nodes(nodes.len(), function_modes)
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
    graphs: BTreeMap<fsl_semantics::library::LibraryName, crate::wire_id::WireGraph>,
    graph_source_bytes: u64,
    graph_cache_limit: u64,
}

/// Read a dependency's emitted graph under the use owner's bounds and storage.
fn read_foreign_graph(
    bytes: &[u8],
    use_budget: &UseEmissionBudget,
) -> Result<crate::wire_id::WireGraph, EmitRefusal> {
    use crate::wire_id::BoundedWireGraphError;
    use filament_contract_model::CheckedTraversalBudget;
    crate::wire_id::WireGraph::read_package_bytes_bounded(
        bytes,
        use_budget.bounds(),
        use_budget.storage(),
    )
    .map_err(|error| match error {
        BoundedWireGraphError::Stop(stop) => stop.into(),
        BoundedWireGraphError::Graph(_) => EmitRefusal::SourceMapInvariant,
    })
}

impl ForeignNodes {
    /// Retain a parsed graph only while the aggregate encoded graph size
    /// stays within this emission's cache budget.
    fn retain_graph(
        &mut self,
        identity: fsl_semantics::library::LibraryName,
        graph: crate::wire_id::WireGraph,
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
    fn of(
        package: &CheckedPackage,
        limits: EmitLimits,
        use_budget: &UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        let mut foreign = Self {
            graph_cache_limit: fsl_package_base::internal::emit_limit_values(&limits)
                .0
                .min(MAX_FOREIGN_WIRE_GRAPH_CACHE_BYTES),
            ..Self::default()
        };
        if package.checker_record().compositions().is_empty() {
            return Ok(foreign);
        }
        for identity in package.dependencies().keys() {
            // Every direct dependency has a selection and emitted snapshot
            // before link_with constructs the importing package.
            let emission = emit(package, &EmitRequest::new(limits).linked(identity))
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)??;
            // Read the dependency's wire order from its own bytes, held by the
            // link-time emission to `fsl_package_base::internal::emit_limit_values(&limits).0`.
            // Retain only the positions needed by composition operands.
            let graph = read_foreign_graph(emission.package().bytes(), use_budget)?;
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
        use_budget: &UseEmissionBudget,
    ) -> Result<CheckedNodeId, EmitRefusal> {
        if !self.graphs.contains_key(identity) {
            if !package.dependencies().contains_key(identity) {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            let emission = emit(package, &EmitRequest::new(limits).linked(identity))
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)??;
            let graph_bytes = emission.package().bytes();
            let graph_source_bytes = u64::try_from(graph_bytes.len())
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let graph = read_foreign_graph(graph_bytes, use_budget)?;
            let wire_id = graph
                .wire_id(key)
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            self.retain_graph(identity.clone(), graph, graph_source_bytes);
            return Ok(wire_id);
        }
        self.graphs
            .get(identity)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
            .wire_id(key)
            .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)
    }
}

#[implements("FR-356-AC-14")]
fn add_key_operands(
    key: &NodeKey,
    package: &str,
    operands: &mut BTreeMap<NodeKey, Box<str>>,
    bounds: &Bounds,
) -> Result<(), Stop> {
    // A preseeded operand can still have unseen descendants. Track expansion
    // separately from the output map, and retain path order on the heap.
    // Each nested operand is a shared handle to the key's own stored child,
    // so the walk retains no copy of a descendant's path.
    use filament_exact::{RankedNode, RankedSegment};
    let mut expanded = HashSet::new();
    let mut pending = vec![key.segments()];
    while let Some(segments) = pending.last_mut() {
        bounds.poll()?;
        let Some(segment) = segments.next() else {
            pending.pop();
            continue;
        };
        if let RankedSegment::Child(operand) = segment {
            operands
                .entry(operand.clone())
                .or_insert_with(|| package.into());
            if expanded.insert(operand.clone()) {
                pending.push(operand.segments());
            }
        }
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-137")]
fn add_target_body_operands(
    package: &CheckedPackage,
    key: &NodeKey,
    preferred_package: &str,
    operands: &mut BTreeMap<NodeKey, Box<str>>,
    bounds: &Bounds,
) -> Result<(), EmitRefusal> {
    add_key_operands(key, preferred_package, operands, bounds)?;
    if let Some((_, node)) = find_component_operand(package, preferred_package, key, bounds)? {
        let BodyNames {
            dependencies,
            annotations,
            ..
        } = BodyNames::of(node.body())?;
        for dependency in dependencies.into_iter().chain(annotations) {
            bounds.poll()?;
            add_key_operands(&dependency, preferred_package, operands, bounds)?;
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
    bounds: &Bounds,
) -> Result<(), EmitRefusal> {
    if let (Some(preferred_package), Some(key)) = (
        packages.get(clause.component()).copied(),
        clause.clause().admitted(),
    ) {
        add_target_body_operands(package, key, preferred_package, operands, bounds)?;
    }
    Ok(())
}

#[implements("FSpec-FR-322-AC-137")]
fn component_operand_requirements(
    package: &CheckedPackage,
    graph: &SourceCheckedGraph,
    bounds: &Bounds,
) -> Result<BTreeMap<NodeKey, Box<str>>, EmitRefusal> {
    let mut operands = BTreeMap::new();
    for composition in graph.compositions() {
        bounds.poll()?;
        let term = composition.term();
        let mut packages = HashMap::new();
        for component in term.components() {
            bounds.poll()?;
            packages.insert(component.name(), component.package());
        }
        for component in term.components() {
            bounds.poll()?;
            if let Some(key) = component.subject().admitted() {
                add_target_body_operands(
                    package,
                    key,
                    component.package(),
                    &mut operands,
                    bounds,
                )?;
            }
        }
        for clause in term.guarantees() {
            bounds.poll()?;
            add_clause_operands(package, clause, &packages, &mut operands, bounds)?;
        }
        for premise in term.relies().iter().chain(term.liveness_dependencies()) {
            bounds.poll()?;
            add_clause_operands(
                package,
                premise.guarantee(),
                &packages,
                &mut operands,
                bounds,
            )?;
            add_clause_operands(package, premise.on(), &packages, &mut operands, bounds)?;
        }
    }
    Ok(operands)
}

#[implements("FR-099-AC-7")]
fn find_in_dependency_closure<'g>(
    package: &'g CheckedPackage,
    key: &NodeKey,
    bounds: &Bounds,
) -> Result<Option<(&'g SourceCheckedGraph, &'g SemanticNode)>, Stop> {
    // Depth-first pre-order over an explicit stack of the dependency
    // iterators: each dependency's own graph is tried before its closure and
    // before the next sibling, so the first match is the one the recursive
    // walk returned. A package already searched without a match has no match
    // on a second visit, so a revisit is skipped.
    let mut seen: HashSet<*const CheckedPackage> = HashSet::new();
    let mut stack = vec![package.dependencies().values()];
    while let Some(dependencies) = stack.last_mut() {
        bounds.poll()?;
        let Some(dependency) = dependencies.next() else {
            stack.pop();
            continue;
        };
        let graph = dependency.checker_record();
        if let Some(node) = graph.semantic_graph().node(key.clone()) {
            return Ok(Some((graph, node)));
        }
        if seen.insert(std::ptr::from_ref(&**dependency)) {
            stack.push(dependency.dependencies().values());
        }
    }
    Ok(None)
}

fn find_component_operand<'g>(
    package: &'g CheckedPackage,
    preferred_package: &str,
    key: &NodeKey,
    bounds: &Bounds,
) -> Result<Option<(&'g SourceCheckedGraph, &'g SemanticNode)>, Stop> {
    for (identity, dependency) in package.dependencies() {
        bounds.poll()?;
        if identity.as_str() != preferred_package {
            continue;
        }
        if let Some(found) = find_in_dependency_closure(dependency, key, bounds)? {
            return Ok(Some(found));
        }
        break;
    }
    find_in_dependency_closure(package, key, bounds)
}

/// Re-key a dependency operand when the composition writer has to intern it
/// into the importing graph. Preserve the producer's path and ordinal so the
/// strict reader can recompute the identity from the copied node's content.
#[implements("FSpec-FR-322-AC-137")]
fn component_operand_local_key(
    package: &str,
    source_key: &NodeKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, EmitRefusal> {
    // A nested segment is a shared handle to the source key's own child.
    use filament_exact::{RankedNode, RankedSegment};
    let mut path = Vec::new();
    for segment in source_key.segments() {
        bounds.poll()?;
        path.push(match segment {
            RankedSegment::Leaf { text, .. } => PathSegment::Text(text.to_owned()),
            RankedSegment::Child(nested) => PathSegment::Node(nested.clone()),
        });
    }
    Ok(fsl_semantics::check::structural_node_key(
        package,
        path,
        source_key.ordinal(),
        bounds,
        storage,
    )?)
}

#[implements("FSpec-FR-322-AC-137")]
fn interned_component_operands<'g>(
    package: &'g CheckedPackage,
    graph: &'g SourceCheckedGraph,
    abstraction: Option<&'g AbstractionNodes>,
    foreign: &ForeignNodes,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<InternedNode<'g>>, EmitRefusal> {
    let mut local: HashSet<NodeKey> = graph
        .semantic_graph()
        .nodes()
        .map(SemanticNode::key)
        .chain(graph.model_roots().map(|(_, key)| key))
        .chain(
            graph
                .checked()
                .temporal_clauses()
                .iter()
                .zip(graph.temporal_clause_facts())
                .flat_map(|(temporal, facts)| {
                    fsl_semantics::source::duration_window_model_nodes(temporal.clause(), facts)
                        .map(|nominal| nominal.key.clone())
                }),
        )
        .chain(abstraction.iter().flat_map(|nodes| {
            std::iter::once(nodes.relation())
                .chain(nodes.support())
                .map(SemanticNode::key)
        }))
        .collect();
    for composition in graph.compositions() {
        local.insert(composition.semantic_node(bounds, storage)?.0.key());
    }
    let mut pending = component_operand_requirements(package, graph, bounds)?;
    let mut interned = BTreeMap::new();
    while let Some((key, preferred_package)) = pending.pop_first() {
        if local.contains(&key) || foreign.holds(&key) {
            continue;
        }
        let Some((source_graph, node)) =
            find_component_operand(package, &preferred_package, &key, bounds)?
        else {
            continue;
        };
        local.insert(key.clone());
        add_key_operands(&key, &preferred_package, &mut pending, bounds)?;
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
            let mut occurrences = recorded_occurrences(source_graph, bounds, storage)?
                .remove(&key)
                .unwrap_or_default();
            if occurrences.is_empty() {
                return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
            }
            Ok(InternedNode {
                node,
                graph: source_graph,
                key: component_operand_local_key(graph.checked().package_name(), &key, bounds, storage)?,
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
        let graph = package.checker_record();
        external.extend(graph.model_roots().map(|(_, key)| key));
        selected.extend(
            graph
                .model_roots()
                .map(|(selection, _)| selection.identity.as_str()),
        );
        dimensions.extend(
            graph
                .checked()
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
    ids: &mut crate::wire_id::StructuralKeys,
    node: &CheckedSemanticNodeV2,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            ids.key(&component.subject, bounds, storage)
                .map_err(|error| {
                    wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant)
                })?,
            component.package.clone(),
        );
    }
    let mut add_clause =
        |clause: &filament_contract_model::CheckedComponentClause| -> Result<(), EmitRefusal> {
            let package = packages_by_component
                .get(clause.component.as_ref())
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            targets.insert(
                ids.key(&clause.clause, bounds, storage)
                    .map_err(|error| {
                        wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant)
                    })?,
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
/// [`StructuralKeys`]: crate::wire_id::StructuralKeys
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
    bounds: &Bounds,
    storage: &StorageBudget,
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
    let invariant = |error| {
        wire_id_refusal(error, fsl_package_base::EmitRefusal::SourceMapInvariant)
    };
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
                None => keys.key(&node.node_id, bounds, storage).map_err(invariant),
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    let index: HashMap<&NodeKey, u64> = graph_keys
        .iter()
        .enumerate()
        .map(|(at, key)| (key, at as u64))
        .collect();
    let wire_of = |keys: &mut crate::wire_id::StructuralKeys,
                   holder: &CheckedNodeId,
                   id: &CheckedNodeId,
                   preferred_package: Option<&str>,
                   allow_dependency_positions: bool|
     -> Result<CheckedNodeId, EmitRefusal> {
        // An interned node reference has become a node of this graph, so its
        // package and path must both use the local identity. Rewriting only
        // its operand segments would leave a dependency package paired with
        // local graph indices, which IR correctly refuses.
        let source_identity = keys.key(id, bounds, storage).map_err(invariant)?;
        let local_id = interned_aliases
            .get(&source_identity)
            .map(|alias| node_id(ids, alias))
            .unwrap_or_else(|| id.clone());
        let path = local_id
            .path
            .iter()
            .map(|segment| match segment {
                Segment::Node(operand) => {
                    let source_key = keys.key(operand, bounds, storage).map_err(invariant)?;
                    let key = interned_aliases.get(&source_key).unwrap_or(&source_key);
                    index
                        .get(key)
                        .map(|at| Segment::Index(*at))
                        .or_else(|| {
                            allow_dependency_positions
                                .then(|| foreign.position(&source_key, preferred_package))
                                .flatten()
                        })
                        .ok_or_else(|| fsl_package_base::EmitRefusal::OperandNotInGraph {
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
        let target_packages = component_target_packages(&mut keys, node, bounds, storage)?;
        if repeated_reference {
            #[cfg(any(test, feature = "test-support"))]
            {
                let mut seen: HashSet<NodeKey> = HashSet::new();
                let mut changes: Vec<(CheckedNodeId, CheckedNodeId)> = Vec::new();
                for id in reachable_ids(node) {
                    #[cfg(feature = "test-support")]
                    {
                        diagnostics.linear_steps = diagnostics
                            .linear_steps
                            .saturating_add(1 + id.path.len());
                    }
                    if is_preindexed_foreign(id, &holder) {
                        continue;
                    }
                    let id_key = keys.key(id, bounds, storage).map_err(invariant)?;
                    if holds_segment(id, is_operand) || interned_aliases.contains_key(&id_key) {
                        #[cfg(feature = "test-support")]
                        for operand in id.path.iter().filter_map(|segment| match segment {
                            Segment::Node(operand) => Some(operand),
                            _ => None,
                        }) {
                            diagnostics.structural_key_lookups =
                                diagnostics.structural_key_lookups.saturating_add(2);
                            diagnostics.linear_steps = diagnostics
                                .linear_steps
                                .saturating_add(2 + 2 * operand.path.len());
                        }
                        let new = wire_of(
                            &mut keys,
                            &holder,
                            id,
                            target_packages.get(&id_key).map(|package| package.as_ref()),
                            has_foreign_positions && key != &id_key,
                        )?;
                        if seen.insert(keys.key(id, bounds, storage).map_err(invariant)?) {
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
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
                        .saturating_add(one_pass_slot_work);
                    diagnostics.repeated_scan_steps = diagnostics
                        .repeated_scan_steps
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
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
                        .saturating_add(1 + id.path.len());
                }
                if is_preindexed_foreign(id, &holder) {
                    return None;
                }
                let id_key = match keys.key(id, bounds, storage) {
                    Ok(key) => key,
                    Err(error) => {
                        refusal = Some(wire_id_refusal(
                            error,
                            fsl_package_base::EmitRefusal::SourceMapInvariant,
                        ));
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
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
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
                diagnostics.linear_steps = diagnostics
                    .linear_steps
                    .saturating_add(1 + id.path.len());
            }
            if holds_segment(id, is_operand) {
                #[cfg(feature = "test-support")]
                {
                    diagnostics.structural_key_lookups =
                        diagnostics.structural_key_lookups.saturating_add(2);
                    diagnostics.linear_steps = diagnostics
                        .linear_steps
                        .saturating_add(2 + 2 * id.path.len());
                }
                let key = keys.key(id, bounds, storage).map_err(invariant)?;
                *id = graph_wire
                    .get(&key)
                    .cloned()
                    .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), EmitRefusal> {
    use filament_contract_model::CheckedNodePathSegment as Segment;
    let is_index = |segment: &Segment| matches!(segment, Segment::Index(_));
    let invariant = || fsl_package_base::EmitRefusal::SourceMapInvariant;
    let graph = crate::wire_id::WireGraph::new(
        nodes.iter().map(|node| &node.node_id),
        bounds,
        storage,
    )
    .map_err(|error| wire_id_refusal(error, invariant()))?;
    let structural = |id: &CheckedNodeId| {
        graph
            .key(id, bounds, storage)
            .map(|key| node_id(ids, &key))
            .map_err(|error| wire_id_refusal(error, invariant()))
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
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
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
    graph: &SourceCheckedGraph,
    order: &[&Candidate<'_>],
) -> Result<(), EmitRefusal> {
    for (selection, definition) in graph
        .extension_selections()
        .iter()
        .zip(graph.extension_definitions().checked())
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

include!("emit_own_evidence.rs");

mod induction;
mod model_correspondence;
mod model_relation_requirements;
mod node_index;
mod probabilistic;
pub(crate) mod selected_rows;
mod type_invariants;
mod value_validity_requirements;

#[cfg(test)]
pub(crate) mod tests;

pub(crate) mod equality_reader;
/// ADR-014 §4 (TC-440): FSL's extent classification agrees with
/// IR's `requires-bound` at the pinned IR revision.
#[cfg(test)]
mod extent_agreement;
pub use fsl_package_base::{
    clock_configuration_invalid_field, clock_kind, is_model_binding_name, profile_clock_kind,
};
pub(crate) use fsl_package_base::internal::{IdentityRowSelection, RetainedNodes};
pub(crate) use fsl_package_base::{
    Emission, EqualityFactWitness, EqualityFactWitnessRow, EqualityOperandTypeRole,
    EqualityProducerEmissionRow, EqualityUnitRole,
    SelectedModelEnumShapeRow, SelectedSourceCollectionRow, SelectedSourceRecordMemberRow,
    SelectedSourceRecordRow, TemporalBindingRows, TemporalClauseRef, TemporalRows,
};
pub(crate) use fsl_package_base::{EmitRefusal, OmissionCause, OmittedNode};
pub(crate) mod body_locations;
mod id_map;
pub(crate) mod identity_rows;
mod location_paths;
mod original_roots;
mod source_operation;
mod timed_model;
mod use_budget;
mod model_aliases;
pub use use_budget::UseEmissionBudget;

/// Supply only the immutable dependency snapshots selected at link time.
/// A missing snapshot cannot be reconstructed from current source.
#[implements("FR-640-AC-17")]
fn provide_closure_emissions(
    root: &CheckedPackage,
    _limits: EmitLimits,
    already_admitted: Option<&AdmittedPackages>,
) -> Result<BTreeMap<LibraryName, Arc<Emission>>, ImportViewRefusal> {
    let mut held = BTreeMap::new();
    let mut packages = vec![root];
    while let Some(package) = packages.pop() {
        for (identity, dependency) in package.dependencies() {
            if held
                .insert(
                    identity.clone(),
                    (&**dependency, dependency_emission(root, identity)),
                )
                .is_none()
            {
                packages.push(dependency);
            }
        }
    }

    let mut emissions = BTreeMap::new();
    let mut pending: Vec<(LibraryName, bool)> = root
        .direct_dependency_selections()
        .rev()
        .map(|(identity, _)| (identity.clone(), false))
        .collect();
    while let Some((identity, expanded)) = pending.pop() {
        if emissions.contains_key(&identity)
            || already_admitted.is_some_and(|admitted| admitted.package(&identity).is_some())
        {
            continue;
        }
        let (package, linked) =
            held.get(&identity)
                .copied()
                .ok_or_else(|| ImportViewRefusal::UnheldDependency {
                    identity: identity.clone(),
                })?;
        let snapshot = linked.ok_or_else(|| ImportViewRefusal::Emission {
            package: identity.clone(),
            refusal: None,
        })?;
        if !expanded {
            pending.push((identity, true));
            for (dependency, _) in package.direct_dependency_selections().rev() {
                if !emissions.contains_key(dependency)
                    && !already_admitted
                        .is_some_and(|admitted| admitted.package(dependency).is_some())
                {
                    pending.push((dependency.clone(), false));
                }
            }
            continue;
        }
        emissions.insert(identity, snapshot.clone());
    }
    Ok(emissions)
}

/// Read an emitted package with the closure selected at link time.
#[implements("FR-640-AC-17")]
#[allow(clippy::too_many_arguments, reason = "The package binding, evidence and route resources are explicit.")]
pub fn read_import_view(
    package: &CheckedPackage,
    emission: &Emission,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    admitted: &mut AdmittedPackages,
    limits: V2ReadLimits,
    emit: EmitLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ImportView, ImportViewRefusal> {
    if !emission.omitted().is_empty() {
        return Err(ImportViewRefusal::Emission {
            package: identity,
            refusal: None,
        });
    }
    let emissions = provide_closure_emissions(package, emit, Some(admitted))?;
    let closure = fsl_package_base::ClosureProvision::new(emissions, emission.evidence().clone());
    fsl_package_read::read_import_view(
        emission.package(),
        package.checker_record().source().clone(),
        identity,
        domain_packages,
        admitted,
        limits,
        &closure,
        bounds,
        storage,
    )
}

/// Produce the emitted dependency closure of `root` for a later byte-only I2
/// read. This leaves package admission to the reader crate.
///
/// The root is emitted here outside any source operation, so a package linked
/// from a prepared source owner is refused. A producer of a checker's package
/// provision uses [`provide_package`], which emits within the operation.
#[implements("FR-640-AC-17")]
pub fn provide_closure(
    root: &CheckedPackage,
    limits: EmitLimits,
) -> Result<fsl_package_base::ClosureProvision, ImportViewRefusal> {
    let root_emission = emit(root, &EmitRequest::new(limits)).map_err(|refusal| {
        ImportViewRefusal::RootEmission {
            refusal: Box::new(refusal),
        }
    })?;
    let emissions = provide_closure_emissions(root, limits, None)?;
    Ok(fsl_package_base::ClosureProvision::new(
        emissions,
        root_emission.evidence().clone(),
    ))
}

/// Supply the reader evidence with the admitted package of every direct
/// selection, using the original dependency snapshots.
/// The closure reads stop when `cancel` trips.
#[implements("FR-640-AC-17")]
pub fn supply_closure(
    package: &CheckedPackage,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
    evidence: &mut CheckedPackageEvidence,
    cancel: &filament_exact::Cancel,
) -> Result<(), ImportViewRefusal> {
    let emissions = provide_closure_emissions(package, emit, None)?;
    crate::read::source_read::supply_closure(
        package,
        domain_packages,
        limits,
        &emissions,
        evidence,
        cancel,
    )
}

/// Read an emission with the dependency closure selected at link time, under
/// the request's `cancel`.
#[implements("FR-640-AC-17", "FR-276-AC-1")]
#[allow(clippy::too_many_arguments, reason = "The package binding, limits, witnesses and cancel handle are explicit.")]
pub fn read_evaluation_emission_under<'package>(
    package: &'package CheckedPackage,
    emission: &Arc<Emission>,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
    witnesses: impl EvaluationWitnessSupplier + 'package,
    cancel: &filament_exact::Cancel,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    let emissions = provide_closure_emissions(package, emit, None)?;
    crate::read::source_read::read_evaluation_emission(
        package,
        emission,
        identity,
        domain_packages,
        limits,
        emissions,
        witnesses,
        cancel,
    )
}

/// [`read_evaluation_emission_under`] for a fixture, which no request cancels.
/// Every route states its own handle.
#[cfg(any(test, feature = "test-support"))]
pub fn read_evaluation_emission<'package>(
    package: &'package CheckedPackage,
    emission: &Arc<Emission>,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit: EmitLimits,
    witnesses: impl EvaluationWitnessSupplier + 'package,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    read_evaluation_emission_under(
        package,
        emission,
        identity,
        domain_packages,
        limits,
        emit,
        witnesses,
        &filament_exact::Cancel::new(),
    )
}

/// Emit `package`, admit those bytes and its dependency closure through the
/// I2 reader, and retain the successful read for evaluator use.
/// This standalone read belongs to no request, so nothing cancels it.
pub fn read_evaluation_package<'package>(
    package: &'package CheckedPackage,
    identity: LibraryName,
    domain_packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: V2ReadLimits,
    emit_limits: EmitLimits,
) -> Result<AdmittedPackageRead<'package>, ImportViewRefusal> {
    let emitted = if has_original_source_operation(package) {
        original_source_operation(package)
            .and_then(|mut operation| operation.emit(&EmitRequest::new(emit_limits)))
    } else {
        emit(package, &EmitRequest::new(emit_limits))
    };
    let emission = emitted.map_err(|refusal| ImportViewRefusal::Emission {
        package: identity.clone(),
        refusal: Some(Box::new(refusal)),
    })?;
    read_evaluation_emission_under(
        package,
        &emission,
        identity,
        domain_packages,
        limits,
        emit_limits,
        crate::read::source_read::SourceWitnessSupplier::new(&emission),
        &filament_exact::Cancel::new(),
    )
}
pub use source_operation::SourceEmissionOperation;
mod use_locations;
use use_budget::source_use_refusal;
pub(crate) use use_locations::{
    heap_order as order_metadata, reserve_slot as reserve_metadata_slot, UseProducerBudget,
};
mod monitor_plan;
#[cfg(feature = "std")]
mod provision;
mod source_writer;
#[cfg(feature = "std")]
pub use provision::provide_package;
#[cfg(all(feature = "std", feature = "test-support"))]
pub use provision::provide_package_with_fault_for_test;
pub(crate) mod protocol_locations;
pub use monitor_plan::{declaration_less_function_id, emit_monitor_plan_over, MonitorPlanWire};
mod request;
pub use request::{
    dependency_emission, emit, emitted_package_name, remembered_emission, Analysis, Dependency, EmitPurpose,
    EmitRequest, Linked, Package, ProtocolResults, RegionResolver,
};
use request::{emit_placed, purpose};
mod reference_sets;
mod protocol_requirements;
mod time_source_lookup;
mod time_source_nodes;
mod timed_order;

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
                    return Err(fsl_package_base::EmitRefusal::TimedModelWriterInvariant(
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
            let counter = next.entry(entry.role.as_wire()).or_default();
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



