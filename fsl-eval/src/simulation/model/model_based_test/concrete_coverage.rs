// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native edge and consecutive-pair coverage of an explicitly bounded suite.

use std::collections::{BTreeSet, VecDeque};
use std::mem::size_of;
use std::sync::{atomic::Ordering, Arc};

use filament_exact::{CancelCause, ValueType};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use super::super::{
    check_model_bounds, identity_limits, rebuild_model_trace, InitialState, ModelRunView,
    ModelShrinkError, ModelSimState, ModelSystem, TraceInitial, WalkMemo,
};
use crate::context::EvalContext;
use crate::simulation::{order, ExpansionFailure, NotSimulated, SimulationTraceStep, StateKey};

mod catalog;
mod guided;

#[implements("FR-1074-AC-2")]
pub(super) fn supports_explicit_snapshots(system: &ModelSystem<'_>) -> bool {
    let request = &system.worker_request;
    let source_owner =
        request.input.source_package().is_some() && request.input.reference_budget().is_none();
    let package_owner = has_original_package_budget(&request.input);
    let covered = system.worker_initial_set == super::super::InitialSet::Snapshots
        && !system.initial_domain
        && !system.probability_worker
        && system.shared_expansions.is_none()
        && system.worker_other_populations.is_none()
        && system.worker_selections.len() == 1
        && (source_owner || package_owner)
        && request.input.source_read.is_none()
        && request.input.claim_expansions.is_none()
        && request.input.timed_models.is_empty()
        && request.input.probabilistic.random_parameters().is_empty()
        && request.input.probabilistic.rewards().is_empty()
        && request.input.probabilistic.read_rewards().is_empty()
        && request.input.probabilistic.workloads().is_empty()
        && request.input.probabilistic.delays().is_empty();
    #[cfg(feature = "engine-probe")]
    let covered = covered && request.input.work_observer.is_none();
    covered
}

/// Whether a checked-package input retains exactly its owner's original
/// reference-execution budget and identity policy.
#[implements("FR-1074-AC-6")]
pub(super) fn has_original_package_budget(input: &super::super::ModelCheckInput<'_>) -> bool {
    let Some(owner) = input.package_owner() else {
        return false;
    };
    let Some((actual, actual_identity)) = input.reference_budget() else {
        return false;
    };
    owner
        .original_preparation_budget()
        .is_some_and(|(original, original_identity)| {
            std::sync::Arc::ptr_eq(original, actual) && *original_identity == actual_identity
        })
}

/// Whether this prepared model fits the finite scalar guided-coverage route.
///
/// The model-test runner uses this before ordinary candidate execution so a
/// guided request outside the supported subject shape is refused at request
/// admission, rather than serialized later as a native-expansion failure.
pub(super) fn supports_guided_subject(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, NotSimulated> {
    let scalar = |ty: &ValueType| matches!(ty, ValueType::Boolean | ValueType::Int(_));
    if !supports_explicit_snapshots(system)
        || system.max_value_bits.load(Ordering::Relaxed) != 0
        || system
            .fields
            .values()
            .flat_map(|fields| fields.iter())
            .any(|field| field.optional || !scalar(&field.value_type))
    {
        return Ok(false);
    }
    Ok(!system
        .generation_domains(ctx)
        .map_err(NotSimulated::from)?
        .iter()
        .any(|(_, path, ty)| matches!(path.first(), Some(1 | 2)) && !scalar(ty)))
}

pub use guided::{
    run_guided_model_suite, run_guided_model_suite_with_timings,
    run_guided_model_suite_with_walk_backend, GuidedCoverageCase, GuidedModelSuite,
    GuidedSuiteRequest, GuidedSuiteStop, GuidedSuiteTimings, GuidedWalkProbeFailure,
    GuidedWalkProbeLimits, GuidedWalkProbeReport,
};

/// An enabled native application with its exact endpoints and coordinate.
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ConcreteModelEdge {
    /// Canonical source-state key.
    pub source: StateKey,
    /// Typed operation, receiver and arguments.
    pub transition: ModelTransition,
    /// Successor ordinal among equal transition identities.
    pub ordinal: usize,
    /// Canonical successor-state key.
    pub target: StateKey,
}

/// Two edges traversed consecutively on one admitted native path.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ConcreteModelPair {
    /// First edge in the path.
    pub first: Arc<ConcreteModelEdge>,
    /// Immediately following edge in the same path.
    pub second: Arc<ConcreteModelEdge>,
}

/// Coordinates offered by the suite caller, validated anew by native replay.
pub struct CoverageReplayPath<'a> {
    /// Canonical key of the admitted explicit root.
    pub initial: &'a StateKey,
    /// Typed transitions, successor ordinals and claimed canonical successor keys.
    pub steps: &'a [SimulationTraceStep<ModelTransition>],
}

/// The horizon and work allowances of one finite suite.
#[derive(Clone, Copy, Debug)]
pub struct BoundedCoverageLimits {
    /// Maximum traversed edges when closing the exact feasible denominator.
    pub horizon: usize,
    /// Maximum traversed edges in each supplied replay path.
    ///
    /// This may exceed `horizon`; the denominator remains the exact bounded
    /// closure at `horizon`, while submitted longer paths are still replayed
    /// and any coordinate outside that closure is refused.
    pub max_path_steps: usize,
    /// Native finite-type position bound.
    pub position_limit: u64,
    /// Maximum root and continuation contexts admitted to the closure frontier.
    pub max_contexts: usize,
    /// Maximum successor visits during closure, including repeated paths.
    pub max_transition_visits: usize,
    /// Maximum submitted paths, including empty paths.
    pub max_suite_paths: usize,
    /// Maximum submitted steps over all suite paths.
    pub max_suite_steps: usize,
    /// Byte allowance for edge and pair entries including retained payloads.
    pub max_report_bytes: usize,
}

/// What the native denominator search established under the suite's bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoundedCoverageClosure {
    /// All feasible edges and pairs within the declared horizon were found.
    ClosedWithinBound,
    /// The search stopped. Its discovered members remain feasible witnesses.
    Undetermined(BoundedCoverageStop),
}

/// The typed reason an exact denominator could not close.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoundedCoverageStop {
    /// The configured context ceiling.
    ContextLimit(usize),
    /// The configured successor-visit ceiling.
    TransitionLimit(usize),
    /// The configured report byte ceiling.
    ReportBytes(usize),
    /// The observed original cancellation cause.
    Cancelled(CancelCause),
    /// The native initial-state refusal.
    Initial(Box<NotSimulated>),
    /// The native successor-ordering encoding refusal.
    Ordering(EncodingRefusal),
    /// The native expansion stop or allocation failure.
    Expansion(Box<ExpansionFailure>),
}

/// Separate concrete evidence and feasibility sets for the admitted horizon.
#[derive(Debug, Eq, PartialEq)]
pub struct BoundedCoverageReport {
    /// Effective maximum number of edges per path.
    pub horizon: usize,
    /// Whether the feasible sets are complete within that horizon.
    pub closure: BoundedCoverageClosure,
    /// Concrete edges known feasible from the native traversal.
    pub feasible_edges: BTreeSet<Arc<ConcreteModelEdge>>,
    /// Consecutive pairs known feasible from the native traversal.
    pub feasible_pairs: BTreeSet<ConcreteModelPair>,
    /// Concrete edges authenticated by replaying submitted paths.
    pub observed_edges: BTreeSet<Arc<ConcreteModelEdge>>,
    /// Consecutive pairs authenticated by replaying submitted paths.
    pub observed_pairs: BTreeSet<ConcreteModelPair>,
    /// Exact outgoing successor rows in closure insertion and sampler order.
    outgoing: OutgoingRows,
}

impl BoundedCoverageReport {
    /// Known feasible edges that supplied native replay did not observe.
    pub fn uncovered_edges(&self) -> impl Iterator<Item = &ConcreteModelEdge> {
        self.feasible_edges
            .difference(&self.observed_edges)
            .map(Arc::as_ref)
    }

    /// Known feasible consecutive pairs that supplied native replay did not observe.
    pub fn uncovered_pairs(&self) -> impl Iterator<Item = &ConcreteModelPair> {
        self.feasible_pairs.difference(&self.observed_pairs)
    }
}

/// An error admitting the finite subject or replaying the supplied suite.
#[derive(Debug, thiserror::Error)]
pub enum BoundedCoverageError {
    /// The current coverage owner requires one fixed finite scalar snapshot family.
    #[error("bounded suite coverage requires an explicit finite scalar source model")]
    UnsupportedSubject,
    /// The native finite-model admission refused.
    #[error(transparent)]
    Admission(#[from] NotSimulated),
    /// Path count exceeds its submitted bound.
    #[error("coverage suite exceeds its submitted path-count bound")]
    SuitePathLimit,
    /// A path horizon or total step count exceeds its submitted bound.
    #[error("coverage suite exceeds its submitted step bound")]
    SuiteStepLimit,
    /// The replay-covered evidence cannot fit in the report allowance.
    #[error("replayed coverage exceeds the report allowance of {0} bytes")]
    ObservedBytes(usize),
    /// A submitted replay failed in the native owner.
    #[error("coverage suite path {index} did not replay: {cause}")]
    Replay {
        /// The submitted path's position.
        index: usize,
        /// The native replay refusal.
        cause: Box<ModelShrinkError>,
    },
    /// A submitted coordinate was unavailable or claimed the wrong successor.
    #[error("coverage suite path {0} did not reproduce its submitted coordinates")]
    Coordinate(usize),
    /// The closed denominator disagreed with a natively replayed coordinate.
    #[error("closed native coverage disagrees with its replayed suite")]
    ClosureInconsistent,
}

#[derive(Default)]
struct CoverageSet {
    edges: BTreeSet<Arc<ConcreteModelEdge>>,
    pairs: BTreeSet<InternedPair>,
    outgoing: OutgoingRows,
}

/// Both edges are interned in the same coverage set and remain alive. Their
/// allocations uniquely identify the exact coordinates while counting pairs.
/// The public report is sorted by the concrete pair values.
#[repr(transparent)]
struct InternedPair(ConcreteModelPair);

impl InternedPair {
    fn allocation_ids(&self) -> (*const ConcreteModelEdge, *const ConcreteModelEdge) {
        (Arc::as_ptr(&self.0.first), Arc::as_ptr(&self.0.second))
    }
}

impl PartialEq for InternedPair {
    fn eq(&self, other: &Self) -> bool {
        self.allocation_ids() == other.allocation_ids()
    }
}

impl Eq for InternedPair {}

impl PartialOrd for InternedPair {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for InternedPair {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.allocation_ids().cmp(&other.allocation_ids())
    }
}

#[derive(Debug, Default, Eq, PartialEq)]
struct OutgoingRows {
    states: Vec<StateKey>,
    edges: Vec<Arc<ConcreteModelEdge>>,
    offsets: Vec<usize>,
}

impl OutgoingRows {
    fn begin(&mut self, state: &StateKey, remaining: &mut usize) -> Option<bool> {
        if self.states.iter().any(|existing| existing == state) {
            return Some(false);
        }
        let key_bytes = state.as_bytes().len();
        *remaining = remaining.checked_sub(key_bytes)?;
        let new_offsets = if self.offsets.is_empty() { 2 } else { 1 };
        if !reserve_rows(&mut self.states, 1, remaining)
            || !reserve_rows(&mut self.offsets, new_offsets, remaining)
        {
            *remaining = remaining.saturating_add(key_bytes);
            return None;
        }
        self.states.push(state.clone());
        if self.offsets.is_empty() {
            self.offsets.push(self.edges.len());
        }
        Some(true)
    }

    fn finish(&mut self) {
        self.offsets.push(self.edges.len());
    }

    fn choices(&self, state: &StateKey) -> Option<&[Arc<ConcreteModelEdge>]> {
        self.edges.get(self.row_range(state)?)
    }

    fn row_range(&self, state: &StateKey) -> Option<std::ops::Range<usize>> {
        let index = self.states.iter().position(|existing| existing == state)?;
        let start = *self.offsets.get(index)?;
        let end = *self.offsets.get(index + 1)?;
        Some(start..end)
    }

    fn append(&mut self, edge: Arc<ConcreteModelEdge>, remaining: &mut usize) -> Option<()> {
        if !reserve_rows(&mut self.edges, 1, remaining) {
            return None;
        }
        self.edges.push(edge);
        Some(())
    }
}

fn reserve_rows<T>(rows: &mut Vec<T>, additional: usize, remaining: &mut usize) -> bool {
    let Some(minimum_bytes) = additional.checked_mul(size_of::<T>()) else {
        return false;
    };
    let Some(after_minimum) = remaining.checked_sub(minimum_bytes) else {
        return false;
    };
    let before = rows.capacity();
    if rows.try_reserve_exact(additional).is_err() {
        return false;
    }
    let Some(allocated_bytes) = rows
        .capacity()
        .saturating_sub(before)
        .checked_mul(size_of::<T>())
    else {
        return false;
    };
    let extra_bytes = allocated_bytes.saturating_sub(minimum_bytes);
    let Some(after_allocation) = after_minimum.checked_sub(extra_bytes) else {
        return false;
    };
    *remaining = after_allocation;
    true
}

impl CoverageSet {
    fn record(
        &mut self,
        edge: ConcreteModelEdge,
        previous: Option<&Arc<ConcreteModelEdge>>,
        remaining: &mut usize,
    ) -> Option<Arc<ConcreteModelEdge>> {
        let edge = match self.edges.get(&edge) {
            Some(known) => known.clone(),
            None => {
                let bytes = (size_of::<ConcreteModelEdge>() + size_of::<Arc<ConcreteModelEdge>>())
                    .checked_add(edge.source.as_bytes().len())?
                    .checked_add(edge.target.as_bytes().len())?
                    .checked_add(edge.transition.retained_bytes())?;
                *remaining = remaining.checked_sub(bytes)?;
                let edge = Arc::new(edge);
                self.edges.insert(edge.clone());
                edge
            }
        };
        self.record_pair(previous, &edge, remaining)?;
        Some(edge)
    }

    fn record_pair(
        &mut self,
        previous: Option<&Arc<ConcreteModelEdge>>,
        edge: &Arc<ConcreteModelEdge>,
        remaining: &mut usize,
    ) -> Option<()> {
        if let Some(first) = previous {
            let pair = InternedPair(ConcreteModelPair {
                first: first.clone(),
                second: edge.clone(),
            });
            if !self.pairs.contains(&pair) {
                *remaining = remaining.checked_sub(size_of::<ConcreteModelPair>())?;
                self.pairs.insert(pair);
            }
        }
        Some(())
    }
}

/// Assess an explicit suite over a fixed checked model and its ordinary
/// transition relation. Every submitted path is reconstructed with the native
/// replay owner before its coordinates can contribute to observed coverage.
/// A distinct traversal proves the bounded edge and pair denominator.
///
/// # Errors
/// Refuses an unsupported or unbounded subject, an oversized suite, or any
/// path whose native replay does not reproduce its submitted coordinates.
#[implements("FR-1074-AC-2")]
pub fn assess_bounded_model_coverage(
    system: &ModelSystem<'_>,
    suite: &[CoverageReplayPath<'_>],
    limits: BoundedCoverageLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<BoundedCoverageReport, BoundedCoverageError> {
    assess_with_remaining(system, suite, limits, &mut CoverageWalk::new(), ctx)
        .map(|(report, _)| report)
}

struct CoverageWalk {
    memo: WalkMemo,
    initial: Option<Vec<InitialState<ModelSimState>>>,
}

impl CoverageWalk {
    fn new() -> Self {
        Self {
            memo: WalkMemo::for_scalar_coverage(),
            initial: None,
        }
    }
}

fn assess_with_remaining(
    system: &ModelSystem<'_>,
    suite: &[CoverageReplayPath<'_>],
    limits: BoundedCoverageLimits,
    walk: &mut CoverageWalk,
    ctx: &mut EvalContext<'_>,
) -> Result<(BoundedCoverageReport, usize), BoundedCoverageError> {
    if !supports_guided_subject(system, ctx).map_err(BoundedCoverageError::Admission)? {
        return Err(BoundedCoverageError::UnsupportedSubject);
    }
    check_model_bounds(system, limits.position_limit, ctx)?;
    if suite.len() > limits.max_suite_paths {
        return Err(BoundedCoverageError::SuitePathLimit);
    }
    let mut total_steps = 0usize;
    for path in suite {
        if path.steps.len() > limits.max_path_steps {
            return Err(BoundedCoverageError::SuiteStepLimit);
        }
        total_steps = total_steps
            .checked_add(path.steps.len())
            .filter(|sum| *sum <= limits.max_suite_steps)
            .ok_or(BoundedCoverageError::SuiteStepLimit)?;
    }

    let mut remaining = limits.max_report_bytes;
    let mut observed = CoverageSet::default();
    for (index, path) in suite.iter().enumerate() {
        let (rebuilt, _) = rebuild_model_trace(
            system,
            path.initial,
            path.steps,
            None,
            None,
            &TraceInitial::default(),
            ctx,
        )
        .map_err(|cause| BoundedCoverageError::Replay {
            index,
            cause: Box::new(cause),
        })?
        .filter(|(trace, _)| trace.trace.steps == path.steps)
        .ok_or(BoundedCoverageError::Coordinate(index))?;
        let mut source = rebuilt.trace.initial;
        let mut previous = None;
        for step in rebuilt.trace.steps {
            let edge = ConcreteModelEdge {
                source,
                transition: step.transition,
                ordinal: step.ordinal,
                target: step.key,
            };
            source = edge.target.clone();
            previous = Some(
                observed
                    .record(edge, previous.as_ref(), &mut remaining)
                    .ok_or(BoundedCoverageError::ObservedBytes(limits.max_report_bytes))?,
            );
        }
    }

    let mut feasible = CoverageSet::default();
    let closed = close(system, limits, &mut feasible, &mut remaining, walk, ctx);
    let observed_pairs = observed
        .pairs
        .into_iter()
        .map(|pair| pair.0)
        .collect::<BTreeSet<_>>();
    let feasible_pairs = feasible
        .pairs
        .into_iter()
        .map(|pair| pair.0)
        .collect::<BTreeSet<_>>();
    let closure = match closed {
        Ok(())
            if observed.edges.is_subset(&feasible.edges)
                && observed_pairs.is_subset(&feasible_pairs) =>
        {
            BoundedCoverageClosure::ClosedWithinBound
        }
        Ok(()) => return Err(BoundedCoverageError::ClosureInconsistent),
        Err(stop) => BoundedCoverageClosure::Undetermined(stop),
    };
    Ok((
        BoundedCoverageReport {
            horizon: limits.horizon,
            closure,
            feasible_edges: feasible.edges,
            feasible_pairs,
            observed_edges: observed.edges,
            observed_pairs,
            outgoing: feasible.outgoing,
        },
        remaining,
    ))
}

struct Continuation {
    state: ModelSimState,
    key: StateKey,
    incoming: Option<Arc<ConcreteModelEdge>>,
    remaining: usize,
}

#[implements("FR-1074-AC-2")]
fn close(
    system: &ModelSystem<'_>,
    limits: BoundedCoverageLimits,
    feasible: &mut CoverageSet,
    bytes: &mut usize,
    walk: &mut CoverageWalk,
    ctx: &mut EvalContext<'_>,
) -> Result<(), BoundedCoverageStop> {
    let cancelled = |ctx: &EvalContext<'_>| match ctx.bounds().cancel().cause() {
        Some(cause) => Err(BoundedCoverageStop::Cancelled(cause)),
        None => Ok(()),
    };
    cancelled(ctx)?;
    if limits.horizon == 0 {
        return Ok(());
    }
    if system.initial_base.len() > limits.max_contexts {
        return Err(BoundedCoverageStop::ContextLimit(limits.max_contexts));
    }
    let view = ModelRunView::new(system, None);
    let roots = walk.initial.insert(
        order::sorted_initial(&view, identity_limits(), ctx)
            .map_err(|cause| BoundedCoverageStop::Initial(Box::new(cause)))?,
    );
    let mut contexts = roots.len();
    let mut pending: VecDeque<_> = roots
        .iter()
        .map(|root| Continuation {
            state: root.state.clone(),
            key: root.key.clone(),
            incoming: None,
            remaining: limits.horizon,
        })
        .collect();
    let mut visits = 0usize;
    // Retaining each actual continuation keeps root and setup provenance in
    // the native state. A shared state key alone cannot merge two paths.
    while let Some(current) = pending.pop_front() {
        cancelled(ctx)?;
        let new_row = feasible
            .outgoing
            .begin(&current.key, bytes)
            .ok_or(BoundedCoverageStop::ReportBytes(limits.max_report_bytes))?;
        let expansion = walk
            .memo
            .ordered_expansion(system, &current.state, &current.key, ctx)
            .map_err(BoundedCoverageStop::Ordering)?;
        let successors = match expansion.as_ref() {
            order::Expanded::Successors { successors, .. } => successors,
            order::Expanded::Stopped(cause) => {
                cancelled(ctx)?;
                return Err(BoundedCoverageStop::Expansion(Box::new(cause.clone())));
            }
        };
        let edges = feasible.append_model_expansion(
            &catalog::CatalogBinding {
                source_key: &current.key,
                incoming: current.incoming.as_ref(),
                publish_row: new_row,
            },
            system,
            &current.state,
            expansion.as_ref(),
            ctx,
            &mut catalog::CatalogBuildBudget {
                remaining_bytes: bytes,
                transition_visits: &mut visits,
                limits,
            },
        )?;
        for (successor, edge) in successors.iter().zip(edges) {
            cancelled(ctx)?;
            if current.remaining > 1 {
                if contexts == limits.max_contexts {
                    return Err(BoundedCoverageStop::ContextLimit(limits.max_contexts));
                }
                contexts += 1;
                pending.push_back(Continuation {
                    state: successor.state.clone(),
                    key: successor.key.clone(),
                    incoming: Some(edge),
                    remaining: current.remaining - 1,
                });
            }
        }
    }
    cancelled(ctx)
}
