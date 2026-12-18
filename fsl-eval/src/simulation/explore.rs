// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic breadth-first exploration of a caller-supplied transition
//! system, in FR-101's canonical order.

use std::any::Any;
use std::collections::VecDeque;
use std::num::NonZeroUsize;
use std::sync::Arc;

use filament_canonical::Encode;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::diagnostic::exit_category_of;
use ix_trace_rs::implements;

use crate::simulation::expansion::{Expansion, ExpansionStop, StateFindings};
use crate::simulation::footprint::Footprint;
use crate::simulation::frontier::{Frontier, Limit};
use crate::simulation::key::{StateKey, StateKeySet};
use crate::simulation::not_simulated::{check_requires_bound, NotSimulated, Root};
use crate::simulation::order::{expand_under_scratch, sort_initial, Expanded, SuccessorOrder};
use crate::simulation::reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryGroup,
};
use crate::simulation::window::FrontierAdmission;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::{Setting, SettingLimits};

/// Snapshot the memory currently available to this process from the host and
/// its cgroup. A missing or malformed backend report is not replaced with an
/// invented caller budget; the bounded path then has no admission capacity.
fn current_backend_scratch_headroom() -> Option<usize> {
    let host_available = std::fs::read_to_string("/proc/meminfo")
        .ok()?
        .lines()
        .find_map(|line| {
            let value = line
                .strip_prefix("MemAvailable:")?
                .split_whitespace()
                .next()?;
            value.parse::<usize>().ok()?.checked_mul(1024)
        })?;
    let cgroups = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let cgroup = cgroups.lines().find_map(|line| line.strip_prefix("0::"))?;
    let root = std::path::Path::new("/sys/fs/cgroup");
    let group = root.join(cgroup.trim_start_matches('/'));
    let mut available = host_available;
    // A parent slice can impose a tighter cap than the process's leaf.
    for group in group.ancestors().take_while(|path| path.starts_with(root)) {
        let limit = match std::fs::read_to_string(group.join("memory.max")) {
            Ok(limit) => limit,
            // A true cgroup root has no memory.max controller file.
            Err(error) if group == root && error.kind() == std::io::ErrorKind::NotFound => continue,
            Err(_) => return None,
        };
        if limit.trim() == "max" {
            continue;
        }
        let limit = limit.trim().parse::<usize>().ok()?;
        let current = std::fs::read_to_string(group.join("memory.current")).ok()?;
        let current = current.trim().parse::<usize>().ok()?;
        available = available.min(limit.saturating_sub(current));
    }
    Some(available)
}

/// A finite-branching transition system the engine explores.
///
/// An implementation owns the typed canonical view of its own state and
/// transition identities (FSpec FR-181's exploration contract); the engine
/// encodes them itself (FR-101) and never otherwise interprets
/// them.
pub trait TransitionSystem {
    /// One point in the system's state space.
    type State;
    /// The identity of one authored transition, stable across states, and
    /// encodable to its own typed canonical form so the engine can order it.
    /// A fixed-shape identity encodes through `filament_canonical::FixedShape`;
    /// one whose depth follows its value writes `filament-canonical`'s events
    /// from an explicit stack (ADR-030 D-4.7).
    type TransitionId: Clone + Eq + std::fmt::Debug + Encode;
    /// The typed canonical view of one state, encodable so the engine can
    /// key it (FR-101), as [`Self::TransitionId`] is.
    type Key: Encode;
    /// What the system finds at an expanded state; the engine records it
    /// and never interprets it (FR-101-AC-13).
    type Finding: Clone + std::fmt::Debug;

    /// The failure encountered while constructing an initial state.
    type InitialError: Into<super::protocol::ProtocolRefusal>;

    /// The initial states in declaration order, together with any construction
    /// failure at its position. A budgeted caller can stop pulling before the
    /// remaining states are built.
    fn initial_iter(&self) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_;

    /// Collect all initial states and report the first construction failure.
    ///
    /// # Errors
    ///
    /// The first error yielded by [`Self::initial_iter`].
    fn try_initial(&self) -> Result<Vec<Self::State>, Self::InitialError> {
        self.initial_iter().collect()
    }

    /// Collect all initial states of an infallible system in declaration order.
    fn initial(&self) -> Vec<Self::State>
    where
        Self: TransitionSystem<InitialError = std::convert::Infallible>,
    {
        self.initial_iter()
            .map(|state| state.unwrap_or_else(|never| match never {}))
            .collect()
    }

    /// The typed canonical view of `state`'s full state key. Two states are
    /// the same state to the engine exactly when their encoded key bytes are
    /// equal.
    fn key(&self, state: &Self::State) -> Self::Key;

    /// A compact immutable payload for a retained model-check state, when the
    /// system can reconstruct it from typed packed data or canonical bytes.
    /// Opaque transition systems keep the engine's ordinary state representation.
    fn packed_state(&self, _state: &Self::State) -> Option<PackedPayload> {
        None
    }

    /// Restore a state previously returned by [`Self::packed_state`].
    fn restore_packed_state(
        &self,
        _payload: &PackedPayload,
    ) -> Option<Result<Self::State, ExpansionStop>> {
        None
    }

    /// The canonical bytes of [`Self::key`], reusing an immutable identity
    /// when the system already holds it.
    ///
    /// # Errors
    /// An identity with no canonical encoding or beyond the caller's byte bound.
    #[implements("FR-101-AC-2")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<StateKey, EncodingRefusal> {
        crate::simulation::key::canonical_state_key(&self.key(state), identity)
    }

    /// The bytes identifying `state` in a checked-item search's visited set.
    /// A system whose states carry identities the checked item may not read
    /// quotients them here; the state itself, [`Self::key`] and every reported
    /// or replayed key stay concrete. By default this is
    /// [`Self::encoded_state_key`].
    ///
    /// # Errors
    /// An identity with no canonical encoding or beyond the caller's byte bound.
    fn visited_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<StateKey, EncodingRefusal> {
        self.encoded_state_key(state, identity)
    }

    /// Canonical transition-order bytes under the caller's byte bound.
    ///
    /// # Errors
    /// An identity with no canonical encoding or beyond the caller's byte bound.
    #[implements("FR-101-AC-1")]
    fn encoded_transition_key(
        &self,
        transition: &Self::TransitionId,
        identity: IdentityLimits,
    ) -> Result<Vec<u8>, EncodingRefusal> {
        crate::simulation::key::canonical_bytes(transition, identity)
    }

    /// Expand `state`: its enabled transitions and its findings, or a stop.
    /// The engine calls this once per expanded state and orders the
    /// successors itself (FR-101-AC-1); the listed order is never
    /// preserved.
    ///
    /// # Errors
    ///
    /// [`ExpansionStop`] when the system cannot expand `state`; the engine
    /// stops the run there (FR-101-AC-12, FR-101-AC-14).
    fn successors(
        &self,
        state: &Self::State,
    ) -> ExpansionResult<Self::TransitionId, Self::State, Self::Finding>;

    /// Successor-accounting producer entry with a physical scratch envelope.
    /// Producers that can account for their owned output override this method;
    /// the default refuses before calling the unbounded `successors` method.
    #[doc(hidden)]
    fn successors_with_scratch(
        &self,
        state: &Self::State,
        scratch_bytes: usize,
    ) -> ExpansionResult<Self::TransitionId, Self::State, Self::Finding> {
        let _ = state;
        Err(ExpansionStop::allocation(scratch_bytes.saturating_add(1)))
    }

    /// Conservative retained bytes for one successor as returned by the
    /// bounded producer. Bounded consumers refuse systems without a footprint
    /// implementation rather than assume the associated types are shallow.
    #[doc(hidden)]
    fn successor_scratch_bytes(
        &self,
        _transition: &Self::TransitionId,
        _state: &Self::State,
    ) -> Option<usize> {
        None
    }

    /// Conservative retained bytes for one finding as returned by the
    /// bounded producer. Bounded consumers refuse systems without a footprint
    /// implementation rather than assume the associated type is shallow.
    #[doc(hidden)]
    fn finding_scratch_bytes(&self, _finding: &Self::Finding) -> Option<usize> {
        None
    }

    /// Encode a state key under per-record physical admission. Systems with
    /// a bounded producer supply this hook for their own identity view.
    #[doc(hidden)]
    fn state_key_with_scratch(
        &self,
        _state: &Self::State,
        _identity: IdentityLimits,
        scratch_bytes: usize,
    ) -> Result<StateKey, EncodingRefusal> {
        Err(EncodingRefusal::Allocation {
            requested: scratch_bytes.saturating_add(1),
        })
    }

    /// The reductions this system offers a model checker (ADR-021 EI-4,
    /// FR-159): exactly the hooks below it implements. Exploration and
    /// sampling never read it (ADR-021 RD-2).
    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions::NONE
    }

    /// FR-152: the canonical representative of `state`'s orbit under
    /// `group`, with the permutation of `group` that maps `state` to it;
    /// `None` when the system does not offer symmetry.
    fn canonical(
        &self,
        _state: &Self::State,
        _group: &SymmetryGroup,
    ) -> Option<Result<(Self::State, Permutation), ExpansionStop>> {
        None
    }

    /// Canonicalize under an explicit operation identity allowance.
    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        _identity: IdentityLimits,
    ) -> Option<Result<(Self::State, Permutation), crate::simulation::model::ModelKeyExpansionError>>
    {
        self.canonical(state, group)
            .map(|result| result.map_err(Into::into))
    }

    /// FR-158: how the state constraint `constraint`, a checked clause name
    /// the caller resolved, reads at `state`; `None` when the system does
    /// not offer state constraints.
    fn holds_constraint(
        &self,
        _state: &Self::State,
        _constraint: &str,
    ) -> Option<Result<ConstraintValue, ExpansionStop>> {
        None
    }

    /// FR-162: the footprint of `transition`, a function of the transition
    /// identity alone (FR-155 "State-free"); `None` when the system does not
    /// offer partial-order reduction.
    fn footprint(
        &self,
        _transition: &Self::TransitionId,
    ) -> Option<Result<Footprint, ExpansionStop>> {
        None
    }

    /// FR-634 "Invariant findings": the findings `state` carries when it is
    /// evaluated for them alone, with no successor computed or keyed; `None`
    /// when the system offers no such evaluation, or declares nothing to
    /// evaluate, so a caller runs nothing for it.
    fn state_findings(
        &self,
        _state: &Self::State,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionStop>> {
        None
    }

    /// FR-634 "Invariant findings": the findings `state` reports when its
    /// evaluation for findings alone stopped with `stop` before deciding, a
    /// broken evaluation or the run's cancellation: each invariant it
    /// evaluates, undetermined with the stop as its typed cause. Empty for a
    /// system that offers no such evaluation.
    fn stopped_findings(&self, _state: &Self::State, _stop: ExpansionStop) -> Vec<Self::Finding> {
        Vec::new()
    }

    /// The findings a state whose expansion stopped carries: its findings
    /// evaluated alone, or [`Self::stopped_findings`] when that evaluation
    /// itself stopped. Empty for a system that offers no such evaluation.
    fn findings_at_stop(&self, state: &Self::State) -> Vec<Self::Finding> {
        self.state_findings(state)
            .map(|evaluated| evaluated.unwrap_or_else(|stop| self.stopped_findings(state, stop)))
            .unwrap_or_default()
    }
}

/// Type-erased, equality-preserving payload used by typed retained explorers.
#[derive(Clone)]
pub struct PackedPayload(Arc<dyn ErasedPackedPayload>);

trait ErasedPackedPayload: std::fmt::Debug + Send + Sync {
    fn as_any(&self) -> &dyn Any;
    fn equals(&self, other: &dyn ErasedPackedPayload) -> bool;
}

impl<T> ErasedPackedPayload for T
where
    T: Any + Clone + Eq + std::fmt::Debug + Send + Sync,
{
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn equals(&self, other: &dyn ErasedPackedPayload) -> bool {
        other.as_any().downcast_ref::<T>() == Some(self)
    }
}

impl PackedPayload {
    /// Erase a concrete packed payload while preserving its value equality.
    pub fn new<T>(payload: T) -> Self
    where
        T: Any + Clone + Eq + std::fmt::Debug + Send + Sync,
    {
        Self(Arc::new(payload))
    }

    /// Read a concrete payload of the expected type.
    pub fn downcast_ref<T: Any>(&self) -> Option<&T> {
        self.0.as_any().downcast_ref()
    }
}

impl std::fmt::Debug for PackedPayload {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.0.fmt(f)
    }
}

impl PartialEq for PackedPayload {
    fn eq(&self, other: &Self) -> bool {
        self.0.equals(other.0.as_ref())
    }
}

impl Eq for PackedPayload {}

/// The stop a cancelled evaluation of a state's findings carries:
/// `cancelled`/`caller-cancelled`, the cause of a cancelled run (FR-101).
pub const CANCELLED_STOP: ExpansionStop = ExpansionStop {
    allocation_requested: None,
    cause: CANCELLED_CAUSE,
    limit: None,
};

/// What [`TransitionSystem::successors`] returns: an [`Expansion`] or an
/// [`ExpansionStop`].
type ExpansionResult<T, S, F> = Result<Expansion<T, S, F>, ExpansionStop>;

/// Caller-raisable resource limits on one exploration run (ADR-014 B-5,
/// FR-255). The search horizon is `explore_request`'s `max_depth`, never a
/// member of this type.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExplorationLimits {
    /// Greatest number of distinct discovered states, by key equality.
    /// Setting `explore.states`.
    pub max_states: usize,
    /// Greatest number of transitions explored, counting every edge the
    /// engine looks at, including ones that coalesce into an already-known
    /// state. Setting `explore.transitions`.
    pub max_transitions: usize,
}

impl Default for ExplorationLimits {
    /// FR-255's published defaults: `max_states` 10,000,000 and
    /// `max_transitions` 100,000,000.
    fn default() -> Self {
        Self {
            max_states: 10_000_000,
            max_transitions: 100_000_000,
        }
    }
}

impl ExplorationLimits {
    /// These limits with `explore.states` set to `bound`.
    #[must_use]
    pub const fn with_max_states(mut self, bound: usize) -> Self {
        self.max_states = bound;
        self
    }

    /// These limits with `explore.transitions` set to `bound`.
    #[must_use]
    pub const fn with_max_transitions(mut self, bound: usize) -> Self {
        self.max_transitions = bound;
        self
    }
}

/// FR-255: the one mapping from each field to its setting.
impl SettingLimits for ExplorationLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let widen = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
        vec![
            (Setting::ExploreStates, widen(self.max_states)),
            (Setting::ExploreTransitions, widen(self.max_transitions)),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let bound = usize::try_from(bound).unwrap_or(usize::MAX);
        match setting {
            Setting::ExploreStates => self.max_states = bound,
            Setting::ExploreTransitions => self.max_transitions = bound,
            _ => return false,
        }
        true
    }
}

/// Aggregate counts for one exploration run, whatever stopped it.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Stats {
    /// Distinct states discovered.
    pub states: usize,
    /// Transitions explored.
    pub transitions: usize,
    /// Deepest state discovered.
    pub depth: usize,
}

/// The result of one exploration run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outcome {
    /// The frontier went empty: every reachable state was expanded.
    Exhaustive(Stats),
    /// Every reachable state below the `max_depth` horizon was expanded and
    /// the frontier holds only states at the horizon.
    BoundReached {
        /// Counts at the moment the run stopped.
        stats: Stats,
        /// The horizon the run used.
        depth: usize,
        /// The horizon states, in the order the run would have expanded
        /// them next.
        frontier: Frontier,
    },
    /// A resource limit stopped the run before the frontier went empty.
    Bounded {
        /// Counts at the moment the run stopped.
        stats: Stats,
        /// The unexpanded state keys, in the order the run would
        /// have expanded them next.
        frontier: Frontier,
        /// The limit that stopped the run, with its value.
        limit: Limit,
    },
    /// The poll callback requested cancellation before the frontier went
    /// empty.
    Cancelled {
        /// Counts at the moment the run stopped.
        stats: Stats,
        /// The unexpanded state keys, in the order the run would
        /// have expanded them next.
        frontier: Frontier,
        /// Always `CatalogCode::new("cancelled", "caller-cancelled")`
        /// (FR-101, ADR-014 TR-7).
        cause: CatalogCode,
    },
    /// The system returned an [`ExpansionStop`] for a state.
    Stopped {
        /// Counts at the moment the run stopped.
        stats: Stats,
        /// The state whose expansion stopped, then the queued states in
        /// next-expansion order.
        frontier: Frontier,
        /// The stop's cause.
        cause: CatalogCode,
    },
}

/// `Outcome::Cancelled`'s one cause (FR-101).
const CANCELLED_CAUSE: CatalogCode = CatalogCode::new("cancelled", "caller-cancelled");

impl Outcome {
    /// The ADR-013 O-16 category of this run (FR-097-AC-5): `Exhaustive` is
    /// success; `BoundReached` is inconclusive; `Bounded` and `Cancelled`
    /// are incomplete; `Stopped` takes its cause's category. A stopped run
    /// never reports success (FSpec FR-181).
    pub fn category(&self) -> Category {
        match self {
            Self::Exhaustive(_) => Category::Success,
            Self::BoundReached { .. } => Category::Inconclusive,
            Self::Bounded { .. } | Self::Cancelled { .. } => Category::Incomplete,
            Self::Stopped { cause, .. } => stop_category(cause),
        }
    }
}

/// The O-16 category of an expansion stop's cause: its exit category
/// (`exit_category_of`: an unsupported code is 21, and `resource_exhausted`,
/// an exhausted execution budget, is incomplete, ADR-014 B-2), and a code the
/// catalog does not define is an internal failure: the system stopped for a
/// reason the engine cannot classify.
fn stop_category(cause: &CatalogCode) -> Category {
    exit_category_of(cause).unwrap_or(Category::InternalFailure)
}

/// The result of one exploration run: its outcome and the findings of every
/// expanded state that had any, in expansion order (FR-101-AC-13).
#[derive(Clone, Debug)]
pub struct Exploration<F> {
    /// How the run ended.
    pub outcome: Outcome,
    /// One entry per expanded state with at least one finding.
    pub findings: Vec<StateFindings<F>>,
}

/// One queued, not-yet-expanded discovered state.
struct Queued<S> {
    // The payload moves into the admitted private slot when this parent
    // starts. Its key and position stay here until canonical commitment.
    state: Option<QueuedState<S>>,
    key: StateKey,
    depth: usize,
}

enum QueuedState<S> {
    Packed(PackedPayload),
    Original(S),
}

impl<S> QueuedState<S> {
    #[implements("FR-101-AC-21")]
    fn retain<System>(system: &System, state: S) -> Self
    where
        System: TransitionSystem<State = S>,
    {
        system
            .packed_state(&state)
            .map(Self::Packed)
            .unwrap_or_else(|| Self::Original(state))
    }

    #[implements("FR-101-AC-21")]
    fn with_restored<System, R>(
        &self,
        system: &System,
        use_state: impl FnOnce(&S) -> R,
    ) -> Result<R, ExpansionStop>
    where
        System: TransitionSystem<State = S>,
    {
        match self {
            Self::Packed(payload) => {
                let state = system.restore_packed_state(payload).unwrap_or_else(|| {
                    Err(ExpansionStop {
                        allocation_requested: None,
                        cause: CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        ),
                        limit: None,
                    })
                })?;
                Ok(use_state(&state))
            }
            Self::Original(state) => Ok(use_state(state)),
        }
    }
}

/// `head`, then every still-queued state's key, in queue order.
fn frontier_of<S>(head: StateKey, queue: &VecDeque<Queued<S>>) -> Frontier {
    std::iter::once(head)
        .chain(queue.iter().map(|item| item.key.clone()))
        .collect()
}

/// Explore `system` breadth-first, level by level, in FR-101's canonical
/// order, coalescing states only when their full key bytes are equal.
///
/// With `max_depth = Some(k)`, states at depth `>= k` are not expanded.
/// `poll` is called before each canonical parent is committed. Returning
/// `true` cancels the run before accepting any result from that parent.
/// Already-started private workers are drained without publishing their work.
///
/// `explore_request` is the public entry that calls this; a caller reaches
/// `explore` only through it, so the requires-bound check always runs first.
///
/// # Errors
///
/// The construction refusal or an encoding failure reached during the walk.
#[implements("FR-101-AC-13")]
pub(super) fn explore<S>(
    system: &S,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    order: SuccessorOrder<S::State>,
    workers: NonZeroUsize,
    poll: impl FnMut() -> bool,
) -> Result<Exploration<S::Finding>, NotSimulated>
where
    S: TransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
    S::Finding: Send,
{
    let mut admission = FrontierAdmission::new(workers);
    explore_with(
        system,
        limits,
        identity,
        max_depth,
        poll,
        |system, run, poll| {
            // A batch contains only parents from the same breadth-first level.
            // Their queue entries remain visible in canonical order throughout
            // speculation, even as ownership of the payloads moves to writers.
            let depth = run.queue.front().expect("ready parent").depth;
            let ready = run
                .queue
                .iter()
                .take(workers.get())
                .take_while(|parent| parent.depth == depth)
                .count();
            let descriptors = run
                .queue
                .iter_mut()
                .take(ready)
                .map(|parent| parent.state.take().expect("a queued parent starts once"));
            let parent_scratch = current_backend_scratch_headroom().unwrap_or(0);
            let window = match admission.reserve(
                run.committed_parents,
                parent_scratch,
                2 * std::mem::size_of::<Expansion<S::TransitionId, S::State, S::Finding>>(),
                0,
                descriptors,
            ) {
                Ok(window) => window,
                Err(stop) => return run.commit(system, Ok(Ok(Expanded::Stopped(stop)))),
            };
            let expand = |descriptor: &QueuedState<S::State>, scratch_bytes| {
                // An unexpected evaluator unwind is a fault of this parent,
                // not of the thread scope. Keep only its bounded typed stop;
                // a speculative panic payload cannot occupy another store.
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    descriptor.with_restored(system, |state| {
                        expand_under_scratch(system, state, identity, order, scratch_bytes)
                    })
                }))
                .unwrap_or_else(|_| {
                    Err(ExpansionStop {
                        allocation_requested: None,
                        cause: CatalogCode::new(
                            "runtime_invariant",
                            "established-invariant-broken",
                        ),
                        limit: None,
                    })
                })
            };
            if window.len() == 1 {
                let _close = window.close_on_exit();
                let writer = window.start_next().expect("reserved one parent");
                debug_assert_eq!(writer.ordinal(), run.committed_parents);
                let result = expand(writer.descriptor(), writer.scratch_bytes());
                assert!(writer.complete(result));
                let (ordinal, result) = window.take_next().expect("serial completion is ready");
                debug_assert_eq!(ordinal, run.committed_parents);
                return run.commit(system, result);
            }
            std::thread::scope(|scope| {
                let _close = window.close_on_exit();
                for position in 0..window.len() {
                    let writer = window.start_next().expect("reserved parent");
                    debug_assert_eq!(writer.ordinal(), run.committed_parents + position);
                    // A refused native thread start drops its writer. The
                    // abandoned slot is a physical fault at its own ordinal
                    // if the coordinator ever reaches it.
                    let _ = std::thread::Builder::new().spawn_scoped(scope, move || {
                        let result = expand(writer.descriptor(), writer.scratch_bytes());
                        let _ = writer.complete(result);
                    });
                }
                for position in 0..window.len() {
                    if position != 0 && poll() {
                        return Ok(Some(run.cancelled()));
                    }
                    let Some((ordinal, result)) = window.wait_next() else {
                        return run.commit(
                            system,
                            Ok(Ok(Expanded::Stopped(ExpansionStop {
                                allocation_requested: None,
                                cause: fsl_foundation::diagnostic::ALLOCATION_FAILED,
                                limit: None,
                            }))),
                        );
                    };
                    debug_assert_eq!(ordinal, run.committed_parents);
                    if let Some(outcome) = run.commit(system, result)? {
                        return Ok(Some(outcome));
                    }
                }
                Ok(None)
            })
        },
    )
}

type ParentExpansion<S> = Result<
    Result<
        Expanded<
            <S as TransitionSystem>::TransitionId,
            <S as TransitionSystem>::State,
            <S as TransitionSystem>::Finding,
        >,
        EncodingRefusal,
    >,
    ExpansionStop,
>;

/// The coordinator's committed breadth-first state. Workers never access it.
struct ExplorationRun<S: TransitionSystem> {
    queue: VecDeque<Queued<S::State>>,
    visited: StateKeySet,
    stats: Stats,
    limits: ExplorationLimits,
    committed_parents: usize,
    findings: Vec<StateFindings<S::Finding>>,
}

impl<S: TransitionSystem> ExplorationRun<S> {
    fn frontier(&self) -> Frontier {
        self.queue.iter().map(|parent| parent.key.clone()).collect()
    }

    fn cancelled(&self) -> Outcome {
        Outcome::Cancelled {
            stats: self.stats,
            frontier: self.frontier(),
            cause: CANCELLED_CAUSE,
        }
    }

    /// Accept a parent's canonical successor prefix. A distinct edge spends
    /// one transition even if its target is already known. Only the first
    /// committed discovery of a key queues the target. If a limit interrupts
    /// this parent its findings stay private and its key leads the frontier.
    fn commit(
        &mut self,
        system: &S,
        result: ParentExpansion<S>,
    ) -> Result<Option<Outcome>, NotSimulated> {
        let Queued { key, depth, .. } = self.queue.pop_front().expect("ready parent");
        let expanded = match result {
            Ok(result) => result?,
            Err(stop) => {
                return Ok(Some(Outcome::Stopped {
                    stats: self.stats,
                    frontier: frontier_of(key, &self.queue),
                    cause: stop.cause,
                }))
            }
        };
        let (successors, state_findings) = match expanded {
            Expanded::Successors {
                successors,
                findings,
            } => (successors, findings),
            Expanded::Stopped(stop) => {
                if let Some(requested) = stop.allocation_requested {
                    return Err(EncodingRefusal::Allocation { requested }.into());
                }
                return Ok(Some(Outcome::Stopped {
                    stats: self.stats,
                    frontier: frontier_of(key, &self.queue),
                    cause: stop.cause,
                }));
            }
        };
        for successor in successors {
            if self.stats.transitions >= self.limits.max_transitions {
                return Ok(Some(Outcome::Bounded {
                    stats: self.stats,
                    frontier: frontier_of(key, &self.queue),
                    limit: Limit::Transitions(self.limits.max_transitions),
                }));
            }
            self.stats.transitions += 1;
            if self.visited.contains(&successor.key) {
                continue;
            }
            if self.stats.states >= self.limits.max_states {
                let mut frontier = frontier_of(key, &self.queue);
                frontier.push(successor.key);
                return Ok(Some(Outcome::Bounded {
                    stats: self.stats,
                    frontier,
                    limit: Limit::States(self.limits.max_states),
                }));
            }
            self.visited.insert(successor.key.clone());
            self.stats.states += 1;
            let successor_depth = depth + 1;
            self.stats.depth = self.stats.depth.max(successor_depth);
            self.queue.push_back(Queued {
                state: Some(QueuedState::retain(system, successor.state)),
                key: successor.key,
                depth: successor_depth,
            });
        }
        if let Ok(state_findings) = fsl_foundation::NonEmptyVec::try_from_vec(state_findings) {
            self.findings.push(StateFindings {
                state: key,
                depth,
                findings: state_findings,
            });
        }
        self.committed_parents += 1;
        Ok(None)
    }
}

fn explore_with<S: TransitionSystem>(
    system: &S,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    mut poll: impl FnMut() -> bool,
    mut expand_batch: impl FnMut(
        &S,
        &mut ExplorationRun<S>,
        &mut dyn FnMut() -> bool,
    ) -> Result<Option<Outcome>, NotSimulated>,
) -> Result<Exploration<S::Finding>, NotSimulated> {
    let states = system
        .try_initial()
        .map_err(|error| NotSimulated::initial(error.into()))?;
    let initial = sort_initial(system, identity, states)?;
    if initial.len() > limits.max_states {
        let frontier: Frontier = initial.iter().map(|item| item.key.clone()).collect();
        return Ok(Exploration {
            outcome: Outcome::Bounded {
                stats: Stats {
                    states: limits.max_states,
                    transitions: 0,
                    depth: 0,
                },
                frontier,
                limit: Limit::States(limits.max_states),
            },
            findings: Vec::new(),
        });
    }

    let mut visited = StateKeySet::default();
    for item in &initial {
        visited.insert(item.key.clone());
    }
    let queue: VecDeque<Queued<S::State>> = initial
        .into_iter()
        .map(|item| Queued {
            state: Some(QueuedState::retain(system, item.state)),
            key: item.key,
            depth: 0,
        })
        .collect();
    let mut run = ExplorationRun {
        stats: Stats {
            states: queue.len(),
            transitions: 0,
            depth: 0,
        },
        queue,
        visited,
        limits,
        committed_parents: 0,
        findings: Vec::new(),
    };

    let outcome = loop {
        let Some(parent) = run.queue.front() else {
            break Outcome::Exhaustive(run.stats);
        };
        // Breadth-first order queues every state below the horizon before
        // the first state at it, so the first horizon state popped means
        // every state below it is expanded and the queue holds only
        // horizon states.
        if let Some(horizon) = max_depth.filter(|horizon| parent.depth >= *horizon) {
            break Outcome::BoundReached {
                stats: run.stats,
                depth: horizon,
                frontier: run.frontier(),
            };
        }
        if poll() {
            break run.cancelled();
        }
        if let Some(outcome) = expand_batch(system, &mut run, &mut poll)? {
            break outcome;
        }
    };

    Ok(Exploration {
        outcome,
        findings: run.findings,
    })
}

/// Explore `system`, first refusing an unbounded `domains` request before any
/// `TransitionSystem` method is called (FR-101).
///
/// `max_depth` is the search horizon: `Some(k)` expands no state at depth
/// `>= k` and reports `Outcome::BoundReached` when it is the only thing that
/// stopped the run; `None` sets no horizon.
///
/// `explore` and `Sampler` stay `pub(crate)`; this and `sample_request` are
/// the only entries that explore or sample, so no caller skips the
/// requires-bound check.
///
/// # Errors
///
/// [`NotSimulated::RequiresBound`] when `domains` has an unbounded domain
/// under the ADR-014 §4 extent rule; [`NotSimulated::Extent`] when
/// `classify_extent` itself stops at a stage limit or an internal fault;
/// [`NotSimulated::KeyEncoding`] when a state or transition identity reached
/// during the walk has no RFC 8785 encoding, or
/// [`NotSimulated::ProtocolInitial`] when an initial state fails to settle. Never
/// [`NotSimulated::GeneratorMismatch`] or [`NotSimulated::EmptyInitial`].
#[allow(
    clippy::too_many_arguments,
    reason = "FR-101 pins this exact signature; the parameters are the request's own fields, not an accretion of unrelated flags"
)]
pub fn explore_request<S: TransitionSystem, R: Root>(
    system: &S,
    domains: &[R],
    types: &TypeEnvironment,
    position_limit: u64,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    poll: impl FnMut() -> bool,
) -> Result<Exploration<S::Finding>, NotSimulated> {
    check_requires_bound(domains, types, position_limit)?;
    explore_with(
        system,
        limits,
        identity,
        max_depth,
        poll,
        |system, run, _| {
            let state = run
                .queue
                .front_mut()
                .expect("ready parent")
                .state
                .take()
                .expect("a queued parent starts once");
            let result = state.with_restored(system, |state| {
                crate::simulation::order::expand(system, state, identity)
            });
            run.commit(system, result)
        },
    )
}

#[cfg(test)]
mod stop_category_tests {
    use super::stop_category;
    use filament_semantic_value::catalog::{CatalogCode, Category};
    use ix_trace_rs::trace;

    /// FR-101-AC-12: a stop for an unavailable observation or an incomplete
    /// population is incomplete, as is a stop at a work budget; a refusal
    /// code is not.
    #[trace("TC-474", "FR-101-AC-12")]
    #[test]
    fn a_stop_for_missing_evidence_or_a_budget_is_incomplete() {
        for code in [
            "unavailable_observation",
            "incomplete_population",
            "resource_exhausted",
        ] {
            assert_eq!(
                stop_category(&CatalogCode::new(code, "x")),
                Category::Incomplete,
                "{code}"
            );
        }
        assert_eq!(
            stop_category(&CatalogCode::new("wrong_snapshot", "x")),
            Category::Refusal
        );
    }

    /// FR-285-AC-1: a stop whose cause is an unsupported code (such as
    /// `unsupported_construct`, a write to a collection) is category
    /// `unsupported`, exit 21, not the record map's `Refusal` (20).
    #[trace("TC-769", "FR-285-AC-1")]
    #[test]
    fn a_stop_for_an_unsupported_code_is_unsupported_exit_21() {
        for code in [
            "unsupported_construct",
            "unsupported_projection",
            "unknown_required_feature",
        ] {
            let category = stop_category(&CatalogCode::new(code, "x"));
            assert_eq!(category, Category::Unsupported, "{code}");
            assert_eq!(category.exit_code(), 21, "{code}");
        }
    }
}

#[cfg(test)]
mod packed_queue_tests {
    use std::convert::Infallible;
    use std::num::NonZeroUsize;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::{
        explore, ExplorationLimits, Limit, Outcome, PackedPayload, Stats, TransitionSystem,
    };
    use crate::simulation::order::SuccessorOrder;
    use crate::simulation::trace::replay_under;
    use crate::simulation::{Expansion, ExpansionStop, SimulationTraceStep, Trace};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use ix_trace_rs::trace;

    static RESTORES: AtomicUsize = AtomicUsize::new(0);

    struct Chain {
        packed: bool,
    }

    struct RepeatedEdges {
        distinct: bool,
    }

    impl TransitionSystem for RepeatedEdges {
        type State = u64;
        type TransitionId = u64;
        type Key = u64;
        type Finding = ();
        type InitialError = Infallible;

        fn initial_iter(
            &self,
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(0))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            state: &Self::State,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            let mut successors = Vec::new();
            if *state == 0 {
                if self.distinct {
                    successors.push((2, 1));
                }
                successors.extend([(1, 1), (1, 1)]);
            }
            Ok(Expansion {
                successors,
                findings: Vec::new(),
            })
        }

        fn successors_with_scratch(
            &self,
            state: &Self::State,
            scratch_bytes: usize,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            // This fixture has a closed upper bound of three inline pairs.
            // Refuse before constructing its output vector.
            let needed = std::mem::size_of::<Expansion<u64, u64, ()>>()
                + 3 * std::mem::size_of::<(u64, u64)>() * 2;
            if needed > scratch_bytes {
                return Err(ExpansionStop::allocation(needed));
            }
            self.successors(state)
        }

        fn successor_scratch_bytes(&self, _: &u64, _: &u64) -> Option<usize> {
            Some(std::mem::size_of::<(u64, u64)>())
        }

        fn state_key_with_scratch(
            &self,
            state: &u64,
            identity: IdentityLimits,
            scratch_bytes: usize,
        ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal>
        {
            let bytes =
                crate::simulation::order::bounded_canonical_bytes(state, identity, scratch_bytes)?;
            let extra = bytes.capacity();
            crate::simulation::order::KeyScratch::new(scratch_bytes.saturating_sub(extra))
                .state_key(bytes)
        }
    }

    #[trace("FR-101-AC-5", "FR-101-AC-7", "FSpec-FR-181-AC-16")]
    #[test]
    fn duplicate_successor_does_not_spend_a_transition() {
        let identity = IdentityLimits::default();
        let run = |distinct| {
            explore(
                &RepeatedEdges { distinct },
                ExplorationLimits::default().with_max_transitions(1),
                identity,
                None,
                SuccessorOrder::plain(),
                NonZeroUsize::MIN,
                || false,
            )
            .expect("the system is encodable")
            .outcome
        };
        let stats = Stats {
            states: 2,
            transitions: 1,
            depth: 1,
        };
        let repeated = RepeatedEdges { distinct: false };
        let key = |state| {
            repeated
                .encoded_state_key(&state, identity)
                .expect("state key")
        };
        let bounded = Outcome::Bounded {
            stats,
            frontier: vec![key(0), key(1)],
            limit: Limit::Transitions(1),
        };
        assert_eq!(run(false), Outcome::Exhaustive(stats));
        assert_eq!(run(true), bounded);

        let inconsistent = explore(
            &repeated,
            ExplorationLimits::default().with_max_transitions(1),
            identity,
            None,
            SuccessorOrder::checking(|_, _| false),
            NonZeroUsize::MIN,
            || false,
        )
        .expect("keys are encodable");
        assert_eq!(
            inconsistent.outcome,
            Outcome::Stopped {
                stats: Stats {
                    states: 1,
                    transitions: 0,
                    depth: 0
                },
                frontier: vec![key(0)],
                cause: filament_semantic_value::catalog::CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                ),
            }
        );

        let trace_with_ordinal = |ordinal| Trace {
            initial: key(0),
            steps: vec![SimulationTraceStep {
                transition: 1,
                ordinal,
                key: key(1),
            }],
            findings: Vec::new(),
            provenance: None,
        };
        let replay = |ordinal| {
            replay_under(
                &repeated,
                &trace_with_ordinal(ordinal),
                identity,
                SuccessorOrder::plain(),
                |_, _| Ok::<_, Infallible>(true),
            )
        };
        assert!(replay(0).is_ok());
        assert!(matches!(
            replay(1),
            Err(crate::simulation::ReplayWithError::Replay(
                crate::simulation::ReplayError::MissingTransition {
                    step: 0,
                    transition: 1,
                }
            ))
        ));
    }

    impl TransitionSystem for Chain {
        type State = u64;
        type TransitionId = u64;
        type Key = u64;
        type Finding = ();
        type InitialError = Infallible;

        fn initial_iter(
            &self,
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(0))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn packed_state(&self, state: &Self::State) -> Option<PackedPayload> {
            self.packed.then(|| PackedPayload::new(*state))
        }

        fn restore_packed_state(
            &self,
            payload: &PackedPayload,
        ) -> Option<Result<Self::State, ExpansionStop>> {
            let state = *payload.downcast_ref::<u64>()?;
            RESTORES.fetch_add(1, Ordering::Relaxed);
            Some(Ok(state))
        }

        fn successors(
            &self,
            state: &Self::State,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            Ok(Expansion {
                successors: (*state < 2)
                    .then_some((*state, *state + 1))
                    .into_iter()
                    .collect(),
                findings: Vec::new(),
            })
        }

        fn successors_with_scratch(
            &self,
            state: &u64,
            scratch_bytes: usize,
        ) -> Result<Expansion<u64, u64, ()>, ExpansionStop> {
            let needed = std::mem::size_of::<Expansion<u64, u64, ()>>()
                + 2 * std::mem::size_of::<(u64, u64)>();
            if needed > scratch_bytes {
                return Err(ExpansionStop::allocation(needed));
            }
            self.successors(state)
        }

        fn successor_scratch_bytes(&self, _: &u64, _: &u64) -> Option<usize> {
            Some(std::mem::size_of::<(u64, u64)>())
        }

        fn state_key_with_scratch(
            &self,
            state: &u64,
            identity: IdentityLimits,
            scratch_bytes: usize,
        ) -> Result<crate::simulation::StateKey, fsl_foundation::diagnostic::EncodingRefusal>
        {
            let bytes =
                crate::simulation::order::bounded_canonical_bytes(state, identity, scratch_bytes)?;
            let extra = bytes.capacity();
            crate::simulation::order::KeyScratch::new(scratch_bytes.saturating_sub(extra))
                .state_key(bytes)
        }
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn packed_queue_restoration_preserves_exploration_results() {
        let limits = ExplorationLimits {
            max_states: 8,
            max_transitions: 8,
        };
        RESTORES.store(0, Ordering::Relaxed);
        let packed = explore(
            &Chain { packed: true },
            limits,
            IdentityLimits::default(),
            None,
            SuccessorOrder::plain(),
            NonZeroUsize::MIN,
            || false,
        )
        .expect("packed run explores");
        assert_eq!(RESTORES.load(Ordering::Relaxed), 3);
        let original = explore(
            &Chain { packed: false },
            limits,
            IdentityLimits::default(),
            None,
            SuccessorOrder::plain(),
            NonZeroUsize::MIN,
            || false,
        )
        .expect("ordinary run explores");
        assert_eq!(
            packed.outcome,
            Outcome::Exhaustive(Stats {
                states: 3,
                transitions: 2,
                depth: 2,
            })
        );
        assert_eq!(packed.outcome, original.outcome);
        assert_eq!(packed.findings.len(), original.findings.len());
        for (packed, original) in packed.findings.iter().zip(&original.findings) {
            assert_eq!(packed.state, original.state);
            assert_eq!(packed.depth, original.depth);
            assert_eq!(packed.findings, original.findings);
        }
    }
}

#[cfg(test)]
mod parallel_prefix_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::convert::Infallible;
    use std::mem::size_of;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::mpsc::{channel, Receiver, Sender};
    use std::sync::Mutex;
    use std::time::Duration;

    // The second component identifies the parent that provided a state. It
    // is intentionally absent from the canonical key so that two parents
    // can propose different provenance for the same discovered state.
    type RaceState = (u64, u64);

    struct RacingParents {
        handoff: Option<(Sender<()>, Mutex<Receiver<()>>)>,
        started: AtomicUsize,
        early_stop: bool,
        late_fault: LateFault,
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum LateFault {
        Stop,
        Encoding,
        Panic,
    }

    const FIRST_STOP: CatalogCode =
        CatalogCode::new("resource_exhausted", "insufficient-next-charge");
    const LATER_STOP: CatalogCode =
        CatalogCode::new("runtime_invariant", "established-invariant-broken");

    impl TransitionSystem for RacingParents {
        type State = RaceState;
        type Key = u64;
        type TransitionId = u64;
        type Finding = u64;
        type InitialError = Infallible;

        fn initial_iter(&self) -> impl Iterator<Item = Result<RaceState, Infallible>> + '_ {
            [Ok((1, 1)), Ok((0, 0))].into_iter()
        }

        fn key(&self, state: &RaceState) -> u64 {
            state.0
        }

        fn successors(&self, state: &RaceState) -> ExpansionResult<u64, RaceState, u64> {
            self.started.fetch_or(1 << state.0, Ordering::Relaxed);
            let successors = match state.0 {
                0 => {
                    if let Some((_, wait)) = &self.handoff {
                        wait.lock()
                            .expect("handoff lock")
                            .recv_timeout(Duration::from_secs(10))
                            .expect("second parent started");
                    }
                    vec![(3, (3, 0)), (1, (2, 0)), (1, (2, 0)), (2, (2, 0))]
                }
                1 => {
                    if let Some((notify, _)) = &self.handoff {
                        notify.send(()).expect("first parent awaits second");
                    }
                    vec![(1, (4, 1)), (0, (2, 1))]
                }
                2 => Vec::new(),
                3 if !self.early_stop => Vec::new(),
                3 => {
                    if self.late_fault != LateFault::Stop {
                        if let Some((_, wait)) = &self.handoff {
                            wait.lock()
                                .expect("handoff lock")
                                .recv_timeout(Duration::from_secs(10))
                                .expect("later fault evaluated before first stop");
                        }
                    }
                    return Err(ExpansionStop {
                        allocation_requested: None,
                        cause: FIRST_STOP,
                        limit: None,
                    });
                }
                4 if self.late_fault == LateFault::Encoding => vec![(0, (5, 4))],
                4 if self.late_fault == LateFault::Panic => {
                    if let Some((notify, _)) = &self.handoff {
                        notify.send(()).expect("notify first stop");
                    }
                    panic!("injected later worker fault");
                }
                _ => {
                    return Err(ExpansionStop {
                        allocation_requested: None,
                        cause: LATER_STOP,
                        limit: None,
                    })
                }
            };
            Ok(Expansion {
                successors,
                findings: vec![state.1 + 10 * state.0],
            })
        }

        fn successors_with_scratch(
            &self,
            state: &RaceState,
            scratch_bytes: usize,
        ) -> ExpansionResult<u64, RaceState, u64> {
            let needed = size_of::<Expansion<u64, RaceState, u64>>()
                + 4 * size_of::<(u64, RaceState)>()
                + size_of::<u64>();
            if scratch_bytes < needed {
                return Err(ExpansionStop::allocation(needed));
            }
            self.successors(state)
        }

        fn successor_scratch_bytes(&self, _: &u64, _: &RaceState) -> Option<usize> {
            Some(size_of::<(u64, RaceState)>())
        }

        fn finding_scratch_bytes(&self, _: &u64) -> Option<usize> {
            Some(size_of::<u64>())
        }

        fn state_key_with_scratch(
            &self,
            state: &RaceState,
            identity: IdentityLimits,
            scratch_bytes: usize,
        ) -> Result<StateKey, EncodingRefusal> {
            if state.0 == 5 {
                if let Some((notify, _)) = &self.handoff {
                    notify.send(()).expect("notify first stop");
                }
                return Err(EncodingRefusal::NoEncoding(
                    "injected later identity refusal".to_owned(),
                ));
            }
            let bytes = crate::simulation::order::bounded_canonical_bytes(
                &state.0,
                identity,
                scratch_bytes,
            )?;
            let remaining = scratch_bytes.saturating_sub(bytes.capacity());
            crate::simulation::order::KeyScratch::new(remaining).state_key(bytes)
        }
    }

    fn key(value: u64) -> StateKey {
        crate::simulation::key::canonical_state_key(&value, IdentityLimits::default())
            .expect("test key")
    }

    fn run(
        workers: usize,
        limits: ExplorationLimits,
        cancel_at: Option<usize>,
    ) -> (Exploration<u64>, usize, usize) {
        let (result, started, polls) =
            run_with_fault(workers, limits, cancel_at, true, LateFault::Stop);
        (result.expect("test exploration"), started, polls)
    }

    fn run_with_fault(
        workers: usize,
        limits: ExplorationLimits,
        cancel_at: Option<usize>,
        early_stop: bool,
        late_fault: LateFault,
    ) -> (Result<Exploration<u64>, NotSimulated>, usize, usize) {
        let system = RacingParents {
            handoff: (workers > 1).then(|| {
                let (sender, receiver) = channel();
                (sender, Mutex::new(receiver))
            }),
            started: AtomicUsize::new(0),
            early_stop,
            late_fault,
        };
        let mut polls = 0;
        let result = explore(
            &system,
            limits,
            IdentityLimits::default(),
            None,
            SuccessorOrder::plain(),
            NonZeroUsize::new(workers).expect("positive workers"),
            || {
                polls += 1;
                cancel_at == Some(polls)
            },
        );
        (result, system.started.load(Ordering::Relaxed), polls)
    }

    fn assert_same_result(serial: &Exploration<u64>, parallel: &Exploration<u64>) {
        assert_eq!(parallel.outcome, serial.outcome);
        assert_eq!(parallel.findings.len(), serial.findings.len());
        for (parallel, serial) in parallel.findings.iter().zip(&serial.findings) {
            assert_eq!(parallel.state, serial.state);
            assert_eq!(parallel.depth, serial.depth);
            assert_eq!(parallel.findings, serial.findings);
        }
    }

    #[trace("FR-101-AC-16", "FR-101-AC-18")]
    #[test]
    fn canonical_prefix_discards_later_results_at_limit_and_cancel() {
        let limits = ExplorationLimits::default().with_max_transitions(2);
        let (serial, _, serial_polls) = run(1, limits, None);
        let (parallel, started, polls) = run(4, limits, None);
        assert_eq!(started, 0b11, "later parent actually started");
        assert_eq!(polls, serial_polls);
        assert_same_result(&serial, &parallel);
        assert_eq!(
            parallel.outcome,
            Outcome::Bounded {
                stats: Stats {
                    states: 3,
                    transitions: 2,
                    depth: 1
                },
                frontier: vec![key(0), key(1), key(2)],
                limit: Limit::Transitions(2),
            }
        );
        assert!(parallel.findings.is_empty());

        let limits = ExplorationLimits::default();
        let (serial, _, serial_polls) = run(1, limits, Some(2));
        let (parallel, started, polls) = run(4, limits, Some(2));
        assert_eq!(started, 0b11);
        assert_eq!(polls, serial_polls);
        assert_same_result(&serial, &parallel);
        assert_eq!(
            parallel.outcome,
            Outcome::Cancelled {
                stats: Stats {
                    states: 4,
                    transitions: 3,
                    depth: 1
                },
                frontier: vec![key(1), key(2), key(3)],
                cause: CANCELLED_CAUSE,
            }
        );
        assert_eq!(parallel.findings.len(), 1);
        assert_eq!(parallel.findings[0].state, key(0));
    }

    #[trace("FR-101-AC-16", "FR-101-AC-18")]
    #[test]
    fn competing_discoveries_and_first_stop_follow_canonical_order() {
        let limits = ExplorationLimits::default();
        let (serial, serial_started, serial_polls) = run(1, limits, None);
        let (parallel, started, polls) = run(4, limits, None);
        assert_eq!(serial_started, 0b01111);
        assert_eq!(started, 0b11111, "later stop was actually evaluated");
        assert_eq!(polls, serial_polls);
        assert_same_result(&serial, &parallel);
        assert_eq!(
            parallel.outcome,
            Outcome::Stopped {
                stats: Stats {
                    states: 5,
                    transitions: 5,
                    depth: 1
                },
                frontier: vec![key(3), key(4)],
                cause: FIRST_STOP,
            }
        );
        assert_eq!(parallel.findings.len(), 3);
        // The target of both parents is expanded from parent zero's payload,
        // even though parent one produces its candidate first.
        let shared = &parallel.findings[2];
        assert_eq!(shared.state, key(2));
        assert_eq!(shared.findings.first(), &20);
    }

    #[trace("FR-101-AC-6", "FR-101-AC-16", "FR-101-AC-18")]
    #[test]
    fn late_encoding_and_worker_faults_cannot_replace_the_earlier_cutoff() {
        let limits = ExplorationLimits::default();
        for fault in [LateFault::Encoding, LateFault::Panic] {
            for cancel_at in [None, Some(4)] {
                let (serial, started, polls) = run_with_fault(1, limits, cancel_at, true, fault);
                assert_eq!(
                    started,
                    if cancel_at.is_some() {
                        0b00111
                    } else {
                        0b01111
                    }
                );
                let (parallel, started, parallel_polls) =
                    run_with_fault(4, limits, cancel_at, true, fault);
                assert_eq!(started, 0b11111, "later fault really ran");
                assert_eq!(parallel_polls, polls);
                let serial = serial.expect("canonical cutoff precedes fault");
                let parallel = parallel.expect("late fault never crossed cutoff");
                assert_same_result(&serial, &parallel);
                assert_eq!(parallel.findings.len(), 3);
                let stats = Stats {
                    states: 5,
                    transitions: 5,
                    depth: 1,
                };
                let frontier = vec![key(3), key(4)];
                let expected = if cancel_at.is_some() {
                    Outcome::Cancelled {
                        stats,
                        frontier,
                        cause: CANCELLED_CAUSE,
                    }
                } else {
                    Outcome::Stopped {
                        stats,
                        frontier,
                        cause: FIRST_STOP,
                    }
                };
                assert_eq!(parallel.outcome, expected);
            }
        }
    }

    #[trace("FR-101-AC-16", "FR-101-AC-18")]
    #[test]
    fn fault_is_observed_if_the_canonical_cursor_reaches_it() {
        let limits = ExplorationLimits::default();
        let (serial, _, _) = run_with_fault(1, limits, None, false, LateFault::Encoding);
        let (parallel, _, _) = run_with_fault(4, limits, None, false, LateFault::Encoding);
        let expected = NotSimulated::KeyEncoding(EncodingRefusal::NoEncoding(
            "injected later identity refusal".to_owned(),
        ));
        assert_eq!(
            serial.expect_err("the refused successor key is reached"),
            expected
        );
        assert_eq!(parallel.expect_err("same canonical key refusal"), expected);
        let (serial, _, _) = run_with_fault(1, limits, None, false, LateFault::Panic);
        let (parallel, _, _) = run_with_fault(4, limits, None, false, LateFault::Panic);
        let serial = serial.expect("worker fault becomes a typed stop");
        let parallel = parallel.expect("worker fault becomes a typed stop");
        assert_same_result(&serial, &parallel);
        assert_eq!(
            parallel.outcome,
            Outcome::Stopped {
                stats: Stats {
                    states: 5,
                    transitions: 5,
                    depth: 1
                },
                frontier: vec![key(4)],
                cause: LATER_STOP,
            }
        );
        assert_eq!(parallel.findings.len(), 4);
    }
}
