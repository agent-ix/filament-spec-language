// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic breadth-first exploration of a caller-supplied transition
//! system, in FR-101's canonical order.

use std::any::Any;
use std::collections::VecDeque;
use std::sync::Arc;

use filament_canonical::Encode;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::diagnostic::exit_category_of;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::simulation::expansion::{Expansion, ExpansionStop, StateFindings};
use crate::simulation::footprint::Footprint;
use crate::simulation::frontier::{Frontier, Limit};
use crate::simulation::key::{StateKey, StateKeyError, StateKeySet};
use crate::simulation::not_simulated::{check_requires_bound, NotSimulated, Root};
use crate::simulation::order::{expand, sort_initial, Expanded};
use crate::simulation::reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryGroup,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::{Setting, SettingLimits};

/// The initial states of a transition system, pulled one at a time.
///
/// Building an initial state can evaluate (a protocol runs its `start`
/// block), so each pull takes the route's context rather than the stream
/// holding it: a caller can expand between pulls.
pub trait InitialStream<S, E> {
    /// The next initial state, or its construction failure.
    fn next_with(&mut self, ctx: &mut EvalContext<'_>) -> Option<Result<S, E>>;
}

/// An [`InitialStream`] over states that need no evaluation to build.
pub struct Plain<I>(pub I);

impl<S, E, I: Iterator<Item = Result<S, E>>> InitialStream<S, E> for Plain<I> {
    fn next_with(&mut self, _: &mut EvalContext<'_>) -> Option<Result<S, E>> {
        self.0.next()
    }
}

/// An [`InitialStream`] that builds each state from the next item of a source
/// iterator, with the route's context.
pub struct Staged<I, F> {
    /// The recipes, in declaration order.
    pub source: I,
    /// Builds the state of one recipe.
    pub build: F,
}

impl<S, E, I, F> InitialStream<S, E> for Staged<I, F>
where
    I: Iterator,
    F: FnMut(I::Item, &mut EvalContext<'_>) -> Result<S, E>,
{
    fn next_with(&mut self, ctx: &mut EvalContext<'_>) -> Option<Result<S, E>> {
        let item = self.source.next()?;
        Some((self.build)(item, ctx))
    }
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
    fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_;

    /// Collect all initial states and report the first construction failure.
    ///
    /// # Errors
    ///
    /// The first error yielded by [`Self::initial_iter`].
    fn try_initial(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Self::State>, Self::InitialError> {
        let mut stream = self.initial_iter();
        let mut states = Vec::new();
        while let Some(state) = stream.next_with(ctx) {
            states.push(state?);
        }
        Ok(states)
    }

    /// Collect all initial states of an infallible system in declaration order.
    fn initial(&self, ctx: &mut EvalContext<'_>) -> Vec<Self::State>
    where
        Self: TransitionSystem<InitialError = std::convert::Infallible>,
    {
        let mut stream = self.initial_iter();
        let mut states = Vec::new();
        while let Some(state) = stream.next_with(ctx) {
            states.push(state.unwrap_or_else(|never| match never {}));
        }
        states
    }

    /// The typed canonical view of `state`'s full state key. Two states are
    /// the same state to the engine exactly when their encoded key bytes are
    /// equal.
    fn key(&self, state: &Self::State) -> Self::Key;

    /// Whether two successors with equal transition and state keys also
    /// agree in the payload this system's execution route needs. A system
    /// whose keys account for all of it needs no extra check.
    fn same_successor_payload(&self, _left: &Self::State, _right: &Self::State) -> bool {
        true
    }

    /// A compact immutable payload for a retained model-check state, when the
    /// system can reconstruct it from typed packed data or canonical bytes.
    /// Opaque transition systems keep the engine's ordinary state representation.
    ///
    /// # Errors
    /// The stop of a packing computation bounded by `ctx`.
    fn packed_state(
        &self,
        _state: &Self::State,
        _ctx: &EvalContext<'_>,
    ) -> Result<Option<PackedPayload>, ExpansionStop> {
        Ok(None)
    }

    /// Restore a state previously returned by [`Self::packed_state`], its
    /// rebuilt values bounded by `ctx`.
    fn restore_packed_state(
        &self,
        _payload: &PackedPayload,
        _ctx: &EvalContext<'_>,
    ) -> Option<Result<Self::State, ExpansionStop>> {
        None
    }

    /// The canonical bytes of [`Self::key`], reusing an immutable identity
    /// when the system already holds it.
    ///
    /// # Errors
    /// An identity with no canonical encoding or beyond the caller's byte
    /// bound, or the kernel stop of its encoding under `ctx`.
    #[implements("FR-101-AC-2")]
    fn encoded_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        _ctx: &EvalContext<'_>,
    ) -> Result<StateKey, StateKeyError> {
        Ok(crate::simulation::key::canonical_state_key(
            &self.key(state),
            identity,
        )?)
    }

    /// The bytes identifying `state` in a checked-item search's visited set.
    /// A system whose states carry identities the checked item may not read
    /// quotients them here; the state itself, [`Self::key`] and every reported
    /// or replayed key stay concrete. By default this is
    /// [`Self::encoded_state_key`].
    ///
    /// # Errors
    /// An identity with no canonical encoding or beyond the caller's byte
    /// bound, or the kernel stop of its encoding under `ctx`.
    fn visited_state_key(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<StateKey, StateKeyError> {
        self.encoded_state_key(state, identity, ctx)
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
        ctx: &mut EvalContext<'_>,
    ) -> ExpansionResult<Self::TransitionId, Self::State, Self::Finding>;

    /// The reductions this system offers a model checker (ADR-021 EI-4,
    /// FR-159): exactly the hooks below it implements. Exploration and
    /// sampling never read it (ADR-021 RD-2).
    fn offered_reductions(&self) -> OfferedReductions {
        OfferedReductions::NONE
    }

    /// FR-152: the canonical representative of `state`'s orbit under
    /// `group`, with the permutation of `group` that maps `state` to it;
    /// `None` when the system does not offer symmetry.
    /// The representative is built under `ctx`'s bounds and builder storage.
    fn canonical(
        &self,
        _state: &Self::State,
        _group: &SymmetryGroup,
        _ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), ExpansionStop>> {
        None
    }

    /// Canonicalize under an explicit operation identity allowance.
    fn canonical_with_identity(
        &self,
        state: &Self::State,
        group: &SymmetryGroup,
        _identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Option<Result<(Self::State, Permutation), crate::simulation::model::ModelKeyExpansionError>>
    {
        self.canonical(state, group, ctx)
            .map(|result| result.map_err(Into::into))
    }

    /// FR-158: how the state constraint `constraint`, a checked clause name
    /// the caller resolved, reads at `state`; `None` when the system does
    /// not offer state constraints.
    fn holds_constraint(
        &self,
        _state: &Self::State,
        _constraint: &str,
        _ctx: &mut EvalContext<'_>,
    ) -> Option<Result<ConstraintValue, ExpansionStop>> {
        None
    }

    /// FR-162: the footprint of `transition`, a function of the transition
    /// identity alone (FR-155 "State-free"); `None` when the system does not
    /// offer partial-order reduction.
    fn footprint(
        &self,
        _transition: &Self::TransitionId,
        _ctx: &EvalContext<'_>,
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
        _ctx: &mut EvalContext<'_>,
    ) -> Option<Result<Vec<Self::Finding>, ExpansionStop>> {
        None
    }

    /// FR-634 "Invariant findings": the findings `state` reports when its
    /// evaluation for findings alone stopped with `stop` before deciding, a
    /// broken evaluation or the run's cancellation: each invariant it
    /// evaluates, undetermined with the stop as its typed cause. Empty for a
    /// system that offers no such evaluation.
    ///
    /// # Errors
    ///
    /// The stop of naming those findings under `ctx`: a stop here is the
    /// caller's to report, never an empty list.
    fn stopped_findings(
        &self,
        _state: &Self::State,
        _stop: ExpansionStop,
        _ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Self::Finding>, ExpansionStop> {
        Ok(Vec::new())
    }

    /// The findings a state whose expansion stopped carries: its findings
    /// evaluated alone, or [`Self::stopped_findings`] when that evaluation
    /// itself stopped. Empty for a system that offers no such evaluation.
    ///
    /// # Errors
    ///
    /// The stop of [`Self::stopped_findings`].
    fn findings_at_stop(
        &self,
        state: &Self::State,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<Self::Finding>, ExpansionStop> {
        match self.state_findings(state, ctx) {
            None => Ok(Vec::new()),
            Some(Ok(findings)) => Ok(findings),
            Some(Err(stop)) => self.stopped_findings(state, stop, ctx),
        }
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
    kernel: None,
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
    state: QueuedState<S>,
    key: StateKey,
    depth: usize,
}

enum QueuedState<S> {
    Packed(PackedPayload),
    Original(S),
}

impl<S> QueuedState<S> {
    #[implements("FR-101-AC-21")]
    fn retain<System>(
        system: &System,
        state: S,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionStop>
    where
        System: TransitionSystem<State = S>,
    {
        Ok(match system.packed_state(&state, ctx)? {
            Some(payload) => Self::Packed(payload),
            None => Self::Original(state),
        })
    }

    #[implements("FR-101-AC-21")]
    fn restore<System>(
        self,
        system: &System,
        ctx: &EvalContext<'_>,
    ) -> Result<S, ExpansionStop>
    where
        System: TransitionSystem<State = S>,
    {
        match self {
            Self::Packed(payload) => system.restore_packed_state(&payload, ctx).unwrap_or_else(|| {
                Err(ExpansionStop {
                    allocation_requested: None,
                    cause: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    limit: None,
                    kernel: None,
                })
            }),
            Self::Original(state) => Ok(state),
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
/// `poll` is called once per state the engine attempts to expand; returning
/// `true` cancels the run before that state is touched.
///
/// `explore_request` is the public entry that calls this; a caller reaches
/// `explore` only through it, so the requires-bound check always runs first.
///
/// # Errors
///
/// The construction refusal or an encoding failure reached during the walk.
#[implements("FR-101-AC-13")]
pub(crate) fn explore<S: TransitionSystem>(
    system: &S,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    mut poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Exploration<S::Finding>, NotSimulated> {
    let mut findings = Vec::new();
    let states = system
        .try_initial(ctx)
        .map_err(|error| NotSimulated::initial(error.into()))?;
    let initial = sort_initial(system, identity, states, ctx)?;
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
            findings,
        });
    }

    let mut visited = StateKeySet::default();
    for item in &initial {
        visited.insert(item.key.clone());
    }
    let discovered = initial.len();
    let mut queue: VecDeque<Queued<S::State>> = VecDeque::new();
    let mut pending = initial.into_iter();
    while let Some(item) = pending.next() {
        match QueuedState::retain(system, item.state, ctx) {
            Ok(state) => queue.push_back(Queued {
                state,
                key: item.key,
                depth: 0,
            }),
            Err(stop) => {
                let mut frontier: Frontier =
                    queue.iter().map(|queued| queued.key.clone()).collect();
                frontier.push(item.key);
                frontier.extend(pending.map(|rest| rest.key));
                return Ok(Exploration {
                    outcome: Outcome::Stopped {
                        stats: Stats {
                            states: discovered,
                            transitions: 0,
                            depth: 0,
                        },
                        frontier,
                        cause: stop.cause,
                    },
                    findings,
                });
            }
        }
    }
    let mut states = queue.len();
    let mut transitions = 0usize;
    let mut depth_reached = 0usize;

    let outcome = 'run: loop {
        let Some(Queued { state, key, depth }) = queue.pop_front() else {
            break Outcome::Exhaustive(Stats {
                states,
                transitions,
                depth: depth_reached,
            });
        };
        // Breadth-first order queues every state below the horizon before
        // the first state at it, so the first horizon state popped means
        // every state below it is expanded and the queue holds only
        // horizon states.
        if let Some(horizon) = max_depth.filter(|horizon| depth >= *horizon) {
            break Outcome::BoundReached {
                stats: Stats {
                    states,
                    transitions,
                    depth: depth_reached,
                },
                depth: horizon,
                frontier: frontier_of(key, &queue),
            };
        }
        if poll() {
            break Outcome::Cancelled {
                stats: Stats {
                    states,
                    transitions,
                    depth: depth_reached,
                },
                frontier: frontier_of(key, &queue),
                cause: CANCELLED_CAUSE,
            };
        }
        let state = match state.restore(system, ctx) {
            Ok(state) => state,
            Err(stop) => {
                break Outcome::Stopped {
                    stats: Stats {
                        states,
                        transitions,
                        depth: depth_reached,
                    },
                    frontier: frontier_of(key.clone(), &queue),
                    cause: stop.cause,
                };
            }
        };
        let (successors, state_findings) = match expand(system, &state, identity, ctx)? {
            Expanded::Successors {
                successors,
                findings,
            } => (successors, findings),
            Expanded::Stopped(stop) => {
                if let Some(requested) = stop.allocation_requested {
                    return Err(EncodingRefusal::Allocation { requested }.into());
                }
                break Outcome::Stopped {
                    stats: Stats {
                        states,
                        transitions,
                        depth: depth_reached,
                    },
                    frontier: frontier_of(key.clone(), &queue),
                    cause: stop.cause,
                };
            }
        };
        for successor in successors {
            if transitions >= limits.max_transitions {
                break 'run Outcome::Bounded {
                    stats: Stats {
                        states,
                        transitions,
                        depth: depth_reached,
                    },
                    frontier: frontier_of(key.clone(), &queue),
                    limit: Limit::Transitions(limits.max_transitions),
                };
            }
            transitions += 1;
            if visited.contains(&successor.key) {
                continue;
            }
            if states >= limits.max_states {
                let mut frontier = frontier_of(key.clone(), &queue);
                frontier.push(successor.key.clone());
                break 'run Outcome::Bounded {
                    stats: Stats {
                        states,
                        transitions,
                        depth: depth_reached,
                    },
                    frontier,
                    limit: Limit::States(limits.max_states),
                };
            }
            visited.insert(successor.key.clone());
            states += 1;
            let successor_depth = depth + 1;
            depth_reached = depth_reached.max(successor_depth);
            let state = match QueuedState::retain(system, successor.state, ctx) {
                Ok(state) => state,
                Err(stop) => {
                    let mut frontier = frontier_of(key.clone(), &queue);
                    frontier.push(successor.key);
                    break 'run Outcome::Stopped {
                        stats: Stats {
                            states,
                            transitions,
                            depth: depth_reached,
                        },
                        frontier,
                        cause: stop.cause,
                    };
                }
            };
            queue.push_back(Queued {
                state,
                key: successor.key,
                depth: successor_depth,
            });
        }
        // Recorded only once every successor is queued: a state a limit put
        // back in the frontier is unexpanded and has no entry.
        if let Ok(state_findings) = fsl_foundation::NonEmptyVec::try_from_vec(state_findings) {
            findings.push(StateFindings {
                state: key,
                depth,
                findings: state_findings,
            });
        }
    };

    Ok(Exploration { outcome, findings })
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
    ctx: &mut EvalContext<'_>,
) -> Result<Exploration<S::Finding>, NotSimulated> {
    check_requires_bound(domains, types, position_limit, ctx.bounds(), ctx.builder())?;
    explore(system, limits, identity, max_depth, poll, ctx)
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
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::{explore, ExplorationLimits, Outcome, PackedPayload, Stats, TransitionSystem};
    use crate::simulation::{Expansion, ExpansionStop};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use ix_trace_rs::trace;

    static RESTORES: AtomicUsize = AtomicUsize::new(0);

    struct Chain {
        packed: bool,
    }

    impl TransitionSystem for Chain {
        type State = u64;
        type TransitionId = u64;
        type Key = u64;
        type Finding = ();
        type InitialError = Infallible;

        fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn packed_state(
            &self,
            state: &Self::State,
            _ctx: &EvalContext<'_>,
        ) -> Result<Option<PackedPayload>, ExpansionStop> {
            Ok(self.packed.then(|| PackedPayload::new(*state)))
        }

        fn restore_packed_state(
            &self,
            payload: &PackedPayload,
            _ctx: &EvalContext<'_>,
        ) -> Option<Result<Self::State, ExpansionStop>> {
            let state = *payload.downcast_ref::<u64>()?;
            RESTORES.fetch_add(1, Ordering::Relaxed);
            Some(Ok(state))
        }

        fn successors(
            &self,
            state: &Self::State,
            _: &mut EvalContext<'_>,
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
    }

    struct Repeated {
        conflict: bool,
    }

    impl TransitionSystem for Repeated {
        type State = u64;
        type TransitionId = u64;
        type Key = u64;
        type Finding = ();
        type InitialError = Infallible;

        fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn same_successor_payload(&self, _: &Self::State, _: &Self::State) -> bool {
            !self.conflict
        }

        fn successors(
            &self,
            state: &Self::State,
            _: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            Ok(Expansion {
                successors: if *state == 0 {
                    vec![(7, 1), (7, 1)]
                } else {
                    Vec::new()
                },
                findings: Vec::new(),
            })
        }
    }

    #[trace("FR-101-AC-12", "FSpec-FR-181-AC-16")]
    #[test]
    fn duplicate_successors_with_disagreeing_payloads_stop_as_a_broken_invariant() {
        let bounds = crate::simulation::test_route::bounds();
        let run = |conflict| {
            explore(
                &Repeated { conflict },
                ExplorationLimits::default(),
                IdentityLimits::default(),
                None,
                || false,
                &mut crate::simulation::test_route::root(&bounds),
            )
            .expect("the system is encodable")
            .outcome
        };
        assert_eq!(
            run(false),
            Outcome::Exhaustive(Stats {
                states: 2,
                transitions: 1,
                depth: 1,
            })
        );
        let Outcome::Stopped { cause, .. } = run(true) else {
            panic!("a payload disagreement stops the run");
        };
        assert_eq!(
            cause,
            filament_semantic_value::catalog::CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            )
        );
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn packed_queue_restoration_preserves_exploration_results() {
        let limits = ExplorationLimits {
            max_states: 8,
            max_transitions: 8,
        };
        RESTORES.store(0, Ordering::Relaxed);
        let bounds = crate::simulation::test_route::bounds();
        let mut ctx = crate::simulation::test_route::root(&bounds);
        let packed = explore(
            &Chain { packed: true },
            limits,
            IdentityLimits::default(),
            None,
            || false,
            &mut ctx,
        )
        .expect("packed run explores");
        assert_eq!(RESTORES.load(Ordering::Relaxed), 3);
        let original = explore(
            &Chain { packed: false },
            limits,
            IdentityLimits::default(),
            None,
            || false,
            &mut ctx,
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
