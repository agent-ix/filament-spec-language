// SPDX-License-Identifier: AGPL-3.0-or-later
//! The traced runs a simulation item reports (FSL FR-634, FSpec FR-181):
//! a breadth-first enumeration that keeps its discovery tree, and the
//! coverage of a set of sampled traces.
//!
//! [`enumerate_request`] walks the same canonical order `explore_request`
//! walks (FR-101), coalescing equal state keys. Each explored state other
//! than an initial one keeps its *discovery edge*, the edge by which the
//! walk first reached it, so the discovery edges form a tree rooted at the
//! initial states, and the run's traces are the root-to-leaf paths of that
//! tree, one per leaf, in the leaves' discovery order. The tree is stored
//! once, each state by one shared key and each edge by the positions of its
//! two states and an interned transition identity; a trace is built from it
//! only when the caller asks for that leaf's path ([`Enumeration::path`]).
//!
//! Every stored state and stored edge reserves its bytes from the route's
//! builder budget before it is kept and holds them until the enumeration is
//! dropped, so a run whose store would outgrow the route's storage bound stops
//! `incomplete` naming the bound ([`EnumerationEnd::Refused`]).
//!
//! [`sampled_coverage`] re-walks sampled traces against the system that drew
//! them and counts what they visited. Both count coverage with one meaning:
//! the distinct state keys visited, the distinct (pre-state, transition
//! identity, post-state) edges traversed, and the distinct visited states at
//! which more than one successor was enabled.

use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use filament_exact::{length_amount, Stop, StorageBudget, StorageLease};
use filament_semantic_value::identity_limits::IdentityLimits;

use crate::context::EvalContext;
use crate::simulation::explore::{cancelled_stop, TransitionSystem};
use crate::simulation::key::{canonical_bytes, StateKey, StateKeyMap};
use crate::simulation::not_simulated::{check_requires_bound, NotSimulated, Root};
use crate::simulation::order::{expand, sorted_initial, Expanded, OrderedSuccessor};
use crate::simulation::trace::Trace;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

/// The bounds of one enumeration (FSpec FR-181), each a positive count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EnumerationBounds {
    /// The most distinct states the walk discovers.
    pub max_states: usize,
    /// The search horizon: no state at this depth is expanded.
    pub max_steps: usize,
    /// The longest canonical state key, in octets, the walk expands.
    pub max_state_key_bytes: u64,
}

/// [`enumerate_request`]'s inputs.
pub struct EnumerationRequest<'r, R: Root> {
    /// The requires-bound roots.
    pub domains: &'r [R],
    /// The type environment the roots are classified under.
    pub types: &'r TypeEnvironment,
    /// The requires-bound pre-check's position budget.
    pub position_limit: u64,
    /// The walk's bounds.
    pub bounds: EnumerationBounds,
    /// The identity limits states and transitions encode under.
    pub identity: IdentityLimits,
}

/// Why an enumeration ended.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EnumerationEnd {
    /// Every bounded behaviour was explored.
    Exhausted,
    /// `max_states` stopped the walk.
    MaxStates,
    /// The `max_steps` horizon left unexpanded states.
    MaxSteps,
    /// A reached state's key was longer than `max_state_key_bytes`; it is
    /// kept in the frontier by position (FSpec FR-181-AC-30).
    StateKeyLimit,
    /// The kernel refused the store's next reservation, or observed
    /// cancellation: the store would exceed the route's storage bound.
    Refused(Stop),
    /// The caller cancelled the walk.
    Cancelled,
    /// The system stopped an expansion with this cause and, when a
    /// caller-raisable budget ran out, that budget.
    Stopped(CatalogCode, Option<crate::simulation::ExpansionLimit>),
}

/// One discovered state: its key, whether that key is longer than the
/// walk's `max_state_key_bytes` (so no output carries it), its discovery
/// edge, its depth, and whether it has a child in the discovery tree.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Discovered<T, F> {
    /// The state's full canonical key, shared with the walk's index.
    pub key: Rc<StateKey>,
    /// Whether the key exceeds `max_state_key_bytes`.
    pub oversized: bool,
    /// The discovering state's position and the transition taken; `None`
    /// for an initial state.
    pub parent: Option<(usize, T)>,
    /// The number of discovery edges from its initial state.
    pub depth: usize,
    /// Whether some discovery edge leaves this state.
    pub has_child: bool,
    /// What the system found at this state, in its own order (FR-634
    /// "Invariant findings"). A state the walk left unexpanded is evaluated
    /// for its findings alone; an oversized state, or one whose evaluation
    /// stopped, has none.
    pub findings: Vec<F>,
}

/// One entry of the unexplored frontier: a state's position in
/// [`Enumeration::states`].
pub type FrontierPosition = usize;

/// The coverage counts of one run (FR-634 "Outputs").
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Coverage {
    /// The distinct state keys visited.
    pub states: usize,
    /// The distinct (pre-state, transition, post-state) edges traversed.
    pub transitions: usize,
    /// The distinct visited states with more than one enabled successor.
    pub choices: usize,
}

/// The result of one enumeration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Enumeration<T, F> {
    /// How the walk ended.
    pub end: EnumerationEnd,
    /// Every discovered state, in discovery order.
    pub states: Vec<Discovered<T, F>>,
    /// The unexplored states, in the order the walk would expand them next.
    pub frontier: Vec<FrontierPosition>,
    /// What the walk visited.
    pub coverage: Coverage,
}

impl<T, F> Enumeration<T, F> {
    /// The leaves of the discovery tree, in discovery order: one trace each.
    pub fn leaves(&self) -> impl Iterator<Item = FrontierPosition> + '_ {
        self.states
            .iter()
            .enumerate()
            .filter(|(_, state)| !state.has_child)
            .map(|(leaf, _)| leaf)
    }

    /// The trace ending at `leaf`: the positions of the states from its
    /// initial state to it and the transitions between them. Built on
    /// request, so a caller admits each trace before it exists.
    pub fn path(&self, leaf: FrontierPosition) -> (Vec<FrontierPosition>, Vec<&T>) {
        let mut positions = vec![leaf];
        let mut transitions = Vec::new();
        let mut at = leaf;
        while let Some((parent, transition)) = self.states.get(at).and_then(|s| s.parent.as_ref()) {
            positions.push(*parent);
            transitions.push(transition);
            at = *parent;
        }
        positions.reverse();
        transitions.reverse();
        (positions, transitions)
    }
}

/// Whether one expansion's successors hold more than one distinct
/// (transition identity, post-state) pair: a choice point.
fn is_choice<T, S>(
    successors: &[OrderedSuccessor<T, S>],
    identity: IdentityLimits,
) -> Result<bool, EncodingRefusal>
where
    T: filament_canonical::Encode,
{
    let mut first: Option<(StateKey, Vec<u8>)> = None;
    for successor in successors {
        let transition = canonical_bytes(&successor.transition, identity)?;
        match &first {
            Some((key, original_transition))
                if key != &successor.key || original_transition != &transition =>
            {
                return Ok(true);
            }
            Some(_) => {}
            None => first = Some((successor.key.clone(), transition)),
        }
    }
    Ok(false)
}

/// The walk's store: the discovered states, the index from key to
/// position, the interned transition identities and the traversed edges.
struct Store<T, F> {
    states: Vec<Discovered<T, F>>,
    known: HashMap<Rc<StateKey>, usize>,
    transitions: HashMap<Vec<u8>, usize>,
    edges: HashSet<(usize, usize, usize)>,
    /// The bytes the retained keys and edges reserved, released with the store.
    held: Option<StorageLease>,
}

impl<T, F> Store<T, F> {
    /// Keep `bytes` more of the store's storage, reserved before it grows.
    fn retain(&mut self, budget: &StorageBudget, bytes: u64) -> Result<(), Stop> {
        let lease = budget.reserve(bytes)?;
        match &mut self.held {
            Some(held) => {
                if let Err(unmerged) = held.merge(lease) {
                    drop(unmerged);
                }
            }
            None => self.held = Some(lease),
        }
        Ok(())
    }

    /// Record a newly reached state, reserving its retained key.
    fn discover(
        &mut self,
        ctx: &EvalContext<'_>,
        key: StateKey,
        oversized: bool,
        parent: Option<(usize, T)>,
        depth: usize,
    ) -> Result<usize, Stop> {
        ctx.bounds().poll()?;
        self.retain(ctx.builder(), length_amount(key.as_bytes().len()))?;
        let key = Rc::new(key);
        let position = self.states.len();
        if let Some((parent, _)) = &parent {
            if let Some(state) = self.states.get_mut(*parent) {
                state.has_child = true;
            }
        }
        self.known.insert(Rc::clone(&key), position);
        self.states.push(Discovered {
            key,
            oversized,
            parent,
            depth,
            has_child: false,
            findings: Vec::new(),
        });
        Ok(position)
    }

    /// Record the edge `pre --transition--> post`, reserving it once.
    fn edge(
        &mut self,
        ctx: &EvalContext<'_>,
        pre: usize,
        transition: Vec<u8>,
        post: usize,
    ) -> Result<(), Stop> {
        let next = self.transitions.len();
        let interned = *self.transitions.entry(transition).or_insert(next);
        if !self.edges.contains(&(pre, interned, post)) {
            let edge = length_amount(std::mem::size_of::<(usize, usize, usize)>());
            ctx.bounds().poll()?;
            self.retain(ctx.builder(), edge)?;
            self.edges.insert((pre, interned, post));
        }
        Ok(())
    }
}

/// Enumerate `system` breadth-first in FR-101's canonical order within
/// `request`'s bounds, keeping the discovery tree under `ctx`'s storage bound,
/// first refusing an unbounded `domains` request before any
/// `TransitionSystem` method is called. `poll` is called once per state the
/// walk attempts to expand; returning `true` cancels the walk before that
/// state is touched; it is also called before each state left unexpanded is
/// evaluated for its findings alone (FR-634 "Invariant findings").
///
/// # Errors
///
/// [`NotSimulated`] as `explore_request` returns it.
pub fn enumerate_request<S: TransitionSystem, R: Root>(
    system: &S,
    request: EnumerationRequest<'_, R>,
    mut poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> Result<Enumeration<S::TransitionId, S::Finding>, NotSimulated> {
    check_requires_bound(
        request.domains,
        request.types,
        request.position_limit,
        ctx.bounds(),
        ctx.builder(),
    )?;
    let bounds = request.bounds;
    let identity = request.identity;
    let oversized = |key: &StateKey| {
        !u64::try_from(key.as_bytes().len()).is_ok_and(|len| len <= bounds.max_state_key_bytes)
    };
    let mut store: Store<S::TransitionId, S::Finding> = Store {
        states: Vec::new(),
        known: HashMap::new(),
        transitions: HashMap::new(),
        edges: HashSet::new(),
        held: None,
    };
    let mut queue: VecDeque<(usize, S::State)> = VecDeque::new();
    let mut held: Vec<FrontierPosition> = Vec::new();
    let mut frontier = Vec::new();
    let mut choices = 0usize;
    let mut horizon: Option<(usize, S::State)> = None;
    let mut end = None;
    for initial in sorted_initial(system, identity, ctx)? {
        if store.states.len() >= bounds.max_states {
            end = Some(EnumerationEnd::MaxStates);
            break;
        }
        let big = oversized(&initial.key);
        let position = match store.discover(ctx, initial.key, big, None, 0) {
            Ok(position) => position,
            Err(stop) => {
                end = Some(EnumerationEnd::Refused(stop));
                break;
            }
        };
        if big {
            held.push(position);
        } else {
            queue.push_back((position, initial.state));
        }
    }
    while end.is_none() {
        let Some((position, state)) = queue.pop_front() else {
            break;
        };
        let depth = store.states.get(position).map_or(0, |state| state.depth);
        if depth >= bounds.max_steps {
            frontier.push(position);
            end = Some(EnumerationEnd::MaxSteps);
            horizon = Some((position, state));
            break;
        }
        if poll() {
            frontier.push(position);
            end = Some(EnumerationEnd::Cancelled);
            break;
        }
        if let Err(stop) = ctx.bounds().poll() {
            frontier.push(position);
            end = Some(EnumerationEnd::Refused(stop));
            break;
        }
        let successors = match expand(system, &state, identity, ctx).map_err(NotSimulated::from)? {
            Expanded::Successors {
                successors,
                findings,
            } => {
                if let Some(entry) = store.states.get_mut(position) {
                    entry.findings = findings;
                }
                successors
            }
            Expanded::Stopped(stop) => {
                if stop.allocation_requested().is_some() {
                    return Err(NotSimulated::native_construction(stop));
                }
                // FR-634 "Stopped expansion": the state's invariants are
                // still read, as a sampled trace's final state's are. When that
                // reading stops too, its stop is the one the walk reports.
                let stop = match system.findings_at_stop(&state, ctx) {
                    Ok(findings) => {
                        if let Some(entry) = store.states.get_mut(position) {
                            entry.findings = findings;
                        }
                        stop
                    }
                    Err(later) if later.allocation_requested().is_some() => {
                        return Err(NotSimulated::native_construction(later));
                    }
                    Err(later) => later,
                };
                frontier.push(position);
                end = Some(EnumerationEnd::Stopped(stop.catalog_code(), stop.limit()));
                break;
            }
        };
        if is_choice(&successors, identity).map_err(NotSimulated::from)? {
            choices += 1;
        }
        for successor in successors {
            let bytes =
                canonical_bytes(&successor.transition, identity).map_err(NotSimulated::from)?;
            if let Some(post) = store.known.get(&successor.key).copied() {
                if let Err(stop) = store.edge(ctx, position, bytes, post) {
                    end = Some(EnumerationEnd::Refused(stop));
                    break;
                }
                continue;
            }
            if store.states.len() >= bounds.max_states {
                end = Some(EnumerationEnd::MaxStates);
                break;
            }
            let big = oversized(&successor.key);
            let discovered = match store.discover(
                ctx,
                successor.key,
                big,
                Some((position, successor.transition)),
                depth + 1,
            ) {
                Ok(discovered) => discovered,
                Err(stop) => {
                    end = Some(EnumerationEnd::Refused(stop));
                    break;
                }
            };
            if let Err(stop) = store.edge(ctx, position, bytes, discovered) {
                end = Some(EnumerationEnd::Refused(stop));
                break;
            }
            if big {
                held.push(discovered);
            } else {
                queue.push_back((discovered, successor.state));
            }
        }
        if end.is_some() {
            frontier.push(position);
        }
    }
    // FR-634 "Invariant findings": the last state of a reported trace is
    // evaluated too, so each state the walk left unexpanded is evaluated for
    // its findings alone.
    if matches!(
        end,
        None | Some(EnumerationEnd::MaxSteps | EnumerationEnd::MaxStates)
    ) {
        for (at, state) in horizon.iter().chain(queue.iter()) {
            // Only the invariants are evaluated, under the route's own
            // bounds: no successor is computed or keyed, and nothing
            // here changes how the walk ended. An evaluation that stops, or
            // that the run's cancellation forestalls, reports each invariant
            // undetermined with that stop as its cause. Naming those findings
            // can stop in turn; that stop ends the walk, and the states not
            // yet evaluated keep no findings.
            let named = if poll() {
                Some(system.stopped_findings(state, cancelled_stop(), ctx))
            } else {
                match system.state_findings(state, ctx) {
                    None => None,
                    Some(Ok(findings)) => Some(Ok(findings)),
                    Some(Err(stop)) => Some(system.stopped_findings(state, stop, ctx)),
                }
            };
            let findings = match named {
                None => continue,
                Some(Ok(findings)) => findings,
                Some(Err(stop)) if stop.allocation_requested().is_some() => {
                    return Err(NotSimulated::native_construction(stop));
                }
                Some(Err(stop)) => {
                    end = Some(EnumerationEnd::Stopped(stop.catalog_code(), stop.limit()));
                    break;
                }
            };
            if let Some(entry) = store.states.get_mut(*at) {
                entry.findings = findings;
            }
        }
    }
    frontier.extend(queue.iter().map(|(at, _)| *at));
    frontier.extend(held.iter().copied());
    let end = end.unwrap_or(if held.is_empty() {
        EnumerationEnd::Exhausted
    } else {
        EnumerationEnd::StateKeyLimit
    });
    let coverage = Coverage {
        states: store.states.len(),
        transitions: store.edges.len(),
        choices,
    };
    Ok(Enumeration {
        end,
        states: store.states,
        frontier,
        coverage,
    })
}

/// The position of `key` among `keys`, interning it on first sight.
///
fn index(key: &StateKey, keys: &mut StateKeyMap<usize>) -> usize {
    if let Some(index) = keys.get(key) {
        return *index;
    }
    let index = keys.len();
    keys.insert(key.clone(), index);
    index
}

/// The coverage of `traces`, each drawn from `system`: the run re-walks each
/// trace from its initial state, expanding every state on it to count its
/// enabled successors.
///
/// # Errors
///
/// [`EncodingRefusal`] when a state or transition identity has no RFC 8785
/// encoding; a trace that names no initial state or no successor of `system`
/// counts only the prefix that re-walks.
pub fn sampled_coverage<S: TransitionSystem, F>(
    system: &S,
    traces: &[Trace<S::TransitionId, F>],
    identity: IdentityLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<Coverage, NotSimulated> {
    sampled_coverage_with(system, traces, identity, ctx, |state, _, ctx| {
        expand(system, state, identity, ctx)
    })
}

trait CoverageExpansion<S: TransitionSystem> {
    fn successors(
        &self,
    ) -> Result<&[OrderedSuccessor<S::TransitionId, S::State>], &crate::simulation::ExpansionFailure>;
    fn take_successor(self, index: usize) -> Option<OrderedSuccessor<S::TransitionId, S::State>>;
}

impl<S: TransitionSystem> CoverageExpansion<S> for Expanded<S::TransitionId, S::State, S::Finding> {
    fn successors(
        &self,
    ) -> Result<&[OrderedSuccessor<S::TransitionId, S::State>], &crate::simulation::ExpansionFailure>
    {
        match self {
            Self::Successors { successors, .. } => Ok(successors),
            Self::Stopped(stop) => Err(stop),
        }
    }

    fn take_successor(self, index: usize) -> Option<OrderedSuccessor<S::TransitionId, S::State>> {
        match self {
            Self::Successors { successors, .. } => successors.into_iter().nth(index),
            Self::Stopped(_) => None,
        }
    }
}

impl<S: TransitionSystem> CoverageExpansion<S>
    for std::sync::Arc<Expanded<S::TransitionId, S::State, S::Finding>>
where
    S::State: Clone,
    S::TransitionId: Clone,
{
    fn successors(
        &self,
    ) -> Result<&[OrderedSuccessor<S::TransitionId, S::State>], &crate::simulation::ExpansionFailure>
    {
        match self.as_ref() {
            Expanded::Successors { successors, .. } => Ok(successors),
            Expanded::Stopped(stop) => Err(stop),
        }
    }

    fn take_successor(self, index: usize) -> Option<OrderedSuccessor<S::TransitionId, S::State>> {
        let expanded = self.as_ref();
        let Expanded::Successors { successors, .. } = expanded else {
            return None;
        };
        let selected = successors.get(index)?;
        Some(OrderedSuccessor {
            transition: selected.transition.clone(),
            state: selected.state.clone(),
            key: selected.key.clone(),
        })
    }
}

fn sampled_coverage_with<S: TransitionSystem, F, E: CoverageExpansion<S>>(
    system: &S,
    traces: &[Trace<S::TransitionId, F>],
    identity: IdentityLimits,
    ctx: &mut EvalContext<'_>,
    mut expansion: impl FnMut(&S::State, &StateKey, &mut EvalContext<'_>) -> Result<E, EncodingRefusal>,
) -> Result<Coverage, NotSimulated> {
    let initial = sorted_initial(system, identity, ctx)?;
    let mut keys: StateKeyMap<usize> = StateKeyMap::default();
    let mut transitions: HashMap<Vec<u8>, usize> = HashMap::new();
    let mut edges: HashSet<(usize, usize, usize)> = HashSet::new();
    let mut choices: HashSet<usize> = HashSet::new();
    for trace in traces {
        let Some(start) = initial.iter().find(|state| state.key == trace.initial) else {
            continue;
        };
        let mut at = index(&start.key, &mut keys);
        let mut state = None;
        let mut state_key = start.key.clone();
        let mut steps = trace.steps.iter();
        loop {
            let current = state.as_ref().unwrap_or(&start.state);
            let expanded = expansion(current, &state_key, ctx)?;
            let successors = match expanded.successors() {
                Ok(successors) => successors,
                Err(stop) if stop.allocation_requested().is_some() => {
                    return Err(NotSimulated::native_construction(stop.clone()))
                }
                Err(_) => break,
            };
            if is_choice(successors, identity)? {
                choices.insert(at);
            }
            let Some(step) = steps.next() else {
                break;
            };
            let Some(ordinal) = successors
                .iter()
                .enumerate()
                .filter(|(_, successor)| successor.transition == step.transition)
                .nth(step.ordinal)
                .map(|(index, _)| index)
            else {
                break;
            };
            let Some(next) = expanded.take_successor(ordinal) else {
                break;
            };
            let bytes = canonical_bytes(&next.transition, identity)?;
            let next_transition = transitions.len();
            let transition = *transitions.entry(bytes).or_insert(next_transition);
            let post = index(&next.key, &mut keys);
            edges.insert((at, transition, post));
            at = post;
            state_key.clone_from(&next.key);
            state = Some(next.state);
        }
    }
    Ok(Coverage {
        states: keys.len(),
        transitions: edges.len(),
        choices: choices.len(),
    })
}

/// [`sampled_coverage`] with a caller-owned ordered-expansion provider.
///
/// The provider may reuse only complete expansions that belong to the same
/// subject and evaluation context as the trace draw. The public entry point
/// above remains the uncached reference route.
#[implements("FR-634-AC-11", "FR-634-AC-12")]
pub(crate) fn sampled_coverage_using<S: TransitionSystem, F>(
    system: &S,
    traces: &[Trace<S::TransitionId, F>],
    identity: IdentityLimits,
    ctx: &mut EvalContext<'_>,
    mut expansion: impl FnMut(
        &S::State,
        &StateKey,
        &mut EvalContext<'_>,
    ) -> Result<
        std::sync::Arc<Expanded<S::TransitionId, S::State, S::Finding>>,
        EncodingRefusal,
    >,
) -> Result<Coverage, NotSimulated>
where
    S::State: Clone,
{
    sampled_coverage_with(system, traces, identity, ctx, |state, key, ctx| {
        expansion(state, key, ctx)
    })
}
