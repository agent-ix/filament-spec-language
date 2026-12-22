// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every reachable state of a [`ProtocolSystem`], breadth-first from its
//! initial states, each state once by its full canonical state key and its
//! successors in transition-identity order.
//! FR-126 requires an explicit budget on distinct admitted canonical states.
//!
//! Each breadth-first level expands on up to a caller-given number of worker
//! threads and is admitted in frontier order, so the state indices and steps
//! equal those of a sequential FIFO search whatever the worker count.
//!
//! The search is a method of each memory model this crate implements
//! ([`Sc`], [`Tso`] and [`Ra`]) rather than generic over [`MemoryModel`]: a
//! generic function is compiled in the crate that instantiates it, at that
//! crate's optimization level, while these methods compile the whole
//! expansion here.

use std::any::Any;
use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, PoisonError, RwLock};

use super::{
    MemoryModel, ProtocolState, ProtocolStateReconstruction, ProtocolSystem, ProtocolTransition,
    Ra, Sc, Tso,
};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::explore::{InitialStream, TransitionSystem};
use crate::simulation::frontier::Limit;
use crate::simulation::key::{StateKey, StateKeyMap};
use crate::simulation::subject::{InitialStateRefusal, SubjectSystem};
use filament_exact::{StorageBox, StorageLease, Value};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

/// One reachable state: the state, its canonical state key, and each of its
/// successors' transition and state index, in transition-identity order.
#[derive(Clone, Debug)]
pub struct ReachedState<M: MemoryModel> {
    /// Live payload while the state waits for expansion.
    pub state: Option<ProtocolState<M>>,
    /// System-owned metadata for restoring the state without expanding it.
    pub reconstruction: ProtocolStateReconstruction<M::Component>,
    /// The state's canonical state key.
    pub key: StateKey,
    /// Each successor's transition and its index in the reachable states.
    pub steps: Vec<(ProtocolTransition, usize)>,
    /// The first-discovery parent and transition, absent for initial states.
    pub parent: Option<(usize, ProtocolTransition)>,
}

/// The reachable states of a protocol system in breadth-first admission
/// order, and the greatest number of workers one level expanded on.
#[derive(Clone, Debug)]
pub struct Reachable<M: MemoryModel> {
    /// Every reachable state, the initial states first.
    pub states: Vec<ReachedState<M>>,
    /// The greatest number of worker threads spawned for one level: 1 when
    /// every level expanded on the calling thread.
    pub workers: usize,
}

impl<M: MemoryModel> Reachable<M> {
    /// Restore a state's protocol payload without replaying its first-parent path.
    #[implements("FR-126-AC-32")]
    pub fn state_at(
        &self,
        system: &ProtocolSystem<'_, M>,
        index: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<ProtocolState<M>, ReachRefusal> {
        let Some(node) = self.states.get(index) else {
            return Err(ReachRefusal::Replay("state index is outside the graph"));
        };
        if let Some(state) = &node.state {
            return Ok(state.clone());
        }
        system
            .restore_reconstruction(&node.reconstruction, ctx)
            .map_err(restore_refusal)
    }
}

/// Why the reachable states could not be computed.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReachRefusal {
    /// An initial state failed while it settled.
    #[error(transparent)]
    Initial(#[from] super::ProtocolRefusal),
    /// Admitting another distinct state would exceed the configured budget.
    #[error("the reachable-state search reached {0:?}")]
    Limit(Limit),
    /// A state's expansion stopped.
    #[error("the expansion stopped: {0:?}")]
    Expansion(ExpansionFailure),
    /// The requested state index is outside the reachable graph.
    #[error("the requested state index is outside the reachable graph: {0}")]
    Replay(&'static str),
    /// Per-system reconstruction metadata could not restore a state.
    #[error("the retained state could not be reconstructed: {0}")]
    Reconstruction(String),
    /// A state or transition has no canonical encoding.
    #[error(transparent)]
    Encoding(#[from] EncodingRefusal),
}

impl From<ExpansionFailure> for ReachRefusal {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}

/// The refusal of a state whose retained metadata did not restore: a stop
/// stays the expansion stop it is, any other failure names its cause.
fn restore_refusal(error: crate::simulation::model::ModelRestoreError) -> ReachRefusal {
    use crate::simulation::model::{ModelKeyError, ModelRestoreError};
    match error {
        ModelRestoreError::Key(ModelKeyError::Stopped(stop)) => {
            ReachRefusal::Expansion(ExpansionFailure::from_stop(stop))
        }
        error => ReachRefusal::Reconstruction(error.to_string()),
    }
}

macro_rules! reachable_under {
    ($($model:ty),+) => {$(
        impl ProtocolSystem<'_, $model> {
            /// Every reachable state, breadth-first from the initial states,
            /// each once by its canonical state key, with successors in
            /// transition-identity order. Each level expands on up to
            /// `worker_limit` threads and is admitted in frontier order, so
            /// the result does not depend on the worker count.
            ///
            /// `max_states` bounds distinct canonical states, including
            /// initial states. Equal keys consume one slot. The search
            /// completes when the frontier is empty, including when the
            /// graph has exactly `max_states` states (FR-126).
            ///
            /// `route` builds the route context the search pulls its initial
            /// states under, and one for each expansion worker: every worker
            /// expands under its own context.
            ///
            /// # Errors
            ///
            /// [`ReachRefusal::Limit`] before admitting a distinct state
            /// beyond `max_states`, without returning a partial graph;
            /// [`ReachRefusal::Expansion`] when a state's expansion stops and
            /// [`ReachRefusal::Encoding`] when a state or transition has no
            /// canonical encoding: the first such refusal in breadth-first
            /// order.
            ///
            /// # Panics
            ///
            /// Re-raises a panic of an expansion worker.
            // Never inlined, so that the expansion is instantiated in this
            // crate rather than in a caller's.
            #[inline(never)]
            #[implements("FR-126-AC-32")]
            pub fn reachable<'r>(
                &self,
                worker_limit: NonZeroUsize,
                max_states: usize,
                route: &(dyn Fn() -> EvalContext<'r> + Sync),
            ) -> Result<Reachable<$model>, ReachRefusal> {
                reachable(self, worker_limit, max_states, route)
            }
        }
    )+};
}

reachable_under!(Sc, Tso, Ra);

/// The successors of `state` sorted by transition identity, each with its
/// canonical state key.
fn expand<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    state: &ProtocolState<M>,
    ctx: &mut EvalContext<'_>,
) -> Expanded<ProtocolTransition, ProtocolState<M>> {
    let mut successors = system
        .successors(state, ctx)?
        .successors
        .into_iter()
        .map(|(transition, next)| Ok((system.transition_key(&transition)?, transition, next)))
        .collect::<Result<Vec<_>, ReachRefusal>>()?;
    successors.sort_by(|left, right| left.0.cmp(&right.0));
    successors
        .into_iter()
        .map(|(_, transition, next)| {
            let key = system.canonical_state_key(&next, ctx)?;
            Ok((transition, next, key))
        })
        .collect()
}

/// [`ProtocolSystem::reachable`] for any memory model.
fn reachable<'r, M>(
    system: &ProtocolSystem<'_, M>,
    worker_limit: NonZeroUsize,
    max_states: usize,
    route: &(dyn Fn() -> EvalContext<'r> + Sync),
) -> Result<Reachable<M>, ReachRefusal>
where
    M: MemoryModel + Sync,
    M::Component: Send + Sync,
{
    let mut roots = system.initial_for_check(max_states);
    let initial = |ctx: &mut EvalContext<'r>| {
        let state = roots.next_with(ctx)?.map_err(|error| match error {
            InitialStateRefusal::OverBudget(limit) => ReachRefusal::Limit(Limit::States(limit)),
            InitialStateRefusal::Encoding(refusal) => ReachRefusal::Encoding(refusal),
            InitialStateRefusal::Expansion(stop) => ReachRefusal::Expansion(stop),
            InitialStateRefusal::Construction(refusal) => ReachRefusal::Initial(refusal),
        });
        Some(state.and_then(|state| Ok((system.canonical_state_key(&state, ctx)?, state))))
    };
    let mut records = Records::new();
    let (nodes, workers) = search_with_reconstruction(
        initial,
        |state, ctx| expand(system, state, ctx),
        |state| {
            system
                .reconstruction(state)
                .map_err(|error| ReachRefusal::Reconstruction(error.to_string()))
        },
        |transition, ctx| share_equal_record(system, &mut records, transition, ctx),
        worker_limit,
        max_states,
        route,
    )?;
    let states = nodes
        .into_iter()
        .map(|node| ReachedState {
            state: node.state,
            reconstruction: node.reconstruction,
            key: node.key,
            steps: node.steps,
            parent: node.parent,
        })
        .collect();
    Ok(Reachable { states, workers })
}

/// The binder records the graph's edges retain, one per distinct value by its
/// typed canonical bytes, each with the reservation of its table entry.
type Records = BTreeMap<Vec<u8>, (StorageBox<Value>, StorageLease)>;

/// Keep one retained binder record per distinct value across the graph's
/// edges. A step builds a fresh record for every successor, and the edge keeps
/// it as diagnostic data even when its target is an equal state already
/// retained, so without sharing each edge charges its own copy of one of few
/// values. An equal record already retained replaces the edge's copy, which
/// the dropped successor then releases; a new record's table entry is reserved
/// under `ctx` before the table grows.
///
/// # Errors
/// [`ReachRefusal::Expansion`] when the record has no typed canonical bytes
/// or its entry's reservation stops.
#[implements("FR-126-AC-32")]
fn share_equal_record<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    records: &mut Records,
    transition: &mut ProtocolTransition,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReachRefusal> {
    let Some(bytes) = system.binder_record_bytes(transition)? else {
        return Ok(());
    };
    let Some(record) = transition.binder_record_box_mut() else {
        return Ok(());
    };
    if let Some((shared, _)) = records.get(&bytes) {
        *record = shared.clone();
        return Ok(());
    }
    let entry = bytes.len().saturating_add(std::mem::size_of::<(
        Vec<u8>,
        StorageBox<Value>,
        StorageLease,
    )>());
    let lease = ctx
        .builder()
        .reserve(u64::try_from(entry).unwrap_or(u64::MAX))
        .map_err(ExpansionFailure::from_stop)?;
    records.insert(bytes, (record.clone(), lease));
    Ok(())
}

/// One expanded state's successors, each with its canonical state key, in
/// the order they are admitted.
type Expanded<T, S> = Result<Successors<T, S>, ReachRefusal>;

/// Successors, each with its transition and canonical state key.
type Successors<T, S> = Vec<(T, S, StateKey)>;

/// One reached state of [`search`].
struct Node<S, T, R = S> {
    state: Option<S>,
    reconstruction: R,
    key: StateKey,
    steps: Vec<(T, usize)>,
    parent: Option<(usize, T)>,
}

/// The states each worker expands between two admissions: the most work done
/// past the state that crosses `max_states`, and the most successor sets held
/// unadmitted, per worker.
const EXPANSIONS_PER_WORKER: usize = 8;

/// One chunk of work for a worker: the frontier positions to expand and the
/// next one to claim.
type Job = (Arc<Vec<usize>>, Arc<AtomicUsize>);

/// A worker's outcome for one frontier position: its expansion, or the
/// payload of the panic that expansion raised.
type Outcome<T, S> = Result<Expanded<T, S>, Box<dyn Any + Send>>;

/// A search's reached states and the greatest number of workers one chunk
/// used.
type Searched<S, T, R> = Result<(Vec<Node<S, T, R>>, usize), ReachRefusal>;

/// The breadth-first search behind [`ProtocolSystem::reachable`] over any
/// state and transition type: `initial` gives the initial states with their
/// keys and `expand` a state's successors in admission order. Returns the
/// reached states and the greatest number of workers one chunk used.
///
/// Every edge passes through `retain` under the admitting context before the
/// graph keeps it, as its step and as its target's first-discovery parent.
///
/// The workers are spawned once for the whole search. Each chunk is claimed
/// position by position and finished before admission takes the nodes for
/// writing, so a chunk costs two channel hand-offs per worker, not a thread
/// spawn.
#[implements("FR-126-AC-25", "FR-126-AC-26", "FR-126-AC-32")]
fn search_with_reconstruction<S, T, W, I, F, C, D, R>(
    mut initial: I,
    expand: F,
    capture: C,
    mut retain: D,
    worker_limit: NonZeroUsize,
    max_states: usize,
    route: &(dyn Fn() -> W + Sync),
) -> Searched<S, T, R>
where
    S: Sync + Send,
    T: Clone + Send + Sync,
    I: FnMut(&mut W) -> Option<Result<(StateKey, S), ReachRefusal>>,
    F: Fn(&S, &mut W) -> Expanded<T, S> + Sync,
    C: Fn(&S) -> Result<R, ReachRefusal> + Sync,
    D: FnMut(&mut T, &mut W) -> Result<(), ReachRefusal>,
    R: Send + Sync,
{
    // State identity is the full canonical key. The identity map owns the
    // ordering comparison so lazy key caches never participate in hashing.
    let mut known: StateKeyMap<usize> = StateKeyMap::default();
    let nodes: RwLock<Vec<Node<S, T, R>>> = RwLock::new(Vec::new());
    let mut frontier = Vec::new();
    let mut workers = 1;
    let admit = |state: S,
                 key: StateKey,
                 parent: Option<(usize, T)>,
                 nodes: &mut Vec<Node<S, T, R>>,
                 frontier: &mut Vec<usize>,
                 known: &mut StateKeyMap<usize>,
                 capture: &C| {
        if let Some(&index) = known.get(&key) {
            return Ok(index);
        }
        if nodes.len() >= max_states {
            return Err(ReachRefusal::Limit(Limit::States(max_states)));
        }
        let reconstruction = capture(&state)?;
        let index = nodes.len();
        known.insert(key.clone(), index);
        nodes.push(Node {
            state: Some(state),
            reconstruction,
            key,
            steps: Vec::new(),
            parent,
        });
        frontier.push(index);
        Ok(index)
    };
    let mut ctx = route();
    while let Some(entry) = initial(&mut ctx) {
        let (key, state) = entry?;
        let mut guard = nodes.write().unwrap_or_else(PoisonError::into_inner);
        admit(
            state,
            key,
            None,
            &mut guard,
            &mut frontier,
            &mut known,
            &capture,
        )?;
    }
    // A level is expanded and admitted a chunk at a time, so a level that
    // overruns `max_states` refuses within one chunk of the state that
    // crosses the budget rather than after the whole level is expanded.
    let chunk = worker_limit.get().saturating_mul(EXPANSIONS_PER_WORKER);
    std::thread::scope(|scope| {
        let (results, collected) = mpsc::channel::<(usize, Outcome<T, S>)>();
        let pool = if worker_limit.get() > 1 {
            worker_limit.get()
        } else {
            0
        };
        let jobs: Vec<mpsc::Sender<Job>> = (0..pool)
            .map(|_| {
                let (job_tx, job_rx) = mpsc::channel::<Job>();
                let results = results.clone();
                let (expand, nodes) = (&expand, &nodes);
                scope.spawn(move || {
                    let mut ctx = route();
                    while let Ok((positions, next)) = job_rx.recv() {
                        loop {
                            let position = next.fetch_add(1, Ordering::Relaxed);
                            let Some(&at) = positions.get(position) else {
                                break;
                            };
                            let outcome = {
                                let nodes = nodes.read().unwrap_or_else(PoisonError::into_inner);
                                catch_unwind(AssertUnwindSafe(|| {
                                    expand(
                                        nodes[at].state.as_ref().expect("frontier payload exists"),
                                        &mut ctx,
                                    )
                                }))
                            };
                            if results.send((position, outcome)).is_err() {
                                return;
                            }
                        }
                    }
                });
                job_tx
            })
            .collect();
        drop(results);
        while !frontier.is_empty() {
            let level = std::mem::take(&mut frontier);
            for positions in level.chunks(chunk) {
                let used = pool.min(positions.len()).max(1);
                workers = workers.max(used);
                let expanded: Vec<Expanded<T, S>> = if used <= 1 {
                    let nodes = nodes.read().unwrap_or_else(PoisonError::into_inner);
                    positions
                        .iter()
                        .map(|&at| {
                            let state = nodes[at].state.as_ref().expect("frontier payload exists");
                            expand(state, &mut ctx)
                        })
                        .collect()
                } else {
                    let job = (Arc::new(positions.to_vec()), Arc::new(AtomicUsize::new(0)));
                    for worker in jobs.iter().take(used) {
                        if worker.send(job.clone()).is_err() {
                            return Err(broken());
                        }
                    }
                    let mut slots: Vec<Option<Expanded<T, S>>> = std::iter::repeat_with(|| None)
                        .take(positions.len())
                        .collect();
                    // Every position was claimed by exactly one worker, which
                    // answers it; a worker's panic is raised here with its
                    // own payload.
                    for _ in positions {
                        let Ok((position, outcome)) = collected.recv() else {
                            return Err(broken());
                        };
                        match outcome {
                            Ok(successors) => slots[position] = Some(successors),
                            Err(panic) => std::panic::resume_unwind(panic),
                        }
                    }
                    slots
                        .into_iter()
                        .map(|successors| successors.unwrap_or_else(|| Err(broken())))
                        .collect()
                };
                // Admission takes the nodes for writing; every worker has
                // released them by answering its last claimed position.
                let mut guard = nodes.write().unwrap_or_else(PoisonError::into_inner);
                for (&at, successors) in positions.iter().zip(expanded) {
                    guard[at].state.take();
                    for (mut transition, state, key) in successors? {
                        retain(&mut transition, &mut ctx)?;
                        let next = admit(
                            state,
                            key,
                            Some((at, transition.clone())),
                            &mut guard,
                            &mut frontier,
                            &mut known,
                            &capture,
                        )?;
                        guard[at].steps.push((transition, next));
                    }
                }
            }
        }
        Ok(())
    })?;
    let nodes = nodes.into_inner().unwrap_or_else(PoisonError::into_inner);
    Ok((nodes, workers))
}

#[cfg(test)]
fn search<S, T, F>(
    initial: impl IntoIterator<Item = Result<(StateKey, S), ReachRefusal>>,
    expand: F,
    worker_limit: NonZeroUsize,
    max_states: usize,
) -> Searched<S, T, S>
where
    S: Clone + Sync + Send,
    T: Clone + Send + Sync,
    F: Fn(&S) -> Expanded<T, S> + Sync,
{
    let mut initial = initial.into_iter();
    search_with_reconstruction(
        move |_: &mut ()| initial.next(),
        |state: &S, _: &mut ()| expand(state),
        |state| Ok(state.clone()),
        |_: &mut T, _: &mut ()| Ok(()),
        worker_limit,
        max_states,
        &|| (),
    )
}

/// The refusal of a frontier position no worker expanded: a broken
/// invariant of the level's work distribution.
fn broken() -> ReachRefusal {
    ReachRefusal::Expansion(super::broken())
}

#[cfg(test)]
mod tests {
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::time::Duration;

    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::expansion::ExpansionLimit;
    use crate::simulation::model::EXHAUSTED;

    /// The states of the test system: a binary tree over `0..15` whose
    /// every state also steps back to `0`.
    const STATES: u64 = 15;

    fn key(state: u64) -> StateKey {
        StateKey::from_canonical_bytes(format!("\"{state:02}\"").into_bytes())
    }

    fn initial() -> Vec<Result<(StateKey, u64), ReachRefusal>> {
        vec![Ok((key(0), 0))]
    }

    /// `state`'s successors in admission order, each transition named by
    /// its target.
    fn successors(state: u64) -> Expanded<u64, u64> {
        Ok([2 * state + 1, 2 * state + 2, 0]
            .into_iter()
            .filter(|next| *next < STATES)
            .map(|next| (next, next, key(next)))
            .collect())
    }

    fn workers(limit: usize) -> NonZeroUsize {
        NonZeroUsize::new(limit).expect("a positive worker count")
    }

    struct DropState {
        value: u8,
        drops: Arc<AtomicUsize>,
    }

    impl Clone for DropState {
        fn clone(&self) -> Self {
            Self {
                value: self.value,
                drops: Arc::clone(&self.drops),
            }
        }
    }

    impl Drop for DropState {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
        }
    }

    /// FR-126-AC-32: every edge the graph keeps, as a step and as its
    /// target's first-discovery parent, passed through `retain` first, and a
    /// stop of `retain` is the search's refusal.
    #[trace("FR-126-AC-32")]
    #[test]
    fn every_kept_edge_passes_through_retain_and_its_stop_refuses() {
        let expand = |state: &u64, _: &mut ()| {
            successors(*state).map(|steps| {
                steps
                    .into_iter()
                    .map(|(target, next, key)| ((target, false), next, key))
                    .collect()
            })
        };
        let mut roots = initial().into_iter();
        let (nodes, _) = search_with_reconstruction(
            move |_: &mut ()| roots.next(),
            expand,
            |state: &u64| Ok(*state),
            |transition: &mut (u64, bool), _: &mut ()| {
                transition.1 = true;
                Ok(())
            },
            workers(1),
            64,
            &|| (),
        )
        .expect("the finite search completes");
        assert_eq!(nodes.len(), usize::try_from(STATES).expect("a small count"));
        assert!(nodes
            .iter()
            .flat_map(|node| node.steps.iter().map(|(transition, _)| transition))
            .chain(
                nodes
                    .iter()
                    .filter_map(|node| node.parent.as_ref().map(|(_, t)| t))
            )
            .all(|(_, retained)| *retained));

        let mut roots = initial().into_iter();
        let refused = search_with_reconstruction(
            move |_: &mut ()| roots.next(),
            expand,
            |state: &u64| Ok(*state),
            |_: &mut (u64, bool), _: &mut ()| Err(broken()),
            workers(1),
            64,
            &|| (),
        );
        assert!(
            matches!(&refused, Err(refusal) if *refusal == broken()),
            "a stopped edge refuses the search"
        );
    }

    /// FR-126-AC-32: a completed reach search releases expanded state
    /// payloads while retaining metadata that restores their states.
    #[trace("FR-126-AC-32")]
    #[test]
    fn expanded_reach_payloads_are_dropped() {
        let drops = Arc::new(AtomicUsize::new(0));
        let expansions = Arc::new(AtomicUsize::new(0));
        let initial = vec![Ok((
            key(0),
            DropState {
                value: 0,
                drops: Arc::clone(&drops),
            },
        ))];
        let observed_expansions = Arc::clone(&expansions);
        let expand = |state: &DropState| {
            observed_expansions.fetch_add(1, Ordering::SeqCst);
            Ok(if state.value == 0 {
                vec![(
                    1,
                    DropState {
                        value: 1,
                        drops: Arc::clone(&state.drops),
                    },
                    key(1),
                )]
            } else {
                Vec::new()
            })
        };
        let mut initial = initial.into_iter();
        let (nodes, _) = search_with_reconstruction(
            move |_: &mut ()| initial.next(),
            |state: &DropState, _: &mut ()| expand(state),
            |state| Ok(state.value),
            |_: &mut u8, _: &mut ()| Ok(()),
            workers(1),
            2,
            &|| (),
        )
        .expect("the two-state chain fits its limit");

        assert_eq!(nodes.len(), 2);
        assert_eq!(nodes[0].reconstruction, 0);
        assert_eq!(nodes[1].reconstruction, 1);
        assert_eq!(drops.load(Ordering::SeqCst), 2);
        assert_eq!(expansions.load(Ordering::SeqCst), 2);
    }

    /// Each reached state's key and successor indices.
    fn graph(nodes: &[Node<u64, u64>]) -> Vec<(StateKey, Vec<usize>)> {
        nodes
            .iter()
            .map(|node| {
                let steps = node.steps.iter().map(|(_, next)| *next).collect();
                (node.key.clone(), steps)
            })
            .collect()
    }

    /// Initial states and successors share one budget per distinct key,
    /// including zero, without returning an incomplete graph as success.
    #[trace("FR-126-AC-22")]
    #[test]
    fn initial_and_successor_keys_share_the_distinct_state_budget() {
        for worker_limit in [1, 2, 4] {
            let empty = Vec::<Result<(StateKey, u64), ReachRefusal>>::new();
            let (nodes, _) = search(empty, |state| successors(*state), workers(worker_limit), 0)
                .expect("an empty initial set completes at zero");
            assert!(nodes.is_empty());
            assert_eq!(
                search(
                    initial(),
                    |state| successors(*state),
                    workers(worker_limit),
                    0
                )
                .err(),
                Some(ReachRefusal::Limit(Limit::States(0)))
            );
            let distinct = vec![Ok((key(0), 0)), Ok((key(1), 1))];
            assert_eq!(
                search(
                    distinct,
                    |state| successors(*state),
                    workers(worker_limit),
                    1
                )
                .err(),
                Some(ReachRefusal::Limit(Limit::States(1)))
            );
            let repeated = vec![Ok((key(0), 0)), Ok((key(0), 0))];
            let self_loops =
                |state: &u64| Ok(vec![(0, *state, key(*state)), (1, *state, key(*state))]);
            let (nodes, _) = search(repeated, self_loops, workers(worker_limit), 1)
                .expect("duplicate keys consume no additional slot");
            assert_eq!(nodes.len(), 1);
            assert_eq!(nodes[0].steps, vec![(0, 0), (1, 0)]);
        }
    }

    /// Finishing exactly at the cap succeeds; the next distinct state
    /// refuses at the same budget for every worker count.
    #[trace("FR-126-AC-23")]
    #[test]
    fn the_state_budget_allows_exact_closure_and_refuses_the_next_state() {
        for worker_limit in [1, 2, 4] {
            let (nodes, _) = search(
                initial(),
                |state| successors(*state),
                workers(worker_limit),
                15,
            )
            .expect("the complete finite graph fits exactly");
            assert_eq!(nodes.len(), 15);
            assert_eq!(
                search(
                    initial(),
                    |state| successors(*state),
                    workers(worker_limit),
                    14
                )
                .err(),
                Some(ReachRefusal::Limit(Limit::States(14)))
            );
        }
    }

    /// A later frontier expansion completes before the earlier expansion
    /// exhausts the state budget. Admission still stops at the earlier
    /// expansion, even when the later expansion refuses for another reason.
    #[trace("FR-126-AC-23")]
    #[test]
    fn the_state_budget_refusal_precedes_a_later_expansion_refusal() {
        for worker_limit in [1, 2, 4] {
            let (finished, ready) = (std::sync::Mutex::new(false), std::sync::Condvar::new());
            let expand = |state: &u64| {
                if *state == 1 && worker_limit > 1 {
                    let finished = finished.lock().expect("the completion lock is intact");
                    let (finished, _) = ready
                        .wait_timeout_while(finished, Duration::from_secs(5), |done| !*done)
                        .expect("the completion lock is intact");
                    assert!(*finished, "the later frontier position completes first");
                }
                if *state == 2 {
                    *finished.lock().expect("the completion lock is intact") = true;
                    ready.notify_one();
                    return Err(EncodingRefusal::NoEncoding("later expansion".to_owned()).into());
                }
                successors(*state)
            };
            assert_eq!(
                search(initial(), expand, workers(worker_limit), 3).err(),
                Some(ReachRefusal::Limit(Limit::States(3)))
            );
        }
    }

    /// The search admits states breadth-first in frontier order, coalesces
    /// equal keys, and gives the same graph on one worker and on several.
    #[trace("TC-668", "FR-126-AC-32")]
    #[test]
    fn the_search_is_breadth_first_and_independent_of_the_worker_count() {
        let (sequential, used) = search(initial(), |state| successors(*state), workers(1), 15)
            .expect("the system expands");
        assert_eq!(used, 1);
        // An expanded node keeps no live state, only what reconstructs it.
        assert!(sequential.iter().all(|node| node.state.is_none()));
        let order: Vec<u64> = sequential.iter().map(|node| node.reconstruction).collect();
        assert_eq!(order, (0..STATES).collect::<Vec<_>>());
        assert_eq!(sequential[1].steps, vec![(3, 3), (4, 4), (0, 0)]);
        assert_eq!(sequential[14].steps, vec![(0, 0)]);
        for limit in 2..=8 {
            let (parallel, used) =
                search(initial(), |state| successors(*state), workers(limit), 15)
                    .expect("the system expands");
            // The widest level holds 8 states.
            assert_eq!(used, limit);
            assert_eq!(graph(&parallel), graph(&sequential), "{limit} workers");
        }
    }

    /// Two states of one level refuse, and a state of a later level would:
    /// the result is the refusal at the earlier frontier position, on one
    /// worker and on several, although the earlier state's expansion
    /// finishes last.
    #[trace("TC-668")]
    #[test]
    fn the_first_refusal_in_breadth_first_order_is_the_result() {
        let stop = || {
            ExpansionFailure::Stopped(fsl_foundation::stop_record::StopRecord::search_limit(
                "expansion.max_candidates",
                0,
                1,
            ))
        };
        let refusing = |state: &u64| match *state {
            4 => {
                std::thread::sleep(Duration::from_millis(50));
                Err(ReachRefusal::Expansion(stop()))
            }
            5 => Err(EncodingRefusal::NoEncoding("state 5".to_owned()).into()),
            9 => Err(EncodingRefusal::NoEncoding("state 9".to_owned()).into()),
            other => successors(other),
        };
        for limit in 1..=4 {
            let refusal = search(initial(), refusing, workers(limit), 15)
                .err()
                .expect("the search refuses");
            assert_eq!(refusal, ReachRefusal::Expansion(stop()), "{limit} workers");
        }
        let encoding = |state: &u64| match *state {
            5 => Err(EncodingRefusal::NoEncoding("state 5".to_owned()).into()),
            other => successors(other),
        };
        for limit in 1..=4 {
            assert_eq!(
                search(initial(), encoding, workers(limit), 15).err(),
                Some(ReachRefusal::Encoding(EncodingRefusal::NoEncoding(
                    "state 5".to_owned()
                ))),
                "{limit} workers"
            );
        }
        let unkeyed = vec![Err(EncodingRefusal::NoEncoding("initial".to_owned()).into())];
        assert_eq!(
            search(unkeyed, |state| successors(*state), workers(2), 15).err(),
            Some(ReachRefusal::Encoding(EncodingRefusal::NoEncoding(
                "initial".to_owned()
            )))
        );
    }

    /// QSL-2849: a level that overruns `max_states` is refused within one
    /// chunk of the state that crosses the budget, not after the whole level
    /// is expanded. The expansions are counted, not timed.
    #[trace("FR-126-AC-25")]
    #[test]
    fn a_level_over_the_state_budget_refuses_within_one_chunk_of_expansions() {
        const LEVEL: u64 = 1_000;
        const BUDGET: usize = 1_500;
        // State 0 has `LEVEL` children; each child has one new child of its
        // own, so child `i` is the state whose successor is the 500th past
        // the 1,001 admitted by the first level.
        let successors = |state: &u64| {
            let next: Vec<u64> = match *state {
                0 => (1..=LEVEL).collect(),
                child if child <= LEVEL => vec![LEVEL + child],
                _ => Vec::new(),
            };
            Ok(next
                .into_iter()
                .map(|next| (next, next, key(next)))
                .collect())
        };
        for worker_limit in [1, 2, 4, 8] {
            let expansions = AtomicUsize::new(0);
            let counted = |state: &u64| {
                expansions.fetch_add(1, Ordering::Relaxed);
                successors(state)
            };
            assert_eq!(
                search(initial(), counted, workers(worker_limit), BUDGET).err(),
                Some(ReachRefusal::Limit(Limit::States(BUDGET)))
            );
            // The budget is crossed by the 500th level state's successor.
            let crossing: usize = 500;
            let chunk = worker_limit * EXPANSIONS_PER_WORKER;
            let expected = 1 + crossing.div_ceil(chunk) * chunk;
            assert_eq!(
                expansions.load(Ordering::Relaxed),
                expected,
                "{worker_limit} workers"
            );
            assert!(
                expected < 1 + LEVEL as usize,
                "the level is not expanded whole"
            );
        }
    }

    /// A worker's panic reaches the caller with its own payload.
    #[trace("TC-668")]
    #[test]
    fn a_worker_panic_is_re_raised_with_its_payload() {
        let panicking = |state: &u64| {
            if *state == 5 {
                std::panic::panic_any("expanding state 5");
            }
            successors(*state)
        };
        let payload = catch_unwind(AssertUnwindSafe(|| {
            search(initial(), panicking, workers(4), 15).map(|_| ())
        }))
        .expect_err("the worker's panic is re-raised");
        assert_eq!(payload.downcast_ref::<&str>(), Some(&"expanding state 5"));
    }
}
