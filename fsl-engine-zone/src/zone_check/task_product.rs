// SPDX-License-Identifier: AGPL-3.0-or-later
//! The dedicated EN-6 bounded search seam for a checked task-derived timed
//! subject. Source-only `TimedSystem` searches remain in `search.rs`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::rc::Rc;

use filament_exact::{Cancel, CancelCause, Rational};
use fsl_eval::simulation::model::{
    TaskProductMoveRefusal, TaskProductState, TaskProductStateKeyRefusal, TaskProductSystem,
    TaskProductTrace, TaskProductTraceStep,
};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::task_transition::TaskTransitionAction;
use fsl_foundation::{Setting, SettingLimits};
use ix_trace_rs::implements;

/// The effective work budget for one task-product search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TaskProductSearchLimits {
    /// Product nodes expanded, including source and scheduler successor
    /// enumeration.
    pub max_work: u64,
}

impl SettingLimits for TaskProductSearchLimits {
    #[implements("FR-255-AC-3")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(Setting::TaskProductMaxWork, self.max_work)]
    }

    #[implements("FR-255-AC-3")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Setting::TaskProductMaxWork {
            return false;
        }
        self.max_work = bound;
        true
    }
}

/// Why the dedicated task-product search returned no settled result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskProductSearchStop {
    /// The configured task-product expansion budget was reached.
    WorkLimit(u64),
    /// A continuous demand or jitter choice needs bounded path selection.
    UnresolvedChoice,
    /// A due task release cannot be materialized because every candidate
    /// slot for that task is occupied. This is an open frontier, never a
    /// concrete overflow transition or a refutation.
    QueueOverflow,
    /// The explored event graph closed without proving finite product
    /// closure under the FR-418 refined-region relation.
    RegionClosureRequired,
    /// The caller cancelled this search.
    Cancelled(CancelCause),
}

/// An unexpanded task-product node retained by the bounded search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductSearchFrontier {
    /// The finite source-plus-scheduler state key.
    pub state_key: Vec<u8>,
    /// The number of task-product transitions from an initial state.
    pub depth: u64,
    /// The concrete transition prefix to replay this reachable node.
    pub trace: TaskProductTrace,
    /// Exact time advanced after the last transition in `trace` to reach this
    /// node. Search states may end between discrete transitions.
    pub final_delay: Rational,
    /// Why the node remains open.
    pub stop: TaskProductSearchStop,
}

/// A product path that reaches a concrete miss and a replayable time-divergent
/// continuation from the miss prefix.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductSearchRefutation {
    /// The exact miss prefix plus a repeated product state, replayed against
    /// the rebuilt task product under FR-237/FR-364.
    pub trace: TaskProductTrace,
}

/// The result of the dedicated task-product search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TaskProductSearchOutcome {
    /// The product search found a concrete deadline miss and a positive-delay
    /// repeated product key.
    Refuted(TaskProductSearchRefutation),
    /// No checked result could be settled; the frontier is never proof
    /// evidence.
    Stopped {
        /// The reason the bounded route stopped.
        cause: TaskProductSearchStop,
        /// The open nodes retained at the stop.
        frontier: Vec<TaskProductSearchFrontier>,
        /// The number of nodes expanded.
        expanded: u64,
        /// The number of product edges retained.
        transitions: u64,
    },
}

/// Why a task-product request could not enter the dedicated search.
#[derive(Clone, Debug, thiserror::Error)]
pub enum TaskProductSearchRefusal {
    /// A product node could not be encoded for coverage.
    #[error("a task-product state has no canonical finite key")]
    StateKey(#[from] TaskProductStateKeyRefusal),
    /// The timed source could not enumerate its exact next event boundaries.
    #[error("the timed source stopped while building task-product successors")]
    TimedSource(fsl_eval::simulation::model::TimedStop),
    /// An internal task-product expansion fault occurred.
    #[error("the task-product search could not enumerate an exact successor")]
    ProductExpansion,
}

struct Pending {
    state: TaskProductState,
    trace: TaskProductTrace,
    delay_since_step: Rational,
    depth: u64,
    lasso_history: Vec<LassoVisit>,
    first_miss: Option<Rc<MissRank>>,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct MissRank {
    time: Rational,
    steps: u64,
    task: String,
    job: u64,
}

/// Prefixes that can still reach a new miss at this time precede ranked
/// continuations. A continuation's own clock cannot change its miss rank.
#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct QueuePosition {
    time: Rational,
    phase: QueuePhase,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum QueuePhase {
    BeforeMiss(u64),
    Continuation {
        miss: Rc<MissRank>,
        at: Rational,
        steps: u64,
    },
}

#[derive(Clone)]
struct LassoVisit {
    state_key: Vec<u8>,
    now: Rational,
    trace_position: usize,
}

struct RankedRefutation {
    miss: Rc<MissRank>,
    loop_rank: (usize, Rational, usize),
    trace: TaskProductTrace,
}

impl RankedRefutation {
    fn retain(
        best: &mut Option<Self>,
        miss: Option<&Rc<MissRank>>,
        trace: TaskProductTrace,
        entry: usize,
        elapsed: Rational,
    ) {
        let Some(miss) = miss else { return };
        let loop_rank = (entry, elapsed, trace.steps.len() - entry);
        if best.as_ref().is_none_or(|held| loop_rank < held.loop_rank) {
            *best = Some(Self {
                miss: Rc::clone(miss),
                loop_rank,
                trace,
            });
        }
    }

    fn outcome(self) -> TaskProductSearchOutcome {
        TaskProductSearchOutcome::Refuted(TaskProductSearchRefutation { trace: self.trace })
    }
}

/// Search one task-product subject under a bounded event expansion.
///
/// This provider returns a refutation only when a concrete task path misses a
/// deadline and its trace closes a positive-delay repeated state. Exhaustion
/// or unresolved dynamics always returns `Stopped`; it never proves absence
/// of a miss.
pub fn check_task_product(
    product: &TaskProductSystem<'_, '_>,
    limits: TaskProductSearchLimits,
) -> Result<TaskProductSearchOutcome, TaskProductSearchRefusal> {
    check_task_product_with_cancel(product, limits, &Cancel::new())
}

/// Search one task-product subject, polling the caller's cancellation handle
/// between product expansions.
#[implements("FR-249-AC-8", "FR-249-AC-9", "FR-249-AC-12")]
pub fn check_task_product_with_cancel(
    product: &TaskProductSystem<'_, '_>,
    limits: TaskProductSearchLimits,
    cancel: &Cancel,
) -> Result<TaskProductSearchOutcome, TaskProductSearchRefusal> {
    if cancel.poll() {
        return Ok(cancelled(cancel));
    }
    let configured_work = limits.max_work;
    let budget = Budget::from_settings(&limits, product.source().system().meter_limits(), cancel);
    // Keep simultaneous prefixes together. The successor cursor visits
    // them in prefix order and then keeps each miss ahead of later ones
    // while exploring its continuations.
    #[allow(
        clippy::mutable_key_type,
        reason = "exact rationals cache integer representations; their numeric ordering and equality never mutate"
    )]
    let mut queue = BTreeMap::<QueuePosition, VecDeque<Pending>>::new();
    for (initial_state, state) in product
        .initial()
        .map_err(TaskProductSearchRefusal::TimedSource)?
        .into_iter()
        .enumerate()
    {
        enqueue(
            &mut queue,
            Pending {
                state,
                trace: TaskProductTrace {
                    initial_state,
                    steps: Vec::new(),
                    lasso_entry: None,
                },
                delay_since_step: zero(),
                depth: 0,
                lasso_history: Vec::new(),
                first_miss: None,
            },
        );
    }
    let mut visited = BTreeSet::new();
    let mut expanded = 0_u64;
    let mut transitions = 0_u64;
    let mut unresolved = Vec::new();
    let mut best = None::<RankedRefutation>;
    while let Some(mut pending) = pop_earliest(&mut queue) {
        if cancel.poll() {
            return Ok(cancelled(cancel));
        }
        if let Some(candidate) = best.take_if(|candidate| {
            pending.first_miss.as_ref() != Some(&candidate.miss)
                || (u64::try_from(candidate.loop_rank.0) == Ok(candidate.miss.steps)
                    && pending.state.now().sub(&candidate.miss.time) > candidate.loop_rank.1)
        }) {
            if unresolved.is_empty() {
                return Ok(candidate.outcome());
            }
            // Later miss candidates cannot settle an earlier open frontier.
            break;
        }
        let before_miss = !pending.state.deadline_missed();
        let key = product.state_key(&pending.state)?;
        if before_miss && visited.contains(&key) {
            continue;
        }
        if let Err(stop) = budget.charge(Setting::TaskProductMaxWork, 1) {
            return Ok(expansion_stopped(
                stop,
                cancel,
                configured_work,
                key,
                pending,
                unresolved,
                (expanded, transitions),
            ));
        }
        expanded += 1;
        let queue_cap_blocked = product
            .queue_cap_blocked(&pending.state)
            .map_err(TaskProductSearchRefusal::TimedSource)?;
        let mut funded_source_steps = None;
        // A deadline miss becomes a refutation only once this same path has
        // a replayable positive-time continuation. The miss latch remains in
        // the state while the search follows the product to its loop entry.
        if pending.state.deadline_missed() && pending.delay_since_step.is_zero() {
            // Start a continuation only after all currently enabled source
            // releases have been settled. Otherwise an irrelevant source
            // self-loop can close the lasso before the next periodic release
            // and put that activation in the loop instead of the miss stem.
            let source_steps = product.source_steps(&pending.state);
            let activation_due = match &source_steps {
                Ok(steps) => steps.iter().any(|step| !step.activations.is_empty()),
                Err(_) => true,
            };
            funded_source_steps = Some(source_steps);
            if !activation_due && !queue_cap_blocked {
                let lasso_key = product.lasso_state_key(&pending.state)?;
                let closes = |visit: &&LassoVisit| {
                    visit.state_key == lasso_key && pending.state.now() > &visit.now
                };
                let visit = pending.lasso_history.iter().find(closes);
                if let Some(visit) = visit.filter(|_| unresolved.is_empty()) {
                    pending.trace.lasso_entry = Some(visit.trace_position);
                    RankedRefutation::retain(
                        &mut best,
                        pending.first_miss.as_ref(),
                        pending.trace,
                        visit.trace_position,
                        pending.state.now().sub(&visit.now),
                    );
                    continue;
                }
                if pending
                    .lasso_history
                    .iter()
                    .any(|visit| visit.state_key == lasso_key && &visit.now == pending.state.now())
                {
                    // A zero-time return cannot improve a continuation.
                    continue;
                }
                pending.lasso_history.push(LassoVisit {
                    state_key: lasso_key,
                    now: pending.state.now().clone(),
                    trace_position: pending.trace.steps.len(),
                });
            }
        }
        if before_miss {
            // Before the first miss, exact observationally equal product
            // states have identical futures. Keep only their earliest visit;
            // the time-ordered queue therefore retains the earliest possible
            // deadline-miss path while collapsing repeated periodic schedules.
            // After a miss, preserve each path's continuation history until a
            // replayable lasso or queue-growth witness is found.
            if !visited.insert(key.clone()) {
                continue;
            }
        }
        if queue_cap_blocked {
            unresolved.push(TaskProductSearchFrontier {
                state_key: key.clone(),
                depth: pending.depth,
                trace: pending.trace.clone(),
                final_delay: pending.delay_since_step.clone(),
                stop: TaskProductSearchStop::QueueOverflow,
            });
        }
        match funded_source_steps.unwrap_or_else(|| product.source_steps(&pending.state)) {
            Ok(steps) => {
                let source_key = product.source().state_key(pending.state.source()).ok();
                let canonical_release = steps
                    .iter()
                    .filter(|step| step.activations.len() == 1)
                    .filter(|step| {
                        source_key.as_ref().is_some_and(|key| {
                            product
                                .source()
                                .state_key(step.state.source())
                                .ok()
                                .as_ref()
                                == Some(key)
                        })
                    })
                    .map(|step| step.activations[0].task.as_str())
                    .min()
                    .map(str::to_owned);
                for step in steps {
                    if step.activations.len() == 1
                        && canonical_release.as_ref().is_some_and(|canonical| {
                            step.activations[0].task.as_str() != canonical
                                && source_key.as_ref().is_some_and(|key| {
                                    product
                                        .source()
                                        .state_key(step.state.source())
                                        .ok()
                                        .as_ref()
                                        == Some(key)
                                })
                        })
                    {
                        // Equivalent self-loop releases commute across task
                        // identities. Keep their declaration order once so
                        // simultaneous releases do not permute the queue.
                        continue;
                    }
                    if step.unresolved_demand {
                        unresolved.push(TaskProductSearchFrontier {
                            state_key: key.clone(),
                            depth: pending.depth,
                            trace: pending.trace.clone(),
                            final_delay: pending.delay_since_step.clone(),
                            stop: TaskProductSearchStop::UnresolvedChoice,
                        });
                    }
                    let identities = step.transitions();
                    if !identities.is_empty() {
                        let mut trace = pending.trace.clone();
                        for (index, identity) in identities.iter().cloned().enumerate() {
                            trace.steps.push(TaskProductTraceStep {
                                delay: if index == 0 {
                                    pending.delay_since_step.clone()
                                } else {
                                    zero()
                                },
                                transition: identity,
                            });
                        }
                        let identity_count = u64::try_from(identities.len()).unwrap_or(u64::MAX);
                        enqueue(
                            &mut queue,
                            Pending {
                                state: step.state.clone(),
                                trace,
                                delay_since_step: zero(),
                                depth: pending.depth.saturating_add(identity_count),
                                lasso_history: pending.lasso_history.clone(),
                                first_miss: pending.first_miss.clone(),
                            },
                        );
                        transitions = transitions.saturating_add(identity_count);
                    }
                }
            }
            Err(TaskProductMoveRefusal::VariableJitter) => {
                unresolved.push(TaskProductSearchFrontier {
                    state_key: key.clone(),
                    depth: pending.depth,
                    trace: pending.trace.clone(),
                    final_delay: pending.delay_since_step.clone(),
                    stop: TaskProductSearchStop::UnresolvedChoice,
                });
            }
            Err(TaskProductMoveRefusal::OccurrenceOverflow) => {
                return Err(TaskProductSearchRefusal::ProductExpansion);
            }
            Err(TaskProductMoveRefusal::TimedSource(stop)) => {
                return Err(TaskProductSearchRefusal::TimedSource(stop));
            }
        }
        for step in product.scheduler_steps(&pending.state) {
            let mut trace = pending.trace.clone();
            trace.steps.push(TaskProductTraceStep {
                delay: pending.delay_since_step.clone(),
                transition: step.transition(),
            });
            let depth = pending.depth.saturating_add(1);
            let first_miss = if step.identity.action == TaskTransitionAction::DeadlineMiss {
                Some(Rc::new(MissRank {
                    time: step.state.now().clone(),
                    steps: depth,
                    task: step.identity.task.clone(),
                    job: step.identity.job,
                }))
            } else {
                pending.first_miss.clone()
            };
            enqueue(
                &mut queue,
                Pending {
                    state: step.state,
                    trace,
                    delay_since_step: zero(),
                    depth,
                    lasso_history: pending.lasso_history.clone(),
                    first_miss,
                },
            );
            transitions = transitions.saturating_add(1);
        }
        let delays = product
            .next_event_delays(&pending.state)
            .map_err(TaskProductSearchRefusal::TimedSource)?;
        for delay in delays {
            let Some(state) = product
                .delay(&pending.state, &delay)
                .map_err(TaskProductSearchRefusal::TimedSource)?
            else {
                continue;
            };
            let pending_delay = pending.delay_since_step.add(&delay);
            enqueue(
                &mut queue,
                Pending {
                    state,
                    trace: pending.trace.clone(),
                    delay_since_step: pending_delay,
                    depth: pending.depth,
                    lasso_history: pending.lasso_history.clone(),
                    first_miss: pending.first_miss.clone(),
                },
            );
        }
        if pending.state.deadline_missed()
            && unresolved.is_empty()
            && !queue_cap_blocked
            && pending.state.jobs().is_empty()
            && product.scheduler_steps(&pending.state).is_empty()
            && product
                .source()
                .steps(pending.state.source())
                .map_err(TaskProductSearchRefusal::TimedSource)?
                .is_empty()
            && product
                .source()
                .is_quiescent(pending.state.source().discrete())
                .map_err(TaskProductSearchRefusal::TimedSource)?
        {
            let next_bound = product
                .next_event_delays(&pending.state)
                .map_err(TaskProductSearchRefusal::TimedSource)?
                .into_iter()
                .min();
            let positive_delay = next_bound
                .and_then(|bound| {
                    bound.div(&Rational::from_integer(filament_exact::Integer::from(
                        2_i64,
                    )))
                })
                .unwrap_or_else(one);
            let entry = pending.trace.steps.len();
            let mut trace = pending.trace;
            let loop_delay = pending.delay_since_step.add(&positive_delay);
            trace.steps.push(TaskProductTraceStep {
                delay: loop_delay.clone(),
                transition: fsl_foundation::task_transition::TaskProductTransition::TerminalStutter,
            });
            trace.lasso_entry = Some(entry);
            if product.replay_trace_states(&trace).is_ok() {
                RankedRefutation::retain(
                    &mut best,
                    pending.first_miss.as_ref(),
                    trace,
                    entry,
                    loop_delay,
                );
            }
        }
    }
    if cancel.poll() {
        return Ok(cancelled(cancel));
    }
    if unresolved.is_empty() {
        if let Some(candidate) = best {
            return Ok(candidate.outcome());
        }
    }
    Ok(TaskProductSearchOutcome::Stopped {
        cause: if unresolved
            .iter()
            .any(|frontier| frontier.stop == TaskProductSearchStop::QueueOverflow)
        {
            TaskProductSearchStop::QueueOverflow
        } else if unresolved.is_empty() {
            TaskProductSearchStop::RegionClosureRequired
        } else {
            TaskProductSearchStop::UnresolvedChoice
        },
        frontier: unresolved,
        expanded,
        transitions,
    })
}

fn expansion_stopped(
    stop: BudgetStop,
    cancel: &Cancel,
    configured_work: u64,
    state_key: Vec<u8>,
    pending: Pending,
    unresolved: Vec<TaskProductSearchFrontier>,
    progress: (u64, u64),
) -> TaskProductSearchOutcome {
    if matches!(stop, BudgetStop::Cancelled(_)) {
        return cancelled(cancel);
    }
    let cause = TaskProductSearchStop::WorkLimit(configured_work);
    let frontier = std::iter::once(TaskProductSearchFrontier {
        state_key,
        depth: pending.depth,
        trace: pending.trace,
        final_delay: pending.delay_since_step,
        stop: cause,
    })
    .chain(unresolved)
    .collect();
    let (expanded, transitions) = progress;
    TaskProductSearchOutcome::Stopped {
        cause,
        frontier,
        expanded,
        transitions,
    }
}

fn cancelled(cancel: &Cancel) -> TaskProductSearchOutcome {
    TaskProductSearchOutcome::Stopped {
        cause: TaskProductSearchStop::Cancelled(cancel.cause().unwrap_or(CancelCause::Requested)),
        frontier: Vec::new(),
        expanded: 0,
        transitions: 0,
    }
}

/// The canonical refutation tried first when every task has a fixed work
/// demand and no jitter; otherwise nothing is tried and no work is spent.
#[allow(
    clippy::mutable_key_type,
    reason = "exact rationals cache integer representations; their numeric ordering and equality never mutate"
)]
fn enqueue(queue: &mut BTreeMap<QueuePosition, VecDeque<Pending>>, pending: Pending) {
    let now = pending.state.now();
    let position = match &pending.first_miss {
        None => QueuePosition {
            time: now.clone(),
            phase: QueuePhase::BeforeMiss(pending.depth),
        },
        Some(miss) => QueuePosition {
            time: miss.time.clone(),
            phase: QueuePhase::Continuation {
                miss: Rc::clone(miss),
                at: now.clone(),
                steps: pending.depth,
            },
        },
    };
    queue.entry(position).or_default().push_back(pending);
}

#[allow(
    clippy::mutable_key_type,
    reason = "exact rationals cache integer representations; their numeric ordering and equality never mutate"
)]
fn pop_earliest(queue: &mut BTreeMap<QueuePosition, VecDeque<Pending>>) -> Option<Pending> {
    let mut first = queue.first_entry()?;
    let pending = first.get_mut().pop_front();
    if first.get().is_empty() {
        first.remove();
    }
    pending
}

fn zero() -> Rational {
    Rational::from_integer(filament_exact::Integer::zero())
}

fn one() -> Rational {
    Rational::from_integer(filament_exact::Integer::one())
}
