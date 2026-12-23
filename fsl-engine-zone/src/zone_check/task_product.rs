// SPDX-License-Identifier: AGPL-3.0-or-later
//! The dedicated EN-6 bounded search seam for a checked task-derived timed
//! subject. Source-only `TimedSystem` searches remain in `search.rs`.

use std::cmp::Ordering;
use std::collections::{BTreeSet, VecDeque};

use filament_exact::{Cancel, CancelCause, Rational, Stop, StorageBox};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    TaskProductMoveRefusal, TaskProductState, TaskProductStateKeyRefusal, TaskProductSystem,
    TaskProductTrace, TaskProductTraceStep, TimedStop,
};
use fsl_foundation::setting::Setting;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::task_transition::TaskProductTransition;

use super::search::counted;
use crate::numbers::Numbers;

/// The most steps the canonical refutation takes from the search bound, so
/// the general search keeps the rest.
const CANONICAL_REFUTATION_MAX_STEPS: u64 = 512;

/// Why the dedicated task-product search returned no settled result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TaskProductSearchStop {
    /// The route stopped at a cooperative poll, or the search reached its
    /// `task_product.max_steps` bound.
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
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

impl TaskProductSearchStop {
    /// Whether the concrete search stopped at its own step bound. The bound
    /// limits only this search: the symbolic proof is still owed.
    #[must_use]
    pub fn reached_step_bound(&self) -> bool {
        matches!(self, Self::Stopped(stop)
            if stop.cause == StopCause::SearchLimit
                && stop.setting == Some(Setting::TaskProductMaxWork.name()))
    }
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
    pub final_delay: StorageBox<Rational>,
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
    /// The route stopped during a cooperative search poll.
    #[error("the task-product search stopped at a route poll")]
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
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
    delay_since_step: StorageBox<Rational>,
    depth: u64,
    lasso_history: Vec<LassoVisit>,
}

struct LassoVisit {
    state_key: Vec<u8>,
    now: StorageBox<Rational>,
    trace_position: usize,
}

/// Search one task-product subject for at most `max_steps` expansions (the
/// `task_product.max_steps` setting), polling the route's cancellation
/// between canonical and general product expansions.
///
/// This provider returns a refutation only when a concrete task path misses a
/// deadline and its trace closes a positive-delay repeated state. Exhaustion
/// or unresolved dynamics always returns `Stopped`; it never proves absence
/// of a miss.
pub fn check_task_product(
    product: &TaskProductSystem<'_, '_>,
    max_steps: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<TaskProductSearchOutcome, TaskProductSearchRefusal> {
    let cancel = ctx.bounds().cancel();
    if cancel.poll() {
        return Ok(cancelled(cancel));
    }
    let builder = ctx.builder().clone();
    let num = Numbers::under(ctx.bounds(), &builder);
    let preferred_refutation = match preferred_refutation(product, max_steps, ctx) {
        Ok(result) => result,
        Err(TaskProductSearchRefusal::Stopped(stop)) => {
            return Ok(TaskProductSearchOutcome::Stopped {
                cause: TaskProductSearchStop::Stopped(stop),
                frontier: Vec::new(),
                expanded: 0,
                transitions: 0,
            })
        }
        Err(error) => return Err(error),
    };
    if let Some(refutation) = preferred_refutation {
        return Ok(TaskProductSearchOutcome::Refuted(refutation));
    }
    let zero = held(&num, num.zero().map_err(stopped)?)?;
    // Process concrete events by absolute time so the first refutation is the
    // earliest deadline miss; within a timestamp, continue one path before
    // branching across every same-time transition ordering.
    let mut queue = EventQueue::default();
    for (initial_state, state) in product
        .initial(ctx)
        .map_err(TaskProductSearchRefusal::TimedSource)?
        .into_iter()
        .enumerate()
    {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        queue.push(
            &num,
            Pending {
                state,
                trace: TaskProductTrace {
                    initial_state,
                    steps: Vec::new(),
                    lasso_entry: None,
                },
                delay_since_step: zero.clone(),
                depth: 0,
                lasso_history: Vec::new(),
            },
        )?;
    }
    let mut visited = BTreeSet::new();
    let mut expanded = 0_u64;
    let mut transitions = 0_u64;
    let mut unresolved = Vec::new();
    while let Some(mut pending) = queue.pop_earliest() {
        if let Err(stop) = ctx.poll() {
            return Ok(TaskProductSearchOutcome::Stopped {
                cause: TaskProductSearchStop::Stopped(stop),
                frontier: unresolved,
                expanded,
                transitions,
            });
        }
        if cancel.poll() {
            return Ok(cancelled(cancel));
        }
        let queue_cap_blocked = product
            .queue_cap_blocked(&pending.state, ctx)
            .map_err(TaskProductSearchRefusal::TimedSource)?;
        // A deadline miss becomes a refutation only once this same path has
        // a replayable positive-time continuation. The miss latch remains in
        // the state while the search follows the product to its loop entry.
        if pending.state.deadline_missed() && pending.delay_since_step.is_zero() {
            // Start a continuation only after all currently enabled source
            // releases have been settled. Otherwise an irrelevant source
            // self-loop can close the lasso before the next periodic release
            // and put that activation in the loop instead of the miss stem.
            let activation_due = match product.source_steps(&pending.state, ctx) {
                Ok(steps) => {
                    let mut due = false;
                    for step in &steps {
                        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                        due |= !step.activations.is_empty();
                    }
                    due
                }
                Err(TaskProductMoveRefusal::TimedSource(
                    fsl_eval::simulation::model::TimedStop::PredicateStopped(stop),
                )) => {
                    return Err(TaskProductSearchRefusal::TimedSource(
                        fsl_eval::simulation::model::TimedStop::PredicateStopped(stop),
                    ))
                }
                Err(TaskProductMoveRefusal::TimedSource(
                    fsl_eval::simulation::model::TimedStop::Expansion(expansion),
                )) if matches!(&expansion, ExpansionFailure::Stopped(_)) => {
                    return Err(TaskProductSearchRefusal::TimedSource(
                        fsl_eval::simulation::model::TimedStop::Expansion(expansion),
                    ));
                }
                Err(_) => true,
            };
            if !activation_due && !queue_cap_blocked {
                let lasso_key = product.lasso_state_key(&pending.state, ctx)?;
                if let Some(position) = lasso_return(
                    &num,
                    &pending.lasso_history,
                    &lasso_key,
                    pending.state.now(),
                    ctx,
                )? {
                    pending.trace.lasso_entry = Some(position);
                    return Ok(TaskProductSearchOutcome::Refuted(
                        TaskProductSearchRefutation {
                            trace: pending.trace,
                        },
                    ));
                }
                pending.lasso_history.push(LassoVisit {
                    state_key: lasso_key,
                    now: held_copy(&num, pending.state.now())?,
                    trace_position: pending.trace.steps.len(),
                });
            }
        }
        // A loop closes and replays on exact elapsed times, so the sporadic
        // saturation holds only before the first miss.
        let key = if pending.state.deadline_missed() {
            product.state_key(&pending.state, ctx)?
        } else {
            product.search_state_key(&pending.state, ctx)?
        };
        if !pending.state.deadline_missed() || pending.delay_since_step.is_zero() {
            // Before the first miss, states with equal search keys have
            // identical futures. Keep only their earliest visit; the
            // time-ordered queue therefore retains the earliest possible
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
                trace: copy_trace(&pending.trace, ctx)?,
                final_delay: pending.delay_since_step.clone(),
                stop: TaskProductSearchStop::QueueOverflow,
            });
        }
        if let Err(stop) = counted(ctx.route(), Setting::TaskProductMaxWork, max_steps) {
            let frontier = std::iter::once(TaskProductSearchFrontier {
                state_key: key,
                depth: pending.depth,
                trace: pending.trace,
                final_delay: pending.delay_since_step,
                stop: TaskProductSearchStop::Stopped(stop.clone()),
            })
            .chain(unresolved)
            .collect();
            return Ok(TaskProductSearchOutcome::Stopped {
                cause: TaskProductSearchStop::Stopped(stop),
                frontier,
                expanded,
                transitions,
            });
        }
        expanded = expanded.saturating_add(1);
        match product.source_steps(&pending.state, ctx) {
            Ok(steps) => {
                let source_key = match product.source().state_key(pending.state.source(), ctx) {
                    Ok(key) => Some(key),
                    Err(fsl_eval::simulation::model::ModelKeyError::Stopped(stop)) => {
                        return Err(TaskProductSearchRefusal::StateKey(
                            TaskProductStateKeyRefusal::Stopped(stop),
                        ));
                    }
                    Err(_) => None,
                };
                let mut canonical_release: Option<String> = None;
                for step in &steps {
                    ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                    let same_source = if step.activations.len() == 1 {
                        match product.source().state_key(step.state.source(), ctx) {
                            Ok(key) => source_key.as_ref() == Some(&key),
                            Err(fsl_eval::simulation::model::ModelKeyError::Stopped(stop)) => {
                                return Err(TaskProductSearchRefusal::StateKey(
                                    TaskProductStateKeyRefusal::Stopped(stop),
                                ));
                            }
                            Err(_) => false,
                        }
                    } else {
                        false
                    };
                    if same_source {
                        let task = step.activations[0].task.as_str();
                        if canonical_release
                            .as_ref()
                            .map_or(true, |best| task < best.as_str())
                        {
                            canonical_release = Some(task.to_owned());
                        }
                    }
                }
                for step in steps {
                    ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                    let equivalent_noncanonical_release = if step.activations.len() == 1
                        && canonical_release
                            .as_ref()
                            .is_some_and(|canonical| step.activations[0].task.as_str() != canonical)
                    {
                        match product.source().state_key(step.state.source(), ctx) {
                            Ok(step_key) => source_key.as_ref() == Some(&step_key),
                            Err(fsl_eval::simulation::model::ModelKeyError::Stopped(stop)) => {
                                return Err(TaskProductSearchRefusal::StateKey(
                                    TaskProductStateKeyRefusal::Stopped(stop),
                                ));
                            }
                            Err(_) => false,
                        }
                    } else {
                        false
                    };
                    if equivalent_noncanonical_release {
                        // Equivalent self-loop releases commute across task
                        // identities. Keep their declaration order once so
                        // simultaneous releases do not permute the queue.
                        continue;
                    }
                    if step.unresolved_demand {
                        unresolved.push(TaskProductSearchFrontier {
                            state_key: key.clone(),
                            depth: pending.depth,
                            trace: copy_trace(&pending.trace, ctx)?,
                            final_delay: pending.delay_since_step.clone(),
                            stop: TaskProductSearchStop::UnresolvedChoice,
                        });
                    }
                    let identity_count = if step.activations.is_empty() {
                        1
                    } else {
                        u64::try_from(step.activations.len()).unwrap_or(u64::MAX)
                    };
                    let mut trace = copy_trace(&pending.trace, ctx)?;
                    if step.activations.is_empty() {
                        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                        trace.steps.push(TaskProductTraceStep {
                            delay: pending.delay_since_step.clone(),
                            transition: TaskProductTransition::Source(
                                step.source.transition().clone(),
                            ),
                        });
                    } else {
                        for (index, identity) in step.activations.iter().enumerate() {
                            ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                            trace.steps.push(TaskProductTraceStep {
                                delay: if index == 0 {
                                    pending.delay_since_step.clone()
                                } else {
                                    zero.clone()
                                },
                                transition: TaskProductTransition::Task(Box::new(identity.clone())),
                            });
                        }
                    }
                    queue.push(
                        &num,
                        Pending {
                            state: step.state.clone(),
                            trace,
                            delay_since_step: zero.clone(),
                            depth: pending.depth.saturating_add(identity_count),
                            lasso_history: copy_lasso_history(&pending.lasso_history, ctx)?,
                        },
                    )?;
                    transitions = transitions.saturating_add(identity_count);
                }
            }
            Err(TaskProductMoveRefusal::VariableJitter) => {
                unresolved.push(TaskProductSearchFrontier {
                    state_key: key.clone(),
                    depth: pending.depth,
                    trace: copy_trace(&pending.trace, ctx)?,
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
        let scheduler_steps = product
            .scheduler_steps(&pending.state, ctx)
            .map_err(stopped)?;
        let scheduler_idle = scheduler_steps.is_empty();
        for step in scheduler_steps {
            ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
            let mut trace = copy_trace(&pending.trace, ctx)?;
            trace.steps.push(TaskProductTraceStep {
                delay: pending.delay_since_step.clone(),
                transition: step.transition(),
            });
            queue.push(
                &num,
                Pending {
                    state: step.state,
                    trace,
                    delay_since_step: zero.clone(),
                    depth: pending.depth.saturating_add(1),
                    lasso_history: copy_lasso_history(&pending.lasso_history, ctx)?,
                },
            )?;
            transitions = transitions.saturating_add(1);
        }
        let delays = product
            .next_event_delays(&pending.state, ctx)
            .map_err(TaskProductSearchRefusal::TimedSource)?;
        for delay in &delays {
            ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
            let Some(state) = product
                .delay(&pending.state, delay, ctx)
                .map_err(TaskProductSearchRefusal::TimedSource)?
            else {
                continue;
            };
            let pending_delay = held(
                &num,
                num.add(&pending.delay_since_step, delay).map_err(stopped)?,
            )?;
            queue.push(
                &num,
                Pending {
                    state,
                    trace: copy_trace(&pending.trace, ctx)?,
                    delay_since_step: pending_delay,
                    depth: pending.depth,
                    lasso_history: copy_lasso_history(&pending.lasso_history, ctx)?,
                },
            )?;
        }
        if pending.state.deadline_missed()
            && !queue_cap_blocked
            && pending.state.jobs().is_empty()
            && scheduler_idle
            && product
                .source()
                .steps(pending.state.source(), ctx)
                .map_err(TaskProductSearchRefusal::TimedSource)?
                .is_empty()
            && product
                .source()
                .is_quiescent(pending.state.source().discrete(), ctx)
                .map_err(TaskProductSearchRefusal::TimedSource)?
        {
            let positive_delay = match earliest(&num, &delays, ctx)? {
                Some(bound) => {
                    let two = num.count(2).map_err(stopped)?;
                    num.div(bound, &two).map_err(stopped)?
                }
                None => None,
            };
            let positive_delay = match positive_delay {
                Some(delay) => delay,
                None => num.one().map_err(stopped)?,
            };
            let entry = pending.trace.steps.len();
            let mut trace = pending.trace;
            trace.steps.push(TaskProductTraceStep {
                delay: held(
                    &num,
                    num.add(&pending.delay_since_step, &positive_delay)
                        .map_err(stopped)?,
                )?,
                transition: fsl_foundation::task_transition::TaskProductTransition::TerminalStutter,
            });
            trace.lasso_entry = Some(entry);
            match product.replay_trace_states(&trace, ctx) {
                Ok(_) => {
                    return Ok(TaskProductSearchOutcome::Refuted(
                        TaskProductSearchRefutation { trace },
                    ));
                }
                Err(fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                    TimedStop::PredicateStopped(stop),
                )) => {
                    return Err(TaskProductSearchRefusal::TimedSource(
                        TimedStop::PredicateStopped(stop),
                    ));
                }
                Err(fsl_eval::simulation::model::TaskProductReplayRefusal::TimedSource(
                    TimedStop::Expansion(expansion),
                )) if matches!(&expansion, ExpansionFailure::Stopped(_)) => {
                    return Err(TaskProductSearchRefusal::TimedSource(TimedStop::Expansion(
                        expansion,
                    )));
                }
                Err(_) => {}
            }
        }
    }
    let mut queue_cap = false;
    for frontier in &unresolved {
        if let Err(stop) = ctx.poll() {
            return Ok(TaskProductSearchOutcome::Stopped {
                cause: TaskProductSearchStop::Stopped(stop),
                frontier: unresolved,
                expanded,
                transitions,
            });
        }
        queue_cap |= frontier.stop == TaskProductSearchStop::QueueOverflow;
    }
    Ok(TaskProductSearchOutcome::Stopped {
        cause: if queue_cap {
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

fn cancelled(cancel: &Cancel) -> TaskProductSearchOutcome {
    TaskProductSearchOutcome::Stopped {
        cause: TaskProductSearchStop::Cancelled(cancel.cause().unwrap_or(CancelCause::Requested)),
        frontier: Vec::new(),
        expanded: 0,
        transitions: 0,
    }
}

fn copy_trace(
    trace: &TaskProductTrace,
    ctx: &EvalContext<'_>,
) -> Result<TaskProductTrace, TaskProductSearchRefusal> {
    let mut steps = Vec::with_capacity(trace.steps.len());
    for step in &trace.steps {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        steps.push(TaskProductTraceStep {
            delay: step.delay.clone(),
            transition: step.transition.clone(),
        });
    }
    Ok(TaskProductTrace {
        initial_state: trace.initial_state,
        steps,
        lasso_entry: trace.lasso_entry,
    })
}

fn copy_lasso_history(
    history: &[LassoVisit],
    ctx: &EvalContext<'_>,
) -> Result<Vec<LassoVisit>, TaskProductSearchRefusal> {
    let mut copied = Vec::with_capacity(history.len());
    for visit in history {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        let mut state_key = Vec::with_capacity(visit.state_key.len());
        for chunk in visit.state_key.chunks(4096) {
            ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
            state_key.extend_from_slice(chunk);
        }
        copied.push(LassoVisit {
            state_key,
            now: visit.now.clone(),
            trace_position: visit.trace_position,
        });
    }
    Ok(copied)
}

/// The canonical refutation tried first when every task has a fixed demand
/// and no jitter.
fn preferred_refutation(
    product: &TaskProductSystem<'_, '_>,
    max_steps: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TaskProductSearchRefutation>, TaskProductSearchRefusal> {
    let mut no_jitter = true;
    for task in product.plan().task_set.tasks() {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        no_jitter &= task.jitter().is_zero();
    }
    if product.plan().has_fixed_work_demand() && no_jitter {
        canonical_refutation(product, max_steps, ctx)
    } else {
        Ok(None)
    }
}

fn canonical_refutation(
    product: &TaskProductSystem<'_, '_>,
    max_steps: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TaskProductSearchRefutation>, TaskProductSearchRefusal> {
    let builder = ctx.builder().clone();
    let num = Numbers::under(ctx.bounds(), &builder);
    let zero = held(&num, num.zero().map_err(stopped)?)?;
    let mut taken = 0_u64;
    for (initial_state, mut state) in product
        .initial(ctx)
        .map_err(TaskProductSearchRefusal::TimedSource)?
        .into_iter()
        .enumerate()
    {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        let mut trace = TaskProductTrace {
            initial_state,
            steps: Vec::new(),
            lasso_entry: None,
        };
        let mut delay_since_step = zero.clone();
        let mut pre_miss = BTreeSet::new();
        let mut lasso_history = Vec::<LassoVisit>::new();
        loop {
            ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
            // A refused visit is not a stop here: the general search makes
            // the next visit and reports it with its frontier.
            if taken >= CANONICAL_REFUTATION_MAX_STEPS
                || counted(ctx.route(), Setting::TaskProductMaxWork, max_steps).is_err()
            {
                return Ok(None);
            }
            taken += 1;
            let queue_cap_blocked = product
                .queue_cap_blocked(&state, ctx)
                .map_err(TaskProductSearchRefusal::TimedSource)?;
            if state.deadline_missed() && delay_since_step.is_zero() && !queue_cap_blocked {
                let steps = match product.source_steps(&state, ctx) {
                    Ok(steps) => steps,
                    Err(TaskProductMoveRefusal::TimedSource(stop)) => {
                        return Err(TaskProductSearchRefusal::TimedSource(stop));
                    }
                    Err(_) => return Err(TaskProductSearchRefusal::ProductExpansion),
                };
                let mut activation_due = false;
                for step in &steps {
                    ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                    activation_due |= !step.activations.is_empty();
                }
                if !activation_due {
                    let key = product.lasso_state_key(&state, ctx)?;
                    if let Some(position) =
                        lasso_return(&num, &lasso_history, &key, state.now(), ctx)?
                    {
                        trace.lasso_entry = Some(position);
                        return Ok(Some(TaskProductSearchRefutation { trace }));
                    }
                    lasso_history.push(LassoVisit {
                        state_key: key,
                        now: held_copy(&num, state.now())?,
                        trace_position: trace.steps.len(),
                    });
                }
            }
            if !state.deadline_missed() {
                let key = product.search_state_key(&state, ctx)?;
                if !pre_miss.insert(key) {
                    break;
                }
            }

            let scheduler_steps = product.scheduler_steps(&state, ctx).map_err(stopped)?;
            if let Some(step) = scheduler_steps.into_iter().next() {
                trace.steps.push(TaskProductTraceStep {
                    delay: delay_since_step,
                    transition: step.transition(),
                });
                state = step.state;
                delay_since_step = zero.clone();
                continue;
            }

            let source_steps = match product.source_steps(&state, ctx) {
                Ok(steps) => steps,
                Err(TaskProductMoveRefusal::VariableJitter) => break,
                Err(TaskProductMoveRefusal::OccurrenceOverflow) => {
                    return Err(TaskProductSearchRefusal::ProductExpansion);
                }
                Err(TaskProductMoveRefusal::TimedSource(stop)) => {
                    return Err(TaskProductSearchRefusal::TimedSource(stop));
                }
            };
            let mut activating = None;
            for step in &source_steps {
                ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                if !step.activations.is_empty()
                    && activating.map_or(
                        true,
                        |best: &fsl_eval::simulation::model::TaskProductSourceStep| {
                            step.activations[0].task < best.activations[0].task
                        },
                    )
                {
                    activating = Some(step);
                }
            }
            if let Some(step) = activating {
                for (index, identity) in step.activations.iter().enumerate() {
                    ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                    trace.steps.push(TaskProductTraceStep {
                        delay: if index == 0 {
                            delay_since_step.clone()
                        } else {
                            zero.clone()
                        },
                        transition: TaskProductTransition::Task(Box::new(identity.clone())),
                    });
                }
                state = step.state.clone();
                delay_since_step = zero.clone();
                continue;
            }

            let mut reached = None;
            for delay in product
                .next_event_delays(&state, ctx)
                .map_err(TaskProductSearchRefusal::TimedSource)?
            {
                ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
                if let Some(next) = product
                    .delay(&state, &delay, ctx)
                    .map_err(TaskProductSearchRefusal::TimedSource)?
                {
                    reached = Some((next, delay));
                    break;
                }
            }
            let Some((next, delay)) = reached else {
                break;
            };
            state = next;
            delay_since_step = held(&num, num.add(&delay_since_step, &delay).map_err(stopped)?)?;
        }
    }
    Ok(None)
}

/// The trace position of the latest earlier visit of `key` at a time before
/// `now`.
fn lasso_return(
    num: &Numbers<'_>,
    history: &[LassoVisit],
    key: &[u8],
    now: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<Option<usize>, TaskProductSearchRefusal> {
    for visit in history.iter().rev() {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        if visit.state_key == key && num.greater(now, &visit.now).map_err(stopped)? {
            return Ok(Some(visit.trace_position));
        }
    }
    Ok(None)
}

/// The least of `delays`, `None` for none.
fn earliest<'d>(
    num: &Numbers<'_>,
    delays: &'d [Rational],
    ctx: &EvalContext<'_>,
) -> Result<Option<&'d Rational>, TaskProductSearchRefusal> {
    let mut least: Option<&Rational> = None;
    for delay in delays {
        ctx.poll().map_err(TaskProductSearchRefusal::Stopped)?;
        least = match least {
            Some(held) if num.order(held, delay).map_err(stopped)? != Ordering::Greater => {
                Some(held)
            }
            _ => Some(delay),
        };
    }
    Ok(least)
}

/// The kernel stop `stop`, kept as the timed source's stop.
fn stopped(stop: Stop) -> TaskProductSearchRefusal {
    TaskProductSearchRefusal::TimedSource(TimedStop::from(stop))
}

/// `value` held under the bounds and storage of `num`.
fn held(
    num: &Numbers<'_>,
    value: Rational,
) -> Result<StorageBox<Rational>, TaskProductSearchRefusal> {
    StorageBox::admitted(value, num.bounds(), num.storage()).map_err(stopped)
}

/// A held copy of `value`.
fn held_copy(
    num: &Numbers<'_>,
    value: &Rational,
) -> Result<StorageBox<Rational>, TaskProductSearchRefusal> {
    held(num, num.copy(value).map_err(stopped)?)
}

/// The pending nodes by absolute time, earliest first.
#[derive(Default)]
struct EventQueue {
    slots: Vec<(StorageBox<Rational>, VecDeque<Pending>)>,
}

impl EventQueue {
    /// Queue `pending` at its state's time.
    fn push(
        &mut self,
        num: &Numbers<'_>,
        pending: Pending,
    ) -> Result<(), TaskProductSearchRefusal> {
        let time = pending.state.now();
        let (mut low, mut high) = (0, self.slots.len());
        while low < high {
            let middle = low + (high - low) / 2;
            match num.order(&self.slots[middle].0, time).map_err(stopped)? {
                Ordering::Less => low = middle + 1,
                Ordering::Greater => high = middle,
                Ordering::Equal => {
                    self.slots[middle].1.push_back(pending);
                    return Ok(());
                }
            }
        }
        let key = held_copy(num, time)?;
        self.slots.insert(low, (key, VecDeque::from([pending])));
        Ok(())
    }

    /// The most recently queued node of the earliest time.
    fn pop_earliest(&mut self) -> Option<Pending> {
        let slot = self.slots.first_mut()?;
        let pending = slot.1.pop_back();
        if slot.1.is_empty() {
            self.slots.remove(0);
        }
        pending
    }
}
