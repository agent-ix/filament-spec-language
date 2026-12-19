// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed model expansion dispatch for a prepared, worker-local evaluator
//! cohort. The route coordinator keeps discovery and canonical ordering; each
//! worker executes only the expansion jobs assigned to its local bound view.

use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    BoundModelSystem, ModelFinding, ModelKeyExpansionError, ModelSimState,
};
use fsl_eval::simulation::{Bounded, Expansion, ExpansionStop};
use std::collections::VecDeque;
use std::sync::{mpsc, Condvar, Mutex};

use super::check::ModelRunSystem;

enum Job {
    Enforced {
        position: usize,
        state: ModelSimState,
        replies: mpsc::Sender<EnforcedReply>,
    },
    Bounded {
        position: usize,
        state: ModelSimState,
        identity: IdentityLimits,
        replies: mpsc::Sender<BoundedReply>,
    },
}

type EnforcedReply = (
    usize,
    Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop>,
);
type BoundedReply = (
    usize,
    Result<Bounded<ModelTransition, ModelSimState>, ModelKeyExpansionError>,
);

/// Typed loss of every worker capable of answering an expansion request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct WorkerExpansionLost;

/// A persistent queue shared by the canonical coordinator and its prepared
/// workers. Worker systems and their `!Send` bindings remain on their owner
/// threads; only model states and result messages cross the queue.
pub(super) struct ModelExpansionWorkers {
    queue: Mutex<VecDeque<Job>>,
    wake: Condvar,
    workers: usize,
    stopped: std::sync::atomic::AtomicBool,
}

impl ModelExpansionWorkers {
    pub(super) fn new(workers: usize) -> Self {
        Self {
            queue: Mutex::new(VecDeque::new()),
            wake: Condvar::new(),
            workers,
            stopped: std::sync::atomic::AtomicBool::new(false),
        }
    }

    /// Serve route work until the coordinator closes the cohort.
    pub(super) fn serve(&self, system: &BoundModelSystem<'_>) {
        loop {
            let job = {
                let mut queue = self
                    .queue
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                while queue.is_empty() && !self.stopped.load(std::sync::atomic::Ordering::Acquire) {
                    queue = self
                        .wake
                        .wait(queue)
                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                }
                queue.pop_front()
            };
            let Some(job) = job else {
                return;
            };
            Self::execute(job, system);
        }
    }

    pub(super) fn stop(&self) {
        self.stopped
            .store(true, std::sync::atomic::Ordering::Release);
        self.queue
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
        self.wake.notify_all();
    }

    pub(super) fn expand_enforced<'a, System: ModelRunSystem<'a>>(
        &self,
        states: Vec<ModelSimState>,
        local: &System,
    ) -> Result<
        Vec<Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop>>,
        WorkerExpansionLost,
    > {
        let count = states.len();
        if count == 0 {
            return Ok(Vec::new());
        }
        if self.workers == 1 {
            return Ok(states
                .iter()
                .map(|state| local.enforced_for_run(state))
                .collect());
        }
        let (sender, receiver) = mpsc::channel();
        {
            let mut queue = self
                .queue
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if self.stopped.load(std::sync::atomic::Ordering::Acquire) {
                return Err(WorkerExpansionLost);
            }
            for (position, state) in states.into_iter().enumerate() {
                queue.push_back(Job::Enforced {
                    position,
                    state,
                    replies: sender.clone(),
                });
            }
        }
        drop(sender);
        self.wake.notify_all();
        let mut results = (0..count).map(|_| None).collect::<Vec<Option<_>>>();
        let mut received = 0;
        while received < count {
            let (position, result) = receiver.recv().map_err(|_| WorkerExpansionLost)?;
            if position >= results.len() || results[position].is_some() {
                return Err(WorkerExpansionLost);
            }
            results[position] = Some(result);
            received += 1;
        }
        Ok(results
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(WorkerExpansionLost)?)
    }

    pub(super) fn expand_bounded(
        &self,
        states: Vec<ModelSimState>,
        identity: IdentityLimits,
        local: &BoundModelSystem<'_>,
    ) -> Result<
        Vec<Result<Bounded<ModelTransition, ModelSimState>, ModelKeyExpansionError>>,
        WorkerExpansionLost,
    > {
        let count = states.len();
        if count == 0 {
            return Ok(Vec::new());
        }
        if self.workers == 1 {
            return Ok(states
                .iter()
                .map(|state| local.successors_bounded_with_identity(state, identity))
                .collect());
        }
        let (sender, receiver) = mpsc::channel();
        {
            let mut queue = self
                .queue
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if self.stopped.load(std::sync::atomic::Ordering::Acquire) {
                return Err(WorkerExpansionLost);
            }
            for (position, state) in states.into_iter().enumerate() {
                queue.push_back(Job::Bounded {
                    position,
                    state,
                    identity,
                    replies: sender.clone(),
                });
            }
        }
        drop(sender);
        self.wake.notify_all();
        let mut results = (0..count).map(|_| None).collect::<Vec<Option<_>>>();
        let mut received = 0;
        while received < count {
            let (position, result) = receiver.recv().map_err(|_| WorkerExpansionLost)?;
            if position >= results.len() || results[position].is_some() {
                return Err(WorkerExpansionLost);
            }
            results[position] = Some(result);
            received += 1;
        }
        Ok(results
            .into_iter()
            .collect::<Option<Vec<_>>>()
            .ok_or(WorkerExpansionLost)?)
    }

    fn execute(job: Job, system: &BoundModelSystem<'_>) {
        match job {
            Job::Enforced {
                position,
                state,
                replies,
            } => {
                let _ = replies.send((position, system.enforced_for_run(&state)));
            }
            Job::Bounded {
                position,
                state,
                identity,
                replies,
            } => {
                let _ = replies.send((
                    position,
                    system.successors_bounded_with_identity(&state, identity),
                ));
            }
        }
    }
}
