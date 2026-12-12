// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent native scheduler-control projection to the quotient key.

use ix_trace_rs::implements;

use fsl_eval::simulation::model::{AllowancePhase, JobPhase, TaskLocation};
use fsl_eval::simulation::StateKey;

use super::super::super::super::task_product::{
    TaskArrivalPhase, TaskJobPhase, TaskLiveJob, TaskSchedulerControl,
};
use super::funding::{self, Checked};
use super::kernel::TaskKernel;

impl TaskKernel<'_, '_, '_> {
    /// Construct the canonical queue independently of certificate listing order.
    #[implements("FR-249-AC-3")]
    pub(in super::super) fn product_key(&self, at: &TaskLocation) -> Checked<StateKey> {
        funding::spend(self.funding, 1)?;
        let control = at.control();
        let mut jobs = Vec::new();
        let mut queue = Vec::new();
        for (position, job) in control.jobs.iter().enumerate() {
            funding::spend(self.funding, 1)?;
            funding::transition_clone_work(self.funding, &job.release)?;
            let rank = self.rank(control, position)?;
            let phase = match job.phase {
                JobPhase::Pending => TaskJobPhase::Pending,
                JobPhase::Ready => TaskJobPhase::Ready,
                JobPhase::Running => TaskJobPhase::Running,
            };
            if phase == TaskJobPhase::Ready {
                funding::push(self.funding, &mut queue, (job.task_index, rank))?;
            }
            funding::push(
                self.funding,
                &mut jobs,
                TaskLiveJob {
                    task: job.task_index,
                    rank,
                    slot: job.slot,
                    phase,
                    started: job.started,
                    allowance: AllowancePhase::Lo,
                    release: job.release.clone(),
                },
            )?;
        }
        funding::sort(self.funding, &mut queue, Ord::cmp)?;
        let native = TaskSchedulerControl {
            arrivals: funding::map(self.funding, &control.arrival_started, |started| {
                if *started {
                    TaskArrivalPhase::Arrived
                } else {
                    TaskArrivalPhase::NotArrived
                }
            })?,
            jobs,
            queue,
            mode: control.mode,
            pending_budget_changes: Vec::new(),
            missed: control.missed,
        };
        super::key::encode(at.source_key(), &native, self.funding)
    }
}
