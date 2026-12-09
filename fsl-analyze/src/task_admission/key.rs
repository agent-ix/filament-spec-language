// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned FR-418 finite task-product key admission and encoding.
//!
//! Live jobs are named by rank and slot. The producer canonicalizes the stored
//! control and derives the task-search encoding; the checker recomputes keys
//! independently. Clock-valued quantities remain in the node's DBM.

use fsl_eval::simulation::model::{
    write_task_control, AllowancePhase, CriticalityMode, LiveJob, TaskKeyControl, TaskKeyJob,
    TaskKeyPending,
};
use fsl_eval::simulation::StateKey;
use fsl_replay::{TaskArrivalPhase, TaskJobPhase, TaskProductKeyRefusal, TaskSchedulerControl};
use ix_trace_rs::implements;

/// The job's rank among preceding jobs of its task, without a saturating cast.
#[implements("FSpec-FR-418-AC-13")]
pub(crate) fn live_job_rank(jobs: &[LiveJob], position: usize) -> Option<u64> {
    let task = jobs.get(position)?.task_index;
    let preceding = jobs[..position]
        .iter()
        .filter(|job| job.task_index == task)
        .count();
    u64::try_from(preceding).ok()
}

/// FSpec FR-418's task-product state key `s`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TaskProductKey {
    source: StateKey,
    control: TaskSchedulerControl,
}

impl TaskProductKey {
    /// Builds the canonical key of a source state and scheduler control. The
    /// jobs and pending changes are put in `(task, rank)` order, so two
    /// controls that differ only in the order they list them are equal.
    ///
    /// # Errors
    ///
    /// [`TaskProductKeyRefusal`] when the control's jobs, queue or changes
    /// are not a consistent finite renaming.
    #[implements("FSpec-FR-418-AC-13")]
    pub(crate) fn new(
        source: StateKey,
        mut control: TaskSchedulerControl,
    ) -> Result<Self, TaskProductKeyRefusal> {
        let tasks = control.arrivals.len();
        control.jobs.sort_by_key(|job| (job.task, job.rank));
        control
            .pending_budget_changes
            .sort_by_key(|change| (change.task, change.rank));
        let mut previous: Option<(usize, u64)> = None;
        for job in &control.jobs {
            if job.task >= tasks {
                return Err(TaskProductKeyRefusal::UnknownTask { task: job.task });
            }
            let expected = match previous {
                Some((task, rank)) if task == job.task => rank.checked_add(1),
                _ => Some(0),
            };
            if expected != Some(job.rank) {
                return Err(TaskProductKeyRefusal::RankNotDense { task: job.task });
            }
            previous = Some((job.task, job.rank));
        }
        for (index, job) in control.jobs.iter().enumerate() {
            let shared = control.jobs[..index]
                .iter()
                .any(|other| other.task == job.task && other.slot == job.slot);
            if shared {
                return Err(TaskProductKeyRefusal::SlotShared {
                    task: job.task,
                    slot: job.slot,
                });
            }
        }
        let running = control
            .jobs
            .iter()
            .filter(|job| job.phase == TaskJobPhase::Running)
            .count();
        if running > 1 {
            return Err(TaskProductKeyRefusal::MultipleRunning);
        }
        let ready = control
            .jobs
            .iter()
            .filter(|job| job.phase == TaskJobPhase::Ready)
            .count();
        let queued_ready = control.queue.iter().all(|(task, rank)| {
            control.jobs.iter().any(|job| {
                job.task == *task && job.rank == *rank && job.phase == TaskJobPhase::Ready
            })
        });
        let distinct = control
            .queue
            .iter()
            .enumerate()
            .all(|(index, entry)| !control.queue[..index].contains(entry));
        if control.queue.len() != ready || !queued_ready || !distinct {
            return Err(TaskProductKeyRefusal::QueueMismatch);
        }
        for (index, change) in control.pending_budget_changes.iter().enumerate() {
            let repeated = control.pending_budget_changes[..index]
                .iter()
                .any(|other| other.task == change.task && other.rank == change.rank);
            if repeated {
                return Err(TaskProductKeyRefusal::DuplicateChange);
            }
        }
        for change in &control.pending_budget_changes {
            let live = control
                .jobs
                .iter()
                .any(|job| job.task == change.task && job.rank == change.rank);
            if !live {
                return Err(TaskProductKeyRefusal::DanglingChange);
            }
        }
        let key = Self { source, control };
        key.octets()?;
        Ok(key)
    }

    /// The source model state's key.
    pub(crate) fn source(&self) -> &StateKey {
        &self.source
    }

    /// The scheduler control.
    pub(crate) fn control(&self) -> &TaskSchedulerControl {
        &self.control
    }

    /// The key's canonical octets: the source key in lowercase hex, then the
    /// scheduler control as `write_task_control` writes it, without the
    /// clock-valued fields.
    ///
    /// # Errors
    ///
    /// [`TaskProductKeyRefusal::Transition`] when a transition identity has
    /// no canonical spelling.
    #[implements("FSpec-FR-418-AC-12", "FSpec-FR-418-AC-13")]
    pub(crate) fn octets(&self) -> Result<StateKey, TaskProductKeyRefusal> {
        let control = &self.control;
        let key_control = TaskKeyControl {
            arrivals: control
                .arrivals
                .iter()
                .map(|phase| match phase {
                    TaskArrivalPhase::NotArrived => None,
                    // The age is an arrival clock, so only `=` is discrete.
                    TaskArrivalPhase::Arrived => Some("=".to_owned()),
                })
                .collect(),
            jobs: control
                .jobs
                .iter()
                .map(|job| TaskKeyJob {
                    task: job.task,
                    rank: Some(job.rank),
                    slot: job.slot,
                    concrete: Vec::new(),
                    high_allowance: job.allowance == AllowancePhase::Hi,
                    ready: job.phase != TaskJobPhase::Pending,
                    running: job.phase == TaskJobPhase::Running,
                    started: Some(job.started),
                    release: &job.release,
                })
                .collect(),
            queue: Some(control.queue.clone()),
            high_mode: control.mode == CriticalityMode::Hi,
            pending: control
                .pending_budget_changes
                .iter()
                .map(|change| TaskKeyPending {
                    task: change.task,
                    index: change.rank,
                    generation_occurrence: None,
                    source_transition: &change.source_transition,
                })
                .collect(),
            missed: control.missed,
        };
        let mut text = self.source.hex();
        write_task_control(&mut text, &key_control)
            .map_err(|_| TaskProductKeyRefusal::Transition)?;
        Ok(StateKey::from_canonical_bytes(text.into_bytes()))
    }

    /// FSpec FR-331's State locus `{key}` of this key: the unpadded
    /// base64url of [`Self::octets`], the spelling `task_search` nodes use.
    ///
    /// # Errors
    ///
    /// [`TaskProductKeyRefusal::Transition`] when the octets cannot be
    /// written.
    pub(crate) fn wire(&self) -> Result<serde_json::Value, TaskProductKeyRefusal> {
        let octets = self.octets()?;
        fsl_replay::state_key_wire(&octets).map_err(|_| TaskProductKeyRefusal::Transition)
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_replay::{TaskLiveJob, TaskPendingBudgetChange};
    use ix_trace_rs::trace;

    use super::*;

    fn release() -> ModelTransition {
        ModelTransition::new(
            "\"Task::release\"".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(1 << 16),
        )
        .expect("canonical identity")
    }

    fn job(task: usize, rank: u64, slot: u64, phase: TaskJobPhase) -> TaskLiveJob {
        TaskLiveJob {
            task,
            rank,
            slot,
            phase,
            started: false,
            allowance: AllowancePhase::Lo,
            release: release(),
        }
    }

    fn control(jobs: Vec<TaskLiveJob>, queue: Vec<(usize, u64)>) -> TaskSchedulerControl {
        TaskSchedulerControl {
            arrivals: vec![TaskArrivalPhase::Arrived, TaskArrivalPhase::NotArrived],
            jobs,
            queue,
            mode: CriticalityMode::Lo,
            pending_budget_changes: Vec::new(),
            missed: false,
        }
    }

    fn source() -> StateKey {
        StateKey::from_canonical_bytes(b"{\"n\":1}".to_vec())
    }

    /// The octets use the task-search key's grammar and transport.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-13")]
    #[test]
    fn the_key_is_the_task_search_grammar_in_unpadded_base64url() {
        let key = TaskProductKey::new(
            source(),
            control(
                vec![
                    job(0, 0, 1, TaskJobPhase::Running),
                    job(0, 1, 0, TaskJobPhase::Ready),
                ],
                vec![(0, 1)],
            ),
        )
        .expect("key");
        let octets = key.octets().expect("octets");
        let text = String::from_utf8(octets.as_bytes().to_vec()).expect("text");
        assert_eq!(
            text,
            format!(
                "{}|0:=;1:-;|0:0:1:l:r:x:-:{{\"arguments\":[],\"operation\":\"\\\"Task::release\\\"\",\"receiver\":null,\"type\":\"transition\"}}|0:1:0:l:r:-:-:{{\"arguments\":[],\"operation\":\"\\\"Task::release\\\"\",\"receiver\":null,\"type\":\"transition\"}}|q:0.1l.",
                source().hex()
            )
        );
        let wire = key.wire().expect("wire");
        use base64::Engine as _;
        let decoded = base64::engine::general_purpose::URL_SAFE_NO_PAD
            .decode(wire["key"].as_str().expect("key"))
            .expect("base64url");
        assert_eq!(decoded, octets.as_bytes());
    }

    /// Listing order does not matter; slot reuse by a later rank does.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-13")]
    #[test]
    fn the_key_is_canonical_in_the_job_listing_order() {
        let forward = control(
            vec![
                job(0, 0, 0, TaskJobPhase::Pending),
                job(1, 0, 0, TaskJobPhase::Pending),
            ],
            Vec::new(),
        );
        let reversed = control(
            vec![
                job(1, 0, 0, TaskJobPhase::Pending),
                job(0, 0, 0, TaskJobPhase::Pending),
            ],
            Vec::new(),
        );
        assert_eq!(
            TaskProductKey::new(source(), forward.clone()).expect("key"),
            TaskProductKey::new(source(), reversed).expect("key")
        );
        let other_slot = control(
            vec![
                job(0, 0, 1, TaskJobPhase::Pending),
                job(1, 0, 0, TaskJobPhase::Pending),
            ],
            Vec::new(),
        );
        let first = TaskProductKey::new(source(), forward).expect("key");
        let second = TaskProductKey::new(source(), other_slot).expect("key");
        assert_ne!(
            first.octets().expect("octets"),
            second.octets().expect("octets")
        );
    }

    /// An inconsistent finite renaming is not a key.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-13")]
    #[test]
    fn an_inconsistent_renaming_is_refused() {
        let refused = |control| TaskProductKey::new(source(), control).expect_err("refused");
        assert_eq!(
            refused(control(
                vec![job(0, 1, 0, TaskJobPhase::Pending)],
                Vec::new()
            )),
            TaskProductKeyRefusal::RankNotDense { task: 0 }
        );
        assert_eq!(
            refused(control(
                vec![job(2, 0, 0, TaskJobPhase::Pending)],
                Vec::new()
            )),
            TaskProductKeyRefusal::UnknownTask { task: 2 }
        );
        assert_eq!(
            refused(control(
                vec![
                    job(0, 0, 0, TaskJobPhase::Pending),
                    job(0, 1, 0, TaskJobPhase::Pending)
                ],
                Vec::new()
            )),
            TaskProductKeyRefusal::SlotShared { task: 0, slot: 0 }
        );
        assert_eq!(
            refused(control(
                vec![
                    job(0, 0, 0, TaskJobPhase::Running),
                    job(1, 0, 0, TaskJobPhase::Running)
                ],
                Vec::new()
            )),
            TaskProductKeyRefusal::MultipleRunning
        );
        assert_eq!(
            refused(control(vec![job(0, 0, 0, TaskJobPhase::Ready)], Vec::new())),
            TaskProductKeyRefusal::QueueMismatch
        );
        assert_eq!(
            refused(control(
                vec![job(0, 0, 0, TaskJobPhase::Pending)],
                vec![(0, 0)]
            )),
            TaskProductKeyRefusal::QueueMismatch
        );
    }

    /// A started job and an unstarted one differ only in a flag no DBM holds,
    /// so the key carries it (ruling U2).
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-13")]
    #[test]
    fn the_started_flag_is_part_of_the_key() {
        let started = |flag: bool| {
            let mut live = job(0, 0, 0, TaskJobPhase::Ready);
            live.started = flag;
            TaskProductKey::new(source(), control(vec![live], vec![(0, 0)]))
                .expect("key")
                .octets()
                .expect("octets")
        };
        assert_ne!(started(true), started(false));
    }

    /// Two pending changes for one job are not a function of the job.
    #[trace("FSpec-TC-371", "FSpec-FR-418-AC-13")]
    #[test]
    fn two_pending_changes_for_one_job_are_refused() {
        let mut scheduler = control(vec![job(0, 0, 0, TaskJobPhase::Pending)], Vec::new());
        let change = TaskPendingBudgetChange {
            task: 0,
            rank: 0,
            source_transition: release(),
        };
        scheduler.pending_budget_changes = vec![change.clone(), change];
        assert_eq!(
            TaskProductKey::new(source(), scheduler).expect_err("refused"),
            TaskProductKeyRefusal::DuplicateChange
        );
    }
}
