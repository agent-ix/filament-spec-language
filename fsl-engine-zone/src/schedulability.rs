// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-7, the closed-form schedulability engine (ADR-026 RT-3 to RT-7,
//! FR-247).
//!
//! [`analyze`] decides a [`ScheduleSubject`] in exact rationals: fixed-priority
//! response-time analysis with the busy-period extension, the EDF
//! processor-demand test with Quick Processor-demand Analysis, and AMC-rtb.
//! Each fixed-priority iteration stops at its fixpoint or as soon as its
//! response time passes its bound, so it needs no iteration cap. The result
//! is a pure function of the subject and the limits; the checker in
//! `fsl-replay-certificate-check` recomputes its evidence with its own code (ADR-026 CF-6).

mod amc;
mod arith;
mod busy_period;
mod edf;
mod fixed_priority;
pub mod manifest;
#[cfg(test)]
mod test_support;

use filament_checked::model::task::SchedulingPolicy;
use crate::numbers::Numbers;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::{
    ClosedFormScheduleClaim, ScheduleSubject,
};
use fsl_replay_base::proof_result::closed_form_outcome::ClosedFormOutcome;
use fsl_replay_base::result::terminal_data::IncompleteCause;

/// FR-247's published default for `max_demand_points`: 2^20.
pub const DEFAULT_MAX_DEMAND_POINTS: u64 = 1_048_576;

/// EN-7's caller-set limits (FR-247).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ScheduleLimits {
    /// How many demand points QPA may check and how many busy-period and
    /// fixed-priority window iterations the recurrences may take: each costs one
    /// unit.
    pub max_demand_points: u64,
}

impl Default for ScheduleLimits {
    fn default() -> Self {
        Self {
            max_demand_points: DEFAULT_MAX_DEMAND_POINTS,
        }
    }
}

/// Why an analysis stopped before it decided.
enum Halt {
    /// The route's record of a cancel, a deadline or the demand-point bound.
    Record(Box<StopRecord>),
    /// A kernel bound or storage stop of an exact operation.
    Kernel(filament_exact::Stop),
}

impl From<Box<StopRecord>> for Halt {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Record(record)
    }
}

impl From<filament_exact::Stop> for Halt {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Kernel(stop)
    }
}

type Analysed<T> = Result<T, Halt>;

/// The route and the one count every recurrence step charges: a QPA demand
/// point, a busy-period window iteration or a fixed-priority window iteration
/// each cost one unit of `max_demand_points` (FR-247-AC-5).
struct Pace<'a> {
    exec: &'a Exec<'a>,
    num: Numbers<'a>,
    limit: u64,
}

impl<'a> Pace<'a> {
    fn new(exec: &'a Exec<'a>, limit: u64) -> Self {
        Self {
            exec,
            num: Numbers::of(exec),
            limit,
        }
    }

    /// Poll the route, then count one demand point before the step it pays for.
    fn step(&mut self) -> Analysed<()> {
        self.exec.poll()?;
        self.exec
            .visit(Setting::ScheduleMaxDemandPoints.name(), self.limit)?;
        Ok(())
    }
}

/// Decide `subject` under `limits`, polling the route `exec` as it iterates.
pub fn analyze(
    subject: &ScheduleSubject,
    limits: &ScheduleLimits,
    exec: &Exec<'_>,
) -> ClosedFormOutcome {
    let mut pace = Pace::new(exec, limits.max_demand_points);
    let decided = match subject.claim() {
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => {
            edf::analyse(subject, &mut pace)
        }
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Amc) => {
            amc::analyse(subject, &mut pace)
        }
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
        | ClosedFormScheduleClaim::Response { .. } => fixed_priority::analyse(subject, &mut pace),
    };
    decided.unwrap_or_else(|halt| {
        ClosedFormOutcome::Stopped(match halt {
            Halt::Record(stop) => IncompleteCause::Stopped { stop },
            Halt::Kernel(stop) => match exec.stop_record(stop) {
                Ok(stop) => IncompleteCause::Stopped { stop },
                Err(_) => IncompleteCause::ResourceExhausted,
            },
        })
    })
}
