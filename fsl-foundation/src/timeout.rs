// SPDX-License-Identifier: AGPL-3.0-or-later
//! A wall-clock row clipped to the route's remaining deadline (FR-255).
//!
//! `export_evidence.max_wall_time`, `hybrid.max_solver_time` and
//! `smt.max_solver_time` bound one tool or provider run in whole seconds. The
//! route also has one root deadline (`evaluation.deadline_ms`), and no run may
//! outlast it. [`Timeout::clip`] takes the earlier of the two and remembers
//! which one it took, so an expiry is reported by the bound that ended the
//! run: the row's own typed outcome when the row was earlier, the route's
//! deadline stop when the deadline was.
//!
//! The type reads no clock. The caller passes the time the root deadline has
//! left, so a test supplies it directly.

use core::time::Duration;

use crate::setting::Setting;
use crate::stop_record::{StopCause, DEADLINE_SETTING};

/// A wall-clock row's bound, in whole seconds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Timeout {
    setting: Setting,
    seconds: u64,
}

/// Which bound ended a clipped run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimeoutBound {
    /// The row's own bound was the earlier one.
    Row(Setting),
    /// The route's remaining deadline was the earlier one.
    Deadline,
}

/// A [`Timeout`] clipped to the remaining root deadline.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ClippedTimeout {
    limit: Duration,
    bound: TimeoutBound,
}

impl Timeout {
    /// The bound `seconds` set by the wall-clock row `setting`.
    #[must_use]
    pub const fn new(setting: Setting, seconds: u64) -> Self {
        Self { setting, seconds }
    }

    /// The row that set this bound.
    #[must_use]
    pub const fn setting(self) -> Setting {
        self.setting
    }

    /// This bound in whole seconds.
    #[must_use]
    pub const fn seconds(self) -> u64 {
        self.seconds
    }

    /// The earlier of this bound and `remaining`, the time the root deadline
    /// has left (`None` when the route has no finite deadline). When both are
    /// equal the row is the bound, so a run that ends exactly at its own limit
    /// keeps its own outcome.
    #[must_use]
    pub fn clip(self, remaining: Option<Duration>) -> ClippedTimeout {
        let own = Duration::from_secs(self.seconds);
        match remaining {
            Some(left) if left < own => ClippedTimeout {
                limit: left,
                bound: TimeoutBound::Deadline,
            },
            _ => ClippedTimeout {
                limit: own,
                bound: TimeoutBound::Row(self.setting),
            },
        }
    }

    /// Clip an optional row against the route deadline. An absent row leaves
    /// a finite root deadline as the sole bound, or leaves the run unbounded.
    #[must_use]
    pub fn clip_optional(
        setting: Setting,
        seconds: Option<u64>,
        remaining: Option<Duration>,
    ) -> Option<ClippedTimeout> {
        match (seconds, remaining) {
            (Some(seconds), remaining) => Some(Self::new(setting, seconds).clip(remaining)),
            (None, Some(left)) => Some(ClippedTimeout {
                limit: left,
                bound: TimeoutBound::Deadline,
            }),
            (None, None) => None,
        }
    }
}

impl ClippedTimeout {
    /// How long the run may last.
    #[must_use]
    pub const fn limit(self) -> Duration {
        self.limit
    }

    /// The bound that ends the run.
    #[must_use]
    pub const fn bound(self) -> TimeoutBound {
        self.bound
    }

    /// The row whose own outcome an expiry reports, or `None` when the
    /// deadline ended the run and the route's deadline stop is reported
    /// instead of any limit.
    #[must_use]
    pub const fn row_expiry(self) -> Option<Setting> {
        match self.bound {
            TimeoutBound::Row(setting) => Some(setting),
            TimeoutBound::Deadline => None,
        }
    }

    /// The stop cause and setting a deadline-ended run reports.
    #[must_use]
    pub const fn deadline_stop(self) -> Option<(StopCause, &'static str)> {
        match self.bound {
            TimeoutBound::Deadline => Some((StopCause::Deadline, DEADLINE_SETTING)),
            TimeoutBound::Row(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const ROW: Timeout = Timeout::new(Setting::HybridMaxSolverTime, 60);

    /// The row is shorter than the remaining deadline: the row's own bound
    /// applies and an expiry is the row's outcome, never a deadline stop.
    #[test]
    fn a_row_shorter_than_the_deadline_keeps_its_own_outcome() {
        let clipped = ROW.clip(Some(Duration::from_secs(61)));
        assert_eq!(clipped.limit(), Duration::from_secs(60));
        assert_eq!(
            clipped.bound(),
            TimeoutBound::Row(Setting::HybridMaxSolverTime)
        );
        assert_eq!(clipped.row_expiry(), Some(Setting::HybridMaxSolverTime));
        assert_eq!(clipped.deadline_stop(), None);
    }

    /// The deadline is shorter than the row: the run is clipped to what is
    /// left and an expiry is the route's deadline stop, never the row.
    #[test]
    fn a_deadline_shorter_than_the_row_reports_the_deadline_stop() {
        let clipped = ROW.clip(Some(Duration::from_millis(59_999)));
        assert_eq!(clipped.limit(), Duration::from_millis(59_999));
        assert_eq!(clipped.bound(), TimeoutBound::Deadline);
        assert_eq!(clipped.row_expiry(), None);
        assert_eq!(
            clipped.deadline_stop(),
            Some((StopCause::Deadline, "evaluation.deadline_ms"))
        );
    }

    #[test]
    fn an_exhausted_deadline_clips_to_nothing() {
        let clipped = ROW.clip(Some(Duration::ZERO));
        assert_eq!(clipped.limit(), Duration::ZERO);
        assert_eq!(clipped.bound(), TimeoutBound::Deadline);
    }

    #[test]
    fn equal_bounds_leave_the_row_as_the_bound() {
        let clipped = ROW.clip(Some(Duration::from_secs(60)));
        assert_eq!(
            clipped.bound(),
            TimeoutBound::Row(Setting::HybridMaxSolverTime)
        );
    }

    #[test]
    fn no_finite_deadline_leaves_the_row_alone() {
        let clipped = ROW.clip(None);
        assert_eq!(clipped.limit(), Duration::from_secs(60));
        assert_eq!(clipped.row_expiry(), Some(Setting::HybridMaxSolverTime));
    }

    #[test]
    fn an_absent_row_uses_only_the_remaining_root_deadline() {
        let clipped = Timeout::clip_optional(
            Setting::HybridMaxSolverTime,
            None,
            Some(Duration::from_millis(250)),
        )
        .expect("the root deadline is finite");
        assert_eq!(clipped.limit(), Duration::from_millis(250));
        assert_eq!(clipped.bound(), TimeoutBound::Deadline);
    }

    #[test]
    fn absent_row_and_deadline_leave_the_run_unbounded() {
        assert_eq!(
            Timeout::clip_optional(Setting::HybridMaxSolverTime, None, None),
            None
        );
    }
}
