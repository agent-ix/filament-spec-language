// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-410 "Sampled witness" `idle-tail`, FR-420 "Windows on an idle
//! tail": the rule that starts a timed claim's window, which the sampler
//! and the record checker share.

use super::TimedState;

/// Where a timed claim's window starts: at the first position whose timed
/// state starts it, or, on an idle tail reached before it started, at a
/// stutter position where a clock-reading start predicate holds.
pub trait WindowStart {
    /// Whether the window starts at a position whose timed state is
    /// `state`.
    fn starts(&mut self, state: &TimedState) -> bool;

    /// Whether a stutter position of the idle tail whose first position is
    /// `state` can still start the window: a start predicate that reads a
    /// clock holds after some delay from `state`'s clocks, nothing resetting
    /// them. A start predicate over the discrete state alone, already false
    /// at `state`, can not.
    fn can_start_on_idle_tail(&mut self, state: &TimedState) -> bool;
}

/// The window that starts at a run's first position.
#[derive(Clone, Copy, Debug, Default)]
pub struct AtOrigin;

impl WindowStart for AtOrigin {
    fn starts(&mut self, _state: &TimedState) -> bool {
        true
    }

    fn can_start_on_idle_tail(&mut self, _state: &TimedState) -> bool {
        true
    }
}
