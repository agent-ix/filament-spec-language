// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed controls of the original producer invocation.

use ix_trace_rs::implements;
use std::time::Instant;

use filament_exact::{Cancel, CancelCause};
use fsl_replay::{ExpansionGap, HybridReadStop, HybridReplayMeter, HybridReplayRefusal};

/// A direct read stops without turning cancellation into a model fault or a
/// work-limit denial. The caller retains the final settlement policy.
#[derive(Debug)]
pub(crate) enum Stop {
    Native(HybridReadStop),
    Cancelled(CancelCause),
    Deadline,
}

impl From<HybridReplayRefusal> for Stop {
    fn from(value: HybridReplayRefusal) -> Self {
        Self::Native(match value {
            HybridReplayRefusal::ResourceExhausted { .. } => HybridReadStop::WorkLimit,
            other => HybridReadStop::Fault(other),
        })
    }
}

impl From<ExpansionGap> for Stop {
    fn from(value: ExpansionGap) -> Self {
        Self::from(HybridReplayRefusal::from(value))
    }
}

/// The caller's cancellation deadline and the provider's physical timeout.
#[derive(Clone, Copy)]
pub(crate) struct Deadlines {
    pub(crate) caller: Option<Instant>,
    pub(crate) provider: Option<Instant>,
}

impl Deadlines {
    pub(crate) fn observe_caller(self, cancel: &Cancel) {
        if self.caller.is_some_and(|at| Instant::now() >= at) {
            cancel.cancel(CancelCause::Deadline);
        }
    }

    pub(crate) fn provider_expired(self) -> bool {
        self.provider.is_some_and(|at| Instant::now() >= at)
    }
}

/// The caller supplies its already-used meter, original cancellation handle
/// and already-computed solver deadline. No allowance or timer starts here.
pub(crate) struct Resources<'a> {
    pub(super) meter: &'a mut HybridReplayMeter,
    pub(super) cancel: &'a Cancel,
    pub(super) deadline: Option<Deadlines>,
}

impl<'a> Resources<'a> {
    pub(crate) fn new(
        meter: &'a mut HybridReplayMeter,
        cancel: &'a Cancel,
        deadline: Option<Deadlines>,
    ) -> Self {
        Self {
            meter,
            cancel,
            deadline,
        }
    }
    /// Poll the original controls at a deep continuation without spending an
    /// expression-reading unit.
    pub(super) fn poll(&self) -> Result<(), Stop> {
        poll_handles(self.cancel, self.deadline)
    }

    /// One original expression-reading charge, before that read begins.
    #[implements("FR-276-AC-7")]
    pub(super) fn unit(&mut self) -> Result<(), Stop> {
        if let Some(deadline) = self.deadline {
            deadline.observe_caller(self.cancel);
        }
        if self.cancel.poll() {
            return Err(Stop::Cancelled(
                self.cancel
                    .tripped()
                    .expect("a denied poll records its cause"),
            ));
        }
        self.poll()?;
        match self.meter.consumed.checked_add(1) {
            Some(next) if next <= self.meter.work_units => {
                self.meter.consumed = next;
                Ok(())
            }
            _ => Err(Stop::Native(HybridReadStop::WorkLimit)),
        }
    }
}

pub(super) fn poll_handles(cancel: &Cancel, deadline: Option<Deadlines>) -> Result<(), Stop> {
    if let Some(deadline) = deadline {
        deadline.observe_caller(cancel);
    }
    if let Some(cause) = cancel.cause() {
        cancel.poll();
        return Err(Stop::Cancelled(cause));
    }
    if deadline.is_some_and(Deadlines::provider_expired) {
        return Err(Stop::Deadline);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-276-AC-7")]
    #[test]
    fn original_cancellation_precedes_reading_and_retains_spend() {
        let cancel = Cancel::new();
        let mut meter = HybridReplayMeter::new(9);
        meter.consumed = 7;
        cancel.cancel(CancelCause::Requested);
        let mut resources = Resources {
            meter: &mut meter,
            cancel: &cancel,
            deadline: None,
        };
        assert!(matches!(
            resources.unit(),
            Err(Stop::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(resources.meter.consumed, 7);
    }

    #[trace("FR-276-AC-7")]
    #[test]
    fn uncharged_continuations_do_not_add_live_cancellation_charge_probes() {
        let cancel = Cancel::new();
        let _counting = cancel.count_charges();
        let mut meter = HybridReplayMeter::new(9);
        meter.consumed = 7;
        let mut resources = Resources {
            meter: &mut meter,
            cancel: &cancel,
            deadline: None,
        };
        for _ in 0..100 {
            resources.poll().unwrap();
        }
        assert_eq!(cancel.charges(), 0);
        resources.unit().unwrap();
        assert_eq!(cancel.charges(), 1);
        assert_eq!(resources.meter.consumed, 8);
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            resources.poll(),
            Err(Stop::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
        assert_eq!(resources.meter.consumed, 8);
    }
}
