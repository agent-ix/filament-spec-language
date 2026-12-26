// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed controls of the original producer invocation.

use ix_trace_rs::implements;
use std::time::Instant;

use filament_exact::{
    Bounds, Cancel, CancelCause, Stop as KernelStop, StorageBudget, StorageClass,
};
use fsl_foundation::Setting;
use fsl_replay::{ExpansionGap, HybridReadStop, HybridReplayRefusal};

/// A direct read stops without turning cancellation into a model fault or a
/// limit denial. The caller retains the final settlement policy.
#[derive(Debug)]
pub(crate) enum Stop {
    Native(HybridReadStop),
    Cancelled(CancelCause),
    Deadline,
    Bounded(KernelStop),
}

impl From<HybridReplayRefusal> for Stop {
    fn from(value: HybridReplayRefusal) -> Self {
        Self::Native(HybridReadStop::Fault(value))
    }
}

impl From<ExpansionGap> for Stop {
    fn from(value: ExpansionGap) -> Self {
        Self::from(HybridReplayRefusal::from(value))
    }
}

impl From<KernelStop> for Stop {
    fn from(value: KernelStop) -> Self {
        match value {
            KernelStop::Cancelled { cause } => Self::Cancelled(cause),
            stop => Self::Bounded(stop),
        }
    }
}

/// The caller supplies its original cancellation handle and
/// already-computed solver deadline. No allowance or timer starts here.
pub(crate) struct Resources<'a> {
    pub(super) cancel: &'a Cancel,
    pub(super) deadline: Option<Instant>,
    bounds: Bounds,
    storage: StorageBudget,
}

impl<'a> Resources<'a> {
    pub(crate) fn new(cancel: &'a Cancel, deadline: Option<Instant>) -> Self {
        Self {
            cancel,
            deadline,
            bounds: Bounds::new(fsl_foundation::default_value_limits(), cancel.clone()),
            storage: StorageBudget::new(
                StorageClass::Pending,
                Setting::StorageSessionBytes.default_bound().unwrap_or(0),
            ),
        }
    }

    /// Poll the original controls before an expression read begins and at a
    /// deep continuation: a cancellation or the deadline stops the read.
    #[implements("FR-276-AC-7")]
    pub(crate) fn poll(&self) -> Result<(), Stop> {
        poll_handles(self.cancel, self.deadline)
    }

    pub(crate) fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    pub(crate) fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    pub(crate) fn numbers(&self) -> crate::numeric::Numbers<'_> {
        crate::numeric::Numbers::under(&self.bounds, &self.storage)
    }
}

pub(super) fn poll_handles(cancel: &Cancel, deadline: Option<Instant>) -> Result<(), Stop> {
    if let Some(cause) = cancel.cause() {
        cancel.poll();
        return Err(Stop::Cancelled(cause));
    }
    if deadline.is_some_and(|deadline| Instant::now() >= deadline) {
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
    fn original_cancellation_stops_a_read_with_its_cause() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        resources.poll().unwrap();
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            resources.poll(),
            Err(Stop::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    }

    #[trace("FR-276-AC-7")]
    #[test]
    fn a_passed_deadline_stops_a_read() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, Some(Instant::now()));
        assert!(matches!(resources.poll(), Err(Stop::Deadline)));
    }
}
