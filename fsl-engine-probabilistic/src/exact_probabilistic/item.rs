// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution of one EN-5 item (FR-203).
//!
//! One [`ItemExec`] is created per item at its root. Product construction,
//! claim evaluation, certificate production and checking, witness production
//! and replay and undefined-path re-exploration all borrow it, so the single
//! `exact_prob.max_state_edge_visits` count is initialized once and never
//! reset between phases. The same value bounds and cancellation handle serve
//! every value operation. A standalone check creates its own.

use filament_exact::{Bounds, Cancel, StorageBudget};
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

/// The setting that raises the item-wide state and edge visit count.
pub const MAX_STATE_EDGE_VISITS: &str = "exact_prob.max_state_edge_visits";

/// The item-wide execution context: value bounds, owner storage, cancellation
/// and the one cumulative state and edge visit count.
#[derive(Debug)]
pub struct ItemExec<'a> {
    exec: &'a Exec<'a>,
    max_state_edge_visits: u64,
}

impl<'a> ItemExec<'a> {
    /// Wrap the route root of one item with its state and edge visit bound.
    #[must_use]
    pub const fn new(exec: &'a Exec<'a>, max_state_edge_visits: u64) -> Self {
        Self {
            exec,
            max_state_edge_visits,
        }
    }

    /// The route root.
    #[must_use]
    pub const fn exec(&self) -> &'a Exec<'a> {
        self.exec
    }

    /// The value bounds, shared by every value operation of the item.
    #[must_use]
    pub fn bounds(&self) -> &'a Bounds {
        self.exec.bounds()
    }

    /// The original cancellation handle.
    #[must_use]
    pub fn cancel(&self) -> &'a Cancel {
        self.exec.bounds().cancel()
    }

    /// The item's byte owner for retained and working values.
    #[must_use]
    pub fn storage(&self) -> &'a StorageBudget {
        self.exec.storage().budget()
    }

    /// Admit one state or edge visit against the item-wide count. The count is
    /// checked before the visit, so a refused visit is not taken.
    ///
    /// # Errors
    ///
    /// A `search-limit` record naming `exact_prob.max_state_edge_visits`, or a
    /// `cancelled` or `deadline` record when the caller stopped the item.
    #[implements("FR-203-AC-13", "FR-203-AC-41")]
    pub fn visit(&self) -> Result<(), Box<StopRecord>> {
        self.exec.poll()?;
        self.exec
            .visit(MAX_STATE_EDGE_VISITS, self.max_state_edge_visits)
    }

    /// Poll cancellation and the deadline without counting a visit.
    ///
    /// # Errors
    ///
    /// A `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), Box<StopRecord>> {
        self.exec.poll()
    }
}

/// A stopped item carried through an error type. Two stops are equal when
/// they name the same cause, setting and bound; the position and the step
/// count are diagnostic.
#[derive(Clone, Debug, thiserror::Error)]
#[error("the item stopped: {0:?}")]
pub struct Stopped(pub Box<StopRecord>);

impl PartialEq for Stopped {
    fn eq(&self, other: &Self) -> bool {
        self.0.cause == other.0.cause
            && self.0.setting == other.0.setting
            && self.0.bound == other.0.bound
    }
}

impl Eq for Stopped {}

impl From<Box<StopRecord>> for Stopped {
    fn from(record: Box<StopRecord>) -> Self {
        Self(record)
    }
}

/// Test fixtures: an item over generous value bounds. The bounds and route
/// root are leaked so a fixture is `'static`; a test process is short-lived.
#[cfg(any(test, feature = "test-support"))]
pub(super) mod fixture {
    use super::ItemExec;
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
    use fsl_foundation::exec::{Exec, StorageOwner};

    /// Value limits no test model reaches.
    pub(in crate::exact_probabilistic) const LIMITS: ValueLimits = ValueLimits {
        integer_bits: 1 << 20,
        decimal_digits: 1 << 20,
        scale_expansion: 1 << 20,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 10,
        value_occurrences: 1 << 20,
    };

    /// An item with the given cancel handle and visit bound.
    pub(in crate::exact_probabilistic) fn item_with(
        cancel: Cancel,
        max_state_edge_visits: u64,
    ) -> ItemExec<'static> {
        let bounds: &'static Bounds = Box::leak(Box::new(Bounds::new(LIMITS, cancel)));
        let storage = StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, 1 << 30),
            "storage.builder_bytes",
        );
        let exec: &'static Exec<'static> = Box::leak(Box::new(Exec::route_root(bounds, storage)));
        ItemExec::new(exec, max_state_edge_visits)
    }

    /// An item no test model exhausts.
    pub(in crate::exact_probabilistic) fn item() -> ItemExec<'static> {
        item_with(Cancel::new(), u64::MAX)
    }
}

#[cfg(test)]
mod tests {
    use super::fixture::item_with;
    use super::MAX_STATE_EDGE_VISITS;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    #[trace("FR-203-AC-13")]
    #[test]
    fn visits_up_to_the_bound_pass_and_one_over_stops_with_a_search_limit() {
        let item = item_with(Cancel::new(), 3);
        for _ in 0..3 {
            item.visit().expect("a visit within the bound");
        }
        let record = item.visit().expect_err("the fourth visit exceeds the bound");
        assert_eq!(record.cause, StopCause::SearchLimit);
        assert_eq!(record.setting, Some(MAX_STATE_EDGE_VISITS));
        assert_eq!(record.bound, Some(3));
    }

    #[trace("FR-203-AC-41")]
    #[test]
    fn a_cancel_or_deadline_is_a_stop_never_a_search_limit() {
        for (cause, expected) in [
            (CancelCause::Requested, StopCause::Cancelled),
            (CancelCause::Deadline, StopCause::Deadline),
        ] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let item = item_with(cancel, u64::MAX);
            assert_eq!(item.visit().expect_err("stopped").cause, expected);
            assert_eq!(item.poll().expect_err("stopped").cause, expected);
        }
    }

    #[trace("FR-203-AC-13")]
    #[test]
    fn one_count_is_shared_by_every_borrower_of_the_item() {
        let item = item_with(Cancel::new(), 2);
        item.visit().expect("first phase");
        item.visit().expect("second phase");
        assert_eq!(
            item.visit().expect_err("a later phase finds the count spent").cause,
            StopCause::SearchLimit
        );
    }
}
