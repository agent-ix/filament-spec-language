// SPDX-License-Identifier: AGPL-3.0-or-later
//! The counting context of one probability certificate check (FR-203).
//!
//! Every state and edge visit of a check counts against the one item-wide
//! `exact_prob.max_state_edge_visits` bound, checked before the visit. A check
//! that starts its own [`ProbabilityCheck`] counts from zero; a check run inside
//! an item borrows the item's, so production, checking, witness replay and
//! re-exploration never reset it. A reached bound, a deadline or a cancellation
//! is a stop, never a verdict. Exact arithmetic polls the cancellation inside
//! each operation and enforces the document's scalar-bit ceiling.

use filament_exact::{
    Bounds, Cancel, Outcome, Rational, RationalArithmetic, StorageBudget, StorageClass, ValueLimits,
};
use fsl_foundation::exec::{Exec, StorageOwner};

use super::ProbabilityDocumentError;
use super::ProbabilityDocumentLimits;

/// The item-wide state and edge visit setting (FR-203).
pub const MAX_STATE_EDGE_VISITS: &str = "exact_prob.max_state_edge_visits";
/// The setting a byte stop of a checker pass names.
const STORAGE_SETTING: &str = "exact_prob.storage_bytes";

/// The bounds a probability check runs under: the document ceilings, the scalar
/// size cap as the kernel's integer-bit limit, the working storage and the
/// caller's cancellation handle.
#[derive(Clone, Debug)]
pub struct ProbabilityBounds {
    visits: u64,
    bounds: Bounds,
    storage: StorageBudget,
}

impl ProbabilityBounds {
    /// Bound a check by `limits` and the caller's `cancel` handle.
    #[must_use]
    pub fn new(limits: &ProbabilityDocumentLimits, cancel: &Cancel) -> Self {
        let value = ValueLimits {
            integer_bits: limits.scalar_bits,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        };
        Self {
            visits: limits.state_edge_visits,
            bounds: Bounds::new(value, cancel.clone()),
            storage: StorageBudget::new(StorageClass::Workspace, limits.storage_bytes),
        }
    }
}

/// The counts of one probability item or standalone check.
pub struct ProbabilityCheck<'a> {
    exec: Exec<'a>,
    bounds: &'a ProbabilityBounds,
}

impl<'a> ProbabilityCheck<'a> {
    /// Start counting from zero under `bounds`.
    #[must_use]
    pub fn start(bounds: &'a ProbabilityBounds) -> Self {
        let owner = StorageOwner::new(bounds.storage.clone(), STORAGE_SETTING);
        Self {
            exec: Exec::route_root(&bounds.bounds, owner),
            bounds,
        }
    }

    /// Poll the caller's cancellation and deadline.
    ///
    /// # Errors
    ///
    /// [`ProbabilityDocumentError::Stopped`] with a `cancelled` or `deadline` record.
    pub fn poll(&self) -> Result<(), ProbabilityDocumentError> {
        self.exec.poll().map_err(ProbabilityDocumentError::Stopped)
    }

    /// One state or edge visit, checked before it is taken.
    ///
    /// # Errors
    ///
    /// A `search-limit` stop naming `exact_prob.max_state_edge_visits`, the
    /// bound and the needed count, or a cancel or deadline stop.
    pub fn visit(&self) -> Result<(), ProbabilityDocumentError> {
        self.poll()?;
        self.exec
            .visit(MAX_STATE_EDGE_VISITS, self.bounds.visits)
            .map_err(ProbabilityDocumentError::Stopped)
    }

    /// `edges` consecutive visits, each checked before it is taken.
    ///
    /// # Errors
    ///
    /// As [`Self::visit`].
    pub fn visit_edges(&self, edges: usize) -> Result<(), ProbabilityDocumentError> {
        for _ in 0..edges {
            self.visit()?;
        }
        Ok(())
    }

    /// Exact rational arithmetic that polls inside the operation and refuses a
    /// result over the scalar-bit ceiling.
    pub fn arithmetic(&self, operation: RationalArithmetic<'_>) -> Outcome<Rational> {
        filament_exact::evaluate_rational_arithmetic(
            operation,
            None,
            &self.bounds.bounds,
            &self.bounds.storage,
        )
    }

    /// Order two exact numbers under the same bounds.
    pub fn order(
        &self,
        operator: filament_exact::OrderingOperator,
        operands: filament_exact::OrderedOperands<'_>,
    ) -> Outcome<bool> {
        filament_exact::order_numbers(
            operator,
            operands,
            &self.bounds.bounds,
            &self.bounds.storage,
        )
    }

    /// A kernel outcome as a value or the stop that ended it. A bound, deadline
    /// or cancellation is [`ProbabilityDocumentError::Stopped`]; a semantic
    /// refusal is `Malformed`, never a stop.
    ///
    /// # Errors
    ///
    /// The stop record, or `Malformed` for a semantic refusal or a physical
    /// allocation failure.
    pub fn finish<T>(&self, outcome: Outcome<T>) -> Result<T, ProbabilityDocumentError> {
        match outcome {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(self.stop_error(stop)),
        }
    }

    /// A kernel stop as the error that carries its record, or `Malformed` for a
    /// semantic refusal.
    #[must_use]
    pub fn stop_error(&self, stop: filament_exact::Stop) -> ProbabilityDocumentError {
        match self.exec.stop_record(stop) {
            Ok(record) => ProbabilityDocumentError::Stopped(record),
            Err(_) => ProbabilityDocumentError::Malformed,
        }
    }

    /// The kernel bounds of this check, for operations that take them directly.
    #[must_use]
    pub fn bounds(&self) -> &Bounds {
        &self.bounds.bounds
    }

    /// The working storage of this check.
    #[must_use]
    pub fn storage(&self) -> &StorageBudget {
        &self.bounds.storage
    }

    /// The route context that builds a stop record from a kernel stop.
    #[must_use]
    pub fn exec(&self) -> &Exec<'a> {
        &self.exec
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::CancelCause;
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    fn limits(visits: u64) -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 1_000_000,
            states: 100,
            edges: 100,
            scalar_bits: 128,
            state_edge_visits: visits,
        }
    }

    fn stopped(
        result: Result<(), ProbabilityDocumentError>,
    ) -> Box<fsl_foundation::stop_record::StopRecord> {
        match result {
            Err(ProbabilityDocumentError::Stopped(record)) => record,
            other => panic!("expected a stop, got {other:?}"),
        }
    }

    #[trace("FR-203-AC-29")]
    #[test]
    fn visits_fit_exactly_and_one_over_is_a_search_limit_stop() {
        let bounds = ProbabilityBounds::new(&limits(5), &Cancel::new());
        let check = ProbabilityCheck::start(&bounds);
        check.visit_edges(5).expect("the exact fit passes");
        let record = stopped(check.visit());
        assert_eq!(record.cause, StopCause::SearchLimit);
        assert_eq!(record.setting, Some(MAX_STATE_EDGE_VISITS));
        assert_eq!(record.bound, Some(5));
    }

    #[trace("FR-203-AC-29")]
    #[test]
    fn a_batch_of_edges_stops_at_the_first_visit_over_the_bound() {
        let bounds = ProbabilityBounds::new(&limits(3), &Cancel::new());
        let check = ProbabilityCheck::start(&bounds);
        let record = stopped(check.visit_edges(4));
        assert_eq!(record.setting, Some(MAX_STATE_EDGE_VISITS));
        assert_eq!(record.bound, Some(3));
    }

    #[trace("FR-203-AC-29")]
    #[test]
    fn a_standalone_check_starts_fresh_while_an_item_check_shares_its_count() {
        let bounds = ProbabilityBounds::new(&limits(4), &Cancel::new());
        let item = ProbabilityCheck::start(&bounds);
        item.visit_edges(3).unwrap();

        // A check that borrows the item's count spends what the item has left.
        let shared = &item;
        shared.visit().expect("the fourth visit fits");
        assert_eq!(
            stopped(shared.visit()).setting,
            Some(MAX_STATE_EDGE_VISITS),
            "production, checking and replay in one item never reset the count"
        );

        // A standalone check begins at zero under the same bounds.
        let standalone = ProbabilityCheck::start(&bounds);
        standalone.visit_edges(4).expect("a fresh count");
        stopped(standalone.visit());
    }

    #[trace("FR-203-AC-29")]
    #[test]
    fn cancellation_and_deadline_are_stops_never_a_verdict_or_a_visit_limit() {
        for (cause, expected) in [
            (CancelCause::Requested, StopCause::Cancelled),
            (CancelCause::Deadline, StopCause::Deadline),
        ] {
            let cancel = Cancel::new();
            let bounds = ProbabilityBounds::new(&limits(1_000), &cancel);
            let check = ProbabilityCheck::start(&bounds);
            check.visit().unwrap();
            cancel.cancel(cause);
            let record = stopped(check.poll());
            assert_eq!(record.cause, expected);
            assert_eq!(record.setting, None);
            assert_eq!(stopped(check.visit()).cause, expected);

            let one = Rational::from_integer(filament_exact::Integer::from(1_u64));
            let outcome = check.arithmetic(RationalArithmetic::Add(&one, &one));
            match check.finish(outcome) {
                Err(ProbabilityDocumentError::Stopped(record)) => {
                    assert_eq!(record.cause, expected)
                }
                other => panic!("arithmetic under a tripped cancel must stop: {other:?}"),
            }
        }
    }
}
