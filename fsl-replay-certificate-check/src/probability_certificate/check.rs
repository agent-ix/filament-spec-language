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

use std::cell::{Cell, RefCell};
use std::cmp::Ordering;

use filament_eval::StorageLimits;
use filament_exact::{
    Bounds, Cancel, Integer, IntegerArithmetic, OrderedOperands, OrderingOperator, Outcome,
    Rational, RationalArithmetic, StorageBudget, ValueLimits,
};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::exec::{Exec, StorageOwner};

use super::ProbabilityDocumentError;
use super::ProbabilityDocumentLimits;
use crate::certificate::exact_ops;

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
    storage_bytes: u64,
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
            storage_bytes: limits.storage_bytes,
        }
    }
}

/// The counts of one probability item or standalone check, and the evaluation
/// context its model operations run under. The context's builder budget is the
/// check's one working storage owner.
pub struct ProbabilityCheck<'a> {
    exec: Exec<'a>,
    ctx: RefCell<EvalContext<'a>>,
    storage: StorageBudget,
    bounds: &'a ProbabilityBounds,
    document_mode: Cell<EvidenceMode>,
}

/// The document's output policy and its optional pre-existing work allowance.
#[derive(Clone, Copy)]
pub(super) struct DocumentCheckScope<'a, 'b> {
    pub(super) work: Option<&'a ProbabilityCheck<'b>>,
    pub(super) mode: EvidenceMode,
}

impl DocumentCheckScope<'_, '_> {
    pub(super) fn within<R>(
        self,
        own: &ProbabilityBounds,
        body: impl FnOnce(&ProbabilityCheck<'_>) -> R,
    ) -> R {
        ProbabilityCheck::within(self.work, own, |meter| {
            struct RestoreMode<'a>(&'a Cell<EvidenceMode>, EvidenceMode);

            impl Drop for RestoreMode<'_> {
                fn drop(&mut self) {
                    self.0.set(self.1);
                }
            }

            let _restore =
                RestoreMode(&meter.document_mode, meter.document_mode.replace(self.mode));
            body(meter)
        })
    }
}

impl<'a, 'b> From<Option<&'a ProbabilityCheck<'b>>> for DocumentCheckScope<'a, 'b> {
    fn from(work: Option<&'a ProbabilityCheck<'b>>) -> Self {
        let mode = work.map_or(EvidenceMode::Checked, |meter| meter.document_mode.get());
        Self { work, mode }
    }
}

/// Exact operations of the check run against its bounds and the builder
/// budget of its evaluation context, without borrowing the context.
impl exact_ops::Route for ProbabilityCheck<'_> {
    fn bounds(&self) -> &Bounds {
        &self.bounds.bounds
    }

    fn storage(&self) -> &StorageBudget {
        &self.storage
    }
}

impl<'a> ProbabilityCheck<'a> {
    /// Start counting from zero under `bounds`.
    #[must_use]
    pub fn start(bounds: &'a ProbabilityBounds) -> Self {
        let ctx = EvalContext::route_root(
            &bounds.bounds,
            StorageLimits {
                pending_bytes: bounds.storage_bytes,
                builder_bytes: bounds.storage_bytes,
            },
            StorageSettings {
                builder: STORAGE_SETTING,
                pending: STORAGE_SETTING,
            },
        );
        let storage = ctx.builder().clone();
        let owner = StorageOwner::new(storage.clone(), STORAGE_SETTING);
        Self {
            exec: Exec::route_root(&bounds.bounds, owner),
            ctx: RefCell::new(ctx),
            storage,
            bounds,
            document_mode: Cell::new(EvidenceMode::Checked),
        }
    }

    pub(super) fn copy_document(&self, bytes: &[u8]) -> Option<Box<[u8]>> {
        self.document_mode.get().is_checked().then(|| bytes.into())
    }

    /// Run `body` under the caller's check `work`, or, outside an item, under
    /// a check of its own over `own`. The check holds its evaluation context
    /// mutably, so its lifetime is invariant and the two checks cannot share
    /// one binding; `body` takes either.
    pub fn within<R>(
        work: Option<&ProbabilityCheck<'_>>,
        own: &ProbabilityBounds,
        body: impl FnOnce(&ProbabilityCheck<'_>) -> R,
    ) -> R {
        match work {
            Some(check) => body(check),
            None => body(&ProbabilityCheck::start(own)),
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
            &self.storage,
        )
    }

    /// Order two exact numbers under the same bounds.
    pub fn order(
        &self,
        operator: OrderingOperator,
        operands: OrderedOperands<'_>,
    ) -> Outcome<bool> {
        filament_exact::order_numbers(operator, operands, &self.bounds.bounds, &self.storage)
    }

    /// `a + b` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::rational(RationalArithmetic::Add(a, b), self))
    }

    /// `a - b` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::rational(
            RationalArithmetic::Subtract(a, b),
            self,
        ))
    }

    /// `a * b` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::rational(
            RationalArithmetic::Multiply(a, b),
            self,
        ))
    }

    /// `a / b` under the check's bounds; a zero divisor is `Malformed`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::rational(RationalArithmetic::Divide(a, b), self))
    }

    /// `-a` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn neg(&self, a: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::rational(RationalArithmetic::Negate(a), self))
    }

    /// A bounded copy of `value` in the check's storage.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn copy(&self, value: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::copy_rational(value, self))
    }

    /// A bounded copy of `value` in the check's storage.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn copy_integer(&self, value: &Integer) -> Result<Integer, ProbabilityDocumentError> {
        self.kernel(exact_ops::copy_integer(value, self))
    }

    /// The whole number `value` as a rational.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn from_integer(&self, value: &Integer) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::whole(value, self))
    }

    /// The small whole number `value` as a rational.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn integer(&self, value: i64) -> Result<Rational, ProbabilityDocumentError> {
        self.from_integer(&Integer::from(value))
    }

    /// `numerator / denominator`, reduced; a zero denominator is `Malformed`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn ratio(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, ProbabilityDocumentError> {
        self.kernel(exact_ops::ratio(numerator, denominator, self))
    }

    /// The order of `a` and `b` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn cmp(&self, a: &Rational, b: &Rational) -> Result<Ordering, ProbabilityDocumentError> {
        self.kernel(exact_ops::order(a, b, self))
    }

    /// `a < b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn lt(&self, a: &Rational, b: &Rational) -> Result<bool, ProbabilityDocumentError> {
        Ok(self.cmp(a, b)?.is_lt())
    }

    /// `a <= b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn le(&self, a: &Rational, b: &Rational) -> Result<bool, ProbabilityDocumentError> {
        Ok(self.cmp(a, b)?.is_le())
    }

    /// `a > b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn gt(&self, a: &Rational, b: &Rational) -> Result<bool, ProbabilityDocumentError> {
        Ok(self.cmp(a, b)?.is_gt())
    }

    /// `a >= b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn ge(&self, a: &Rational, b: &Rational) -> Result<bool, ProbabilityDocumentError> {
        Ok(self.cmp(a, b)?.is_ge())
    }

    /// A copy of the smaller of `a` and `b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn min(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.copy(if self.le(a, b)? { a } else { b })
    }

    /// A copy of the larger of `a` and `b`.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn max(&self, a: &Rational, b: &Rational) -> Result<Rational, ProbabilityDocumentError> {
        self.copy(if self.ge(a, b)? { a } else { b })
    }

    /// Whether `operator` holds between two integers under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::finish`].
    pub fn integer_order(
        &self,
        operator: OrderingOperator,
        a: &Integer,
        b: &Integer,
    ) -> Result<bool, ProbabilityDocumentError> {
        self.finish(self.order(operator, OrderedOperands::Integers(a, b)))
    }

    /// Integer arithmetic under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn integer_arithmetic(
        &self,
        operation: IntegerArithmetic<'_>,
    ) -> Result<Integer, ProbabilityDocumentError> {
        self.kernel(exact_ops::integer(operation, self))
    }

    /// The decimal text of `value` under the check's bounds.
    ///
    /// # Errors
    ///
    /// As [`Self::kernel`].
    pub fn integer_text(
        &self,
        value: &Integer,
    ) -> Result<filament_exact::DecimalText, ProbabilityDocumentError> {
        self.kernel(value.to_decimal_text(&self.bounds.bounds, &self.storage))
    }

    /// A kernel result as a value, or its stop as [`Self::stop_error`].
    ///
    /// # Errors
    ///
    /// The stop record, or `Malformed` for a semantic refusal.
    pub fn kernel<T>(
        &self,
        result: Result<T, filament_exact::Stop>,
    ) -> Result<T, ProbabilityDocumentError> {
        result.map_err(|stop| self.stop_error(stop))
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

    /// A kernel stop as the error that carries its record; a semantic or
    /// physical refusal, which has no bound record, keeps its kernel stop.
    #[must_use]
    pub fn stop_error(&self, stop: filament_exact::Stop) -> ProbabilityDocumentError {
        match self.exec.stop_record(stop) {
            Ok(record) => ProbabilityDocumentError::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                ProbabilityDocumentError::Kernel(Box::new(stop))
            }
        }
    }

    /// Carry a stop record built below this check, under its storage setting.
    #[must_use]
    pub(crate) fn stop_record_error(
        &self,
        record: fsl_foundation::stop_record::StopRecord,
    ) -> ProbabilityDocumentError {
        ProbabilityDocumentError::Stopped(self.exec.adopt_record(record))
    }

    /// A document-owned working-byte refusal, named by its configured setting.
    pub fn storage_limit_error(
        &self,
        setting: &'static str,
        bound: u64,
        actual: u64,
    ) -> ProbabilityDocumentError {
        let stop = filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
            class: filament_exact::StorageClass::Workspace,
            bound,
            requested: filament_exact::Needed::Exact(actual),
        });
        match self.exec.stop_record_with_storage_setting(stop, setting) {
            Ok(record) => ProbabilityDocumentError::Stopped(record),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                ProbabilityDocumentError::Kernel(Box::new(stop))
            }
        }
    }

    /// The kernel bounds of this check, for operations that take them directly.
    #[must_use]
    pub fn bounds(&self) -> &'a Bounds {
        &self.bounds.bounds
    }

    /// The working storage of this check: the builder budget of its context.
    #[must_use]
    pub fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    /// The check's evaluation context, for model operations that read it.
    /// The borrow ends with the statement that takes it.
    pub fn ctx(&self) -> std::cell::Ref<'_, EvalContext<'a>> {
        self.ctx.borrow()
    }

    /// The check's evaluation context, for model operations that advance it.
    /// The borrow ends with the statement that takes it, and no other borrow
    /// of the context may be live meanwhile.
    pub fn ctx_mut(&self) -> std::cell::RefMut<'_, EvalContext<'a>> {
        self.ctx.borrow_mut()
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

    #[test]
    fn portable_document_policy_preserves_shared_work_and_restores_the_default() {
        let bounds = ProbabilityBounds::new(&limits(2), &Cancel::new());
        let check = ProbabilityCheck::start(&bounds);
        let document = b"canonical";
        assert_eq!(
            check.copy_document(document).as_deref(),
            Some(document.as_slice())
        );

        for work in [None, Some(&check)] {
            let scope = DocumentCheckScope {
                work,
                mode: EvidenceMode::Off,
            };
            scope.within(&bounds, |meter| {
                meter.visit().unwrap();
                assert!(meter.copy_document(document).is_none());
                DocumentCheckScope::from(Some(meter)).within(&bounds, |nested| {
                    assert!(nested.copy_document(document).is_none());
                });
            });
        }

        check.visit().unwrap();
        assert_eq!(stopped(check.visit()).cause, StopCause::SearchLimit);
        assert_eq!(
            check.copy_document(document).as_deref(),
            Some(document.as_slice())
        );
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
        let record = stopped(standalone.visit());
        assert_eq!(record.setting, Some(MAX_STATE_EDGE_VISITS));
        assert_eq!(record.bound, Some(4));
    }

    #[trace("FR-203-AC-29")]
    #[test]
    fn cancellation_and_deadline_are_stops_never_a_verdict_or_a_visit_limit() {
        for (cause, expected, setting) in [
            (CancelCause::Requested, StopCause::Cancelled, None),
            (
                CancelCause::Deadline,
                StopCause::Deadline,
                Some("evaluation.deadline_ms"),
            ),
        ] {
            let cancel = Cancel::new();
            let bounds = ProbabilityBounds::new(&limits(1_000), &cancel);
            let check = ProbabilityCheck::start(&bounds);
            check.visit().unwrap();
            let one = check.integer(1).unwrap();
            cancel.cancel(cause);
            let record = stopped(check.poll());
            assert_eq!(record.cause, expected);
            assert_eq!(record.setting, setting);
            assert_eq!(stopped(check.visit()).cause, expected);

            match check.add(&one, &one) {
                Err(ProbabilityDocumentError::Stopped(record)) => {
                    assert_eq!(record.cause, expected)
                }
                other => panic!("arithmetic under a tripped cancel must stop: {other:?}"),
            }
        }
    }
}
