// SPDX-License-Identifier: AGPL-3.0-or-later
//! The kernel's bounded integer operations, under one pass's bounds and
//! storage, in the shapes the checker's range derivations read.

use filament_exact::{
    divide, evaluate_integer_arithmetic, order_numbers, Bounds, DivisionMember, DivisionProfile,
    Integer, IntegerArithmetic, IntegerDomain, IntegerInterval, LimitKind, Needed,
    NumericMembershipFailure, OrderedOperands, OrderingOperator, Outcome, Rational, RationalDomain,
    StorageBudget,
    Stop,
};

/// The bounds and storage one derivation's integer operations run under.
#[derive(Clone, Copy)]
pub(crate) struct ExactOps<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

impl<'a> ExactOps<'a> {
    pub(crate) const fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }

    fn arithmetic(self, operation: IntegerArithmetic<'_>) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// `left + right`.
    pub(crate) fn add(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.arithmetic(IntegerArithmetic::Add(left, right))
    }

    /// `left - right`.
    pub(crate) fn sub(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.arithmetic(IntegerArithmetic::Subtract(left, right))
    }

    /// `left * right`.
    pub(crate) fn mul(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.arithmetic(IntegerArithmetic::Multiply(left, right))
    }

    /// `-value`.
    pub(crate) fn neg(self, value: &Integer) -> Result<Integer, Stop> {
        self.arithmetic(IntegerArithmetic::Negate(value))
    }

    /// `|value|`.
    pub(crate) fn abs(self, value: &Integer) -> Result<Integer, Stop> {
        if value.is_negative() {
            self.neg(value)
        } else {
            self.copy(value)
        }
    }

    /// `value` copied.
    pub(crate) fn copy(self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// Whether `left operator right` holds.
    pub(crate) fn holds(
        self,
        left: &Integer,
        operator: OrderingOperator,
        right: &Integer,
    ) -> Result<bool, Stop> {
        completed(order_numbers(
            operator,
            OrderedOperands::Integers(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// A copy of the smaller of `left` and `right`.
    pub(crate) fn min(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        if self.holds(left, OrderingOperator::LessOrEqual, right)? {
            self.copy(left)
        } else {
            self.copy(right)
        }
    }

    /// A copy of the larger of `left` and `right`.
    pub(crate) fn max(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        if self.holds(left, OrderingOperator::GreaterOrEqual, right)? {
            self.copy(left)
        } else {
            self.copy(right)
        }
    }

    /// The quotient of `dividend` by `divisor` under `law`; a zero divisor
    /// is the kernel's undefined stop.
    pub(crate) fn quotient(
        self,
        law: DivisionProfile,
        dividend: &Integer,
        divisor: &Integer,
    ) -> Result<Integer, Stop> {
        completed(divide(
            law,
            DivisionMember::Quotient,
            dividend,
            divisor,
            &IntegerDomain::Mathematical,
            self.bounds,
            self.storage,
        ))
    }

    /// The remainder of `dividend` by `divisor` under `law`.
    pub(crate) fn remainder(
        self,
        law: DivisionProfile,
        dividend: &Integer,
        divisor: &Integer,
    ) -> Result<Integer, Stop> {
        completed(divide(
            law,
            DivisionMember::Remainder,
            dividend,
            divisor,
            &IntegerDomain::Mathematical,
            self.bounds,
            self.storage,
        ))
    }

    /// `[lower, upper]`; an empty interval is the kernel's semantic stop.
    pub(crate) fn interval(self, lower: Integer, upper: Integer) -> Result<IntegerInterval, Stop> {
        IntegerInterval::construct(lower, upper, self.bounds, self.storage)
    }

    /// Whether `interval` holds `value`, under the pass's integer-size limit.
    pub(crate) fn contains(self, interval: &IntegerInterval, value: &Integer) -> Result<bool, Stop> {
        let ceiling = self.bounds.limits().integer_bits;
        interval
            .try_contains_bounded(value, ceiling, self.bounds.cancel())
            .map_err(membership_stop)
    }

    /// Whether `domain` holds `value`, under the pass's integer-size limit.
    pub(crate) fn contains_rational(
        self,
        domain: &RationalDomain,
        value: &Rational,
    ) -> Result<bool, Stop> {
        let ceiling = self.bounds.limits().integer_bits;
        domain
            .try_contains_bounded(value, ceiling, self.bounds.cancel())
            .map_err(membership_stop)
    }

    /// `value / 1`.
    pub(crate) fn rational(self, value: &Integer) -> Result<Rational, Stop> {
        Rational::from_parts(value, &Integer::one(), self.bounds, self.storage)
    }
}

/// The stop of a bounded membership test that did not complete.
fn membership_stop(failure: NumericMembershipFailure) -> Stop {
    match failure {
        NumericMembershipFailure::UnsupportedSize {
            measured_bits,
            limit_bits,
            ..
        } => Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound: limit_bits,
            needed: Needed::Exact(measured_bits),
        },
        NumericMembershipFailure::Cancelled(cause) => Stop::Cancelled { cause },
    }
}
