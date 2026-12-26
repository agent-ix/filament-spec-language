// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's exact arithmetic under the invocation's [`Bounds`] and
//! [`StorageBudget`].
//!
//! Every operation is the kernel's public bounded operation; a stop is the
//! kernel's own and propagates unchanged. A minimum or maximum orders its
//! operands under the bounds and picks one, computing nothing new.

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, is_identifier,
    order_numbers, Bounds, DivisionMember, DivisionProfile, Identifier, Integer, IntegerArithmetic,
    IntegerDomain, IntegerInterval, LimitKind, Needed, NodeKey, NumericMembershipFailure,
    OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic, RationalDomain, Stop,
    StorageBox, StorageBudget,
};

/// The value an outcome completed with, or the stop it stopped with.
pub(crate) fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// The bounds of a rational conversion site: `bounds` with integers capped
/// at the checker's `s3.rational_bits`, observing the same cancellation.
/// Plain Integer checking keeps `bounds` itself; only a conversion to or
/// between rationals (a rational literal, a unit conversion) runs under the
/// cap, and its integer-size stop is that setting's refusal.
pub(crate) fn rational_bounds(bounds: &Bounds, rational_bits: u64) -> Bounds {
    let limits = *bounds.limits();
    Bounds::new(
        filament_exact::ValueLimits {
            integer_bits: limits.integer_bits.min(rational_bits),
            ..limits
        },
        bounds.cancel().clone(),
    )
}

/// The bounds and storage one stage's exact arithmetic runs under.
#[derive(Clone, Copy)]
pub(crate) struct Exact<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a> Exact<'a> {
    pub(crate) const fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }

    pub(crate) const fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    pub(crate) const fn storage(&self) -> &'a StorageBudget {
        self.storage
    }

    /// The identity-encoding limits of this storage's bound.
    pub(crate) fn canonical_limits(&self) -> filament_canonical::Limits {
        filament_canonical::Limits::new(self.storage.bound())
    }

    fn integer(&self, operation: IntegerArithmetic<'_>) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    fn rational(&self, operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    pub(crate) fn add(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Add(left, right))
    }

    pub(crate) fn sub(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Subtract(left, right))
    }

    pub(crate) fn mul(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Multiply(left, right))
    }

    pub(crate) fn neg(&self, operand: &Integer) -> Result<Integer, Stop> {
        self.integer(IntegerArithmetic::Negate(operand))
    }

    /// A copy of `value`.
    pub(crate) fn copy(&self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// `value/1`.
    pub(crate) fn of_integer(&self, value: &Integer) -> Result<Rational, Stop> {
        Rational::from_parts(value, &Integer::one(), self.bounds, self.storage)
    }

    /// The reduced `numerator/denominator`.
    pub(crate) fn ratio(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, Stop> {
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
    }

    /// `1/1`.
    pub(crate) fn rational_one(&self) -> Result<Rational, Stop> {
        self.of_integer(&Integer::one())
    }

    /// A copy of `value`.
    pub(crate) fn copy_rational(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    pub(crate) fn rational_add(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational(RationalArithmetic::Add(left, right))
    }

    pub(crate) fn rational_mul(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational(RationalArithmetic::Multiply(left, right))
    }

    /// `left / right`; a zero divisor is the kernel's division-by-zero stop.
    pub(crate) fn rational_div(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational(RationalArithmetic::Divide(left, right))
    }

    pub(crate) fn rational_neg(&self, operand: &Rational) -> Result<Rational, Stop> {
        self.rational(RationalArithmetic::Negate(operand))
    }

    /// Whether `left < right`.
    pub(crate) fn less(&self, left: &Integer, right: &Integer) -> Result<bool, Stop> {
        completed(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Integers(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// Whether `left < right`.
    pub(crate) fn rational_less(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        completed(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Rationals(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// The larger of `left` and `right`.
    pub(crate) fn max<'v>(
        &self,
        left: &'v Integer,
        right: &'v Integer,
    ) -> Result<&'v Integer, Stop> {
        Ok(if self.less(left, right)? { right } else { left })
    }

    /// The smaller of `left` and `right`.
    pub(crate) fn min<'v>(
        &self,
        left: &'v Integer,
        right: &'v Integer,
    ) -> Result<&'v Integer, Stop> {
        Ok(if self.less(right, left)? { right } else { left })
    }

    /// The canonical decimal spelling of `value`.
    pub(crate) fn text(&self, value: &Integer) -> Result<String, Stop> {
        Ok(value
            .to_decimal_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }

    /// `value` as `numerator/denominator`.
    pub(crate) fn rational_text(&self, value: &Rational) -> Result<String, Stop> {
        Ok(format!(
            "{}/{}",
            self.text(value.numerator())?,
            self.text(value.denominator())?
        ))
    }

    /// The canonical structural spelling of `key`.
    pub(crate) fn key_text(&self, key: &NodeKey) -> Result<String, Stop> {
        Ok(key
            .to_identity_text(self.bounds, self.storage)?
            .as_str()
            .to_owned())
    }

    /// `value` retained under a storage lease, shared by its clones.
    pub(crate) fn retain<T>(&self, value: T) -> Result<StorageBox<T>, Stop> {
        StorageBox::admitted(value, self.bounds, self.storage)
    }

    /// `text` as an identifier, or `None` when it is not one.
    pub(crate) fn identifier(&self, text: &str) -> Result<Option<Identifier>, Stop> {
        if !is_identifier(text, self.bounds, self.storage)? {
            return Ok(None);
        }
        Identifier::construct(text.to_owned(), self.bounds, self.storage).map(Some)
    }
}

/// The checker's interval and division arithmetic: the range derivations of
/// `mod`, `div` and `rem` and the literal membership tests.
impl Exact<'_> {
    /// `|value|`.
    pub(crate) fn abs(self, value: &Integer) -> Result<Integer, Stop> {
        if value.is_negative() {
            self.neg(value)
        } else {
            self.copy(value)
        }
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
    pub(crate) fn min_copy(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        if self.holds(left, OrderingOperator::LessOrEqual, right)? {
            self.copy(left)
        } else {
            self.copy(right)
        }
    }

    /// A copy of the larger of `left` and `right`.
    pub(crate) fn max_copy(self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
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
    pub(crate) fn contains(
        self,
        interval: &IntegerInterval,
        value: &Integer,
    ) -> Result<bool, Stop> {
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
