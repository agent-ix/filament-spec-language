// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's exact arithmetic under the invocation's [`Bounds`] and
//! [`StorageBudget`].
//!
//! Every operation is the kernel's public bounded operation; a stop is the
//! kernel's own and propagates unchanged. A minimum or maximum orders its
//! operands under the bounds and picks one, computing nothing new.

use filament_exact::{
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds, Integer,
    IntegerArithmetic, NodeKey, OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic,
    Stop, StorageBox, StorageBudget,
};

/// The value an outcome completed with, or the stop it stopped with.
pub(crate) fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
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
    pub(crate) fn ratio(&self, numerator: &Integer, denominator: &Integer) -> Result<Rational, Stop> {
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

    pub(crate) fn rational_sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational(RationalArithmetic::Subtract(left, right))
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
    pub(crate) fn max<'v>(&self, left: &'v Integer, right: &'v Integer) -> Result<&'v Integer, Stop> {
        Ok(if self.less(left, right)? { right } else { left })
    }

    /// The smaller of `left` and `right`.
    pub(crate) fn min<'v>(&self, left: &'v Integer, right: &'v Integer) -> Result<&'v Integer, Stop> {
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
}
