// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact rational arithmetic and order for the engine's producers, under the
//! caller's value bounds and storage owner.
//!
//! Kernel numbers have no `Clone`, `Ord` or `Display`: a copy is
//! [`Numbers::copy`], an order [`Numbers::less`], and every operation admits
//! its operands and result and reports the kernel's [`Stop`].

use filament_exact::{
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds, Integer,
    IntegerArithmetic, OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic,
    Stop, StorageBudget,
};

/// The value of a completed kernel operation, or its stop.
pub(crate) fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Exact arithmetic under one caller's bounds and storage owner.
#[derive(Clone, Copy)]
pub(crate) struct Numbers<'c> {
    bounds: &'c Bounds,
    storage: &'c StorageBudget,
}

impl<'c> Numbers<'c> {
    pub(crate) const fn under(bounds: &'c Bounds, storage: &'c StorageBudget) -> Self {
        Self { bounds, storage }
    }

    /// `numerator / denominator`, reduced.
    pub(crate) fn ratio(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, Stop> {
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
    }

    /// The whole number `value` as a rational.
    pub(crate) fn whole(&self, value: &Integer) -> Result<Rational, Stop> {
        self.ratio(value, &Integer::one())
    }

    pub(crate) fn copy(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    pub(crate) fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            RationalArithmetic::Add(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    pub(crate) fn mul(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            RationalArithmetic::Multiply(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    pub(crate) fn integer_mul(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// Whether `left < right`.
    pub(crate) fn less(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        completed(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Rationals(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// The smaller of `left` and `right`, copied.
    pub(crate) fn min(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.copy(if self.less(right, left)? { right } else { left })
    }

    /// The least common multiple of two positive whole numbers:
    /// `left * (right / gcd(left, right))`, the reduced denominator of
    /// `left / right` being `right / gcd`.
    pub(crate) fn lcm(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        let reduced = self.ratio(left, right)?;
        self.integer_mul(left, reduced.denominator())
    }
}
