// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact numeric operations under the provider route's value and storage bounds.

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, Stop, StorageBudget,
};
use fsl_replay::{HybridBox, HybridInterval};

fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Exact operations sharing one route's bounds and storage owner.
#[derive(Clone, Copy)]
pub(crate) struct Numbers<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a> Numbers<'a> {
    /// Exact operations under one provider route.
    pub(crate) const fn under(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }

    /// A checked copy of an integer.
    pub(crate) fn copy_integer(self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// A checked copy of a rational.
    pub(crate) fn copy_rational(self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// A checked copy of a rational.
    pub(crate) fn copy(self, value: &Rational) -> Result<Rational, Stop> {
        self.copy_rational(value)
    }

    /// A checked copy of a native interval.
    pub(crate) fn copy_interval(self, value: &HybridInterval) -> Result<HybridInterval, Stop> {
        Ok(HybridInterval {
            lower: value
                .lower
                .as_ref()
                .map(|end| self.copy_rational(end))
                .transpose()?,
            upper: value
                .upper
                .as_ref()
                .map(|end| self.copy_rational(end))
                .transpose()?,
        })
    }

    /// A checked copy of a native box.
    pub(crate) fn copy_box(self, value: &HybridBox) -> Result<HybridBox, Stop> {
        value
            .iter()
            .map(|interval| self.copy_interval(interval))
            .collect()
    }

    /// A reduced rational from exact parts.
    pub(crate) fn ratio(
        self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, Stop> {
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
    }

    /// Rational division through checked integer products and reduction.
    pub(crate) fn divide_rational(
        self,
        dividend: &Rational,
        divisor: &Rational,
    ) -> Result<Rational, Stop> {
        let numerator = self.integer(IntegerArithmetic::Multiply(
            dividend.numerator(),
            divisor.denominator(),
        ))?;
        let denominator = self.integer(IntegerArithmetic::Multiply(
            dividend.denominator(),
            divisor.numerator(),
        ))?;
        self.ratio(&numerator, &denominator)
    }

    /// An integer as a rational.
    pub(crate) fn from_integer(self, value: &Integer) -> Result<Rational, Stop> {
        self.ratio(value, &Integer::one())
    }

    /// Rational addition, subtraction, multiplication, or negation.
    pub(crate) fn rational_arithmetic(
        self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// Bounded rational addition.
    pub(crate) fn add(self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Add(left, right))
    }

    /// Bounded rational subtraction.
    pub(crate) fn sub(self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Subtract(left, right))
    }

    /// Bounded rational multiplication.
    pub(crate) fn mul(self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Multiply(left, right))
    }

    /// Bounded rational negation.
    pub(crate) fn neg(self, value: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Negate(value))
    }

    /// Rational ordering.
    pub(crate) fn compare(
        self,
        left: &Rational,
        right: &Rational,
        operator: OrderingOperator,
    ) -> Result<bool, Stop> {
        completed(order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// Rational equality through the bounded ordering API.
    pub(crate) fn equal(self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        self.compare(left, right, OrderingOperator::LessOrEqual)?
            .then(|| self.compare(left, right, OrderingOperator::GreaterOrEqual))
            .transpose()
            .map(|equal| equal.unwrap_or(false))
    }

    /// Integer addition, subtraction, multiplication, or negation.
    pub(crate) fn integer(self, operation: IntegerArithmetic<'_>) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// Integer ordering.
    pub(crate) fn compare_integer(
        self,
        left: &Integer,
        right: &Integer,
        operator: OrderingOperator,
    ) -> Result<bool, Stop> {
        completed(order_numbers(
            operator,
            OrderedOperands::Integers(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// Floor quotient and remainder.
    pub(crate) fn floor_divide(
        self,
        dividend: &Integer,
        divisor: &Integer,
    ) -> Result<(Integer, Integer), Stop> {
        let quotient = completed(divide(
            DivisionProfile::Floor,
            DivisionMember::Quotient,
            dividend,
            divisor,
            &IntegerDomain::Mathematical,
            self.bounds,
            self.storage,
        ))?;
        let product = self.integer(IntegerArithmetic::Multiply(divisor, &quotient))?;
        let remainder = self.integer(IntegerArithmetic::Subtract(dividend, &product))?;
        Ok((quotient, remainder))
    }

    /// `2^exponent`.
    pub(crate) fn power_of_two(self, exponent: u64) -> Result<Integer, Stop> {
        Integer::from(2_i64).pow(&Integer::from(exponent), self.bounds, self.storage)
    }

    /// `10^exponent`.
    pub(crate) fn power_of_ten(self, exponent: u64) -> Result<Integer, Stop> {
        Integer::power_of_ten(exponent, self.bounds, self.storage)
    }

    /// Exact nonnegative integer square root, if the value is a square.
    pub(crate) fn integer_square_root(self, value: &Integer) -> Result<Option<Integer>, Stop> {
        if value.is_negative() {
            return Ok(None);
        }
        let one = Integer::one();
        let two = Integer::from(2_i64);
        let mut low = Integer::zero();
        let mut high = self.integer(IntegerArithmetic::Add(value, &one))?;
        loop {
            let adjacent = self.integer(IntegerArithmetic::Add(&low, &one))?;
            if !self.compare_integer(&adjacent, &high, OrderingOperator::Less)? {
                break;
            }
            let sum = self.integer(IntegerArithmetic::Add(&low, &high))?;
            let middle = self.floor_divide(&sum, &two)?.0;
            let square = self.integer(IntegerArithmetic::Multiply(&middle, &middle))?;
            if self.compare_integer(&square, value, OrderingOperator::LessOrEqual)? {
                low = middle;
            } else {
                high = middle;
            }
        }
        let square = self.integer(IntegerArithmetic::Multiply(&low, &low))?;
        let equal = self.compare_integer(&square, value, OrderingOperator::LessOrEqual)?
            && self.compare_integer(&square, value, OrderingOperator::GreaterOrEqual)?;
        Ok(equal.then_some(low))
    }
}
