// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact integer and rational arithmetic and order for the engines, under the
//! value bounds and a storage budget.
//!
//! Every operation admits its operands and result against the bounds, reserves
//! the bytes of what it builds from the storage budget and polls cancellation.
//! Kernel values have no `Clone`, `Ord` or `Display`: a copy is
//! [`Numbers::copy`] and an order is [`Numbers::order`]. A refusal is the
//! kernel's [`Stop`].

use std::cmp::Ordering;

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, SemanticStop, Stop, StorageBudget,
    Undefined,
};
use fsl_foundation::exec::Exec;
use num_bigint::BigInt;

/// The bounds and the storage exact arithmetic runs under.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Numbers<'c> {
    bounds: &'c Bounds,
    storage: &'c StorageBudget,
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

impl<'c> Numbers<'c> {
    /// Arithmetic under the bounds and the storage owner of the route `exec`.
    pub(crate) fn of(exec: &'c Exec<'_>) -> Self {
        Self {
            bounds: exec.bounds(),
            storage: exec.storage().budget(),
        }
    }

    /// Arithmetic under `bounds`, reserving from `storage`.
    pub(crate) const fn under(bounds: &'c Bounds, storage: &'c StorageBudget) -> Self {
        Self { bounds, storage }
    }

    /// The bounds the arithmetic runs under.
    pub(crate) const fn bounds(&self) -> &'c Bounds {
        self.bounds
    }

    /// The storage the arithmetic reserves from.
    pub(crate) const fn storage(&self) -> &'c StorageBudget {
        self.storage
    }

    /// The rational `numerator / denominator`, reduced.
    pub(crate) fn ratio(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<Rational, Stop> {
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
    }

    /// The rational whose value is `whole`.
    pub(crate) fn rational(&self, whole: &Integer) -> Result<Rational, Stop> {
        self.ratio(whole, &Integer::one())
    }

    /// The rational whose value is `count`.
    pub(crate) fn count(&self, count: u64) -> Result<Rational, Stop> {
        self.rational(&Integer::from(count))
    }

    /// The rational zero.
    pub(crate) fn zero(&self) -> Result<Rational, Stop> {
        self.count(0)
    }

    /// The rational one.
    pub(crate) fn one(&self) -> Result<Rational, Stop> {
        self.count(1)
    }

    /// A copy of `value` under this storage.
    pub(crate) fn copy(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// A copy of every rational of `values`.
    pub(crate) fn copy_all(&self, values: &[Rational]) -> Result<Vec<Rational>, Stop> {
        values.iter().map(|value| self.copy(value)).collect()
    }

    /// A copy of every indexed rational of `values`.
    pub(crate) fn copy_indexed(
        &self,
        values: &[(usize, Rational)],
    ) -> Result<Vec<(usize, Rational)>, Stop> {
        values
            .iter()
            .map(|(place, value)| Ok((*place, self.copy(value)?)))
            .collect()
    }

    /// `value` as a big integer, through its canonical decimal text.
    pub(crate) fn to_big(&self, value: &Integer) -> Result<BigInt, Stop> {
        let text = value.to_decimal_text(self.bounds, self.storage)?;
        Ok(text
            .as_str()
            .parse::<BigInt>()
            .expect("canonical decimal text of an integer is a big integer"))
    }

    /// The integer whose value is `value`.
    pub(crate) fn from_big(&self, value: &BigInt) -> Result<Integer, Stop> {
        let (sign, digits) = value.to_u64_digits();
        let base = Integer::from(1_i128 << 64);
        let mut whole = Integer::zero();
        for digit in digits.iter().rev() {
            whole = self.integer_add(
                &self.integer_multiply(&whole, &base)?,
                &Integer::from(*digit),
            )?;
        }
        if sign == num_bigint::Sign::Minus {
            whole = completed(evaluate_integer_arithmetic(
                IntegerArithmetic::Negate(&whole),
                None,
                self.bounds,
                self.storage,
            ))?;
        }
        Ok(whole)
    }

    /// `left * right` over integers.
    pub(crate) fn integer_multiply(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// The rational whose value is the big integer `value`.
    pub(crate) fn rational_of_big(&self, value: &BigInt) -> Result<Rational, Stop> {
        self.rational(&self.from_big(value)?)
    }

    fn rational_arithmetic(&self, operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
        completed(evaluate_rational_arithmetic(
            operation,
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// `left + right`.
    pub(crate) fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Add(left, right))
    }

    /// `left - right`.
    pub(crate) fn sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Subtract(left, right))
    }

    /// `left * right`.
    pub(crate) fn mul(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Multiply(left, right))
    }

    /// `left / right`, or `None` for a zero divisor.
    pub(crate) fn div(&self, left: &Rational, right: &Rational) -> Result<Option<Rational>, Stop> {
        match self.rational_arithmetic(RationalArithmetic::Divide(left, right)) {
            Ok(value) => Ok(Some(value)),
            Err(Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero))) => Ok(None),
            Err(stop) => Err(stop),
        }
    }

    /// `left + right` over integers.
    pub(crate) fn integer_add(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// Whether `left` stands to `right` as `operator` says.
    pub(crate) fn holds(
        &self,
        operator: OrderingOperator,
        left: &Rational,
        right: &Rational,
    ) -> Result<bool, Stop> {
        completed(order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            self.bounds,
            self.storage,
        ))
    }

    /// `left < right`.
    pub(crate) fn less(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        self.holds(OrderingOperator::Less, left, right)
    }

    /// `left <= right`.
    pub(crate) fn at_most(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        self.holds(OrderingOperator::LessOrEqual, left, right)
    }

    /// `left > right`.
    pub(crate) fn greater(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        self.holds(OrderingOperator::Greater, left, right)
    }

    /// The order of `left` and `right`.
    pub(crate) fn order(&self, left: &Rational, right: &Rational) -> Result<Ordering, Stop> {
        fsl_eval_kernel::rational_compare(left, right, self.bounds, self.storage)
    }

    /// The floor quotient and the remainder of `numerator` by the non-zero
    /// `denominator`.
    pub(crate) fn floor_divide(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<(Integer, Integer), Stop> {
        let member = |member| {
            completed(divide(
                DivisionProfile::Floor,
                member,
                numerator,
                denominator,
                &IntegerDomain::Mathematical,
                self.bounds,
                self.storage,
            ))
        };
        Ok((
            member(DivisionMember::Quotient)?,
            member(DivisionMember::Remainder)?,
        ))
    }

    /// The greatest whole number not above `value`, as a rational.
    pub(crate) fn floor(&self, value: &Rational) -> Result<Rational, Stop> {
        let (whole, _) = self.floor_divide(value.numerator(), value.denominator())?;
        self.rational(&whole)
    }

    /// The least whole number not below `value`, as a rational.
    pub(crate) fn ceiling(&self, value: &Rational) -> Result<Rational, Stop> {
        let (whole, rest) = self.floor_divide(value.numerator(), value.denominator())?;
        if rest.is_zero() {
            self.rational(&whole)
        } else {
            self.rational(&self.integer_add(&whole, &Integer::one())?)
        }
    }
}

/// Whether `value` is zero or negative, which its parts decide without
/// arithmetic.
pub(crate) fn not_positive(value: &Rational) -> bool {
    value.is_zero() || value.numerator().is_negative()
}
