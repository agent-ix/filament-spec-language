// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact integer and rational arithmetic and order for the temporal
//! evaluators, under the value bounds and the builder storage of one execution
//! context.
//!
//! Every operation admits its operands and its actual result against the
//! context's value limits, reserves the bytes of what it builds from the
//! builder owner, and polls cancellation, so no operation here is priced and
//! none loops in proportion to a size it has not checked. A refusal is the
//! kernel's [`Stop`], which the caller reads with [`super::visit::kernel`].
//! Kernel values have no `Clone`, `Ord` or `Display`: a copy is
//! [`Numbers::copy`] and an order is [`Numbers::order`].

use std::cmp::Ordering;

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, OrderedOperands,
    OrderingOperator, Outcome, Rational, RationalArithmetic, SemanticStop, Stop, StorageBudget,
    Undefined,
};

use crate::context::EvalContext;

/// The bounds and the builder storage exact arithmetic runs under.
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
    /// Arithmetic under the bounds and the builder owner of `ctx`.
    pub(crate) fn of(ctx: &'c EvalContext<'_>) -> Self {
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder(),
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

    /// The storage owner the arithmetic reserves from.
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

    /// The rational zero.
    pub(crate) fn zero(&self) -> Result<Rational, Stop> {
        self.rational(&Integer::zero())
    }

    /// The rational one.
    pub(crate) fn one(&self) -> Result<Rational, Stop> {
        self.rational(&Integer::one())
    }

    /// The rational whose value is `count`.
    pub(crate) fn from_count(&self, count: u64) -> Result<Rational, Stop> {
        self.rational(&Integer::from(count))
    }

    /// A copy of `value` under this storage owner.
    pub(crate) fn copy(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// A copy of the integer `value` under this storage owner.
    pub(crate) fn copy_integer(&self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// The canonical decimal spelling of `value`.
    pub(crate) fn decimal(&self, value: &Integer) -> Result<String, Stop> {
        value
            .to_decimal_text(self.bounds, self.storage)
            .map(|text| text.as_str().to_owned())
    }

    /// The integer a canonical decimal spelling names.
    pub(crate) fn parse_integer(&self, spelling: &str) -> Result<Integer, Stop> {
        Integer::parse_canonical(spelling, self.bounds, self.storage)
    }

    /// `value` as an `i128`, or `None` when it does not fit.
    pub(crate) fn to_i128(&self, value: &Integer) -> Result<Option<i128>, Stop> {
        Ok(self.decimal(value)?.parse::<i128>().ok())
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

    /// The order of `left` and `right`.
    pub(crate) fn order(&self, left: &Rational, right: &Rational) -> Result<Ordering, Stop> {
        if self.holds(OrderingOperator::Less, left, right)? {
            Ok(Ordering::Less)
        } else if self.holds(OrderingOperator::Greater, left, right)? {
            Ok(Ordering::Greater)
        } else {
            Ok(Ordering::Equal)
        }
    }

    /// The least of `left` and `right`, the first when they are equal.
    pub(crate) fn least<'v>(
        &self,
        left: &'v Rational,
        right: &'v Rational,
    ) -> Result<&'v Rational, Stop> {
        Ok(if self.order(right, left)?.is_lt() {
            right
        } else {
            left
        })
    }

    /// The order of `left` and `right`, integers.
    pub(crate) fn order_integers(&self, left: &Integer, right: &Integer) -> Result<Ordering, Stop> {
        if completed(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Integers(left, right),
            self.bounds,
            self.storage,
        ))? {
            Ok(Ordering::Less)
        } else if completed(order_numbers(
            OrderingOperator::Greater,
            OrderedOperands::Integers(left, right),
            self.bounds,
            self.storage,
        ))? {
            Ok(Ordering::Greater)
        } else {
            Ok(Ordering::Equal)
        }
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

    /// The greatest whole number not above `value`.
    pub(crate) fn floor(&self, value: &Rational) -> Result<Integer, Stop> {
        Ok(self.floor_divide(value.numerator(), value.denominator())?.0)
    }

    /// The least whole number not below `value`.
    pub(crate) fn ceiling(&self, value: &Rational) -> Result<Integer, Stop> {
        let (whole, rest) = self.floor_divide(value.numerator(), value.denominator())?;
        if rest.is_zero() {
            Ok(whole)
        } else {
            self.integer_add(&whole, &Integer::one())
        }
    }
}

/// The least whole count of ticks not below `numerator / denominator`, when
/// both parts fit a machine word: a lag read from a checked window bound,
/// which is small by construction. A bound that does not fit reads as `None`.
pub(crate) fn lag_ceiling(numerator: &Integer, denominator: &Integer) -> Option<i128> {
    let numerator = u128::from(numerator.to_u64()?);
    let denominator = u128::from(denominator.to_u64()?).max(1);
    i128::try_from(numerator.div_ceil(denominator)).ok()
}

/// Sort `items` stably by `order`, which may stop. A merge sort, so a
/// comparison that stops leaves `items` unsorted rather than inconsistent, and
/// the sort makes `O(n log n)` comparisons.
pub(crate) fn sort_by<T: Copy>(
    items: &mut Vec<T>,
    mut order: impl FnMut(T, T) -> Result<Ordering, Stop>,
) -> Result<(), Stop> {
    let length = items.len();
    let mut source = items.clone();
    let mut target = items.clone();
    let mut width = 1_usize;
    while width < length {
        let mut start = 0_usize;
        while start < length {
            let middle = start.saturating_add(width).min(length);
            let end = start.saturating_add(width.saturating_mul(2)).min(length);
            let (mut left, mut right, mut at) = (start, middle, start);
            while left < middle && right < end {
                if order(source[right], source[left])?.is_lt() {
                    target[at] = source[right];
                    right += 1;
                } else {
                    target[at] = source[left];
                    left += 1;
                }
                at += 1;
            }
            while left < middle {
                target[at] = source[left];
                left += 1;
                at += 1;
            }
            while right < end {
                target[at] = source[right];
                right += 1;
                at += 1;
            }
            start = end;
        }
        std::mem::swap(&mut source, &mut target);
        width = width.saturating_mul(2);
    }
    *items = source;
    Ok(())
}
