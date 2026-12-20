// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded exact operations for monitor planning and observation routes.

use filament_exact::{
    evaluate_rational_arithmetic, order_numbers, Bounds, Integer, IntegerArithmetic,
    OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic, Stop, StorageBox,
    StorageBudget,
};
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::ToPrimitive;

pub(crate) struct ExactContext<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a> ExactContext<'a> {
    pub(crate) fn new(bounds: &'a Bounds, storage: &'a StorageBudget) -> Self {
        Self { bounds, storage }
    }

    pub(crate) fn bounds(&self) -> &Bounds {
        &self.bounds
    }
    pub(crate) fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    pub(crate) fn copy(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(&self.bounds, &self.storage)
    }

    pub(crate) fn boxed(&self, value: Rational) -> Result<StorageBox<Rational>, Stop> {
        StorageBox::admitted(value, &self.bounds, &self.storage)
    }

    pub(crate) fn from_integer(&self, value: &Integer) -> Result<Rational, Stop> {
        Rational::from_parts(value, &Integer::one(), &self.bounds, &self.storage)
    }

    pub(crate) fn integer(&self, value: i64) -> Result<Rational, Stop> {
        self.from_integer(&Integer::from(value))
    }

    pub(crate) fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.arithmetic(RationalArithmetic::Add(left, right))
    }

    pub(crate) fn subtract(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.arithmetic(RationalArithmetic::Subtract(left, right))
    }

    pub(crate) fn multiply(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.arithmetic(RationalArithmetic::Multiply(left, right))
    }

    pub(crate) fn floor(&self, value: &Rational) -> Result<Option<i128>, Stop> {
        self.rounded(value, false)
    }

    pub(crate) fn ceil(&self, value: &Rational) -> Result<Option<i128>, Stop> {
        self.rounded(value, true)
    }

    fn rounded(&self, value: &Rational, ceil: bool) -> Result<Option<i128>, Stop> {
        let numerator = value
            .numerator()
            .to_decimal_text(&self.bounds, &self.storage)?;
        let denominator = value
            .denominator()
            .to_decimal_text(&self.bounds, &self.storage)?;
        let Some(numerator) = numerator.as_str().parse::<BigInt>().ok() else {
            return Ok(None);
        };
        let Some(denominator) = denominator.as_str().parse::<BigInt>().ok() else {
            return Ok(None);
        };
        let rounded = if ceil {
            numerator.div_ceil(&denominator)
        } else {
            numerator.div_floor(&denominator)
        };
        Ok(rounded.to_i128())
    }

    pub(crate) fn arithmetic(&self, operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
        match evaluate_rational_arithmetic(operation, None, &self.bounds, &self.storage) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(stop),
        }
    }

    pub(crate) fn compare(
        &self,
        left: &Rational,
        right: &Rational,
        operator: OrderingOperator,
    ) -> Result<bool, Stop> {
        match order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            &self.bounds,
            &self.storage,
        ) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(stop),
        }
    }

    pub(crate) fn equal(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        Ok(!self.compare(left, right, OrderingOperator::Less)?
            && !self.compare(left, right, OrderingOperator::Greater)?)
    }

    pub(crate) fn divide(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        let numerator = filament_exact::evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(left.numerator(), right.denominator()),
            None,
            &self.bounds,
            &self.storage,
        );
        let numerator = match numerator {
            Outcome::Completed(value) => value,
            Outcome::Stopped(stop) => return Err(stop),
        };
        let denominator = filament_exact::evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(left.denominator(), right.numerator()),
            None,
            &self.bounds,
            &self.storage,
        );
        let denominator = match denominator {
            Outcome::Completed(value) => value,
            Outcome::Stopped(stop) => return Err(stop),
        };
        Rational::from_parts(&numerator, &denominator, &self.bounds, &self.storage)
    }
}
