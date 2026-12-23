// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference's exact arithmetic through the kernel's public bounded
//! operations.
//!
//! The reference has no caller-supplied execution context: its entry points
//! take checked graphs and finite values. It runs every operation under one
//! roomy context whose value limits no finite reference input reaches and
//! whose cancellation is never raised. A kernel stop is returned as a
//! [`ReferenceRefusal`], which attaches no truth value to the answer.

use std::cmp::Ordering;
use std::sync::OnceLock;

use filament_exact::{
    evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds, Cancel,
    Integer, IntegerArithmetic, OrderedOperands, OrderingOperator, Outcome, Rational,
    RationalArithmetic, Stop, StorageBudget, StorageClass, Value, ValueLimits,
};

use crate::ReferenceRefusal;

/// A value limit no reference input reaches.
const UNREACHED: u64 = u32::MAX as u64;

/// The live byte bound of the reference's storage.
const STORAGE_BYTES: u64 = 256 * 1024 * 1024;

/// The bounds and storage the reference's exact operations run under.
#[derive(Debug)]
pub(crate) struct Exact {
    bounds: Bounds,
    storage: StorageBudget,
}

/// The reference's one roomy context.
pub(crate) fn exact() -> &'static Exact {
    static EXACT: OnceLock<Exact> = OnceLock::new();
    EXACT.get_or_init(|| Exact {
        bounds: Bounds::new(
            ValueLimits {
                integer_bits: UNREACHED,
                decimal_digits: UNREACHED,
                scale_expansion: UNREACHED,
                text_input_bytes: UNREACHED,
                text_scalars: UNREACHED,
                normalized_scalars: UNREACHED,
                unit_edges: UNREACHED,
                value_occurrences: UNREACHED,
            },
            Cancel::new(),
        ),
        storage: StorageBudget::new(StorageClass::Builder, STORAGE_BYTES),
    })
}

/// The refusal a kernel stop becomes: the reference answers nothing.
fn stopped(stop: Stop) -> ReferenceRefusal {
    ReferenceRefusal {
        construct: format!("kernel stop: {stop:?}"),
    }
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, ReferenceRefusal> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stopped(stop)),
    }
}

impl Exact {
    fn integer(&self, operation: IntegerArithmetic<'_>) -> Result<Integer, ReferenceRefusal> {
        completed(evaluate_integer_arithmetic(
            operation,
            None,
            &self.bounds,
            &self.storage,
        ))
    }

    fn rational(&self, operation: RationalArithmetic<'_>) -> Result<Rational, ReferenceRefusal> {
        completed(evaluate_rational_arithmetic(
            operation,
            None,
            &self.bounds,
            &self.storage,
        ))
    }

    /// `left + right`.
    pub(crate) fn int_add(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, ReferenceRefusal> {
        self.integer(IntegerArithmetic::Add(left, right))
    }

    /// `left - right`.
    pub(crate) fn int_sub(
        &self,
        left: &Integer,
        right: &Integer,
    ) -> Result<Integer, ReferenceRefusal> {
        self.integer(IntegerArithmetic::Subtract(left, right))
    }

    /// The canonical decimal spelling of `value`.
    pub(crate) fn text(&self, value: &Integer) -> Result<String, ReferenceRefusal> {
        value
            .to_decimal_text(&self.bounds, &self.storage)
            .map(|text| text.as_str().to_owned())
            .map_err(stopped)
    }

    /// `value/1`.
    pub(crate) fn of_integer(&self, value: &Integer) -> Result<Rational, ReferenceRefusal> {
        Rational::from_parts(value, &Integer::one(), &self.bounds, &self.storage).map_err(stopped)
    }

    /// The rational `value`.
    pub(crate) fn of_i64(&self, value: i64) -> Result<Rational, ReferenceRefusal> {
        self.of_integer(&Integer::from(value))
    }

    /// `0`.
    pub(crate) fn zero(&self) -> Result<Rational, ReferenceRefusal> {
        self.of_i64(0)
    }

    /// `1`.
    pub(crate) fn one(&self) -> Result<Rational, ReferenceRefusal> {
        self.of_i64(1)
    }

    #[cfg(test)]
    /// The reduced `numerator/denominator`; a zero denominator is the kernel's
    /// stop.
    pub(crate) fn ratio(
        &self,
        numerator: i64,
        denominator: i64,
    ) -> Result<Rational, ReferenceRefusal> {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &self.bounds,
            &self.storage,
        )
        .map_err(stopped)
    }

    /// A copy of `value`.
    pub(crate) fn copy(&self, value: &Rational) -> Result<Rational, ReferenceRefusal> {
        value
            .checked_copy(&self.bounds, &self.storage)
            .map_err(stopped)
    }

    /// A copy of `value`.
    pub(crate) fn copy_value(&self, value: &Value) -> Result<Value, ReferenceRefusal> {
        value
            .checked_copy(&self.bounds, &self.storage)
            .map_err(stopped)
    }

    /// `left + right`.
    pub(crate) fn add(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, ReferenceRefusal> {
        self.rational(RationalArithmetic::Add(left, right))
    }

    /// `left - right`.
    pub(crate) fn sub(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, ReferenceRefusal> {
        self.rational(RationalArithmetic::Subtract(left, right))
    }

    /// `left * right`.
    pub(crate) fn mul(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, ReferenceRefusal> {
        self.rational(RationalArithmetic::Multiply(left, right))
    }

    /// `left / right`; a zero divisor is the kernel's stop.
    pub(crate) fn div(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, ReferenceRefusal> {
        self.rational(RationalArithmetic::Divide(left, right))
    }

    fn holds(
        &self,
        operator: OrderingOperator,
        left: &Rational,
        right: &Rational,
    ) -> Result<bool, ReferenceRefusal> {
        completed(order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            &self.bounds,
            &self.storage,
        ))
    }

    /// `left < right`.
    pub(crate) fn lt(&self, left: &Rational, right: &Rational) -> Result<bool, ReferenceRefusal> {
        self.holds(OrderingOperator::Less, left, right)
    }

    /// `left <= right`.
    pub(crate) fn le(&self, left: &Rational, right: &Rational) -> Result<bool, ReferenceRefusal> {
        self.holds(OrderingOperator::LessOrEqual, left, right)
    }

    /// `left > right`.
    pub(crate) fn gt(&self, left: &Rational, right: &Rational) -> Result<bool, ReferenceRefusal> {
        self.holds(OrderingOperator::Greater, left, right)
    }

    /// `left >= right`.
    pub(crate) fn ge(&self, left: &Rational, right: &Rational) -> Result<bool, ReferenceRefusal> {
        self.holds(OrderingOperator::GreaterOrEqual, left, right)
    }

    /// The order of `left` and `right`.
    pub(crate) fn cmp(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Ordering, ReferenceRefusal> {
        Ok(if self.lt(left, right)? {
            Ordering::Less
        } else if self.gt(left, right)? {
            Ordering::Greater
        } else {
            Ordering::Equal
        })
    }

    #[cfg(any(test, feature = "test-support"))]
    /// `values` in ascending order without repeats.
    pub(crate) fn sorted_unique(
        &self,
        values: Vec<Rational>,
    ) -> Result<Vec<Rational>, ReferenceRefusal> {
        let mut sorted: Vec<Rational> = Vec::with_capacity(values.len());
        for value in values {
            let mut low = 0;
            let mut high = sorted.len();
            let mut present = false;
            while low < high {
                let middle = low + (high - low) / 2;
                match self.cmp(&sorted[middle], &value)? {
                    Ordering::Less => low = middle + 1,
                    Ordering::Greater => high = middle,
                    Ordering::Equal => {
                        present = true;
                        break;
                    }
                }
            }
            if !present {
                sorted.insert(low, value);
            }
        }
        Ok(sorted)
    }
}

/// Copies every rational of `values`.
pub(crate) fn copy_all(values: &[Rational]) -> Result<Vec<Rational>, ReferenceRefusal> {
    values.iter().map(|value| exact().copy(value)).collect()
}

/// Copies every value of `values`.
pub(crate) fn copy_values(values: &[Value]) -> Result<Vec<Value>, ReferenceRefusal> {
    values
        .iter()
        .map(|value| exact().copy_value(value))
        .collect()
}
