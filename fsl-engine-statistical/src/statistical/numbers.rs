// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact integer and rational arithmetic and order for EN-4, under the value
//! bounds and the builder storage of one run.
//!
//! Every operation admits its operands and its actual result against the
//! run's value limits, reserves the bytes of what it builds from the run's
//! storage owner, and polls cancellation. A refusal is the kernel's [`Stop`]:
//! it ends the run as a stop and is never a verdict or a fault. Kernel values
//! have no `Clone`, `Ord` or `Display`: a copy is [`Numbers::copy`] and an
//! order is [`Numbers::order`].
//!
//! The binomial and normal-quantile bounds work over fixed-point integers
//! whose size is set by the sample count and a fixed precision, not by a
//! value of the model. They run over [`BigInt`] images that [`Numbers::big`]
//! reads and [`Numbers::integer`] publishes, each checked against the run's
//! integer limit at the boundary and polling cancellation in its loops.

use std::cmp::Ordering;

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, order_numbers, Bounds,
    Cancel, DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, LimitKind,
    OrderedOperands, OrderingOperator, Outcome, PhysicalStop, Rational, RationalArithmetic,
    SemanticStop, Stop, StorageBox, StorageBudget, Undefined,
};
use num_bigint::{BigInt, Sign};

/// The value an outcome completed with, or the stop it stopped with.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// The stop of a growing buffer the allocator refused, `bytes` of it.
pub(crate) fn allocation_stop(bytes: usize) -> Stop {
    Stop::Physical(PhysicalStop::Allocation {
        requested_bytes: bytes,
    })
}

/// The bounds and the storage owner exact arithmetic runs under.
#[derive(Clone, Copy, Debug)]
pub struct Numbers<'c> {
    bounds: &'c Bounds,
    storage: &'c StorageBudget,
}

impl<'c> Numbers<'c> {
    /// Arithmetic under `bounds`, reserving from `storage`.
    #[must_use]
    pub const fn under(bounds: &'c Bounds, storage: &'c StorageBudget) -> Self {
        Self { bounds, storage }
    }

    /// The bounds the arithmetic runs under.
    #[must_use]
    pub const fn bounds(&self) -> &'c Bounds {
        self.bounds
    }

    /// The storage owner the arithmetic reserves from.
    #[must_use]
    pub const fn storage(&self) -> &'c StorageBudget {
        self.storage
    }

    /// Run `report` over arithmetic that does not observe the run's
    /// cancellation: the report of a run that has already ended, by a stop or
    /// by completing, is assembled whole, and the cancellation that ended it
    /// is carried in the report, not raised again by the copies it makes.
    /// The value limits and the storage owner are the run's.
    pub fn reporting<R>(&self, report: impl FnOnce(&Numbers<'_>) -> R) -> R {
        let quiet = Bounds::new(*self.bounds.limits(), Cancel::new());
        report(&Numbers::under(&quiet, self.storage))
    }

    /// Poll the run's cancellation and deadline.
    ///
    /// # Errors
    ///
    /// The cancellation stop the handle recorded.
    pub fn poll(&self) -> Result<(), Stop> {
        self.bounds.poll()
    }

    /// The rational `numerator / denominator`, reduced.
    ///
    /// # Errors
    ///
    /// The kernel stop of the construction.
    pub fn ratio(&self, numerator: &Integer, denominator: &Integer) -> Result<Rational, Stop> {
        Rational::from_parts(numerator, denominator, self.bounds, self.storage)
    }

    /// The rational whose value is `whole`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the construction.
    pub fn rational(&self, whole: &Integer) -> Result<Rational, Stop> {
        self.ratio(whole, &Integer::one())
    }

    /// The rational whose value is `value`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the construction.
    pub fn int(&self, value: i64) -> Result<Rational, Stop> {
        self.rational(&Integer::from(value))
    }

    /// The rational whose value is `count`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the construction.
    pub fn count(&self, count: u64) -> Result<Rational, Stop> {
        self.rational(&Integer::from(count))
    }

    /// A copy of `value` under this storage owner.
    ///
    /// # Errors
    ///
    /// The kernel stop of the copy.
    pub fn copy(&self, value: &Rational) -> Result<Rational, Stop> {
        value.checked_copy(self.bounds, self.storage)
    }

    /// A copy of an optional `value`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the copy.
    pub fn copy_option(&self, value: Option<&Rational>) -> Result<Option<Rational>, Stop> {
        value.map(|value| self.copy(value)).transpose()
    }

    /// `value` held as one shared immutable allocation under this storage
    /// owner, so its holders clone it by reference.
    ///
    /// # Errors
    ///
    /// The kernel stop of the admission.
    pub fn boxed(&self, value: Rational) -> Result<StorageBox<Rational>, Stop> {
        StorageBox::admitted(value, self.bounds, self.storage)
    }

    /// A shared copy of `value`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the copy or the admission.
    pub fn copy_boxed(&self, value: &Rational) -> Result<StorageBox<Rational>, Stop> {
        self.boxed(self.copy(value)?)
    }

    /// A copy of `value` under this storage owner.
    ///
    /// # Errors
    ///
    /// The kernel stop of the copy.
    pub fn copy_integer(&self, value: &Integer) -> Result<Integer, Stop> {
        value.checked_copy(self.bounds, self.storage)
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
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn add(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Add(left, right))
    }

    /// `left - right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn sub(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Subtract(left, right))
    }

    /// `left * right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn mul(&self, left: &Rational, right: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Multiply(left, right))
    }

    /// `-operand`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn neg(&self, operand: &Rational) -> Result<Rational, Stop> {
        self.rational_arithmetic(RationalArithmetic::Negate(operand))
    }

    /// `left / right`, or `None` for a zero divisor.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn div(&self, left: &Rational, right: &Rational) -> Result<Option<Rational>, Stop> {
        match self.rational_arithmetic(RationalArithmetic::Divide(left, right)) {
            Ok(value) => Ok(Some(value)),
            Err(Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero))) => Ok(None),
            Err(stop) => Err(stop),
        }
    }

    /// `left + right` over integers.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn integer_add(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Add(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// `left * right` over integers.
    ///
    /// # Errors
    ///
    /// The kernel stop of the operation.
    pub fn integer_multiply(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        completed(evaluate_integer_arithmetic(
            IntegerArithmetic::Multiply(left, right),
            None,
            self.bounds,
            self.storage,
        ))
    }

    /// `2^exponent`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the power.
    pub fn power_of_two(&self, exponent: u64) -> Result<Integer, Stop> {
        Integer::from(2_i64).pow(&Integer::from(exponent), self.bounds, self.storage)
    }

    /// `value / 2^shift`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the power or the product.
    pub fn over_power_of_two(&self, value: &Rational, shift: u64) -> Result<Rational, Stop> {
        let factor = self.ratio(&Integer::one(), &self.power_of_two(shift)?)?;
        self.mul(value, &factor)
    }

    /// The order of `left` and `right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering; no order is decided then.
    pub fn order(&self, left: &Rational, right: &Rational) -> Result<Ordering, Stop> {
        let less = completed(order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Rationals(left, right),
            self.bounds,
            self.storage,
        ))?;
        Ok(if less {
            Ordering::Less
        } else if left == right {
            Ordering::Equal
        } else {
            Ordering::Greater
        })
    }

    /// Whether `left < right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering.
    pub fn lt(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        Ok(self.order(left, right)?.is_lt())
    }

    /// Whether `left <= right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering.
    pub fn le(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        Ok(self.order(left, right)?.is_le())
    }

    /// Whether `left > right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering.
    pub fn gt(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        Ok(self.order(left, right)?.is_gt())
    }

    /// Whether `left >= right`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering.
    pub fn ge(&self, left: &Rational, right: &Rational) -> Result<bool, Stop> {
        Ok(self.order(left, right)?.is_ge())
    }

    /// The lesser of `left` and `right`, a tie taking `left`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the ordering.
    pub fn least<'r>(&self, left: &'r Rational, right: &'r Rational) -> Result<&'r Rational, Stop> {
        Ok(if self.le(left, right)? { left } else { right })
    }

    /// The floor quotient and the remainder of `numerator` by the non-zero
    /// `denominator`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the division.
    pub fn floor_divide(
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

    /// The least whole number not below `value`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the division.
    pub fn ceiling(&self, value: &Rational) -> Result<Integer, Stop> {
        let (whole, rest) = self.floor_divide(value.numerator(), value.denominator())?;
        if rest.is_zero() {
            Ok(whole)
        } else {
            self.integer_add(&whole, &Integer::one())
        }
    }

    /// The integer image of `value`, admitted against the integer limit and
    /// read through its canonical decimal spelling.
    ///
    /// # Errors
    ///
    /// The kernel stop of the rendering.
    pub fn big(&self, value: &Integer) -> Result<BigInt, Stop> {
        let text = value.to_decimal_text(self.bounds, self.storage)?;
        BigInt::parse_bytes(text.as_str().as_bytes(), 10)
            .ok_or(Stop::Semantic(SemanticStop::IntegerSpelling))
    }

    /// The kernel integer of `value`, admitted against the integer limit
    /// before it is built.
    ///
    /// # Errors
    ///
    /// The kernel stop of the admission or of a step of the construction.
    pub fn integer(&self, value: &BigInt) -> Result<Integer, Stop> {
        self.bounds.poll()?;
        self.bounds
            .check(LimitKind::IntegerBits, value.bits().max(1))?;
        let word = Integer::from(1_i128 << 64);
        let mut built = Integer::zero();
        for digit in value.magnitude().to_u64_digits().into_iter().rev() {
            self.bounds.poll()?;
            built = self.integer_multiply(&built, &word)?;
            built = self.integer_add(&built, &Integer::from(digit))?;
        }
        if value.sign() == Sign::Minus {
            built = completed(evaluate_integer_arithmetic(
                IntegerArithmetic::Negate(&built),
                None,
                self.bounds,
                self.storage,
            ))?;
        }
        Ok(built)
    }

    /// The rational `numerator / denominator` of two integer images.
    ///
    /// # Errors
    ///
    /// The kernel stop of either image or of the construction.
    pub fn ratio_of(&self, numerator: &BigInt, denominator: &BigInt) -> Result<Rational, Stop> {
        self.ratio(&self.integer(numerator)?, &self.integer(denominator)?)
    }

    /// The rational whose value is the integer image `whole`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the image or of the construction.
    pub fn rational_of(&self, whole: &BigInt) -> Result<Rational, Stop> {
        self.rational(&self.integer(whole)?)
    }
}

/// Bounds and storage for tests: finite and generous.
#[cfg(test)]
pub(crate) mod fixture {
    use filament_exact::{Cancel, StorageClass, ValueLimits};

    use super::*;

    /// The limits a test run computes under.
    pub(crate) fn limits() -> ValueLimits {
        ValueLimits {
            integer_bits: 1 << 20,
            decimal_digits: 1 << 20,
            scale_expansion: 1 << 20,
            text_input_bytes: 1 << 24,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        }
    }

    /// One test run's bounds and storage owner.
    pub(crate) struct Run {
        bounds: Bounds,
        storage: StorageBudget,
    }

    impl Run {
        /// A run nothing in a test reaches the limits of.
        pub(crate) fn new() -> Self {
            Self::cancelled_by(Cancel::new())
        }

        /// A run over `cancel`.
        pub(crate) fn cancelled_by(cancel: Cancel) -> Self {
            Self {
                bounds: Bounds::new(limits(), cancel),
                storage: StorageBudget::new(StorageClass::Builder, 1 << 32),
            }
        }

        /// The run's arithmetic.
        pub(crate) fn numbers(&self) -> Numbers<'_> {
            Numbers::under(&self.bounds, &self.storage)
        }

        /// The run's bounds.
        pub(crate) fn bounds(&self) -> &Bounds {
            &self.bounds
        }

        /// The run's storage owner.
        pub(crate) fn storage(&self) -> &StorageBudget {
            &self.storage
        }
    }
}
