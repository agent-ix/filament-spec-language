// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical finite mathematical domains of checked exact numeric types.

use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Decimal, DecimalType, Integer, IntegerArithmetic,
    Rational, RationalDomain, Stop, StorageBudget, Value,
};

use crate::value::stop::into_stop;

/// A checked numeric type whose mathematical values can be enumerated exactly.
#[derive(Clone, Copy)]
pub enum ExactDomain<'a> {
    /// Inclusive numerator and reduced positive denominator bounds.
    Rational(&'a RationalDomain),
    /// Inclusive coefficient and scale bounds.
    Decimal(&'a DecimalType),
}

pub(super) enum ExactValue {
    Rational(Rational),
    Decimal(Decimal),
}

impl ExactDomain<'_> {
    /// Count all candidate pairs, including those that are not canonical.
    /// `None` means that the count does not fit in a `u64`.
    ///
    /// # Errors
    /// Returns the caller's stop if checked count arithmetic cannot finish.
    pub fn raw_candidate_count(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<u64>, Stop> {
        let count = |lower, upper| {
            integer(IntegerArithmetic::Subtract(upper, lower), bounds, storage)
                .map(|difference| difference.to_u64().and_then(|width| width.checked_add(1)))
        };
        let (first, second) = match self {
            Self::Rational(domain) => (
                count(domain.numerator().lower(), domain.numerator().upper())?,
                count(domain.denominator().lower(), domain.denominator().upper())?,
            ),
            Self::Decimal(domain) => (
                count(domain.lower(), domain.upper())?,
                Some(u64::from(domain.max_scale() - domain.min_scale()) + 1),
            ),
        };
        Ok(first
            .zip(second)
            .and_then(|(first, second)| first.checked_mul(second)))
    }

    /// Visit each distinct mathematical value in canonical domain order.
    /// Rational values use ascending numerator, then denominator. Decimal
    /// values use ascending scale, then coefficient, with each value retained
    /// at the greater of its normalized scale and the type's minimum scale.
    /// The caller admits the raw candidate count before calling this method.
    /// `false` indicates that the visitor asked to stop before completion.
    ///
    /// # Errors
    /// Returns the original stop from value construction or the visitor.
    pub fn visit_values(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut visit: impl FnMut(Value) -> Result<bool, Stop>,
    ) -> Result<bool, Stop> {
        self.visit_exact(bounds, storage, |value| {
            visit(match value {
                ExactValue::Rational(value) => Value::Rational(value),
                ExactValue::Decimal(value) => Value::Decimal(value),
            })
        })
    }

    pub(super) fn visit_exact(
        self,
        bounds: &Bounds,
        storage: &StorageBudget,
        mut visit: impl FnMut(ExactValue) -> Result<bool, Stop>,
    ) -> Result<bool, Stop> {
        match self {
            Self::Rational(domain) => each_integer(
                domain.numerator().lower(),
                domain.numerator().upper(),
                bounds,
                storage,
                |numerator| {
                    each_integer(
                        domain.denominator().lower(),
                        domain.denominator().upper(),
                        bounds,
                        storage,
                        |denominator| {
                            let rational =
                                Rational::from_parts(numerator, denominator, bounds, storage)?;
                            if rational.numerator() == numerator
                                && rational.denominator() == denominator
                            {
                                return visit(ExactValue::Rational(rational));
                            }
                            Ok(true)
                        },
                    )
                },
            ),
            Self::Decimal(domain) => {
                for scale in domain.min_scale()..=domain.max_scale() {
                    let complete = each_integer(
                        domain.lower(),
                        domain.upper(),
                        bounds,
                        storage,
                        |coefficient| {
                            let decimal = Decimal::from_coefficient(
                                coefficient.checked_copy(bounds, storage)?,
                                scale,
                                bounds,
                                storage,
                            )?;
                            if scale == decimal.normalized().scale().max(domain.min_scale()) {
                                return visit(ExactValue::Decimal(decimal));
                            }
                            Ok(true)
                        },
                    )?;
                    if !complete {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }
}

fn each_integer(
    lower: &Integer,
    upper: &Integer,
    bounds: &Bounds,
    storage: &StorageBudget,
    mut visit: impl FnMut(&Integer) -> Result<bool, Stop>,
) -> Result<bool, Stop> {
    let mut value = lower.checked_copy(bounds, storage)?;
    let one = Integer::one();
    loop {
        bounds.poll()?;
        if !visit(&value)? {
            return Ok(false);
        }
        if &value == upper {
            return Ok(true);
        }
        value = integer(IntegerArithmetic::Add(&value, &one), bounds, storage)?;
    }
}

fn integer(
    operation: IntegerArithmetic<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Integer, Stop> {
    into_stop(evaluate_integer_arithmetic(
        operation, None, bounds, storage,
    ))
}

#[cfg(test)]
mod tests {
    use filament_exact::IntegerInterval;
    use ix_trace_rs::trace;

    use super::*;

    #[trace("FR-315-AC-66")]
    #[test]
    fn exact_value_visitor_preserves_order_and_stops_on_consumer_request() {
        let (bounds, storage) = crate::test_support::context();
        let interval = || {
            IntegerInterval::construct(Integer::one(), Integer::from(2_i64), &bounds, &storage)
                .expect("checked interval")
        };
        let domain = RationalDomain::construct(interval(), interval(), &bounds, &storage)
            .expect("checked rational domain");
        let domain = ExactDomain::Rational(&domain);
        assert_eq!(
            domain
                .raw_candidate_count(&bounds, &storage)
                .expect("count"),
            Some(4)
        );

        let mut seen = 0;
        let complete = domain
            .visit_values(&bounds, &storage, |value| {
                let Value::Rational(value) = value else {
                    panic!("a Rational domain visits only Rational values");
                };
                seen += 1;
                assert_eq!(value.numerator(), &Integer::one());
                assert_eq!(value.denominator(), &Integer::from(seen));
                Ok(seen != 2_i64)
            })
            .expect("local visitor stops without a resource failure");
        assert!(!complete);
        assert_eq!(seen, 2);
    }
}
