// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar operations for the producer's direct checked-term interpreter.
//!
//! These operations inspect the native interval's stored endpoints. They do
//! not evaluate a checked expression or introduce an accounting boundary.

use super::resources::{Resources, Stop};
use filament_exact::{Integer, OrderingOperator, Rational, ValueType};
use fsl_replay::{HybridInterval, HybridTri};
use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};
use ix_trace_rs::implements;

/// A native point interval.
pub(super) fn point(value: Rational, resources: &Resources<'_>) -> Result<HybridInterval, Stop> {
    Ok(HybridInterval {
        lower: Some(resources.numbers().copy(&value)?),
        upper: Some(value),
    })
}

/// The unbounded native interval.
pub(super) fn whole() -> HybridInterval {
    HybridInterval {
        lower: None,
        upper: None,
    }
}

/// Reverse the endpoints and their signs.
pub(super) fn negate(
    value: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    Ok(HybridInterval {
        lower: value
            .upper
            .as_ref()
            .map(|end| numbers.neg(end))
            .transpose()?,
        upper: value
            .lower
            .as_ref()
            .map(|end| numbers.neg(end))
            .transpose()?,
    })
}

/// Whether the interval includes zero, with absent endpoints unbounded.
pub(super) fn contains_zero(
    value: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<bool, Stop> {
    let numbers = resources.numbers();
    let zero = numbers.from_integer(&Integer::zero())?;
    let above_lower = match value.lower.as_ref() {
        Some(lower) => numbers.compare(&zero, lower, OrderingOperator::GreaterOrEqual)?,
        None => true,
    };
    let below_upper = match value.upper.as_ref() {
        Some(upper) => numbers.compare(&zero, upper, OrderingOperator::LessOrEqual)?,
        None => true,
    };
    Ok(above_lower && below_upper)
}

/// Whether two finite endpoints describe an empty interval.
pub(super) fn empty(value: &HybridInterval, resources: &Resources<'_>) -> Result<bool, Stop> {
    match (&value.lower, &value.upper) {
        (Some(lower), Some(upper)) => {
            Ok(resources
                .numbers()
                .compare(lower, upper, OrderingOperator::Greater)?)
        }
        _ => Ok(false),
    }
}

/// The hull of two native intervals.
pub(super) fn hull(
    a: &HybridInterval,
    b: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    Ok(HybridInterval {
        lower: a
            .lower
            .as_ref()
            .zip(b.lower.as_ref())
            .map(|(a, b)| {
                if numbers.compare(a, b, OrderingOperator::LessOrEqual)? {
                    numbers.copy(a)
                } else {
                    numbers.copy(b)
                }
            })
            .transpose()?,
        upper: a
            .upper
            .as_ref()
            .zip(b.upper.as_ref())
            .map(|(a, b)| {
                if numbers.compare(a, b, OrderingOperator::GreaterOrEqual)? {
                    numbers.copy(a)
                } else {
                    numbers.copy(b)
                }
            })
            .transpose()?,
    })
}

/// The intersection, retaining an absent endpoint only when both are absent.
pub(super) fn intersect(
    a: &HybridInterval,
    b: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<Option<HybridInterval>, Stop> {
    let numbers = resources.numbers();
    let value = HybridInterval {
        lower: match (&a.lower, &b.lower) {
            (Some(a), Some(b)) => Some(
                if numbers.compare(a, b, OrderingOperator::GreaterOrEqual)? {
                    numbers.copy(a)?
                } else {
                    numbers.copy(b)?
                },
            ),
            (Some(value), None) | (None, Some(value)) => Some(numbers.copy(value)?),
            (None, None) => None,
        },
        upper: match (&a.upper, &b.upper) {
            (Some(a), Some(b)) => Some(if numbers.compare(a, b, OrderingOperator::LessOrEqual)? {
                numbers.copy(a)?
            } else {
                numbers.copy(b)?
            }),
            (Some(value), None) | (None, Some(value)) => Some(numbers.copy(value)?),
            (None, None) => None,
        },
    };
    Ok((!empty(&value, resources)?).then_some(value))
}

/// Divide intervals; a divisor containing zero has the whole line as image.
pub(super) fn divide(
    numerator: &HybridInterval,
    denominator: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    let numbers = resources.numbers();
    if contains_zero(denominator, resources)? {
        return Ok(whole());
    }
    let reciprocal = |end: &Option<Rational>| match end {
        Some(value) => numbers
            .divide_rational(&numbers.from_integer(&Integer::one())?, value)
            .map(Some),
        None => Ok(Some(numbers.from_integer(&Integer::zero())?)),
    };
    let (Some(lower), Some(upper)) = (
        reciprocal(&denominator.upper)?,
        reciprocal(&denominator.lower)?,
    ) else {
        return Ok(whole());
    };
    crate::box_arithmetic::multiply(
        numerator,
        &HybridInterval {
            lower: Some(lower),
            upper: Some(upper),
        },
        resources,
    )
}

/// Numeric arithmetic over exact endpoint values.
pub(super) fn arithmetic(
    op: ArithmeticOp,
    a: &HybridInterval,
    b: &HybridInterval,
    resources: &Resources<'_>,
) -> Result<HybridInterval, Stop> {
    match op {
        ArithmeticOp::Add => crate::box_arithmetic::add(a, b, resources),
        ArithmeticOp::Sub => crate::box_arithmetic::add(a, &negate(b, resources)?, resources),
        ArithmeticOp::Mul => crate::box_arithmetic::multiply(a, b, resources),
        ArithmeticOp::Div => divide(a, b, resources),
    }
}

/// Negation in the native three-valued domain.
pub(super) fn not(value: HybridTri) -> HybridTri {
    match value {
        HybridTri::True => HybridTri::False,
        HybridTri::False => HybridTri::True,
        HybridTri::Unknown => HybridTri::Unknown,
    }
}

/// Boolean arithmetic; the interpreter owns short-circuit scheduling.
pub(super) fn logic(op: LogicOp, a: HybridTri, b: HybridTri) -> HybridTri {
    let and = |a, b| match (a, b) {
        (HybridTri::False, _) | (_, HybridTri::False) => HybridTri::False,
        (HybridTri::True, HybridTri::True) => HybridTri::True,
        _ => HybridTri::Unknown,
    };
    match op {
        LogicOp::And => and(a, b),
        LogicOp::Or => not(and(not(a), not(b))),
        LogicOp::Implies => not(and(a, not(b))),
    }
}

/// Three-valued interval comparison with the original trace's tolerance.
#[implements("FSpec-FR-193-AC-16")]
pub(super) fn compare(
    op: CompareOp,
    a: &HybridInterval,
    b: &HybridInterval,
    delta: &Rational,
    resources: &Resources<'_>,
) -> Result<HybridTri, Stop> {
    let numbers = resources.numbers();
    let difference = arithmetic(ArithmeticOp::Sub, a, b, resources)?;
    let negative_delta = numbers.neg(delta)?;
    let below = |end: &Option<Rational>, bound: &Rational, strict| -> Result<bool, Stop> {
        end.as_ref()
            .map(|end| {
                numbers.compare(
                    end,
                    bound,
                    if strict {
                        OrderingOperator::Less
                    } else {
                        OrderingOperator::LessOrEqual
                    },
                )
            })
            .transpose()
            .map(|value| value.unwrap_or(false))
            .map_err(Stop::from)
    };
    let above = |end: &Option<Rational>, bound: &Rational, strict| -> Result<bool, Stop> {
        end.as_ref()
            .map(|end| {
                numbers.compare(
                    end,
                    bound,
                    if strict {
                        OrderingOperator::Greater
                    } else {
                        OrderingOperator::GreaterOrEqual
                    },
                )
            })
            .transpose()
            .map(|value| value.unwrap_or(false))
            .map_err(Stop::from)
    };
    let low = &difference.lower;
    let high = &difference.upper;
    let (yes, no) = match op {
        CompareOp::Lt => (below(high, delta, true)?, above(low, delta, false)?),
        CompareOp::Le => (below(high, delta, false)?, above(low, delta, true)?),
        CompareOp::Gt => (
            above(low, &negative_delta, true)?,
            below(high, &negative_delta, false)?,
        ),
        CompareOp::Ge => (
            above(low, &negative_delta, false)?,
            below(high, &negative_delta, true)?,
        ),
        CompareOp::Eq => (
            above(low, &negative_delta, false)? && below(high, delta, false)?,
            above(low, delta, true)? || below(high, &negative_delta, true)?,
        ),
        CompareOp::Ne if !delta.is_zero() => return Ok(HybridTri::True),
        CompareOp::Ne => {
            let zero = numbers.from_integer(&Integer::zero())?;
            (
                above(low, &zero, true)? || below(high, &zero, true)?,
                low.as_ref()
                    .map(|value| -> Result<bool, Stop> {
                        Ok(
                            numbers.compare(value, &zero, OrderingOperator::LessOrEqual)?
                                && numbers.compare(
                                    value,
                                    &zero,
                                    OrderingOperator::GreaterOrEqual,
                                )?,
                        )
                    })
                    .transpose()?
                    .unwrap_or(false)
                    && high
                        .as_ref()
                        .map(|value| -> Result<bool, Stop> {
                            Ok(
                                numbers.compare(value, &zero, OrderingOperator::LessOrEqual)?
                                    && numbers.compare(
                                        value,
                                        &zero,
                                        OrderingOperator::GreaterOrEqual,
                                    )?,
                            )
                        })
                        .transpose()?
                        .unwrap_or(false),
            )
        }
    };
    Ok(if yes {
        HybridTri::True
    } else if no {
        HybridTri::False
    } else {
        HybridTri::Unknown
    })
}

/// The real-valued extent of a numeric parameter/result type. Precision is
/// not a hybrid range restriction; non-numeric types return no extent.
#[implements("FSpec-FR-193-AC-12")]
pub(super) fn numeric_bounds(
    ty: &ValueType,
    resources: &Resources<'_>,
) -> Result<Option<HybridInterval>, Stop> {
    let numbers = resources.numbers();
    Ok(match ty {
        ValueType::Integer | ValueType::Float(_) => Some(whole()),
        ValueType::Int(domain) => Some(HybridInterval {
            lower: Some(numbers.from_integer(domain.lower())?),
            upper: Some(numbers.from_integer(domain.upper())?),
        }),
        ValueType::Rational(domain) => {
            let numerator = domain.numerator();
            let denominator = domain.denominator();
            let lower_divisor = if numerator.lower().is_negative() {
                denominator.lower()
            } else {
                denominator.upper()
            };
            let upper_divisor = if !numerator.upper().is_negative() && !numerator.upper().is_zero()
            {
                denominator.lower()
            } else {
                denominator.upper()
            };
            Some(HybridInterval {
                lower: Some(numbers.ratio(numerator.lower(), lower_divisor)?),
                upper: Some(numbers.ratio(numerator.upper(), upper_divisor)?),
            })
        }
        ValueType::Decimal(domain) => {
            let lower_scale = if domain.lower().is_negative() {
                domain.min_scale()
            } else {
                domain.max_scale()
            };
            let upper_scale = if !domain.upper().is_negative() && !domain.upper().is_zero() {
                domain.min_scale()
            } else {
                domain.max_scale()
            };
            let lower_scale = numbers.power_of_ten(u64::from(lower_scale))?;
            let upper_scale = numbers.power_of_ten(u64::from(upper_scale))?;
            Some(HybridInterval {
                lower: Some(numbers.ratio(domain.lower(), &lower_scale)?),
                upper: Some(numbers.ratio(domain.upper(), &upper_scale)?),
            })
        }
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::Cancel;
    use filament_exact::{DecimalType, RoundingMode};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        fixture_rational(numerator, denominator)
    }

    #[trace("FSpec-FR-193-AC-16")]
    #[test]
    fn tolerance_preserves_boundary_and_three_valued_comparisons() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let near = point(rational(1, 200), &resources).expect("point");
        let zero = point(rational(0, 1), &resources).expect("zero");
        assert_eq!(
            compare(CompareOp::Eq, &near, &zero, &rational(1, 100), &resources)
                .expect("comparison"),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Eq, &near, &zero, &rational(0, 1), &resources).expect("comparison"),
            HybridTri::False
        );
        assert_eq!(
            compare(CompareOp::Ne, &zero, &zero, &rational(1, 100), &resources)
                .expect("comparison"),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Lt, &whole(), &zero, &rational(0, 1), &resources)
                .expect("comparison"),
            HybridTri::Unknown
        );
        assert_eq!(
            compare(CompareOp::Le, &zero, &zero, &rational(0, 1), &resources).expect("comparison"),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Gt, &zero, &zero, &rational(0, 1), &resources).expect("comparison"),
            HybridTri::False
        );
        assert_eq!(
            compare(CompareOp::Ge, &zero, &zero, &rational(0, 1), &resources).expect("comparison"),
            HybridTri::True
        );
    }

    #[trace("FSpec-FR-652-AC-10")]
    #[test]
    fn reciprocal_and_intersection_keep_infinite_and_zero_endpoints() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let positive = HybridInterval {
            lower: Some(rational(2, 1)),
            upper: None,
        };
        assert_eq!(
            divide(
                &point(rational(1, 1), &resources).expect("point"),
                &positive,
                &resources
            )
            .expect("division"),
            HybridInterval {
                lower: Some(rational(0, 1)),
                upper: Some(rational(1, 2)),
            }
        );
        assert_eq!(
            divide(
                &positive,
                &point(rational(0, 1), &resources).expect("zero"),
                &resources
            )
            .expect("division"),
            whole()
        );
        assert_eq!(
            intersect(
                &positive,
                &HybridInterval {
                    lower: None,
                    upper: Some(rational(1, 1))
                },
                &resources
            )
            .expect("intersection"),
            None
        );
        assert_eq!(
            hull(
                &positive,
                &point(rational(-1, 1), &resources).expect("point"),
                &resources
            )
            .expect("hull"),
            HybridInterval {
                lower: Some(rational(-1, 1)),
                upper: None,
            }
        );
    }

    #[trace("FSpec-FR-193-AC-12")]
    #[test]
    fn decimal_call_bounds_use_real_extrema_without_precision_narrowing() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let ty = DecimalType::from_bounds(
            fixture_integer_value(-9),
            fixture_integer_value(6),
            1,
            3,
            RoundingMode::Exact,
            resources.bounds(),
            resources.storage(),
        )
        .expect("bounded decimal type")
        .expect("well formed decimal type");
        assert_eq!(
            numeric_bounds(&ValueType::Decimal(ty), &resources).expect("decimal bounds"),
            Some(HybridInterval {
                lower: Some(rational(-9, 10)),
                upper: Some(rational(6, 10)),
            })
        );
        assert_eq!(
            numeric_bounds(&ValueType::Integer, &resources).expect("integer bounds"),
            Some(whole())
        );
        assert!(numeric_bounds(&ValueType::Boolean, &resources)
            .expect("boolean bounds")
            .is_none());
    }
}
