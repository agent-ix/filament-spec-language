// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact scalar operations for the producer's direct checked-term interpreter.
//!
//! These operations inspect the native interval's stored endpoints. They do
//! not evaluate a checked expression or introduce an accounting boundary.

use ix_trace_rs::implements;
use filament_exact::{Integer, Rational, ValueType};
use fsl_replay::{HybridInterval, HybridTri};
use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};

/// A native point interval.
pub(super) fn point(value: Rational) -> HybridInterval {
    HybridInterval {
        lower: Some(value.clone()),
        upper: Some(value),
    }
}

/// The unbounded native interval.
pub(super) fn whole() -> HybridInterval {
    HybridInterval {
        lower: None,
        upper: None,
    }
}

/// Reverse the endpoints and their signs.
pub(super) fn negate(value: &HybridInterval) -> HybridInterval {
    HybridInterval {
        lower: value.upper.as_ref().map(Rational::neg),
        upper: value.lower.as_ref().map(Rational::neg),
    }
}

/// Whether the interval includes zero, with absent endpoints unbounded.
pub(super) fn contains_zero(value: &HybridInterval) -> bool {
    value
        .lower
        .as_ref()
        .is_none_or(|value| value.numerator().is_negative() || value.is_zero())
        && value
            .upper
            .as_ref()
            .is_none_or(|value| !value.numerator().is_negative())
}

/// Whether two finite endpoints describe an empty interval.
pub(super) fn empty(value: &HybridInterval) -> bool {
    matches!((&value.lower, &value.upper), (Some(lower), Some(upper)) if lower > upper)
}

/// The hull of two native intervals.
pub(super) fn hull(a: &HybridInterval, b: &HybridInterval) -> HybridInterval {
    HybridInterval {
        lower: a
            .lower
            .as_ref()
            .zip(b.lower.as_ref())
            .map(|(a, b)| a.min(b).clone()),
        upper: a
            .upper
            .as_ref()
            .zip(b.upper.as_ref())
            .map(|(a, b)| a.max(b).clone()),
    }
}

/// The intersection, retaining an absent endpoint only when both are absent.
pub(super) fn intersect(a: &HybridInterval, b: &HybridInterval) -> Option<HybridInterval> {
    let value = HybridInterval {
        lower: match (&a.lower, &b.lower) {
            (Some(a), Some(b)) => Some(a.max(b).clone()),
            (a, b) => a.clone().or_else(|| b.clone()),
        },
        upper: match (&a.upper, &b.upper) {
            (Some(a), Some(b)) => Some(a.min(b).clone()),
            (a, b) => a.clone().or_else(|| b.clone()),
        },
    };
    (!empty(&value)).then_some(value)
}

/// Divide intervals; a divisor containing zero has the whole line as image.
pub(super) fn divide(numerator: &HybridInterval, denominator: &HybridInterval) -> HybridInterval {
    if contains_zero(denominator) {
        return whole();
    }
    let reciprocal = |end: &Option<Rational>| match end {
        Some(value) => Rational::from_integer(Integer::one()).div(value),
        None => Some(Rational::from_integer(Integer::zero())),
    };
    let (Some(lower), Some(upper)) = (
        reciprocal(&denominator.upper),
        reciprocal(&denominator.lower),
    ) else {
        return whole();
    };
    crate::box_arithmetic::multiply(
        numerator,
        &HybridInterval {
            lower: Some(lower),
            upper: Some(upper),
        },
    )
}

/// Numeric arithmetic over exact endpoint values.
pub(super) fn arithmetic(
    op: ArithmeticOp,
    a: &HybridInterval,
    b: &HybridInterval,
) -> HybridInterval {
    match op {
        ArithmeticOp::Add => crate::box_arithmetic::add(a, b),
        ArithmeticOp::Sub => crate::box_arithmetic::add(a, &negate(b)),
        ArithmeticOp::Mul => crate::box_arithmetic::multiply(a, b),
        ArithmeticOp::Div => divide(a, b),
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
) -> HybridTri {
    let difference = arithmetic(ArithmeticOp::Sub, a, b);
    let negative_delta = delta.neg();
    let below = |end: &Option<Rational>, bound: &Rational, strict| {
        end.as_ref()
            .is_some_and(|end| if strict { end < bound } else { end <= bound })
    };
    let above = |end: &Option<Rational>, bound: &Rational, strict| {
        end.as_ref()
            .is_some_and(|end| if strict { end > bound } else { end >= bound })
    };
    let low = &difference.lower;
    let high = &difference.upper;
    let (yes, no) = match op {
        CompareOp::Lt => (below(high, delta, true), above(low, delta, false)),
        CompareOp::Le => (below(high, delta, false), above(low, delta, true)),
        CompareOp::Gt => (
            above(low, &negative_delta, true),
            below(high, &negative_delta, false),
        ),
        CompareOp::Ge => (
            above(low, &negative_delta, false),
            below(high, &negative_delta, true),
        ),
        CompareOp::Eq => (
            above(low, &negative_delta, false) && below(high, delta, false),
            above(low, delta, true) || below(high, &negative_delta, true),
        ),
        CompareOp::Ne if !delta.is_zero() => return HybridTri::True,
        CompareOp::Ne => {
            let zero = Rational::from_integer(Integer::zero());
            (
                above(low, &zero, true) || below(high, &zero, true),
                low.as_ref().is_some_and(Rational::is_zero)
                    && high.as_ref().is_some_and(Rational::is_zero),
            )
        }
    };
    if yes {
        HybridTri::True
    } else if no {
        HybridTri::False
    } else {
        HybridTri::Unknown
    }
}

/// The real-valued extent of a numeric parameter/result type. Precision is
/// not a hybrid range restriction; non-numeric types return no extent.
#[implements("FSpec-FR-193-AC-12")]
pub(super) fn numeric_bounds(ty: &ValueType) -> Option<HybridInterval> {
    match ty {
        ValueType::Integer | ValueType::Float(_) => Some(whole()),
        ValueType::Int(domain) => Some(HybridInterval {
            lower: Some(Rational::from_integer(domain.lower().clone())),
            upper: Some(Rational::from_integer(domain.upper().clone())),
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
                lower: Rational::new(numerator.lower().clone(), lower_divisor.clone()).ok(),
                upper: Rational::new(numerator.upper().clone(), upper_divisor.clone()).ok(),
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
            Some(HybridInterval {
                lower: Some(
                    Rational::from_integer(domain.lower().clone())
                        .divided_by_power_of_ten(u64::from(lower_scale)),
                ),
                upper: Some(
                    Rational::from_integer(domain.upper().clone())
                        .divided_by_power_of_ten(u64::from(upper_scale)),
                ),
            })
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{DecimalType, RoundingMode};
    use ix_trace_rs::trace;

    use super::*;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero literal denominator")
    }

    #[trace("FSpec-FR-193-AC-16")]
    #[test]
    fn tolerance_preserves_boundary_and_three_valued_comparisons() {
        let near = point(rational(1, 200));
        let zero = point(rational(0, 1));
        assert_eq!(
            compare(CompareOp::Eq, &near, &zero, &rational(1, 100)),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Eq, &near, &zero, &rational(0, 1)),
            HybridTri::False
        );
        assert_eq!(
            compare(CompareOp::Ne, &zero, &zero, &rational(1, 100)),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Lt, &whole(), &zero, &rational(0, 1)),
            HybridTri::Unknown
        );
        assert_eq!(
            compare(CompareOp::Le, &zero, &zero, &rational(0, 1)),
            HybridTri::True
        );
        assert_eq!(
            compare(CompareOp::Gt, &zero, &zero, &rational(0, 1)),
            HybridTri::False
        );
        assert_eq!(
            compare(CompareOp::Ge, &zero, &zero, &rational(0, 1)),
            HybridTri::True
        );
    }

    #[trace("FSpec-FR-652-AC-10")]
    #[test]
    fn reciprocal_and_intersection_keep_infinite_and_zero_endpoints() {
        let positive = HybridInterval {
            lower: Some(rational(2, 1)),
            upper: None,
        };
        assert_eq!(
            divide(&point(rational(1, 1)), &positive),
            HybridInterval {
                lower: Some(rational(0, 1)),
                upper: Some(rational(1, 2)),
            }
        );
        assert_eq!(divide(&positive, &point(rational(0, 1))), whole());
        assert_eq!(
            intersect(
                &positive,
                &HybridInterval {
                    lower: None,
                    upper: Some(rational(1, 1))
                }
            ),
            None
        );
        assert_eq!(
            hull(&positive, &point(rational(-1, 1))),
            HybridInterval {
                lower: Some(rational(-1, 1)),
                upper: None,
            }
        );
    }

    #[trace("FSpec-FR-193-AC-12")]
    #[test]
    fn decimal_call_bounds_use_real_extrema_without_precision_narrowing() {
        let ty = DecimalType::new(
            Integer::from(-9_i64),
            Integer::from(6_i64),
            1,
            3,
            RoundingMode::Exact,
        )
        .expect("decimal type");
        assert_eq!(
            numeric_bounds(&ValueType::Decimal(ty)),
            Some(HybridInterval {
                lower: Some(rational(-9, 10)),
                upper: Some(rational(6, 10)),
            })
        );
        assert_eq!(numeric_bounds(&ValueType::Integer), Some(whole()));
        assert!(numeric_bounds(&ValueType::Boolean).is_none());
    }
}
