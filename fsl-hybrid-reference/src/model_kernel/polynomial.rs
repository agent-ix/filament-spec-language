// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned univariate coefficient arithmetic for exact candidate times.
//!
//! Coefficients retain the existing reader's lowest-degree-first vector
//! representation. A missing rational root list is an undecided root problem,
//! not a claim that the polynomial has no root.

use filament_exact::{Integer, Rational};

use super::resources::{Resources, Stop};

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// Remove trailing zero coefficients without changing a polynomial's value.
pub(super) fn canonical(mut coefficients: Vec<Rational>) -> Vec<Rational> {
    while coefficients.last().is_some_and(Rational::is_zero) {
        coefficients.pop();
    }
    coefficients
}

/// Sum two coefficient vectors under the original invocation controls.
pub(super) fn add(
    a: &[Rational],
    b: &[Rational],
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    let mut result = Vec::with_capacity(a.len().max(b.len()));
    for position in 0..a.len().max(b.len()) {
        resources.poll()?;
        let value = match (a.get(position), b.get(position)) {
            (Some(a), Some(b)) => a.add(b),
            (Some(value), None) | (None, Some(value)) => value.clone(),
            (None, None) => unreachable!("a coordinate is present in the longer vector"),
        };
        result.push(value);
    }
    Ok(canonical(result))
}

/// Negate a coefficient vector.
pub(super) fn negate(a: &[Rational], resources: &Resources<'_>) -> Result<Vec<Rational>, Stop> {
    a.iter()
        .map(|value| {
            resources.poll()?;
            Ok(value.neg())
        })
        .collect()
}

/// Convolve two coefficient vectors exactly.
pub(super) fn multiply(
    a: &[Rational],
    b: &[Rational],
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    if a.is_empty() || b.is_empty() {
        return Ok(Vec::new());
    }
    let mut result = vec![zero(); a.len() + b.len() - 1];
    for (left, a) in a.iter().enumerate() {
        for (right, b) in b.iter().enumerate() {
            resources.poll()?;
            let position = left + right;
            result[position] = result[position].add(&a.mul(b));
        }
    }
    Ok(canonical(result))
}

/// Integrate from the given constant, preserving exact rational coefficients.
pub(super) fn integrate(
    rate: &[Rational],
    initial: &Rational,
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    let mut result = Vec::with_capacity(rate.len() + 1);
    result.push(initial.clone());
    for (position, coefficient) in rate.iter().enumerate() {
        resources.poll()?;
        let divisor = Rational::from_integer(Integer::from(position + 1));
        result.push(
            coefficient
                .div(&divisor)
                .expect("positive integration degree"),
        );
    }
    Ok(canonical(result))
}

fn square_root(value: &Rational) -> Option<Rational> {
    if value.numerator().is_negative() {
        return None;
    }
    let numerator = Integer::from_big(value.numerator().as_big().sqrt());
    let denominator = Integer::from_big(value.denominator().as_big().sqrt());
    (numerator.mul(&numerator) == *value.numerator()
        && denominator.mul(&denominator) == *value.denominator())
    .then(|| Rational::new(numerator, denominator).expect("positive square denominator"))
}

/// Rational roots for degree at most two. The zero polynomial contributes
/// the representative instant zero, matching the caller's candidate schedule.
pub(super) fn rational_roots(
    coefficients: &[Rational],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    resources.poll()?;
    let coefficients = canonical(coefficients.to_vec());
    Ok(match coefficients.as_slice() {
        [] => Some(vec![zero()]),
        [_] => Some(Vec::new()),
        [constant, linear] => Some(vec![constant
            .neg()
            .div(linear)
            .expect("nonzero leading coefficient")]),
        [constant, linear, quadratic] => {
            let four = Rational::from_integer(Integer::from(4_i64));
            let two = Rational::from_integer(Integer::from(2_i64));
            let discriminant = linear.mul(linear).sub(&four.mul(quadratic).mul(constant));
            if discriminant.numerator().is_negative() {
                Some(Vec::new())
            } else if let Some(root) = square_root(&discriminant) {
                let divisor = two.mul(quadratic);
                let mut roots = vec![linear
                    .neg()
                    .add(&root)
                    .div(&divisor)
                    .expect("nonzero quadratic")];
                if !root.is_zero() {
                    roots.push(
                        linear
                            .neg()
                            .sub(&root)
                            .div(&divisor)
                            .expect("nonzero quadratic"),
                    );
                }
                Some(roots)
            } else {
                None
            }
        }
        _ => None,
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::Cancel;
    use fsl_replay::HybridReplayMeter;
    use ix_trace_rs::trace;

    use super::*;

    fn number(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    #[trace("FR-1019-AC-10")]
    #[test]
    fn coast_guard_crossing_is_three_and_roots_remain_partial() {
        let cancel = Cancel::new();
        let mut meter = HybridReplayMeter {
            work_units: 11,
            consumed: 7,
        };
        let resources = Resources {
            meter: &mut meter,
            cancel: &cancel,
            deadline: None,
        };
        let solution = integrate(&[number(-1)], &number(8), &resources).expect("integrate");
        let shifted = add(&solution, &[number(-5)], &resources).expect("subtract guard");
        assert_eq!(
            rational_roots(&shifted, &resources).expect("roots"),
            Some(vec![number(3)])
        );
        assert_eq!(
            rational_roots(&[number(-2), number(0), number(1)], &resources)
                .expect("irrational roots"),
            None
        );
        assert_eq!(
            rational_roots(&[number(1), number(0), number(1)], &resources).expect("no real roots"),
            Some(Vec::new())
        );
        assert_eq!(
            rational_roots(&[], &resources).expect("zero polynomial"),
            Some(vec![number(0)])
        );
        assert_eq!(
            resources.meter.consumed, 7,
            "internal coefficient arithmetic spends no extra expression unit"
        );
    }
}
