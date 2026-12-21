// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-owned univariate coefficient arithmetic for exact candidate times.
//!
//! Coefficients retain the existing reader's lowest-degree-first vector
//! representation. A missing rational root list is an undecided root problem,
//! not a claim that the polynomial has no root.

use filament_exact::{Integer, Rational, RationalArithmetic};

use super::resources::{Resources, Stop};

fn zero(resources: &Resources<'_>) -> Result<Rational, Stop> {
    Ok(resources.numbers().from_integer(&Integer::zero())?)
}

/// Remove trailing zero coefficients without changing a polynomial's value.
pub(super) fn canonical(
    mut coefficients: Vec<Rational>,
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    while coefficients.last().is_some_and(Rational::is_zero) {
        resources.poll()?;
        coefficients.pop();
    }
    Ok(coefficients)
}

/// Sum two coefficient vectors under the original invocation controls.
pub(super) fn add(
    a: &[Rational],
    b: &[Rational],
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    let mut result = Vec::with_capacity(a.len().max(b.len()));
    let numbers = resources.numbers();
    for position in 0..a.len().max(b.len()) {
        resources.poll()?;
        let value = match (a.get(position), b.get(position)) {
            (Some(a), Some(b)) => numbers.rational_arithmetic(RationalArithmetic::Add(a, b))?,
            (Some(value), None) | (None, Some(value)) => numbers.copy_rational(value)?,
            (None, None) => unreachable!("a coordinate is present in the longer vector"),
        };
        result.push(value);
    }
    canonical(result, resources)
}

/// Negate a coefficient vector.
pub(super) fn negate(a: &[Rational], resources: &Resources<'_>) -> Result<Vec<Rational>, Stop> {
    a.iter()
        .map(|value| {
            resources.poll()?;
            Ok(resources
                .numbers()
                .rational_arithmetic(RationalArithmetic::Negate(value))?)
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
    let mut result = (0..a.len() + b.len() - 1)
        .map(|_| zero(resources))
        .collect::<Result<Vec<_>, _>>()?;
    let numbers = resources.numbers();
    for (left, a) in a.iter().enumerate() {
        for (right, b) in b.iter().enumerate() {
            resources.poll()?;
            let position = left + right;
            let product = numbers.rational_arithmetic(RationalArithmetic::Multiply(a, b))?;
            result[position] = numbers
                .rational_arithmetic(RationalArithmetic::Add(&result[position], &product))?;
        }
    }
    canonical(result, resources)
}

/// Integrate from the given constant, preserving exact rational coefficients.
pub(super) fn integrate(
    rate: &[Rational],
    initial: &Rational,
    resources: &Resources<'_>,
) -> Result<Vec<Rational>, Stop> {
    let mut result = Vec::with_capacity(rate.len() + 1);
    result.push(resources.numbers().copy_rational(initial)?);
    for (position, coefficient) in rate.iter().enumerate() {
        resources.poll()?;
        let divisor = resources
            .numbers()
            .from_integer(&Integer::from(position + 1))?;
        result.push(
            resources
                .numbers()
                .rational_arithmetic(RationalArithmetic::Divide(coefficient, &divisor))?,
        );
    }
    canonical(result, resources)
}

fn square_root(value: &Rational, resources: &Resources<'_>) -> Result<Option<Rational>, Stop> {
    if value.numerator().is_negative() {
        return Ok(None);
    }
    let numbers = resources.numbers();
    let Some(numerator) = numbers.integer_square_root(value.numerator())? else {
        return Ok(None);
    };
    let Some(denominator) = numbers.integer_square_root(value.denominator())? else {
        return Ok(None);
    };
    Ok(Some(numbers.ratio(&numerator, &denominator)?))
}

/// Rational roots for degree at most two. The zero polynomial contributes
/// the representative instant zero, matching the caller's candidate schedule.
pub(super) fn rational_roots(
    coefficients: &[Rational],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    resources.poll()?;
    let coefficients = canonical(
        coefficients
            .iter()
            .map(|value| resources.numbers().copy_rational(value))
            .collect::<Result<Vec<_>, _>>()?,
        resources,
    )?;
    Ok(match coefficients.as_slice() {
        [] => Some(vec![zero(resources)?]),
        [_] => Some(Vec::new()),
        [constant, linear] => Some(vec![resources.numbers().rational_arithmetic(
            RationalArithmetic::Divide(
                &resources
                    .numbers()
                    .rational_arithmetic(RationalArithmetic::Negate(constant))?,
                linear,
            ),
        )?]),
        [constant, linear, quadratic] => {
            let numbers = resources.numbers();
            let four = numbers.from_integer(&Integer::from(4_i64))?;
            let two = numbers.from_integer(&Integer::from(2_i64))?;
            let square =
                numbers.rational_arithmetic(RationalArithmetic::Multiply(linear, linear))?;
            let four_a =
                numbers.rational_arithmetic(RationalArithmetic::Multiply(&four, quadratic))?;
            let product =
                numbers.rational_arithmetic(RationalArithmetic::Multiply(&four_a, constant))?;
            let discriminant =
                numbers.rational_arithmetic(RationalArithmetic::Subtract(&square, &product))?;
            if discriminant.numerator().is_negative() {
                Some(Vec::new())
            } else if let Some(root) = square_root(&discriminant, resources)? {
                let divisor =
                    numbers.rational_arithmetic(RationalArithmetic::Multiply(&two, quadratic))?;
                let negative = numbers.rational_arithmetic(RationalArithmetic::Negate(linear))?;
                let plus =
                    numbers.rational_arithmetic(RationalArithmetic::Add(&negative, &root))?;
                let mut roots =
                    vec![numbers.rational_arithmetic(RationalArithmetic::Divide(&plus, &divisor))?];
                if !root.is_zero() {
                    let minus = numbers
                        .rational_arithmetic(RationalArithmetic::Subtract(&negative, &root))?;
                    roots.push(
                        numbers
                            .rational_arithmetic(RationalArithmetic::Divide(&minus, &divisor))?,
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
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    use super::*;

    fn number(value: i64) -> Rational {
        fixture_rational(value, 1)
    }

    #[trace("FR-1019-AC-10")]
    #[test]
    fn coast_guard_crossing_is_three_and_roots_remain_partial() {
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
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
    }
}
