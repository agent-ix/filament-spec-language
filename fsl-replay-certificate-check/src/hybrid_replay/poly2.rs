// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bivariate polynomials over the exact rationals and the projection of a
//! set of them (FR-450 "Exact replay": quantifier elimination over the
//! post-jump variables a reset leaves free). A `Poly2` is a polynomial in an
//! inner variable `x` whose coefficients are polynomials in an outer
//! parameter `t`. The projection onto `t` of a set of them is the set of
//! `t`-polynomials whose roots bound every cell over which the real roots of
//! the set, their number and their order, are constant (Collins: every
//! coefficient, and every principal subresultant coefficient of each
//! polynomial with its derivative and of each pair).

use filament_exact::Rational;

use super::poly::{one, Poly};
use super::trace::zero;
use super::{HybridCheck, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// A polynomial in `x` with coefficients in `t`, lowest degree first, with
/// no trailing zero coefficient.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct Poly2(Vec<Poly>);

impl Poly2 {
    pub(crate) fn new(mut coefficients: Vec<Poly>) -> Self {
        while coefficients.last().is_some_and(Poly::is_zero) {
            coefficients.pop();
        }
        Self(coefficients)
    }

    pub(crate) fn zero() -> Self {
        Self(Vec::new())
    }

    /// The polynomial `t`-poly `value`, constant in `x`.
    pub(crate) fn constant(value: Poly) -> Self {
        Self::new(vec![value])
    }

    /// The inner variable `x`.
    pub(crate) fn variable() -> Self {
        Self(vec![Poly::zero(), Poly::constant(one())])
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The degree in `x`; `None` for zero.
    pub(crate) fn degree(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    pub(crate) fn coefficients(&self) -> &[Poly] {
        &self.0
    }

    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut copied = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            copied.push(c.copy(meter)?);
        }
        Ok(Self(copied))
    }

    pub(crate) fn add(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let len = self.0.len().max(other.0.len());
        let mut sum = Vec::with_capacity(len);
        for i in 0..len {
            sum.push(match (self.0.get(i), other.0.get(i)) {
                (Some(a), Some(b)) => a.add(b, meter)?,
                (Some(c), None) | (None, Some(c)) => c.copy(meter)?,
                (None, None) => Poly::zero(),
            });
        }
        Ok(Self::new(sum))
    }

    pub(crate) fn neg(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut negated = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            negated.push(c.neg(meter)?);
        }
        Ok(Self(negated))
    }

    pub(crate) fn sub(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        self.add(&other.neg(meter)?, meter)
    }

    pub(crate) fn mul(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let mut product: Vec<Poly> = (0..self.0.len() + other.0.len() - 1)
            .map(|_| Poly::zero())
            .collect();
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in other.0.iter().enumerate() {
                let term = a.mul(b, meter)?;
                product[i + j] = product[i + j].add(&term, meter)?;
            }
        }
        Ok(Self::new(product))
    }

    /// Every coefficient multiplied by the `t`-polynomial `factor`.
    pub(crate) fn scale(&self, factor: &Poly, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut scaled = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            scaled.push(c.mul(factor, meter)?);
        }
        Ok(Self::new(scaled))
    }

    /// `self` at `x`, a polynomial in `t`.
    pub(crate) fn at_x(&self, x: &Rational, meter: &HybridCheck<'_>) -> Result<Poly> {
        let mut value = Poly::zero();
        for coefficient in self.0.iter().rev() {
            value = value.scale(x, meter)?.add(coefficient, meter)?;
        }
        Ok(value)
    }

    /// `self` at `t`, a polynomial in `x`.
    pub(crate) fn at_t(&self, t: &Rational, meter: &HybridCheck<'_>) -> Result<Poly> {
        let mut values = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            values.push(c.eval(t, meter)?);
        }
        Ok(Poly::new(values))
    }

    /// `self` with `x + shift` for `x`: the polynomial whose roots in `x`
    /// are `self`'s roots moved down by `shift`.
    pub(crate) fn shifted(&self, shift: &Rational, meter: &HybridCheck<'_>) -> Result<Self> {
        let step = Self::new(vec![
            Poly::constant(meter.copy(shift)?),
            Poly::constant(one()),
        ]);
        let mut acc = Self::zero();
        for coefficient in self.0.iter().rev() {
            acc = acc
                .mul(&step, meter)?
                .add(&Self::constant(coefficient.copy(meter)?), meter)?;
        }
        Ok(acc)
    }

    /// The derivative in `x`.
    pub(crate) fn derivative(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut derived = Vec::with_capacity(self.0.len().saturating_sub(1));
        for (degree, c) in self.0.iter().enumerate().skip(1) {
            derived.push(c.scale(&meter.rational_usize(degree)?, meter)?);
        }
        Ok(Self::new(derived))
    }

    /// The derivative in `t`.
    pub(crate) fn derivative_t(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut derived = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            derived.push(c.derivative(meter)?);
        }
        Ok(Self::new(derived))
    }

    /// `self` with the factor in `t` every coefficient shares removed.
    pub(crate) fn primitive_t(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut content = Poly::zero();
        for c in &self.0 {
            content = content.gcd(c, meter)?;
        }
        if content.degree().is_none_or(|degree| degree == 0) {
            return self.copy(meter);
        }
        let mut divided = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            divided.push(c.exact_div(&content, meter)?);
        }
        Ok(Self::new(divided))
    }

    /// `self` with `x` and `t` exchanged.
    fn transposed(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let width = self.parameter_degree() + 1;
        let mut rows = Vec::with_capacity(width);
        for power in 0..width {
            let mut row = Vec::with_capacity(self.0.len());
            for c in &self.0 {
                row.push(match c.coefficients().get(power) {
                    Some(value) => meter.copy(value)?,
                    None => zero(),
                });
            }
            rows.push(Poly::new(row));
        }
        Ok(Self::new(rows))
    }

    /// `self` with the factor in `x` alone that every power of `t` shares
    /// removed: the curves `x = c` that do not move with `t`.
    pub(crate) fn without_vertical_factors(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let across = self.transposed(meter)?;
        let mut common = Poly::zero();
        for c in &across.0 {
            common = common.gcd(c, meter)?;
        }
        if common.degree().is_none_or(|degree| degree == 0) {
            return self.copy(meter);
        }
        let mut divided = Vec::with_capacity(across.0.len());
        for c in &across.0 {
            divided.push(c.exact_div(&common, meter)?);
        }
        Self::new(divided).transposed(meter)
    }

    /// The pseudo-remainder of `self` by a nonzero `divisor` in `x`, with the
    /// factor in `t` its steps share removed.
    fn pseudo_remainder(&self, divisor: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let (Some(degree), Some(lead)) = (divisor.degree(), divisor.0.last()) else {
            return self.copy(meter);
        };
        let mut remainder = self.copy(meter)?;
        while let Some(top) = remainder.degree().filter(|top| *top >= degree) {
            let subtrahend = divisor
                .raised(top - degree, meter)?
                .scale(&remainder.0[top], meter)?;
            remainder = remainder
                .scale(lead, meter)?
                .sub(&subtrahend, meter)?
                .primitive_t(meter)?;
        }
        Ok(remainder)
    }

    /// The greatest common divisor in `x` over the rational functions in `t`,
    /// primitive.
    fn gcd_x(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let (mut a, mut b) = (self.primitive_t(meter)?, other.primitive_t(meter)?);
        while !b.is_zero() {
            let remainder = a.pseudo_remainder(&b, meter)?;
            a = b;
            b = remainder;
        }
        a.primitive_t(meter)
    }

    /// The quotient by a `divisor` that divides `self` exactly in `x` (so, by
    /// Gauss's lemma, with coefficients that are polynomials in `t`).
    fn exact_div_x(&self, divisor: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let (Some(degree), Some(lead)) = (divisor.degree(), divisor.0.last()) else {
            return self.copy(meter);
        };
        let mut remainder = self.copy(meter)?;
        let mut quotient: Vec<Poly> = (0..self.0.len().saturating_sub(degree))
            .map(|_| Poly::zero())
            .collect();
        while let Some(top) = remainder.degree().filter(|top| *top >= degree) {
            let factor = remainder.0[top].exact_div(lead, meter)?;
            let before = remainder.degree();
            remainder = remainder.sub(
                &divisor.raised(top - degree, meter)?.scale(&factor, meter)?,
                meter,
            )?;
            quotient[top - degree] = factor;
            if remainder.degree() >= before {
                // Not an exact quotient: the leading term did not cancel.
                break;
            }
        }
        Ok(Self::new(quotient))
    }

    /// `self` with every repeated factor in `x` taken once: the polynomial
    /// whose real roots in `x` are `self`'s, each simple.
    pub(crate) fn squarefree_x(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        let primitive = self.primitive_t(meter)?;
        let shared = primitive.gcd_x(&primitive.derivative(meter)?, meter)?;
        if shared.degree().is_none_or(|degree| degree == 0) {
            return Ok(primitive);
        }
        primitive.exact_div_x(&shared, meter)?.primitive_t(meter)
    }

    /// `self` times `x^power`.
    fn raised(&self, power: usize, meter: &HybridCheck<'_>) -> Result<Self> {
        let mut shifted = Vec::with_capacity(power + self.0.len());
        shifted.extend((0..power).map(|_| Poly::zero()));
        for c in &self.0 {
            shifted.push(c.copy(meter)?);
        }
        Ok(Self::new(shifted))
    }

    /// The largest degree in `t` of a coefficient.
    fn parameter_degree(&self) -> usize {
        self.0.iter().filter_map(Poly::degree).max().unwrap_or(0)
    }
}

/// A quotient of bivariate polynomials, the denominator nonzero. It is kept
/// unreduced: a value read at a point where an earlier division was by zero
/// is never reached, so the denominator is nonzero wherever the value is
/// read, and its sign is the sign of `numerator * denominator` there.
#[derive(Debug)]
pub(crate) struct RatFunc2 {
    pub(crate) numerator: Poly2,
    pub(crate) denominator: Poly2,
}

impl RatFunc2 {
    pub(crate) fn of(numerator: Poly2) -> Self {
        Self {
            numerator,
            denominator: Poly2::constant(Poly::constant(one())),
        }
    }

    pub(crate) fn constant(value: Rational) -> Self {
        Self::of(Poly2::constant(Poly::constant(value)))
    }

    pub(crate) fn add(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let left = self.numerator.mul(&other.denominator, meter)?;
        let right = other.numerator.mul(&self.denominator, meter)?;
        Ok(Self {
            numerator: left.add(&right, meter)?,
            denominator: self.denominator.mul(&other.denominator, meter)?,
        })
    }

    pub(crate) fn neg(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            numerator: self.numerator.neg(meter)?,
            denominator: self.denominator.copy(meter)?,
        })
    }

    pub(crate) fn sub(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        self.add(&other.neg(meter)?, meter)
    }

    pub(crate) fn mul(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            numerator: self.numerator.mul(&other.numerator, meter)?,
            denominator: self.denominator.mul(&other.denominator, meter)?,
        })
    }

    pub(crate) fn div(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            numerator: self.numerator.mul(&other.denominator, meter)?,
            denominator: self.denominator.mul(&other.numerator, meter)?,
        })
    }

    pub(crate) fn sign_poly(&self, meter: &HybridCheck<'_>) -> Result<Poly2> {
        self.numerator.mul(&self.denominator, meter)
    }
}

/// The determinant of a square rational matrix, by Gaussian elimination.
fn determinant(mut rows: Vec<Vec<Rational>>, meter: &HybridCheck<'_>) -> Result<Rational> {
    let size = rows.len();
    let mut value = one();
    for column in 0..size {
        meter.poll()?;
        let Some(pivot) = (column..size).find(|&r| !rows[r][column].is_zero()) else {
            return Ok(zero());
        };
        if pivot != column {
            rows.swap(pivot, column);
            value = meter.neg(&value)?;
        }
        let (above_rows, below_rows) = rows.split_at_mut(column + 1);
        let pivot_row = &above_rows[column];
        let lead = &pivot_row[column];
        value = meter.mul(&value, lead)?;
        for row in below_rows.iter_mut() {
            let factor = meter.div(&row[column], lead)?;
            if factor.is_zero() {
                continue;
            }
            for (cell, above) in row.iter_mut().zip(pivot_row).skip(column) {
                let product = meter.mul(&factor, above)?;
                *cell = meter.sub(cell, &product)?;
            }
        }
    }
    Ok(value)
}

/// The polynomial of degree below `values.len()` taking `values[i]` at the
/// integer `i`.
fn interpolate(values: &[Rational], meter: &HybridCheck<'_>) -> Result<Poly> {
    let mut total = Poly::zero();
    for (i, value) in values.iter().enumerate() {
        if value.is_zero() {
            continue;
        }
        let mut term = Poly::constant(meter.copy(value)?);
        for j in 0..values.len() {
            if i == j {
                continue;
            }
            let (at_i, at_j) = (meter.rational_usize(i)?, meter.rational_usize(j)?);
            let inverse = meter.div(&one(), &meter.sub(&at_i, &at_j)?)?;
            term = term
                .mul(&Poly::new(vec![meter.neg(&at_j)?, one()]), meter)?
                .scale(&inverse, meter)?;
        }
        total = total.add(&term, meter)?;
    }
    Ok(total)
}

/// One row of a Sylvester matrix: column `c` holds the coefficient of the
/// power `top - c` of `polynomial` moved up by `shift`.
fn sylvester_row(
    polynomial: &Poly,
    size: usize,
    top: usize,
    shift: usize,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Rational>> {
    let mut row = Vec::with_capacity(size);
    for column in 0..size {
        let coefficient = (top - column)
            .checked_sub(shift)
            .and_then(|degree| polynomial.coefficients().get(degree));
        row.push(match coefficient {
            Some(value) => meter.copy(value)?,
            None => zero(),
        });
    }
    Ok(row)
}

/// The principal subresultant coefficient of order `order` of `a` and `b`
/// (order 0 is the resultant) as a polynomial in `t`, by evaluation at
/// enough integers and interpolation. `order` is below both degrees.
fn principal_subresultant(
    a: &Poly2,
    b: &Poly2,
    order: usize,
    meter: &HybridCheck<'_>,
) -> Result<Poly> {
    let (Some(m), Some(n)) = (a.degree(), b.degree()) else {
        return Ok(Poly::zero());
    };
    let size = m + n - 2 * order;
    let bound = (n - order) * a.parameter_degree() + (m - order) * b.parameter_degree();
    let mut values: Vec<Rational> = Vec::with_capacity(bound + 1);
    for point in 0..=bound {
        meter.poll()?;
        let t = meter.rational_usize(point)?;
        let (at_a, at_b) = (a.at_t(&t, meter)?, b.at_t(&t, meter)?);
        let mut rows = Vec::with_capacity(size);
        for (shifts, polynomial) in [(n - order, &at_a), (m - order, &at_b)] {
            for shift in (0..shifts).rev() {
                // Column `c` is the power `m + n - order - 1 - c`.
                rows.push(sylvester_row(
                    polynomial,
                    size,
                    m + n - order - 1,
                    shift,
                    meter,
                )?);
            }
        }
        values.push(determinant(rows, meter)?);
    }
    interpolate(&values, meter)
}

/// The resultant in `t` of the polynomial `f` in `t` and `p`, as a
/// polynomial in `x`: it vanishes at every `x` at which `p(t, x)` and `f`
/// have a common root `t`, so its roots hold the roots in `x` of `p(u, .)`
/// for every root `u` of `f`. The degree in `t` of `p` is taken formally,
/// so the result may differ from the resultant by a nonzero constant.
pub(crate) fn eliminate(f: &Poly, p: &Poly2, meter: &HybridCheck<'_>) -> Result<Poly> {
    let (Some(n), Some(dx)) = (f.degree(), p.degree()) else {
        return Ok(Poly::zero());
    };
    let m = p.parameter_degree();
    if m == 0 {
        return p.at_t(&zero(), meter);
    }
    if n == 0 {
        return Ok(Poly::zero());
    }
    let size = m + n;
    let mut values: Vec<Rational> = Vec::with_capacity(n * dx + 1);
    for point in 0..=n * dx {
        meter.poll()?;
        let at = p.at_x(&meter.rational_usize(point)?, meter)?;
        let mut rows = Vec::with_capacity(size);
        for (shifts, polynomial) in [(m, f), (n, &at)] {
            for shift in (0..shifts).rev() {
                rows.push(sylvester_row(polynomial, size, size - 1, shift, meter)?);
            }
        }
        values.push(determinant(rows, meter)?);
    }
    interpolate(&values, meter)
}

/// The values of `t` at which a root curve of `p` has a horizontal tangent
/// or `p` has a vertical one: the resultant in `x` of `p` and its derivative
/// in `t` (zero when they share a factor). Between two of its roots every
/// simple root of `p` is a monotone function of `t`. `p` is squarefree in
/// `x` and free of vertical factors.
pub(crate) fn stationary(p: &Poly2, meter: &HybridCheck<'_>) -> Result<Poly> {
    let along = p.derivative_t(meter)?;
    match (p.degree(), along.degree()) {
        (Some(m), Some(n)) if m > 0 && n > 0 => principal_subresultant(p, &along, 0, meter),
        (Some(m), Some(0)) => {
            let value = &along.0[0];
            let mut power = Poly::constant(one());
            for _ in 0..m {
                power = power.mul(value, meter)?;
            }
            Ok(power)
        }
        _ => Ok(Poly::zero()),
    }
}

/// The nonconstant polynomials in `t` whose roots bound every cell over
/// which the real roots in `x` of every polynomial of `set`, their number
/// and their order, are constant.
pub(crate) fn projection(set: &[Poly2], meter: &HybridCheck<'_>) -> Result<Vec<Poly>> {
    let mut projected: Vec<Poly> = Vec::new();
    let mut keep = |poly: Poly| {
        if poly.degree().unwrap_or(0) > 0 && !projected.contains(&poly) {
            projected.push(poly);
        }
    };
    for f in set {
        for coefficient in f.coefficients() {
            keep(coefficient.copy(meter)?);
        }
        let derivative = f.derivative(meter)?;
        if let (Some(m), Some(_)) = (f.degree(), derivative.degree()) {
            for order in 0..m.saturating_sub(1) {
                keep(principal_subresultant(f, &derivative, order, meter)?);
            }
        }
    }
    for (i, f) in set.iter().enumerate() {
        for g in &set[i + 1..] {
            if let (Some(m), Some(n)) = (f.degree(), g.degree()) {
                for order in 0..m.min(n) {
                    keep(principal_subresultant(f, g, order, meter)?);
                }
            }
        }
    }
    Ok(projected)
}
