// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real quantifier elimination over one post-jump variable (FR-450 "Exact
//! replay": the instants of a dwell at which a transition with a
//! non-deterministic reset is enabled). At a section `t = u`, `u` a real
//! algebraic number, every polynomial in the free variable `x` has
//! coefficients in `Q(u)`; its real roots in `x` are isolated by the
//! Sturm-Tarski sequence over those coefficients, whose signs are decided
//! exactly by the sign of a polynomial in `t` at `u`. No floating-point step
//! is taken and no field is constructed: a coefficient is a polynomial in
//! `t`, and zero is decided by [`ExactReal::sign_of`].
//!
//! Bounds (FR-450 "Exact replay", FR-203): every step is one visit counted
//! under the replay's own step bound ([`super::HybridCheck::visit`]), and the
//! cancellation and deadline are polled inside every arithmetic operation of
//! a step. A reached bound, a deadline or a cancellation is returned as
//! [`super::HybridReplayRefusal::Stopped`], never a verdict and never a panic.
//!
//! Coefficients in `t` are reduced modulo `u`'s polynomial after every step,
//! which does not change their sign at `u` and keeps their degree below its
//! own, and each polynomial in `x` is scaled by the positive rational that
//! makes its parts integers of gcd 1, which does not change its signs at `u`
//! and keeps the sequences small. Root isolation separates the distinct roots of
//! `p(u, .)` by counting them with a Sturm-Tarski query, not by a squarefree
//! reduction.

use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;

use filament_exact::Rational;
use ix_trace_rs::implements;

use super::eval::{eval_in, Bi, Env, Ev, Probe};
use super::expand::Exp;
use super::poly::{midpoint, one, Poly};
use super::poly2::Poly2;
use super::real::ExactReal;
use super::trace::zero;
use super::{ExactGap, HybridCheck, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// An end of a stretch of the `x` line.
enum Bound<'a> {
    Below,
    At(&'a Rational),
    Above,
}

/// The one real root of `poly(u, .)` in `(low, high)`, neither end a root.
#[derive(Debug)]
pub(crate) struct Root2 {
    poly: Poly2,
    low: Rational,
    high: Rational,
}

impl Root2 {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            poly: self.poly.copy(meter)?,
            low: meter.copy(&self.low)?,
            high: meter.copy(&self.high)?,
        })
    }
}

/// A point of the `x` line at which a polynomial's sign is read.
#[derive(Debug)]
pub(crate) enum Sample {
    Rational(Rational),
    Root(Root2),
}

impl Sample {
    /// The point `x` of the line as a sample: a rational, or the one root of
    /// a rational polynomial in an isolating interval.
    pub(crate) fn of(x: &ExactReal, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(match x {
            ExactReal::Rational(q) => Self::Rational(meter.copy(q)?),
            ExactReal::Root(root) => {
                let mut coefficients = Vec::new();
                meter.growth(&mut coefficients, root.coefficients().len())?;
                for c in root.coefficients() {
                    coefficients.push(Poly::constant(meter.copy(c)?));
                }
                Self::Root(Root2 {
                    poly: Poly2::new(coefficients),
                    low: meter.copy(root.lower())?,
                    high: meter.copy(root.upper())?,
                })
            }
        })
    }
}

/// The line `t = u` over which polynomials in `x` are read.
pub(crate) struct Section<'u, 'm> {
    u: &'u ExactReal,
    /// The polynomial `u` is a root of: coefficients in `t` are reduced
    /// modulo it, which leaves their value at `u` unchanged and keeps their
    /// degree below its own.
    modulus: Option<Poly>,
    meter: &'m HybridCheck<'m>,
}

impl<'u, 'm> Section<'u, 'm> {
    pub(crate) fn new(u: &'u ExactReal, meter: &'m HybridCheck<'m>) -> Result<Self> {
        let modulus = match u {
            ExactReal::Rational(_) => None,
            ExactReal::Root(root) => {
                let mut coefficients = Vec::new();
                meter.growth(&mut coefficients, root.coefficients().len())?;
                for c in root.coefficients() {
                    coefficients.push(meter.copy(c)?);
                }
                Some(Poly::new(coefficients))
            }
        };
        Ok(Self {
            u,
            modulus,
            meter,
        })
    }

    /// The sign of `p` at the point `(u, at)`.
    pub(crate) fn sign_of(&self, p: &Poly2, at: &Sample) -> Result<Ordering> {
        XPoint { section: self, at }.sign(p, self.meter)
    }

    /// One replay step: polls and counts a visit.
    pub(crate) fn visit(&self) -> Result<()> {
        self.meter.visit()
    }

    /// Poll the cancellation and the deadline.
    pub(crate) fn poll(&self) -> Result<()> {
        self.meter.poll()
    }

    /// The meter the section works under.
    pub(crate) fn meter(&self) -> &'m HybridCheck<'m> {
        self.meter
    }

    /// `p` reduced modulo `u`'s polynomial: the same value at `u`.
    fn reduce(&self, p: &Poly) -> Result<Poly> {
        match &self.modulus {
            Some(modulus) if p.degree() >= modulus.degree() => p.rem(modulus, self.meter),
            _ => p.copy(self.meter),
        }
    }

    /// The sign at `u` of the polynomial `p` in `t`; the cancellation is
    /// polled inside each bisection of `u`'s interval.
    fn sign_u(&self, p: &Poly) -> Result<Ordering> {
        let p = self.reduce(p)?;
        self.u.sign_of(&p, self.meter)
    }

    /// `p` with every coefficient reduced modulo `u`'s polynomial, without
    /// the leading coefficients that vanish at `u`, and scaled by the
    /// positive rational that makes its parts integers of gcd 1 (a positive
    /// multiple has the same sign at `u`, and the sequences built from it
    /// stay small).
    fn trimmed(&self, p: &Poly2) -> Result<Poly2> {
        let mut coefficients = Vec::with_capacity(p.coefficients().len());
        for c in p.coefficients() {
            coefficients.push(self.reduce(c)?);
        }
        while let Some(last) = coefficients.last() {
            if self.sign_u(last)? != Ordering::Equal {
                break;
            }
            coefficients.pop();
        }
        // The least positive multiple with integer parts of gcd 1.
        let factor = self
            .meter
            .primitive_factor(coefficients.iter().flat_map(|c| c.coefficients()))?;
        if let Some(factor) = factor {
            if self.meter.compare(&factor, &one())? != Ordering::Equal {
                let mut scaled = Vec::with_capacity(coefficients.len());
                for c in &coefficients {
                    scaled.push(c.scale(&factor, self.meter)?);
                }
                coefficients = scaled;
            }
        }
        Ok(Poly2::new(coefficients))
    }

    fn lead_sign(&self, p: &Poly2) -> Result<Ordering> {
        match p.coefficients().last() {
            Some(c) => self.sign_u(c),
            None => Ok(Ordering::Equal),
        }
    }

    /// The sign of the trimmed `p` at `bound`.
    fn sign_at(&self, p: &Poly2, bound: &Bound) -> Result<Ordering> {
        match bound {
            Bound::At(x) => self.sign_u(&p.at_x(x, self.meter)?),
            Bound::Above => self.lead_sign(p),
            Bound::Below => {
                let lead = self.lead_sign(p)?;
                Ok(if p.degree().unwrap_or(0).is_multiple_of(2) {
                    lead
                } else {
                    lead.reverse()
                })
            }
        }
    }

    /// A positive multiple at `u` of `-(a rem b)`, for a trimmed nonzero `b`.
    fn negated_remainder(&self, a: &Poly2, b: &Poly2) -> Result<Poly2> {
        let (Some(degree), Some(lead)) = (b.degree(), b.coefficients().last()) else {
            unreachable!("a divisor is nonzero")
        };
        let lead_sign = self.sign_u(lead)?;
        let mut remainder = self.trimmed(a)?;
        let mut steps = 0_usize;
        while let Some(top) = remainder.degree().filter(|top| *top >= degree) {
            let factor = remainder.coefficients()[top].copy(self.meter)?;
            let mut shifted = Vec::new();
            self.meter
                .growth(&mut shifted, top - degree + b.coefficients().len())?;
            shifted.resize_with(top - degree, Poly::zero);
            for c in b.coefficients() {
                shifted.push(c.copy(self.meter)?);
            }
            let subtrahend = Poly2::new(shifted).scale(&factor, self.meter)?;
            // The step multiplies the remainder by the divisor's lead and
            // subtracts the divisor scaled by the remainder's lead.
            remainder = self.trimmed(
                &remainder
                    .scale(lead, self.meter)?
                    .sub(&subtrahend, self.meter)?,
            )?;
            steps += 1;
        }
        if lead_sign == Ordering::Less && steps % 2 == 1 {
            Ok(remainder)
        } else {
            remainder.neg(self.meter)
        }
    }

    /// The Sturm-Tarski sequence of `p` and `q`.
    fn sequence(&self, p: &Poly2, q: &Poly2) -> Result<Vec<Poly2>> {
        let p = self.trimmed(p)?;
        let second = self.trimmed(&p.derivative(self.meter)?.mul(q, self.meter)?)?;
        let mut sequence = Vec::new();
        self.meter.growth(&mut sequence, 2)?;
        sequence.push(p);
        if second.is_zero() {
            return Ok(sequence);
        }
        sequence.push(second);
        loop {
            let len = sequence.len();
            let next = self.negated_remainder(&sequence[len - 2], &sequence[len - 1])?;
            if next.is_zero() {
                return Ok(sequence);
            }
            self.meter.growth(&mut sequence, 1)?;
            sequence.push(next);
        }
    }

    fn variations(&self, sequence: &[Poly2], at: &Bound) -> Result<i64> {
        let mut signs: Vec<Ordering> = Vec::new();
        for p in sequence {
            let sign = self.sign_at(p, at)?;
            if sign != Ordering::Equal {
                signs.push(sign);
            }
        }
        Ok(i64::try_from(signs.windows(2).filter(|w| w[0] != w[1]).count()).unwrap_or(i64::MAX))
    }

    /// The sum of the signs of `q` over the distinct real roots of `p(u, .)`
    /// strictly between `from` and `to`, neither a root of `p(u, .)`.
    fn tarski(&self, p: &Poly2, q: &Poly2, from: &Bound, to: &Bound) -> Result<i64> {
        let sequence = self.sequence(p, q)?;
        Ok(self.variations(&sequence, from)? - self.variations(&sequence, to)?)
    }

    fn count(&self, p: &Poly2, from: &Bound, to: &Bound) -> Result<i64> {
        self.tarski(p, &Poly2::constant(Poly::constant(one())), from, to)
    }

    /// A rational strictly between `low` and `high` at which `p(u, .)` does
    /// not vanish.
    fn nonroot_between(&self, p: &Poly2, low: &Rational, high: &Rational) -> Result<Rational> {
        let width = self.meter.sub(high, low)?;
        for denominator in 2_usize.. {
            for numerator in 1..denominator {
                let fraction = self.meter.div(
                    &self.meter.rational_usize(numerator)?,
                    &self.meter.rational_usize(denominator)?,
                )?;
                let candidate = self.meter.add(low, &self.meter.mul(&width, &fraction)?)?;
                if self.sign_u(&p.at_x(&candidate, self.meter)?)? != Ordering::Equal {
                    return Ok(candidate);
                }
            }
        }
        unreachable!("a nonzero polynomial has finitely many roots")
    }

    /// A rational at or above `start`, stepping up, at which `p(u, .)` does
    /// not vanish.
    fn nonroot_from(&self, p: &Poly2, start: Rational, step: &Rational) -> Result<Rational> {
        let mut x = start;
        while self.sign_u(&p.at_x(&x, self.meter)?)? == Ordering::Equal {
            x = self.meter.add(&x, step)?;
        }
        Ok(x)
    }

    /// The distinct real roots in `x` of `p(u, .)`, ascending. A polynomial
    /// that vanishes at `u` for every `x` has none.
    pub(crate) fn roots(&self, p: &Poly2) -> Result<Vec<Root2>> {
        let p = self.trimmed(p)?;
        if p.degree().unwrap_or(0) == 0 {
            return Ok(Vec::new());
        }
        let total = self.count(&p, &Bound::Below, &Bound::Above)?;
        let step = self.meter.div(&one(), &self.meter.rational_i64(7)?)?;
        let two = self.meter.rational_i64(2)?;
        let mut radius = one();
        let (mut low, mut high);
        loop {
            self.visit()?;
            high = self.nonroot_from(&p, self.meter.copy(&radius)?, &step)?;
            low = self.nonroot_from(&p, self.meter.neg(&radius)?, &step)?;
            if self.count(&p, &Bound::At(&low), &Bound::At(&high))? == total {
                break;
            }
            radius = self.meter.mul(&radius, &two)?;
        }
        let mut roots = Vec::new();
        self.isolate(&p, low, high, total, &mut roots)?;
        Ok(roots)
    }

    #[implements("FR-356-AC-5")]
    fn isolate(
        &self,
        p: &Poly2,
        low: Rational,
        high: Rational,
        count: i64,
        out: &mut Vec<Root2>,
    ) -> Result<()> {
        let mut work = vec![(low, high, count)];
        while let Some((low, high, count)) = work.pop() {
            match count {
                0 => {}
                1 => {
                    self.meter.growth(out, 1)?;
                    out.push(Root2 {
                        poly: p.copy(self.meter)?,
                        low,
                        high,
                    });
                }
                _ => {
                    self.visit()?;
                    let middle = self.nonroot_between(p, &low, &high)?;
                    let left = self.count(p, &Bound::At(&low), &Bound::At(&middle))?;
                    self.meter.growth(&mut work, 2)?;
                    work.push((self.meter.copy(&middle)?, high, count - left));
                    work.push((low, middle, left));
                }
            }
        }
        Ok(())
    }

    /// Halve `root`'s isolating interval.
    fn refine(&self, root: &mut Root2) -> Result<()> {
        self.visit()?;
        let middle = self.nonroot_between(&root.poly, &root.low, &root.high)?;
        let left = self.count(
            &root.poly,
            &Bound::At(&root.low),
            &Bound::At(&middle),
        )?;
        if left == 1 {
            root.high = middle;
        } else {
            root.low = middle;
        }
        Ok(())
    }

    /// The sign of `p` at the root `root`.
    fn sign_at_root(&self, p: &Poly2, root: &Root2) -> Result<Ordering> {
        let value = self.tarski(
            &root.poly,
            p,
            &Bound::At(&root.low),
            &Bound::At(&root.high),
        )?;
        Ok(value.cmp(&0))
    }

    /// The order of two roots, refining their intervals as far as it takes.
    fn compare(&self, a: &Root2, b: &Root2) -> Result<Ordering> {
        let (mut a, mut b) = (a.copy(self.meter)?, b.copy(self.meter)?);
        loop {
            self.visit()?;
            if self.meter.compare(&a.high, &b.low)? != Ordering::Greater {
                return Ok(Ordering::Less);
            }
            if self.meter.compare(&b.high, &a.low)? != Ordering::Greater {
                return Ok(Ordering::Greater);
            }
            // A root on the other polynomial is the other's root exactly
            // when its interval ends up inside the other's, and apart from
            // it otherwise; a root off it is not the other's root, so the
            // two intervals end up apart.
            if self.sign_at_root(&b.poly, &a)? == Ordering::Equal {
                if self.meter.compare(&a.low, &b.low)? != Ordering::Less
                    && self.meter.compare(&a.high, &b.high)? != Ordering::Greater
                {
                    return Ok(Ordering::Equal);
                }
                self.refine(&mut a)?;
            } else {
                self.refine(&mut a)?;
                self.refine(&mut b)?;
            }
        }
    }

    /// A rational strictly between the roots `a` and `b`, `a` below `b`.
    fn between(&self, a: &Root2, b: &Root2) -> Result<Rational> {
        let (mut a, mut b) = (a.copy(self.meter)?, b.copy(self.meter)?);
        while self.meter.compare(&a.high, &b.low)? == Ordering::Greater {
            self.refine(&mut a)?;
            self.refine(&mut b)?;
        }
        midpoint(&a.high, &b.low, self.meter)
    }

    /// Rationals that separate the ascending distinct `roots`: one below the
    /// first, one between each two and one above the last.
    pub(crate) fn separators(&self, roots: &[Root2]) -> Result<Vec<Rational>> {
        let (Some(first), Some(last)) = (roots.first(), roots.last()) else {
            return Ok(Vec::new());
        };
        let mut separators = Vec::new();
        self.meter.growth(&mut separators, roots.len() + 1)?;
        separators.push(self.meter.sub(&first.low, &one())?);
        for pair in roots.windows(2) {
            separators.push(self.between(&pair[0], &pair[1])?);
        }
        separators.push(self.meter.add(&last.high, &one())?);
        Ok(separators)
    }

    /// The real number `root` is, given `over`, a rational polynomial one
    /// of whose roots it is (the resultant of `u`'s polynomial and the
    /// polynomial `root` is a root of): `root`'s interval is refined until
    /// it holds one root of `over` and neither end is one.
    pub(crate) fn real_root(&self, root: &Root2, over: &Poly) -> Result<ExactReal> {
        let over = over.square_free(self.meter)?;
        if over.degree().unwrap_or(0) == 0 {
            return Err(ExactGap::IllKindedTerm.into());
        }
        // The Sturm sequence is built once for every interval tried.
        let sequence = over.sturm(self.meter)?;
        let mut root = root.copy(self.meter)?;
        loop {
            self.poll()?;
            let apart = over.sign_at(&root.low, self.meter)? != Ordering::Equal
                && over.sign_at(&root.high, self.meter)? != Ordering::Equal;
            if apart && over.roots_between_by(&sequence, &root.low, &root.high, self.meter)? == 1 {
                let found = over.roots_in(&root.low, &root.high, self.meter)?;
                let one = found
                    .into_iter()
                    .next()
                    .unwrap_or_else(|| unreachable!("one root lies in the interval"));
                return Ok(one);
            }
            self.refine(&mut root)?;
        }
    }

    /// Add `root` to the ascending `roots` unless one is equal to it.
    fn insert(&self, roots: &mut Vec<Root2>, root: Root2) -> Result<bool> {
        let mut position = roots.len();
        for (index, known) in roots.iter().enumerate() {
            match self.compare(&root, known)? {
                Ordering::Equal => return Ok(false),
                Ordering::Less => {
                    position = index;
                    break;
                }
                Ordering::Greater => {}
            }
        }
        self.meter.growth(roots, 1)?;
        roots.insert(position, root);
        Ok(true)
    }

    /// One sample per cell of the `x` line cut at `roots`, and one per root,
    /// ascending.
    fn samples(&self, roots: &[Root2]) -> Result<Vec<Sample>> {
        let (Some(first), Some(last)) = (roots.first(), roots.last()) else {
            return Ok(vec![Sample::Rational(zero())]);
        };
        let mut samples = Vec::new();
        self.meter
            .growth(&mut samples, roots.len().saturating_mul(2).saturating_add(1))?;
        samples.push(Sample::Rational(self.meter.sub(&first.low, &one())?));
        for (index, root) in roots.iter().enumerate() {
            samples.push(Sample::Root(root.copy(self.meter)?));
            samples.push(Sample::Rational(match roots.get(index + 1) {
                Some(next) => self.between(root, next)?,
                None => self.meter.add(&last.high, &one())?,
            }));
        }
        Ok(samples)
    }

    /// Whether some real `x` makes the Boolean `body` true, and every
    /// polynomial in `(t, x)` the evaluation read, once every real root of
    /// those at `u` has been used to cut the line.
    pub(crate) fn has_witness(&self, body: &Exp, env: &Env<'_, Bi>) -> Result<(bool, Vec<Poly2>)> {
        let mut read: Vec<Poly2> = Vec::new();
        let mut roots: Vec<Root2> = Vec::new();
        loop {
            let mut found = false;
            let mut grew = false;
            for sample in self.samples(&roots)? {
                self.visit()?;
                let mut decisions = Vec::new();
                let point = XPoint {
                    section: self,
                    at: &sample,
                };
                let value = eval_in::<Bi, _>(body, env, &point, &mut decisions, self.meter)?;
                found |= matches!(value, Ev::Boolean(true));
                for decision in decisions {
                    if read.contains(&decision) {
                        continue;
                    }
                    for root in self.roots(&decision)? {
                        grew |= self.insert(&mut roots, root)?;
                    }
                    self.meter.growth(&mut read, 1)?;
                    read.push(decision);
                }
            }
            if !grew {
                return Ok((found, read));
            }
        }
    }
}

/// A point `(u, x)` of the plane.
struct XPoint<'a, 'u, 'm> {
    section: &'a Section<'u, 'm>,
    at: &'a Sample,
}

impl Probe<Bi> for XPoint<'_, '_, '_> {
    fn sign(&self, poly: &Poly2, meter: &HybridCheck<'_>) -> Result<Ordering> {
        match self.at {
            Sample::Rational(x) => self.section.sign_u(&poly.at_x(x, meter)?),
            Sample::Root(root) => self.section.sign_at_root(poly, root),
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::deep::{on_stack, TIGHT_STACK};
    use super::super::HybridReplayBounds;
    use super::*;

    /// TC-902: the two roots `0` and `2^-600` of `x (x - 2^-600)` in the
    /// section at `u = 0`, a few hundred bisections apart, are isolated on a
    /// TIGHT_STACK (a recursive bisection overflows it) stack, ascending.
    /// Cost, not method, caps the depth: the exact rational endpoints grow by
    /// a bit per bisection, so the work is quadratic in the depth.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn two_close_roots_of_a_section_are_isolated_on_a_small_stack() {
        on_stack(TIGHT_STACK, || {
            let meter_bounds = HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&meter_bounds);
            let half = meter
                .div(&one(), &meter.rational_i64(2).expect("two"))
                .expect("nonzero");
            let mut tiny = one();
            for _ in 0..600 {
                tiny = meter.mul(&tiny, &half).expect("no stop");
            }
            let p = Poly2::new(vec![
                Poly::zero(),
                Poly::constant(meter.neg(&tiny).expect("no stop")),
                Poly::constant(one()),
            ]);
            let at = ExactReal::Rational(zero());
            let roots = Section::new(&at, &meter).expect("a section").roots(&p).expect("two roots");
            assert_eq!(roots.len(), 2);
        });
    }
}
