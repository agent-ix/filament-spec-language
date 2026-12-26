// SPDX-License-Identifier: AGPL-3.0-or-later
//! Univariate polynomials over the exact rationals, Sturm root counting and
//! exact real root isolation (FR-450 "Exact replay": an atom along a dwell
//! is a univariate rational function of time whose sign on an interval FSL
//! decides with no floating-point step).
//!
//! Every operation that computes with rationals takes the caller's
//! [`ExactOps`] last and returns its error: the caller's bounds, storage
//! owner, cancellation and deadline govern each rational operation, so no
//! operation here runs unbounded.

use std::cmp::Ordering;

use filament_exact::Rational;
use ix_trace_rs::implements;

use super::real::{ExactReal, Root};
use super::trace::zero;

/// The bounded rational arithmetic a replay layer runs polynomial and real
/// algebra under. Every operation polls the caller's cancellation and
/// deadline and admits its operands and result against the caller's limits.
#[doc(hidden)]
pub trait ExactOps {
    /// What a refused operation returns.
    type Error;

    /// Poll the caller's cancellation and deadline.
    ///
    /// # Errors
    ///
    /// The caller's stop for a cancel or a deadline.
    fn poll(&self) -> Result<(), Self::Error>;

    /// `a + b`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error>;

    /// `a - b`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error>;

    /// `a * b`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error>;

    /// `a / b`.
    ///
    /// # Errors
    ///
    /// The caller's stop, and its refusal for a zero divisor.
    fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, Self::Error>;

    /// `-a`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn neg(&self, a: &Rational) -> Result<Rational, Self::Error>;

    /// The rational `n / 1`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn integer(&self, n: i64) -> Result<Rational, Self::Error>;

    /// A copy of `a` under the caller's limits.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn copy(&self, a: &Rational) -> Result<Rational, Self::Error> {
        self.add(a, &zero())
    }

    /// How `a` orders against `b`: the sign of `a - b`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn compare(&self, a: &Rational, b: &Rational) -> Result<Ordering, Self::Error> {
        Ok(sign(&self.sub(a, b)?))
    }

    /// The greatest integer not above `q`, as a rational. The default finds
    /// it by doubling and then halving a step, so it takes a number of
    /// operations linear in the bits of `q`.
    ///
    /// # Errors
    ///
    /// The caller's stop for a limit, a cancel or a deadline.
    fn floor(&self, q: &Rational) -> Result<Rational, Self::Error> {
        if q.is_integer() {
            return self.copy(q);
        }
        if q.numerator().is_negative() {
            // floor(-x) = -ceil(x) = -(floor(x) + 1) for a non-integer x.
            let above = self.floor(&self.neg(q)?)?;
            return self.neg(&self.add(&above, &one())?);
        }
        let two = self.integer(2)?;
        let mut steps = vec![one()];
        loop {
            let next = self.mul(
                steps.last().unwrap_or_else(|| unreachable!("one step")),
                &two,
            )?;
            if self.compare(&next, q)? == Ordering::Greater {
                break;
            }
            steps.push(next);
        }
        let mut whole = zero();
        for step in steps.iter().rev() {
            let reached = self.add(&whole, step)?;
            if self.compare(&reached, q)? != Ordering::Greater {
                whole = reached;
            }
        }
        Ok(whole)
    }
}

/// The result of an operation under `O`.
type Res<T, O> = Result<T, <O as ExactOps>::Error>;

#[doc(hidden)]
pub fn one() -> Rational {
    super::trace::constant(1)
}

/// The midpoint of `a` and `b`.
///
/// # Errors
///
/// The caller's stop from [`ExactOps`].
#[doc(hidden)]
pub fn midpoint<O: ExactOps + ?Sized>(a: &Rational, b: &Rational, ops: &O) -> Res<Rational, O> {
    ops.div(&ops.add(a, b)?, &ops.integer(2)?)
}

/// The sign of `value`.
#[doc(hidden)]
pub fn sign(value: &Rational) -> Ordering {
    if value.is_zero() {
        Ordering::Equal
    } else if value.numerator().is_negative() {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// The rational `n`, for a count or an index.
fn count_rational<O: ExactOps + ?Sized>(n: usize, ops: &O) -> Res<Rational, O> {
    ops.integer(i64::try_from(n).unwrap_or_else(|_| unreachable!("a vector length fits in an i64")))
}

/// A polynomial in one variable with exact rational coefficients, lowest
/// degree first, with no trailing zero coefficient.
#[derive(Debug, Eq, PartialEq)]
#[doc(hidden)]
pub struct Poly(Vec<Rational>);

impl Poly {
    /// The polynomial with these coefficients, lowest degree first.
    #[doc(hidden)]
    pub fn new(mut coefficients: Vec<Rational>) -> Self {
        while coefficients.last().is_some_and(Rational::is_zero) {
            coefficients.pop();
        }
        Self(coefficients)
    }

    #[doc(hidden)]
    pub fn zero() -> Self {
        Self(Vec::new())
    }

    #[doc(hidden)]
    pub fn constant(value: Rational) -> Self {
        Self::new(vec![value])
    }

    /// The coefficients, lowest degree first.
    #[doc(hidden)]
    pub fn coefficients(&self) -> &[Rational] {
        &self.0
    }

    #[doc(hidden)]
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The degree; `None` for the zero polynomial.
    #[doc(hidden)]
    pub fn degree(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    /// The constant value, when the degree is at most 0, copied under `ops`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn as_constant<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Option<Rational>, O> {
        match self.0.as_slice() {
            [] => Ok(Some(zero())),
            [value] => ops.copy(value).map(Some),
            _ => Ok(None),
        }
    }

    /// A copy of this polynomial under `ops`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn copy<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        let mut coefficients = Vec::with_capacity(self.0.len());
        for c in &self.0 {
            coefficients.push(ops.copy(c)?);
        }
        Ok(Self(coefficients))
    }

    #[doc(hidden)]
    pub fn lead(&self) -> Option<&Rational> {
        self.0.last()
    }

    /// A rational above the absolute value of every root (Cauchy's bound).
    pub(crate) fn root_bound<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Rational, O> {
        let Some((_, rest)) = self.0.split_last() else {
            return Ok(one());
        };
        let lead = self
            .0
            .last()
            .unwrap_or_else(|| unreachable!("a nonempty split"));
        let mut bound = zero();
        for c in rest {
            let ratio = ops.div(c, lead)?;
            let ratio = if ratio.numerator().is_negative() {
                ops.neg(&ratio)?
            } else {
                ratio
            };
            if ops.compare(&ratio, &bound)? == Ordering::Greater {
                bound = ratio;
            }
        }
        ops.add(&bound, &one())
    }

    /// Every real root, ascending.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn real_roots<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Vec<ExactReal>, O> {
        let bound = self.root_bound(ops)?;
        self.roots_in(&ops.neg(&bound)?, &bound, ops)
    }

    /// The remainder by a nonzero divisor.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn rem<O: ExactOps + ?Sized>(&self, divisor: &Self, ops: &O) -> Res<Self, O> {
        Ok(self.div_rem(divisor, ops)?.1)
    }

    /// `self + other`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn add<O: ExactOps + ?Sized>(&self, other: &Self, ops: &O) -> Res<Self, O> {
        self.combine(other, ops, |a, b| ops.add(a, b))
    }

    /// `-self`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn neg<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        self.0
            .iter()
            .map(|c| ops.neg(c))
            .collect::<Result<Vec<_>, _>>()
            .map(Self)
    }

    /// `self - other`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn sub<O: ExactOps + ?Sized>(&self, other: &Self, ops: &O) -> Res<Self, O> {
        self.combine(other, ops, |a, b| ops.sub(a, b))
    }

    /// The coefficientwise combination of `self` and `other`, a missing
    /// coefficient being zero.
    fn combine<O: ExactOps + ?Sized>(
        &self,
        other: &Self,
        ops: &O,
        mut with: impl FnMut(&Rational, &Rational) -> Res<Rational, O>,
    ) -> Res<Self, O> {
        let missing = zero();
        let len = self.0.len().max(other.0.len());
        let mut coefficients = Vec::with_capacity(len);
        for i in 0..len {
            ops.poll()?;
            coefficients.push(with(
                self.0.get(i).unwrap_or(&missing),
                other.0.get(i).unwrap_or(&missing),
            )?);
        }
        Ok(Self::new(coefficients))
    }

    /// `factor * self`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn scale<O: ExactOps + ?Sized>(&self, factor: &Rational, ops: &O) -> Res<Self, O> {
        self.0
            .iter()
            .map(|c| ops.mul(c, factor))
            .collect::<Result<Vec<_>, _>>()
            .map(Self::new)
    }

    /// `self * other`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn mul<O: ExactOps + ?Sized>(&self, other: &Self, ops: &O) -> Res<Self, O> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::zero());
        }
        let mut product: Vec<Rational> = (0..self.0.len() + other.0.len() - 1)
            .map(|_| zero())
            .collect();
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in other.0.iter().enumerate() {
                product[i + j] = ops.add(&product[i + j], &ops.mul(a, b)?)?;
            }
        }
        Ok(Self::new(product))
    }

    /// The value at `x`, by Horner's rule.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn eval<O: ExactOps + ?Sized>(&self, x: &Rational, ops: &O) -> Res<Rational, O> {
        let mut value = zero();
        for coefficient in self.0.iter().rev() {
            value = ops.add(&ops.mul(&value, x)?, coefficient)?;
        }
        Ok(value)
    }

    /// The sign at `x`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn sign_at<O: ExactOps + ?Sized>(&self, x: &Rational, ops: &O) -> Res<Ordering, O> {
        Ok(sign(&self.eval(x, ops)?))
    }

    /// `self(inner(t))`.
    pub(crate) fn compose<O: ExactOps + ?Sized>(&self, inner: &Self, ops: &O) -> Res<Self, O> {
        let mut value = Self::zero();
        for coefficient in self.0.iter().rev() {
            value = value.mul(inner, ops)?;
            match value.0.first_mut() {
                Some(constant) => {
                    *constant = ops.add(constant, coefficient)?;
                    value = Self::new(value.0);
                }
                None => value = Self::constant(ops.add(coefficient, &zero())?),
            }
        }
        Ok(value)
    }

    /// `self(t - shift)`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn shifted<O: ExactOps + ?Sized>(&self, shift: &Rational, ops: &O) -> Res<Self, O> {
        self.compose(&Self::new(vec![ops.neg(shift)?, one()]), ops)
    }

    /// The derivative.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn derivative<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        let mut coefficients = Vec::with_capacity(self.0.len().saturating_sub(1));
        for (degree, c) in self.0.iter().enumerate().skip(1) {
            coefficients.push(ops.mul(c, &count_rational(degree, ops)?)?);
        }
        Ok(Self::new(coefficients))
    }

    /// The antiderivative with constant term 0.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn integral<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        let mut coefficients = vec![zero()];
        for (degree, c) in self.0.iter().enumerate() {
            coefficients.push(ops.div(c, &count_rational(degree + 1, ops)?)?);
        }
        Ok(Self::new(coefficients))
    }

    /// Quotient and remainder by a nonzero divisor.
    fn div_rem<O: ExactOps + ?Sized>(&self, divisor: &Self, ops: &O) -> Res<(Self, Self), O> {
        let (Some(lead), Some(degree)) = (divisor.lead(), divisor.degree()) else {
            return Ok((Self::zero(), self.copy(ops)?));
        };
        if self.0.len() <= degree {
            return Ok((Self::zero(), self.copy(ops)?));
        }
        let mut remainder = self.copy(ops)?.0;
        let mut quotient: Vec<Rational> = (0..self.0.len() - degree).map(|_| zero()).collect();
        while remainder.len() > degree {
            let shift = remainder.len() - 1 - degree;
            let factor = ops.div(&remainder[remainder.len() - 1], lead)?;
            for (i, c) in divisor.0.iter().enumerate() {
                remainder[shift + i] = ops.sub(&remainder[shift + i], &ops.mul(&factor, c)?)?;
            }
            quotient[shift] = factor;
            remainder.pop();
            while remainder.last().is_some_and(Rational::is_zero) {
                remainder.pop();
            }
        }
        Ok((Self::new(quotient), Self::new(remainder)))
    }

    fn monic<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        match self.lead() {
            Some(lead) => self
                .0
                .iter()
                .map(|c| ops.div(c, lead))
                .collect::<Result<Vec<_>, _>>()
                .map(Self),
            None => Ok(Self::zero()),
        }
    }

    /// The monic greatest common divisor.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn gcd<O: ExactOps + ?Sized>(&self, other: &Self, ops: &O) -> Res<Self, O> {
        let (mut a, mut b) = (self.copy(ops)?, other.copy(ops)?);
        while !b.is_zero() {
            let (_, remainder) = a.div_rem(&b, ops)?;
            a = b;
            b = remainder;
        }
        a.monic(ops)
    }

    /// The exact quotient by a divisor of `self`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn exact_div<O: ExactOps + ?Sized>(&self, divisor: &Self, ops: &O) -> Res<Self, O> {
        Ok(self.div_rem(divisor, ops)?.0)
    }

    /// The square-free part: the product of the distinct irreducible
    /// factors, monic.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn square_free<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        if self.degree().unwrap_or(0) == 0 {
            return self.monic(ops);
        }
        let common = self.gcd(&self.derivative(ops)?, ops)?;
        self.exact_div(&common, ops)?.monic(ops)
    }

    /// `self` with the factor `t - root` removed, `root` being a root.
    fn without_root<O: ExactOps + ?Sized>(&self, root: &Rational, ops: &O) -> Res<Self, O> {
        self.exact_div(&Self::new(vec![ops.neg(root)?, one()]), ops)
    }

    /// The Sturm sequence of a square-free `self`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn sturm<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Vec<Self>, O> {
        let mut sequence = vec![self.copy(ops)?, self.derivative(ops)?];
        loop {
            let len = sequence.len();
            let (_, remainder) = sequence[len - 2].div_rem(&sequence[len - 1], ops)?;
            if remainder.is_zero() {
                break;
            }
            sequence.push(remainder.neg(ops)?);
        }
        Ok(sequence)
    }

    /// The number of distinct real roots of a square-free `self` in the
    /// open interval `(a, b)`, `a < b`, from its Sturm sequence `sequence`.
    /// A root at `a` is not counted by the variations (its sign is that
    /// just above it); one at `b` is, so it is taken off.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn roots_between_by<O: ExactOps + ?Sized>(
        &self,
        sequence: &[Self],
        a: &Rational,
        b: &Rational,
        ops: &O,
    ) -> Res<usize, O> {
        let counted = Self::sign_changes(sequence, a, ops)?
            .saturating_sub(Self::sign_changes(sequence, b, ops)?);
        if self.eval(b, ops)?.is_zero() {
            Ok(counted.saturating_sub(1))
        } else {
            Ok(counted)
        }
    }

    fn sign_changes<O: ExactOps + ?Sized>(
        sequence: &[Self],
        x: &Rational,
        ops: &O,
    ) -> Res<usize, O> {
        let mut signs = Vec::with_capacity(sequence.len());
        for p in sequence {
            let sign = p.sign_at(x, ops)?;
            if sign != Ordering::Equal {
                signs.push(sign);
            }
        }
        Ok(signs.windows(2).filter(|w| w[0] != w[1]).count())
    }

    /// The number of distinct real roots in the open interval `(a, b)`, for
    /// a square-free `self` and `a < b`.
    pub(super) fn roots_between<O: ExactOps + ?Sized>(
        &self,
        a: &Rational,
        b: &Rational,
        ops: &O,
    ) -> Res<usize, O> {
        if self.degree().unwrap_or(0) == 0 {
            return Ok(0);
        }
        let mut p = self.copy(ops)?;
        if p.eval(a, ops)?.is_zero() {
            p = p.without_root(a, ops)?;
        }
        if p.eval(b, ops)?.is_zero() {
            p = p.without_root(b, ops)?;
        }
        if p.degree().unwrap_or(0) == 0 {
            return Ok(0);
        }
        let sequence = p.sturm(ops)?;
        Ok(Self::sign_changes(&sequence, a, ops)?
            .saturating_sub(Self::sign_changes(&sequence, b, ops)?))
    }

    /// Every distinct real root in the closed interval `[low, high]`,
    /// ascending; none for the zero polynomial, which the caller handles.
    /// The square-free part, the Sturm sequence and every bisection run
    /// under `ops`, so a stop ends the search.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn roots_in<O: ExactOps + ?Sized>(
        &self,
        low: &Rational,
        high: &Rational,
        ops: &O,
    ) -> Res<Vec<ExactReal>, O> {
        if self.is_zero() {
            return Ok(Vec::new());
        }
        let order = ops.compare(low, high)?;
        if order == Ordering::Greater {
            return Ok(Vec::new());
        }
        let square_free = self.square_free(ops)?;
        let mut roots = Vec::new();
        if square_free.eval(low, ops)?.is_zero() {
            roots.push(ExactReal::Rational(ops.copy(low)?));
        }
        if order == Ordering::Less && square_free.degree().unwrap_or(0) > 0 {
            // The Sturm sequence is built once for every interval the
            // search splits.
            let sequence = square_free.sturm(ops)?;
            let mut found = Vec::new();
            square_free.isolate(&sequence, low, high, &mut found, ops)?;
            for root in found {
                roots.push(root.rationalized(ops)?);
            }
            if square_free.eval(high, ops)?.is_zero() {
                roots.push(ExactReal::Rational(ops.copy(high)?));
            }
        }
        Ok(roots)
    }

    /// Push the roots in `(a, b)`, ascending.
    #[implements("FR-356-AC-5")]
    fn isolate<O: ExactOps + ?Sized>(
        &self,
        sequence: &[Self],
        a: &Rational,
        b: &Rational,
        roots: &mut Vec<ExactReal>,
        ops: &O,
    ) -> Res<(), O> {
        /// Bisection from an explicit stack, left half, midpoint, right half.
        enum Task {
            Between(Rational, Rational),
            Midpoint(Rational),
        }
        let mut work = vec![Task::Between(ops.copy(a)?, ops.copy(b)?)];
        while let Some(task) = work.pop() {
            let (a, b) = match task {
                Task::Midpoint(m) => {
                    if self.eval(&m, ops)?.is_zero() {
                        roots.push(ExactReal::Rational(m));
                    }
                    continue;
                }
                Task::Between(a, b) => (a, b),
            };
            match self.roots_between_by(sequence, &a, &b, ops)? {
                0 => {}
                1 => roots.push(self.single_root(&a, &b, ops)?),
                _ => {
                    let m = midpoint(&a, &b, ops)?;
                    work.push(Task::Between(ops.copy(&m)?, b));
                    work.push(Task::Midpoint(ops.copy(&m)?));
                    work.push(Task::Between(a, m));
                }
            }
        }
        Ok(())
    }

    /// The one root in `(a, b)`.
    fn single_root<O: ExactOps + ?Sized>(
        &self,
        a: &Rational,
        b: &Rational,
        ops: &O,
    ) -> Res<ExactReal, O> {
        if self.degree() == Some(1) {
            return Ok(ExactReal::Rational(
                ops.div(&ops.neg(&self.0[0])?, &self.0[1])?,
            ));
        }
        let mut p = self.copy(ops)?;
        if p.eval(a, ops)?.is_zero() {
            p = p.without_root(a, ops)?;
        }
        if p.eval(b, ops)?.is_zero() {
            p = p.without_root(b, ops)?;
        }
        Ok(Root::real(p, ops.copy(a)?, ops.copy(b)?))
    }
}

#[cfg(test)]
pub(super) mod test_ops {
    use filament_exact::{
        Bounds, Cancel, Integer, Rational, RationalArithmetic, Stop, StorageBudget, StorageClass,
        ValueLimits,
    };

    use super::ExactOps;

    /// Bounded rational arithmetic over a generous coefficient cap, with a
    /// cancel handle a test can trip.
    pub(crate) struct TestOps {
        pub(crate) cancel: Cancel,
        bounds: Bounds,
        storage: StorageBudget,
    }

    impl TestOps {
        pub(crate) fn new(integer_bits: u64) -> Self {
            let cancel = Cancel::new();
            let limits = ValueLimits {
                integer_bits,
                decimal_digits: u64::MAX,
                scale_expansion: u64::MAX,
                text_input_bytes: u64::MAX,
                text_scalars: u64::MAX,
                normalized_scalars: u64::MAX,
                unit_edges: u64::MAX,
                value_occurrences: u64::MAX,
            };
            Self {
                bounds: Bounds::new(limits, cancel.clone()),
                cancel,
                storage: StorageBudget::new(StorageClass::Workspace, 1 << 30),
            }
        }

        fn run(&self, operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
            match filament_exact::evaluate_rational_arithmetic(
                operation,
                None,
                &self.bounds,
                &self.storage,
            ) {
                filament_exact::Outcome::Completed(value) => Ok(value),
                filament_exact::Outcome::Stopped(stop) => Err(stop),
            }
        }
    }

    impl ExactOps for TestOps {
        type Error = Stop;

        fn poll(&self) -> Result<(), Stop> {
            self.bounds.poll()
        }
        fn add(&self, a: &Rational, b: &Rational) -> Result<Rational, Stop> {
            self.run(RationalArithmetic::Add(a, b))
        }
        fn sub(&self, a: &Rational, b: &Rational) -> Result<Rational, Stop> {
            self.run(RationalArithmetic::Subtract(a, b))
        }
        fn mul(&self, a: &Rational, b: &Rational) -> Result<Rational, Stop> {
            self.run(RationalArithmetic::Multiply(a, b))
        }
        fn div(&self, a: &Rational, b: &Rational) -> Result<Rational, Stop> {
            self.run(RationalArithmetic::Divide(a, b))
        }
        fn neg(&self, a: &Rational) -> Result<Rational, Stop> {
            self.run(RationalArithmetic::Negate(a))
        }
        fn integer(&self, n: i64) -> Result<Rational, Stop> {
            Rational::from_parts(
                &Integer::from(n),
                &Integer::one(),
                &self.bounds,
                &self.storage,
            )
        }
    }

    /// The rational `n`.
    pub(crate) fn n(value: i64) -> Rational {
        super::super::trace::constant(value)
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::stack::{on_stack, TIGHT_STACK};
    use super::test_ops::{n, TestOps};
    use super::*;

    /// TC-902: the roots `2^-1000` and `2^-999` of `(x - 2^-1000)(x - 2^-999)`, a thousand
    /// halvings from the interval's ends, are isolated on a stack a recursive
    /// bisection overflows (`TIGHT_STACK`), ascending. Cost, not method, caps
    /// the depth: each halving adds a bit to the exact rational
    /// endpoints, so 100,000 halvings would hold numbers of 100,000 bits at
    /// every one of 100,000 steps (quadratic bit work).
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn two_roots_a_thousand_halvings_apart_are_isolated_on_a_small_stack() {
        on_stack(TIGHT_STACK, || {
            let ops = TestOps::new(u64::MAX);
            let half = ops.div(&n(1), &n(2)).expect("a nonzero divisor");
            let mut tiny = n(1);
            for _ in 0..1_000 {
                tiny = ops.mul(&tiny, &half).expect("a product");
            }
            let double = ops.add(&tiny, &tiny).expect("a sum");
            let p = Poly::new(vec![
                ops.mul(&double, &tiny).expect("a product"),
                ops.neg(&ops.add(&tiny, &double).expect("a sum"))
                    .expect("a negation"),
                one(),
            ]);
            let roots = p
                .roots_in(&n(-1), &n(1), &ops)
                .expect("the roots are isolated");
            assert_eq!(roots.len(), 2);
            assert!(matches!(&roots[0], ExactReal::Rational(q) if *q == tiny));
            assert!(matches!(&roots[1], ExactReal::Rational(q) if *q == double));
        });
    }

    /// FR-751: a cancel stops root isolation with the caller's stop and no
    /// roots.
    #[trace("FR-751-AC-3")]
    #[test]
    fn a_cancelled_root_search_ends_with_the_stop() {
        let ops = TestOps::new(u64::MAX);
        ops.cancel.cancel(filament_exact::CancelCause::Requested);
        let p = Poly::new(vec![n(-2), n(0), n(1)]);
        assert!(matches!(
            p.roots_in(&n(-2), &n(2), &ops),
            Err(filament_exact::Stop::Cancelled { .. })
        ));
    }

    /// FR-751: a coefficient over the cap stops the arithmetic; it is never a
    /// root count.
    #[trace("FR-751-AC-3")]
    #[test]
    fn a_coefficient_over_the_cap_stops_the_product() {
        let ops = TestOps::new(8);
        let big = Poly::new(vec![n(100), n(100)]);
        assert!(matches!(
            big.mul(&big, &ops),
            Err(filament_exact::Stop::ValueLimit { .. })
        ));
    }

    /// The default floor is the greatest integer not above its argument,
    /// for either sign.
    #[trace("FR-356-AC-5")]
    #[test]
    fn the_floor_is_the_greatest_integer_not_above() {
        let ops = TestOps::new(u64::MAX);
        let ratio = |p: i64, q: i64| ops.div(&n(p), &n(q)).expect("a quotient");
        for (value, expected) in [
            (ratio(7, 2), 3),
            (ratio(-7, 2), -4),
            (ratio(5, 1), 5),
            (ratio(-5, 1), -5),
            (ratio(1, 3), 0),
            (ratio(-1, 3), -1),
            (ratio(1000, 7), 142),
        ] {
            assert_eq!(ops.floor(&value).expect("a floor"), n(expected));
        }
    }
}
