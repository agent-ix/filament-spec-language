// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact real algebraic numbers: a rational, or the one root of a
//! square-free rational polynomial in an isolating open interval with
//! rational ends. Comparison and sign evaluation refine the interval by
//! bisection and decide equality by a common factor, so no floating-point
//! step is taken (FR-450 "Exact replay"). Every one of them computes under
//! the caller's [`ExactOps`], so a limit, a cancel or a deadline ends it.

use std::cmp::Ordering;
use std::fmt;

use filament_exact::Rational;
use ix_trace_rs::implements;

use super::poly::{midpoint, ExactOps, Poly};
use super::trace::zero;

/// The result of an operation under `O`.
type Res<T, O> = Result<T, <O as ExactOps>::Error>;

/// An exact real number. Equality is structural: the same rational, or the
/// same polynomial and isolating interval. It is a diagnostic of the
/// representation; whether two numbers are the same real is
/// [`ExactReal::compare`].
#[derive(Debug, Eq, PartialEq)]
pub enum ExactReal {
    /// A rational number.
    Rational(Rational),
    /// An irrational algebraic number.
    Root(Root),
}

/// The one root of a square-free polynomial in the open interval
/// `(lower, upper)`, where the polynomial changes sign.
#[derive(Debug, Eq, PartialEq)]
pub struct Root {
    poly: Poly,
    lower: Rational,
    upper: Rational,
}

impl Root {
    /// The real number the one root of `poly` in `(lower, upper)` is.
    /// `poly` is square-free, has exactly one root there and is nonzero at
    /// both ends.
    pub(super) fn real(poly: Poly, lower: Rational, upper: Rational) -> ExactReal {
        ExactReal::Root(Self { poly, lower, upper })
    }

    /// A copy of this root under `ops`.
    fn copy<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        Ok(Self {
            poly: self.poly.copy(ops)?,
            lower: ops.copy(&self.lower)?,
            upper: ops.copy(&self.upper)?,
        })
    }

    /// The polynomial's coefficients, lowest degree first.
    pub fn coefficients(&self) -> &[Rational] {
        self.poly.coefficients()
    }

    /// The isolating interval's lower end, exclusive.
    pub fn lower(&self) -> &Rational {
        &self.lower
    }

    /// The isolating interval's upper end, exclusive.
    pub fn upper(&self) -> &Rational {
        &self.upper
    }

    /// Halve the isolating interval; the root itself when the midpoint is
    /// it.
    fn refine<O: ExactOps + ?Sized>(&mut self, ops: &O) -> Res<Option<Rational>, O> {
        let middle = midpoint(&self.lower, &self.upper, ops)?;
        let at = self.poly.sign_at(&middle, ops)?;
        if at == Ordering::Equal {
            return Ok(Some(middle));
        }
        if self.poly.sign_at(&self.lower, ops)? == at {
            self.lower = middle;
        } else {
            self.upper = middle;
        }
        Ok(None)
    }

    /// Whether `other` shares a root with this one in `(lower, upper)`.
    fn shares_root<O: ExactOps + ?Sized>(
        &self,
        other: &Poly,
        lower: &Rational,
        upper: &Rational,
        ops: &O,
    ) -> Res<bool, O> {
        let common = self.poly.gcd(other, ops)?;
        Ok(common.degree().unwrap_or(0) > 0
            && ops.compare(lower, upper)? == Ordering::Less
            && common.roots_between(lower, upper, ops)? > 0)
    }
}

/// The rational of least denominator strictly between `a` and `b`,
/// `a < b` (the first of a continued fraction that lands between them).
#[implements("FR-356-AC-5")]
fn simplest_between<O: ExactOps + ?Sized>(a: &Rational, b: &Rational, ops: &O) -> Res<Rational, O> {
    /// What the result of the narrowed problem is turned into.
    enum Wrap {
        Negate,
        Whole(Rational),
    }
    let zero = zero();
    let unit = ops.integer(1)?;
    let mut wraps = Vec::new();
    let (mut a, mut b) = (ops.copy(a)?, ops.copy(b)?);
    let mut result = loop {
        if ops.compare(&a, &zero)? == Ordering::Less && ops.compare(&b, &zero)? == Ordering::Greater
        {
            break zero;
        }
        if ops.compare(&b, &zero)? != Ordering::Greater {
            wraps.push(Wrap::Negate);
            (a, b) = (ops.neg(&b)?, ops.neg(&a)?);
            continue;
        }
        let whole = ops.floor(&a)?;
        let next = ops.add(&whole, &unit)?;
        if ops.compare(&next, &b)? == Ordering::Less {
            break next;
        }
        if a == whole {
            let fraction = ops.add(&ops.floor(&ops.div(&unit, &ops.sub(&b, &whole)?)?)?, &unit)?;
            break ops.add(&whole, &ops.div(&unit, &fraction)?)?;
        }
        (a, b) = (
            ops.div(&unit, &ops.sub(&b, &whole)?)?,
            ops.div(&unit, &ops.sub(&a, &whole)?)?,
        );
        wraps.push(Wrap::Whole(whole));
    };
    while let Some(wrap) = wraps.pop() {
        result = match wrap {
            Wrap::Negate => ops.neg(&result)?,
            Wrap::Whole(whole) => ops.add(&whole, &ops.div(&unit, &result)?)?,
        };
    }
    Ok(result)
}

/// How the root orders against the rational `q`.
fn compare_root_rational<O: ExactOps + ?Sized>(
    root: &Root,
    q: &Rational,
    ops: &O,
) -> Res<Ordering, O> {
    if ops.compare(q, &root.lower)? != Ordering::Greater {
        return Ok(Ordering::Greater);
    }
    if ops.compare(q, &root.upper)? != Ordering::Less {
        return Ok(Ordering::Less);
    }
    let at = root.poly.sign_at(q, ops)?;
    Ok(if at == Ordering::Equal {
        Ordering::Equal
    } else if at == root.poly.sign_at(&root.lower, ops)? {
        // The sign has not changed by `q`, so the root lies above it.
        Ordering::Greater
    } else {
        Ordering::Less
    })
}

impl ExactReal {
    /// A copy of this number under `ops`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn copy<O: ExactOps + ?Sized>(&self, ops: &O) -> Res<Self, O> {
        Ok(match self {
            Self::Rational(q) => Self::Rational(ops.copy(q)?),
            Self::Root(root) => Self::Root(root.copy(ops)?),
        })
    }

    /// This number, as a rational when it is one: a root of its polynomial
    /// that is a rational has a denominator dividing the polynomial's leading
    /// coefficient (cleared of denominators, which is the product of the
    /// coefficients' denominators at most), so the isolating interval is
    /// halved until it is narrower than the square of the reciprocal of
    /// that, with the simplest rational in it tried at each power of two of
    /// halvings.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    #[doc(hidden)]
    pub fn rationalized<O: ExactOps + ?Sized>(self, ops: &O) -> Res<Self, O> {
        let Self::Root(mut root) = self else {
            return Ok(self);
        };
        let mut reach = 0_u64;
        for coefficient in root.poly.coefficients() {
            ops.poll()?;
            reach = reach.saturating_add(coefficient.denominator().magnitude_bits());
        }
        let limit = reach.saturating_mul(2).saturating_add(2);
        let mut halvings = 0_u64;
        while halvings <= limit {
            if let Some(exact) = root.refine(ops)? {
                return Ok(Self::Rational(exact));
            }
            halvings += 1;
            if halvings.is_power_of_two() {
                let candidate = simplest_between(&root.lower, &root.upper, ops)?;
                if root.poly.eval(&candidate, ops)?.is_zero() {
                    return Ok(Self::Rational(candidate));
                }
            }
        }
        Ok(Self::Root(root))
    }

    /// The rational value, when `self` is rational.
    pub fn as_rational(&self) -> Option<&Rational> {
        match self {
            Self::Rational(q) => Some(q),
            Self::Root(_) => None,
        }
    }

    /// How `self` orders against `other`, by interval refinement and a
    /// common factor of the two polynomials. Each rational operation runs
    /// under `ops`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    pub fn compare<O: ExactOps + ?Sized>(&self, other: &Self, ops: &O) -> Res<Ordering, O> {
        match (self, other) {
            (Self::Rational(a), Self::Rational(b)) => ops.compare(a, b),
            (Self::Root(a), Self::Rational(b)) => compare_root_rational(a, b, ops),
            (Self::Rational(a), Self::Root(b)) => Ok(compare_root_rational(b, a, ops)?.reverse()),
            (Self::Root(a), Self::Root(b)) => {
                let (mut a, mut b) = (a.copy(ops)?, b.copy(ops)?);
                // The roots' common factor does not change as the intervals
                // shrink, so it is found once.
                let common = a.poly.gcd(&b.poly, ops)?;
                let shared = common.degree().unwrap_or(0) > 0;
                loop {
                    if ops.compare(&a.upper, &b.lower)? != Ordering::Greater {
                        return Ok(Ordering::Less);
                    }
                    if ops.compare(&b.upper, &a.lower)? != Ordering::Greater {
                        return Ok(Ordering::Greater);
                    }
                    let lower = if ops.compare(&a.lower, &b.lower)? == Ordering::Less {
                        &b.lower
                    } else {
                        &a.lower
                    };
                    let upper = if ops.compare(&a.upper, &b.upper)? == Ordering::Greater {
                        &b.upper
                    } else {
                        &a.upper
                    };
                    if shared
                        && ops.compare(lower, upper)? == Ordering::Less
                        && common.roots_between(lower, upper, ops)? > 0
                    {
                        return Ok(Ordering::Equal);
                    }
                    match (a.refine(ops)?, b.refine(ops)?) {
                        (Some(x), Some(y)) => return ops.compare(&x, &y),
                        (Some(x), None) => {
                            return Ok(compare_root_rational(&b, &x, ops)?.reverse());
                        }
                        (None, Some(y)) => return compare_root_rational(&a, &y, ops),
                        (None, None) => {}
                    }
                }
            }
        }
    }
}

/// Internal operations on [`ExactReal`] used by higher replay layers.
#[doc(hidden)]
pub trait ExactRealExt: Sized {
    /// `self + by`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    fn shifted<O: ExactOps + ?Sized>(&self, by: &Rational, ops: &O) -> Result<Self, O::Error>;

    /// The sign of `poly` at `self`. The gcd, the square-free part and every
    /// bisection of the isolating interval run under `ops`, and a stop of
    /// its ends the evaluation.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    fn sign_of<O: ExactOps + ?Sized>(&self, poly: &Poly, ops: &O) -> Result<Ordering, O::Error>;

    /// A rational strictly between `self` and `above`, `self < above`.
    ///
    /// # Errors
    ///
    /// The caller's stop from [`ExactOps`].
    fn between<O: ExactOps + ?Sized>(&self, above: &Self, ops: &O) -> Result<Rational, O::Error>;
}

impl ExactRealExt for ExactReal {
    fn shifted<O: ExactOps + ?Sized>(&self, by: &Rational, ops: &O) -> Result<Self, O::Error> {
        Ok(match self {
            Self::Rational(q) => Self::Rational(ops.add(q, by)?),
            Self::Root(root) => Self::Root(Root {
                poly: root.poly.shifted(by, ops)?,
                lower: ops.add(&root.lower, by)?,
                upper: ops.add(&root.upper, by)?,
            }),
        })
    }

    fn sign_of<O: ExactOps + ?Sized>(&self, poly: &Poly, ops: &O) -> Result<Ordering, O::Error> {
        match self {
            Self::Rational(q) => poly.sign_at(q, ops),
            Self::Root(root) => {
                if poly.is_zero() {
                    return Ok(Ordering::Equal);
                }
                if root.shares_root(poly, &root.lower, &root.upper, ops)? {
                    return Ok(Ordering::Equal);
                }
                let mut root = root.copy(ops)?;
                let square_free = poly.square_free(ops)?;
                if square_free.degree().unwrap_or(0) == 0 {
                    return poly.sign_at(&midpoint(&root.lower, &root.upper, ops)?, ops);
                }
                // The Sturm sequence is built once; each bisection then
                // counts the roots left in the interval.
                let sequence = square_free.sturm(ops)?;
                loop {
                    if square_free.roots_between_by(&sequence, &root.lower, &root.upper, ops)? == 0
                    {
                        return poly.sign_at(&midpoint(&root.lower, &root.upper, ops)?, ops);
                    }
                    if let Some(exact) = root.refine(ops)? {
                        return poly.sign_at(&exact, ops);
                    }
                }
            }
        }
    }

    fn between<O: ExactOps + ?Sized>(&self, above: &Self, ops: &O) -> Result<Rational, O::Error> {
        let mut low = self.copy(ops)?;
        let mut high = above.copy(ops)?;
        loop {
            let low_bound = match &low {
                Self::Rational(q) => ops.copy(q)?,
                Self::Root(root) => ops.copy(&root.upper)?,
            };
            let high_bound = match &high {
                Self::Rational(q) => ops.copy(q)?,
                Self::Root(root) => ops.copy(&root.lower)?,
            };
            if ops.compare(&low_bound, &high_bound)? == Ordering::Less {
                return match (&low, &high) {
                    (Self::Root(_), _) => Ok(low_bound),
                    (_, Self::Root(_)) => Ok(high_bound),
                    (Self::Rational(_), Self::Rational(_)) => {
                        midpoint(&low_bound, &high_bound, ops)
                    }
                };
            }
            for value in [&mut low, &mut high] {
                if let Self::Root(root) = value {
                    if let Some(exact) = root.refine(ops)? {
                        *value = Self::Rational(exact);
                    }
                }
            }
        }
    }
}

impl From<Rational> for ExactReal {
    fn from(value: Rational) -> Self {
        Self::Rational(value)
    }
}

impl fmt::Display for ExactReal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rational(q) => write!(f, "{q:?}"),
            Self::Root(root) => write!(
                f,
                "the root of {:?} in ({:?}, {:?})",
                root.poly.coefficients(),
                root.lower,
                root.upper
            ),
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::poly::test_ops::{n, TestOps};
    use super::super::stack::{on_stack, TIGHT_STACK};
    use super::*;

    /// TC-902: the simplest rational between two ratios of neighbouring
    /// Fibonacci numbers, whose continued fractions agree for 5,000 terms,
    /// is found on a stack a recursive search overflows (`TIGHT_STACK`). Cost,
    /// not method, caps the depth: the Fibonacci numbers grow by a bit per
    /// term, so 100,000 terms would be quadratic bit work.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn the_simplest_rational_between_close_ratios_is_found_on_a_small_stack() {
        on_stack(TIGHT_STACK, || {
            let ops = TestOps::new(u64::MAX);
            let mut fib = vec![n(1), n(1)];
            for i in 2..5_004 {
                let next = ops.add(&fib[i - 1], &fib[i - 2]).expect("a sum");
                fib.push(next);
            }
            let a = ops
                .div(&fib[5_000], &fib[5_001])
                .expect("a nonzero divisor");
            let b = ops
                .div(&fib[5_002], &fib[5_003])
                .expect("a nonzero divisor");
            let (low, high) = if ops.compare(&a, &b).expect("an order") == Ordering::Less {
                (a, b)
            } else {
                (b, a)
            };
            let simplest = simplest_between(&low, &high, &ops).expect("a rational between");
            assert_eq!(
                ops.compare(&low, &simplest).expect("an order"),
                Ordering::Less
            );
            assert_eq!(
                ops.compare(&simplest, &high).expect("an order"),
                Ordering::Less
            );
            // The negated interval has the negated answer.
            let mirrored = simplest_between(
                &ops.neg(&high).expect("a negation"),
                &ops.neg(&low).expect("a negation"),
                &ops,
            )
            .expect("a rational between");
            assert_eq!(mirrored, ops.neg(&simplest).expect("a negation"));
        });
    }

    /// Two roots of one polynomial compare by interval refinement, and a
    /// root equals itself shifted back.
    #[trace("FR-356-AC-5")]
    #[test]
    fn roots_compare_by_refinement() {
        let ops = TestOps::new(u64::MAX);
        let roots = Poly::new(vec![n(-2), n(0), n(1)])
            .roots_in(&n(-2), &n(2), &ops)
            .expect("the roots");
        assert_eq!(roots.len(), 2);
        assert_eq!(
            roots[0].compare(&roots[1], &ops).expect("an order"),
            Ordering::Less
        );
        assert_eq!(
            roots[1].compare(&roots[0], &ops).expect("an order"),
            Ordering::Greater
        );
        assert_eq!(
            roots[1].compare(&roots[1], &ops).expect("an order"),
            Ordering::Equal
        );
        let back = roots[1]
            .shifted(&n(3), &ops)
            .and_then(|up| up.shifted(&n(-3), &ops))
            .expect("shifted");
        assert_eq!(
            back.compare(&roots[1], &ops).expect("an order"),
            Ordering::Equal
        );
        assert_eq!(
            roots[1]
                .compare(&ExactReal::Rational(n(2)), &ops)
                .expect("an order"),
            Ordering::Less
        );
    }
}
