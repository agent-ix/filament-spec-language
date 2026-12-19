// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact real algebraic numbers: a rational, or the one root of a
//! square-free rational polynomial in an isolating open interval with
//! rational ends. Comparison and sign evaluation refine the interval by
//! bisection and decide equality by a common factor, so no floating-point
//! step is taken (FR-450 "Exact replay").

use std::cmp::Ordering;
use std::convert::Infallible;
use std::fmt;

use filament_exact::{NonZeroInteger, Rational};
use ix_trace_rs::implements;

use super::poly::{midpoint, Poly};

/// An exact real number.
#[derive(Clone, Debug)]
pub enum ExactReal {
    /// A rational number.
    Rational(Rational),
    /// An irrational algebraic number.
    Root(Root),
}

/// The one root of a square-free polynomial in the open interval
/// `(lower, upper)`, where the polynomial changes sign.
#[derive(Clone, Debug)]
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
    fn refine(&mut self) -> Option<Rational> {
        let middle = midpoint(&self.lower, &self.upper);
        let at = self.poly.sign_at(&middle);
        if at == Ordering::Equal {
            return Some(middle);
        }
        if self.poly.sign_at(&self.lower) == at {
            self.lower = middle;
        } else {
            self.upper = middle;
        }
        None
    }

    /// Whether `poly` has a root in this interval's open span.
    fn shares_root(&self, other: &Poly, lower: &Rational, upper: &Rational) -> bool {
        let common = self.poly.gcd(other);
        common.degree().unwrap_or(0) > 0 && lower < upper && common.roots_between(lower, upper) > 0
    }
}

/// The floor of `q`, as a rational.
fn floor(q: &Rational) -> Rational {
    let Ok(divisor) = NonZeroInteger::try_from(q.denominator()) else {
        unreachable!("a denominator is nonzero")
    };
    Rational::from_integer(q.numerator().div_mod_floor(divisor).0)
}

/// The rational of least denominator strictly between `a` and `b`,
/// `a < b` (the first of a continued fraction that lands between them).
#[implements("FR-356-AC-5")]
fn simplest_between(a: &Rational, b: &Rational) -> Rational {
    /// What the result of the narrowed problem is turned into.
    enum Wrap {
        Negate,
        Whole(Rational),
    }
    let zero = Rational::from_integer(0_i64.into());
    let unit = Rational::from_integer(1_i64.into());
    let inverse = |x: &Rational| unit.div(x).unwrap_or_else(|| unreachable!("above whole"));
    let mut wraps = Vec::new();
    let (mut a, mut b) = (a.clone(), b.clone());
    let mut result = loop {
        if a < zero && b > zero {
            break zero;
        }
        if b <= zero {
            wraps.push(Wrap::Negate);
            (a, b) = (b.neg(), a.neg());
            continue;
        }
        let whole = floor(&a);
        let next = whole.add(&unit);
        if next < b {
            break next;
        }
        if a == whole {
            let fraction = floor(&inverse(&b.sub(&whole))).add(&unit);
            break whole.add(&inverse(&fraction));
        }
        (a, b) = (inverse(&b.sub(&whole)), inverse(&a.sub(&whole)));
        wraps.push(Wrap::Whole(whole));
    };
    while let Some(wrap) = wraps.pop() {
        result = match wrap {
            Wrap::Negate => result.neg(),
            Wrap::Whole(whole) => whole.add(&inverse(&result)),
        };
    }
    result
}

impl ExactReal {
    /// This number, as a rational when it is one: a root of its polynomial
    /// that is a rational has a denominator dividing the polynomial's leading
    /// coefficient (cleared of denominators, which is the product of the
    /// coefficients' denominators at most), so the isolating interval is
    /// halved, charging each step before it is taken, until it is narrower
    /// than the square of the reciprocal of that, with the simplest rational
    /// in it tried at each power of two of halvings.
    pub(crate) fn rationalized<E>(
        self,
        charge: &mut dyn FnMut(u64) -> Result<(), E>,
    ) -> Result<Self, E> {
        let Self::Root(mut root) = self else {
            return Ok(self);
        };
        let reach = root
            .poly
            .coefficients()
            .iter()
            .map(|c| c.denominator().magnitude_bits())
            .fold(0_u64, u64::saturating_add);
        let limit = reach.saturating_mul(2).saturating_add(2);
        let mut halvings = 0_u64;
        while halvings <= limit {
            let ends = 1 + root.lower.max_part_bits().max(root.upper.max_part_bits()) / 64;
            charge(root.poly.horner_work(ends).saturating_mul(4))?;
            if let Some(exact) = root.refine() {
                return Ok(Self::Rational(exact));
            }
            halvings += 1;
            if halvings.is_power_of_two() {
                let candidate = simplest_between(&root.lower, &root.upper);
                charge(root.poly.horner_work(ends).saturating_mul(4))?;
                if root.poly.eval(&candidate).is_zero() {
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


}

/// Internal operations on [`ExactReal`] used by higher replay layers.
#[doc(hidden)]
pub trait ExactRealExt: Sized {
    /// `self + by`.
    fn shifted(&self, by: &Rational) -> Self;
    /// The work of one arithmetic step on `self`: its polynomial's size.
    fn size(&self) -> u64;
    /// The sign of `poly` at `self`, with no work charged.
    fn sign_of(&self, poly: &Poly) -> Ordering;
    /// The sign of `poly` at `self`. `charge` is called with the weight of
    /// each step (the gcd, the square-free part and every bisection of the
    /// isolating interval, each weighted by the size of the polynomials it
    /// works on) before the step is taken, and its refusal ends the
    /// evaluation.
    fn sign_with<E>(
        &self,
        poly: &Poly,
        charge: &mut dyn FnMut(u64) -> Result<(), E>,
    ) -> Result<Ordering, E>;
    /// A rational strictly between `self` and `above`, `self < above`.
    fn between(&self, above: &Self) -> Rational;
}

impl ExactRealExt for ExactReal {
    fn shifted(&self, by: &Rational) -> Self {
        match self {
            Self::Rational(q) => Self::Rational(q.add(by)),
            Self::Root(root) => Self::Root(Root {
                poly: root.poly.shifted(by),
                lower: root.lower.add(by),
                upper: root.upper.add(by),
            }),
        }
    }
    fn size(&self) -> u64 {
        match self {
            Self::Rational(q) => 1 + q.max_part_bits() / 64,
            Self::Root(root) => root.poly.size(),
        }
    }
    fn sign_of(&self, poly: &Poly) -> Ordering {
        match self.sign_with::<Infallible>(poly, &mut |_| Ok(())) {
            Ok(sign) => sign,
            Err(never) => match never {},
        }
    }
    fn sign_with<E>(
        &self,
        poly: &Poly,
        charge: &mut dyn FnMut(u64) -> Result<(), E>,
    ) -> Result<Ordering, E> {
        match self {
            // One Horner evaluation: the step that built `poly` paid for it.
            Self::Rational(q) => Ok(poly.sign_at(q)),
            Self::Root(root) => {
                if poly.is_zero() {
                    return Ok(Ordering::Equal);
                }
                charge(poly.gcd_work(&root.poly))?;
                if root.shares_root(poly, &root.lower, &root.upper) {
                    return Ok(Ordering::Equal);
                }
                let mut root = root.clone();
                charge(poly.gcd_work(poly))?;
                let square_free = poly.square_free();
                if square_free.degree().unwrap_or(0) == 0 {
                    return Ok(poly.sign_at(&midpoint(&root.lower, &root.upper)));
                }
                // The Sturm sequence is built once; each bisection then
                // evaluates it at the two ends of the interval.
                charge(square_free.gcd_work(&square_free))?;
                let sequence = square_free.sturm();
                loop {
                    // Each bisection evaluates the Sturm sequence and the
                    // root's polynomial at the interval's ends, whose parts
                    // gain a bit per bisection: a Horner step on a
                    // coefficient of `w` words at a point of `e` words, `k`
                    // steps in, costs the square of `w + k * e` words.
                    let ends = 1 + root.lower.max_part_bits().max(root.upper.max_part_bits()) / 64;
                    let mut work = root.poly.horner_work(ends);
                    for p in &sequence {
                        work = work.saturating_add(p.horner_work(ends));
                    }
                    charge(work)?;
                    if square_free.roots_between_by(&sequence, &root.lower, &root.upper) == 0 {
                        return Ok(poly.sign_at(&midpoint(&root.lower, &root.upper)));
                    }
                    if let Some(exact) = root.refine() {
                        return Ok(poly.sign_at(&exact));
                    }
                }
            }
        }
    }
    fn between(&self, above: &Self) -> Rational {
        let mut low = self.clone();
        let mut high = above.clone();
        loop {
            let low_bound = match &low {
                Self::Rational(q) => q.clone(),
                Self::Root(root) => root.upper.clone(),
            };
            let high_bound = match &high {
                Self::Rational(q) => q.clone(),
                Self::Root(root) => root.lower.clone(),
            };
            if low_bound < high_bound {
                return match (&low, &high) {
                    (Self::Root(_), _) => low_bound,
                    (_, Self::Root(_)) => high_bound,
                    (Self::Rational(_), Self::Rational(_)) => midpoint(&low_bound, &high_bound),
                };
            }
            for value in [&mut low, &mut high] {
                if let Self::Root(root) = value {
                    if let Some(exact) = root.refine() {
                        *value = Self::Rational(exact);
                    }
                }
            }
        }
    }
}

fn compare_root_rational(root: &Root, q: &Rational) -> Ordering {
    if q <= &root.lower {
        return Ordering::Greater;
    }
    if q >= &root.upper {
        return Ordering::Less;
    }
    let at = root.poly.sign_at(q);
    if at == Ordering::Equal {
        Ordering::Equal
    } else if at == root.poly.sign_at(&root.lower) {
        // The sign has not changed by `q`, so the root lies above it.
        Ordering::Greater
    } else {
        Ordering::Less
    }
}

impl Ord for ExactReal {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Rational(a), Self::Rational(b)) => a.cmp(b),
            (Self::Root(a), Self::Rational(b)) => compare_root_rational(a, b),
            (Self::Rational(a), Self::Root(b)) => compare_root_rational(b, a).reverse(),
            (Self::Root(a), Self::Root(b)) => {
                let (mut a, mut b) = (a.clone(), b.clone());
                // The roots' common factor does not change as the intervals
                // shrink, so it is found once.
                let common = a.poly.gcd(&b.poly);
                let shared = common.degree().unwrap_or(0) > 0;
                loop {
                    if a.upper <= b.lower {
                        return Ordering::Less;
                    }
                    if b.upper <= a.lower {
                        return Ordering::Greater;
                    }
                    let lower = a.lower.clone().max(b.lower.clone());
                    let upper = a.upper.clone().min(b.upper.clone());
                    if shared && lower < upper && common.roots_between(&lower, &upper) > 0 {
                        return Ordering::Equal;
                    }
                    match (a.refine(), b.refine()) {
                        (Some(x), Some(y)) => return x.cmp(&y),
                        (Some(x), None) => return compare_root_rational(&b, &x).reverse(),
                        (None, Some(y)) => return compare_root_rational(&a, &y),
                        (None, None) => {}
                    }
                }
            }
        }
    }
}

impl PartialOrd for ExactReal {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl PartialEq for ExactReal {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for ExactReal {}

impl From<Rational> for ExactReal {
    fn from(value: Rational) -> Self {
        Self::Rational(value)
    }
}

impl fmt::Display for ExactReal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Rational(q) => write!(f, "{q}"),
            Self::Root(root) => write!(
                f,
                "the root of {:?} in ({}, {})",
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
            let mut fib = vec![
                Rational::from_integer(1_i64.into()),
                Rational::from_integer(1_i64.into()),
            ];
            for i in 2..5_004 {
                let next = fib[i - 1].add(&fib[i - 2]);
                fib.push(next);
            }
            let a = fib[5_000].div(&fib[5_001]).expect("a nonzero divisor");
            let b = fib[5_002].div(&fib[5_003]).expect("a nonzero divisor");
            let (low, high) = if a < b { (a, b) } else { (b, a) };
            let simplest = simplest_between(&low, &high);
            assert!(low < simplest && simplest < high);
            // The negated interval has the negated answer.
            let mirrored = simplest_between(&high.neg(), &low.neg());
            assert_eq!(mirrored, simplest.neg());
        });
    }
}
