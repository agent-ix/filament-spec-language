// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-408's regenerative method (FR-190; ADR-024 ST-7): the ratio
//! estimator over closed regeneration cycles and its Chow–Robbins
//! half-width `z · √(S² + max(1, L̄²)/n) / (L̄ · √n)`, rounded up.
//!
//! The sums `Σ Y`, `Σ L`, `Σ Y²`, `Σ Y·L` and `Σ L²` are kept exactly, so
//! `S² = Σ (Y_k − Â·L_k)² / (n − 1)` follows from them after each cycle
//! without revisiting the cycles.

use filament_exact::{Rational, Stop};

use super::bounds::{quotient, sqrt, BoundsFailure};
use super::numbers::Numbers;

/// The closed cycles of one test, as exact sums.
#[derive(Debug)]
pub(crate) struct Cycles {
    count: u64,
    y: Rational,
    l: Rational,
    yy: Rational,
    yl: Rational,
    ll: Rational,
}

/// The estimate and the upper bound on its half-width after a cycle.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RatioInterval {
    pub(crate) estimate: Rational,
    pub(crate) half_width: Rational,
}

impl Cycles {
    pub(crate) fn new(n: &Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self {
            count: 0,
            y: n.int(0)?,
            l: n.int(0)?,
            yy: n.int(0)?,
            yl: n.int(0)?,
            ll: n.int(0)?,
        })
    }

    /// Close one cycle with weighted count `y` and total weight `l`. A
    /// cycle of weight 0 is kept.
    ///
    /// # Errors
    ///
    /// The kernel stop of the sums; the cycle is then not closed.
    pub(crate) fn close(
        &mut self,
        y: &Rational,
        l: &Rational,
        n: &Numbers<'_>,
    ) -> Result<(), Stop> {
        let sum_y = n.add(&self.y, y)?;
        let sum_l = n.add(&self.l, l)?;
        let sum_yy = n.add(&self.yy, &n.mul(y, y)?)?;
        let sum_yl = n.add(&self.yl, &n.mul(y, l)?)?;
        let sum_ll = n.add(&self.ll, &n.mul(l, l)?)?;
        self.count += 1;
        self.y = sum_y;
        self.l = sum_l;
        self.yy = sum_yy;
        self.yl = sum_yl;
        self.ll = sum_ll;
        Ok(())
    }

    /// The cycles closed.
    pub(crate) fn count(&self) -> u64 {
        self.count
    }

    /// `Â = Σ Y / Σ L`; `None` while every closed cycle has weight 0.
    pub(crate) fn estimate(&self, n: &Numbers<'_>) -> Result<Option<Rational>, Stop> {
        n.div(&self.y, &self.l)
    }

    /// The estimate and the half-width's upper bound, using `z_upper` for
    /// `z`, the upper square-root bound of `S² + max(1, L̄²)/n`, the exact `L̄` and
    /// the lower bound of `√n`. `None` while there is no estimate or fewer
    /// than two cycles, which have no sample variance.
    #[cfg(test)]
    pub(crate) fn interval(
        &self,
        z_upper: &Rational,
        n: &Numbers<'_>,
    ) -> Result<Option<RatioInterval>, BoundsFailure> {
        self.interval_screened(z_upper, None, n)
    }

    /// [`Cycles::interval`], or `None` when the half-width's bound exceeds
    /// `limit`. The bound is never below the exact half-width, so a cycle
    /// whose exact half-width squared exceeds `limit²` is ruled out from
    /// the squares alone, without the two square roots; a regenerative run
    /// asks after every cycle and almost every answer is no.
    pub(crate) fn interval_within(
        &self,
        z_upper: &Rational,
        limit: &Rational,
        n: &Numbers<'_>,
    ) -> Result<Option<RatioInterval>, BoundsFailure> {
        match self.interval_screened(z_upper, Some(limit), n)? {
            Some(interval) if n.le(&interval.half_width, limit)? => Ok(Some(interval)),
            _ => Ok(None),
        }
    }

    fn interval_screened(
        &self,
        z_upper: &Rational,
        limit: Option<&Rational>,
        n: &Numbers<'_>,
    ) -> Result<Option<RatioInterval>, BoundsFailure> {
        let Some(estimate) = self.estimate(n)? else {
            return Ok(None);
        };
        if self.count < 2 {
            return Ok(None);
        }
        let count = n.count(self.count)?;
        let one = n.int(1)?;
        let squares = n.add(
            &n.sub(&self.yy, &n.mul(&n.mul(&n.int(2)?, &estimate)?, &self.yl)?)?,
            &n.mul(&n.mul(&estimate, &estimate)?, &self.ll)?,
        )?;
        let variance = quotient(&squares, &n.sub(&count, &one)?, n)?;
        let mean_weight = quotient(&self.l, &count, n)?;
        // The floor that keeps a degenerate sample's interval open is in the
        // units of `Y - A·L`, so it grows with the mean cycle weight: a long
        // cycle gets no narrower an interval than a one-position cycle.
        let mean_square = n.mul(&mean_weight, &mean_weight)?;
        let scale = if n.gt(&mean_square, &one)? {
            mean_square
        } else {
            n.int(1)?
        };
        let spread = n.add(&variance, &quotient(&scale, &count, n)?)?;
        if let Some(limit) = limit {
            // z²·(S² + max(1, L̄²)/n) > limit²·L̄²·n  ⇔  the exact half-width > limit.
            let numerator = n.mul(&n.mul(z_upper, z_upper)?, &spread)?;
            let denominator = n.mul(
                &n.mul(
                    &n.mul(&n.mul(limit, limit)?, &mean_weight)?,
                    &mean_weight,
                )?,
                &count,
            )?;
            if n.gt(&numerator, &denominator)? {
                return Ok(None);
            }
        }
        let root = sqrt(&spread, n)?.upper;
        let root_n = sqrt(&count, n)?.lower;
        let half_width = quotient(
            &n.mul(z_upper, &root)?,
            &n.mul(&mean_weight, &root_n)?,
            n,
        )?;
        Ok(Some(RatioInterval {
            estimate,
            half_width,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::statistical::numbers::fixture::Run;

    fn ratio(numerator: i64, denominator: i64, n: &Numbers<'_>) -> Rational {
        quotient(
            &n.int(numerator).expect("numerator"),
            &n.int(denominator).expect("denominator"),
            n,
        )
        .expect("nonzero denominator")
    }

    #[test]
    fn the_incremental_variance_equals_the_two_pass_variance() {
        let run = Run::new();
        let n = run.numbers();
        let cycles = [(1, 1), (1, 3), (0, 2), (2, 2), (1, 1)];
        let mut tally = Cycles::new(&n).expect("cycles");
        for (y, l) in cycles {
            tally
                .close(&n.int(y).expect("y"), &n.int(l).expect("l"), &n)
                .expect("a closed cycle");
        }
        let z = n.int(2).expect("2");
        let got = tally
            .interval(&z, &n)
            .expect("interval")
            .expect("an estimate");
        let estimate = ratio(5, 9, &n);
        assert_eq!(got.estimate, estimate);
        let mut squares = n.int(0).expect("0");
        for (y, l) in cycles {
            let residual = n
                .sub(
                    &n.int(y).expect("y"),
                    &n.mul(&estimate, &n.int(l).expect("l")).expect("product"),
                )
                .expect("residual");
            squares = n
                .add(&squares, &n.mul(&residual, &residual).expect("square"))
                .expect("sum");
        }
        let inner = n
            .add(
                &quotient(&squares, &n.int(4).expect("4"), &n).expect("variance"),
                // The floor is L̄² / n: (9/5)² / 5.
                &ratio(81, 125, &n),
            )
            .expect("spread");
        let root = sqrt(&inner, &n).expect("root").upper;
        let root_n = sqrt(&n.int(5).expect("5"), &n).expect("√n").lower;
        let expected = quotient(
            &n.mul(&z, &root).expect("numerator"),
            &n.mul(&ratio(9, 5, &n), &root_n).expect("denominator"),
            &n,
        )
        .expect("half-width");
        assert_eq!(got.half_width, expected);
    }

    #[test]
    fn weightless_cycles_have_no_estimate_and_one_cycle_no_interval() {
        let run = Run::new();
        let n = run.numbers();
        let (zero, one, two) = (
            n.int(0).expect("0"),
            n.int(1).expect("1"),
            n.int(2).expect("2"),
        );
        let mut tally = Cycles::new(&n).expect("cycles");
        tally.close(&zero, &zero, &n).expect("a closed cycle");
        tally.close(&zero, &zero, &n).expect("a closed cycle");
        assert_eq!(tally.count(), 2);
        assert_eq!(tally.estimate(&n).expect("estimate"), None);
        assert_eq!(tally.interval(&two, &n).expect("interval"), None);
        let mut single = Cycles::new(&n).expect("cycles");
        single.close(&one, &one, &n).expect("a closed cycle");
        assert_eq!(single.estimate(&n).expect("estimate"), Some(one));
        assert_eq!(single.interval(&two, &n).expect("interval"), None);
    }
}
