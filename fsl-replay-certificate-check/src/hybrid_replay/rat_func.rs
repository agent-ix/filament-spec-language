// SPDX-License-Identifier: AGPL-3.0-or-later
//! Univariate rational functions over the exact rationals.

use filament_exact::Rational;

use super::poly::{one, Poly};
use super::{HybridCheck, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// A rational function `numerator / denominator`, the denominator nonzero.
#[derive(Debug, Eq, PartialEq)]
pub(crate) struct RatFunc {
    pub(crate) numerator: Poly,
    pub(crate) denominator: Poly,
}

impl RatFunc {
    pub(crate) fn poly(numerator: Poly) -> Self {
        Self {
            numerator,
            denominator: Poly::constant(one()),
        }
    }

    pub(crate) fn constant(value: Rational) -> Self {
        Self::poly(Poly::constant(value))
    }

    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(Self {
            numerator: self.numerator.copy(meter)?,
            denominator: self.denominator.copy(meter)?,
        })
    }

    fn reduced(numerator: Poly, denominator: Poly, meter: &HybridCheck<'_>) -> Result<Self> {
        if numerator.is_zero() {
            return Ok(Self::poly(Poly::zero()));
        }
        let common = numerator.gcd(&denominator, meter)?;
        let (numerator, denominator) = if common.degree().unwrap_or(0) > 0 {
            (
                numerator.exact_div(&common, meter)?,
                denominator.exact_div(&common, meter)?,
            )
        } else {
            (numerator, denominator)
        };
        // A monic denominator keeps one representation per function.
        let Some(lead) = denominator
            .lead()
            .map(|lead| meter.copy(lead))
            .transpose()?
        else {
            return Ok(Self {
                numerator,
                denominator,
            });
        };
        let inverse = meter.div(&one(), &lead)?;
        Ok(Self {
            numerator: numerator.scale(&inverse, meter)?,
            denominator: denominator.scale(&inverse, meter)?,
        })
    }

    pub(crate) fn add(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        let left = self.numerator.mul(&other.denominator, meter)?;
        let right = other.numerator.mul(&self.denominator, meter)?;
        Self::reduced(
            left.add(&right, meter)?,
            self.denominator.mul(&other.denominator, meter)?,
            meter,
        )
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
        Self::reduced(
            self.numerator.mul(&other.numerator, meter)?,
            self.denominator.mul(&other.denominator, meter)?,
            meter,
        )
    }

    /// `self / other`, `other` not the zero function.
    pub(crate) fn div(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<Self> {
        Self::reduced(
            self.numerator.mul(&other.denominator, meter)?,
            self.denominator.mul(&other.numerator, meter)?,
            meter,
        )
    }

    /// The polynomial whose sign is the sign of `self` wherever `self` is
    /// defined: `numerator * denominator`.
    pub(crate) fn sign_poly(&self, meter: &HybridCheck<'_>) -> Result<Poly> {
        self.numerator.mul(&self.denominator, meter)
    }
}
