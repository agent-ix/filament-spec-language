// SPDX-License-Identifier: AGPL-3.0-or-later
//! Univariate rational functions over the exact rationals.

use filament_exact::Rational;

use super::poly::{one, Poly};

/// A rational function `numerator / denominator`, the denominator nonzero.
#[derive(Clone, Debug, Eq, PartialEq)]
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

    fn reduced(numerator: Poly, denominator: Poly) -> Self {
        if numerator.is_zero() {
            return Self::poly(Poly::zero());
        }
        let common = numerator.gcd(&denominator);
        let (numerator, denominator) = if common.degree().unwrap_or(0) > 0 {
            (numerator.exact_div(&common), denominator.exact_div(&common))
        } else {
            (numerator, denominator)
        };
        // A monic denominator keeps one representation per function.
        let lead = denominator
            .lead()
            .cloned()
            .unwrap_or_else(|| unreachable!("a denominator is nonzero"));
        let inverse = one()
            .div(&lead)
            .unwrap_or_else(|| unreachable!("a leading coefficient is nonzero"));
        Self {
            numerator: numerator.scale(&inverse),
            denominator: denominator.scale(&inverse),
        }
    }

    pub(crate) fn add(&self, other: &Self) -> Self {
        Self::reduced(
            self.numerator
                .mul(&other.denominator)
                .add(&other.numerator.mul(&self.denominator)),
            self.denominator.mul(&other.denominator),
        )
    }

    pub(crate) fn neg(&self) -> Self {
        Self {
            numerator: self.numerator.neg(),
            denominator: self.denominator.clone(),
        }
    }

    pub(crate) fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    pub(crate) fn mul(&self, other: &Self) -> Self {
        Self::reduced(
            self.numerator.mul(&other.numerator),
            self.denominator.mul(&other.denominator),
        )
    }

    /// `self / other`, `other` not the zero function.
    pub(crate) fn div(&self, other: &Self) -> Self {
        Self::reduced(
            self.numerator.mul(&other.denominator),
            self.denominator.mul(&other.numerator),
        )
    }

    /// The polynomial whose sign is the sign of `self` wherever `self` is
    /// defined: `numerator * denominator`.
    pub(crate) fn sign_poly(&self) -> Poly {
        self.numerator.mul(&self.denominator)
    }
}
