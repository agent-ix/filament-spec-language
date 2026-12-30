// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded exact arithmetic for one probabilistic item route.
//!
//! Arithmetic uses the route's value bounds. Copies into retained output
//! use the route's existing storage owner.

use std::cmp::Ordering;

use filament_exact::{Integer, Rational};
use fsl_engine_probabilistic::exact_probabilistic::{Fail, ItemExec, Q};

/// Add two rationals under the item's value bounds.
pub(super) fn add(route: &ItemExec<'_>, left: &Rational, right: &Rational) -> Result<Q, Fail> {
    route.add(left, right)
}

/// Subtract two rationals under the item's value bounds.
pub(super) fn sub(route: &ItemExec<'_>, left: &Rational, right: &Rational) -> Result<Q, Fail> {
    route.sub(left, right)
}

/// Multiply two rationals under the item's value bounds.
pub(super) fn mul(route: &ItemExec<'_>, left: &Rational, right: &Rational) -> Result<Q, Fail> {
    route.mul(left, right)
}

/// Negate a rational under the item's value bounds.
pub(super) fn neg(route: &ItemExec<'_>, value: &Rational) -> Result<Q, Fail> {
    route.neg(value)
}

/// Compare two rationals under the item's value bounds.
pub(super) fn compare(
    route: &ItemExec<'_>,
    left: &Rational,
    right: &Rational,
) -> Result<Ordering, Fail> {
    route.cmp(left, right)
}

/// Copy a rational under the item's route bounds and storage budget.
pub(super) fn copy(route: &ItemExec<'_>, value: &Rational) -> Result<Q, Fail> {
    route.copy(value)
}

/// Copy one rational into an owned payload under the item's value and storage bounds.
pub(super) fn owned_copy(route: &ItemExec<'_>, value: &Rational) -> Result<Rational, Fail> {
    route.copy_rational(value)
}

/// Convert an integer to a rational under the item's value bounds.
pub(super) fn from_integer(route: &ItemExec<'_>, value: &Integer) -> Result<Q, Fail> {
    route.from_integer(value)
}
