// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact coordinates for the finite authored-induction candidate.

use super::{Encoder, Encoding, InductionEncodingRefusal as Refusal, Term};
use crate::exact_numbers::completed;
use filament_exact::{
    divide, modulo, DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain,
    Rational, Value,
};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Family {
    Rational,
    Decimal,
}

pub(super) struct Grid {
    family: Family,
    denominator: Integer,
    decimal_scale: u32,
}

impl Grid {
    pub(super) fn new(family: Family) -> Self {
        Self {
            family,
            denominator: Integer::one(),
            decimal_scale: 0,
        }
    }

    pub(super) fn family(&self) -> Family {
        self.family
    }

    /// Include a declared denominator or retained literal in the least grid.
    pub(super) fn rational_denominator(
        &mut self,
        denominator: &Integer,
        encoder: &mut Encoder<'_, '_>,
    ) -> Encoding<()> {
        encoder.visit()?;
        let mut left = self
            .denominator
            .checked_copy(encoder.ctx.bounds(), encoder.ctx.builder())?;
        let mut right = denominator.checked_copy(encoder.ctx.bounds(), encoder.ctx.builder())?;
        while !right.is_zero() {
            encoder.visit()?;
            let remainder = completed(modulo(
                &left,
                &right,
                &IntegerDomain::Mathematical,
                encoder.ctx.bounds(),
                encoder.ctx.builder(),
            ))?;
            left = right;
            right = remainder;
        }
        let quotient = quotient(&self.denominator, &left, encoder)?;
        self.denominator =
            encoder.arithmetic(IntegerArithmetic::Multiply(&quotient, denominator))?;
        Ok(())
    }

    /// Widen the Decimal grid to the unique largest admitted scale.
    pub(super) fn decimal_scale(
        &mut self,
        scale: u32,
        encoder: &mut Encoder<'_, '_>,
    ) -> Encoding<()> {
        encoder.visit()?;
        while self.decimal_scale < scale {
            encoder.visit()?;
            self.denominator = encoder.arithmetic(IntegerArithmetic::Multiply(
                &self.denominator,
                &Integer::from(10_u64),
            ))?;
            self.decimal_scale += 1;
        }
        Ok(())
    }

    pub(super) fn coordinate(
        &self,
        value: &Value,
        encoder: &mut Encoder<'_, '_>,
    ) -> Encoding<Integer> {
        encoder.visit()?;
        let decimal;
        let value = match (self.family, value) {
            (Family::Rational, Value::Rational(value)) => value,
            (Family::Decimal, Value::Decimal(value)) => {
                decimal = value
                    .normalized()
                    .to_rational(encoder.ctx.bounds(), encoder.ctx.builder())?;
                &decimal
            }
            _ => return Err(Refusal::Domain),
        };
        self.rational_coordinate(value, encoder)
    }

    fn rational_coordinate(
        &self,
        value: &Rational,
        encoder: &Encoder<'_, '_>,
    ) -> Encoding<Integer> {
        let units = quotient(&self.denominator, value.denominator(), encoder)?;
        encoder.arithmetic(IntegerArithmetic::Multiply(value.numerator(), &units))
    }

    /// The exact grid denominator as an SMT integer term.
    pub(super) fn denominator(&self, encoder: &mut Encoder<'_, '_>) -> Encoding<Term> {
        encoder.visit()?;
        encoder.int(&self.denominator)
    }
}

fn quotient(
    numerator: &Integer,
    denominator: &Integer,
    encoder: &Encoder<'_, '_>,
) -> Encoding<Integer> {
    let domain = IntegerDomain::Mathematical;
    let bounds = encoder.ctx.bounds();
    let storage = encoder.ctx.builder();
    let remainder = completed(modulo(numerator, denominator, &domain, bounds, storage))?;
    if !remainder.is_zero() {
        return Err(Refusal::Domain);
    }
    Ok(completed(divide(
        DivisionProfile::Euclidean,
        DivisionMember::Quotient,
        numerator,
        denominator,
        &domain,
        bounds,
        storage,
    ))?)
}
