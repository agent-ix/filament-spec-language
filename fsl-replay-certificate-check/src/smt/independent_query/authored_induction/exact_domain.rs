// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent grid and finite membership reconstruction for authored induction.

use super::{integer_term, AuthoredQueryFailure as Failure, Meter, Result, Term};
use crate::certificate::exact_ops::{self, Route};
use filament_exact::{
    divide, modulo, Decimal, DivisionMember, DivisionProfile, Integer, IntegerArithmetic,
    IntegerDomain, Rational, RoundingMode, Value, ValueType,
};

const TEN: u64 = 10;

#[derive(Clone, Copy)]
pub(super) enum Domain<'a> {
    Rational(&'a filament_exact::RationalDomain),
    Decimal(&'a filament_exact::DecimalType),
}

impl<'a> Domain<'a> {
    pub(super) fn parameter(value: &'a ValueType) -> Result<Self> {
        match value {
            ValueType::Rational(domain) => Ok(Self::Rational(domain)),
            ValueType::Decimal(domain) if domain.rounding() == RoundingMode::Exact => {
                Ok(Self::Decimal(domain))
            }
            _ => Err(Failure::Unencodable),
        }
    }
}

pub(super) enum Grid {
    Rational(Integer),
    Decimal { scale: u32, factor: Integer },
}

impl Grid {
    pub(super) fn new(domain: Domain<'_>) -> Self {
        match domain {
            Domain::Rational(_) => Self::Rational(Integer::one()),
            Domain::Decimal(_) => Self::Decimal {
                scale: 0,
                factor: Integer::one(),
            },
        }
    }

    pub(super) fn factor(&self) -> &Integer {
        match self {
            Self::Rational(factor) | Self::Decimal { factor, .. } => factor,
        }
    }

    pub(super) fn include_domain(
        &mut self,
        domain: Domain<'_>,
        meter: &mut Meter<'_>,
    ) -> Result<()> {
        match (self, domain) {
            (grid @ Self::Rational(_), Domain::Rational(domain)) => {
                let range = domain.denominator();
                for_each_integer(range.lower(), range.upper(), meter, |denominator, meter| {
                    grid.include_denominator(denominator, meter)
                })
            }
            (grid @ Self::Decimal { .. }, Domain::Decimal(domain))
                if domain.rounding() == RoundingMode::Exact =>
            {
                grid.include_scale(domain.max_scale(), meter)
            }
            _ => Err(Failure::Unencodable),
        }
    }

    pub(super) fn include_literal(&mut self, literal: &Value, meter: &mut Meter<'_>) -> Result<()> {
        match literal {
            Value::Rational(value) => self.include_denominator(value.denominator(), meter),
            Value::Decimal(value) => self.include_scale(value.normalized().scale(), meter),
            _ => Ok(()),
        }
    }

    fn include_denominator(&mut self, denominator: &Integer, meter: &mut Meter<'_>) -> Result<()> {
        let Self::Rational(factor) = self else {
            return Err(Failure::Unencodable);
        };
        let route = meter.route;
        let mut left = exact_ops::copy_integer(factor, route)?;
        let mut right = exact_ops::copy_integer(denominator, route)?;
        while !right.is_zero() {
            meter.visit()?;
            let remainder = complete(modulo(
                &left,
                &right,
                &IntegerDomain::Mathematical,
                route.bounds(),
                route.storage(),
            ))?;
            (left, right) = (right, remainder);
        }
        let reduced = quotient(factor, &left, route)?;
        *factor = exact_ops::integer(IntegerArithmetic::Multiply(&reduced, denominator), route)?;
        Ok(())
    }

    fn include_scale(&mut self, required: u32, meter: &mut Meter<'_>) -> Result<()> {
        let Self::Decimal { scale, factor } = self else {
            return Err(Failure::Unencodable);
        };
        while *scale < required {
            meter.visit()?;
            *factor = exact_ops::integer(
                IntegerArithmetic::Multiply(factor, &Integer::from(TEN)),
                meter.route,
            )?;
            *scale += 1;
        }
        Ok(())
    }

    pub(super) fn exact_value(&self, value: &Value, route: &dyn Route) -> Result<Term> {
        let decimal;
        let (factor, rational) = match (self, value) {
            (Self::Rational(factor), Value::Rational(value)) => (factor, value),
            (Self::Decimal { factor, .. }, Value::Decimal(value)) => {
                decimal = value
                    .normalized()
                    .to_rational(route.bounds(), route.storage())?;
                (factor, &decimal)
            }
            _ => return Err(Failure::Unencodable),
        };
        let units = quotient(factor, rational.denominator(), route)?;
        Ok(integer_term(exact_ops::integer(
            IntegerArithmetic::Multiply(rational.numerator(), &units),
            route,
        )?))
    }

    pub(super) fn membership(
        &self,
        term: &Term,
        domain: Domain<'_>,
        meter: &mut Meter<'_>,
    ) -> Result<Term> {
        let mut clauses = Vec::new();
        let mut add = |value: Value, meter: &mut Meter<'_>| -> Result<()> {
            let coordinate = self.exact_value(&value, meter.route)?;
            meter.reserve(filament_exact::length_amount(std::mem::size_of::<Term>()))?;
            clauses
                .try_reserve_exact(1)
                .map_err(|_| Failure::Unencodable)?;
            clauses.push(meter.copy(term)?.equal(coordinate));
            Ok(())
        };
        match domain {
            Domain::Rational(domain) => {
                for_each_integer(
                    domain.numerator().lower(),
                    domain.numerator().upper(),
                    meter,
                    |numerator, meter| {
                        for_each_integer(
                            domain.denominator().lower(),
                            domain.denominator().upper(),
                            meter,
                            |denominator, meter| {
                                let route = meter.route;
                                let rational = Rational::from_parts(
                                    numerator,
                                    denominator,
                                    route.bounds(),
                                    route.storage(),
                                )?;
                                if rational.numerator() == numerator
                                    && rational.denominator() == denominator
                                {
                                    add(Value::Rational(rational), meter)?;
                                }
                                Ok(())
                            },
                        )
                    },
                )?;
            }
            Domain::Decimal(domain) => {
                for scale in domain.min_scale()..=domain.max_scale() {
                    for_each_integer(
                        domain.lower(),
                        domain.upper(),
                        meter,
                        |coefficient, meter| {
                            let route = meter.route;
                            let value = Decimal::from_coefficient(
                                exact_ops::copy_integer(coefficient, route)?,
                                scale,
                                route.bounds(),
                                route.storage(),
                            )?;
                            if scale == value.normalized().scale().max(domain.min_scale()) {
                                add(Value::Decimal(value), meter)?;
                            }
                            Ok(())
                        },
                    )?;
                }
            }
        }
        Ok(Term::any(clauses))
    }
}

fn for_each_integer(
    lower: &Integer,
    upper: &Integer,
    meter: &mut Meter<'_>,
    mut observe: impl FnMut(&Integer, &mut Meter<'_>) -> Result<()>,
) -> Result<()> {
    let mut member = exact_ops::copy_integer(lower, meter.route)?;
    loop {
        meter.visit()?;
        observe(&member, meter)?;
        if &member == upper {
            return Ok(());
        }
        member = exact_ops::integer(
            IntegerArithmetic::Add(&member, &Integer::one()),
            meter.route,
        )?;
    }
}

fn quotient(numerator: &Integer, denominator: &Integer, route: &dyn Route) -> Result<Integer> {
    let (bounds, storage) = (route.bounds(), route.storage());
    let domain = IntegerDomain::Mathematical;
    if !complete(modulo(numerator, denominator, &domain, bounds, storage))?.is_zero() {
        return Err(Failure::Unencodable);
    }
    complete(divide(
        DivisionProfile::Euclidean,
        DivisionMember::Quotient,
        numerator,
        denominator,
        &domain,
        bounds,
        storage,
    ))
}

fn complete(outcome: filament_exact::Outcome<Integer>) -> Result<Integer> {
    match outcome {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Stopped(stop) => Err(stop.into()),
    }
}
