// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact quantity domains for state-model generation.

use std::str::FromStr;

use filament_exact::{
    BoundedQuantityType, CarriedQuantityType, Integer, IntegerInterval, Quantity, QuantityCarrier,
    Rational, UnitId, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use super::{
    values::Values, Builder, ChoiceOrigins, Domain, NoDomain, RecordOrders, ReferenceDomains,
};
use crate::simulation::{model::walk::Walk, ExpansionStop};

fn integral_carrier(carried: &CarriedQuantityType) -> Option<&IntegerInterval> {
    match carried.carrier() {
        QuantityCarrier::Integer { domain, .. } => Some(domain),
        QuantityCarrier::Rational(domain)
            if domain.denominator().lower() == &Integer::one()
                && domain.denominator().upper() == &Integer::one() =>
        {
            Some(domain.numerator())
        }
        QuantityCarrier::Decimal(_) | QuantityCarrier::Rational(_) => None,
    }
}

pub(in crate::simulation::model) fn supports_carried_quantity(
    carried: &CarriedQuantityType,
) -> bool {
    integral_carrier(carried).is_some()
}

/// The integral carrier's exact increasing ranks, retaining its unit.
pub(in crate::simulation::model) struct CarriedDomain {
    unit: UnitId,
    lower: Integer,
    count: Integer,
}

impl Builder<'_, '_, '_> {
    #[implements("FR-226-AC-13")]
    pub(super) fn carried_quantity(
        &self,
        carried: &CarriedQuantityType,
    ) -> Result<Domain, NoDomain> {
        if !self.references.tester_quantities {
            return Err(NoDomain);
        }
        let interval = integral_carrier(carried).ok_or(NoDomain)?;
        let unit = carried.unit();
        let (lower, count, unit) = match self.references.values.borrow_mut().as_mut() {
            Some(values) => {
                let difference = values
                    .integer_sub(interval.upper(), interval.lower())
                    .ok_or(NoDomain)?;
                let count = values
                    .integer_add(&difference, &Integer::one())
                    .ok_or(NoDomain)?;
                let lower = values.integer_copy(interval.lower()).ok_or(NoDomain)?;
                (lower, count, values.copied_unit(unit).ok_or(NoDomain)?)
            }
            None => (
                interval.lower().clone(),
                interval.upper().sub(interval.lower()).add(&Integer::one()),
                unit.clone(),
            ),
        };
        self.boxed(CarriedDomain { unit, lower, count })
            .map(Domain::CarriedQuantity)
            .ok_or(NoDomain)
    }
}

impl CarriedDomain {
    pub(super) fn count(&self) -> &Integer {
        &self.count
    }

    pub(super) fn len(
        &self,
        origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    ) -> Result<u128, NoDomain> {
        match origins.as_deref_mut() {
            Some(origins) => origins
                .values
                .borrow_mut()
                .count_u128(&self.count)
                .ok_or(NoDomain),
            None => Ok(self.count.to_string().parse().unwrap_or(u128::MAX)),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn nth(
        &self,
        index: u128,
        origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    ) -> Option<Value> {
        match origins.as_deref_mut() {
            Some(origins) => {
                let mut values = origins.values.borrow_mut();
                let index = values.index_integer(index)?;
                if index.is_negative() || !values.integer_order(&index, &self.count)?.is_lt() {
                    return None;
                }
                let magnitude = values.integer_add(&self.lower, &index)?;
                let magnitude = values.integral_rational(&magnitude)?;
                let unit = values.copied_unit(&self.unit)?;
                Some(Value::Quantity(Quantity::new(magnitude, unit)))
            }
            None => self.nth_exact(&Integer::from_str(&index.to_string()).ok()?, None),
        }
    }

    pub(super) fn nth_exact(
        &self,
        index: &Integer,
        funding: Option<&mut Values<'_>>,
    ) -> Option<Value> {
        let (magnitude, unit) = match funding {
            Some(values) => {
                if index.is_negative() || !values.integer_order(index, &self.count)?.is_lt() {
                    return None;
                }
                let magnitude = values.integer_add(&self.lower, index)?;
                (
                    values.integral_rational(&magnitude)?,
                    values.copied_unit(&self.unit)?,
                )
            }
            None => {
                if index.is_negative() || index >= &self.count {
                    return None;
                }
                (
                    Rational::from_integer(self.lower.add(index)),
                    self.unit.clone(),
                )
            }
        };
        Some(Value::Quantity(Quantity::new(magnitude, unit)))
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn index_of(
        &self,
        value: &Quantity,
        walk: Option<&Walk<'_, '_>>,
    ) -> Result<Option<u128>, ExpansionStop> {
        let magnitude = value.magnitude();
        if !magnitude.is_integer() {
            return Ok(None);
        }
        let integer = magnitude.numerator();
        if let Some(walk) = walk {
            return walk.prepare_native_values(&mut |values| {
                let paid = values.same_unit_comparison_work(&self.unit, value.unit());
                values.required(paid)?;
                if &self.unit != value.unit() {
                    return Ok(None);
                }
                let offset = values.integer_sub(integer, &self.lower);
                let offset = values.required(offset)?;
                if offset.is_negative() {
                    return Ok(None);
                }
                let order = values.integer_order(&offset, &self.count);
                if !values.required(order)?.is_lt() {
                    return Ok(None);
                }
                let text = values.integer_text(&offset);
                let text = values.required(text)?;
                let units =
                    u64::try_from(text.len()).map_err(|_| super::ModelKeyError::SizeOverflow)?;
                let paid = values.work(units);
                values.required(paid)?;
                Ok(text.parse().ok())
            });
        }
        let offset = integer.sub(&self.lower);
        Ok(
            (&self.unit == value.unit() && !offset.is_negative() && offset < self.count)
                .then(|| offset.to_string().parse().ok())
                .flatten(),
        )
    }
}

impl ReferenceDomains<'_> {
    pub(in crate::simulation::model) fn with_tester_quantities(mut self, admit: bool) -> Self {
        self.tester_quantities = admit;
        self
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn singleton_quantity(
        &self,
        bounds: &BoundedQuantityType,
    ) -> Result<Domain, NoDomain> {
        if !self.tester_quantities {
            return Err(NoDomain);
        }
        let (lower, upper) = bounds.min().zip(bounds.max()).ok_or(NoDomain)?;
        if let Some(values) = self.values.borrow_mut().as_mut() {
            values
                .same_quantity_comparison_work(lower, upper)
                .ok_or(NoDomain)?;
        }
        if lower != upper {
            return Err(NoDomain);
        }
        let mut domain = self.capacity(1).ok_or(NoDomain)?;
        let value = match self.values.borrow_mut().as_mut() {
            Some(values) => values.copied_quantity(lower).ok_or(NoDomain)?,
            None => lower.clone(),
        };
        self.push(&mut domain, Value::Quantity(value))
            .ok_or(NoDomain)?;
        Ok(Domain::Listed(domain))
    }
}

pub(in crate::simulation::model) fn finite_tester_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
) -> bool {
    let references = ReferenceDomains::plain(&[], &[]).with_tester_quantities(true);
    Domain::of_references(value_type, &references, types, &RecordOrders::new()).is_some()
}
