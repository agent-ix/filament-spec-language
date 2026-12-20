// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact quantity domains for state-model generation.

use filament_exact::{
    BoundedQuantityType, CarriedQuantityType, Integer, IntegerInterval, Quantity, QuantityCarrier,
    UnitId, Value, ValueType,
};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use super::{
    values::Values, Builder, ChoiceOrigins, Domain, NoDomain, RecordOrders, ReferenceDomains,
};
use crate::context::EvalContext;
use crate::simulation::model::ModelKeyExpansionError;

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
        let (lower, count, unit) = {
            let mut values = self.references.values.borrow_mut();
            let difference = values
                .integer_sub(interval.upper(), interval.lower())
                .ok_or(NoDomain)?;
            let count = values
                .integer_add(&difference, &Integer::one())
                .ok_or(NoDomain)?;
            let lower = values.integer_copy(interval.lower()).ok_or(NoDomain)?;
            (lower, count, values.copied_unit(unit).ok_or(NoDomain)?)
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

    pub(super) fn len(&self, origins: &mut ChoiceOrigins<'_, '_, '_>) -> Result<u128, NoDomain> {
        origins
            .values
            .borrow_mut()
            .count_u128(&self.count)
            .ok_or(NoDomain)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn nth(
        &self,
        index: u128,
        origins: &mut ChoiceOrigins<'_, '_, '_>,
    ) -> Option<Value> {
        let mut values = origins.values.borrow_mut();
        let index = values.index_integer(index)?;
        self.nth_exact(&index, &mut values)
    }

    pub(super) fn nth_exact(&self, index: &Integer, values: &mut Values<'_>) -> Option<Value> {
        if index.is_negative() || !values.integer_order(index, &self.count)?.is_lt() {
            return None;
        }
        let magnitude = values.integer_add(&self.lower, index)?;
        let magnitude = values.integral_rational(&magnitude)?;
        let unit = values.copied_unit(&self.unit)?;
        Some(Value::Quantity(Quantity::new(magnitude, unit)))
    }

    /// The index of `value` in this domain; `Ok(None)` when it is not one of its
    /// quantities.
    #[implements("FR-226-AC-13")]
    pub(super) fn index_of(
        &self,
        value: &Quantity,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ModelKeyExpansionError> {
        let magnitude = value.magnitude();
        if !magnitude.is_integer() {
            return Ok(None);
        }
        let integer = magnitude.numerator();
        let mut values = Values::new(ctx);
        let polled = values.poll();
        values.required(polled)?;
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
        Ok(text.parse().ok())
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
        let polled = self.poll();
        polled.ok_or(NoDomain)?;
        if lower.unit() != upper.unit() || lower.magnitude() != upper.magnitude() {
            return Err(NoDomain);
        }
        let mut domain = self.capacity(1).ok_or(NoDomain)?;
        let value = self
            .values
            .borrow_mut()
            .copied_quantity(lower)
            .ok_or(NoDomain)?;
        self.push(&mut domain, Value::Quantity(value))
            .ok_or(NoDomain)?;
        Ok(Domain::Listed(domain))
    }
}

pub(in crate::simulation::model) fn finite_tester_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<bool, ModelKeyExpansionError> {
    let references = ReferenceDomains::plain(&[], &[], ctx).with_tester_quantities(true);
    Ok(Domain::of_references(value_type, &references, types, &RecordOrders::new())?.is_some())
}
