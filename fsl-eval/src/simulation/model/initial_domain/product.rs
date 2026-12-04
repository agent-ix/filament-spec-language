// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original product choices and recipe, without a second initial-state policy.

use super::super::walk::{prepare_native_values, DiagnosticValueConstructor};
use super::{
    assignment, preparation, ranged, Domain, Field, ModelSimState, ModelSystem, Odometer, Recipe,
};
use crate::simulation::expansion::ExpansionStop;
use filament_exact::Value;
use ix_trace_rs::implements;
use std::convert::Infallible;
use std::rc::Rc;

trait Access {
    type Error;
    fn visit(&self) -> Result<(), Self::Error>;
    fn nth(&self, domain: &Domain, index: u128) -> Result<Option<Value>, Self::Error>;
    fn push(&self, values: &mut Vec<Value>, value: Value) -> Result<(), Self::Error>;
}
struct Plain;
impl Access for Plain {
    type Error = Infallible;
    fn visit(&self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn nth(&self, domain: &Domain, index: u128) -> Result<Option<Value>, Self::Error> {
        Ok(domain.nth(index))
    }
    fn push(&self, values: &mut Vec<Value>, value: Value) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
}
#[implements("FR-226-AC-13")]
fn choices<A: Access>(
    fields: &[Field],
    digits: Vec<u128>,
    access: &A,
) -> Result<Option<Vec<Value>>, A::Error> {
    let mut values = Vec::new();
    access.visit()?;
    let mut choices = fields.iter().zip(digits);
    loop {
        access.visit()?;
        let Some((field, index)) = choices.next() else {
            break;
        };
        let Some(value) = access.nth(&field.values, index)? else {
            return Ok(None);
        };
        access.push(&mut values, value)?;
    }
    Ok(Some(values))
}
#[implements("FR-120-AC-37")]
pub(super) fn ordinary(fields: &[Field], digits: Vec<u128>) -> Option<Vec<Value>> {
    match choices(fields, digits, &Plain) {
        Ok(values) => values,
        Err(never) => match never {},
    }
}
struct Funded<'borrow, 'model, 'constructor> {
    system: &'borrow ModelSystem<'model>,
    construct: &'borrow DiagnosticValueConstructor<'constructor>,
}
impl Access for Funded<'_, '_, '_> {
    type Error = ExpansionStop;
    #[implements("FR-226-AC-13")]
    fn visit(&self) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let result = values.work(1);
            values.required(result)
        })
    }
    #[implements("FR-226-AC-13")]
    fn nth(&self, domain: &Domain, index: u128) -> Result<Option<Value>, Self::Error> {
        ranged::Funded {
            system: self.system,
            construct: self.construct,
        }
        .value(domain, index)
    }
    #[implements("FR-226-AC-13")]
    fn push(&self, values: &mut Vec<Value>, value: Value) -> Result<(), Self::Error> {
        let mut value = Some(value);
        prepare_native_values(self.system, self.construct, &mut |admission| {
            let ready = value.take().ok_or_else(|| {
                super::super::ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                ))
            })?;
            let result = admission.push(values, ready);
            admission.required(result)
        })
    }
}
#[implements("FR-226-AC-13")]
pub(super) fn first(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Option<ModelSimState>, ExpansionStop> {
    let Some((base, fields)) = preparation::funded(system, construct)? else {
        return Ok(None);
    };
    let access = Funded { system, construct };
    let mut radices = Vec::new();
    access.visit()?;
    let mut domains = fields.iter();
    loop {
        access.visit()?;
        let Some(field) = domains.next() else {
            break;
        };
        let count = field.values.len_with_origins(
            &|bytes, work| super::super::walk::fund_reference_origins(system, bytes, work),
            construct,
            &|cause| super::super::walk::record_scalar_stop(system, None, cause),
        )?;
        prepare_native_values(system, construct, &mut |values| {
            let result = values.push(&mut radices, count);
            values.required(result)
        })?;
    }
    let mut native_radices = Some(radices);
    let mut assignments = prepare_native_values(system, construct, &mut |values| {
        let radices = native_radices.take().ok_or_else(|| {
            super::super::ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            ))
        })?;
        let result = Odometer::new_funded(radices, values);
        values.required(result)
    })?;
    // Same original recipe parents, initialized once before native Rc::new;
    // the already constructed owned state/fields move into those holders.
    #[implements("FR-226-AC-13")]
    fn parent(
        system: &ModelSystem<'_>,
        construct: &DiagnosticValueConstructor<'_>,
    ) -> Result<(), ExpansionStop> {
        prepare_native_values(system, construct, &mut |values| {
            let result = values.work(1);
            values.required(result)?;
            let result = values.storage(256);
            values.required(result)?;
            let result = values.storage(8);
            values.required(result)
        })
    }
    parent(system, construct)?;
    let base = Rc::new(base);
    parent(system, construct)?;
    let fields = Rc::new(fields);
    let digits = prepare_native_values(system, construct, &mut |values| {
        let result = assignments.next_funded(values);
        values.required(result)
    })?;
    let Some(digits) = digits else {
        return Ok(None);
    };
    let Some(values) = choices(&fields, digits, &access)? else {
        return Ok(None);
    };
    prepare_native_values(system, construct, &mut |admission| {
        for _ in 0..2 {
            let result = admission.work(1);
            admission.required(result)?;
            let result = admission.storage(8);
            admission.required(result)?;
        }
        Ok(())
    })?;
    let recipe = Recipe {
        base: Rc::clone(&base),
        fields: Rc::clone(&fields),
        values,
    };
    let Some(first) = recipe.materialize_using(&assignment::Funded { system, construct })? else {
        return Ok(None);
    };
    #[cfg(feature = "test-support")]
    let _ = system.generated_initial.try_update(
        std::sync::atomic::Ordering::Relaxed,
        std::sync::atomic::Ordering::Relaxed,
        |count| Some(count.saturating_add(1)),
    );
    let original = system
        .initial_base
        .first()
        .ok_or_else(|| super::super::walk::stop(super::super::BROKEN))?;
    prepare_native_values(system, construct, &mut |values| {
        values
            .budget
            .adopt_constructed_state(original.state(), first.state())
    })?;
    Ok(Some(first))
}
