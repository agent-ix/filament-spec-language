// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original materialization/write order, shared without another evaluator.

use super::super::walk::{prepare_native_values, DiagnosticValueConstructor};
use super::super::{ModelKeyError, ModelSystem};
use super::{Field, ModelSimState};
use crate::simulation::expansion::ExpansionStop;
use filament_exact::Value;
use ix_trace_rs::implements;
use std::convert::Infallible;

pub(super) trait Access {
    type Error;
    fn visit(&self) -> Result<(), Self::Error>;
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error>;
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error>;
    fn exists(&self, state: &ModelSimState, field: &Field) -> Result<bool, Self::Error>;
    fn payload(&self, value: &Value) -> Result<Value, Self::Error>;
    fn write(
        &self,
        state: &mut ModelSimState,
        field: &Field,
        value: Value,
    ) -> Result<Option<()>, Self::Error>;
}
pub(super) struct Plain;
impl Access for Plain {
    type Error = Infallible;
    fn visit(&self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        Ok(original.clone())
    }
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        state.reset_key_memo();
        Ok(())
    }
    fn exists(&self, state: &ModelSimState, field: &Field) -> Result<bool, Self::Error> {
        Ok(state
            .state()
            .populations
            .get(&field.population)
            .is_some_and(|objects| objects.contains_key(field.object.as_str())))
    }
    fn payload(&self, value: &Value) -> Result<Value, Self::Error> {
        Ok(value.clone())
    }
    fn write(
        &self,
        state: &mut ModelSimState,
        field: &Field,
        value: Value,
    ) -> Result<Option<()>, Self::Error> {
        Ok(state.write_field(&field.population, &field.object, &field.field, Some(value)))
    }
}
#[implements("FR-226-AC-13")]
pub(super) fn assign<A: Access>(
    state: &mut ModelSimState,
    field: &Field,
    value: Value,
    access: &A,
) -> Result<Option<()>, A::Error> {
    access.reset(state)?;
    if !access.exists(state, field)? {
        return Ok(None);
    }
    if field.optional {
        let Value::Option(value) = value else {
            return Ok(None);
        };
        if let Some(value) = value.payload() {
            let value = access.payload(value)?;
            if access.write(state, field, value)?.is_none() {
                return Ok(None);
            }
        }
    } else if access.write(state, field, value)?.is_none() {
        return Ok(None);
    }
    Ok(Some(()))
}
pub(super) struct Funded<'borrow, 'model, 'constructor> {
    pub(super) system: &'borrow ModelSystem<'model>,
    pub(super) construct: &'borrow DiagnosticValueConstructor<'constructor>,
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
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            original.clone_initial_with_values(values)
        })
    }
    #[implements("FR-226-AC-13")]
    fn reset(&self, state: &mut ModelSimState) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            state.reset_key_memo_with_values(values)
        })
    }
    #[implements("FR-226-AC-13")]
    fn exists(&self, state: &ModelSimState, field: &Field) -> Result<bool, Self::Error> {
        state.initial_holder_exists(
            self.system,
            self.construct,
            &field.population,
            &field.object,
        )
    }
    #[implements("FR-226-AC-13")]
    fn payload(&self, value: &Value) -> Result<Value, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            values
                .budget
                .retain_value_input(value)
                .map_err(|_| ModelKeyError::Denied)?;
            Ok(value.clone())
        })
    }
    #[implements("FR-226-AC-13")]
    fn write(
        &self,
        state: &mut ModelSimState,
        field: &Field,
        value: Value,
    ) -> Result<Option<()>, Self::Error> {
        state.choose_field_with_constructor(
            self.system,
            self.construct,
            &field.population,
            &field.object,
            &field.field,
            || Ok(Some(Some(value))),
        )
    }
}
