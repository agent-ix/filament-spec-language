// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original field-domain preparation, with the same native construction owner.

use super::super::walk::{prepare_native_values, DiagnosticValueConstructor};
use super::{Domain, Field, ModelSimState, ModelSystem};
use crate::simulation::expansion::ExpansionStop;
use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, ValueType};
use fsl_semantics::model::state::StateField;
use ix_trace_rs::implements;

trait Access {
    type Error;
    fn visit(&self) -> Result<(), Self::Error>;
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        row: &DeclarationKey,
        object: &str,
    ) -> Result<Option<ObjectReference>, Self::Error>;
    fn push_reference(
        &self,
        references: &mut Vec<ObjectReference>,
        reference: ObjectReference,
    ) -> Result<(), Self::Error>;
    fn field_lookup(
        &self,
        system: &ModelSystem<'_>,
        row: &DeclarationKey,
    ) -> Result<(), Self::Error>;
    fn value_type(&self, field: &StateField) -> Result<ValueType, Self::Error>;
    fn domain(
        &self,
        system: &ModelSystem<'_>,
        value_type: &ValueType,
        references: &[ObjectReference],
    ) -> Result<Option<Domain>, Self::Error>;
    fn field(
        &self,
        fields: &mut Vec<Field>,
        population: &DeclarationKey,
        object: &str,
        field: &StateField,
        values: Domain,
    ) -> Result<(), Self::Error>;
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error>;
}
struct Plain;
impl Access for Plain {
    type Error = ExpansionStop;
    fn visit(&self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        row: &DeclarationKey,
        object: &str,
    ) -> Result<Option<ObjectReference>, Self::Error> {
        Ok(system.model.object_reference(row, object).ok())
    }
    fn push_reference(
        &self,
        references: &mut Vec<ObjectReference>,
        reference: ObjectReference,
    ) -> Result<(), Self::Error> {
        references.push(reference);
        Ok(())
    }
    fn field_lookup(&self, _: &ModelSystem<'_>, _: &DeclarationKey) -> Result<(), Self::Error> {
        Ok(())
    }
    fn value_type(&self, field: &StateField) -> Result<ValueType, Self::Error> {
        Ok(if field.optional {
            ValueType::option(field.value_type.clone())
        } else {
            field.value_type.clone()
        })
    }
    #[implements("FR-120-AC-37", "FR-752-AC-12")]
    fn domain(
        &self,
        system: &ModelSystem<'_>,
        value_type: &ValueType,
        references: &[ObjectReference],
    ) -> Result<Option<Domain>, Self::Error> {
        system.value_domain(value_type, references)
    }
    fn field(
        &self,
        fields: &mut Vec<Field>,
        population: &DeclarationKey,
        object: &str,
        field: &StateField,
        values: Domain,
    ) -> Result<(), Self::Error> {
        fields.push(Field {
            population: population.clone(),
            object: object.to_owned(),
            field: field.key.clone(),
            optional: field.optional,
            values,
        });
        Ok(())
    }
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        Ok(original.clone())
    }
}
#[implements("FR-226-AC-13")]
fn prepared_using<A: Access>(
    system: &ModelSystem<'_>,
    access: &A,
) -> Result<Option<(ModelSimState, Vec<Field>)>, A::Error> {
    access.visit()?;
    let Some(base) = system.initial_base.first() else {
        return Ok(None);
    };
    let mut fields = Vec::new();
    let mut references = Vec::new();
    access.visit()?;
    let mut populations = base.state().populations.values();
    loop {
        access.visit()?;
        let Some(objects) = populations.next() else {
            break;
        };
        access.visit()?;
        let mut objects = objects.iter();
        loop {
            access.visit()?;
            let Some((key, object)) = objects.next() else {
                break;
            };
            if let Some(reference) = access.reference(system, &object.type_identity, key)? {
                access.push_reference(&mut references, reference)?;
            }
        }
    }
    access.visit()?;
    let mut populations = base.state().populations.iter();
    loop {
        access.visit()?;
        let Some((population, objects)) = populations.next() else {
            break;
        };
        access.visit()?;
        let mut objects = objects.iter();
        loop {
            access.visit()?;
            let Some((object, row)) = objects.next() else {
                break;
            };
            access.field_lookup(system, &row.type_identity)?;
            let Some(declared) = system.fields.get(&row.type_identity) else {
                continue;
            };
            access.visit()?;
            let mut declared = declared.iter();
            loop {
                access.visit()?;
                let Some(field) = declared.next() else {
                    break;
                };
                let value_type = access.value_type(field)?;
                let Some(values) = access.domain(system, &value_type, &references)? else {
                    return Ok(None);
                };
                access.field(&mut fields, population, object, field, values)?;
            }
        }
    }
    Ok(Some((access.copy(base)?, fields)))
}
#[implements("FR-120-AC-37")]
pub(super) fn ordinary(
    system: &ModelSystem<'_>,
) -> Result<Option<(ModelSimState, Vec<Field>)>, ExpansionStop> {
    prepared_using(system, &Plain)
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
    fn reference(
        &self,
        system: &ModelSystem<'_>,
        row: &DeclarationKey,
        object: &str,
    ) -> Result<Option<ObjectReference>, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let result = values.object_reference(&system.model, row, object);
            match values.stopped.take() {
                Some(error) => Err(error),
                None => Ok(result),
            }
        })
    }
    #[implements("FR-226-AC-13")]
    fn push_reference(
        &self,
        references: &mut Vec<ObjectReference>,
        reference: ObjectReference,
    ) -> Result<(), Self::Error> {
        let mut reference = Some(reference);
        prepare_native_values(self.system, self.construct, &mut |values| {
            let ready = reference.take().ok_or_else(|| {
                super::super::ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                ))
            })?;
            let result = values.push(references, ready);
            values.required(result)
        })
    }
    #[implements("FR-226-AC-13")]
    fn field_lookup(
        &self,
        system: &ModelSystem<'_>,
        row: &DeclarationKey,
    ) -> Result<(), Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            let result = values.work(1);
            values.required(result)?;
            let mut keys = system.fields.keys();
            loop {
                let result = values.work(1);
                values.required(result)?;
                let Some(key) = keys.next() else {
                    break;
                };
                let bytes = row
                    .package
                    .len()
                    .checked_add(row.node.len())
                    .and_then(|n| n.checked_add(key.package.len()))
                    .and_then(|n| n.checked_add(key.node.len()))
                    .and_then(|n| n.checked_add(2))
                    .ok_or(super::super::ModelKeyError::SizeOverflow)?;
                let result = values.work(
                    u64::try_from(bytes).map_err(|_| super::super::ModelKeyError::SizeOverflow)?,
                );
                values.required(result)?;
            }
            Ok(())
        })
    }
    #[implements("FR-226-AC-13")]
    fn value_type(&self, field: &StateField) -> Result<ValueType, Self::Error> {
        use super::super::{ModelKeyError, ModelKeyExpansionError};
        prepare_native_values(self.system, self.construct, &mut |values| {
            if field.optional {
                let payload = values.budget.construct_type_arc(&mut |budget| {
                    fsl_foundation::budget::admit_exact_type_copy(
                        &field.value_type,
                        budget,
                        &mut || ModelKeyExpansionError::Key(ModelKeyError::Denied),
                        &mut || ModelKeyExpansionError::Key(ModelKeyError::SizeOverflow),
                    )?;
                    budget.work(1).map_err(|_| ModelKeyError::Denied)?;
                    budget.reserve(256).map_err(|_| ModelKeyError::Denied)?;
                    budget.reserve(8).map_err(|_| ModelKeyError::Denied)?;
                    let ValueType::Option(payload) = ValueType::option(field.value_type.clone())
                    else {
                        return Err(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                            super::super::BROKEN,
                        )));
                    };
                    Ok(payload)
                })?;
                Ok(ValueType::Option(payload))
            } else {
                fsl_foundation::budget::admit_exact_type_copy(
                    &field.value_type,
                    values.budget,
                    &mut || ModelKeyExpansionError::Key(ModelKeyError::Denied),
                    &mut || ModelKeyExpansionError::Key(ModelKeyError::SizeOverflow),
                )?;
                Ok(field.value_type.clone())
            }
        })
    }
    #[implements("FR-226-AC-13")]
    fn domain(
        &self,
        system: &ModelSystem<'_>,
        value_type: &ValueType,
        references: &[ObjectReference],
    ) -> Result<Option<Domain>, Self::Error> {
        let clocks = system
            .clock_reference_values_with_constructor(value_type, None, self.construct, None)?
            .ok_or_else(|| super::super::walk::stop(super::super::BROKEN))?;
        let fund = |bytes, work| super::super::walk::fund_reference_origins(system, bytes, work);
        let input = super::super::domain::ReferenceDomains::unattributed_with_funding(
            references, &clocks, &fund,
        );
        let bits = match system
            .max_value_bits
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            0 => None,
            bits => Some(bits),
        };
        let domain = Domain::of_attributed(
            value_type,
            &input,
            system.types,
            &system.record_orders,
            bits,
            self.construct,
            &|cause| super::super::walk::record_scalar_stop(system, None, cause),
            &super::super::walk::Walk::origin_failure,
        )?
        .ok_or_else(|| super::super::walk::stop(super::super::BROKEN))?;
        Ok(Some(domain))
    }
    #[implements("FR-226-AC-13")]
    fn field(
        &self,
        fields: &mut Vec<Field>,
        population: &DeclarationKey,
        object: &str,
        field: &StateField,
        values: Domain,
    ) -> Result<(), Self::Error> {
        let mut domain = Some(values);
        prepare_native_values(self.system, self.construct, &mut |admission| {
            for text in [
                &population.package[..],
                &population.node[..],
                object,
                &field.key.package[..],
                &field.key.node[..],
            ] {
                let result = admission.text_room(text);
                admission.required(result)?;
            }
            let values = domain.take().ok_or_else(|| {
                super::super::ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                ))
            })?;
            let ready = Field {
                population: population.clone(),
                object: object.to_owned(),
                field: field.key.clone(),
                optional: field.optional,
                values,
            };
            let result = admission.push(fields, ready);
            admission.required(result)
        })
    }
    #[implements("FR-226-AC-13")]
    fn copy(&self, original: &ModelSimState) -> Result<ModelSimState, Self::Error> {
        prepare_native_values(self.system, self.construct, &mut |values| {
            values.budget.retain_state_inputs(original.state())?;
            original.clone_initial_with_values(values)
        })
    }
}
#[implements("FR-226-AC-13")]
pub(super) fn funded(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Option<(ModelSimState, Vec<Field>)>, ExpansionStop> {
    prepared_using(system, &Funded { system, construct })
}
