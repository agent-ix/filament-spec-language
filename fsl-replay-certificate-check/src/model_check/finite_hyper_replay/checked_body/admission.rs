// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned admission of finite projections against the owning checked graph.

use ix_trace_rs::implements;

use super::slot_admission;
use filament_eval::CallFailure;
use filament_eval::Exec;
use filament_exact::{FieldValue, Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::EnvironmentError;
use filament_semantic_value::declaration::TypeEnvironment;
use fsl_semantics::model::object_environment::ObjectEnvironment;

#[implements("FR-049-AC-2", "FR-049-AC-3")]
pub(super) fn admit_arguments(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    exec: &Exec<'_>,
) -> Result<(), CallFailure> {
    if let Some(cause) = exec.bounds().cancel().cause() {
        return Err(CallFailure::Cancelled(cause));
    }
    admit_argument_values(parameters, arguments, objects, types, exec)?;
    // FR-049-AC-2: the object environment is caller input too, admitted
    // whole against the package's own declarations before any evaluation. A
    // cancellation during it names the position after the last argument.
    slot_admission::admit_objects(objects, types, exec, parameters.len())
}

#[implements("FR-049-AC-2", "FR-049-AC-3")]
pub(super) fn admit_argument_values(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    exec: &Exec<'_>,
) -> Result<(), CallFailure> {
    if parameters.len() != arguments.len() {
        return Err(InputRefusal::Arity {
            declared: parameters.len(),
            supplied: arguments.len(),
        }
        .into());
    }
    for (parameter, ((_, value_type), argument)) in parameters.iter().zip(arguments).enumerate() {
        // FR-089-AC-6: kernel `ValueType::admits` refuses every
        // `(Population, Population)` pair outright -- the declared-maximum
        // comparison is this FSL-layer check (FR-089-AC-5), not a
        // generic-admission side effect. `Population<T>[N]` is reachable
        // only as a bare parameter type (FR-153's own restriction), so this
        // is the one call site that needs to special-case it: every other
        // parameter type still goes through kernel `admits()` unchanged.
        if let (ValueType::Population(maximum), Value::Population(population_id)) =
            (value_type, argument)
        {
            let resolved = objects
                .resolve_population(population_id.clone())
                .is_some_and(|binding| binding.declared_maximum() == *maximum);
            if !resolved {
                return Err(InputRefusal::WrongValueKind { parameter }.into());
            }
        } else {
            let member =
                types
                    .admits(value_type, argument, exec.bounds(), exec.builder())
                    .map_err(|error| match error {
                        EnvironmentError::Stopped(stop) => CallFailure::Storage { parameter, stop },
                        EnvironmentError::Failure(failure) => CallFailure::Body(Box::new(
                            filament_eval::BodyFailure::FsvEnvironment { failure },
                        )),
                    })?;
            if !member {
                return Err(InputRefusal::WrongValueKind { parameter }.into());
            }
        }
        let mut pending = vec![argument];
        while let Some(value) = pending.pop() {
            if let Some(cause) = exec.bounds().cancel().cause() {
                return Err(CallFailure::Cancelled(cause));
            }
            match value {
                Value::Reference(reference) => {
                    if !objects.references_are_unresolved()
                        && !objects.objects().contains(reference)
                    {
                        return Err(InputRefusal::DanglingReference { parameter }.into());
                    }
                }
                Value::Option(option) => pending.extend(option.payload()),
                Value::Composite(composite) => {
                    pending.extend(composite.slots().iter().filter_map(|slot| match slot {
                        FieldValue::Present(value) => Some(value),
                        FieldValue::Absent | FieldValue::Null => None,
                    }));
                }
                Value::Collection(collection) => pending.extend(collection.elements()),
                Value::Map(map) => {
                    let Some(entries) =
                        super::maps::ordered_entries(map, exec.bounds(), exec.builder())
                            .map_err(|stop| CallFailure::Storage { parameter, stop })?
                    else {
                        return Err(CallFailure::Fault(InternalFault::new(
                            "FR-650",
                            "admitted-map-key-has-canonical-order",
                        )));
                    };
                    pending.extend(entries.into_iter().rev().map(|(_, value)| value));
                }
                Value::Union(union) => pending.extend(union.payload()),
                Value::Boolean(_)
                | Value::Integer(_)
                | Value::Rational(_)
                | Value::Decimal(_)
                | Value::Float(_)
                | Value::Quantity(_)
                | Value::String(_)
                | Value::Text(_)
                | Value::Bytes(_)
                | Value::JsonObject(_)
                | Value::Enum(_)
                | Value::ClockReference(_)
                | Value::Population(_)
                | Value::UnavailableSequenceOccurrence
                | Value::Uuid(_)
                | Value::Timestamp(_) => {}
            }
        }
    }
    Ok(())
}
