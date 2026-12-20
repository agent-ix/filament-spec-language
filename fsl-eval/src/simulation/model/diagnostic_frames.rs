// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow original diagnostic observations; admit each real owned call binding.

pub(super) mod clause_set;

use filament_exact::{NodeKey, ObjectReference, Value};
use fsl_semantics::model::object_environment::ReferenceOrigins;
use fsl_semantics::model::observation::{
    AdmissionUsage, AdmittedObservations, AdmittedValueOrigins, Observation,
    OperationContractObservations, SelfKind,
};
use ix_trace_rs::implements;

use super::domain::values::Values;
use super::walk::{Row, Walk};
use super::{ClauseInfo, ModelKeyExpansionError};
use crate::simulation::ExpansionStop;

/// This owns exactly the invocation bindings the old state-clause shell owned;
/// it borrows the SAME original O instead of cloning its maps for each clause.
/// The value/origin metadata is not flattened or reconstructed from a value.
pub(super) fn pre_observations<'observation>(
    walk: &'observation Walk<'_, '_, '_>,
    clause: &ClauseInfo,
    row: &Row,
    arguments: &[(String, Value)],
    self_population: Option<&NodeKey>,
    value_origins: AdmittedValueOrigins,
) -> Result<AdmittedObservations<&'observation Observation>, ExpansionStop> {
    let (identity, receiver, parameters, population) =
        walk.prepare_native_values(&mut |values| {
            let admitted = values.node_copy_room(&clause.identity);
            values.required(admitted)?;
            let identity = clause.identity.clone();
            let receiver = values.reference_copy(&row.reference);
            let receiver = values.required(receiver)?;
            let parameters = copied_parameters(values, arguments)?;
            let population = copied_node(values, self_population)?;
            Ok((identity, receiver, parameters, population))
        })?;
    Ok(AdmittedObservations {
        usage: AdmissionUsage::default(),
        clause: identity,
        current: None,
        pre: Some(walk.observation.as_ref()),
        post: None,
        self_object: receiver,
        self_population: population,
        invocation: None,
        self_kind: SelfKind::Object,
        receiver_pre: None,
        receiver_post: None,
        parameters,
        value_origins,
        result: None,
        created: Vec::new(),
        deleted: Vec::new(),
    })
}

/// Both operation-clause groups retain their actual pre/post observation
/// authority by borrow. Arguments/results still use the original native copy
/// contract, after the common constructor's admission, with no new meter.
pub(super) fn operation_observations<'observation>(
    walk: &Walk<'_, '_, '_>,
    observations: (&'observation Observation, &'observation Observation),
    receiver: &ObjectReference,
    arguments: &[(String, Value)],
    result: Option<&Value>,
    self_population: Option<&NodeKey>,
    value_origins: AdmittedValueOrigins,
) -> Result<OperationContractObservations<&'observation Observation>, ExpansionStop> {
    let (pre, post) = observations;
    let (receiver, parameters, result, population) = walk.prepare_native_values(&mut |values| {
        let receiver = values.reference_copy(receiver);
        let receiver = values.required(receiver)?;
        let parameters = copied_parameters(values, arguments)?;
        let result = result
            .map(|value| {
                let copy = values.copied_value(value);
                values.required(copy)
            })
            .transpose()?;
        let population = copied_node(values, self_population)?;
        Ok((receiver, parameters, result, population))
    })?;
    Ok(OperationContractObservations {
        pre,
        post,
        self_reference: receiver,
        self_population: population,
        parameters,
        result,
        value_origins,
    })
}

#[implements("FR-226-AC-13")]
pub(super) fn post_observations<'observation>(
    walk: &'observation Walk<'_, '_, '_>,
    clause: &ClauseInfo,
    row: &Row,
    arguments: &[(String, Value)],
    self_population: Option<&NodeKey>,
    value_origins: AdmittedValueOrigins,
    post: (
        &'observation Observation,
        Option<&Value>,
        &super::StepEffect,
    ),
) -> Result<AdmittedObservations<&'observation Observation>, ExpansionStop> {
    let (post, result, effect) = post;
    let mut observations =
        pre_observations(walk, clause, row, arguments, self_population, value_origins)?;
    let (result, created, deleted) = walk.prepare_native_values(&mut |values| {
        let result = result
            .map(|value| {
                let copied = values.copied_value(value);
                values.required(copied)
            })
            .transpose()?;
        let mut copied_references = |original: &[ObjectReference]| {
            let copied = values.capacity(original.len());
            let mut copied = values.required(copied)?;
            for reference in original {
                let reference = values.reference_copy(reference);
                {
                    let ready = values.required(reference)?;
                    let initialized = values.push(&mut copied, ready);
                    values.required(initialized)?;
                };
            }
            Ok::<_, ModelKeyExpansionError>(copied)
        };
        Ok((
            result,
            copied_references(&effect.created)?,
            copied_references(&effect.deleted)?,
        ))
    })?;
    observations.post = Some(post);
    observations.result = result;
    observations.created = created;
    observations.deleted = deleted;
    Ok(observations)
}

#[implements("FR-226-AC-13")]
fn copied_parameters(
    values: &mut Values<'_>,
    original: &[(String, Value)],
) -> Result<Vec<(String, Value)>, ModelKeyExpansionError> {
    let parameters = values.capacity(original.len());
    let mut parameters = values.required(parameters)?;
    for (name, value) in original {
        let name = values.text(name);
        let name = values.required(name)?;
        let value = values.copied_value(value);
        let value = values.required(value)?;
        {
            let ready = (name, value);
            let initialized = values.push(&mut parameters, ready);
            values.required(initialized)?;
        };
    }
    Ok(parameters)
}

fn copied_node(
    values: &mut Values<'_>,
    original: Option<&NodeKey>,
) -> Result<Option<NodeKey>, ModelKeyExpansionError> {
    original
        .map(|original| {
            let admitted = values.node_copy_room(original);
            values.required(admitted)?;
            Ok(original.clone())
        })
        .transpose()
}

/// Copy the real runtime root bindings once, under the original constructor,
/// before passing them by move to the original native Machine. Self's origin
/// is constructed outside that unique value-constructor loan, so the SAME
/// arena/retention owner is never re-entered through a RefCell callback.
pub(super) fn operation_frame<O: std::borrow::Borrow<Observation>>(
    walk: &Walk<'_, '_, '_>,
    observations: &OperationContractObservations<O>,
    has_result: bool,
    slots: usize,
) -> Result<fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>, ExpansionStop> {
    binding_frame(
        walk,
        observations,
        has_result,
        slots,
        observations
            .parameters
            .iter()
            .map(|(name, _)| name.as_str()),
    )
}

/// State clauses bind the original declaration's selected names, rather than
/// assuming the observation's operation arguments have the same slice order.
pub(super) fn state_frame<'name, O: std::borrow::Borrow<Observation>>(
    walk: &Walk<'_, '_, '_>,
    observations: &AdmittedObservations<O>,
    has_result: bool,
    slots: usize,
    parameters: impl ExactSizeIterator<Item = &'name str>,
) -> Result<fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>, ExpansionStop> {
    binding_frame(walk, observations, has_result, slots, parameters)
}

/// Borrow the two existing native observation carriers through their common
/// binding contract; no value, observation or origin view is manufactured.
trait NativeBindings {
    fn receiver(&self) -> &ObjectReference;
    fn population(&self) -> Option<&NodeKey>;
    fn parameters(&self) -> &[(String, Value)];
    fn result(&self) -> Option<&Value>;
    fn origins(&self) -> &AdmittedValueOrigins;
}

impl<O> NativeBindings for OperationContractObservations<O> {
    fn receiver(&self) -> &ObjectReference {
        &self.self_reference
    }
    fn population(&self) -> Option<&NodeKey> {
        self.self_population.as_ref()
    }
    fn parameters(&self) -> &[(String, Value)] {
        &self.parameters
    }
    fn result(&self) -> Option<&Value> {
        self.result.as_ref()
    }
    fn origins(&self) -> &AdmittedValueOrigins {
        &self.value_origins
    }
}
impl<O> NativeBindings for AdmittedObservations<O> {
    fn receiver(&self) -> &ObjectReference {
        &self.self_object
    }
    fn population(&self) -> Option<&NodeKey> {
        self.self_population.as_ref()
    }
    fn parameters(&self) -> &[(String, Value)] {
        &self.parameters
    }
    fn result(&self) -> Option<&Value> {
        self.result.as_ref()
    }
    fn origins(&self) -> &AdmittedValueOrigins {
        &self.value_origins
    }
}

#[implements("FR-226-AC-13")]
fn binding_frame<'name>(
    walk: &Walk<'_, '_, '_>,
    observations: &impl NativeBindings,
    has_result: bool,
    slots: usize,
    parameters: impl ExactSizeIterator<Item = &'name str>,
) -> Result<fsl_foundation::diagnostic::ProtocolFrame<ReferenceOrigins>, ExpansionStop> {
    let receiver_origin = observations
        .population()
        .map(|population| {
            let construct = walk
                .diagnostic_receiver_origin
                .ok_or_else(|| super::walk::stop(super::BROKEN))?;
            construct(population)
        })
        .transpose()?
        .unwrap_or_default();
    let mut receiver_origin = Some(receiver_origin);
    let count = parameters
        .len()
        .checked_add(1)
        .and_then(|count| count.checked_add(usize::from(has_result)))
        .ok_or_else(|| super::walk::stop(super::EXHAUSTED))?;
    let slots = slots.max(count);
    let mut parameters = Some(parameters);
    walk.prepare_native_values(&mut |values| {
        let frame = values.capacity(slots);
        let mut frame = values.required(frame)?;
        let origins = values.capacity(slots);
        let mut origins = values.required(origins)?;
        let receiver = values.reference_copy(observations.receiver());
        {
            let ready = Some(Value::Reference(values.required(receiver)?));
            let initialized = values.push(&mut frame, ready);
            values.required(initialized)?;
        };
        {
            let ready = receiver_origin.take().ok_or_else(|| {
                ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
            })?;
            let initialized = values.push(&mut origins, ready);
            values.required(initialized)?;
        };
        if has_result {
            let result = observations.result().ok_or_else(|| {
                walk.record_scalar_stop(fsl_foundation::budget::DiagnosticStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S6a",
                        "postcondition-result-missing",
                    ),
                ));
                ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
            })?;
            let copy = values.copied_value(result);
            {
                let ready = Some(values.required(copy)?);
                let initialized = values.push(&mut frame, ready);
                values.required(initialized)?;
            };
            {
                let ready = clone_origins(values, &observations.origins().result)?;
                let initialized = values.push(&mut origins, ready);
                values.required(initialized)?;
            };
        }
        let parameters = parameters
            .take()
            .ok_or_else(|| ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN)))?;
        for parameter in parameters {
            let mut admitted = None;
            for (name, value) in observations.parameters() {
                text_comparison(values, parameter, name)?;
                if name == parameter {
                    admitted = Some(value);
                    break;
                }
            }
            let admitted = admitted.ok_or_else(|| {
                walk.record_scalar_stop(fsl_foundation::budget::DiagnosticStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "S6a",
                        "clause-parameter-not-admitted",
                    ),
                ));
                ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
            })?;
            let copy = values.copied_value(admitted);
            {
                let ready = Some(values.required(copy)?);
                let initialized = values.push(&mut frame, ready);
                values.required(initialized)?;
            };
            let mut original = None;
            for (name, origins) in &observations.origins().parameters {
                text_comparison(values, parameter, name)?;
                if name == parameter {
                    original = Some(origins);
                    break;
                }
            }
            {
                let ready = match original {
                    Some(original) => clone_origins(values, original)?,
                    None => ReferenceOrigins::default(),
                };
                let initialized = values.push(&mut origins, ready);
                values.required(initialized)?;
            };
        }
        while frame.len() < slots {
            let initialized = values.push(&mut frame, None);
            values.required(initialized)?;
        }
        while origins.len() < slots {
            let ready = ReferenceOrigins::default();
            let initialized = values.push(&mut origins, ready);
            values.required(initialized)?;
        }
        Ok(fsl_foundation::diagnostic::ProtocolFrame {
            frame,
            reference_origins: origins,
            unavailable: Default::default(),
            binder_slots: Default::default(),
        })
    })
}

fn text_comparison(
    values: &mut Values<'_>,
    left: &str,
    right: &str,
) -> Result<(), ModelKeyExpansionError> {
    let units = left
        .len()
        .checked_add(right.len())
        .and_then(|units| units.checked_add(1))
        .and_then(|units| u64::try_from(units).ok())
        .ok_or(super::ModelKeyError::SizeOverflow)?;
    let work = values.poll();
    values.required(work)
}

pub(super) fn copied_origins(
    walk: &Walk<'_, '_, '_>,
    original: &AdmittedValueOrigins,
) -> Result<AdmittedValueOrigins, ExpansionStop> {
    walk.prepare_native_values(&mut |values| {
        // A copy shares the original origin backings; it owns only its
        // handles and its parameter-name index, reserved before it grows.
        let room = values.storage(std::mem::size_of::<AdmittedValueOrigins>());
        values.required(room)?;
        for name in original.parameters.keys() {
            let entry = name
                .len()
                .checked_add(std::mem::size_of::<(String, ReferenceOrigins)>())
                .ok_or(super::ModelKeyError::SizeOverflow)?;
            let room = values.storage(entry);
            values.required(room)?;
        }
        Ok(original.clone())
    })
}

pub(super) fn clone_origins(
    values: &mut Values<'_>,
    original: &ReferenceOrigins,
) -> Result<ReferenceOrigins, ModelKeyExpansionError> {
    // A copy shares the original origin backing; it owns only its handle.
    let room = values.storage(std::mem::size_of::<ReferenceOrigins>());
    values.required(room)?;
    Ok(original.clone())
}
