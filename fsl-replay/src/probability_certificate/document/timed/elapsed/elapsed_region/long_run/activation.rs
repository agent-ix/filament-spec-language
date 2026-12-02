// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original on-each context at actual source observations only.

use super::{unavailable, Budget, Error, Frame};
use crate::ActivationPhase;
use filament_exact::{ObjectReference, Value, ValueType};
use fsl_eval::simulation::model::{ModelSystem, PredicateReading, TimedSystem};
use fsl_semantics::check::{CheckedProbabilisticClaim, ClaimActivation, ProbForm, Weighting};
use ix_trace_rs::implements;

/// Resolve through the original ModelSystem instance owner. The original
/// NoInitial/NoInstance outcome is retained instead of inventing a binding.
#[implements("FR-125-AC-9", "FR-875-AC-9", "FR-921-AC-33")]
pub(super) fn references(
    system: &ModelSystem<'_>,
    value_type: &ValueType,
    budget: &mut Budget<'_>,
) -> Result<Vec<ObjectReference>, Error> {
    let ValueType::Reference(object) = value_type else {
        return Err(
            crate::probability_certificate::ExactProbabilityGraphError::UnsupportedBinding.into(),
        );
    };
    budget.work(1)?;
    let instances = system
        .claim_instances(value_type)
        .map_err(|error| match error {
            fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                crate::probability_certificate::instance_graph_error(error)
            }
            fsl_eval::simulation::model::NoClaimInstances::NoInitialState => {
                crate::probability_certificate::ExactProbabilityGraphError::NoInitialState
            }
            fsl_eval::simulation::model::NoClaimInstances::NoInstance => {
                crate::probability_certificate::ExactProbabilityGraphError::NoInstance
            }
        })?;
    // Native identity staging must additionally use the shared admitted
    // source-metadata owner; this does not claim the unresolved primitive
    // metadata allocation is made bounded by an output-size reservation.
    budget.retain(
        instances
            .as_slice()
            .len()
            .saturating_mul(std::mem::size_of::<ObjectReference>()),
    )?;
    let mut references = Vec::with_capacity(instances.as_slice().len());
    for instance in instances.as_slice() {
        budget.work(1)?;
        references.push(
            system
                .written_reference(object.clone(), instance)
                .map_err(|_| {
                    crate::probability_certificate::ExactProbabilityGraphError::ExpansionRefused
                })?,
        );
    }
    Ok(references)
}

/// Waiting is the sole inactive key sentinel. The first original actual
/// position whose guard holds switches permanently to Active and reads P at
/// that same physical position. Calling this on wait/draw/dispatch is forbidden
/// by the stage graph: those transitions copy the context unchanged.
#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
pub(super) fn observation(
    frame: &Frame,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    over: Option<&ObjectReference>,
    current: Option<&(ObjectReference, ActivationPhase)>,
    scale: u64,
    budget: &mut Budget<'_>,
) -> Result<(Option<(ObjectReference, ActivationPhase)>, bool), Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form
    else {
        return Err(Error::ObjectiveMismatch);
    };
    let next = match (&claim.activation, current) {
        (ClaimActivation::Origin, None) => None,
        (ClaimActivation::Each { .. }, Some((instance, phase))) => {
            let active = match phase {
                ActivationPhase::Active => true,
                ActivationPhase::Waiting => {
                    match claim.activation.guard() {
                        None => true,
                        Some(guard) => {
                            budget.work(1)?;
                            budget.retain(std::mem::size_of::<Value>())?;
                            let reading = timed.system().state_predicates_bound_with_cancel(
                                &frame.state,
                                &[(&guard, over, vec![Value::Reference(instance.clone())])],
                                budget.cancel,
                            );
                            // Prefer the original typed cancellation outcome
                            // when the native evaluation stopped for this cancel.
                            budget.work(0)?;
                            let mut reading = reading.map_err(|stop| {
                                Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
                            })?;
                            match reading.pop().ok_or_else(unavailable)? {
                                PredicateReading::True => true,
                                PredicateReading::False => false,
                                PredicateReading::Undefined { cause, .. } => {
                                    return Err(Error::UndefinedPredicate(cause))
                                }
                                PredicateReading::Refused(cause) => {
                                    return Err(Error::Build(Box::new(
                                        crate::ExactProbBuildIssue::Predicate(cause),
                                    )))
                                }
                            }
                        }
                    }
                }
            };
            Some((
                instance.clone(),
                if active {
                    ActivationPhase::Active
                } else {
                    ActivationPhase::Waiting
                },
            ))
        }
        _ => return Err(unavailable()),
    };
    if next
        .as_ref()
        .is_some_and(|(_, phase)| *phase == ActivationPhase::Waiting)
    {
        return Ok((next, false));
    }
    let point = frame.physical(timed, scale, budget)?;
    let arguments = next
        .as_ref()
        .map(|(instance, _)| vec![Value::Reference(instance.clone())])
        .unwrap_or_default();
    budget.work(1)?;
    budget.retain(arguments.len().saturating_mul(std::mem::size_of::<Value>()))?;
    let reading = timed.claim_readings_bound_with_cancel(
        &point,
        &[(predicate, over, arguments)],
        budget.cancel,
    );
    budget.work(0)?;
    let mut reading = reading
        .map_err(|stop| Error::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop))))?;
    let held = match reading.pop().ok_or_else(unavailable)?.at(point.clocks()) {
        PredicateReading::True => true,
        PredicateReading::False => false,
        PredicateReading::Undefined { cause, .. } => return Err(Error::UndefinedPredicate(cause)),
        PredicateReading::Refused(cause) => {
            return Err(Error::Build(Box::new(
                crate::ExactProbBuildIssue::Predicate(cause),
            )))
        }
    };
    Ok((next, held))
}
