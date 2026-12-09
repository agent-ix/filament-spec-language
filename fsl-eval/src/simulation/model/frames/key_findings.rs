// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller admission around the original native application identities and
//! undecided findings. Native validation remains in its original owner.

use ix_trace_rs::implements;

use filament_exact::{Cancel, Value};
use filament_semantic_value::model_transition::{ModelTransition, TransitionFundingRefusal};

use super::super::domain::values::Values;
use super::super::walk::{ContractFinding, Walk};
use super::super::{encode, ModelFinding, ModelKeyError, ModelKeyExpansionError};
#[cfg(test)]
use super::super::ClauseOutcome;
use super::{Application, ExpansionStop, Row};
use crate::simulation::StateKey;

#[implements("FR-226-AC-13")]
fn identity(
    walk: &Walk<'_, '_>,
) -> Result<filament_semantic_value::identity_limits::IdentityLimits, ExpansionStop> {
    walk.diagnostic_identity
        .ok_or_else(|| super::stop(super::BROKEN))
}

#[implements("FR-226-AC-13")]
fn cancel(admission: &mut Values<'_>) -> Result<Cancel, ModelKeyExpansionError> {
    // The temporary handle is a real separately retained reference to the
    // actual invocation token, never a default cancellation owner.
    let ready = admission.storage(8);
    admission.required(ready)?;
    admission
        .meter
        .cancel()
        .cloned()
        .ok_or_else(|| ModelKeyExpansionError::Expansion(super::stop(super::BROKEN)))
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn transition(
    walk: &Walk<'_, '_>,
    row: &Row,
    application: &Application,
    args: &[(String, Value)],
) -> Result<ModelTransition, ExpansionStop> {
    if walk.diagnostic_value_constructor.is_none() {
        return super::transition_of(row, application, args, walk.system.typing());
    }
    let identity = identity(walk)?;
    walk.prepare_native_values(&mut |admission| {
        let cancel = cancel(admission)?;
        let receiver = encode::bounded::reference_text(
            &row.reference,
            identity,
            &mut encode::SingleOwnerRunBudget::new(admission),
            &cancel,
        );
        if let Some(original) = admission.stopped.take() {
            return Err(original);
        }
        let receiver = receiver?;
        let arguments = admission.capacity(args.len());
        let mut arguments = admission.required(arguments)?;
        let mut values = args.iter();
        loop {
            let ready = admission.work(1);
            admission.required(ready)?;
            let Some((_, value)) = values.next() else {
                break;
            };
            let text = encode::bounded::value_text(
                value,
                walk.system.typing(),
                identity,
                &mut encode::SingleOwnerRunBudget::new(admission),
                &cancel,
            );
            if let Some(original) = admission.stopped.take() {
                return Err(original);
            }
            {
                let ready = text?;
                let initialized = admission.push(&mut arguments, ready);
                admission.required(initialized)?;
            };
        }
        let operation = admission.text(&application.text);
        let operation = admission.required(operation)?;
        // The original native checker asks this SAME construction owner
        // before each physical growth. Its callback is not a logical length
        // notification or a per-comparison work event.
        ModelTransition::new_with_funding(
            operation,
            Some(receiver),
            arguments,
            filament_canonical::Limits::new(identity.input_bytes),
            &mut |requested| {
                admission
                    .budget
                    .permit_allocation(requested)
                    .map_err(|_| ModelKeyExpansionError::Key(ModelKeyError::Denied))
            },
        )
        .map_err(transition_failure)
    })
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn transition_failure(
    original: TransitionFundingRefusal<ModelKeyExpansionError>,
) -> ModelKeyExpansionError {
    match original {
        TransitionFundingRefusal::Caller(original) => original,
        TransitionFundingRefusal::Invalid(original) => ModelKeyError::Transition(original).into(),
        TransitionFundingRefusal::Identity(original) => {
            ModelKeyError::TransitionIdentity(original).into()
        }
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn bytes(
    walk: &Walk<'_, '_>,
    transition: &ModelTransition,
) -> Result<Vec<u8>, ExpansionStop> {
    if walk.diagnostic_value_constructor.is_none() {
        return filament_canonical::to_vec(transition, super::text_limits())
            .map_err(|_| super::stop(super::BROKEN));
    }
    let identity = identity(walk)?;
    walk.prepare_native_values(&mut |admission| {
        let cancel = cancel(admission)?;
        let result = encode::bounded::transition_bytes(transition, identity, admission, &cancel);
        if let Some(original) = admission.stopped.take() {
            return Err(original);
        }
        result.map_err(Into::into)
    })
}

#[implements("FR-226-AC-13")]
fn copy_bytes(
    admission: &mut Values<'_>,
    original: &[u8],
) -> Result<Vec<u8>, ModelKeyExpansionError> {
    let copied = admission.capacity(original.len());
    let mut copied = admission.required(copied)?;
    let count = u64::try_from(original.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
    let ready = admission.work(count);
    admission.required(ready)?;
    let initialized = admission.room(&mut copied, original.len());
    admission.required(initialized)?;
    copied.extend_from_slice(original);
    Ok(copied)
}

#[implements("FR-226-AC-13")]
fn transition_copy(
    admission: &mut Values<'_>,
    original: &ModelTransition,
) -> Result<ModelTransition, ModelKeyExpansionError> {
    let ready = admission.text_room(original.operation());
    admission.required(ready)?;
    let ready = admission.work(1);
    admission.required(ready)?;
    if let Some(receiver) = original.receiver() {
        let ready = admission.text_room(receiver);
        admission.required(ready)?;
    }
    let slots = original
        .arguments()
        .len()
        .checked_mul(std::mem::size_of::<String>())
        .ok_or(ModelKeyError::SizeOverflow)?;
    let ready = admission.storage(slots);
    admission.required(ready)?;
    let mut arguments = original.arguments().iter();
    loop {
        let ready = admission.work(1);
        admission.required(ready)?;
        let Some(argument) = arguments.next() else {
            break;
        };
        let ready = admission.text_room(argument);
        admission.required(ready)?;
    }
    // Native Clone preserves its private parts; admitted logical storage
    // does not turn this original allocator contract into a fallible copy.
    Ok(original.clone())
}

/// Move the already-native evaluation into its original finding schema.
/// Diagnostic callers never construct the unused counterexample case.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn push(
    walk: &Walk<'_, '_>,
    contract: &mut Vec<ContractFinding>,
    transition: &ModelTransition,
    transition_bytes: &[u8],
    candidate: Option<&StateKey>,
    clause: String,
    evaluation: super::super::SharedClauseOutcome,
) -> Result<(), ExpansionStop> {
    let mut original = Some((clause, evaluation));
    walk.prepare_native_values(&mut |admission| {
        let capacity = admission.capacity_room(contract, 1);
        admission.required(capacity)?;
        let transition_bytes = copy_bytes(admission, transition_bytes)?;
        let candidate_bytes = candidate
            .map(|candidate| copy_bytes(admission, candidate.as_bytes()))
            .transpose()?;
        let candidate = candidate
            .map(|candidate| {
                let ready = admission.work(1);
                admission.required(ready)?;
                let ready = admission.storage(8);
                admission.required(ready)?;
                Ok::<_, ModelKeyExpansionError>(candidate.clone())
            })
            .transpose()?;
        let (clause, evaluation) = original
            .take()
            .ok_or_else(|| ModelKeyExpansionError::Expansion(super::stop(super::BROKEN)))?;
        let sorted_clause = admission.text(&clause);
        let sorted_clause = admission.required(sorted_clause)?;
        let transition = transition_copy(admission, transition)?;
        let ready = ContractFinding {
            transition: transition_bytes,
            candidate: candidate_bytes,
            clause: sorted_clause,
            finding: ModelFinding::ContractUndetermined {
                transition,
                candidate,
                clause,
                evaluation,
            },
            case: None,
        };
        let initialized = admission.push(contract, ready);
        admission.required(initialized)?;
        Ok(())
    })
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn candidate_key(
    walk: &Walk<'_, '_>,
    candidate: &fsl_semantics::model::state::ModelState,
) -> Result<StateKey, ExpansionStop> {
    let identity = identity(walk)?;
    walk.prepare_native_values(&mut |admission| {
        let cancel = cancel(admission)?;
        let result = encode::bounded::model_bytes(
            &walk.system.model,
            candidate,
            walk.system.typing(),
            identity,
            admission,
            &cancel,
        );
        if let Some(original) = admission.stopped.take() {
            return Err(original);
        }
        let bytes = result?;
        // StateKey's original Arc conversion copies this real byte buffer.
        // Fund that new payload and first handle before the native conversion;
        // its existing allocator contract is not relabelled fallible here.
        let count = u64::try_from(bytes.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
        let ready = admission.work(count);
        admission.required(ready)?;
        let ready = admission.payload();
        admission.required(ready)?;
        let ready = admission.storage(bytes.len());
        admission.required(ready)?;
        Ok(StateKey::from_canonical_bytes(bytes))
    })
}
