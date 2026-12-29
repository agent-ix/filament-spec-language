// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded construction around the original native application identities and
//! undecided findings. Native validation remains in its original owner.

use ix_trace_rs::implements;

use filament_exact::{StorageLease, Value};
use filament_semantic_value::model_transition::{ModelTransition, TransitionFundingRefusal};

use super::super::walk::{ContractFinding, Walk};
use super::super::{encode, ModelFinding, ModelKeyError};
use super::{Application, ExpansionFailure, Row};
use crate::context::EvalContext;
use crate::simulation::StateKey;

#[implements("FR-226-AC-13")]
fn identity(
    walk: &Walk<'_, '_, '_>,
) -> Result<filament_semantic_value::identity_limits::IdentityLimits, ExpansionFailure> {
    walk.diagnostic_identity
        .ok_or_else(|| super::stop(super::BROKEN))
}

/// The expansion stop of a refused key construction: a kernel stop travels
/// unchanged, any other refusal is a broken invariant.
fn key_stop(error: ModelKeyError) -> ExpansionFailure {
    match error {
        ModelKeyError::Stopped(stopped) => ExpansionFailure::Stopped(stopped),
        ModelKeyError::KernelFailure(failure) => ExpansionFailure::from_stop(failure.0),
        _ => super::stop(super::BROKEN),
    }
}

/// Reserve `bytes` from the builder budget before they are allocated; the
/// reservation lasts as long as the lease.
fn reserve(ctx: &EvalContext<'_>, bytes: usize) -> Result<StorageLease, ModelKeyError> {
    let bytes = u64::try_from(bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
    ctx.builder().reserve(bytes).map_err(ModelKeyError::from)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn transition(
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    args: &[(String, Value)],
) -> Result<ModelTransition, ExpansionFailure> {
    if walk.diagnostic_value_constructor.is_none() {
        return super::transition_of(row, application, args, walk.system.typing());
    }
    let identity = identity(walk)?;
    let ctx = walk.ctx();
    build_transition(&ctx, walk, row, application, args, identity).map_err(key_stop)
}

fn build_transition(
    ctx: &EvalContext<'_>,
    walk: &Walk<'_, '_, '_>,
    row: &Row,
    application: &Application,
    args: &[(String, Value)],
    identity: filament_semantic_value::identity_limits::IdentityLimits,
) -> Result<ModelTransition, ModelKeyError> {
    let mut leases = Vec::new();
    let receiver = encode::bounded::reference_text(&row.reference, identity, ctx)?;
    leases.push(reserve(ctx, std::mem::size_of::<String>())?);
    let slots = args
        .len()
        .checked_mul(std::mem::size_of::<String>())
        .ok_or(ModelKeyError::SizeOverflow)?;
    leases.push(reserve(ctx, slots)?);
    let mut arguments = Vec::with_capacity(args.len());
    for (_, value) in args {
        ctx.bounds().poll()?;
        arguments.push(encode::bounded::value_text(
            value,
            walk.system.typing(),
            identity,
            ctx,
        )?);
    }
    leases.push(reserve(ctx, application.text.len())?);
    let operation = application.text.clone();
    // The native checker reserves each growth of its reader and encoder from
    // the same builder budget before the growth happens.
    ModelTransition::new_with_funding(
        operation,
        Some(receiver),
        arguments,
        filament_canonical::Limits::new(identity.input_bytes),
        &mut |requested| {
            leases.push(reserve(ctx, requested)?);
            Ok(())
        },
    )
    .map_err(transition_failure)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn transition_failure(original: TransitionFundingRefusal<ModelKeyError>) -> ModelKeyError {
    match original {
        TransitionFundingRefusal::Caller(original) => original,
        TransitionFundingRefusal::Invalid(original) => ModelKeyError::Transition(original),
        TransitionFundingRefusal::Identity(original) => ModelKeyError::TransitionIdentity(original),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn bytes(
    walk: &Walk<'_, '_, '_>,
    transition: &ModelTransition,
) -> Result<Vec<u8>, ExpansionFailure> {
    if let Some(probe) = walk.system.input().native_probe() {
        probe.transition_serialized();
    }
    if walk.diagnostic_value_constructor.is_none() {
        return filament_canonical::to_vec(transition, super::text_limits())
            .map_err(|_| super::stop(super::BROKEN));
    }
    let identity = identity(walk)?;
    encode::bounded::transition_bytes(transition, identity, &**walk.ctx()).map_err(key_stop)
}

/// A copy of `original` whose bytes were reserved from the builder budget
/// first.
#[implements("FR-226-AC-13")]
fn copy_bytes(
    ctx: &EvalContext<'_>,
    leases: &mut Vec<StorageLease>,
    original: &[u8],
) -> Result<Vec<u8>, ModelKeyError> {
    ctx.bounds().poll()?;
    leases.push(reserve(ctx, original.len())?);
    Ok(original.to_vec())
}

/// A copy of `original` whose retained bytes were reserved from the builder
/// budget first.
#[implements("FR-226-AC-13")]
fn transition_copy(
    ctx: &EvalContext<'_>,
    leases: &mut Vec<StorageLease>,
    original: &ModelTransition,
) -> Result<ModelTransition, ModelKeyError> {
    ctx.bounds().poll()?;
    leases.push(reserve(ctx, original.retained_bytes())?);
    Ok(original.clone())
}

/// Move the already-native evaluation into its original finding schema.
/// Diagnostic callers never construct the unused counterexample case.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn push(
    walk: &Walk<'_, '_, '_>,
    contract: &mut Vec<ContractFinding>,
    transition: &ModelTransition,
    transition_bytes: &[u8],
    candidate: Option<&StateKey>,
    clause: String,
    evaluation: super::super::SharedClauseOutcome,
) -> Result<(), ExpansionFailure> {
    let ctx = walk.ctx();
    let mut leases = Vec::new();
    let finding = (|| {
        leases.push(reserve(&ctx, std::mem::size_of::<ContractFinding>())?);
        contract
            .try_reserve(1)
            .map_err(|_| ModelKeyError::SizeOverflow)?;
        let transition_bytes = copy_bytes(&ctx, &mut leases, transition_bytes)?;
        let candidate_bytes = candidate
            .map(|candidate| copy_bytes(&ctx, &mut leases, candidate.as_bytes()))
            .transpose()?;
        leases.push(reserve(&ctx, clause.len())?);
        let sorted_clause = clause.clone();
        let transition = transition_copy(&ctx, &mut leases, transition)?;
        Ok::<_, ModelKeyError>(ContractFinding {
            transition: transition_bytes,
            candidate: candidate_bytes,
            clause: sorted_clause,
            finding: ModelFinding::ContractUndetermined {
                transition,
                candidate: candidate.cloned(),
                clause,
                evaluation,
            },
            case: None,
        })
    })()
    .map_err(key_stop)?;
    contract.push(finding);
    Ok(())
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn candidate_key(
    walk: &Walk<'_, '_, '_>,
    candidate: &fsl_semantics::model::state::ModelState,
) -> Result<StateKey, ExpansionFailure> {
    let identity = identity(walk)?;
    let ctx = walk.ctx();
    let bytes = encode::bounded::model_bytes(
        &walk.system.model,
        candidate,
        walk.system.typing(),
        identity,
        &**ctx,
    )
    .map_err(key_stop)?;
    // `StateKey`'s conversion copies the byte buffer into a shared payload:
    // reserve that payload before the conversion.
    let _payload = reserve(&ctx, bytes.len()).map_err(key_stop)?;
    Ok(StateKey::from_canonical_bytes(bytes))
}
