// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-412 source-transition choices, separate from FR-725 semantic action bodies.
use super::*;
use fsl_replay_base::product_action::ProductActionError;
use ix_trace_rs::implements;

#[implements("FR-201-AC-92")]
fn action_error(error: ProductActionError) -> ProbabilityDocumentError {
    match error {
        ProductActionError::Stopped(stop) => stop.into(),
        ProductActionError::Schedule | ProductActionError::Canonical => {
            ProbabilityDocumentError::MalformedMember("policy")
        }
    }
}

#[implements("FR-201-AC-92")]
fn identity_error(
    error: filament_semantic_value::semantic_node::IdentityRefusal,
) -> ProbabilityDocumentError {
    use filament_semantic_value::semantic_node::IdentityRefusal;
    match error {
        IdentityRefusal::InputBytes { bound, required } => {
            exceeded(ProbabilityDocumentLimit::Bytes, bound, required)
        }
        IdentityRefusal::Allocation { requested } => ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ),
        IdentityRefusal::NonCanonical => ProbabilityDocumentError::MalformedMember("policy"),
    }
}

#[implements("FR-120-AC-40", "FR-201-AC-92")]
fn restore_error(
    error: crate::written_operation::OperationRestoreRefusal,
) -> ProbabilityDocumentError {
    use crate::written_operation::OperationRestoreRefusal;
    use filament_semantic_value::model_transition::TransitionCause;
    match error {
        OperationRestoreRefusal::UnknownOperation => {
            ProbabilityDocumentError::MalformedMember("policy")
        }
        OperationRestoreRefusal::Invalid(error) => match *error.cause() {
            TransitionCause::InputBytes { bound, required } => {
                exceeded(ProbabilityDocumentLimit::Bytes, bound, required)
            }
            TransitionCause::Allocation { requested } => ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
            ),
            TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                ProbabilityDocumentError::MalformedMember("policy")
            }
        },
    }
}

#[implements("FR-120-AC-39")]
fn wire_error(error: crate::shared_wire::WireDefect) -> ProbabilityDocumentError {
    use crate::shared_wire::WireDefectKind;
    match error.kind {
        WireDefectKind::Missing
        | WireDefectKind::UnknownMember
        | WireDefectKind::WrongKind
        | WireDefectKind::Invalid
        | WireDefectKind::UnknownVariant => ProbabilityDocumentError::MalformedMember("policy"),
    }
}

#[implements("FR-120-AC-39", "FR-201-AC-92")]
#[ix_trace_rs::string_edge]
fn read_action(
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
) -> Result<crate::ProductAction, ProbabilityDocumentError> {
    // Terminal rows retain the explicit stutter action rather than a transition identity.
    if let Ok(crate::ProductAction::TerminalStutter) = crate::ProductAction::parse(bytes) {
        return Ok(crate::ProductAction::TerminalStutter);
    }
    let value = serde_json::from_slice(bytes)
        .map_err(|_| ProbabilityDocumentError::MalformedMember("policy"))?;
    let transition = crate::shared_wire::TransitionIdentity::read_within(
        &value,
        filament_canonical::Limits::new(limits.bytes),
        true,
    )
    .map_err(wire_error)?;
    if canonical(&transition, limits.bytes)? != bytes {
        return Err(ProbabilityDocumentError::Noncanonical);
    }
    let transition = transition.into_model();
    // FR-181's URI remains a name until the checker restores it against the
    // checked subject. It is never compared directly with an enabled Schedule.
    let bytes = transition
        .canonical_bytes(filament_canonical::Limits::new(limits.bytes))
        .map_err(identity_error)?;
    crate::Schedule::read_transition(&bytes, filament_canonical::Limits::new(limits.bytes))
        .map(crate::ProductAction::Identity)
        .map_err(action_error)
}

#[implements("FR-120-AC-40", "FR-201-AC-92")]
#[ix_trace_rs::string_edge]
fn write_action(
    action: &crate::ProductAction,
    limits: ProbabilityDocumentLimits,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    match action {
        crate::ProductAction::Identity(schedule) => {
            let transition = schedule
                .transition_identity(filament_canonical::Limits::new(limits.bytes))
                .map_err(action_error)?;
            canonical(
                &crate::shared_wire::TransitionIdentity::borrowed(&transition),
                limits.bytes,
            )
        }
        crate::ProductAction::TerminalStutter => action.to_bytes().map_err(action_error),
        _ => Err(ProbabilityDocumentError::MalformedMember("policy")),
    }
}

#[implements("FR-201-AC-92", "FSpec-FR-412-AC-29")]
pub(super) fn read(
    bytes: &[u8],
    cx: &mut Context<'_>,
) -> Result<super::super::super::ProbabilisticSchedulerChoice, ProbabilityDocumentError> {
    let choice = super::super::scheduler_choice::read_using(
        bytes,
        cx.limits,
        cx.cancel,
        (&mut cx.meter, &mut cx.storage),
        read_action,
    )?;
    if matches!(&choice, super::super::super::ProbabilisticSchedulerChoice::Randomized(rows)
        if rows.iter().any(|(action, _)| matches!(action, crate::ProductAction::TerminalStutter)))
    {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    Ok(choice)
}

#[implements("FR-201-AC-92", "FSpec-FR-412-AC-29")]
pub(super) fn write(
    choice: &super::super::super::ProbabilisticSchedulerChoice,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let bytes = super::super::scheduler_choice::write_using(choice, limits, cancel, write_action)?;
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let mut cx = Context::new(limits, cancel, &own_check);
    read(&bytes, &mut cx)?;
    Ok(bytes)
}

#[implements("FR-120-AC-40", "FR-201-AC-92")]
#[ix_trace_rs::string_edge]
pub(super) fn restore(
    choice: &LongRunPolicyChoice,
    system: &ModelSystem<'_>,
    cx: &mut Context<'_>,
) -> Result<LongRunPolicyChoice, ProbabilityDocumentError> {
    if cx.policy_wire == PolicyWire::Native {
        return Ok(choice.clone());
    }
    if cx.ordinary_operations.is_none() {
        let mut texts = Vec::new();
        for text in system.operation_identity_texts() {
            cx.work(1)?;
            cx.reserve(
                text.len()
                    .saturating_mul(2)
                    .saturating_add(std::mem::size_of::<(&str, String, Option<String>)>()),
            )?;
            texts.push(text);
        }
        cx.ordinary_operations =
            Some(crate::written_operation::OperationIdentities::from_identity_texts(texts));
    }
    let mut action = |action: &crate::ProductAction| {
        cx.work(1)?;
        let crate::ProductAction::Identity(schedule) = action else {
            return Ok(action.clone());
        };
        let limits = filament_canonical::Limits::new(cx.limits.bytes);
        let transition = schedule.transition_identity(limits).map_err(action_error)?;
        let transition = cx
            .ordinary_operations
            .as_ref()
            .ok_or(ProbabilityDocumentError::Malformed)?
            .restore(transition)
            .map_err(restore_error)?;
        let bytes = transition.canonical_bytes(limits).map_err(identity_error)?;
        cx.reserve(
            bytes
                .len()
                .saturating_mul(2)
                .saturating_add(std::mem::size_of::<crate::Schedule>()),
        )?;
        crate::Schedule::read_transition(&bytes, limits)
            .map(crate::ProductAction::Identity)
            .map_err(action_error)
    };
    match choice {
        LongRunPolicyChoice::Deterministic(selected) => {
            action(selected).map(LongRunPolicyChoice::Deterministic)
        }
        LongRunPolicyChoice::Randomized(rows) => rows
            .iter()
            .map(|(selected, probability)| {
                action(selected).map(|selected| (selected, probability.clone()))
            })
            .collect::<Result<Vec<_>, _>>()
            .map(LongRunPolicyChoice::Randomized),
    }
}
