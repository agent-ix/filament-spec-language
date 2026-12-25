// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 slice 2: the structural key, bounds, premises and outcome types of
//! a protocol analysis (FR-572, FR-570, FR-571).
//!
//! A [`ProtocolAnalysisKey`] holds the members of FSpec FR-174-AC-6 (a
//! projection) or FR-175-AC-6 (a realizability result) as typed values and
//! never a digest. It is built from a draft whose members are all optional:
//! the builder and the reader of a stored key both refuse the first absent
//! member as `invalid_runtime_input`/`missing-member` naming it, and nothing
//! defaults a member. Display name, path, span, producing run and timestamp
//! are not fields of the types, so they cannot change a key. Run limits
//! (`max_states`, `max_transitions`, the evaluation meter) are outside the
//! key (PA-14).

pub use fsl_replay_base::proof_result::native_prefix_refusal::{
    admit_recording_read_work, reserve_recording_read,
};
pub use fsl_replay_base::proof_result::protocol_causes::{
    InconclusiveCause, UnsupportedCause, UnsupportedSlug,
};
pub use fsl_replay_base::proof_result::protocol_evidence::{
    Action, DecisionKind, DecisionOwner, Direction, ProjectionCounterexample, ProjectionDecision,
    ProtocolAnalysisEvidence,
};
pub use fsl_replay_base::proof_result::protocol_key::{
    AnalyzerIdentity, Bounds, BoundsDraft, CapacityPremise, ChannelPremise, ChoicePremise,
    DeliveryPremise, KeyReadError, LossPremise, MissingMember, OrderingPremise, OverflowPremise,
    ProjectionBoundsDraft, ProjectionKey, ProjectionKeyDraft, ProtocolAnalysisKey,
    ProtocolPremises, RealizabilityKey, RealizabilityKeyDraft,
};
pub use fsl_replay_base::result::replay_values::{
    ProtocolReplayResult, ProtocolReplaySettlement, WalkDisagreement,
};

use filament_contract_model::CheckedSemanticNodeV2;
use filament_semantic_value::protocol::LossSelector;
use fsl_package::protocol_view::{
    channel_endpoints, channel_ordering, choice_visibility, control_operation, delivery, fifo_key,
    queue_capacity, queue_channel, queue_overflow, ChannelOrdering, ControlOperation, Delivery,
    Overflow, QueueCapacity,
};
use ix_trace_rs::implements;

pub(crate) use fsl_replay_base::protocol_analysis::vocabulary;
pub use vocabulary::{AnalysisOutcome, PremiseRefusal, RunLimit};
pub mod native_prefix;
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};
pub mod obligation_order;
pub mod recording;
pub mod recording_input;
pub mod recording_request;
pub mod recording_workflow_bindings;
mod required_clause;

/// Observe producer-owned native protocol work on the original operation: its
/// visit denial, and the route's cancellation and deadline. Work is not
/// counted. Certificate replay retains its independent admission path.
///
/// # Errors
/// The original ownership refusal, visit denial or route stop.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_native_protocol_work<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    bounds: &filament_exact::Bounds,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal> {
    native_prefix::verify_producer_native_protocol_owner(system, original, bounds)?;
    admit_recording_read_work(original, bounds.cancel(), locus)
}

/// Reserve `bytes` of producer-owned native protocol storage from the original
/// operation's owner before the allocation they pay for. The caller holds the
/// lease while the bytes stay live.
///
/// # Errors
/// The original ownership refusal, visit denial, route stop or storage stop.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn reserve_native_protocol_storage<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    bounds: &filament_exact::Bounds,
    bytes: usize,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<
    filament_exact::StorageLease,
    fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal,
> {
    native_prefix::verify_producer_native_protocol_owner(system, original, bounds)?;
    reserve_recording_read(original, bounds.cancel(), bytes, locus)
}

/// Admit producer-owned JSON retention against the original native operation.
/// The replay checker performs the same claim separately in checker code.
///
/// # Errors
/// The original ownership refusal, or the route's stop at `locus`.
#[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
pub fn admit_native_protocol_json_ownership<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    ctx: &fsl_eval::context::EvalContext<'_>,
    value: &serde_json::Value,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal> {
    native_prefix::verify_producer_native_protocol_owner(system, original, ctx.bounds())?;
    admit_recording_read_work(original, ctx.bounds().cancel(), locus)?;
    fsl_eval::simulation::model::admit_json_payload_ownership(value, ctx)
        .map_err(|error| producer_key_refusal(error, locus))
}

/// Check producer-side recording-root membership under the caller's route.
///
/// # Errors
/// The original ownership refusal, or the route's stop at `locus`.
#[implements("FR-896-AC-12", "FR-895-AC-57")]
pub fn native_protocol_recording_root_matches<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    ctx: &fsl_eval::context::EvalContext<'_>,
    reference: &filament_exact::ObjectReference,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<bool, fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal>
{
    native_prefix::verify_producer_native_protocol_owner(system, original, ctx.bounds())?;
    admit_recording_read_work(original, ctx.bounds().cancel(), locus)?;
    system
        .model()
        .recording_root_reference_with_budget(reference, original.1, ctx)
        .map_err(|error| producer_key_refusal(error, locus))
}

/// A model identity refusal as a producer prefix refusal: a kernel stop stays
/// the route's stop, located at `locus`.
fn producer_key_refusal(
    error: fsl_eval::simulation::model::ModelKeyError,
    locus: filament_contract_model::NativeJoinLocus,
) -> fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal {
    use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal as Refusal;
    match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(record) => {
            match fsl_eval::simulation::kernel_stop(&record) {
                Some(stop) => Refusal::Stopped {
                    stop,
                    locus: Some(locus),
                },
                None => Refusal::RecordedStop(Box::new(record)),
            }
        }
        other => Refusal::Key(other),
    }
}

/// The premises of each of `channels` with its queue's capacity and
/// overflow policy. A queue naming no channel of `channels`, or a channel
/// with no queue, is refused.
pub(crate) fn pair_channels(
    channels: &[&CheckedSemanticNodeV2],
    queues: &[&CheckedSemanticNodeV2],
) -> Result<Vec<ChannelPremise>, PremiseRefusal> {
    let queues = queues
        .iter()
        .map(|queue| Ok((queue_channel(queue)?, *queue)))
        .collect::<Result<Vec<_>, PremiseRefusal>>()?;
    for (channel, queue) in &queues {
        if !channels.iter().any(|held| &held.node_id == *channel) {
            return Err(PremiseRefusal::OrphanQueue {
                queue: queue.node_id.clone(),
            });
        }
    }
    channels
        .iter()
        .map(|channel| {
            let (_, queue) = queues
                .iter()
                .find(|(held, _)| *held == &channel.node_id)
                .ok_or_else(|| PremiseRefusal::ChannelWithoutQueue {
                    channel: channel.node_id.clone(),
                })?;
            channel_premise(channel, queue)
        })
        .collect()
}

/// The premises of each `choice` among `controls`. A control whose
/// operation does not read is refused, never skipped.
pub(crate) fn choice_premises(
    controls: &[&CheckedSemanticNodeV2],
) -> Result<Vec<ChoicePremise>, PremiseRefusal> {
    let mut choices = Vec::new();
    for node in controls {
        if control_operation(node)? != ControlOperation::Choice {
            continue;
        }
        let found = choice_visibility(node)?;
        choices.push(ChoicePremise {
            choice: found.choice.clone(),
            owner: found.owner.clone(),
            visible: found.visible.iter().map(|id| (*id).clone()).collect(),
        });
    }
    Ok(choices)
}

fn channel_premise(
    channel: &CheckedSemanticNodeV2,
    queue: &CheckedSemanticNodeV2,
) -> Result<ChannelPremise, PremiseRefusal> {
    let ends = channel_endpoints(channel)?;
    let ordering = match channel_ordering(channel)? {
        ChannelOrdering::Unordered => OrderingPremise::Unordered,
        ChannelOrdering::Fifo => {
            let key = fifo_key(channel)?;
            OrderingPremise::Fifo {
                binder: key.binder.clone(),
                key: key.key.clone(),
            }
        }
    };
    Ok(ChannelPremise {
        channel: channel.node_id.clone(),
        sender: ends.sender.clone(),
        receiver: ends.receiver.clone(),
        message_type: ends.message_type.clone(),
        ordering,
        delivery: match delivery(channel)? {
            Delivery::Unknown => DeliveryPremise::Unknown,
            Delivery::AtMostOnce => DeliveryPremise::AtMostOnce,
            Delivery::AtLeastOnce => DeliveryPremise::AtLeastOnce,
            Delivery::ExactlyOncePremise => DeliveryPremise::ExactlyOncePremise,
            Delivery::Between { lower, upper } => DeliveryPremise::Between { lower, upper },
        },
        capacity: match queue_capacity(queue)? {
            QueueCapacity::Literal(value) => CapacityPremise::Literal { value },
            QueueCapacity::Symbolic(name) => CapacityPremise::Symbolic {
                name: name.to_owned(),
                value: None,
            },
        },
        overflow: match queue_overflow(queue)? {
            Overflow::Reject => OverflowPremise::Reject,
            Overflow::Block => OverflowPremise::Block,
            Overflow::Loss(selector) => OverflowPremise::Loss {
                selector: match selector {
                    LossSelector::Head => LossPremise::Head,
                    LossSelector::Tail => LossPremise::Tail,
                    LossSelector::New => LossPremise::New,
                },
            },
        },
    })
}

pub mod arena;
mod artifact;
mod counterexample;
mod realizability_replay;
use fsl_replay_base::protocol_analysis::strategy;
mod structure;
pub use artifact::*;
pub use counterexample::{
    projection_counterexample_wire, realizability_counterexample_wire,
    ProtocolAnalysisCounterexample,
};
pub use realizability_replay::*;
pub use strategy::*;
pub use structure::*;

#[cfg(test)]
mod tests;
