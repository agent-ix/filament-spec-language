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

pub use crate::proof_result::native_prefix_refusal::admit_recording_read_charge;
pub use crate::proof_result::protocol_causes::{
    InconclusiveCause, UnsupportedCause, UnsupportedSlug,
};
pub use crate::proof_result::protocol_evidence::{
    Action, DecisionKind, DecisionOwner, Direction, ProjectionCounterexample, ProjectionDecision,
    ProtocolAnalysisEvidence, ProtocolReplayResult, ProtocolReplaySettlement, WalkDisagreement,
};
pub use crate::proof_result::protocol_key::{
    AnalyzerIdentity, Bounds, BoundsDraft, CapacityPremise, ChannelPremise, ChoicePremise,
    DeliveryPremise, KeyReadError, LossPremise, MissingMember, OrderingPremise, OverflowPremise,
    ProjectionBoundsDraft, ProjectionKey, ProjectionKeyDraft, ProtocolAnalysisKey,
    ProtocolPremises, RealizabilityKey, RealizabilityKeyDraft,
};

use filament_contract_model::{CheckedNodeId, CheckedSemanticNodeV2};
use filament_semantic_value::protocol::LossSelector;
use fsl_package::protocol_view::{
    channel_endpoints, channel_ordering, choice_visibility, control_operation, delivery, fifo_key,
    queue_capacity, queue_channel, queue_overflow, ChannelOrdering, ControlOperation, Delivery,
    Overflow, QueueCapacity, ViewRefusal,
};
use ix_trace_rs::implements;

mod native_prefix;
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};

/// Charge producer-owned native protocol work or storage against the original
/// operation. Certificate replay retains its independent admission path.
#[implements("FR-895-AC-56", "FR-895-AC-57")]
pub fn admit_native_protocol_charge<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    kind: filament_contract_model::NativeJoinChargeKind,
    amount: u128,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
    use crate::NativeProtocolPrefixRefusal as Refusal;

    let Some((actual, identity)) = system.model().input().reference_budget() else {
        return Err(Refusal::MissingBudget);
    };
    if !std::sync::Arc::ptr_eq(actual, &original.0) {
        return Err(Refusal::ForeignBudget);
    }
    if identity != original.1 || system.identity_limits() != original.1 {
        return Err(Refusal::IdentityPolicy {
            expected: original.1,
            input: identity,
            system: system.identity_limits(),
        });
    }
    let actual_cancel = system
        .model()
        .plan_cancel_handle()
        .ok_or(Refusal::MissingCancellation)?;
    if actual_cancel != *cancel {
        return Err(Refusal::ForeignCancellation);
    }
    admit_recording_read_charge(original, cancel, kind, amount, locus)
}

/// Admit producer-owned JSON retention against the original native operation.
/// The replay checker performs the same claim separately in checker code.
#[implements("FR-895-AC-54", "FR-895-AC-55", "FR-895-AC-57", "FR-895-AC-58")]
pub fn admit_native_protocol_json_ownership<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    value: &serde_json::Value,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_producer_protocol_owner(system, original, cancel)?;
    let scope = ProducerNativeBudget::new(original, &actual_cancel, locus);
    let result = fsl_eval::simulation::model::admit_json_payload_ownership(
        value,
        &mut ProducerNativeModelBudget(&scope),
        &actual_cancel,
    );
    scope.key_result(result)
}

/// Check producer-side recording-root membership using its own admission scope.
#[implements("FR-896-AC-12", "FR-895-AC-57")]
pub fn native_protocol_recording_root_matches<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
    reference: &filament_exact::ObjectReference,
    locus: filament_contract_model::NativeJoinLocus,
) -> Result<bool, crate::NativeProtocolPrefixRefusal> {
    let actual_cancel = verify_producer_protocol_owner(system, original, cancel)?;
    let scope = ProducerNativeBudget::new(original, &actual_cancel, locus);
    let result = system.model().recording_root_reference_with_budget(
        reference,
        original.1,
        &mut ProducerNativeModelBudget(&scope),
        &actual_cancel,
    );
    scope.key_result(result)
}

fn verify_producer_protocol_owner<M: fsl_eval::simulation::protocol::MemoryModel>(
    system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
    original: &fsl_eval::simulation::model::ReferenceBudget,
    cancel: &filament_exact::Cancel,
) -> Result<filament_exact::Cancel, crate::NativeProtocolPrefixRefusal> {
    use crate::NativeProtocolPrefixRefusal as Refusal;

    let Some((actual, identity)) = system.model().input().reference_budget() else {
        return Err(Refusal::MissingBudget);
    };
    if !std::sync::Arc::ptr_eq(actual, &original.0) {
        return Err(Refusal::ForeignBudget);
    }
    if identity != original.1 || system.identity_limits() != original.1 {
        return Err(Refusal::IdentityPolicy {
            expected: original.1,
            input: identity,
            system: system.identity_limits(),
        });
    }
    let actual_cancel = system
        .model()
        .plan_cancel_handle()
        .ok_or(Refusal::MissingCancellation)?;
    if actual_cancel != *cancel {
        return Err(Refusal::ForeignCancellation);
    }
    Ok(actual_cancel)
}

struct ProducerNativeBudget<'a> {
    original: &'a fsl_eval::simulation::model::ReferenceBudget,
    cancel: &'a filament_exact::Cancel,
    locus: filament_contract_model::NativeJoinLocus,
    first: std::cell::RefCell<Option<crate::NativeProtocolPrefixRefusal>>,
}

impl<'a> ProducerNativeBudget<'a> {
    fn new(
        original: &'a fsl_eval::simulation::model::ReferenceBudget,
        cancel: &'a filament_exact::Cancel,
        locus: filament_contract_model::NativeJoinLocus,
    ) -> Self {
        Self {
            original,
            cancel,
            locus,
            first: std::cell::RefCell::new(None),
        }
    }

    fn charge(
        &self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), crate::NativeProtocolPrefixRefusal> {
        let result =
            admit_recording_read_charge(self.original, self.cancel, kind, amount, self.locus);
        if let Err(error) = &result {
            let mut first = self.first.borrow_mut();
            if first.is_none() {
                *first = Some(error.clone());
            }
        }
        result
    }

    fn key_result<T>(
        &self,
        result: Result<T, fsl_eval::simulation::model::ModelKeyError>,
    ) -> Result<T, crate::NativeProtocolPrefixRefusal> {
        match result {
            Ok(value) => Ok(value),
            Err(error) => Err(self
                .first
                .borrow()
                .clone()
                .unwrap_or(crate::NativeProtocolPrefixRefusal::Key(error))),
        }
    }
}

struct ProducerNativeModelBudget<'a, 'b>(&'a ProducerNativeBudget<'b>);

impl filament_exact::Reservation for ProducerNativeModelBudget<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Storage,
                bytes as u128,
            )
            .map_err(|_| filament_exact::ReservationDenied)
    }
}

impl filament_exact::IntegerDecimalBudget for ProducerNativeModelBudget<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Work,
                u128::from(units),
            )
            .map_err(|_| filament_exact::ReservationDenied)
    }
}

impl fsl_eval::simulation::model::ModelKeyBudget for ProducerNativeModelBudget<'_, '_> {
    fn integer(
        &mut self,
        _: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .charge(filament_contract_model::NativeJoinChargeKind::Work, 1)
            .map_err(|_| filament_exact::ReservationDenied)
    }

    fn owned_storage(
        &mut self,
        units: u128,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        self.0
            .charge(
                filament_contract_model::NativeJoinChargeKind::Storage,
                units,
            )
            .map_err(|_| fsl_eval::simulation::model::ModelKeyError::Denied)
    }
}

/// Why premises (a) and (b) were not built from a package.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum PremiseRefusal {
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// A node the view named is not in the package.
    #[error("the package holds no node {0:?}")]
    UnknownNode(CheckedNodeId),
    /// A queue belongs to no channel of the clause.
    #[error("the queue {queue:?} names no channel of the clause")]
    OrphanQueue {
        /// The queue node.
        queue: CheckedNodeId,
    },
    /// A channel of the clause has no queue.
    #[error("the channel {channel:?} has no queue")]
    ChannelWithoutQueue {
        /// The channel node.
        channel: CheckedNodeId,
    },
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

/// A run limit that stopped a run before its method completed, stating the
/// limit and the value used (PA-14).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunLimit {
    /// `max_states`, `max_transitions` or the evaluation meter.
    pub limit: crate::ModelCheckLimit,
    /// The value in force.
    pub value: u64,
}

/// The settlement of one analysis, by the FR-360 labels (PA-20). `A` is the
/// artifact of a `proved` result, `C` the counterexample of a `refuted` one.
/// A run that a limit stopped is `Failed` and carries neither.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AnalysisOutcome<A, C> {
    /// Sound, closed-scope, `Uncertified`.
    Proved(A),
    /// A decisive counterexample.
    Refuted(C),
    /// Undecided: a horizon or an unstated premise.
    Inconclusive(InconclusiveCause),
    /// A construct outside the profile.
    Unsupported(UnsupportedCause),
    /// A run limit stopped the run: `resource-incomplete`.
    Failed(RunLimit),
}

/// A result: its key, stored as a structured value, and its outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolAnalysisResult<A, C> {
    /// The key the result is a function of.
    pub key: ProtocolAnalysisKey,
    /// The settlement.
    pub outcome: AnalysisOutcome<A, C>,
}

pub mod arena;
mod artifact;
mod counterexample;
mod realizability_replay;
mod settle;
mod strategy;
mod structure;
pub use crate::spine::protocol_premises::protocol_premises_from_view;
pub use artifact::*;
pub use counterexample::{projection_counterexample_wire, ProtocolAnalysisCounterexample};
pub use realizability_replay::*;
pub use strategy::*;
pub use structure::*;

#[cfg(test)]
mod tests;
