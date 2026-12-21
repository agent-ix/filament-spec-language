// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native sends, including the original partially blocked delivery intervals.

use std::sync::Arc;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_semantic_value::protocol::ChannelDelivery;

use super::admission::ProjectionStop;
use super::bindings::Binding;
use super::driver::{
    self, Configuration, Produced, Production, Progress, QueueUpdate, ThreadIndex,
};
use super::native::{Effect, EffectData, Kind, Native, Stop};
use super::producer::{ProducerIndex, Producers, Site};
use super::queue::{Change, Entry, PendingSend, QueueKey};
use crate::simulation::model::CandidateCount;
use crate::simulation::protocol::identity::MessageOccurrence;
use crate::simulation::protocol::ProtocolRefusal;

struct CountRequest<'borrow, 'owner> {
    configuration: &'borrow Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    sender: ProducerIndex,
    message: &'borrow Arc<MessageOccurrence>,
    key: &'borrow Arc<QueueKey>,
    copies: u64,
    first_delivery: u64,
    interval: bool,
    effect: Effect,
    producers: &'borrow Producers<'owner>,
    candidates: &'borrow mut CandidateCount,
}

pub(super) fn send(
    native: &Native<'_, '_, '_>,
    configuration: &Configuration,
    thread: ThreadIndex,
    node: ProtocolNodeId,
    producers: &mut Producers<'_>,
    candidates: &mut CandidateCount,
) -> Result<Produced, Stop> {
    let message = native
        .program
        .messages
        .get(&node)
        .ok_or_else(|| ProtocolRefusal::fault("a-message-node-is-a-message"))?;
    let current = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-send-belongs-to-its-native-thread"))?;
    let readable = native.frame(configuration, thread, node)?;
    let mut output = Vec::new();
    let mut admitted_payload = false;
    if let Some(pending) =
        configuration
            .queues
            .pending(current.start, &current.path, node, native.owner)?
    {
        if producers.value(pending.sender)?.is_none() {
            return Err(ProtocolRefusal::fault("a-pending-send-retains-its-native-payload").into());
        }
        let mut frame = driver::reserve(readable.len(), 16, native.owner)?;
        frame.extend_from_slice(&readable);
        *frame
            .get_mut(message.record.slot)
            .ok_or_else(|| ProtocolRefusal::fault("a-pending-send-has-its-native-binder-slot"))? =
            Binding::Produced(pending.sender);
        // The constraint was decided when this payload was first admitted.
        // The original resume path reevaluates related premises only.
        if !native.related(node, &frame, producers)? {
            return Ok(Produced::Deferred);
        }
        admitted_payload = true;
        let effect = Effect::new(
            EffectData {
                footprint: native.reader_footprint(node, &frame, producers, false)?,
                kind: Kind::Reader,
            },
            native.owner,
        )?;
        let reserved = configuration
            .queues
            .reserved_delivery(current.start, &pending.message, native.owner)?
            .unwrap_or(0);
        if let Some(production) = count(
            native,
            CountRequest {
                configuration,
                thread,
                node,
                sender: pending.sender,
                message: &pending.message,
                key: &pending.key,
                copies: pending.remaining,
                first_delivery: pending.next_delivery.max(reserved),
                interval: true,
                effect,
                producers,
                candidates,
            },
        )? {
            push(&mut output, production, native)?;
        }
    } else {
        super::range::visit(
            native,
            &message.record.record_type,
            producers,
            candidates,
            |value, origins, producers, candidates| {
                let sender =
                    producers.promote_choice(Site::Control(node), value, origins, &readable)?;
                let mut frame = driver::reserve(readable.len(), 16, native.owner)?;
                frame.extend_from_slice(&readable);
                *frame
                    .get_mut(message.record.slot)
                    .ok_or_else(|| ProtocolRefusal::fault("a-send-has-its-native-binder-slot"))? =
                    Binding::Produced(sender);
                if !native.constraint(node, message.record.constraint, &frame, producers)?
                    || !native.related(node, &frame, producers)?
                {
                    return Ok(());
                }
                admitted_payload = true;
                let key = native.queue_key(message.channel, sender, producers)?;
                let occurrence = native.message_occurrence(configuration, thread, node)?;
                let effect = Effect::new(
                    EffectData {
                        footprint: native.reader_footprint(node, &frame, producers, true)?,
                        kind: Kind::Reader,
                    },
                    native.owner,
                )?;
                let channel = native
                    .program
                    .channels
                    .get(message.channel)
                    .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))?;
                match channel.delivery {
                    ChannelDelivery::Between { lower, upper } => {
                        let mut copies = lower;
                        loop {
                            if let Some(production) = count(
                                native,
                                CountRequest {
                                    configuration,
                                    thread,
                                    node,
                                    sender,
                                    message: &occurrence,
                                    key: &key,
                                    copies,
                                    first_delivery: 0,
                                    interval: true,
                                    effect: effect.copy(native.owner)?,
                                    producers,
                                    candidates,
                                },
                            )? {
                                push(&mut output, production, native)?;
                            }
                            if copies == upper {
                                break;
                            }
                            copies = copies.checked_add(1).ok_or_else(|| {
                                ProtocolRefusal::fault("a-delivery-count-does-not-overflow")
                            })?;
                        }
                    }
                    ChannelDelivery::Unknown
                    | ChannelDelivery::AtMostOnce
                    | ChannelDelivery::AtLeastOnce
                    | ChannelDelivery::ExactlyOncePremise => {
                        if let Some(production) = count(
                            native,
                            CountRequest {
                                configuration,
                                thread,
                                node,
                                sender,
                                message: &occurrence,
                                key: &key,
                                copies: 1,
                                first_delivery: 0,
                                interval: false,
                                effect,
                                producers,
                                candidates,
                            },
                        )? {
                            push(&mut output, production, native)?;
                        }
                    }
                }
                Ok(())
            },
        )?;
    }
    if !output.is_empty() {
        Ok(Produced::Alternatives(output))
    } else if admitted_payload {
        // An actual admitted payload was blocked by the channel. Keep this
        // native control available to later queue and other-thread moves.
        Ok(Produced::Deferred)
    } else {
        // The fixed native payload domain was exhausted and every constraint
        // completed false (or the domain was genuinely empty). This structural
        // rejection carries no guessed payload, access, or memory barrier.
        Ok(Produced::Rejected)
    }
}

/// This is the same count loop as the original native interval send: partial
/// progress keeps its payload/message and following delivery index until all
/// requested copies have completed. It consumes no different model observation.
///
fn count(
    native: &Native<'_, '_, '_>,
    request: CountRequest<'_, '_>,
) -> Result<Option<Production>, Stop> {
    let CountRequest {
        configuration,
        thread,
        node,
        sender,
        message,
        key,
        copies,
        first_delivery,
        interval,
        effect,
        producers,
        candidates,
    } = request;
    let current = configuration
        .threads
        .get(thread.0)
        .ok_or_else(|| ProtocolRefusal::fault("a-send-belongs-to-its-native-thread"))?;
    let channel = native
        .program
        .channels
        .get(key.channel)
        .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))?;
    if interval {
        candidates
            .charge(&mut super::admission::diagnostic_context(native.owner))
            .map_err(Stop::Expansion)?;
    }
    let mut queues = configuration.queues.copy(native.owner)?;
    let mut completed = 0;
    for index in 0..copies {
        if interval {
            candidates
                .charge(&mut super::admission::diagnostic_context(native.owner))
                .map_err(Stop::Expansion)?;
        }
        let delivery = first_delivery
            .checked_add(index)
            .ok_or_else(|| ProtocolRefusal::fault("a-delivery-index-does-not-overflow"))?;
        let bytes = native.queue_entry_bytes(message, delivery, sender, producers)?;
        let Some((_, insert, displaced)) =
            queues.send_plan(key, current.start, &bytes, channel, native.owner)?
        else {
            break;
        };
        let following = delivery
            .checked_add(1)
            .ok_or_else(|| ProtocolRefusal::fault("a-delivery-index-does-not-overflow"))?;
        // Actual immutable byte-holder/entry holders, then each real outgoing
        // message/key/producer/start reference. Native Values are not copied.
        native
            .owner
            .retain(2 * (256 + 8) + 4 * 8)
            .map_err(ProjectionStop::Owned)?;
        let bytes = Arc::new(bytes);
        let entry = Arc::new(Entry {
            send: node,
            message: Arc::clone(message),
            delivery,
            sender,
            start: current.start,
            bytes,
        });
        queues
            .apply(
                Change::Send {
                    key: Arc::clone(key),
                    start: current.start,
                    entry,
                    insert,
                    displaced,
                    next_delivery: following,
                },
                native.owner,
            )
            .map_err(|stop| match stop {
                super::queue::QueueStop::Admission(stop) => Stop::Projection(stop),
                super::queue::QueueStop::Invariant(stop) => Stop::Invariant(stop),
            })?;
        completed += 1;
    }
    let remaining = copies
        .checked_sub(completed)
        .ok_or_else(|| ProtocolRefusal::fault("a-pending-send-count-is-its-uncompleted-suffix"))?;
    if remaining != 0 && completed == 0 {
        return Ok(None);
    }
    let next_delivery = first_delivery
        .checked_add(completed)
        .ok_or_else(|| ProtocolRefusal::fault("a-delivery-index-does-not-overflow"))?;
    queues.set_delivery(current.start, message, next_delivery, native.owner)?;
    let progress = if remaining == 0 {
        queues.clear_pending(current.start, &current.path, node, native.owner)?;
        Progress::Message {
            node,
            ordinal: message.ordinal(),
        }
    } else {
        super::native::admit_path(&current.path, native.owner)?;
        native
            .owner
            .retain(256 + 8 + 4 * 8)
            .map_err(ProjectionStop::Owned)?;
        queues.store_pending(
            Arc::new(PendingSend {
                start: current.start,
                node,
                path: current.path.clone(),
                sender,
                remaining,
                message: Arc::clone(message),
                next_delivery,
                key: Arc::clone(key),
            }),
            native.owner,
        )?;
        Progress::Resume
    };
    Ok(Some(Production {
        actor: None,
        producer: Some(sender),
        effect,
        queue: QueueUpdate::State(queues),
        progress,
    }))
}

fn push(
    output: &mut Vec<Production>,
    production: Production,
    native: &Native<'_, '_, '_>,
) -> Result<(), Stop> {
    native.owner.retain(256).map_err(ProjectionStop::Owned)?;
    output
        .try_reserve_exact(1)
        .map_err(|_| driver::allocation::<Production>(output.len().saturating_add(1)))?;
    output.push(production);
    Ok(())
}
