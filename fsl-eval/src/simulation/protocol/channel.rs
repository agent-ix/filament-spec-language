// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 ST-3 to ST-5, PS-7 and FSpec FR-170: the channel steps. A `send`
//! appends its entry to its channel's queue for the payload's FIFO key, as
//! the channel's capacity and overflow policy admit; a `receive` takes a
//! deliverable entry its `of` names, the head of a `fifo` queue or any entry
//! of an `unordered` one; and `duplicate` and `lose` copy or drop a queued
//! entry as the channel's delivery premise admits.
//!
//! A queue's capacity bounds each queue, one per FIFO key. A `send` at
//! capacity waits under `block`; under `reject` it leaves the queue
//! unchanged; under `loss` it drops the oldest (`head`) or newest (`tail`)
//! entry and appends, or drops its own (`new`). Its binder is bound to the
//! sent payload, and the step carries its send record `{channel, payload,
//! outcome, displaced}` (ST-3, PX-1): `outcome` is `accepted` when its entry
//! was appended, `rejected` or `lost` when it was not, and `displaced` the
//! queued entry a `head` or `tail` selector removed for it.

use crate::context::EvalContext;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{StorageBox, Value};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::protocol::{ChannelDelivery, ChannelOverflow, LossSelector};
use ix_trace_rs::implements;

use super::identity::{
    DeliveryIdentity, MessageOccurrence, ProtocolTransition, QueueEvent, QueueFlow, Removal,
    SendOutcome, SendRecord, StepKind, ThreadPath, WaitCause,
};
use super::memory::MemoryModel;
use super::program::{Channel, ChannelKey, Cursor, Message};
use super::steps::{jcs_with_identity, Gathered, Reader, ThreadStep};
use super::{
    broken, program_stop, undetermined, Bound, Entry, FifoKey, Instance, ProtocolRefusal,
    ProtocolState, ProtocolSystem, QueueKey,
};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::model::encode::value_enc;
use crate::simulation::model::{
    ModelFinding, ModelKeyError, ModelKeyExpansionError, ModelSimState,
};

/// How many entries of `queue` ahead of `position` have the bytes of the one
/// at `position`.
fn equal_before(queue: &[Entry], position: usize) -> usize {
    queue.get(position).map_or(0, |entry| {
        queue[..position]
            .iter()
            .filter(|queued| queued.bytes == entry.bytes)
            .count()
    })
}

/// Insert `entry` into an `unordered` queue, kept in ascending JCS bytes.
fn insert_sorted(queue: &mut Vec<Entry>, entry: Entry) {
    let at = queue.partition_point(|queued| queued.bytes <= entry.bytes);
    queue.insert(at, entry);
}

/// The original capacity/overflow decision, shared by single and interval
/// sends. The caller applies displacement and native queue ordering to the
/// actual entry; no payload, sender, or delivery identity is reconstructed.
#[implements("FR-206-AC-7", "FR-206-AC-12")]
pub(super) fn send_admission(
    channel: &Channel<'_>,
    queued: usize,
) -> Option<(SendOutcome, Option<usize>)> {
    if queued < channel.capacity {
        return Some((SendOutcome::Accepted, None));
    }
    match channel.overflow {
        ChannelOverflow::Block => None,
        ChannelOverflow::Reject => Some((SendOutcome::Rejected, None)),
        ChannelOverflow::Loss(selector) => {
            let displaced = match selector {
                LossSelector::Head if queued != 0 => Some(0),
                LossSelector::Tail => queued.checked_sub(1),
                LossSelector::Head | LossSelector::New => None,
            };
            Some((
                if displaced.is_some() {
                    SendOutcome::Accepted
                } else {
                    SendOutcome::Lost
                },
                displaced,
            ))
        }
    }
}

/// A deliverable entry with its choice identity.
type Deliverable<'i> = (Delivery<'i>, Vec<u8>);

/// A deliverable entry's queue and position, and the entry.
type Delivery<'i> = ((QueueKey, usize), &'i Entry);

/// The inputs for one count choice of a delivery interval send.
struct IntervalSend<'a, 'p> {
    ordinal: u64,
    path: &'a ThreadPath,
    node: ProtocolNodeId,
    after: Cursor,
    channel: &'a Channel<'p>,
    text: &'a str,
    payload: StorageBox<Value>,
    key: QueueKey,
    count: u64,
    message: MessageOccurrence,
    next_delivery: u64,
}

/// The first index for a pending interval send after any queued duplicate
/// reserved a later index while the send was blocked.
fn resume_delivery_index(pending_next: u64, reserved_next: Option<u64>) -> u64 {
    pending_next.max(reserved_next.unwrap_or(0))
}

/// Keep a package evaluator's cancellation or resource stop in the expansion
/// result; only unexpected refusals and faults become an invariant stop.
#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn package_evaluation_failure(failure: filament_eval::CallFailure) -> ModelKeyExpansionError {
    match failure {
        filament_eval::CallFailure::Cancelled(cause) => {
            ExpansionFailure::from_stop(filament_exact::Stop::Cancelled { cause }).into()
        }
        filament_eval::CallFailure::Storage { stop, .. } => {
            ExpansionFailure::from_stop(stop).into()
        }
        filament_eval::CallFailure::Limit(limit) => {
            // FR-286-AC-45: compile work is a search bound, generated code a
            // byte bound.
            let (cause, unit) = match limit.setting {
                filament_eval::PrepareSetting::CompileWorkUnits => (
                    fsl_foundation::stop_record::StopCause::SearchLimit,
                    fsl_foundation::stop_record::StopUnit::Count,
                ),
                filament_eval::PrepareSetting::CodeBytes => (
                    fsl_foundation::stop_record::StopCause::StorageLimit,
                    fsl_foundation::stop_record::StopUnit::Bytes,
                ),
            };
            match fsl_foundation::stop_record::StopRecord::named_limit(
                cause,
                limit.setting.name(),
                limit.bound,
                u128::from(limit.actual),
                unit,
            ) {
                Ok(record) => ExpansionFailure::Stopped(record).into(),
                Err(_) => ExpansionFailure::fault(crate::simulation::model::BROKEN).into(),
            }
        }
        failure if failure.category() == filament_semantic_value::catalog::Category::Incomplete => {
            ExpansionFailure::fault(crate::simulation::model::EXHAUSTED).into()
        }
        failure => ModelKeyError::Fault(fsl_foundation::diagnostic::FaultEnvelope::with_source(
            filament_semantic_value::catalog::InternalFault::new(
                "S6a",
                "established-invariant-broken",
            ),
            failure,
        ))
        .into(),
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    fn message_occurrence(
        &self,
        state: &ProtocolState<M>,
        instance: u64,
        path: &ThreadPath,
        node: ProtocolNodeId,
    ) -> Result<MessageOccurrence, ProtocolRefusal> {
        let ordinal = Self::instance(state, instance)?
            .message_ordinals
            .get(&(node, path.clone()))
            .copied()
            .unwrap_or(0);
        Ok(MessageOccurrence::new(
            instance,
            self.program.text(node)?.to_owned(),
            path.clone(),
            ordinal,
        ))
    }

    /// The `send` or `receive` `node`.
    fn message(&self, node: ProtocolNodeId) -> Result<&Message<'_>, ProtocolRefusal> {
        self.program
            .messages
            .get(&node)
            .ok_or_else(|| ProtocolRefusal::fault("a-message-node-is-a-message"))
    }

    /// The channel the `send` or `receive` `node` is written `via`.
    pub(super) fn channel_of(&self, node: ProtocolNodeId) -> Result<&Channel<'_>, ProtocolRefusal> {
        let message = self.message(node)?;
        self.program
            .channels
            .get(message.channel)
            .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))
    }

    /// The queue `payload` goes to on channel `channel`: its FIFO key's
    /// value for a `fifo` channel, none for an `unordered` one. `Err` holds
    /// the finding of a key the evaluator does not decide.
    #[implements("FR-226-AC-13", "FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-941-AC-16")]
    fn queue_key(
        &self,
        channel: usize,
        payload: &Value,
        observed: &ModelSimState,
        node: ProtocolNodeId,
        identity: IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<QueueKey, ModelFinding>, ModelKeyExpansionError> {
        let key = self
            .program
            .channels
            .get(channel)
            .ok_or_else(|| ProtocolRefusal::fault("a-message-names-a-channel"))?
            .key
            .as_ref();
        let Some(key) = key else {
            return Ok(Ok(QueueKey {
                channel,
                fifo: None,
            }));
        };
        let outcome = match key {
            ChannelKey::Source(body) => {
                let observation = self.model.observation_of(observed, ctx)?;
                let payload = payload
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ModelKeyError::from)?;
                self.evaluator
                    .evaluate_protocol_slot(
                        body,
                        vec![Some(payload)],
                        &observation.environment,
                        &mut *ctx,
                    )
                    .map_err(|_| broken())?
            }
            ChannelKey::Package { binder, slot } => {
                let package = self.package_program.as_ref().ok_or_else(broken)?;
                let observation = self.package_observation(observed, ctx)?;
                let payload = payload
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ModelKeyError::from)?;
                let binders = self.package_supplied_binders(
                    [(binder, Some(payload))],
                    &observation,
                    slot,
                    ctx,
                )?;
                let supply = package
                    .supply_for_slot(slot, binders, Some(&observation), &*ctx)
                    .map_err(program_stop)?;
                match self
                    .evaluator
                    .evaluate_package_protocol_slot(slot, &supply, &mut *ctx)
                    .map_err(package_evaluation_failure)?
                {
                    crate::value::ProtocolSlotEvaluation::Evaluated(evaluation) => evaluation,
                    crate::value::ProtocolSlotEvaluation::Unavailable { .. } => {
                        return Err(broken().into())
                    }
                }
            }
        };
        self.model.check_replay_evaluation(&outcome.outcome)?;
        match super::value_outcome(outcome)? {
            Ok(value) => {
                let enc = value_enc(&value, self.model.typing());
                Ok(Ok(QueueKey {
                    channel,
                    fifo: Some(FifoKey {
                        bytes: jcs_with_identity(&enc, identity)?,
                        enc,
                    }),
                }))
            }
            Err(outcome) => Ok(Err(undetermined(self.program.text(node)?, outcome))),
        }
    }

    /// ST-3: one step per payload of the channel's type that satisfies the
    /// constraint, unless its queue is at capacity under `block`.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-206-AC-7", "FR-206-AC-12")]
    #[implements("FSpec-FR-425-AC-15")]
    #[implements("FR-731-AC-3")]
    #[implements("FR-206-AC-14", "FR-206-AC-15")]
    pub(super) fn send(
        &self,
        state: &ProtocolState<M>,
        step: ThreadStep<'_>,
        after: Cursor,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let ThreadStep {
            ordinal,
            path,
            node,
        } = step;
        let message = self.message(node)?;
        let channel = self.channel_of(node)?;
        let text = self.program.text(node)?.to_owned();
        let instance = Self::instance(state, ordinal)?;
        if self.channel_message_bound.is_some_and(|bound| {
            let occupancy = instance
                .queues
                .iter()
                .filter(|(key, _)| key.channel == message.channel)
                .fold(0_u64, |total, (_, entries)| {
                    total.saturating_add(u64::try_from(entries.len()).unwrap_or(u64::MAX))
                });
            occupancy >= bound
        }) {
            // MB-3: this send is a boundary cut before capacity and overflow
            // semantics run. Counts are scoped to this channel instance.
            gathered.cut.steps.push(ProtocolTransition::control(
                StepKind::Send,
                path.clone(),
                text,
            ));
            gathered.cut.messages = true;
            return Ok(());
        }
        if let Some(pending) = instance.pending_sends.get(&(path.clone(), node)) {
            let payload = pending.payload.clone();
            let remaining = pending.remaining;
            if !self.related_admits(
                instance,
                path,
                node,
                Some(message.record.slot),
                Some(&payload),
                &state.model,
                gathered,
                ctx,
            )? {
                return Ok(());
            }
            let message_occurrence = pending.message.clone();
            let next_delivery = resume_delivery_index(
                pending.next_delivery,
                instance.next_deliveries.get(&message_occurrence).copied(),
            );
            let key = match self.queue_key(
                message.channel,
                &payload,
                &state.model,
                node,
                gathered.identity,
                ctx,
            )? {
                Ok(key) => key,
                Err(finding) => {
                    gathered.findings.push(finding);
                    return Ok(());
                }
            };
            self.send_interval_count(
                state,
                gathered,
                IntervalSend {
                    ordinal,
                    path,
                    node,
                    after,
                    channel,
                    text: &text,
                    payload,
                    key,
                    count: remaining,
                    message: message_occurrence,
                    next_delivery,
                },
                ctx,
            )?;
            return Ok(());
        }
        let message_occurrence = self.message_occurrence(state, ordinal, path, node)?;
        let payloads = self
            .record_candidates(
                Reader { instance, path, node },
                &message.record,
                &state.model,
                &mut gathered.budget,
                ctx,
            )?
            .ok_or_else(|| ProtocolRefusal::fault("a-channel-type-is-bounded"))?;
        for payload in payloads {
            if !self.admits(
                Reader {
                    instance,
                    path,
                    node,
                },
                message.record.constraint,
                (message.record.slot, &payload),
                &state.model,
                &mut gathered.findings,
                ctx,
            )? {
                continue;
            }
            if !self.related_admits(
                instance,
                path,
                node,
                Some(message.record.slot),
                Some(&payload),
                &state.model,
                gathered,
                ctx,
            )? {
                continue;
            }
            let payload = StorageBox::admitted(payload, ctx.bounds(), ctx.builder())?;
            let key = match self.queue_key(
                message.channel,
                &payload,
                &state.model,
                node,
                gathered.identity,
                ctx,
            )? {
                Ok(key) => key,
                Err(finding) => {
                    gathered.findings.push(finding);
                    continue;
                }
            };
            if let ChannelDelivery::Between { lower, upper } = channel.delivery {
                let mut count = lower;
                loop {
                    self.send_interval_count(
                        state,
                        gathered,
                        IntervalSend {
                            ordinal,
                            path,
                            node,
                            after,
                            channel,
                            text: &text,
                            payload: payload.clone(),
                            key: key.clone(),
                            count,
                            message: message_occurrence.clone(),
                            next_delivery: 0,
                        },
                        ctx,
                    )?;
                    if count == upper {
                        break;
                    }
                    count = count.checked_add(1).ok_or_else(broken)?;
                }
                continue;
            }
            let enc = super::identity::shape::queue_entry(
                &message_occurrence,
                0,
                value_enc(&payload, self.model.typing()),
            );
            let entry = Entry {
                send: node,
                message: message_occurrence.clone(),
                delivery: 0,
                payload: payload.clone(),
                bytes: jcs_with_identity(&enc, gathered.identity)?,
                enc,
                carried: self.memory.send(&state.memory, path),
            };
            let appended = entry.bytes.clone();
            let mut queue = instance.queues.get(&key).cloned().unwrap_or_default();
            let append = key.fifo.is_some() || channel.send_ordered;
            let fifo_key = key.fifo.as_ref().map(|fifo| fifo.bytes.clone());
            let mut displaced = None;
            let Some((outcome, removed)) = send_admission(channel, queue.len()) else {
                continue;
            };
            if let Some(at) = removed {
                let removed = queue.remove(at);
                let before = queue[..at.min(queue.len())]
                    .iter()
                    .filter(|queued| queued.bytes == removed.bytes)
                    .count();
                displaced = Some((removed, before));
            }
            if outcome == SendOutcome::Accepted {
                if removed.is_some() || append {
                    queue.push(entry);
                } else {
                    insert_sorted(&mut queue, entry);
                }
            }
            let record = SendRecord::new(
                channel.name.clone(),
                value_enc(&payload, self.model.typing()),
                outcome,
                displaced.as_ref().map(|(entry, _)| entry.enc.clone()),
            );
            let enc = value_enc(&payload, self.model.typing());
            let mut next = state.clone();
            let target = Self::instance_mut(&mut next, ordinal)?;
            store(target, key, queue);
            let following_ordinal = message_occurrence
                .ordinal()
                .checked_add(1)
                .ok_or_else(|| ProtocolRefusal::fault("a-message-ordinal-does-not-overflow"))?;
            target
                .message_ordinals
                .insert((node, path.clone()), following_ordinal);
            target.next_deliveries.insert(message_occurrence.clone(), 1);
            Self::bind(
                target,
                node,
                path,
                Bound {
                    value: Some(payload.clone()),
                    enc: enc.clone(),
                },
            );
            let mut transition = ProtocolTransition::record(
                StepKind::Send,
                path.clone(),
                text.clone(),
                enc,
                payload,
            )
            .recording(record)
            .identifying_message(message_occurrence.clone())
            .flowing(QueueFlow {
                key: fifo_key,
                send_ordered: channel.send_ordered,
                entry: appended,
                before: 0,
                displaced: displaced
                    .as_ref()
                    .map(|(entry, before)| (entry.bytes.clone(), *before)),
            });
            let dropped = match (outcome, &displaced) {
                (SendOutcome::Lost, _) => Some(text.clone()),
                (_, Some((entry, _))) => Some(self.program.text(entry.send)?.to_owned()),
                (SendOutcome::Accepted | SendOutcome::Rejected, None) => None,
            };
            if let Some(send) = dropped {
                transition = transition.removing(QueueEvent {
                    channel: channel.name.clone(),
                    instance: ordinal,
                    send,
                    removal: Removal::Lost,
                });
            }
            if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
            {
                self.normalize(&mut next, ordinal)?;
                gathered.successors.push((transition, next));
            }
        }
        Ok(())
    }

    /// Expand one interval count for a payload, preserving blocked work on
    /// the sending thread until a receive frees capacity.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-206-AC-7", "FR-206-AC-12")]
    #[implements("FSpec-FR-425-AC-15")]
    fn send_interval_count(
        &self,
        state: &ProtocolState<M>,
        gathered: &mut Gathered<M>,
        send: IntervalSend<'_, '_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let IntervalSend {
            ordinal,
            path,
            node,
            after,
            channel,
            text,
            payload,
            key,
            count,
            message,
            next_delivery,
        } = send;
        gathered.budget.charge(ctx)?;
        let instance = Self::instance(state, ordinal)?;
        let append = key.fifo.is_some() || channel.send_ordered;
        let fifo_key = key.fifo.as_ref().map(|fifo| fifo.bytes.clone());
        let mut queue = instance.queues.get(&key).cloned().unwrap_or_default();
        let mut entries = Vec::new();
        let mut entry_displacements = Vec::new();
        let mut appended = Vec::new();
        let mut displaced: Option<(Entry, usize)> = None;
        let mut removals = Vec::new();
        let mut pending = 0;
        for index in 0..count {
            gathered.budget.charge(ctx)?;
            let delivery = next_delivery.checked_add(index).ok_or_else(broken)?;
            let enc = super::identity::shape::queue_entry(
                &message,
                delivery,
                value_enc(&payload, self.model.typing()),
            );
            let entry = Entry {
                send: node,
                message: message.clone(),
                delivery,
                payload: payload.clone(),
                bytes: jcs_with_identity(&enc, gathered.identity)?,
                enc,
                carried: self.memory.send(&state.memory, path),
            };
            let mut entry_displaced = None;
            let Some((outcome, removed)) = send_admission(channel, queue.len()) else {
                pending = count - index;
                break;
            };
            if let Some(at) = removed {
                let removed = queue.remove(at);
                entry_displaced = Some(removed.enc.clone());
                let before = queue[..at.min(queue.len())]
                    .iter()
                    .filter(|queued| queued.bytes == removed.bytes)
                    .count();
                if displaced.is_none() {
                    displaced = Some((removed.clone(), before));
                }
                removals.push(self.program.text(removed.send)?.to_owned());
            } else if outcome == SendOutcome::Lost {
                removals.push(text.to_owned());
            }
            if outcome == SendOutcome::Accepted {
                appended.push(entry.bytes.clone());
                if append {
                    queue.push(entry);
                } else {
                    insert_sorted(&mut queue, entry);
                }
            }
            entries.push(outcome);
            entry_displacements.push(entry_displaced);
        }

        if pending > 0 && entries.is_empty() && appended.is_empty() {
            return Ok(());
        }

        let mut next = state.clone();
        let target = Self::instance_mut(&mut next, ordinal)?;
        store(target, key, queue);
        let payload_enc = value_enc(&payload, self.model.typing());
        if pending > 0 {
            let completed = count.checked_sub(pending).ok_or_else(broken)?;
            let next_delivery = next_delivery.checked_add(completed).ok_or_else(broken)?;
            target
                .next_deliveries
                .insert(message.clone(), next_delivery);
            target.pending_sends.insert(
                (path.clone(), node),
                super::PendingSend {
                    payload: payload.clone(),
                    enc: payload_enc.clone(),
                    remaining: pending,
                    message: message.clone(),
                    next_delivery,
                },
            );
        } else {
            target.pending_sends.remove(&(path.clone(), node));
            let following_ordinal = message
                .ordinal()
                .checked_add(1)
                .ok_or_else(|| ProtocolRefusal::fault("a-message-ordinal-does-not-overflow"))?;
            target
                .message_ordinals
                .insert((node, path.clone()), following_ordinal);
            target.next_deliveries.insert(
                message.clone(),
                next_delivery.checked_add(count).ok_or_else(broken)?,
            );
            Self::bind(
                target,
                node,
                path,
                Bound {
                    value: Some(payload.clone()),
                    enc: payload_enc.clone(),
                },
            );
        }
        let record = SendRecord::interval(
            channel.name.clone(),
            payload_enc.clone(),
            count,
            entries,
            entry_displacements,
            pending,
            displaced.as_ref().map(|(entry, _)| entry.enc.clone()),
        );
        let mut transition = ProtocolTransition::record(
            StepKind::Send,
            path.clone(),
            text.to_owned(),
            payload_enc,
            payload,
        )
        .recording(record)
        .identifying_message(message);
        if let Some(entry) = appended.first() {
            transition = transition.flowing(QueueFlow {
                key: fifo_key,
                send_ordered: channel.send_ordered,
                entry: entry.clone(),
                before: 0,
                displaced: displaced
                    .as_ref()
                    .map(|(entry, before)| (entry.bytes.clone(), *before)),
            });
        }
        for send in removals {
            transition = transition.removing(QueueEvent {
                channel: channel.name.clone(),
                instance: ordinal,
                send,
                removal: Removal::Lost,
            });
        }
        if pending == 0 {
            if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
            {
                self.normalize(&mut next, ordinal)?;
                gathered.successors.push((transition, next));
            }
        } else {
            self.normalize(&mut next, ordinal)?;
            gathered.successors.push((transition, next));
        }
        Ok(())
    }

    /// ST-4: one step per distinct deliverable entry from the `send` the
    /// receive's `of` names whose payload satisfies the constraint: the
    /// head of each `fifo` queue of the channel, any entry of an
    /// `unordered` one. The entry is removed and the binder bound to its
    /// payload.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-731-AC-3")]
    pub(super) fn receive(
        &self,
        state: &ProtocolState<M>,
        step: ThreadStep<'_>,
        after: Cursor,
        gathered: &mut Gathered<M>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ModelKeyExpansionError> {
        let ThreadStep {
            ordinal,
            path,
            node,
        } = step;
        let message = self.message(node)?;
        let channel = self.channel_of(node)?.name.clone();
        let text = self.program.text(node)?.to_owned();
        let instance = Self::instance(state, ordinal)?;
        for (at, entry) in
            self.deliverable(Some(&state.memory), instance, message, gathered.identity)?
        {
            if !self.admits(
                Reader {
                    instance,
                    path,
                    node,
                },
                message.record.constraint,
                (message.record.slot, &entry.payload),
                &state.model,
                &mut gathered.findings,
                ctx,
            )? {
                continue;
            }
            if !self.related_admits(
                instance,
                path,
                node,
                Some(message.record.slot),
                Some(&entry.payload),
                &state.model,
                gathered,
                ctx,
            )? {
                continue;
            }
            let payload = entry.payload.clone();
            let enc = value_enc(&payload, self.model.typing());
            let mut next = state.clone();
            let target = Self::instance_mut(&mut next, ordinal)?;
            let mut queue = target.queues.get(&at.0).cloned().unwrap_or_default();
            let before = equal_before(&queue, at.1);
            let fifo_key = at.0.fifo.as_ref().map(|fifo| fifo.bytes.clone());
            if at.1 < queue.len() {
                queue.remove(at.1);
            }
            store(target, at.0, queue);
            Self::bind(
                target,
                node,
                path,
                Bound {
                    value: Some(payload.clone()),
                    enc: enc.clone(),
                },
            );
            if let Some(carried) = &entry.carried {
                next.memory = self.memory.receive(&next.memory, path, carried);
            }
            let transition = ProtocolTransition::record(
                StepKind::Receive,
                path.clone(),
                text.clone(),
                enc,
                payload,
            )
            .identifying_delivery(DeliveryIdentity::new(entry.message.clone(), entry.delivery))
            .removing(QueueEvent {
                channel: channel.clone(),
                instance: ordinal,
                send: self.program.text(entry.send)?.to_owned(),
                removal: Removal::Received,
            })
            .flowing(QueueFlow {
                key: fifo_key,
                send_ordered: self.channel_of(node)?.send_ordered,
                entry: entry.bytes.clone(),
                before,
                displaced: None,
            });
            if self.fold(&mut next, ordinal, path, node, &mut gathered.findings, ctx)?
                && self.place(&mut next, ordinal, path, after, &mut gathered.findings, ctx)?
            {
                self.normalize(&mut next, ordinal)?;
                gathered.successors.push((transition, next));
            }
        }
        Ok(())
    }

    /// What makes `entry` one choice among a queue's entries: its bytes and,
    /// under a model that carries a race summary, its carried view.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn choice(
        &self,
        memory: Option<&M::Component>,
        entry: &Entry,
        allowance: IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyExpansionError> {
        let mut identity = entry.bytes.clone();
        if let Some(race) = entry
            .carried
            .as_ref()
            .zip(memory)
            .and_then(|(carried, memory)| self.memory.carried_choice_key(memory, carried))
        {
            identity.extend(jcs_with_identity(&race.0, allowance)?);
        }
        Ok(identity)
    }

    /// The distinct deliverable entries for `message` in `instance`, each
    /// with its queue and position; `memory` tells entries of equal bytes
    /// apart by their carried views, and `None` only asks whether any
    /// is deliverable.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn deliverable<'i>(
        &self,
        memory: Option<&M::Component>,
        instance: &'i Instance,
        message: &Message<'_>,
        identity: IdentityLimits,
    ) -> Result<Vec<Delivery<'i>>, ModelKeyExpansionError> {
        let mut found: Vec<Deliverable<'i>> = Vec::new();
        for (key, queue) in &instance.queues {
            if key.channel != message.channel {
                continue;
            }
            let candidates: Vec<(usize, &Entry)> = if key.fifo.is_some() {
                queue.first().map(|head| (0, head)).into_iter().collect()
            } else {
                queue.iter().enumerate().collect()
            };
            let send_ordered = self
                .program
                .channels
                .get(key.channel)
                .ok_or_else(|| ProtocolRefusal::fault("a-queue-names-a-channel"))?
                .send_ordered;
            let mut previous: Option<Vec<u8>> = None;
            for (position, entry) in candidates {
                let identity = self.choice(memory, entry, identity)?;
                // A send-ordered queue keeps equal entries at different
                // positions apart, except that taking either of two
                // adjacent equal entries leaves one sequence (PS-7).
                let distinct = if send_ordered {
                    previous.as_ref() != Some(&identity)
                } else {
                    !found
                        .iter()
                        .any(|(((other, _), _), seen)| other == key && *seen == identity)
                };
                previous = Some(identity.clone());
                if Some(entry.send) == message.from && distinct {
                    found.push((((key.clone(), position), entry), identity));
                }
            }
        }
        Ok(found.into_iter().map(|(delivery, _)| delivery).collect())
    }

    /// PD-4 for a waiting `receive` of instance `ordinal`, over the steps
    /// `prefix` took to reach the state: `constraint` when an entry it could
    /// take fails its constraint; `head-blocked` when its send's entries wait
    /// behind another send's head of a `fifo` queue; `displaced` when none of
    /// its send's entries is queued and the last step of `prefix` that took
    /// one off the channel was a loss; else `empty-queue`.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn receive_cause(
        &self,
        instance: &Instance,
        ordinal: u64,
        node: ProtocolNodeId,
        prefix: &[&ProtocolTransition],
        identity: IdentityLimits,
    ) -> Result<WaitCause, ModelKeyExpansionError> {
        let message = self.message(node)?;
        let channel = self.channel_of(node)?.name.clone();
        if !self
            .deliverable(None, instance, message, identity)?
            .is_empty()
        {
            return Ok(WaitCause::Constraint);
        }
        let queued = instance
            .queues
            .iter()
            .filter(|(key, _)| key.channel == message.channel)
            .flat_map(|(_, queue)| queue.iter())
            .any(|entry| Some(entry.send) == message.from);
        if queued {
            return Ok(WaitCause::HeadBlocked { channel });
        }
        let send = match message.from {
            Some(from) => Some(self.program.text(from)?),
            None => None,
        };
        let last = prefix.iter().rev().find_map(|step| {
            step.removed().filter(|removed| {
                removed.channel == channel
                    && removed.instance == ordinal
                    && Some(removed.send.as_str()) == send
            })
        });
        Ok(match last.map(|removed| removed.removal) {
            Some(Removal::Lost) => WaitCause::Displaced { channel },
            Some(Removal::Received) | None => WaitCause::EmptyQueue { channel },
        })
    }

    /// PD-4 for a waiting `send`: `full-queue` when some payload its
    /// constraint admits waits only on its queue's capacity, else
    /// `constraint`.
    #[implements("FR-206-AC-14")]
    pub(super) fn send_cause(
        &self,
        state: &ProtocolState<M>,
        instance: &Instance,
        path: &ThreadPath,
        node: ProtocolNodeId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<WaitCause, ExpansionFailure> {
        let message = self.message(node)?;
        let channel = self.channel_of(node)?;
        let mut budget = self.model.budget();
        let mut findings = Vec::new();
        let payloads = self
            .record_candidates(Reader { instance, path, node }, &message.record, &state.model, &mut budget, ctx)?
            .ok_or_else(|| ProtocolRefusal::fault("a-channel-type-is-bounded"))?;
        for payload in payloads {
            if self.admits(
                Reader {
                    instance,
                    path,
                    node,
                },
                message.record.constraint,
                (message.record.slot, &payload),
                &state.model,
                &mut findings,
                ctx,
            )? {
                return Ok(WaitCause::FullQueue {
                    channel: channel.name.clone(),
                });
            }
        }
        Ok(WaitCause::Constraint)
    }

    /// ST-5: every `duplicate` and `lose` its channels' delivery premises
    /// admit, over every queue of every live instance.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FSpec-FR-425-AC-15")]
    pub(super) fn channel_steps(
        &self,
        state: &ProtocolState<M>,
        gathered: &mut Gathered<M>,
    ) -> Result<(), ModelKeyExpansionError> {
        for (ordinal, instance) in &state.instances {
            for (key, queue) in &instance.queues {
                let channel = self
                    .program
                    .channels
                    .get(key.channel)
                    .ok_or_else(|| ProtocolRefusal::fault("a-queue-names-a-channel"))?;
                let mut results: Vec<(StepKind, Vec<Vec<u8>>)> = Vec::new();
                for (position, entry) in queue.iter().enumerate() {
                    let mut variants = Vec::new();
                    if channel.duplicates() && queue.len() < channel.capacity {
                        let mut copied = queue.clone();
                        let next_delivery = instance
                            .next_deliveries
                            .get(&entry.message)
                            .copied()
                            .unwrap_or(entry.delivery.checked_add(1).ok_or_else(|| {
                                ProtocolRefusal::fault("a-delivery-index-does-not-overflow")
                            })?);
                        let delivery = DeliveryIdentity::new(entry.message.clone(), next_delivery);
                        let encoded = super::identity::shape::queue_entry(
                            &entry.message,
                            next_delivery,
                            value_enc(&entry.payload, self.model.typing()),
                        );
                        let duplicate = Entry {
                            delivery: next_delivery,
                            enc: encoded.clone(),
                            bytes: jcs_with_identity(&encoded, gathered.identity)?,
                            ..entry.clone()
                        };
                        if key.fifo.is_some() || channel.send_ordered {
                            copied.push(duplicate);
                        } else {
                            insert_sorted(&mut copied, duplicate);
                        }
                        variants.push((StepKind::Duplicate, copied, Some(delivery)));
                    }
                    if channel.loses() {
                        let mut lost = queue.clone();
                        lost.remove(position);
                        variants.push((StepKind::Lose, lost, None));
                    }
                    for (kind, changed, delivery) in variants {
                        let bytes: Vec<Vec<u8>> = changed
                            .iter()
                            .map(|queued| {
                                self.choice(Some(&state.memory), queued, gathered.identity)
                            })
                            .collect::<Result<_, _>>()?;
                        if results
                            .iter()
                            .any(|(seen, result)| *seen == kind && *result == bytes)
                        {
                            continue;
                        }
                        results.push((kind, bytes));
                        let mut next = state.clone();
                        let target = Self::instance_mut(&mut next, *ordinal)?;
                        if let Some(delivery) = &delivery {
                            let following = delivery.index().checked_add(1).ok_or_else(broken)?;
                            target
                                .next_deliveries
                                .insert(delivery.message().clone(), following);
                        }
                        store(target, key.clone(), changed);
                        let mut transition = ProtocolTransition::channel(
                            kind,
                            channel.name.clone(),
                            *ordinal,
                            entry.enc.clone(),
                        );
                        if let Some(delivery) = delivery {
                            transition = transition.identifying_delivery(delivery);
                        }
                        transition = transition.flowing(QueueFlow {
                            key: key.fifo.as_ref().map(|fifo| fifo.bytes.clone()),
                            send_ordered: channel.send_ordered,
                            entry: entry.bytes.clone(),
                            before: equal_before(queue, position),
                            displaced: None,
                        });
                        if kind == StepKind::Lose {
                            transition = transition.removing(QueueEvent {
                                channel: channel.name.clone(),
                                instance: *ordinal,
                                send: self.program.text(entry.send)?.to_owned(),
                                removal: Removal::Lost,
                            });
                        }
                        gathered.successors.push((transition, next));
                    }
                }
            }
        }
        Ok(())
    }
}

/// Set the queue `key` of `instance` to `queue`; an empty queue leaves the
/// state (PS-8).
fn store(instance: &mut Instance, key: QueueKey, queue: Vec<Entry>) {
    if queue.is_empty() {
        instance.queues.remove(&key);
    } else {
        instance.queues.insert(key, queue);
    }
}

#[cfg(test)]
mod delivery_index_tests {
    use super::{package_evaluation_failure, resume_delivery_index};
    use crate::simulation::model::ModelKeyExpansionError;
    use crate::simulation::protocol::{DeliveryIdentity, MessageOccurrence, ThreadPath};
    use crate::simulation::{cancelled_stop, ExpansionFailure};
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[test]
    fn a_pending_interval_resumes_after_a_duplicate_reserved_an_index() {
        let message = MessageOccurrence::new(4, "Main/Send".to_owned(), ThreadPath::root(4), 0);
        let partial_entries = 2_u64;
        let pending_next = partial_entries;
        let duplicate = DeliveryIdentity::new(message.clone(), pending_next);
        let reserved_next = duplicate.index() + 1;

        let resumed = resume_delivery_index(pending_next, Some(reserved_next));
        let resumed_delivery = DeliveryIdentity::new(message, resumed);
        assert_eq!(duplicate.index(), 2);
        assert_eq!(resumed_delivery.index(), 3);
        assert_ne!(duplicate, resumed_delivery);
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn package_key_cancellation_remains_an_expansion_stop() {
        let failure = filament_eval::CallFailure::Cancelled(CancelCause::Requested);
        let ModelKeyExpansionError::Expansion(stop) = package_evaluation_failure(failure) else {
            panic!("cancellation must stay an expansion stop");
        };
        assert_eq!(stop, cancelled_stop());
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn package_key_resource_failure_remains_an_incomplete_stop() {
        let failure = filament_eval::CallFailure::Storage {
            parameter: 0,
            stop: filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
                class: filament_exact::StorageClass::Workspace,
                bound: 1,
                requested: filament_exact::Needed::Exact(2),
            }),
        };
        let ModelKeyExpansionError::Expansion(stop) = package_evaluation_failure(failure) else {
            panic!("resource failure must stay an expansion stop");
        };
        assert_eq!(stop.catalog_code().code(), "resource_exhausted");
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn package_key_limit_remains_an_incomplete_stop() {
        let failure = filament_eval::CallFailure::Limit(filament_eval::PrepareLimitReached {
            setting: filament_eval::PrepareSetting::CodeBytes,
            bound: 8,
            actual: 9,
        });
        let ModelKeyExpansionError::Expansion(stop) = package_evaluation_failure(failure) else {
            panic!("package preparation limit must stay an expansion stop");
        };
        assert_eq!(
            stop.catalog_code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "stage_limit_exceeded",
                "prepare.code_bytes",
            )
        );
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7")]
    #[test]
    fn package_key_failure_keeps_the_evaluator_error_as_its_source() {
        let failure = filament_eval::CallFailure::Fault(
            filament_semantic_value::catalog::InternalFault::new("S6a", "test-fault"),
        );
        let error = package_evaluation_failure(failure);
        let source = std::error::Error::source(&error).expect("model key fault is the source");
        assert!(source.is::<fsl_foundation::diagnostic::FaultEnvelope>());
        let source = std::error::Error::source(source).expect("fault envelope is the source");
        assert!(source.is::<filament_eval::CallFailure>());
    }
}
