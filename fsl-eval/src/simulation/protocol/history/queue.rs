// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native queue-entry data plus immutable sender evidence.

use ix_trace_rs::implements;

use std::sync::Arc;

use filament_checked::model::protocol::ProtocolNodeId;
use filament_exact::{Charge, ChargePoint, Integer};
use fsl_foundation::budget::DiagnosticBudget;

use super::admission::ProjectionStop;
use super::producer::ProducerIndex;
use crate::simulation::model::ModelKeyError;
use crate::simulation::protocol::identity::MessageOccurrence;
use crate::simulation::protocol::ProtocolRefusal;

/// The original native queue-key owner, retaining just its comparison column.
/// Ordinary execution additionally retains the display encoding in FifoKey.
pub(super) type QueueKey = crate::simulation::protocol::QueueKey<Vec<u8>>;
use crate::simulation::EncodingRefusal;

/// Minted by the actual native send/delivery producer. Message and delivery
/// fields are copied from that production, never inferred from a current
/// sender binding, an equal payload, or a reusable thread/instance ordinal.
pub(super) struct Entry {
    pub(super) send: ProtocolNodeId,
    pub(super) message: Arc<MessageOccurrence>,
    pub(super) delivery: u64,
    pub(super) sender: ProducerIndex,
    pub(super) start: ProducerIndex,
    /// Actual native queue encoding, used ONLY for native queue order.
    /// It is not decoded to recover the original typed payload/provenance.
    pub(super) bytes: Arc<Vec<u8>>,
}

/// The original instance/path/node pending-send product. It may outlive the
/// visible thread record; native ordinal reuse must resume this exact payload,
/// rather than a currently equal binder or a newly manufactured send value.
pub(super) struct PendingSend {
    pub(super) start: ProducerIndex,
    pub(super) node: ProtocolNodeId,
    pub(super) path: crate::simulation::protocol::identity::ThreadPath,
    pub(super) sender: ProducerIndex,
    pub(super) remaining: u64,
    pub(super) message: Arc<MessageOccurrence>,
    pub(super) next_delivery: u64,
    pub(super) key: Arc<QueueKey>,
}

struct NextDelivery {
    start: ProducerIndex,
    message: Arc<MessageOccurrence>,
    next: u64,
}

struct Queue {
    key: Arc<QueueKey>,
    start: ProducerIndex,
    entries: Vec<Arc<Entry>>,
}

/// A native admission decision includes the actual selected positions.
/// The generator emits these while performing the original queue operation;
/// this module never re-solves sender admission or searches its history.
pub(super) enum Change {
    Send {
        key: Arc<QueueKey>,
        start: ProducerIndex,
        entry: Arc<Entry>,
        insert: Option<usize>,
        displaced: Option<usize>,
        next_delivery: u64,
    },
    Receive {
        key: Arc<QueueKey>,
        start: ProducerIndex,
        position: usize,
        of: ProtocolNodeId,
    },
    Duplicate {
        key: Arc<QueueKey>,
        start: ProducerIndex,
        source: usize,
        insert: usize,
        entry: Arc<Entry>,
    },
    Lose {
        key: Arc<QueueKey>,
        start: ProducerIndex,
        position: usize,
    },
    Finish {
        start: ProducerIndex,
    },
}

impl Change {
    /// Copy only the original admitted queue plan's real outgoing handles.
    /// Sender/admission choices and delivery labels are never recomputed.
    #[implements("FR-226-AC-11", "FR-226-AC-13")]
    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let references = match self {
            Self::Send { .. } | Self::Duplicate { .. } => 2,
            Self::Receive { .. } | Self::Lose { .. } => 1,
            Self::Finish { .. } => 0,
        };
        super::driver::work(owner, references + 1)?;
        owner
            .retain(u64::try_from(references * 8).map_err(|_| super::driver::overflow())?)
            .map_err(ProjectionStop::Owned)?;
        Ok(match self {
            Self::Send {
                key,
                start,
                entry,
                insert,
                displaced,
                next_delivery,
            } => Self::Send {
                key: Arc::clone(key),
                start: *start,
                entry: Arc::clone(entry),
                insert: *insert,
                displaced: *displaced,
                next_delivery: *next_delivery,
            },
            Self::Receive {
                key,
                start,
                position,
                of,
            } => Self::Receive {
                key: Arc::clone(key),
                start: *start,
                position: *position,
                of: *of,
            },
            Self::Duplicate {
                key,
                start,
                source,
                insert,
                entry,
            } => Self::Duplicate {
                key: Arc::clone(key),
                start: *start,
                source: *source,
                insert: *insert,
                entry: Arc::clone(entry),
            },
            Self::Lose {
                key,
                start,
                position,
            } => Self::Lose {
                key: Arc::clone(key),
                start: *start,
                position: *position,
            },
            Self::Finish { start } => Self::Finish { start: *start },
        })
    }
}

pub(super) enum QueueStop {
    Admission(ProjectionStop),
    Invariant(ProtocolRefusal),
}
impl From<ProjectionStop> for QueueStop {
    fn from(stop: ProjectionStop) -> Self {
        Self::Admission(stop)
    }
}

pub(super) struct Queues {
    queues: Vec<Queue>,
    next_deliveries: Vec<NextDelivery>,
    pending: Vec<Arc<PendingSend>>,
}

impl Queues {
    pub(super) fn new() -> Self {
        Self {
            queues: Vec::new(),
            next_deliveries: Vec::new(),
            pending: Vec::new(),
        }
    }

    pub(super) fn has_pending(&self) -> bool {
        !self.pending.is_empty()
    }

    /// Pair the actual queue/frame evidence columns before producer alpha
    /// comparison. Distinct sender occurrences are never identified by payload.
    /// Label projection is selected only by the native identity-read/pending/
    /// ordering rules in the enclosing Native owner.
    pub(super) fn match_key_roots<E: From<ProjectionStop>>(
        &self,
        other: &Self,
        keep_messages: bool,
        keep_deliveries: bool,
        owner: &DiagnosticBudget,
        mut roots: impl FnMut(ProducerIndex, ProducerIndex) -> Result<(), E>,
    ) -> Result<bool, E> {
        if self.queues.len() != other.queues.len() || self.pending.len() != other.pending.len() {
            return Ok(false);
        }
        for (left, right) in self.queues.iter().zip(&other.queues) {
            work(owner, 1)?;
            if left.entries.len() != right.entries.len()
                || !key_equal(&left.key, &right.key, owner)?
            {
                return Ok(false);
            }
            roots(left.start, right.start)?;
            for (left, right) in left.entries.iter().zip(&right.entries) {
                work(owner, 1)?;
                if left.send != right.send
                    || !message_group_equal(&left.message, &right.message, owner)?
                    || (keep_messages && left.message.ordinal() != right.message.ordinal())
                    || (keep_deliveries && left.delivery != right.delivery)
                {
                    return Ok(false);
                }
                roots(left.start, right.start)?;
                roots(left.sender, right.sender)?;
            }
        }
        for (left, right) in self.pending.iter().zip(&other.pending) {
            work(owner, 1)?;
            if left.node != right.node
                || left.remaining != right.remaining
                || left.next_delivery != right.next_delivery
                || !super::native::equal_path(&left.path, &right.path, owner)?
                || !message_equal(&left.message, &right.message, owner)?
                || !key_equal(&left.key, &right.key, owner)?
            {
                return Ok(false);
            }
            roots(left.start, right.start)?;
            roots(left.sender, right.sender)?;
        }
        if keep_deliveries {
            if self.next_deliveries.len() != other.next_deliveries.len() {
                return Ok(false);
            }
            for (left, right) in self.next_deliveries.iter().zip(&other.next_deliveries) {
                work(owner, 1)?;
                if left.next != right.next || !message_equal(&left.message, &right.message, owner)?
                {
                    return Ok(false);
                }
                roots(left.start, right.start)?;
            }
        }
        Ok(true)
    }

    /// Compare queue-only successors of ONE unchanged joint configuration.
    /// The caller establishes identical frames, trace, controls, lineage and
    /// warning history by construction; this is not a general state key.
    /// Sender/start roots and authored message occurrences remain exact.
    pub(super) fn same_delivery_projection(
        &self,
        other: &Self,
        delivery_read: bool,
        owner: &DiagnosticBudget,
    ) -> Result<bool, ProjectionStop> {
        work(owner, 1)?;
        if self.queues.len() != other.queues.len() || self.pending.len() != other.pending.len() {
            return Ok(false);
        }
        // Unordered native entry-byte order can depend on delivery text. Keep
        // those labels until the original native edge-lifting recipe is shared.
        // A pending interval likewise retains the original concrete labels.
        work(
            owner,
            self.queues
                .len()
                .checked_add(other.queues.len())
                .ok_or_else(overflow)?,
        )?;
        let unordered = self
            .queues
            .iter()
            .chain(&other.queues)
            .any(|q| q.key.fifo.is_none());
        let projection = crate::simulation::protocol::cycle::DeliveryProjection::new(
            delivery_read,
            !self.pending.is_empty() || !other.pending.is_empty(),
        );
        let concrete = unordered || projection.is_concrete();
        work(owner, self.pending.len())?;
        for (left, right) in self.pending.iter().zip(&other.pending) {
            // Copying a configuration preserves this actual immutable product.
            // Different products remain distinct even when their values agree.
            if !Arc::ptr_eq(left, right) {
                return Ok(false);
            }
        }
        for (left, right) in self.queues.iter().zip(&other.queues) {
            work(owner, 1)?;
            if left.start != right.start
                || left.entries.len() != right.entries.len()
                || !key_equal(&left.key, &right.key, owner)?
            {
                return Ok(false);
            }
            for (position, (left, right)) in left.entries.iter().zip(&right.entries).enumerate() {
                work(owner, 1)?;
                let rank = u64::try_from(position).map_err(|_| overflow())?;
                let same_label = if concrete {
                    left.delivery == right.delivery
                } else {
                    projection.entry(left.delivery, rank) == projection.entry(right.delivery, rank)
                };
                if left.sender != right.sender
                    || left.start != right.start
                    || left.send != right.send
                    || !same_label
                    || !message_equal(&left.message, &right.message, owner)?
                {
                    return Ok(false);
                }
            }
        }
        if concrete {
            if self.next_deliveries.len() != other.next_deliveries.len() {
                return Ok(false);
            }
            for (left, right) in self.next_deliveries.iter().zip(&other.next_deliveries) {
                work(owner, 1)?;
                if left.start != right.start
                    || left.next != right.next
                    || !message_equal(&left.message, &right.message, owner)?
                {
                    return Ok(false);
                }
            }
        }
        // In the unread FIFO case the next label affects only a future opaque
        // delivery identity. Counts, positions and frozen sender roots above
        // remain exact, including the empty-queue case of the native projection.
        Ok(true)
    }

    /// Return the actual queue. The caller ranges its actual entries and
    /// applies the native named-send/constraint rule to their original roots.
    pub(super) fn entries(
        &self,
        key: &QueueKey,
        start: ProducerIndex,
        owner: &DiagnosticBudget,
    ) -> Result<&[Arc<Entry>], ProjectionStop> {
        Ok(match self.position(key, start, owner)? {
            Some(index) => self.queues[index].entries.as_slice(),
            None => &[],
        })
    }

    /// Visit actual positions without identifying entries by payload bytes.
    /// FIFO considers only its head, while unordered queues range every entry.
    /// Keeping distinct sender roots here precedes endpoint projection and
    /// cannot mix origins from equal records admitted by different sends.
    pub(super) fn visit_deliverable<E: From<ProjectionStop>>(
        &self,
        channel: usize,
        start: ProducerIndex,
        from: Option<ProtocolNodeId>,
        owner: &DiagnosticBudget,
        mut visit: impl FnMut(&Arc<QueueKey>, usize, &Arc<Entry>) -> Result<(), E>,
    ) -> Result<(), E> {
        work(owner, self.queues.len())?;
        for queue in &self.queues {
            if queue.start != start || queue.key.channel != channel {
                continue;
            }
            let limit = if queue.key.fifo.is_some() {
                queue.entries.len().min(1)
            } else {
                queue.entries.len()
            };
            work(owner, limit)?;
            for (position, entry) in queue.entries.iter().take(limit).enumerate() {
                if Some(entry.send) == from {
                    visit(&queue.key, position, entry)?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn copy(&self, owner: &DiagnosticBudget) -> Result<Self, ProjectionStop> {
        let mut queues = super::driver::capacity(self.queues.len(), owner)?;
        for queue in &self.queues {
            let mut entries = reserve(queue.entries.len(), 8, owner)?;
            for entry in &queue.entries {
                entries.push(Arc::clone(entry));
            }
            owner.retain(8).map_err(ProjectionStop::Owned)?;
            let ready = Queue {
                key: Arc::clone(&queue.key),
                start: queue.start,
                entries,
            };
            super::driver::push_ready(&mut queues, ready, 256, owner)?;
        }
        let mut next_deliveries = reserve(self.next_deliveries.len(), 256 + 8, owner)?;
        for next in &self.next_deliveries {
            next_deliveries.push(NextDelivery {
                start: next.start,
                message: Arc::clone(&next.message),
                next: next.next,
            });
        }
        let mut pending = reserve(self.pending.len(), 8, owner)?;
        for send in &self.pending {
            pending.push(Arc::clone(send));
        }
        Ok(Self {
            queues,
            next_deliveries,
            pending,
        })
    }

    pub(super) fn apply(
        &mut self,
        change: Change,
        owner: &DiagnosticBudget,
    ) -> Result<(), QueueStop> {
        match change {
            Change::Finish { start } => {
                work(owner, self.queues.len())?;
                self.queues.retain(|queue| queue.start != start);
                work(owner, self.next_deliveries.len())?;
                self.next_deliveries.retain(|next| next.start != start);
                work(owner, self.pending.len())?;
                self.pending.retain(|send| send.start != start);
            }
            Change::Send {
                key,
                start,
                entry,
                insert,
                displaced,
                next_delivery,
            } => {
                if entry.start != start {
                    return Err(invalid_position());
                }
                // The original native send supplies its resulting counter:
                // ordinary send one, interval sends their actual reserved end.
                self.set_delivery(start, &entry.message, next_delivery, owner)?;
                let index = self.ensure(key, start, owner)?;
                let entries = &mut self.queues[index].entries;
                if let Some(position) = displaced {
                    remove(entries, position, owner)?;
                }
                if let Some(position) = insert {
                    insert_entry(entries, position, entry, owner)?;
                }
            }
            Change::Receive {
                key,
                start,
                position,
                of,
            } => {
                let index = self.required(&key, start, owner)?;
                let entries = &mut self.queues[index].entries;
                let entry = entries.get(position).ok_or_else(invalid_position)?;
                if entry.send != of {
                    return Err(invalid_position());
                }
                remove(entries, position, owner)?;
            }
            Change::Duplicate {
                key,
                start,
                source,
                insert,
                entry,
            } => {
                let index = self.required(&key, start, owner)?;
                let entries = &mut self.queues[index].entries;
                let original = entries.get(source).ok_or_else(invalid_position)?;
                work(owner, 1)?;
                // This is a retained evidence reference comparison, not a
                // native canonical identity or payload equality test.
                if original.sender != entry.sender || original.start != entry.start {
                    return Err(invalid_position());
                }
                let following = entry.delivery.checked_add(1).ok_or_else(|| {
                    QueueStop::Invariant(ProtocolRefusal::fault(
                        "a-delivery-index-does-not-overflow",
                    ))
                })?;
                owner.retain(8).map_err(ProjectionStop::Owned)?;
                let message = Arc::clone(&entry.message);
                insert_entry(entries, insert, entry, owner)?;
                self.set_delivery(start, &message, following, owner)?;
            }
            Change::Lose {
                key,
                start,
                position,
            } => {
                let index = self.required(&key, start, owner)?;
                remove(&mut self.queues[index].entries, position, owner)?;
            }
        }
        // No live queue root remains after its final receipt/loss. The
        // producer arena's reachability collector can now release the sender
        // unless another binding, duplicate, active context or witness owns it.
        work(owner, self.queues.len())?;
        self.queues.retain(|queue| !queue.entries.is_empty());
        Ok(())
    }

    pub(super) fn visit_entries<E: From<ProjectionStop>>(
        &self,
        owner: &DiagnosticBudget,
        mut visit: impl FnMut(
            &Arc<QueueKey>,
            ProducerIndex,
            usize,
            &[Arc<Entry>],
            &Arc<Entry>,
        ) -> Result<(), E>,
    ) -> Result<(), E> {
        work(owner, self.queues.len())?;
        for queue in &self.queues {
            work(owner, queue.entries.len())?;
            for (position, entry) in queue.entries.iter().enumerate() {
                visit(&queue.key, queue.start, position, &queue.entries, entry)?;
            }
        }
        Ok(())
    }

    /// Use the ORIGINAL shared native overflow policy, then the original
    /// upper-bound insertion order on these actual queue-entry JCS bytes.
    pub(super) fn send_plan(
        &self,
        key: &QueueKey,
        start: ProducerIndex,
        bytes: &[u8],
        channel: &crate::simulation::protocol::program::Channel<'_>,
        owner: &DiagnosticBudget,
    ) -> Result<
        Option<(
            crate::simulation::protocol::identity::SendOutcome,
            Option<usize>,
            Option<usize>,
        )>,
        ProjectionStop,
    > {
        let entries = self.entries(key, start, owner)?;
        let Some((outcome, displaced)) =
            crate::simulation::protocol::channel::send_admission(channel, entries.len())
        else {
            return Ok(None);
        };
        let insert = if outcome == crate::simulation::protocol::identity::SendOutcome::Accepted {
            if key.fifo.is_some() || channel.send_ordered {
                Some(entries.len() - usize::from(displaced.is_some()))
            } else {
                let mut at = 0;
                for (position, entry) in entries.iter().enumerate() {
                    work(owner, 1)?;
                    if Some(position) == displaced {
                        continue;
                    }
                    // Byte comparison allocates no private working storage.
                    work(owner, entry.bytes.len().min(bytes.len()).saturating_add(1))?;
                    if entry.bytes.as_slice() <= bytes {
                        at += 1;
                    } else {
                        break;
                    }
                }
                Some(at)
            }
        } else {
            None
        };
        Ok(Some((outcome, insert, displaced)))
    }

    pub(super) fn pending(
        &self,
        start: ProducerIndex,
        path: &crate::simulation::protocol::identity::ThreadPath,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<Option<&Arc<PendingSend>>, ProjectionStop> {
        for send in &self.pending {
            work(owner, 1)?;
            if send.start == start
                && send.node == node
                && super::native::equal_path(&send.path, path, owner)?
            {
                return Ok(Some(send));
            }
        }
        Ok(None)
    }

    pub(super) fn store_pending(
        &mut self,
        send: Arc<PendingSend>,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for current in &mut self.pending {
            work(owner, 1)?;
            if current.start == send.start
                && current.node == send.node
                && super::native::equal_path(&current.path, &send.path, owner)?
            {
                *current = send;
                return Ok(());
            }
        }
        owner.retain(8).map_err(ProjectionStop::Owned)?;
        self.pending
            .try_reserve_exact(1)
            .map_err(|_| allocation::<Arc<PendingSend>>(self.pending.len().saturating_add(1)))?;
        self.pending.push(send);
        Ok(())
    }

    pub(super) fn clear_pending(
        &mut self,
        start: ProducerIndex,
        path: &crate::simulation::protocol::identity::ThreadPath,
        node: ProtocolNodeId,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        let mut at = 0;
        while at < self.pending.len() {
            work(owner, 1)?;
            let current = &self.pending[at];
            if current.start == start
                && current.node == node
                && super::native::equal_path(&current.path, path, owner)?
            {
                work(owner, self.pending.len() - at)?;
                self.pending.remove(at);
            } else {
                at += 1;
            }
        }
        Ok(())
    }

    pub(super) fn reserved_delivery(
        &self,
        start: ProducerIndex,
        message: &MessageOccurrence,
        owner: &DiagnosticBudget,
    ) -> Result<Option<u64>, ProjectionStop> {
        for next in &self.next_deliveries {
            work(owner, 1)?;
            if next.start == start && message_equal(&next.message, message, owner)? {
                return Ok(Some(next.next));
            }
        }
        Ok(None)
    }

    pub(super) fn visit_roots<E: From<ProjectionStop>>(
        &self,
        owner: &DiagnosticBudget,
        mut visit: impl FnMut(ProducerIndex) -> Result<(), E>,
    ) -> Result<(), E> {
        work(owner, self.queues.len())?;
        for queue in &self.queues {
            visit(queue.start)?;
            work(owner, queue.entries.len())?;
            for entry in &queue.entries {
                visit(entry.sender)?;
                visit(entry.start)?;
            }
        }
        work(owner, self.next_deliveries.len())?;
        for next in &self.next_deliveries {
            visit(next.start)?;
        }
        work(owner, self.pending.len())?;
        for send in &self.pending {
            visit(send.start)?;
            visit(send.sender)?;
        }
        Ok(())
    }

    /// The native per-instance counter survives removal of its final queued
    /// entry. Its fallback is allowed only when the native counter is absent.
    pub(super) fn next_delivery(
        &self,
        entry: &Entry,
        owner: &DiagnosticBudget,
    ) -> Result<u64, QueueStop> {
        for next in &self.next_deliveries {
            work(owner, 1)?;
            if next.start == entry.start && message_equal(&next.message, &entry.message, owner)? {
                return Ok(next.next);
            }
        }
        entry.delivery.checked_add(1).ok_or_else(|| {
            QueueStop::Invariant(ProtocolRefusal::fault("a-delivery-index-does-not-overflow"))
        })
    }

    pub(super) fn set_delivery(
        &mut self,
        start: ProducerIndex,
        message: &Arc<MessageOccurrence>,
        following: u64,
        owner: &DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        for next in &mut self.next_deliveries {
            work(owner, 1)?;
            if next.start == start && message_equal(&next.message, message, owner)? {
                next.next = following;
                return Ok(());
            }
        }
        owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
        self.next_deliveries
            .try_reserve_exact(1)
            .map_err(|_| allocation::<NextDelivery>(self.next_deliveries.len() + 1))?;
        self.next_deliveries.push(NextDelivery {
            start,
            message: Arc::clone(message),
            next: following,
        });
        Ok(())
    }

    fn position(
        &self,
        key: &QueueKey,
        start: ProducerIndex,
        owner: &DiagnosticBudget,
    ) -> Result<Option<usize>, ProjectionStop> {
        for (index, queue) in self.queues.iter().enumerate() {
            // FIFO keys are actual native canonical bytes. Admission is
            // charged before comparing them, not after a denied operation.
            let bytes = key
                .fifo
                .as_ref()
                .map_or(0, Vec::len)
                .checked_add(queue.key.fifo.as_ref().map_or(0, Vec::len))
                .and_then(|n| n.checked_add(1))
                .ok_or_else(overflow)?;
            work(owner, bytes)?;
            if queue.start == start && queue.key.as_ref() == key {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }
    fn required(
        &self,
        key: &QueueKey,
        start: ProducerIndex,
        owner: &DiagnosticBudget,
    ) -> Result<usize, QueueStop> {
        Ok(self
            .position(key, start, owner)?
            .ok_or_else(invalid_position)?)
    }
    fn ensure(
        &mut self,
        key: Arc<QueueKey>,
        start: ProducerIndex,
        owner: &DiagnosticBudget,
    ) -> Result<usize, ProjectionStop> {
        if let Some(index) = self.position(&key, start, owner)? {
            return Ok(index);
        }
        owner.retain(256 + 8).map_err(ProjectionStop::Owned)?;
        self.queues
            .try_reserve_exact(1)
            .map_err(|_| allocation::<Queue>(self.queues.len() + 1))?;
        let index = self.queues.len();
        self.queues.push(Queue {
            key,
            start,
            entries: Vec::new(),
        });
        Ok(index)
    }
}

fn insert_entry(
    entries: &mut Vec<Arc<Entry>>,
    position: usize,
    entry: Arc<Entry>,
    owner: &DiagnosticBudget,
) -> Result<(), QueueStop> {
    if position > entries.len() {
        return Err(invalid_position());
    }
    work(owner, entries.len() - position + 1)?;
    owner.retain(8).map_err(ProjectionStop::Owned)?;
    entries
        .try_reserve_exact(1)
        .map_err(|_| allocation::<Arc<Entry>>(entries.len() + 1))?;
    entries.insert(position, entry);
    Ok(())
}
fn remove(
    entries: &mut Vec<Arc<Entry>>,
    position: usize,
    owner: &DiagnosticBudget,
) -> Result<(), QueueStop> {
    if position >= entries.len() {
        return Err(invalid_position());
    }
    work(owner, entries.len() - position)?;
    entries.remove(position);
    Ok(())
}
fn reserve<T>(
    entries: usize,
    entry: u64,
    owner: &DiagnosticBudget,
) -> Result<Vec<T>, ProjectionStop> {
    work(owner, entries)?;
    let bytes = u64::try_from(entries)
        .ok()
        .and_then(|n| n.checked_mul(entry))
        .and_then(|n| n.checked_add(256))
        .ok_or_else(overflow)?;
    owner.retain(bytes).map_err(ProjectionStop::Owned)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(entries)
        .map_err(|_| allocation::<T>(entries))?;
    Ok(values)
}
fn allocation<T>(entries: usize) -> ProjectionStop {
    match entries.checked_mul(std::mem::size_of::<T>()) {
        Some(requested) => {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        }
        None => overflow(),
    }
}
fn invalid_position() -> QueueStop {
    QueueStop::Invariant(ProtocolRefusal::fault(
        "a-native-queue-effect-names-its-selected-entry",
    ))
}
fn work(owner: &DiagnosticBudget, units: usize) -> Result<(), ProjectionStop> {
    owner
        .charge(
            Charge::new(ChargePoint::GraphEdge)
                .work(Integer::from(u64::try_from(units).map_err(|_| overflow())?)),
        )
        .map_err(ProjectionStop::Owned)
}
fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}

fn key_equal(
    left: &QueueKey,
    right: &QueueKey,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    let bytes = left
        .fifo
        .as_ref()
        .map_or(0, Vec::len)
        .checked_add(right.fifo.as_ref().map_or(0, Vec::len))
        .and_then(|n| n.checked_add(1))
        .ok_or_else(overflow)?;
    work(owner, bytes)?;
    Ok(left == right)
}

fn message_group_equal(
    left: &MessageOccurrence,
    right: &MessageOccurrence,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    if !super::native::equal_path(left.path(), right.path(), owner)? {
        return Ok(false);
    }
    work(
        owner,
        left.node()
            .len()
            .checked_add(right.node().len())
            .ok_or_else(overflow)?,
    )?;
    Ok(left.instance() == right.instance() && left.node() == right.node())
}

fn message_equal(
    left: &MessageOccurrence,
    right: &MessageOccurrence,
    owner: &DiagnosticBudget,
) -> Result<bool, ProjectionStop> {
    if !super::native::equal_path(left.path(), right.path(), owner)? {
        return Ok(false);
    }
    let bytes = left
        .node()
        .len()
        .checked_add(right.node().len())
        .ok_or_else(overflow)?;
    work(owner, bytes)?;
    Ok(left.instance() == right.instance()
        && left.ordinal() == right.ordinal()
        && left.node() == right.node())
}
