// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-205: identity-label canonical states, separate from concrete execution.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::model::protocol::ProtocolNodeId;
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;

use super::identity::{DeliveryIdentity, MessageOccurrence, ProtocolTransition, ThreadPath};
use super::memory::MemoryModel;
use super::{Entry, ProtocolRefusal, ProtocolState, ProtocolSystem};
use crate::simulation::model::encode::{value_enc, Enc, Typing};
use crate::simulation::model::ModelKeyExpansionError;
use crate::simulation::{Bounded, ExpansionStop, StateKey, TransitionSystem};
use fsl_foundation::diagnostic::EncodingRefusal;

/// Which business-effect identities a checked item reads (FR-205 "Read
/// business-effect ordinals stay apart"). A read effect node keeps its
/// occurrence ordinals in the cycle key; an unread one canonicalizes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EffectReads {
    /// Exactly these effect nodes are read.
    Nodes(BTreeSet<ProtocolNodeId>),
    /// Which effect nodes are read is not known, so every one counts as read:
    /// the key only ever keeps more distinctions than needed.
    All,
}

impl EffectReads {
    /// No effect node is read.
    #[must_use]
    pub const fn none() -> Self {
        Self::Nodes(BTreeSet::new())
    }

    /// Whether the effect node `node` is read.
    #[must_use]
    pub fn reads(&self, node: ProtocolNodeId) -> bool {
        match self {
            Self::Nodes(nodes) => nodes.contains(&node),
            Self::All => true,
        }
    }
}

/// The identity reads of one checked item that FR-205's cycle key keeps
/// apart: message and delivery reads by qualified channel name, effect
/// reads by protocol node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CycleReads {
    /// Qualified channel names whose message identities are read.
    pub message: BTreeSet<String>,
    /// Qualified channel names whose delivery identities are read.
    pub delivery: BTreeSet<String>,
    /// The business-effect nodes whose occurrence identities are read.
    pub effect: EffectReads,
}

impl CycleReads {
    /// An item that reads no step identity.
    #[must_use]
    pub const fn unread() -> Self {
        Self {
            message: BTreeSet::new(),
            delivery: BTreeSet::new(),
            effect: EffectReads::none(),
        }
    }
}

/// The protocol control nodes a temporal clause reads an identity of, by
/// field (FSpec FR-828).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ClauseStepReads {
    /// Protocol declaration indices named by the reads. Node indices are
    /// protocol-local, so this set is needed to distinguish equal control
    /// ordinals in different protocols (FSpec FR-828-AC-6).
    pub protocols: BTreeSet<usize>,
    /// The `send` and `receive` nodes whose message identity is read.
    pub message: BTreeSet<ProtocolNodeId>,
    /// The `receive` nodes whose delivery identity is read.
    pub delivery: BTreeSet<ProtocolNodeId>,
    /// The `effect` nodes whose occurrence identity is read.
    pub effect: BTreeSet<ProtocolNodeId>,
}

/// The protocol step identities the clause reads, by protocol control
/// node and identity field (FSpec FR-828). A step read is legal only in a
/// temporal clause's own expressions, so the clause's conditions,
/// aggregate expressions, guard and capture initializers hold every one.
#[implements("FR-205-AC-17", "FSpec-FR-828-AC-6")]
pub fn clause_step_reads(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> ClauseStepReads {
    let mut reads = ClauseStepReads::default();
    for read in node.step_reads() {
        reads.protocols.insert(read.protocol);
        let set = match read.field {
            filament_checked::node::StepIdentityField::Message => &mut reads.message,
            filament_checked::node::StepIdentityField::Delivery => &mut reads.delivery,
            filament_checked::node::StepIdentityField::Effect => &mut reads.effect,
        };
        set.insert(ProtocolNodeId::new(read.node.index()));
    }
    reads
}

/// The protocol step identities a checked item reads, as its letters report
/// them, before they are resolved against the protocol system that keys its
/// cycles (FR-205-AC-16, FR-205-AC-17, FSpec FR-828).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum StepReads {
    /// The item reads no step identity.
    Unread,
    /// A source-route clause's reads, by protocol control node.
    Source(ClauseStepReads),
    /// A package-route clause's reads, by package node. `exact` is false when
    /// the package could not resolve every read, so the sets hold only the
    /// conservative fallback and every node counts as read.
    Package {
        /// The `send` and `receive` nodes whose message identity is read.
        message: BTreeSet<filament_contract_model::CheckedNodeId>,
        /// The `receive` nodes whose delivery identity is read.
        delivery: BTreeSet<filament_contract_model::CheckedNodeId>,
        /// The `effect` nodes whose occurrence identity is read.
        effect: BTreeSet<filament_contract_model::CheckedNodeId>,
        /// Whether every read was resolved to its node.
        exact: bool,
    },
    /// The item's reads are not known: every identity counts as read.
    Unknown,
    /// Reads already resolved against a protocol system.
    Explicit(CycleReads),
}

impl StepReads {
    /// Whether the item reads at least one step identity. The one predicate
    /// the engine asks: a source clause that holds no read reports an empty
    /// `Source`, which reads nothing (FSpec FR-828).
    #[must_use]
    pub fn reads_any(&self) -> bool {
        match self {
            Self::Unread => false,
            Self::Source(reads) => {
                !(reads.message.is_empty() && reads.delivery.is_empty() && reads.effect.is_empty())
            }
            Self::Package {
                message,
                delivery,
                effect,
                ..
            } => !(message.is_empty() && delivery.is_empty() && effect.is_empty()),
            Self::Unknown => true,
            Self::Explicit(reads) => {
                !reads.message.is_empty()
                    || !reads.delivery.is_empty()
                    || !matches!(&reads.effect, EffectReads::Nodes(nodes) if nodes.is_empty())
            }
        }
    }
}

type MessageLabels = BTreeMap<MessageOccurrence, MessageOccurrence>;
type DeliveryLabels = BTreeMap<(MessageOccurrence, u64), u64>;
type NextOrdinals = BTreeMap<(String, ThreadPath), (u64, u64)>;

/// Original visibility rule shared by message and delivery cycle labels.
/// A pending interval send retains concrete labels independently of the
/// checked item's identity-read set.
#[implements("FR-205-AC-12", "FR-205-AC-15")]
pub(super) fn identity_is_concrete(identity_read: bool, pending_group: bool) -> bool {
    identity_read || pending_group
}

/// The original delivery-label projection. A pending interval send keeps its
/// concrete labels even when the checked item does not read delivery identity.
/// Consumers may refine these labels with provenance; this never edits a
/// concrete message, queue entry or delivery counter.
#[derive(Clone, Copy)]
pub(super) struct DeliveryProjection {
    concrete: bool,
}

impl DeliveryProjection {
    #[implements("FR-205-AC-12")]
    pub(super) fn new(delivery_read: bool, pending_group: bool) -> Self {
        Self {
            concrete: identity_is_concrete(delivery_read, pending_group),
        }
    }

    #[implements("FR-205-AC-12")]
    pub(super) fn is_concrete(self) -> bool {
        self.concrete
    }

    #[implements("FR-205-AC-12")]
    pub(super) fn entry(self, concrete: u64, queued_rank: u64) -> u64 {
        if self.concrete {
            concrete
        } else {
            queued_rank
        }
    }

    /// An unread message with no remaining copy has no retained next bound.
    /// A visible bound, including zero, remains present exactly as supplied.
    #[implements("FR-205-AC-12")]
    pub(super) fn next(self, concrete: u64, queued_count: u64) -> Option<u64> {
        if self.concrete {
            Some(concrete)
        } else {
            (queued_count > 0).then_some(queued_count)
        }
    }
}

struct CanonicalProtocol<M: MemoryModel> {
    state: ProtocolState<M>,
    message_labels: MessageLabels,
    delivery_labels: DeliveryLabels,
    next_ordinals: NextOrdinals,
    entries: Vec<(Enc, Enc)>,
}

impl<M: MemoryModel> CanonicalProtocol<M> {
    fn message(&self, message: &MessageOccurrence) -> MessageOccurrence {
        if let Some(canonical) = self.message_labels.get(message) {
            return canonical.clone();
        }
        self.next_ordinals
            .get(&(message.node().to_owned(), message.path().clone()))
            .filter(|(concrete, _)| message.ordinal() == *concrete)
            .map_or_else(
                || message.clone(),
                |(_, canonical)| message.with_ordinal(*canonical),
            )
    }
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// Explore identity-label canonical states for explicit checked-item read
    /// sets, using qualified channel names such as `Echo::ch`. Execution
    /// systems remain concrete unless this is selected.
    #[must_use]
    pub fn with_cycle_keys(mut self, delivery_reads: BTreeSet<String>) -> Self {
        self.message_reads = Some(delivery_reads.clone());
        self.delivery_reads = Some(delivery_reads);
        self
    }

    /// Select explicit message and delivery read sets for cycle exploration.
    /// The delivery set is a subset of the message set by definition.
    #[must_use]
    pub fn with_cycle_read_sets(
        mut self,
        message_reads: BTreeSet<String>,
        delivery_reads: BTreeSet<String>,
    ) -> Self {
        let mut message_reads = message_reads;
        message_reads.extend(delivery_reads.iter().cloned());
        self.message_reads = Some(message_reads);
        self.delivery_reads = Some(delivery_reads);
        self
    }

    /// Key states by the visited identity of the checked-item search, which
    /// drops the occurrence ordinals of unread effect nodes (FR-205-AC-16).
    /// The certificate checker selects this so its recomputed closure keys
    /// equal the search's. Its read set is the item's, so the checker must
    /// be given the same [`CycleReads`] the search ran with (today both are
    /// the unread set).
    #[must_use]
    pub fn with_visited_quotient(mut self) -> Self {
        self.visited_quotient = true;
        self
    }

    /// Set which business-effect identities remain in cycle keys.
    /// Unread effect ordinals are omitted from the quotient while concrete
    /// execution state and transition receipts retain their original values.
    #[must_use]
    #[implements("FR-205-AC-16")]
    pub fn with_effect_identity_reads(mut self, reads: BTreeSet<ProtocolNodeId>) -> Self {
        self.effect_reads = EffectReads::Nodes(reads);
        self
    }

    /// Select every identity read set a checked item holds for the cycle key.
    /// [`CycleReads::unread`] is the item that reads no step identity.
    #[must_use]
    #[implements("FR-205-AC-16")]
    pub fn with_cycle_reads(mut self, reads: CycleReads) -> Self {
        let CycleReads {
            message,
            delivery,
            effect,
        } = reads;
        self = self.with_cycle_read_sets(message, delivery);
        self.effect_reads = effect;
        self
    }

    /// Select the cycle-key reads of a checked item from the step identities
    /// its letters read (FR-205-AC-16, FR-205-AC-17). An effect node read
    /// keeps its occurrence ordinals; every other effect node canonicalizes.
    /// A message or delivery read keeps the labels of every channel of the
    /// protocol, which is wider than the one read channel and so only ever
    /// keeps more distinctions than needed. A read that does not resolve
    /// against this system's route counts as a read of everything.
    #[must_use]
    #[implements("FR-205-AC-17")]
    pub fn with_step_reads(self, reads: &StepReads) -> Self {
        let cycle = self.cycle_reads_of(reads);
        self.with_cycle_reads(cycle)
    }

    fn cycle_reads_of(&self, reads: &StepReads) -> CycleReads {
        let channels = || -> BTreeSet<String> {
            self.program
                .channels
                .iter()
                .map(|channel| channel.name.clone())
                .collect()
        };
        let everything = || CycleReads {
            message: channels(),
            delivery: channels(),
            effect: EffectReads::All,
        };
        let by_presence = |read: bool| if read { channels() } else { BTreeSet::new() };
        match (reads, &self.package_program) {
            (StepReads::Explicit(cycle), _) => cycle.clone(),
            (StepReads::Unread, _) => CycleReads::unread(),
            (StepReads::Unknown, _) => everything(),
            (StepReads::Source(reads), None) => CycleReads {
                message: by_presence(!reads.message.is_empty() || !reads.delivery.is_empty()),
                delivery: by_presence(!reads.delivery.is_empty()),
                effect: self.effect_reads_of_nodes(&reads.effect),
            },
            (
                StepReads::Package {
                    message,
                    delivery,
                    effect,
                    exact,
                },
                Some(_),
            ) => {
                if !exact {
                    return everything();
                }
                CycleReads {
                    message: by_presence(!message.is_empty() || !delivery.is_empty()),
                    delivery: by_presence(!delivery.is_empty()),
                    effect: self.effect_reads_of_targets(effect, true),
                }
            }
            (StepReads::Source(_), Some(_)) | (StepReads::Package { .. }, None) => everything(),
        }
    }

    /// FR-205's canonical state for an explicit delivery read set. The
    /// legacy name is retained; it treats delivery reads as message reads too.
    ///
    /// # Errors
    /// Refuses if a protocol identity cannot be encoded.
    pub fn delivery_canonical_state(
        &self,
        state: &ProtocolState<M>,
        delivery_reads: &BTreeSet<String>,
    ) -> Result<ProtocolState<M>, EncodingRefusal> {
        self.canonical_state_with_reads(state, delivery_reads, delivery_reads)
    }

    /// FR-205's canonical state for explicit message and delivery read sets.
    ///
    /// # Errors
    /// Refuses if a protocol identity cannot be encoded.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn canonical_state_with_reads(
        &self,
        state: &ProtocolState<M>,
        message_reads: &BTreeSet<String>,
        delivery_reads: &BTreeSet<String>,
    ) -> Result<ProtocolState<M>, EncodingRefusal> {
        self.canonical_state_with_reads_and_identity(
            state,
            message_reads,
            delivery_reads,
            super::identity_limits(),
        )
    }

    /// Canonicalize delivery labels under the caller's identity allowance.
    ///
    /// # Errors
    /// Preserves canonical byte-limit and allocation refusals.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn canonical_state_with_reads_and_identity(
        &self,
        state: &ProtocolState<M>,
        message_reads: &BTreeSet<String>,
        delivery_reads: &BTreeSet<String>,
        identity: IdentityLimits,
    ) -> Result<ProtocolState<M>, EncodingRefusal> {
        self.canonical_protocol(state, message_reads, delivery_reads, identity)
            .map(|canonical| canonical.state)
    }

    /// FR-205's cycle key for an explicit delivery read set. The input state
    /// and its concrete `ProtocolKey` are unchanged.
    ///
    /// # Errors
    /// Refuses if a protocol identity cannot be encoded.
    pub fn cycle_key(
        &self,
        state: &ProtocolState<M>,
        delivery_reads: &BTreeSet<String>,
    ) -> Result<StateKey, EncodingRefusal> {
        self.cycle_key_with_reads(state, delivery_reads, delivery_reads)
    }

    /// FR-205's cycle key for explicit message and delivery read sets.
    ///
    /// # Errors
    /// Refuses if a protocol identity cannot be encoded.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn cycle_key_with_reads(
        &self,
        state: &ProtocolState<M>,
        message_reads: &BTreeSet<String>,
        delivery_reads: &BTreeSet<String>,
    ) -> Result<StateKey, EncodingRefusal> {
        self.cycle_key_with_reads_and_identity(
            state,
            message_reads,
            delivery_reads,
            super::identity_limits(),
        )
    }

    /// Encode the message, delivery, and business-effect quotient key under
    /// the caller's identity allowance.
    ///
    /// # Errors
    /// Preserves canonical byte-limit and allocation refusals.
    #[implements("FR-259-AC-6", "FR-259-AC-7", "FR-205-AC-16")]
    pub fn cycle_key_with_reads_and_identity(
        &self,
        state: &ProtocolState<M>,
        message_reads: &BTreeSet<String>,
        delivery_reads: &BTreeSet<String>,
        identity: IdentityLimits,
    ) -> Result<StateKey, EncodingRefusal> {
        let mut canonical = self.canonical_state_with_reads_and_identity(
            state,
            message_reads,
            delivery_reads,
            identity,
        )?;
        self.forget_unread_effect_ordinals(&mut canonical);
        self.encoded_state_key(&canonical, identity)
    }

    /// FR-205-AC-16: drop the occurrence ordinals of every effect node the
    /// checked item does not read.
    fn forget_unread_effect_ordinals(&self, state: &mut ProtocolState<M>) {
        for instance in state.instances.values_mut() {
            instance
                .effect_ordinals
                .retain(|(node, _), _| self.effect_reads.reads(*node));
        }
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    #[implements("FR-205-AC-12")]
    fn canonical_protocol(
        &self,
        state: &ProtocolState<M>,
        message_reads: &BTreeSet<String>,
        delivery_reads: &BTreeSet<String>,
        identity: IdentityLimits,
    ) -> Result<CanonicalProtocol<M>, EncodingRefusal> {
        let mut message_reads = message_reads.clone();
        message_reads.extend(delivery_reads.iter().cloned());
        let mut canonical = state.clone();
        let mut message_labels = BTreeMap::new();
        let mut delivery_labels = BTreeMap::new();
        let mut next_ordinals = BTreeMap::new();
        let mut entries = Vec::new();

        for instance in canonical.instances.values_mut() {
            let pending_messages: BTreeSet<_> = instance
                .pending_sends
                .values()
                .map(|send| send.message.clone())
                .collect();
            let pending_groups: BTreeSet<_> = pending_messages
                .iter()
                .map(|message| (message.node().to_owned(), message.path().clone()))
                .collect();

            // One message's first queued copy determines its canonical ordinal
            // order. Queue-map order is the deterministic order between keyed
            // FIFO queues; each queue's vector is its authored delivery order.
            let mut queued = BTreeMap::<MessageOccurrence, QueuedMessage>::new();
            let mut queue_position = 0usize;
            for (key, queue) in &instance.queues {
                let channel = &self.program.channels[key.channel];
                for entry in queue {
                    if !identity_is_concrete(
                        message_reads.contains(&channel.name),
                        pending_groups.contains(&(
                            entry.message.node().to_owned(),
                            entry.message.path().clone(),
                        )),
                    ) {
                        let payload =
                            encode(&value_enc(&entry.payload, self.model.typing()), identity)?;
                        let info = queued
                            .entry(entry.message.clone())
                            .or_insert(QueuedMessage {
                                payload,
                                copies: 0,
                                first_position: queue_position,
                                ordered: key.fifo.is_some() || channel.send_ordered,
                            });
                        info.copies = info.copies.checked_add(1).ok_or_else(|| {
                            EncodingRefusal::NoEncoding(
                                "a canonical queued-copy count overflows".to_owned(),
                            )
                        })?;
                    }
                    queue_position = queue_position.saturating_add(1);
                }
            }

            let mut messages_by_group =
                BTreeMap::<(String, ThreadPath), Vec<(MessageOccurrence, QueuedMessage)>>::new();
            for (message, info) in queued {
                messages_by_group
                    .entry((message.node().to_owned(), message.path().clone()))
                    .or_default()
                    .push((message, info));
            }

            for ((node, path), messages) in &mut messages_by_group {
                let ordered = messages.first().is_some_and(|(_, info)| info.ordered);
                if ordered {
                    messages.sort_by_key(|(_, info)| info.first_position);
                } else {
                    messages.sort_by(|(left_message, left), (right_message, right)| {
                        (&left.payload, left.copies, left_message).cmp(&(
                            &right.payload,
                            right.copies,
                            right_message,
                        ))
                    });
                }
                for (ordinal, (message, _)) in messages.iter().enumerate() {
                    let ordinal = u64::try_from(ordinal).map_err(|_| {
                        EncodingRefusal::NoEncoding(
                            "a canonical message ordinal overflows".to_owned(),
                        )
                    })?;
                    message_labels.insert(message.clone(), message.with_ordinal(ordinal));
                }
                let _ = (node, path);
            }

            // Rewrite queued message occurrences first. Keep the concrete
            // entry identity alongside it so concrete replay can lift a
            // quotient edge without changing any reported label.
            let mut entry_origins =
                BTreeMap::<(MessageOccurrence, u64), (MessageOccurrence, u64, Enc)>::new();
            for queue in instance.queues.values_mut() {
                for entry in queue {
                    let concrete_message = entry.message.clone();
                    let concrete_delivery = entry.delivery;
                    let concrete_enc = entry.enc.clone();
                    let canonical_message = message_labels
                        .get(&concrete_message)
                        .cloned()
                        .unwrap_or_else(|| concrete_message.clone());
                    entry.enc = entry_with_labels(
                        entry,
                        &canonical_message,
                        concrete_delivery,
                        self.model.typing(),
                    );
                    entry.bytes = encode(&entry.enc, identity)?;
                    entry.message = canonical_message.clone();
                    entry_origins.insert(
                        (canonical_message, concrete_delivery),
                        (concrete_message, concrete_delivery, concrete_enc),
                    );
                }
            }

            // Canonical message ordinal bounds count only messages with a
            // queued copy. A send node/path with a pending interval send keeps
            // its messages and counter concrete.
            let groups: BTreeSet<_> = instance
                .message_ordinals
                .keys()
                .map(|(node, path)| {
                    self.program
                        .text(*node)
                        .map(|text| (text.to_owned(), path.clone()))
                        .map_err(|_| {
                            EncodingRefusal::NoEncoding(
                                "a message ordinal names no send node".to_owned(),
                            )
                        })
                })
                .collect::<Result<BTreeSet<_>, _>>()?
                .into_iter()
                .chain(messages_by_group.keys().cloned())
                .collect();
            let concrete_ordinals = std::mem::take(&mut instance.message_ordinals);
            for (declaration, path) in groups {
                let node = self.program.message_node(&declaration).ok_or_else(|| {
                    EncodingRefusal::NoEncoding("a message ordinal names no send node".to_owned())
                })?;
                let concrete = concrete_ordinals
                    .get(&(node, path.clone()))
                    .copied()
                    .unwrap_or(0);
                let group = (declaration, path.clone());
                let channel = self
                    .program
                    .messages
                    .get(&node)
                    .and_then(|send| self.program.channels.get(send.channel))
                    .ok_or_else(|| {
                        EncodingRefusal::NoEncoding(
                            "a message ordinal names no send channel".to_owned(),
                        )
                    })?;
                if identity_is_concrete(
                    message_reads.contains(&channel.name),
                    pending_groups.contains(&group),
                ) {
                    if concrete != 0 {
                        instance.message_ordinals.insert((node, path), concrete);
                    }
                    continue;
                }
                let count = messages_by_group.get(&group).map_or(0, Vec::len);
                let count = u64::try_from(count).map_err(|_| {
                    EncodingRefusal::NoEncoding("a canonical message ordinal overflows".to_owned())
                })?;
                next_ordinals.insert(group.clone(), (concrete, count));
                if count > 0 {
                    instance.message_ordinals.insert((node, path), count);
                }
            }

            // Delivery labels are canonicalized per message, independently
            // of whether message ordinals are read. Unordered queue copies
            // sort by entry bytes without the delivery member.
            let mut copies = BTreeMap::<MessageOccurrence, u64>::new();
            for (key, queue) in &mut instance.queues {
                let channel = &self.program.channels[key.channel];
                let delivery_read = delivery_reads.contains(&channel.name);
                if key.fifo.is_none() && !channel.send_ordered && !delivery_read {
                    let mut ordered = queue
                        .drain(..)
                        .map(|entry| Ok((encode(&without_delivery(&entry), identity)?, entry)))
                        .collect::<Result<Vec<_>, EncodingRefusal>>()?;
                    ordered.sort_by(|left, right| left.0.cmp(&right.0));
                    *queue = ordered.into_iter().map(|(_, entry)| entry).collect();
                }
                for entry in queue.iter_mut() {
                    let pending_group = pending_groups.contains(&(
                        entry.message.node().to_owned(),
                        entry.message.path().clone(),
                    ));
                    let projection = DeliveryProjection::new(delivery_read, pending_group);
                    if projection.is_concrete() {
                        let origin = entry_origins
                            .remove(&(entry.message.clone(), entry.delivery))
                            .ok_or_else(|| {
                                EncodingRefusal::NoEncoding(
                                    "a canonical queue entry lost its concrete identity".to_owned(),
                                )
                            })?;
                        entries.push((origin.2, entry.enc.clone()));
                        continue;
                    }
                    let next = copies.entry(entry.message.clone()).or_default();
                    let canonical_delivery = projection.entry(entry.delivery, *next);
                    delivery_labels.insert(
                        (
                            entry_origins
                                .get(&(entry.message.clone(), entry.delivery))
                                .map(|origin| origin.0.clone())
                                .unwrap_or_else(|| entry.message.clone()),
                            entry.delivery,
                        ),
                        canonical_delivery,
                    );
                    let origin = entry_origins
                        .remove(&(entry.message.clone(), entry.delivery))
                        .ok_or_else(|| {
                            EncodingRefusal::NoEncoding(
                                "a canonical queue entry lost its concrete identity".to_owned(),
                            )
                        })?;
                    entry.delivery = canonical_delivery;
                    entry.enc = entry_with_labels(
                        entry,
                        &entry.message,
                        canonical_delivery,
                        self.model.typing(),
                    );
                    entry.bytes = encode(&entry.enc, identity)?;
                    entries.push((origin.2, entry.enc.clone()));
                    *next = next.checked_add(1).ok_or_else(|| {
                        EncodingRefusal::NoEncoding(
                            "a canonical delivery count overflows".to_owned(),
                        )
                    })?;
                }
                if key.fifo.is_none() && !channel.send_ordered && !delivery_read {
                    queue.sort_by(|left, right| left.bytes.cmp(&right.bytes));
                }
            }

            // The next fresh label is the number of queued copies. Removed
            // messages have no retained bound in the quotient.
            let old_next = std::mem::take(&mut instance.next_deliveries);
            for (message, next) in old_next {
                let channel = self
                    .program
                    .message_node(message.node())
                    .and_then(|node| self.program.messages.get(&node))
                    .and_then(|send| self.program.channels.get(send.channel))
                    .ok_or_else(|| {
                        EncodingRefusal::NoEncoding(
                            "a next-delivery bound names no send channel".to_owned(),
                        )
                    })?;
                let pending_group =
                    pending_groups.contains(&(message.node().to_owned(), message.path().clone()));
                let projection =
                    DeliveryProjection::new(delivery_reads.contains(&channel.name), pending_group);
                if projection.is_concrete() {
                    instance.next_deliveries.insert(message, next);
                } else {
                    let canonical_message = message_labels
                        .get(&message)
                        .cloned()
                        .unwrap_or_else(|| message.clone());
                    let canonical_next = copies.get(&canonical_message).copied().unwrap_or(0);
                    if let Some(canonical_next) = projection.next(next, canonical_next) {
                        delivery_labels.insert((message, next), canonical_next);
                    }
                }
            }
            for (message, count) in copies {
                if pending_groups.contains(&(message.node().to_owned(), message.path().clone())) {
                    continue;
                }
                if count > 0 {
                    instance.next_deliveries.insert(message, count);
                }
            }
        }

        Ok(CanonicalProtocol {
            state: canonical,
            message_labels,
            delivery_labels,
            next_ordinals,
            entries,
        })
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn expand_bounded_with_identity(
        &self,
        state: &ProtocolState<M>,
        identity: IdentityLimits,
    ) -> Result<Bounded<ProtocolTransition, ProtocolState<M>>, ModelKeyExpansionError> {
        let (keyed, cut) = self.expand_keyed(state, identity)?;
        let successors = keyed
            .successors
            .into_iter()
            .map(|((_, step), next)| (step, next))
            .collect();
        Ok((
            crate::simulation::Expansion {
                successors,
                findings: keyed.findings,
            },
            cut,
        ))
    }

    /// Expand as in `SubjectSystem::successors_bounded`, retaining the original
    /// JCS sort key beside each transition. The pending-delivery journal can
    /// write or compare those bytes without building another transition key.
    ///
    /// # Errors
    /// Returns the same expansion and canonicalization stops as ordinary exploration.
    #[implements("FR-101-AC-1")]
    pub fn successors_with_transition_keys(
        &self,
        state: &ProtocolState<M>,
    ) -> Result<super::steps::Keyed<M>, ExpansionStop> {
        let (mut expansion, cut) = self
            .expand_keyed(state, super::identity_limits())
            .map_err(super::steps::default_expansion_stop)?;
        self.canonical_successors(&mut expansion)?;
        Ok((expansion, cut))
    }

    pub(super) fn canonical_successors<T>(
        &self,
        expansion: &mut crate::simulation::Expansion<
            T,
            ProtocolState<M>,
            crate::simulation::model::ModelFinding,
        >,
    ) -> Result<(), super::ExpansionStop> {
        self.canonical_successors_with_identity(expansion, super::identity_limits())
            .map_err(|_| super::broken())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn canonical_successors_with_identity<T>(
        &self,
        expansion: &mut crate::simulation::Expansion<
            T,
            ProtocolState<M>,
            crate::simulation::model::ModelFinding,
        >,
        identity: IdentityLimits,
    ) -> Result<(), EncodingRefusal> {
        if let (Some(message_reads), Some(delivery_reads)) =
            (&self.message_reads, &self.delivery_reads)
        {
            for (_, state) in &mut expansion.successors {
                *state = self.canonical_state_with_reads_and_identity(
                    state,
                    message_reads,
                    delivery_reads,
                    identity,
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn concrete_cycle_step(
        &self,
        source: &ProtocolState<M>,
        transition: &ProtocolTransition,
        target: &ProtocolState<M>,
    ) -> Result<Option<(ProtocolTransition, ProtocolState<M>)>, super::ExpansionStop> {
        self.concrete_cycle_step_with_identity(source, transition, target, super::identity_limits())
            .map_err(|error| match error {
                ModelKeyExpansionError::Expansion(stop) => stop,
                ModelKeyExpansionError::Key(_) => super::broken(),
            })
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn concrete_cycle_step_with_identity(
        &self,
        source: &ProtocolState<M>,
        transition: &ProtocolTransition,
        target: &ProtocolState<M>,
        identity: IdentityLimits,
    ) -> Result<Option<(ProtocolTransition, ProtocolState<M>)>, ModelKeyExpansionError> {
        let (Some(message_reads), Some(delivery_reads)) =
            (&self.message_reads, &self.delivery_reads)
        else {
            return Ok(None);
        };
        if transition.business_effect().is_none()
            && self.program.channels.iter().all(|channel| {
                message_reads.contains(&channel.name) && delivery_reads.contains(&channel.name)
            })
        {
            return Ok(None);
        }
        let canonical = self.canonical_protocol(source, message_reads, delivery_reads, identity)?;
        let wanted = self.cycle_key_with_reads_and_identity(
            target,
            message_reads,
            delivery_reads,
            identity,
        )?;
        let expansion = self.expand_bounded_with_identity(source, identity)?.0;
        for (candidate, state) in expansion.successors {
            let renamed = candidate.relabel_cycle_labels(
                &canonical.entries,
                |message| canonical.message(message),
                |delivery| {
                    let message = canonical.message(delivery.message());
                    let index = canonical
                        .delivery_labels
                        .get(&(delivery.message().clone(), delivery.index()))
                        .copied()
                        .unwrap_or_else(|| delivery.index());
                    DeliveryIdentity::new(message, index)
                },
            );
            if renamed.same_cycle_edge(transition)
                && self.cycle_key_with_reads_and_identity(
                    &state,
                    message_reads,
                    delivery_reads,
                    identity,
                )? == wanted
            {
                return Ok(Some((candidate, state)));
            }
        }
        Err(super::ExpansionStop::from(ProtocolRefusal::fault(
            "a-cycle-edge-has-a-concrete-successor",
        ))
        .into())
    }
}

#[derive(Clone)]
struct QueuedMessage {
    payload: Vec<u8>,
    copies: u64,
    first_position: usize,
    ordered: bool,
}

#[ix_trace_rs::string_edge]
fn without_delivery(entry: &Entry) -> Enc {
    let mut encoded = entry.enc.clone();
    if let Enc::Object(members) = &mut encoded {
        members.retain(|(name, _)| *name != "delivery");
    }
    encoded
}

#[implements("FSpec-FR-425-AC-15")]
fn entry_with_labels(
    entry: &Entry,
    message: &MessageOccurrence,
    delivery: u64,
    typing: Typing<'_>,
) -> Enc {
    super::identity::shape::queue_entry(message, delivery, value_enc(&entry.payload, typing))
}

#[implements("FR-259-AC-6", "FR-259-AC-7")]
fn encode(value: &Enc, identity: IdentityLimits) -> Result<Vec<u8>, EncodingRefusal> {
    crate::simulation::key::canonical_bytes(value, identity)
}

impl<M: MemoryModel> ProtocolSystem<'_, M> {
    /// The effect reads of an item whose read effect nodes are `nodes`, by
    /// protocol node, on either route. A node that is no effect control of
    /// this protocol makes the read set unknown, so every effect node counts
    /// as read.
    #[must_use]
    pub fn effect_reads_of_nodes(&self, nodes: &BTreeSet<ProtocolNodeId>) -> EffectReads {
        let is_effect = |node: &ProtocolNodeId| match (&self.package_program, self.protocol) {
            (Some(package), _) => package.is_effect(*node),
            (None, Some(protocol)) => protocol.controls().controls().iter().any(|control| {
                control.node() == *node
                    && control.kind() == filament_semantic_value::protocol::ProtocolNodeKind::Effect
            }),
            (None, None) => false,
        };
        if nodes.iter().all(is_effect) {
            EffectReads::Nodes(nodes.clone())
        } else {
            EffectReads::All
        }
    }

    /// The effect reads of an item from the package nodes its read targets
    /// name (the package route's map from checked node identity to protocol
    /// node). `exact` is whether the item's reads were all resolved; when it
    /// is not, or a target names no control of this protocol, every effect
    /// node counts as read. A source-route system has no package node
    /// identities, so any target there is unresolved.
    ///
    /// The caller passes only the item's effect targets: filter a step read
    /// set to its effect targets first, because a target that is no effect
    /// control (a message or delivery node) yields `All`.
    #[must_use]
    pub fn effect_reads_of_targets<'t>(
        &self,
        targets: impl IntoIterator<Item = &'t filament_contract_model::CheckedNodeId>,
        exact: bool,
    ) -> EffectReads {
        let Some(package) = &self.package_program else {
            return if exact && targets.into_iter().next().is_none() {
                EffectReads::none()
            } else {
                EffectReads::All
            };
        };
        if !exact {
            return EffectReads::All;
        }
        let mut nodes = BTreeSet::new();
        for target in targets {
            match package.protocol_node_of(target) {
                Some(node) => {
                    nodes.insert(node);
                }
                None => return EffectReads::All,
            }
        }
        self.effect_reads_of_nodes(&nodes)
    }
}
