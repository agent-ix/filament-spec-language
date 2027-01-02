// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded delivery page after the original checked stage overflowed.

use super::super::super::ModelFinding;
use super::*;
use filament_exact::{StorageClass, StorageLease};
use fsl_foundation::stop_record::{storage_setting, StopCause};
use std::{cmp::Ordering, collections::BinaryHeap};
use triomphe::Arc as TicketArc;

mod rank;

pub(super) fn builder_pressure(failure: &ExpansionFailure) -> bool {
    matches!(failure, ExpansionFailure::Stopped(record)
        if record.cause == StopCause::StorageLimit
        && record.setting == Some(storage_setting(StorageClass::Builder)))
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Phase {
    Findings,
    Rejections,
    Successors,
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Key {
    transition: Option<Arc<[u8]>>,
    post: Option<Vec<u8>>,
    clause: Option<String>,
    source: u128,
}

impl Key {
    fn bytes(&self) -> u64 {
        filament_exact::length_amount(
            self.transition
                .as_ref()
                .map_or(0, |value| {
                    super::super::super::retained::arc_allocation(value.as_ref())
                })
                .saturating_add(self.clause.as_ref().map_or(0, String::capacity)),
        )
    }
}

impl TransitionLabel for Key {
    fn encode(&self, _: &EvalContext<'_>) -> Result<Arc<[u8]>, ModelKeyExpansionError> {
        self.transition.clone().ok_or_else(|| stop(BROKEN).into())
    }
}

enum Event {
    KeyOnly,
    Finding {
        occurrence: ActionOccurrence,
        finding: ModelFinding,
    },
    Rejection {
        occurrence: ActionOccurrence,
        reason: Option<Arc<ClauseOutcome>>,
    },
    Successor(TicketArc<StagedStep>),
}

struct Selected {
    key: Key,
    event: Event,
    weight: u64,
    key_lease: StorageLease,
    post_lease: Option<StorageLease>,
    _event_lease: Option<StorageLease>,
}

impl PartialEq for Selected {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
    }
}
impl Eq for Selected {}
impl PartialOrd for Selected {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Selected {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key.cmp(&other.key)
    }
}

pub(super) struct Reselection {
    pub(super) phase: Phase,
    after: Option<(Key, StorageLease, Option<StorageLease>)>,
    selected: BinaryHeap<Selected>,
    backing: Option<StorageLease>,
    capacity: u64,
    weight: u64,
    more: bool,
    source_finding: u128,
    distinguish_results: bool,
    source_successor: u128,
    slot_limit: usize,
    key_only: bool,
    target: bool,
    capture_pressure: bool,
    rank_only: bool,
    rank_watermark: Option<u128>,
    rank_request: Option<rank::Request>,
    rank_reply: Option<rank::Reply>,
}

impl Reselection {
    pub(super) fn new(phase: Phase) -> Self {
        Self {
            phase,
            after: None,
            selected: BinaryHeap::new(),
            backing: None,
            capacity: 0,
            weight: 0,
            more: false,
            source_finding: 0,
            distinguish_results: false,
            source_successor: 0,
            slot_limit: order::WINDOW_EDGES,
            key_only: false,
            target: false,
            capture_pressure: false,
            rank_only: false,
            rank_watermark: None,
            rank_request: None,
            rank_reply: None,
        }
    }

    pub(super) fn start_page(&mut self, eval: &EvalContext<'_>) {
        let free = eval.builder().bound().saturating_sub(eval.builder().live());
        self.capacity = free / 2;
        self.weight = 0;
        self.more = false;
        self.source_finding = 0;
        self.source_successor = 0;
        self.capture_pressure = false;
    }

    pub(super) fn downshift(&mut self) -> bool {
        if self.key_only || (self.selected.is_empty() && self.after.is_some()) {
            self.rank_only = true;
            if let Some((key, _, _)) = self.after.take() {
                self.rank_watermark = Some(key.source);
            }
            self.target = false;
            self.selected = BinaryHeap::new();
            self.backing = None;
            return true;
        }
        if (self.selected.is_empty() && !self.capture_pressure) || self.target {
            return false;
        }
        let slots = self.selected.len();
        self.selected = BinaryHeap::new();
        self.backing = None;
        self.slot_limit = (slots / 2).max(1);
        self.key_only = slots <= 1;
        true
    }

    pub(super) fn begin_target(&mut self) -> bool {
        if !self.key_only || self.selected.is_empty() {
            return false;
        }
        self.rank_watermark = self.after.take().map(|(key, _, _)| key.source);
        self.source_finding = 0;
        self.source_successor = 0;
        self.target = true;
        true
    }

    pub(super) fn finished_target(&self) -> bool {
        self.rank_reply.is_some()
            || self.target
                && self
                    .selected
                    .peek()
                    .is_some_and(|item| !matches!(item.event, Event::KeyOnly))
    }

    pub(super) fn rank_only(&self) -> bool {
        self.rank_only
    }

    pub(super) fn selected_successor(&self) -> Option<u128> {
        if self.distinguish_results {
            return None;
        }
        match (self.phase, self.rank_request) {
            (
                Phase::Successors,
                Some(rank::Request::Fragment { source, .. } | rank::Request::Capture { source }),
            ) => Some(source),
            _ => None,
        }
    }

    pub(super) fn distinguish_results(&mut self) {
        self.distinguish_results = true;
    }

    fn read_rank(
        &mut self,
        source: u128,
        relation: &BorrowedRelation<'_, '_>,
        label: Option<&ActionLabel<'_, '_>>,
        post: Option<RowRef<'_>>,
        clause: Option<&str>,
        eval: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        match self.rank_request {
            None => Ok(false),
            Some(rank::Request::Capture { source: selected }) => Ok(source != selected),
            Some(rank::Request::Next { after }) => {
                if after.is_none_or(|after| source > after) {
                    self.rank_reply = Some(rank::Reply::Position(source));
                }
                Ok(true)
            }
            Some(rank::Request::Fragment {
                source: selected,
                component,
                offset,
            }) => {
                if source != selected {
                    return Ok(true);
                }
                let mut fragment = rank::Fragment::new();
                match component {
                    rank::Component::Transition => {
                        if let Some(label) = label {
                            let transition = label.transition(eval).map_err(|error| {
                                super::super::canonical::expansion_failure(error.into())
                            })?;
                            fragment.length = Some(relation.write_transition_key_fragment(
                                &transition,
                                eval,
                                offset,
                                &mut fragment.bytes,
                            )?);
                        }
                    }
                    rank::Component::Post => {
                        if let Some(row) = post {
                            fragment.length = Some(relation.write_canonical_key_fragment(
                                row,
                                eval,
                                offset,
                                &mut fragment.bytes,
                            )?);
                        }
                    }
                    rank::Component::Clause => {
                        if let Some(clause) = clause {
                            fragment.text(clause.as_bytes(), offset);
                        }
                    }
                }
                self.rank_reply = Some(rank::Reply::Fragment(fragment));
                Ok(true)
            }
        }
    }

    fn target_matches(&self, source: u128) -> Option<bool> {
        self.target.then(|| {
            self.selected
                .peek()
                .is_some_and(|item| item.key.source == source)
        })
    }

    fn capture_target(
        &mut self,
        bytes: usize,
        charge_event: bool,
        eval: &EvalContext<'_>,
        capture: impl FnOnce(&Key) -> Result<Event, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let mut item = self.selected.peek_mut().ok_or_else(|| stop(BROKEN))?;
        if matches!(item.event, Event::KeyOnly) {
            item._event_lease = charge_event
                .then(|| eval.builder().reserve(filament_exact::length_amount(bytes)))
                .transpose()
                .map_err(ExpansionFailure::from_stop)?;
            item.event = capture(&item.key)?;
        }
        Ok(())
    }

    fn reserve_slots(
        &mut self,
        slots: usize,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let previous = self.backing.as_ref().map_or(0, StorageLease::bytes);
        let peak = previous.saturating_add(selected_slots_bytes(slots));
        let backing = match &mut self.backing {
            Some(backing) => {
                backing.resize(peak).map_err(ExpansionFailure::from_stop)?;
                backing
            }
            slot @ None => slot.insert(
                eval.builder()
                    .reserve(peak)
                    .map_err(ExpansionFailure::from_stop)?,
            ),
        };
        if self
            .selected
            .try_reserve_exact(slots - self.selected.len())
            .is_err()
        {
            backing
                .resize(previous)
                .map_err(ExpansionFailure::from_stop)?;
            return Err(allocation::<Selected>());
        }
        backing
            .resize(selected_slots_bytes(self.selected.capacity()))
            .map_err(ExpansionFailure::from_stop)
    }

    fn fit(
        &mut self,
        key: &Key,
        bytes: u64,
        pending: u64,
        eval: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        loop {
            if self.selected.is_empty() {
                // The first remaining event may use a lone slot and more
                // than the usual page allowance.
                self.selected = BinaryHeap::new();
                self.backing = None;
                if let Err(failure) = self.reserve_slots(1, eval) {
                    self.capture_pressure = builder_pressure(&failure);
                    return Err(failure);
                }
                return Ok(true);
            }
            let len = self.selected.len();
            let slots = self.selected.capacity();
            let payload = self.weight.saturating_add(bytes);
            let free = || eval.builder().bound().saturating_sub(eval.builder().live());
            if len < self.slot_limit
                && payload.saturating_add(selected_slots_bytes(slots.max(len + 1))) <= self.capacity
                && pending <= free()
            {
                if len < slots {
                    return Ok(true);
                }
                match self.reserve_slots(len + 1, eval) {
                    Ok(()) if pending <= free() => return Ok(true),
                    Ok(()) => {}
                    Err(failure) if builder_pressure(&failure) => {}
                    Err(failure) => return Err(failure),
                }
            }
            self.more = true;
            if self.selected.peek().is_some_and(|last| *key >= last.key) {
                return Ok(false);
            }
            let removed = self.selected.pop().ok_or_else(|| stop(BROKEN))?;
            self.weight -= removed.weight;
        }
    }

    fn post_key(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        row: RowRef<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<(Vec<u8>, StorageLease), ExpansionFailure> {
        relation.leased_canonical_key(row, eval).map_err(|failure| {
            self.capture_pressure = builder_pressure(&failure);
            failure
        })
    }

    fn offer(
        &mut self,
        key: Key,
        event_bytes: usize,
        charge_event: bool,
        post_lease: Option<StorageLease>,
        eval: &EvalContext<'_>,
        capture: impl FnOnce(&Key) -> Result<Event, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if self
            .after
            .as_ref()
            .is_some_and(|(after, _, _)| key <= *after)
        {
            return Ok(());
        }
        if self.more && self.selected.peek().is_some_and(|item| key >= item.key) {
            return Ok(());
        }
        let key_bytes = key.bytes();
        let event_bytes = if self.key_only {
            0
        } else {
            filament_exact::length_amount(event_bytes)
        };
        let pending = key_bytes.saturating_add(event_bytes);
        let weight = pending.saturating_add(post_lease.as_ref().map_or(0, StorageLease::bytes));
        if !self.fit(&key, weight, pending, eval)? {
            return Ok(());
        }
        let key_lease = eval.builder().reserve(key_bytes).map_err(|stop| {
            let failure = ExpansionFailure::from_stop(stop);
            self.capture_pressure = builder_pressure(&failure);
            failure
        })?;
        let retained = charge_event
            .then(|| eval.builder().reserve(event_bytes))
            .transpose()
            .map_err(ExpansionFailure::from_stop)
            .and_then(|lease| {
                let event = if self.key_only {
                    Event::KeyOnly
                } else {
                    capture(&key)?
                };
                Ok((lease, event))
            });
        let (_event_lease, event) = match retained {
            Ok(retained) => retained,
            Err(failure) => {
                self.capture_pressure = builder_pressure(&failure);
                return Err(failure);
            }
        };
        self.weight = self.weight.saturating_add(weight);
        self.selected.push(Selected {
            key,
            event,
            weight,
            key_lease,
            post_lease,
            _event_lease,
        });
        Ok(())
    }

    pub(super) fn successor(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        invocation: &Invocation<'_>,
        occurrence: ActionOccurrence,
        choice: u128,
        parent: RowRef<'_>,
        post: RowRef<'_>,
        label: &ActionLabel<'_, '_>,
        transition: &mut Option<Arc<[u8]>>,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let source = if self.distinguish_results {
            let source = self.source_successor;
            self.source_successor = source.checked_add(1).ok_or_else(|| stop(BROKEN))?;
            source
        } else {
            occurrence.ordinal().0
        };
        if self.read_rank(source, relation, Some(label), Some(post), None, eval)? {
            return Ok(());
        }
        let target = self.target_matches(source);
        if target == Some(false) {
            return Ok(());
        }
        let bytes = StagedStep::capture_bytes(
            invocation,
            parent,
            post,
            &effects,
            result.as_ref(),
            origins,
            eval,
        )?;
        let capture = || {
            let unchanged = relation
                .layout
                .equivalent_rows(parent, &relation.layout, post)
                .map_err(read_failure)?;
            let step = StagedStep::capture(
                invocation,
                occurrence,
                choice,
                parent,
                post,
                unchanged,
                result,
                effects,
                origins,
                Some(bytes),
                eval,
            )?;
            Ok(Event::Successor(
                TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?,
            ))
        };
        if self.rank_request.is_some() {
            self.rank_reply = Some(rank::Reply::Captured(capture()?, None));
            return Ok(());
        }
        if target == Some(true) {
            return self.capture_target(bytes, false, eval, |_| capture());
        }
        let transition =
            match transition {
                Some(transition) => transition.clone(),
                slot @ None => slot
                    .insert(label.encode(eval).map_err(|error| {
                        super::super::canonical::expansion_failure(error.into())
                    })?)
                    .clone(),
            };
        let (post_key, post_lease) = self.post_key(relation, post, eval)?;
        let key = Key {
            transition: Some(transition),
            post: Some(post_key),
            clause: None,
            source,
        };
        self.offer(key, bytes, false, Some(post_lease), eval, |_| capture())
    }

    pub(super) fn finding(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        occurrence: ActionOccurrence,
        label: &ActionLabel<'_, '_>,
        candidate: Option<RowRef<'_>>,
        clause: String,
        reason: Arc<ClauseOutcome>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let source = self.source_finding;
        self.source_finding = source.checked_add(1).ok_or_else(|| stop(BROKEN))?;
        if self.read_rank(
            source,
            relation,
            Some(label),
            candidate,
            Some(&clause),
            eval,
        )? {
            return Ok(());
        }
        let target = self.target_matches(source);
        if target == Some(false) {
            return Ok(());
        }
        let transition = label
            .transition(eval)
            .map_err(|error| super::super::canonical::expansion_failure(error.into()))?;
        let (post, post_lease) = match candidate.filter(|_| target.is_none()) {
            Some(row) => {
                let (bytes, lease) = self.post_key(relation, row, eval)?;
                (Some(bytes), Some(lease))
            }
            None => (None, None),
        };
        let candidate_bytes = match target {
            Some(true) => self
                .selected
                .peek()
                .and_then(|item| item.key.post.as_deref()),
            _ => post.as_deref(),
        };
        let bytes = transition
            .retained_bytes()
            .saturating_add(super::super::super::retained::arc_allocation(
                reason.as_ref(),
            ))
            .saturating_add(clause.capacity());
        if self.rank_request.is_some() {
            let lease = match post_lease {
                Some(mut lease) => {
                    let owned = bytes.saturating_add(state_key_control_bytes());
                    lease
                        .resize(
                            lease
                                .bytes()
                                .saturating_add(filament_exact::length_amount(owned)),
                        )
                        .map_err(ExpansionFailure::from_stop)?;
                    lease
                }
                None => eval
                    .builder()
                    .reserve(filament_exact::length_amount(bytes))
                    .map_err(ExpansionFailure::from_stop)?,
            };
            let candidate = post.map(crate::simulation::StateKey::from_owned_canonical_bytes);
            self.rank_reply = Some(rank::Reply::Captured(
                Event::Finding {
                    occurrence,
                    finding: ModelFinding::ContractUndetermined {
                        transition,
                        candidate,
                        clause,
                        evaluation: super::super::super::SharedClauseOutcome::from_reading(reason),
                    },
                },
                Some(lease),
            ));
            return Ok(());
        }
        let bytes = bytes.saturating_add(candidate_bytes.map_or(0, state_key_bytes));
        let transition_key = if self.rank_request.is_none() && target.is_none() {
            Some(
                label
                    .system
                    .shared_transition_key(&transition)
                    .map_err(|error| {
                        super::super::canonical::expansion_failure(
                            ModelKeyExpansionError::from(error).into(),
                        )
                    })?,
            )
        } else {
            None
        };
        let key = Key {
            transition: transition_key,
            post,
            clause: Some(clause.clone()),
            source,
        };
        let capture = |key: &Key| {
            let candidate = key
                .post
                .as_ref()
                .map(|post| {
                    let _copy = eval
                        .builder()
                        .reserve(filament_exact::length_amount(post.len()))
                        .map_err(ExpansionFailure::from_stop)?;
                    let mut copied = Vec::new();
                    copied
                        .try_reserve_exact(post.len())
                        .map_err(|_| allocation::<u8>())?;
                    copied.extend_from_slice(post);
                    Ok::<_, ExpansionFailure>(crate::simulation::StateKey::from_canonical_bytes(
                        copied,
                    ))
                })
                .transpose()?;
            Ok(Event::Finding {
                occurrence,
                finding: ModelFinding::ContractUndetermined {
                    transition,
                    candidate,
                    clause,
                    evaluation: super::super::super::SharedClauseOutcome::from_reading(reason),
                },
            })
        };
        if target == Some(true) {
            return self.capture_target(bytes, true, eval, capture);
        }
        self.offer(key, bytes, true, post_lease, eval, capture)
    }

    pub(super) fn reject(
        &mut self,
        occurrence: ActionOccurrence,
        reason: Option<Arc<ClauseOutcome>>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let source = occurrence.ordinal().0;
        match self.rank_request {
            Some(rank::Request::Next { after }) => {
                if after.is_none_or(|after| source > after) {
                    self.rank_reply = Some(rank::Reply::Position(source));
                }
                return Ok(());
            }
            Some(rank::Request::Capture { source: selected }) => {
                if source == selected {
                    let lease = reason
                        .as_ref()
                        .map(|value| {
                            eval.builder().reserve(filament_exact::length_amount(
                                super::super::super::retained::arc_allocation(value.as_ref()),
                            ))
                        })
                        .transpose()
                        .map_err(ExpansionFailure::from_stop)?;
                    self.rank_reply = Some(rank::Reply::Captured(
                        Event::Rejection { occurrence, reason },
                        lease,
                    ));
                }
                return Ok(());
            }
            Some(rank::Request::Fragment { .. }) => return Err(stop(BROKEN)),
            None => {}
        }
        let key = Key {
            transition: None,
            post: None,
            clause: None,
            source,
        };
        let bytes = reason.as_ref().map_or(0, |reason| {
            super::super::super::retained::arc_allocation(reason.as_ref())
        });
        let capture = |_: &Key| Ok(Event::Rejection { occurrence, reason });
        match self.target_matches(key.source) {
            Some(false) => Ok(()),
            Some(true) => self.capture_target(bytes, true, eval, capture),
            None => self.offer(key, bytes, true, None, eval, capture),
        }
    }

    pub(super) fn deliver<S: SuccessorSink>(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
    ) -> Result<(bool, bool), S::Error> {
        let mut finding = false;
        let items = std::mem::take(&mut self.selected).into_sorted_vec();
        for item in items {
            finding |= publish_event(
                &item.event,
                Some(&item.key),
                relation,
                parent,
                context,
                eval,
                sink,
            )?;
            self.after = Some((item.key, item.key_lease, item.post_lease));
        }
        self.backing = None;
        self.target = false;
        Ok((self.more, finding))
    }

    pub(super) fn drain_ranks<S: SuccessorSink>(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: RowRef<'_>,
        context: &ObservationContext<'_>,
        eval: &mut EvalContext<'_>,
        sink: &mut S,
        mut scan: impl FnMut(
            &mut Self,
            &mut EvalContext<'_>,
        ) -> Result<ExpansionSummary, ExpansionFailure>,
    ) -> Result<bool, S::Error> {
        let mut finding = false;
        loop {
            let Some(source) = rank::choose(self.phase, self.rank_watermark, |request| {
                self.scan_rank(request, eval, &mut scan)
            })?
            else {
                return Ok(finding);
            };
            let Some(rank::Reply::Captured(event, _lease)) =
                self.scan_rank(rank::Request::Capture { source }, eval, &mut scan)?
            else {
                return Err(stop(BROKEN).into());
            };
            finding |= publish_event(&event, None, relation, parent, context, eval, sink)?;
            self.rank_watermark = Some(source);
        }
    }

    fn scan_rank(
        &mut self,
        request: rank::Request,
        eval: &mut EvalContext<'_>,
        scan: &mut impl FnMut(
            &mut Self,
            &mut EvalContext<'_>,
        ) -> Result<ExpansionSummary, ExpansionFailure>,
    ) -> Result<Option<rank::Reply>, ExpansionFailure> {
        self.rank_request = Some(request);
        self.source_finding = 0;
        self.source_successor = 0;
        scan(self, eval)?;
        self.rank_request = None;
        Ok(self.rank_reply.take())
    }
}

fn publish_event<S: SuccessorSink>(
    event: &Event,
    key: Option<&Key>,
    relation: &BorrowedRelation<'_, '_>,
    parent: RowRef<'_>,
    context: &ObservationContext<'_>,
    eval: &mut EvalContext<'_>,
    sink: &mut S,
) -> Result<bool, S::Error> {
    eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
    match event {
        Event::KeyOnly => return Err(stop(BROKEN).into()),
        Event::Finding {
            occurrence,
            finding,
        } => {
            sink.observe(
                ExpansionEvent::Finding {
                    occurrence: *occurrence,
                    finding,
                },
                eval,
            )?;
            return Ok(true);
        }
        Event::Rejection { occurrence, reason } => {
            observe_rejection(*occurrence, reason.as_deref(), eval, sink)?;
        }
        Event::Successor(step) => match key {
            Some(key) => {
                StagedStep::publish_labeled(step, relation, parent, context, key, eval, sink)?
            }
            None => StagedStep::publish(step, relation, parent, context, eval, sink)?,
        },
    }
    Ok(false)
}

fn selected_slots_bytes(slots: usize) -> u64 {
    filament_exact::length_amount(slots.saturating_mul(std::mem::size_of::<Selected>()))
}

fn state_key_bytes(bytes: &[u8]) -> usize {
    state_key_control_bytes().saturating_add(super::super::super::retained::arc_allocation(bytes))
}

fn state_key_control_bytes() -> usize {
    let header = std::alloc::Layout::new::<[std::sync::atomic::AtomicUsize; 2]>();
    header
        .extend(crate::simulation::StateKey::storage_layout())
        .map_or(usize::MAX, |(layout, _)| layout.pad_to_align().size())
}

#[derive(Clone, Copy)]
pub(super) struct PackedOutcome {
    pub(super) phase: NativeScalarPositionOutcome,
    pub(super) post: [u8; 8],
}

#[derive(Default)]
pub(super) struct PackedCustody {
    outcomes: Scratch<Option<PackedOutcome>>,
    pre: Scratch<PreOutcome>,
}

struct PreOutcome {
    binding: u128,
    clause: usize,
    result: Option<bool>,
}

impl PackedCustody {
    pub(super) fn prepare(
        plan: Option<&PackedPositions<'_>>,
        actions: &PreparedActions<'_>,
        fund_pre: bool,
        eval: &EvalContext<'_>,
        usage: &mut ResidentUsage,
        sink: &mut impl SuccessorSink,
    ) -> Result<Self, ExpansionFailure> {
        // Retain provider outcomes through every ordered projection so the
        // projection never calls a provider a second time.
        let mut custody = Self::default();
        let base = usage.merge_workspace_bytes;
        if let Some(plan) =
            plan.filter(|plan| custody_fits::<Option<PackedOutcome>>(plan.supported_count(), eval))
        {
            custody
                .outcomes
                .reserve_admitted(plan.supported_count(), eval, |requested| {
                    usage.merge_workspace_bytes = base + u128::from(requested);
                    sink.resize_producer(*usage)
                })
                .or_else(|failure| {
                    if builder_pressure(&failure) {
                        Ok(())
                    } else {
                        Err(failure)
                    }
                })?;
            usage.merge_workspace_bytes = base + u128::from(custody.outcomes.retained_bytes());
            sink.resize_producer(*usage)?;
            if custody.outcomes.retained_bytes() > 0 {
                custody
                    .outcomes
                    .resize(plan.supported_count(), None, eval)?;
            }
        }
        let count = fund_pre
            .then(|| {
                actions.actions.iter().try_fold(0_usize, |count, action| {
                    count.checked_add(action.application.clauses.pre.len())
                })
            })
            .flatten();
        if let Some(count) = count.filter(|&count| custody_fits::<PreOutcome>(count, eval)) {
            let retained = usage.merge_workspace_bytes;
            match custody.pre.reserve_admitted(count, eval, |requested| {
                usage.merge_workspace_bytes = retained + u128::from(requested);
                sink.resize_producer(*usage)
            }) {
                Ok(()) => {
                    for action in &actions.actions {
                        for &clause in &action.application.clauses.pre {
                            custody.pre.push(
                                PreOutcome {
                                    binding: action.bindings.start,
                                    clause,
                                    result: None,
                                },
                                eval,
                            )?;
                        }
                    }
                }
                Err(failure) if builder_pressure(&failure) => {}
                Err(failure) => return Err(failure),
            }
        }
        usage.merge_workspace_bytes = base
            + u128::from(custody.outcomes.retained_bytes())
            + u128::from(custody.pre.retained_bytes());
        sink.resize_producer(*usage)?;
        Ok(custody)
    }

    pub(super) fn enabled(&self) -> bool {
        !self.outcomes.is_empty()
    }

    pub(super) fn save(
        &mut self,
        index: usize,
        outcome: PackedOutcome,
    ) -> Result<(), ExpansionFailure> {
        let slot = self
            .outcomes
            .as_mut_slice()
            .get_mut(index)
            .ok_or_else(|| stop(BROKEN))?;
        if slot.replace(outcome).is_some() {
            return Err(stop(BROKEN));
        }
        Ok(())
    }

    pub(super) fn read(&self, index: usize) -> Option<PackedOutcome> {
        self.outcomes.get(index).copied().flatten()
    }

    pub(super) fn pre(&self, binding: u128, clause: usize) -> Option<Option<bool>> {
        self.pre
            .iter()
            .find(|slot| slot.binding == binding && slot.clause == clause)
            .map(|slot| slot.result)
    }

    pub(super) fn save_pre(&mut self, binding: u128, clause: usize, value: bool) {
        if let Some(slot) = self
            .pre
            .as_mut_slice()
            .iter_mut()
            .find(|slot| slot.binding == binding && slot.clause == clause)
        {
            slot.result = Some(value);
        }
    }
}

fn custody_fits<T>(count: usize, eval: &EvalContext<'_>) -> bool {
    let free = eval.builder().bound().saturating_sub(eval.builder().live());
    let bytes = count.max(4).saturating_mul(std::mem::size_of::<T>());
    filament_exact::length_amount(bytes) <= free / 2
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::StorageBudget;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9", "FR-1070-AC-14")]
    fn bounded_page_reclaims_slots_only_for_an_earlier_wide_event() {
        let slot = selected_slots_bytes(1);
        let bounds = crate::simulation::test_route::bounds();
        let storage = StorageBudget::new(StorageClass::Builder, 16 * slot);
        let eval = EvalContext::route_root_with_owner(&bounds, storage);
        let _scratch = eval.builder().reserve(2 * slot).unwrap();
        let mut projection = Reselection::new(Phase::Rejections);
        projection.start_page(&eval);
        let offer = |projection: &mut Reselection, source, bytes| {
            projection
                .offer(
                    Key {
                        transition: None,
                        post: None,
                        clause: None,
                        source,
                    },
                    bytes,
                    true,
                    None,
                    &eval,
                    |_| {
                        Ok(Event::Rejection {
                            occurrence: ActionOccurrence::general(
                                0,
                                NativeParentOrdinal(0),
                                0,
                                NativeRowOrdinal(source),
                            ),
                            reason: None,
                        })
                    },
                )
                .unwrap();
        };
        for source in 2..7 {
            offer(&mut projection, source, 0);
        }
        let wide = usize::try_from(12 * slot).unwrap();
        offer(&mut projection, 7, wide);
        assert_eq!(projection.selected.len(), 5);
        assert!(projection.more);
        offer(&mut projection, 1, wide);
        assert_eq!(projection.selected.len(), 1);
        assert_eq!(projection.selected.peek().unwrap().key.source, 1);
        assert_eq!(eval.builder().live(), 15 * slot);
    }

    #[test]
    #[trace("FR-1097-AC-9", "FR-1070-AC-14")]
    fn first_slot_pressure_with_a_wide_key_can_continue_by_rank() {
        let slot = selected_slots_bytes(1);
        let bounds = crate::simulation::test_route::bounds();
        let storage = StorageBudget::new(StorageClass::Builder, 2 * slot);
        let eval = EvalContext::route_root_with_owner(&bounds, storage);
        let mut projection = Reselection::new(Phase::Successors);
        for _ in 0..2 {
            projection.start_page(&eval);
            let key = eval.builder().reserve(2 * slot - slot / 2).unwrap();
            let failure = projection
                .offer(
                    Key {
                        transition: None,
                        post: None,
                        clause: None,
                        source: 0,
                    },
                    0,
                    false,
                    Some(key),
                    &eval,
                    |_| panic!("the first slot cannot fit alongside the provisional key"),
                )
                .unwrap_err();
            assert!(builder_pressure(&failure));
            assert!(projection.downshift());
        }
        assert!(projection.rank_only());
        assert_eq!(eval.builder().live(), 0);
    }
}
