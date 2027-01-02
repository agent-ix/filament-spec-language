// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded delivery page after the original checked stage overflowed.

use super::super::super::ModelFinding;
use super::*;
use std::{cmp::Ordering, collections::BinaryHeap};
use triomphe::Arc as TicketArc;

mod rank;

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
    after: Option<Key>,
    selected: BinaryHeap<Selected>,
    more: bool,
    source_finding: u128,
    distinguish_results: bool,
    source_successor: u128,
    slot_limit: usize,
    key_only: bool,
    target: bool,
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
            more: false,
            source_finding: 0,
            distinguish_results: false,
            source_successor: 0,
            slot_limit: order::WINDOW_EDGES,
            key_only: false,
            target: false,
            rank_only: false,
            rank_watermark: None,
            rank_request: None,
            rank_reply: None,
        }
    }

    pub(super) fn start_page(&mut self, _eval: &EvalContext<'_>) {
        self.more = false;
        self.source_finding = 0;
        self.source_successor = 0;
    }

    pub(super) fn downshift(&mut self) -> bool {
        if self.key_only || (self.selected.is_empty() && self.after.is_some()) {
            self.rank_only = true;
            self.rank_watermark = self.after.take().map(|key| key.source);
            self.target = false;
            self.selected = BinaryHeap::new();
            return true;
        }
        if self.selected.is_empty() || self.target {
            return false;
        }
        let slots = self.selected.len();
        self.selected = BinaryHeap::new();
        self.slot_limit = slots.max(1);
        self.key_only = slots <= 1;
        true
    }

    pub(super) fn begin_target(&mut self) -> bool {
        if !self.key_only || self.selected.is_empty() {
            return false;
        }
        self.rank_watermark = self.after.take().map(|key| key.source);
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
        capture: impl FnOnce(&Key) -> Result<Event, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let mut item = self.selected.peek_mut().ok_or_else(|| stop(BROKEN))?;
        if matches!(item.event, Event::KeyOnly) {
            item.event = capture(&item.key)?;
        }
        Ok(())
    }

    fn reserve_slots(&mut self, slots: usize) -> Result<(), ExpansionFailure> {
        self.selected
            .try_reserve_exact(slots.saturating_sub(self.selected.len()))
            .map_err(|_| allocation::<Selected>())
    }

    fn fit(&mut self, key: &Key) -> Result<bool, ExpansionFailure> {
        if self.selected.len() < self.slot_limit {
            self.reserve_slots(self.selected.len() + 1)?;
            return Ok(true);
        }
        self.more = true;
        if self.selected.peek().is_some_and(|last| *key >= last.key) {
            return Ok(false);
        }
        self.selected.pop().ok_or_else(|| stop(BROKEN))?;
        Ok(true)
    }

    fn post_key(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        row: RowRef<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<Vec<u8>, ExpansionFailure> {
        relation
            .canonical_key_bytes(row, eval)
            .map_err(super::super::canonical::expansion_failure)
    }

    fn offer(
        &mut self,
        key: Key,
        capture: impl FnOnce(&Key) -> Result<Event, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if self.after.as_ref().is_some_and(|after| key <= *after) {
            return Ok(());
        }
        if self.more && self.selected.peek().is_some_and(|item| key >= item.key) {
            return Ok(());
        }
        if !self.fit(&key)? {
            return Ok(());
        }
        let event = if self.key_only {
            Event::KeyOnly
        } else {
            capture(&key)?
        };
        self.selected.push(Selected { key, event });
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
        let capture = || {
            let unchanged = relation
                .layout
                .equivalent_rows(parent, &relation.layout, post)
                .map_err(read_failure)?;
            let step = StagedStep::capture(
                invocation, occurrence, choice, parent, post, unchanged, result, effects, origins,
                None, eval,
            )?;
            Ok(Event::Successor(
                TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?,
            ))
        };
        if self.rank_request.is_some() {
            self.rank_reply = Some(rank::Reply::Captured(capture()?));
            return Ok(());
        }
        if target == Some(true) {
            return self.capture_target(|_| capture());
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
        let post_key = self.post_key(relation, post, eval)?;
        let key = Key {
            transition: Some(transition),
            post: Some(post_key),
            clause: None,
            source,
        };
        self.offer(key, |_| capture())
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
        let post = match candidate.filter(|_| target.is_none()) {
            Some(row) => Some(self.post_key(relation, row, eval)?),
            None => None,
        };
        if self.rank_request.is_some() {
            let candidate = post.map(crate::simulation::StateKey::from_owned_canonical_bytes);
            self.rank_reply = Some(rank::Reply::Captured(Event::Finding {
                occurrence,
                finding: ModelFinding::ContractUndetermined {
                    transition,
                    candidate,
                    clause,
                    evaluation: super::super::super::SharedClauseOutcome::from_reading(reason),
                },
            }));
            return Ok(());
        }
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
            return self.capture_target(capture);
        }
        self.offer(key, capture)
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
                    self.rank_reply = Some(rank::Reply::Captured(Event::Rejection {
                        occurrence,
                        reason,
                    }));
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
        let capture = |_: &Key| Ok(Event::Rejection { occurrence, reason });
        match self.target_matches(key.source) {
            Some(false) => Ok(()),
            Some(true) => self.capture_target(capture),
            None => self.offer(key, capture),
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
            self.after = Some(item.key);
        }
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
            let Some(rank::Reply::Captured(event)) =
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
    ) -> Result<Self, ExpansionFailure> {
        let mut custody = Self::default();
        if let Some(plan) = plan {
            custody
                .outcomes
                .resize(plan.supported_count(), None, eval)?;
        }
        let count = fund_pre
            .then(|| {
                actions.actions.iter().try_fold(0_usize, |count, action| {
                    count.checked_add(action.application.clauses.pre.len())
                })
            })
            .flatten();
        if let Some(count) = count {
            custody.pre.reserve(count, eval)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9")]
    fn bounded_page_reclaims_slots_only_for_an_earlier_wide_event() {
        crate::simulation::test_route::with_ctx(|eval| {
            let mut projection = Reselection::new(Phase::Rejections);
            projection.start_page(eval);
            let offer = |projection: &mut Reselection, source| {
                projection
                    .offer(
                        Key {
                            transition: None,
                            post: None,
                            clause: None,
                            source,
                        },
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
                offer(&mut projection, source);
            }
            offer(&mut projection, 7);
            assert_eq!(projection.selected.len(), 5);
            assert!(projection.more);
            offer(&mut projection, 1);
            assert_eq!(projection.selected.len(), 1);
            assert_eq!(projection.selected.peek().unwrap().key.source, 1);
        });
    }

    #[test]
    #[trace("FR-1097-AC-9")]
    fn explicit_rank_mode_is_available_for_large_pages() {
        let mut projection = Reselection::new(Phase::Successors);
        projection.key_only = true;
        assert!(projection.downshift());
        assert!(projection.rank_only());
    }
}
