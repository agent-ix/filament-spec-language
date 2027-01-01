// SPDX-License-Identifier: AGPL-3.0-or-later
//! One bounded delivery page after the original checked stage overflowed.

use super::super::super::ModelFinding;
use super::*;
use filament_exact::{StorageClass, StorageLease};
use fsl_foundation::stop_record::{storage_setting, StopCause};
use std::{cmp::Ordering, collections::BinaryHeap};
use triomphe::Arc as TicketArc;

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
                .map_or(0, |value| value.len())
                .saturating_add(self.post.as_ref().map_or(0, Vec::capacity))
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
    after: Option<(Key, StorageLease)>,
    selected: BinaryHeap<Selected>,
    backing: Option<StorageLease>,
    capacity: u64,
    weight: u64,
    more: bool,
    source_finding: u128,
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
        }
    }

    pub(super) fn start_page(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        let free = eval.builder().bound().saturating_sub(eval.builder().live());
        let slot = std::mem::size_of::<Selected>() as u64;
        self.capacity = free / 2;
        let count = usize::try_from((self.capacity / slot).clamp(1, order::WINDOW_EDGES as u64))
            .map_err(|_| stop(BROKEN))?;
        let backing = eval
            .builder()
            .reserve(slot * count as u64)
            .map_err(ExpansionFailure::from_stop)?;
        self.selected
            .try_reserve_exact(count)
            .map_err(|_| allocation::<Selected>())?;
        self.weight = slot * self.selected.capacity() as u64;
        self.backing = if self.selected.capacity() == count {
            Some(backing)
        } else {
            drop(backing);
            Some(
                eval.builder()
                    .reserve(self.weight)
                    .map_err(ExpansionFailure::from_stop)?,
            )
        };
        self.more = false;
        self.source_finding = 0;
        Ok(())
    }

    fn offer(
        &mut self,
        key: Key,
        event_bytes: usize,
        charge_event: bool,
        eval: &EvalContext<'_>,
        capture: impl FnOnce() -> Result<Event, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if self.after.as_ref().is_some_and(|(after, _)| key <= *after) {
            return Ok(());
        }
        if self.more && self.selected.peek().is_some_and(|item| key >= item.key) {
            return Ok(());
        }
        let key_bytes = key.bytes();
        let event_bytes = filament_exact::length_amount(event_bytes);
        let weight = key_bytes.saturating_add(event_bytes);
        while !self.selected.is_empty()
            && (self.selected.len() == self.selected.capacity()
                || self.weight.saturating_add(weight) > self.capacity)
        {
            self.more = true;
            if self.selected.peek().is_some_and(|item| key >= item.key) {
                return Ok(());
            }
            let removed = self.selected.pop().ok_or_else(|| stop(BROKEN))?;
            self.weight -= removed.weight;
        }
        let key_lease = eval
            .builder()
            .reserve(key_bytes)
            .map_err(ExpansionFailure::from_stop)?;
        let _event_lease = charge_event
            .then(|| eval.builder().reserve(event_bytes))
            .transpose()
            .map_err(ExpansionFailure::from_stop)?;
        let event = capture()?;
        self.weight = self.weight.saturating_add(weight);
        self.selected.push(Selected {
            key,
            event,
            weight,
            key_lease,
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
        transition: Arc<[u8]>,
        result: Option<Value>,
        effects: FrameEffects<'_>,
        origins: Option<&fsl_semantics::model::object_environment::ReferenceOriginIndices>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let key = Key {
            transition: Some(transition),
            post: Some(
                relation
                    .canonical_key_bytes(post, eval)
                    .map_err(super::super::canonical::expansion_failure)?,
            ),
            clause: None,
            source: occurrence.ordinal().0,
        };
        let bytes = StagedStep::capture_bytes(invocation, parent, post, &effects)?;
        self.offer(key, bytes, false, eval, || {
            let unchanged = relation
                .layout
                .equivalent_rows(parent, &relation.layout, post)
                .map_err(read_failure)?;
            let step = StagedStep::capture(
                invocation, occurrence, choice, parent, post, unchanged, result, effects, origins,
                eval,
            )?;
            Ok(Event::Successor(
                TicketArc::try_new(step).map_err(|_| allocation::<StagedStep>())?,
            ))
        })
    }

    pub(super) fn finding(
        &mut self,
        occurrence: ActionOccurrence,
        label: &NativeScalarAction,
        candidate: Option<&crate::simulation::StateKey>,
        clause: String,
        reason: Arc<ClauseOutcome>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let source = self.source_finding;
        self.source_finding = source.checked_add(1).ok_or_else(|| stop(BROKEN))?;
        let key = Key {
            transition: Some(label.key.clone()),
            post: candidate.map(|key| key.as_bytes().to_vec()),
            clause: Some(clause.clone()),
            source,
        };
        let bytes = std::mem::size_of::<ModelFinding>()
            .saturating_add(super::super::super::retained::transition(&label.transition))
            .saturating_add(candidate.map_or(0, crate::simulation::StateKey::byte_len))
            .saturating_add(super::super::super::retained::arc_allocation(
                reason.as_ref(),
            ))
            .saturating_add(clause.capacity());
        self.offer(key, bytes, true, eval, || {
            Ok(Event::Finding {
                occurrence,
                finding: ModelFinding::ContractUndetermined {
                    transition: label.transition.clone(),
                    candidate: candidate.cloned(),
                    clause,
                    evaluation: super::super::super::SharedClauseOutcome::from_reading(reason),
                },
            })
        })
    }

    pub(super) fn reject(
        &mut self,
        occurrence: ActionOccurrence,
        reason: Option<Arc<ClauseOutcome>>,
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let key = Key {
            transition: None,
            post: None,
            clause: None,
            source: occurrence.ordinal().0,
        };
        let bytes = reason.as_ref().map_or(0, |reason| {
            super::super::super::retained::arc_allocation(reason.as_ref())
        });
        self.offer(key, bytes, true, eval, || {
            Ok(Event::Rejection { occurrence, reason })
        })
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
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            match item.event {
                Event::Finding {
                    occurrence,
                    finding: ref event,
                } => {
                    sink.observe(
                        ExpansionEvent::Finding {
                            occurrence,
                            finding: event,
                        },
                        eval,
                    )?;
                    finding = true;
                }
                Event::Rejection { occurrence, reason } => {
                    observe_rejection(occurrence, reason.as_deref(), eval, sink)?
                }
                Event::Successor(ref step) => StagedStep::publish_labeled(
                    step, relation, parent, context, &item.key, eval, sink,
                )?,
            }
            self.after = Some((item.key, item.key_lease));
        }
        self.backing = None;
        Ok((self.more, finding))
    }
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
        if let Some(plan) =
            plan.filter(|plan| custody_fits::<Option<PackedOutcome>>(plan.binding_count(), eval))
        {
            if let Err(failure) = custody.outcomes.resize(plan.binding_count(), None, eval) {
                if !builder_pressure(&failure) {
                    return Err(failure);
                }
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
            match custody.pre.reserve(count, eval) {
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
        Ok(custody)
    }

    pub(super) fn enabled(&self) -> bool {
        !self.outcomes.is_empty()
    }

    pub(super) fn save(
        &mut self,
        rank: u128,
        outcome: PackedOutcome,
    ) -> Result<(), ExpansionFailure> {
        let rank = usize::try_from(rank).map_err(|_| stop(BROKEN))?;
        let slot = self
            .outcomes
            .as_mut_slice()
            .get_mut(rank)
            .ok_or_else(|| stop(BROKEN))?;
        if slot.replace(outcome).is_some() {
            return Err(stop(BROKEN));
        }
        Ok(())
    }

    pub(super) fn read(&self, rank: u128) -> Option<PackedOutcome> {
        self.outcomes
            .get(usize::try_from(rank).ok()?)
            .copied()
            .flatten()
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
