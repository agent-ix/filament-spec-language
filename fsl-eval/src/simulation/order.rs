// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101's canonical order: initial-state admission order and each parent's
//! successor order. `explore`, `sample` and `replay` walk the same ordered lists,
//! so this module is the one place that computes them.

use crate::simulation::expansion::{Expansion, ExpansionStop};
use crate::simulation::explore::TransitionSystem;
use crate::simulation::key::StateKey;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;
use std::cell::Cell;

/// One initial state, keyed before admission.
pub(crate) struct InitialState<S> {
    pub(crate) state: S,
    pub(crate) key: StateKey,
}

/// Every distinct initial state `system` declares, in ascending state-key
/// byte order, with equal keys coalesced into one state (FR-101).
///
/// # Errors
///
/// [`EncodingRefusal`] when any initial state's `TransitionSystem::Key` has
/// no RFC 8785 encoding.
pub(crate) fn sorted_initial<S: TransitionSystem>(
    system: &S,
    identity: IdentityLimits,
) -> Result<Vec<InitialState<S::State>>, super::NotSimulated> {
    let states = system
        .try_initial()
        .map_err(|refusal| super::NotSimulated::initial(refusal.into()))?;
    sort_initial(system, identity, states).map_err(Into::into)
}

#[implements("FR-101-AC-9", "FR-101-AC-2")]
pub(crate) fn sort_initial<S: TransitionSystem>(
    system: &S,
    identity: IdentityLimits,
    states: Vec<S::State>,
) -> Result<Vec<InitialState<S::State>>, EncodingRefusal> {
    let mut items: Vec<InitialState<S::State>> = states
        .into_iter()
        .map(|state| -> Result<InitialState<S::State>, EncodingRefusal> {
            let key = system.encoded_state_key(&state, identity)?;
            Ok(InitialState { state, key })
        })
        .collect::<Result<Vec<_>, _>>()?;
    items.sort_by(|a, b| a.key.as_bytes().cmp(b.key.as_bytes()));
    items.dedup_by(|a, b| a.key == b.key);
    Ok(items)
}

/// One successor, keyed and with its transition identity's
/// canonical bytes, ready to sort.
#[derive(Clone)]
pub(crate) struct OrderedSuccessor<T, S> {
    pub(crate) transition: T,
    pub(crate) state: S,
    pub(crate) key: StateKey,
}

/// One successor paired with its transition identity's canonical bytes,
/// pending the sort in [`expand`].
type PendingSuccessor<T, S> = (Vec<u8>, OrderedSuccessor<T, S>);

#[implements("FR-101-AC-1")]
fn compare_edge<T, S>(
    (left_bytes, left): &PendingSuccessor<T, S>,
    (right_bytes, right): &PendingSuccessor<T, S>,
) -> std::cmp::Ordering {
    left_bytes
        .cmp(right_bytes)
        .then_with(|| left.key.cmp(&right.key))
}

#[implements("FR-101-AC-2", "FSpec-FR-181-AC-16")]
fn same_edge<T, S>(
    (left_bytes, left): &PendingSuccessor<T, S>,
    (right_bytes, right): &PendingSuccessor<T, S>,
) -> bool {
    left_bytes == right_bytes && left.key == right.key
}

fn conflicting_edge<T: PartialEq, S>(
    left: &PendingSuccessor<T, S>,
    right: &PendingSuccessor<T, S>,
    order: SuccessorOrder<S>,
) -> bool {
    same_edge(left, right)
        && (left.1.transition != right.1.transition
            || !(order.same_payload)(&left.1.state, &right.1.state))
}

fn inconsistent_successor() -> ExpansionStop {
    ExpansionStop {
        cause: filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ),
        limit: None,
        allocation_requested: None,
    }
}

/// One state's expansion with its successors in canonical order, or the
/// system's stop.
pub(crate) enum Expanded<T, S, F> {
    /// The state expanded.
    Successors {
        /// Every distinct successor, in FR-101's canonical order.
        successors: Vec<OrderedSuccessor<T, S>>,
        /// The state's findings, in the system's own order.
        findings: Vec<F>,
    },
    /// The system returned an [`ExpansionStop`].
    Stopped(ExpansionStop),
}

/// [`expand`]'s result: the expansion, or the first encoding refusal reached.
type ExpandResult<T, S, F> = Result<Expanded<T, S, F>, EncodingRefusal>;

/// Expand `state` once. Its successors come back in ascending JCS byte
/// order of their transition identity; successors with equal transition
/// identities are ordered by ascending post-state key bytes (FR-101-AC-1).
///
/// # Errors
///
/// [`EncodingRefusal`] when any successor's transition identity or
/// `TransitionSystem::Key` has no RFC 8785 encoding.
#[implements("FR-101-AC-1", "FR-101-AC-2")]
pub(crate) fn expand<S: TransitionSystem>(
    system: &S,
    state: &S::State,
    identity: IdentityLimits,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    expand_under(system, state, identity, SuccessorOrder::plain())
}

/// Canonical pair ordering and the route-specific payload absent from the key.
pub(super) struct SuccessorOrder<S> {
    same_payload: fn(&S, &S) -> bool,
}

impl<S> SuccessorOrder<S> {
    pub(super) fn plain() -> Self {
        Self::checking(|_, _| true)
    }

    pub(super) const fn checking(same_payload: fn(&S, &S) -> bool) -> Self {
        Self { same_payload }
    }
}

impl<S> Copy for SuccessorOrder<S> {}

impl<S> Clone for SuccessorOrder<S> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Expand in canonical order, retaining one occurrence of each transition and
/// state key pair.
pub(super) fn expand_under<S: TransitionSystem>(
    system: &S,
    state: &S::State,
    identity: IdentityLimits,
    order: SuccessorOrder<S::State>,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    order_expansion(system, system.successors(state), identity, order)
}

/// Expand with a physical envelope split between producer storage and the
/// canonical sort/commit staging. The two allocations coexist until the
/// ordered output is ready, so each receives only half the parent allowance.
pub(super) fn expand_under_scratch<S: TransitionSystem>(
    system: &S,
    state: &S::State,
    identity: IdentityLimits,
    order: SuccessorOrder<S::State>,
    scratch_bytes: usize,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    let producer_bytes = scratch_bytes / 2;
    let sort_bytes = scratch_bytes.saturating_sub(producer_bytes);
    let expansion = system.successors_with_scratch(state, producer_bytes);
    order_expansion_scratch(
        system,
        expansion,
        identity,
        order,
        producer_bytes,
        sort_bytes,
    )
}

type RawExpansion<S> = Result<
    Expansion<
        <S as TransitionSystem>::TransitionId,
        <S as TransitionSystem>::State,
        <S as TransitionSystem>::Finding,
    >,
    ExpansionStop,
>;

/// Order an expansion produced with the caller's live cancellation handle.
#[implements("FSpec-FR-181-AC-16")]
pub(super) fn order_expansion<S: TransitionSystem>(
    system: &S,
    expansion: RawExpansion<S>,
    identity: IdentityLimits,
    order: SuccessorOrder<S::State>,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    let expansion = match expansion {
        Ok(expansion) => expansion,
        Err(stop) => return Ok(Expanded::Stopped(stop)),
    };
    let mut items: Vec<PendingSuccessor<S::TransitionId, S::State>> = expansion
        .successors
        .into_iter()
        .map(|(transition, next)| -> Result<_, EncodingRefusal> {
            let transition_bytes = system.encoded_transition_key(&transition, identity)?;
            let key = system.encoded_state_key(&next, identity)?;
            Ok((
                transition_bytes,
                OrderedSuccessor {
                    transition,
                    state: next,
                    key,
                },
            ))
        })
        .collect::<Result<Vec<_>, _>>()?;
    items.sort_by(compare_edge);
    if items
        .array_windows()
        .any(|[left, right]| conflicting_edge(left, right, order))
    {
        return Ok(Expanded::Stopped(inconsistent_successor()));
    }
    items.dedup_by(|left, right| same_edge(left, right));
    Ok(Expanded::Successors {
        successors: items.into_iter().map(|(_, item)| item).collect(),
        findings: expansion.findings,
    })
}

fn order_expansion_scratch<S: TransitionSystem>(
    system: &S,
    expansion: RawExpansion<S>,
    identity: IdentityLimits,
    order: SuccessorOrder<S::State>,
    producer_bytes: usize,
    scratch_bytes: usize,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    let expansion = match expansion {
        Ok(expansion) => expansion,
        Err(stop) => return Ok(Expanded::Stopped(stop)),
    };
    let successor_count = expansion.successors.len();
    let Some(producer_storage) = expansion_scratch_bytes(system, &expansion) else {
        return Ok(Expanded::Stopped(physical_scratch_stop(
            producer_bytes,
            producer_bytes.saturating_add(1),
        )));
    };
    if producer_storage > producer_bytes {
        return Ok(Expanded::Stopped(physical_scratch_stop(
            producer_bytes,
            producer_storage,
        )));
    }
    // The producer's reserved half continues to hold the moved payload.
    // Charge the sort-side slots, keys and output slots before publication;
    // the ordinal breaks equal-key ties without allocating a stable sort.
    type Slot<T, S> = (usize, PendingSuccessor<T, S>);
    let mut items: Vec<Slot<S::TransitionId, S::State>> = Vec::new();
    let mut successors: Vec<OrderedSuccessor<S::TransitionId, S::State>> = Vec::new();
    let slots = successor_count.saturating_mul(
        std::mem::size_of::<Slot<S::TransitionId, S::State>>().saturating_add(std::mem::size_of::<
            OrderedSuccessor<S::TransitionId, S::State>,
        >()),
    );
    if slots > scratch_bytes || slots == usize::MAX {
        return Ok(Expanded::Stopped(physical_scratch_stop(
            scratch_bytes,
            slots,
        )));
    }
    if items.try_reserve_exact(successor_count).is_err()
        || successors.try_reserve_exact(successor_count).is_err()
    {
        return Ok(Expanded::Stopped(ExpansionStop::allocation(slots)));
    }
    let mut staged_bytes = items
        .capacity()
        .saturating_mul(std::mem::size_of::<Slot<S::TransitionId, S::State>>())
        .saturating_add(successors.capacity().saturating_mul(std::mem::size_of::<
            OrderedSuccessor<S::TransitionId, S::State>,
        >()));
    if staged_bytes > scratch_bytes {
        return Ok(Expanded::Stopped(physical_scratch_stop(
            scratch_bytes,
            staged_bytes,
        )));
    }
    for (ordinal, (transition, next)) in expansion.successors.into_iter().enumerate() {
        let transition_bytes =
            match bounded_canonical_bytes(&transition, identity, scratch_bytes - staged_bytes) {
                Ok(bytes) => bytes,
                Err(EncodingRefusal::Allocation { requested }) => {
                    return Ok(Expanded::Stopped(ExpansionStop::allocation(requested)))
                }
                Err(error) => return Err(error),
            };
        staged_bytes = staged_bytes.saturating_add(transition_bytes.capacity());
        if staged_bytes > scratch_bytes {
            return Ok(Expanded::Stopped(physical_scratch_stop(
                scratch_bytes,
                staged_bytes,
            )));
        }
        let key = match system.state_key_with_scratch(&next, identity, scratch_bytes - staged_bytes)
        {
            Ok(key) => key,
            Err(EncodingRefusal::Allocation { requested }) => {
                return Ok(Expanded::Stopped(ExpansionStop::allocation(requested)))
            }
            Err(error) => return Err(error),
        };
        staged_bytes = staged_bytes.saturating_add(state_key_storage_bytes(key.as_bytes().len()));
        if staged_bytes > scratch_bytes {
            return Ok(Expanded::Stopped(physical_scratch_stop(
                scratch_bytes,
                staged_bytes,
            )));
        }
        items.push((
            ordinal,
            (
                transition_bytes,
                OrderedSuccessor {
                    transition,
                    state: next,
                    key,
                },
            ),
        ));
    }
    items.sort_unstable_by(|(a_ordinal, left), (b_ordinal, right)| {
        compare_edge(left, right).then_with(|| a_ordinal.cmp(b_ordinal))
    });
    if items
        .array_windows()
        .any(|[(_, left), (_, right)]| conflicting_edge(left, right, order))
    {
        return Ok(Expanded::Stopped(inconsistent_successor()));
    }
    items.dedup_by(|(_, left), (_, right)| same_edge(left, right));
    successors.extend(items.into_iter().map(|(_, (_, item))| item));
    Ok(Expanded::Successors {
        successors,
        findings: expansion.findings,
    })
}

/// A cumulative, per-key upper bound on physical capacity requests. Native
/// writers request the old/new overlap when growing. Work and initialized
/// length do not consume caller accounting here.
pub(super) struct KeyScratch {
    limit: usize,
    used: Cell<usize>,
    denied: Cell<usize>,
}

impl KeyScratch {
    pub(super) const fn new(limit: usize) -> Self {
        Self {
            limit,
            used: Cell::new(0),
            denied: Cell::new(0),
        }
    }

    fn admit(&self, bytes: usize) -> bool {
        let next = self.used.get().saturating_add(bytes);
        if next > self.limit || next == usize::MAX {
            self.denied.set(next);
            return false;
        }
        self.used.set(next);
        true
    }

    pub(super) fn refusal(&self) -> EncodingRefusal {
        EncodingRefusal::Allocation {
            requested: self.denied.get(),
        }
    }

    pub(super) fn state_key(&self, bytes: Vec<u8>) -> Result<StateKey, EncodingRefusal> {
        if !self.admit(state_key_storage_bytes(bytes.len())) {
            return Err(self.refusal());
        }
        Ok(StateKey::from_canonical_bytes(bytes))
    }
}

impl filament_exact::Reservation for KeyScratch {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.admit(bytes)
            .then_some(())
            .ok_or(filament_exact::ReservationDenied)
    }
}

impl filament_exact::IntegerDecimalBudget for KeyScratch {
    fn work(&mut self, _: u64) -> Result<(), filament_exact::ReservationDenied> {
        Ok(())
    }
}

impl crate::simulation::model::ModelKeyBudget for KeyScratch {
    fn integer(
        &mut self,
        _: &filament_exact::Integer,
    ) -> Result<(), filament_exact::ReservationDenied> {
        Ok(())
    }
}

fn state_key_storage_bytes(bytes: usize) -> usize {
    bytes
        .saturating_add(StateKey::storage_layout().size())
        .saturating_add(6 * std::mem::size_of::<usize>())
}

/// Use the canonical owner's physical reservation callbacks for every writer
/// allocation, including the final sink that receives the complete bytes.
pub(super) fn bounded_canonical_bytes(
    value: &impl filament_canonical::Encode,
    identity: IdentityLimits,
    scratch_bytes: usize,
) -> Result<Vec<u8>, EncodingRefusal> {
    struct WriterReservation<'a>(&'a KeyScratch);
    impl filament_canonical::Reservation for WriterReservation<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
            self.0
                .admit(bytes)
                .then_some(())
                .ok_or(filament_canonical::ReservationDenied)
        }
    }
    struct Sink<'a> {
        budget: &'a KeyScratch,
        bytes: Vec<u8>,
    }
    impl filament_canonical::Sink for Sink<'_> {
        fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
            let required = self.bytes.len().saturating_add(bytes.len());
            if required > self.bytes.capacity() {
                if !self.budget.admit(required) {
                    return Err(filament_canonical::Error::ReservationDenied {
                        requested: required,
                    });
                }
                self.bytes
                    .try_reserve_exact(required - self.bytes.len())
                    .map_err(|_| filament_canonical::Error::Allocation {
                        requested: required,
                    })?;
            }
            self.bytes.extend_from_slice(bytes);
            Ok(())
        }
    }
    let budget = KeyScratch::new(scratch_bytes);
    let mut sink = Sink {
        budget: &budget,
        bytes: Vec::new(),
    };
    match filament_canonical::encode_with_reservation(
        &mut sink,
        value,
        filament_canonical::Limits::new(identity.input_bytes),
        &mut WriterReservation(&budget),
    ) {
        Ok(_) => Ok(sink.bytes),
        Err(filament_canonical::Error::ReservationDenied { .. }) => Err(budget.refusal()),
        Err(error) => Err(EncodingRefusal::of(&error, identity)),
    }
}

fn physical_scratch_stop(limit_bytes: usize, requested_bytes: usize) -> ExpansionStop {
    ExpansionStop::allocation(requested_bytes.max(limit_bytes.saturating_add(1)))
}

fn expansion_scratch_bytes<S: TransitionSystem>(
    system: &S,
    expansion: &Expansion<S::TransitionId, S::State, S::Finding>,
) -> Option<usize> {
    let mut bytes = std::mem::size_of::<Expansion<S::TransitionId, S::State, S::Finding>>()
        .checked_add(
            expansion
                .successors
                .capacity()
                .checked_mul(std::mem::size_of::<(S::TransitionId, S::State)>())?,
        )?
        .checked_add(
            expansion
                .findings
                .capacity()
                .checked_mul(std::mem::size_of::<S::Finding>())?,
        )?;
    for (transition, state) in &expansion.successors {
        bytes = bytes.checked_add(system.successor_scratch_bytes(transition, state)?)?;
    }
    for finding in &expansion.findings {
        bytes = bytes.checked_add(system.finding_scratch_bytes(finding)?)?;
    }
    Some(bytes)
}
