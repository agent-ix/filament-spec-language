// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101's canonical order: initial-state admission order and each parent's
//! successor order. `explore`, `sample` and `replay` walk the same ordered lists,
//! so this module is the one place that computes them.

use crate::simulation::expansion::{Expansion, ExpansionStop};
use crate::simulation::explore::TransitionSystem;
use crate::simulation::key::StateKey;
use crate::simulation::AccountingPolicy;
use fsl_foundation::diagnostic::EncodingRefusal;
use filament_semantic_value::identity_limits::IdentityLimits;
use ix_trace_rs::implements;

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
    expand_under(system, state, identity, SuccessorOrder::plain(AccountingPolicy::V1))
}

/// Canonical pair ordering and the route-specific payload absent from the key.
pub(super) struct SuccessorOrder<S> {
    policy: AccountingPolicy,
    same_payload: fn(&S, &S) -> bool,
}

impl<S> SuccessorOrder<S> {
    pub(super) fn plain(policy: AccountingPolicy) -> Self {
        Self::checking(policy, |_, _| true)
    }

    pub(super) const fn checking(
        policy: AccountingPolicy,
        same_payload: fn(&S, &S) -> bool,
    ) -> Self {
        Self { policy, same_payload }
    }
}

impl<S> Copy for SuccessorOrder<S> {}

impl<S> Clone for SuccessorOrder<S> {
    fn clone(&self) -> Self {
        *self
    }
}

/// Expand in canonical order under the run's accounting contract. The
/// successor contract retains one occurrence of each transition and state key.
pub(super) fn expand_under<S: TransitionSystem>(
    system: &S,
    state: &S::State,
    identity: IdentityLimits,
    order: SuccessorOrder<S::State>,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    order_expansion(system, system.successors(state), identity, order)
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
    items.sort_by(|(a_bytes, a_item), (b_bytes, b_item)| {
        a_bytes
            .cmp(b_bytes)
            .then_with(|| a_item.key.as_bytes().cmp(b_item.key.as_bytes()))
    });
    if order.policy == AccountingPolicy::V2 {
        for [(left_bytes, left), (right_bytes, right)] in items.array_windows() {
            if left_bytes == right_bytes
                && left.key == right.key
                && (left.transition != right.transition
                    || !(order.same_payload)(&left.state, &right.state))
            {
                return Ok(Expanded::Stopped(ExpansionStop {
                    cause: filament_semantic_value::catalog::CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    ),
                    limit: None,
                    allocation_requested: None,
                }));
            }
        }
        items.dedup_by(|(a_bytes, a_item), (b_bytes, b_item)| {
            a_bytes == b_bytes && a_item.key == b_item.key
        });
    }
    Ok(Expanded::Successors {
        successors: items.into_iter().map(|(_, item)| item).collect(),
        findings: expansion.findings,
    })
}
