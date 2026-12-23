// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101's canonical order: initial-state admission order and each parent's
//! successor order. `explore`, `sample` and `replay` walk the same ordered lists,
//! so this module is the one place that computes them.

use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::explore::TransitionSystem;
use crate::simulation::key::{StateKey, StateKeyError};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;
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
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<InitialState<S::State>>, super::NotSimulated> {
    let states = system
        .try_initial(ctx)
        .map_err(|refusal| super::NotSimulated::initial(refusal.into()))?;
    sort_initial(system, identity, states, ctx).map_err(Into::into)
}

#[implements("FR-101-AC-9", "FR-101-AC-2")]
pub(crate) fn sort_initial<S: TransitionSystem>(
    system: &S,
    identity: IdentityLimits,
    states: Vec<S::State>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<InitialState<S::State>>, StateKeyError> {
    let mut items: Vec<InitialState<S::State>> = states
        .into_iter()
        .map(|state| -> Result<InitialState<S::State>, StateKeyError> {
            let key = system.encoded_state_key(&state, identity, ctx)?;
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
    /// The system returned an [`ExpansionFailure`].
    Stopped(ExpansionFailure),
}

/// [`expand`]'s result: the expansion, or the first encoding refusal reached.
type ExpandResult<T, S, F> = Result<Expanded<T, S, F>, EncodingRefusal>;

/// Expand `state` once. Its successors come back in ascending JCS byte
/// order of their transition identity; successors with equal transition
/// identities are ordered by ascending post-state key bytes (FR-101-AC-1).
/// Equal transition and post-state keys denote one successor and are
/// coalesced; equal keys whose transitions or payloads disagree stop the
/// expansion as a broken invariant.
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
    ctx: &mut EvalContext<'_>,
) -> ExpandResult<S::TransitionId, S::State, S::Finding> {
    let expansion = match system.successors(state, ctx) {
        Ok(expansion) => expansion,
        Err(stop) => return Ok(Expanded::Stopped(stop)),
    };
    let items = expansion
        .successors
        .into_iter()
        .map(|(transition, next)| -> Result<_, StateKeyError> {
            let transition_bytes = system.encoded_transition_key(&transition, identity)?;
            let key = system.encoded_state_key(&next, identity, ctx)?;
            Ok((
                transition_bytes,
                OrderedSuccessor {
                    transition,
                    state: next,
                    key,
                },
            ))
        })
        .collect::<Result<Vec<PendingSuccessor<S::TransitionId, S::State>>, _>>();
    // A kernel stop of a successor's key encoding ends the expansion as a
    // stop; an encoding refusal stays the caller's refusal.
    let mut items = match items {
        Ok(items) => items,
        Err(StateKeyError::Encoding(refusal)) => return Err(refusal),
        Err(StateKeyError::Stopped(stop)) => {
            return Ok(Expanded::Stopped(
                crate::simulation::ExpansionFailure::Stopped(stop),
            ));
        }
        Err(StateKeyError::NotAStop(stop)) => {
            return Ok(Expanded::Stopped(
                crate::simulation::ExpansionFailure::from_stop(stop.0),
            ));
        }
    };
    items.sort_by(|(a_bytes, a_item), (b_bytes, b_item)| {
        a_bytes
            .cmp(b_bytes)
            .then_with(|| a_item.key.as_bytes().cmp(b_item.key.as_bytes()))
    });
    let mut distinct: Vec<PendingSuccessor<S::TransitionId, S::State>> =
        Vec::with_capacity(items.len());
    for (bytes, item) in items {
        if let Some((last_bytes, last)) = distinct.last() {
            if *last_bytes == bytes && last.key == item.key {
                if last.transition == item.transition
                    && system.same_successor_payload(&last.state, &item.state)
                {
                    continue;
                }
                return Ok(Expanded::Stopped(ExpansionFailure::fault(
                    CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                )));
            }
        }
        distinct.push((bytes, item));
    }
    Ok(Expanded::Successors {
        successors: distinct.into_iter().map(|(_, item)| item).collect(),
        findings: expansion.findings,
    })
}
