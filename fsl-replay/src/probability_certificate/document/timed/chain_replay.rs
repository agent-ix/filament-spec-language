// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's replay of a refuting chain (FR-922-AC-6, FR-922-AC-7,
//! FR-921).
//!
//! The checker rebuilds every chain state from the initial state with the
//! stated delays and operations through `TimedSystem` (delay admission, guard
//! and invariant threading, resets), requires the stated state keys, goal
//! flags and branches to equal what it recomputed, solves the chain itself
//! with [`chain::expected_elapsed`], and compares the stated value, then the
//! claim's bound, with the solved one. Nothing is read from the producer.

use super::chain::{self, ChainState};
use super::*;
use crate::probability_certificate::ChainRefusal;
use ix_trace_rs::implements;

fn refuse(cause: ChainRefusal) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Chain(cause)
}

fn key_text(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
) -> Result<String, ProbabilityDocumentError> {
    timed
        .state_key(state)
        .map(|key| key.hex())
        .map_err(|_| ProbabilityDocumentError::Unsupported)
}

/// The states one draw of `operation` reaches from `delayed`, merged by key,
/// each with its probability, in draw order.
fn branches_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    delayed: &TimedState,
    operation: &str,
    cancel: &Cancel,
) -> Result<Vec<(String, TimedState, Rational)>, ProbabilityDocumentError> {
    let actions = system
        .actions_with_cancel(delayed.discrete(), cancel)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let mut chosen = actions
        .into_iter()
        .filter(|action| action.identity.operation == operation);
    let (Some(action), None) = (chosen.next(), chosen.next()) else {
        return Err(refuse(ChainRefusal::ActionNotEnabled));
    };
    let steps = timed
        .steps(delayed)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let mut merged: Vec<(String, TimedState, Rational)> = Vec::new();
    for draw in action.draws {
        let [(transition, discrete_post)] = draw.successors.as_slice() else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        let wanted = system
            .state_key(
                discrete_post,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let reached = steps.iter().find_map(|(step, post)| {
            let same = step.transition() == transition
                && system
                    .state_key(
                        post.discrete(),
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                    )
                    .is_ok_and(|key| key.0 == wanted.0);
            same.then_some(post)
        });
        let Some(post) = reached else {
            return Err(refuse(ChainRefusal::ActionNotEnabled));
        };
        let key = key_text(timed, post)?;
        if let Some(edge) = merged.iter_mut().find(|edge| edge.0 == key) {
            edge.2 = edge.2.add(&draw.probability);
        } else {
            merged.push((key, post.clone(), draw.probability.clone()));
        }
    }
    Ok(merged)
}

/// Rebuild and solve `chain` for the claim's target `predicate`; the solved
/// value, which the chain's stated value must equal.
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-6", "FR-922-AC-7")]
#[implements("FR-201-AC-81", "FR-202-AC-3")]
pub(super) fn solve(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    chain: &TimedChain,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<Rational, ProbabilityDocumentError> {
    // A clock-reading target needs TS-5 observation edges and the original
    // recurrent continuation; a concrete delay/operation chain has neither.
    if predicate.clock_parts().is_some() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let size = chain.states.len();
    if size > limits.states {
        return Err(refuse(ChainRefusal::LimitReached));
    }
    let initial = usize::try_from(chain.initial).unwrap_or(usize::MAX);
    if initial >= size {
        return Err(refuse(ChainRefusal::Malformed));
    }
    let keys: BTreeSet<&str> = chain
        .states
        .iter()
        .map(|state| state.state.as_str())
        .collect();
    if keys.len() != size {
        return Err(refuse(ChainRefusal::Malformed));
    }
    let mut starts = timed.initial()?;
    let (Some(start), None) = (starts.pop(), starts.pop()) else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let mut rebuilt: Vec<Option<TimedState>> = vec![None; size];
    rebuilt[initial] = Some(start);
    let mut pending = vec![initial];
    let mut solved: Vec<Option<ChainState>> = vec![None; size];
    while let Some(at) = pending.pop() {
        charge_work(meter, cancel, 1)?;
        let stated = &chain.states[at];
        let Some(current) = rebuilt[at].clone() else {
            return Err(refuse(ChainRefusal::Malformed));
        };
        if key_text(timed, &current)? != stated.state {
            return Err(refuse(ChainRefusal::StateDiffers));
        }
        if mean_target(timed, predicate, binding, &current, cancel)? != stated.goal {
            return Err(refuse(ChainRefusal::GoalDiffers));
        }
        if stated.goal {
            if !stated.branches.is_empty() || !stated.action.is_empty() || !stated.delay.is_zero() {
                return Err(refuse(ChainRefusal::Malformed));
            }
            solved[at] = Some(ChainState {
                delay: zero(),
                branches: Vec::new(),
                goal: true,
            });
            continue;
        }
        let delayed = timed
            .delay(&current, &stated.delay)
            .map_err(|_| ProbabilityDocumentError::Unsupported)?
            .ok_or_else(|| refuse(ChainRefusal::DelayNotAdmitted))?;
        let recomputed = branches_of(system, timed, &delayed, &stated.action, cancel)?;
        if recomputed.len() != stated.branches.len() {
            return Err(refuse(ChainRefusal::BranchesDiffer));
        }
        let mut branches = Vec::with_capacity(recomputed.len());
        for (key, post, probability) in recomputed {
            let Some(branch) = stated.branches.iter().find(|branch| {
                usize::try_from(branch.target)
                    .ok()
                    .and_then(|target| chain.states.get(target))
                    .is_some_and(|target| target.state == key)
            }) else {
                return Err(refuse(ChainRefusal::BranchesDiffer));
            };
            if branch.probability != probability {
                return Err(refuse(ChainRefusal::BranchesDiffer));
            }
            let target = usize::try_from(branch.target).unwrap_or(usize::MAX);
            if rebuilt[target].is_none() {
                rebuilt[target] = Some(post);
                pending.push(target);
            }
            branches.push((target, probability));
        }
        solved[at] = Some(ChainState {
            delay: stated.delay.clone(),
            branches,
            goal: false,
        });
    }
    let states: Vec<ChainState> = solved
        .into_iter()
        .collect::<Option<_>>()
        .ok_or_else(|| refuse(ChainRefusal::Malformed))?;
    chain::expected_elapsed(&states, initial, |units| charge_work(meter, cancel, units))
}
