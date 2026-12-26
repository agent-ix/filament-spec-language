// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whether the regenerative method's start state is recurrent (FR-190,
//! ADR-024 ST-7): the cycles cut at each return estimate the long-run
//! fraction only of a chain that keeps returning.

use std::collections::BTreeMap;

use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelFinding, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;

use super::{broken, state_key_halt, SampleHalt};

/// Whether every state reachable from `start` can reach `start` again, over
/// at most `max_states` states. A larger state space, and a state whose
/// successors are undecided, are not shown to be recurrent.
///
/// The graph is the model's, over discrete states: it has every step a timed
/// run takes, so a state it cannot return from is never missed, but a return
/// that only the clocks forbid is.
pub(super) fn start_recurs(
    system: &ModelSystem<'_>,
    start: ModelSimState,
    max_states: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, SampleHalt> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    let (key, _) = system
        .state_key(&start, identity, ctx)
        .map_err(state_key_halt)?;
    let mut seen = BTreeMap::from([(key, 0_usize)]);
    // The states that step into each state, by discovery index.
    let mut into: Vec<Vec<usize>> = vec![Vec::new()];
    let mut frontier = vec![(0_usize, start)];
    while let Some((at, state)) = frontier.pop() {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        let expansion = system.successors(&state, ctx).map_err(SampleHalt::from)?;
        if expansion
            .findings
            .iter()
            .any(ModelFinding::leaves_successors_undecided)
        {
            return Ok(false);
        }
        for (_, post) in expansion.successors {
            let (key, _) = system
                .state_key(&post, identity, ctx)
                .map_err(state_key_halt)?;
            let next = into.len();
            let index = *seen.entry(key).or_insert(next);
            if index == next {
                if u64::try_from(next).map_err(|_| broken())? >= max_states {
                    return Ok(false);
                }
                into.push(Vec::new());
                frontier.push((index, post));
            }
            into.get_mut(index).ok_or_else(broken)?.push(at);
        }
    }
    let mut returns = vec![false; into.len()];
    let mut back = vec![0_usize];
    let mut count = 0_usize;
    while let Some(at) = back.pop() {
        for &from in into.get(at).ok_or_else(broken)? {
            let reached = returns.get_mut(from).ok_or_else(broken)?;
            if !*reached {
                *reached = true;
                count += 1;
                back.push(from);
            }
        }
    }
    // A start state with no step at all never leaves itself.
    Ok(into.len() == 1 || count == into.len())
}
