// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite refutations of the producer's checked dense plan policies.

use super::{open, Funding, Node, StateId, TimedClaim, TimedClaimError};

/// The negation of a safety formula has no lower-only release. Inspect the
/// body before adding the existential wrapper for Each's activation.
pub(super) fn safety_body(
    nodes: &[Node],
    funding: Funding<'_, '_>,
) -> Result<bool, TimedClaimError> {
    for node in nodes {
        funding.work(1)?;
        if let Node::Release { window, .. } = node {
            if window.as_ref().is_none_or(open) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

impl TimedClaim {
    /// Whether the original plan body is in the safety fragment.
    pub fn is_plan_safety(&self) -> bool {
        self.plan_safety
    }

    /// Whether this reached negation run has completed its witness.
    pub fn refutes_plan_prefix(&self, state: StateId) -> bool {
        self.plan_safety
            && self.states.get(state.index()).is_some_and(|config| {
                config.started && config.pending.is_empty() && config.blocks.is_empty()
            })
    }
}
