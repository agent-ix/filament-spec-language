// SPDX-License-Identifier: AGPL-3.0-or-later
//! The names, role steps and finding values of a protocol arena (ADR-039
//! rank 0). The arena builder and its checks stay in the parent module.

use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;

use crate::protocol_analysis::{Observed, StrategyAction};

/// The names the arena's steps resolve to in the linked package.
pub struct ArenaNames {
    /// Each control by its declared name; `None` for a shared name.
    pub(super) controls: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel by its declared name; `None` for a shared name.
    pub(super) channels: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel's (sender, receiver) roles, by channel node.
    pub(super) ends: BTreeMap<CheckedNodeId, (usize, usize)>,
    /// The roles, ascending.
    pub(super) roles: Vec<CheckedNodeId>,
    /// The progress and terminal obligation: the `finish` member.
    pub(super) finish: CheckedNodeId,
    /// The holder of the safety obligations: the clause.
    pub(super) clause: CheckedNodeId,
}

/// A role's step: the role (an index into [`ArenaNames::roles`]), its action
/// and what it observes.
#[derive(Clone, Debug)]
pub struct RoleStep {
    /// The role's index.
    pub role: usize,
    /// The action.
    pub action: StrategyAction,
    /// What the role observes at this step, in order.
    pub observed: Vec<Observed>,
}

/// What a state's findings decide about a play.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FindingValue {
    /// A violated invariant loses the play.
    Lose,
    /// An undecided evaluation, or a weak-access shape (which `fsl-eval`
    /// reports with no successor, so the terminal class would otherwise blame
    /// `finish`), leaves it open.
    Undecided,
}
