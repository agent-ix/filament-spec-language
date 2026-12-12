// SPDX-License-Identifier: AGPL-3.0-or-later
//! The names, role steps and finding values of a protocol arena (ADR-039
//! rank 0). The arena builder and its checks stay in the parent module.

use std::collections::BTreeMap;

use filament_contract_model::CheckedNodeId;

use crate::protocol_analysis::strategy::{Observed, StrategyAction};

/// The names the arena's steps resolve to in the linked package.
pub struct ArenaNames {
    /// Each control by its declared name; `None` for a shared name.
    controls: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel by its declared name; `None` for a shared name.
    channels: BTreeMap<String, Option<CheckedNodeId>>,
    /// Each channel's (sender, receiver) roles, by channel node.
    ends: BTreeMap<CheckedNodeId, (usize, usize)>,
    /// The roles, ascending.
    roles: Vec<CheckedNodeId>,
    /// The progress and terminal obligation: the `finish` member.
    finish: CheckedNodeId,
    /// The holder of the safety obligations: the clause.
    clause: CheckedNodeId,
}

impl ArenaNames {

    /// The roles, ascending by node.
    #[must_use]
    pub fn roles(&self) -> &[CheckedNodeId] {
        &self.roles
    }

    /// The `finish` member: the progress and terminal obligation.
    #[must_use]
    pub fn finish(&self) -> &CheckedNodeId {
        &self.finish
    }

    /// Borrow the stored control-name entries, including their ambiguity marks.
    pub fn control_members(&self) -> &BTreeMap<String, Option<CheckedNodeId>> {
        &self.controls
    }

    /// Borrow the stored channel-name entries, including their ambiguity marks.
    pub fn channel_members(&self) -> &BTreeMap<String, Option<CheckedNodeId>> {
        &self.channels
    }

    /// The clause: the holder of the safety obligations.
    #[must_use]
    pub fn clause(&self) -> &CheckedNodeId {
        &self.clause
    }
}

/// Internal operations on [`ArenaNames`] used by higher replay layers.
#[doc(hidden)]
pub trait ArenaNamesExt: Sized {
    /// Store supplied name maps, channel ends, ordered roles and obligation nodes.
    /// The caller resolves ambiguity, orders the roles and derives channel ends.
    fn from_members(
        controls: BTreeMap<String, Option<CheckedNodeId>>,
        channels: BTreeMap<String, Option<CheckedNodeId>>,
        ends: BTreeMap<CheckedNodeId, (usize, usize)>,
        roles: Vec<CheckedNodeId>,
        finish: CheckedNodeId,
        clause: CheckedNodeId,
    ) -> Self;
    /// Borrow the stored channel ends, indexed by channel node.
    fn end_members(&self) -> &BTreeMap<CheckedNodeId, (usize, usize)>;
}

impl ArenaNamesExt for ArenaNames {
    #[must_use]
    fn from_members(
        controls: BTreeMap<String, Option<CheckedNodeId>>,
        channels: BTreeMap<String, Option<CheckedNodeId>>,
        ends: BTreeMap<CheckedNodeId, (usize, usize)>,
        roles: Vec<CheckedNodeId>,
        finish: CheckedNodeId,
        clause: CheckedNodeId,
    ) -> Self {
        Self {
            controls,
            channels,
            ends,
            roles,
            finish,
            clause,
        }
    }
    fn end_members(&self) -> &BTreeMap<CheckedNodeId, (usize, usize)> {
        &self.ends
    }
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
