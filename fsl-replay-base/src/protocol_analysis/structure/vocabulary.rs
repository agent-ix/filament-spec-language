// SPDX-License-Identifier: AGPL-3.0-or-later
//! The stored data of the global event structure (ADR-039 rank 0): run
//! limits, event kinds, choice bases and branch-merge results. Building the
//! structure and answering questions of it stay in the parent module.

use filament_contract_model::CheckedNodeId;
use filament_exact::Cancel;
use fsl_package_read::protocol_view::PortRef;

use crate::proof_result::protocol_evidence::Action;
use crate::protocol_analysis::artifact::vocabulary::{JoinPolicy, OutstandingPolicy};

/// The remaining controls for one native branch merge shared by production
/// and replay of the resulting projection counterexample.
pub struct ProjectionMergeControls<'a> {
    /// Maximum native merge depth.
    pub max_depth: u64,
    /// Accumulated merge calls, updated by the native merge.
    pub calls: &'a mut u64,
    /// Original cancellation handle.
    pub cancel: &'a Cancel,
}

/// The run limits a structure build counts against (PA-14). They are outside
/// every key: a run one of them stops settles `failed`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RunBudget {
    /// The most events (states) the structure may hold.
    pub max_states: u64,
    /// The most covering edges (transitions) the structure may hold.
    pub max_transitions: u64,
}

impl RunBudget {
    /// The published default of `max_states`.
    pub const DEFAULT_MAX_STATES: u64 = 4_096;
    /// The published default of `max_transitions`.
    pub const DEFAULT_MAX_TRANSITIONS: u64 = 262_144;
}

impl Default for RunBudget {
    fn default() -> Self {
        Self {
            max_states: Self::DEFAULT_MAX_STATES,
            max_transitions: Self::DEFAULT_MAX_TRANSITIONS,
        }
    }
}

/// One communication's endpoints: the channel and its sending and receiving
/// roles and message type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Comm {
    /// The `channel` node.
    pub channel: CheckedNodeId,
    /// The sending role.
    pub sender: CheckedNodeId,
    /// The receiving role.
    pub receiver: CheckedNodeId,
    /// The message type node.
    pub message_type: CheckedNodeId,
}

/// What a global event is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GlobalEventKind {
    /// A `send` control.
    Send(Comm),
    /// A `receive` control.
    Receive(Comm),
    /// A `choice` control.
    Choice {
        /// The owning role (or the protocol node, which no role is).
        owner: CheckedNodeId,
        /// The cases `(label, body)`, ascending by label bytes.
        cases: Vec<(String, CheckedNodeId)>,
        /// The `receive` controls whose payload binder the choice's decision
        /// facts read: an outcome-carrying message (FR-053-AC-1).
        carriers: Vec<CheckedNodeId>,
    },
    /// The entry of a `parallel`.
    Region {
        /// The branch bodies, ascending by label bytes.
        branches: Vec<CheckedNodeId>,
    },
    /// The exit of a `parallel`.
    Join {
        /// The branch bodies, ascending by label bytes.
        branches: Vec<CheckedNodeId>,
        /// The policy that decides when the join fires.
        policy: JoinPolicy,
        /// The labels the join waits on.
        joined: Vec<String>,
        /// How branches outside the winning set are handled.
        outstanding: Option<OutstandingPolicy>,
    },
    /// A role-owned protocol control that does not communicate or branch.
    Control {
        /// The control operation.
        operation: fsl_package_read::protocol_view::ControlOperation,
        /// Its owning role, when the control has one.
        owner: Option<CheckedNodeId>,
        /// A repeat's authored bound, when present.
        maximum: Option<u64>,
        /// A timed await's closed window and clock, when present.
        window: Option<(u64, u64, String)>,
        /// The type of a step's bound result record, when present.
        record_type: Option<CheckedNodeId>,
        /// A repeat's alternatives, for a `repeat` control.
        repeat: Option<RepeatCases>,
    },
}

/// The branches of a `repeat` guard read (PA-27): `continue` runs the body,
/// `exit` leaves the repeat, `exhausted` runs the bounded repeat's last
/// branch.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RepeatCases {
    /// The body node `continue` runs.
    pub body: CheckedNodeId,
    /// The `exhausted` node, when the repeat has a `max`.
    pub exhausted: Option<CheckedNodeId>,
    /// The `receive` controls whose payload binder the guard's `visible`
    /// facts read: an outcome-carrying message.
    pub carriers: Vec<CheckedNodeId>,
}

/// Why a role is not made to merge the branches of a choice (PA-10).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ChoiceBasis {
    /// The role owns the choice: a local internal choice.
    Owner,
    /// An earlier message the role sent or received carries the outcome: a
    /// local external choice, keyed by that message.
    Informed {
        /// The `receive` control whose payload the decision reads.
        carrier: CheckedNodeId,
    },
    /// Every branch starts with a receive from one peer and the message types
    /// differ across branches: a local external choice keyed by the type.
    ReceiveDistinguished {
        /// The one peer.
        peer: CheckedNodeId,
    },
    /// The role is told nothing: its branches must merge.
    MustMerge,
}

/// One divergent pair of actions at the first layer two branches differ.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Divergence {
    /// The action of the first branch; `None` when that branch has none left.
    pub first: Option<Action>,
    /// The action of the second branch; `None` when that branch has none left.
    pub second: Option<Action>,
}

/// The result of merging two branches for a role.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BranchMerge {
    /// Every layer paired off: the pairs of global events that merge.
    Merged(Vec<(PortRef, PortRef)>),
    /// Some layer did not pair off: every divergent pair at that layer.
    Diverged(Vec<Divergence>),
    /// A branch holds events beyond the horizon, so the pairing is not known.
    Cut,
    /// The runs to compare exceed the caller's budget of run merges.
    Exhausted,
}
