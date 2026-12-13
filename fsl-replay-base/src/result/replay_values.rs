// SPDX-License-Identifier: AGPL-3.0-or-later
//! Data returned by replaying state-graph and protocol evidence.

use crate::result::terminal_data::ReachedLimit;
use crate::result::DisagreementCause;
use fsl_eval::simulation::StateKey;

/// How replay of a state-graph witness settled.
#[derive(Debug)]
pub enum GraphReplaySettlement {
    /// The evidence reproduced the engine's result.
    Reproduced,
    /// The evidence disagrees with the engine.
    Inconclusive(DisagreementCause),
    /// Replay stopped at a limit.
    Stopped(ReachedLimit),
}

/// Result of replaying state-graph evidence.
#[derive(Debug)]
pub struct GraphReplayResult {
    /// The settlement.
    pub settlement: GraphReplaySettlement,
    /// Predicates evaluated, in evidence order.
    pub evaluated_predicates: Vec<(filament_checked::model::state_graph::PredicateRole, bool)>,
    /// Number of states in a replayed trap closure.
    pub closure_nodes: Option<u64>,
    /// First target state's key in a replayed trap closure.
    pub first_target: Option<StateKey>,
    /// Whether this is a unique-path claim.
    pub unique_path: bool,
}

/// Why a protocol replay disagrees with the checked graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WalkDisagreement {
    /// The named choice is not a choice in the graph.
    UnknownChoice,
    /// The role need not merge the decision.
    NotMustMerge,
    /// A step is not an admitted successor.
    StepNotSuccessor(fsl_package_read::protocol_view::PortRef),
    /// A path does not end at its stated action.
    ActionMismatch,
    /// A path leaves its stated branch.
    WrongBranch,
    /// The cases merge or diverge elsewhere.
    NotTheStatedDivergence,
    /// A branch holds events beyond the horizon.
    Cut,
}

/// How protocol counterexample replay settled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolReplaySettlement {
    /// The walk reproduced the stated divergence.
    Reproduced,
    /// The walk disagrees with the checked graph.
    Inconclusive(WalkDisagreement),
}

/// Result of replaying protocol-analysis evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolReplayResult {
    /// The settlement.
    pub settlement: ProtocolReplaySettlement,
}

impl ProtocolReplayResult {
    /// The category carried by this replay result.
    #[must_use]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self.settlement {
            ProtocolReplaySettlement::Reproduced => Category::Success,
            ProtocolReplaySettlement::Inconclusive(_) => Category::Inconclusive,
        }
    }
}
