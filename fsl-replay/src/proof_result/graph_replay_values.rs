// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-170: what the replay of a state-graph outcome's evidence reports.

use fsl_eval::simulation::StateKey;

use crate::model_check::limits::ReachedLimit;
use crate::result::DisagreementCause;

/// How the replay of a state-graph outcome's evidence settled (FR-170).
#[derive(Debug)]
pub enum GraphReplaySettlement {
    /// `reproduced-with-evaluated-witness`: the evidence re-executed and
    /// every predicate it claims evaluated as claimed.
    Reproduced,
    /// `inconclusive`: the replay disagrees with the engine.
    Inconclusive(DisagreementCause),
    /// The replay of a trap's closure stopped at a limit.
    Stopped(ReachedLimit),
}

/// The result of replaying a state-graph outcome's evidence: the settlement
/// it was settled to.
#[derive(Debug)]
pub struct GraphReplayResult {
    /// The settlement.
    pub settlement: GraphReplaySettlement,
    /// Each claim predicate replay evaluated and its Boolean value, in
    /// evidence evaluation order.
    pub evaluated_predicates: Vec<(filament_checked::model::state_graph::PredicateRole, bool)>,
    /// The number of states in a replayed trap closure.
    pub closure_nodes: Option<u64>,
    /// The first target state's key in a replayed trap closure.
    pub first_target: Option<StateKey>,
    /// Whether the claim is a unique-path claim, whose end predicate FR-323
    /// names `to` in `evaluated_predicates` where other forms name `target`.
    pub unique_path: bool,
}
