// SPDX-License-Identifier: AGPL-3.0-or-later
//! The counterexample of a protocol projection (PA-11), the evidence a replay
//! request carries and the result of its replay (PA-20), as data;
//! `protocol_analysis` derives and re-walks it.

use filament_contract_model::CheckedNodeId;
use fsl_package_read::protocol_view::PortRef;

use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use crate::result::SeparatingWitnessRecord;

/// Whether a communication sends or receives.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Direction {
    /// A send.
    Send,
    /// A receive.
    Receive,
}

/// One communication seen from a role (PA-10).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Action {
    /// Send or receive.
    pub direction: Direction,
    /// The other role.
    pub peer: CheckedNodeId,
    /// The message type node.
    pub message_type: CheckedNodeId,
    /// The global event.
    pub at: PortRef,
}

/// The kind of a decision point (PA-27) that projection merges at.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DecisionKind {
    /// A `choice`, owned by its `by` role.
    Choice,
    /// A `repeat` guard read, owned by its `by` role.
    Repeat,
}

/// The owner of a projection decision point.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DecisionOwner {
    /// A protocol role owns the decision.
    Role(CheckedNodeId),
    /// The environment owns the decision.
    Environment,
}

/// A projection decision point that distinguishes a truthful counterexample
/// (FR-890-AC-5).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProjectionDecision {
    /// A choice or repeat guard read whose branches do not merge for the
    /// projected role.
    Choice {
        /// Whether the decision point is a `choice` or a `repeat`.
        point: DecisionKind,
        /// The decision point's node.
        choice: CheckedNodeId,
        /// The choice owner.
        owner: DecisionOwner,
        /// The two case body nodes.
        cases: [CheckedNodeId; 2],
        /// Paths from the choice to the divergent actions.
        paths: [Vec<PortRef>; 2],
        /// The divergent actions, or `None` for branch end.
        actions: Box<[Option<Action>; 2]>,
    },
    /// A replicated role instance is scheduled to act before receiving a
    /// message that pins this event to that instance.
    ActingInstance {
        /// The first send event on a possible instance thread.
        event: PortRef,
        /// Scheduling an acting instance belongs to the environment.
        owner: DecisionOwner,
        /// The two distinct live instances the environment may schedule.
        instances: [u64; 2],
        /// The authored role maximum permitting these instances.
        maximum: u64,
    },
}

/// A minimal counterexample (PA-11, PA-25).
#[derive(Debug)]
pub struct ProjectionCounterexample {
    /// The structural key.
    pub key: ProtocolAnalysisKey,
    /// The projected role.
    pub role: CheckedNodeId,
    /// The decision and its two divergent ways.
    pub decision: ProjectionDecision,
    /// The FR-351 record (PA-24).
    pub separating_witness: SeparatingWitnessRecord,
}

impl ProjectionCounterexample {
    /// The length PA-11 minimises: the sum of the two paths' event counts.
    #[must_use]
    pub fn length(&self) -> usize {
        match &self.decision {
            ProjectionDecision::Choice { paths, .. } => paths[0].len() + paths[1].len(),
            ProjectionDecision::ActingInstance { .. } => 1,
        }
    }

    /// The choice node when this is a choice counterexample.
    #[must_use]
    pub fn choice(&self) -> Option<&CheckedNodeId> {
        match &self.decision {
            ProjectionDecision::Choice { choice, .. } => Some(choice),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }

    /// The choice owner when this is a choice counterexample.
    #[must_use]
    pub fn owner(&self) -> Option<&DecisionOwner> {
        match &self.decision {
            ProjectionDecision::Choice { owner, .. } => Some(owner),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }

    /// The indexed choice case, path and action when this is a choice counterexample.
    #[must_use]
    pub fn choice_side(
        &self,
        side: usize,
    ) -> Option<(&CheckedNodeId, &[PortRef], Option<&Action>)> {
        match &self.decision {
            ProjectionDecision::Choice {
                cases,
                paths,
                actions,
                ..
            } => Some((
                cases.get(side)?,
                paths.get(side)?.as_slice(),
                actions.get(side)?.as_ref(),
            )),
            ProjectionDecision::ActingInstance { .. } => None,
        }
    }
}

/// The evidence a `ReplaySource::ProtocolAnalysis` request carries: the
/// counterexample to re-walk (PA-20).
#[derive(Debug)]
pub struct ProtocolAnalysisEvidence {
    /// The counterexample.
    pub counterexample: ProjectionCounterexample,
}

impl ProtocolAnalysisEvidence {
    /// The evidence's measured encoded size.
    #[must_use]
    pub fn measured_bytes(&self) -> usize {
        let ce = &self.counterexample;
        let paths = match &ce.decision {
            ProjectionDecision::Choice { paths, .. } => {
                (paths[0].len() + paths[1].len()) * std::mem::size_of::<PortRef>()
            }
            ProjectionDecision::ActingInstance { .. } => 0,
        };
        std::mem::size_of_val(ce) + paths + ce.separating_witness.measured_bytes()
    }
}

/// Why a counterexample's replay disagrees with the checked graph.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WalkDisagreement {
    /// The named choice is no choice of the graph.
    UnknownChoice,
    /// The role is told the outcome (or owns the choice), so nothing need
    /// merge there.
    NotMustMerge,
    /// A step is not an admitted successor of its predecessor.
    StepNotSuccessor(PortRef),
    /// A path does not end at its stated action, or the action is not the
    /// role's.
    ActionMismatch,
    /// A path leaves the case it is stated for.
    WrongBranch,
    /// The two cases merge, or diverge elsewhere than stated.
    NotTheStatedDivergence,
    /// A branch holds events beyond the horizon.
    Cut,
}

/// How a counterexample replay settled (ADR-018 SM-7).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ProtocolReplaySettlement {
    /// The walk reproduced the stated divergence.
    Reproduced,
    /// The walk disagrees with the checked graph.
    Inconclusive(WalkDisagreement),
}

/// The result of the `ReplaySource::ProtocolAnalysis` arm.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolReplayResult {
    /// The settlement.
    pub settlement: ProtocolReplaySettlement,
}

impl ProtocolReplayResult {
    /// The category the result carries: a reproduced walk is a success, a
    /// disagreeing one `inconclusive`.
    #[must_use]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self.settlement {
            ProtocolReplaySettlement::Reproduced => Category::Success,
            ProtocolReplaySettlement::Inconclusive(_) => Category::Inconclusive,
        }
    }
}
