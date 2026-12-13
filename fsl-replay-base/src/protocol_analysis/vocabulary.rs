// SPDX-License-Identifier: AGPL-3.0-or-later
//! The premise refusal, run limit and settled result of a protocol analysis
//! (ADR-039 rank 0). The premise builders stay in the parent module.

use filament_contract_model::CheckedNodeId;
use fsl_package_read::protocol_view::ViewRefusal;

use crate::proof_result::protocol_causes::{InconclusiveCause, UnsupportedCause};
use crate::proof_result::protocol_key::ProtocolAnalysisKey;
use crate::result::terminal_data::ModelCheckLimit;

/// Why premises (a) and (b) were not built from a package.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum PremiseRefusal {
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// A node the view named is not in the package.
    #[error("the package holds no node {0:?}")]
    UnknownNode(CheckedNodeId),
    /// A queue belongs to no channel of the clause.
    #[error("the queue {queue:?} names no channel of the clause")]
    OrphanQueue {
        /// The queue node.
        queue: CheckedNodeId,
    },
    /// A channel of the clause has no queue.
    #[error("the channel {channel:?} has no queue")]
    ChannelWithoutQueue {
        /// The channel node.
        channel: CheckedNodeId,
    },
}

/// A run limit that stopped a run before its method completed, stating the
/// limit and the value used (PA-14).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunLimit {
    /// `max_states`, `max_transitions` or the evaluation meter.
    pub limit: ModelCheckLimit,
    /// The value in force.
    pub value: u64,
}

/// The settlement of one analysis, by the FR-360 labels (PA-20). `A` is the
/// artifact of a `proved` result, `C` the counterexample of a `refuted` one.
/// A run that a limit stopped is `Failed` and carries neither.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AnalysisOutcome<A, C> {
    /// Sound, closed-scope, `Uncertified`.
    Proved(A),
    /// A decisive counterexample.
    Refuted(C),
    /// Undecided: a horizon or an unstated premise.
    Inconclusive(InconclusiveCause),
    /// A construct outside the profile.
    Unsupported(UnsupportedCause),
    /// A run limit stopped the run: `resource-incomplete`.
    Failed(RunLimit),
}

/// A result: its key, stored as a structured value, and its outcome.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolAnalysisResult<A, C> {
    /// The key the result is a function of.
    pub key: ProtocolAnalysisKey,
    /// The settlement.
    pub outcome: AnalysisOutcome<A, C>,
}
