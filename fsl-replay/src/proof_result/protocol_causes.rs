// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a protocol analysis is unsupported or inconclusive, as a proof result
//! records it; the analyses are in `protocol_analysis`.

use filament_contract_model::CheckedNodeId;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

/// The cause slug of a construct outside the `bounded-static` profile
/// (FR-575), under the `unsupported_projection` code.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum UnsupportedSlug {
    /// A protocol activated `on each` trigger rather than `on origin`.
    ActivationOnEach,
    /// A role with a dynamic population.
    DynamicRolePopulation,
    /// A queue with a symbolic capacity.
    SymbolicQueueCapacity,
    /// A `join` that is not `all`, or carries an `outstanding` policy.
    UnsupportedJoin,
    /// A `repeat`.
    Repeat,
    /// A compensation.
    Compensation,
    /// A timed `await`.
    TimedAwait,
    /// A control outside the profile's list: `check`, `attempt`, `effect`,
    /// `event`, `commit` or `fence`.
    UnsupportedControl,
    /// Realizability only: a construct `fsl-eval` refuses to step.
    EvaluatorUnsupported,
}

impl UnsupportedSlug {
    /// The slug's kebab-case spelling.
    #[must_use]
    pub(crate) const fn as_str(self) -> &'static str {
        match self {
            Self::ActivationOnEach => "activation-on-each",
            Self::DynamicRolePopulation => "dynamic-role-population",
            Self::SymbolicQueueCapacity => "symbolic-queue-capacity",
            Self::UnsupportedJoin => "unsupported-join",
            Self::Repeat => "repeat",
            Self::Compensation => "compensation",
            Self::TimedAwait => "timed-await",
            Self::UnsupportedControl => "unsupported-control",
            Self::EvaluatorUnsupported => "evaluator-unsupported",
        }
    }

    /// The catalog code every slug sits under.
    #[must_use]
    pub const fn code(self) -> &'static str {
        "unsupported_projection"
    }
}

/// A construct outside the bounded static profile (FR-575): its slug and
/// the checked node id of the construct.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedCause {
    /// The construct's slug.
    pub slug: UnsupportedSlug,
    /// The construct's checked node id.
    pub node: CheckedNodeId,
    /// The named policy of an `unsupported-join`, or the `fsl-eval` cause.
    pub detail: Option<String>,
}

/// Why a search is inconclusive (FR-573).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InconclusiveCause {
    /// The method completed up to the horizon without a counterexample.
    Horizon,
    /// A realizability premise the claim did not state (PA-8).
    PremiseNotStated {
        /// `role_knowledge`, `environment`, or `capacities` for a symbolic
        /// capacity the subject's binding gives no value (FSpec FR-785).
        member: &'static str,
    },
    /// The counterexample's replay disagreed with the checked graph
    /// (ADR-018 SM-7).
    ReplayDisagreed,
    /// Realizability: a role's observation class has no common winning
    /// action and no refutation is forced (PA-18).
    Unforced,
    /// Realizability: the strategy table failed the in-engine replay walk
    /// (PA-19).
    StrategyReplayFailed,
    /// Realizability: a channel's open delivery range was cut at its
    /// capacity and the horizon, and the result depended on it (PA-7).
    CutCount,
    /// Realizability: the result depended on an evaluation `fsl-eval` left
    /// undecided: an undetermined clause or protocol expression, or a
    /// terminal predicate undefined or refused at a terminal state.
    Undecided,
    /// Realizability reached the configured live-instance bound while an
    /// activation remained enabled.
    InstanceBoundReached {
        /// The `max_live_instances` value in force.
        max_live_instances: u64,
    },
}

impl InconclusiveCause {
    /// The cause's FR-331 wire spelling (FR-573).
    #[must_use]
    pub(crate) const fn as_str(&self) -> &'static str {
        match self {
            Self::Horizon => "bound-reached",
            Self::PremiseNotStated { .. } => "premise-not-stated",
            Self::ReplayDisagreed => "replay-disagreed",
            Self::Unforced => "unforced-refutation",
            Self::StrategyReplayFailed => "strategy-replay-failed",
            Self::CutCount => "cut-count",
            Self::Undecided => "undecided-evaluation",
            Self::InstanceBoundReached { .. } => "instance-bound-reached",
        }
    }
}
