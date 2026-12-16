// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-036 PA-20, FR-573: the settlement map of a protocol analysis. Both
//! kinds settle with the FSpec FR-360 labels through the FR-241, FR-242 and
//! FR-243 combination FR-360 names, by the native-engine rule (ADR-011 S6c,
//! ADR-018 SM-7, PC-1). A `refuted` outcome reaches this map only after its
//! counterexample replayed: each engine settles a refutation whose replay
//! disagrees `inconclusive` before returning it.

use fsl_replay_base::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
    UnavailabilityCause,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_engine::protocol_analysis::{
    AnalysisOutcome, InconclusiveCause as AnalysisInconclusiveCause, ProtocolAnalysisKey,
};
use fsl_replay_spine::spine::ProtocolAnalysisSettlement;
use ix_trace_rs::implements;

/// The FR-573 settlement map for a completed protocol analysis.
pub(super) trait SettleProtocolAnalysis: Sized {
    /// Apply the native-engine settlement rules to either analysis kind.
    #[must_use]
    fn of<A, C>(key: &ProtocolAnalysisKey, outcome: &AnalysisOutcome<A, C>) -> Self;
}

impl SettleProtocolAnalysis for ProtocolAnalysisSettlement {
    #[implements(
        "FR-573-AC-1",
        "FR-573-AC-2",
        "FR-573-AC-4",
        "FR-573-AC-5",
        "FR-573-AC-6",
        "FR-573-AC-7"
    )]
    fn of<A, C>(key: &ProtocolAnalysisKey, outcome: &AnalysisOutcome<A, C>) -> Self {
        match outcome {
            AnalysisOutcome::Proved(_) => Self {
                // No core checker exists for either engine (ADR-018 PC-1).
                value: TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Uncertified,
                },
                label: ResultLabel::Proved,
                basis: SettlementBasis::ClosedScope,
                execution: Execution::Completed,
                truth: Truth::Satisfied,
            },
            AnalysisOutcome::Refuted(_) => Self {
                value: TerminalValue::Refuted,
                label: ResultLabel::Refuted,
                basis: SettlementBasis::DecisiveCounterexample,
                execution: Execution::Completed,
                truth: Truth::Violated,
            },
            AnalysisOutcome::Inconclusive(cause) => Self {
                value: TerminalValue::Inconclusive(match cause {
                    AnalysisInconclusiveCause::Horizon => InconclusiveCause::BoundReached {
                        depth: max_depth(key),
                    },
                    other => InconclusiveCause::ProtocolAnalysis(other.clone()),
                }),
                label: ResultLabel::Inconclusive,
                basis: SettlementBasis::Unsettled,
                execution: Execution::Completed,
                truth: Truth::Pending,
            },
            AnalysisOutcome::Unsupported(cause) => Self {
                value: TerminalValue::Unsupported(UnavailabilityCause::ProtocolAnalysis(
                    cause.clone(),
                )),
                label: ResultLabel::Unsupported,
                basis: SettlementBasis::Unavailable,
                execution: Execution::Unsupported,
                truth: Truth::Unavailable,
            },
            // A run limit or the evaluation meter stopped the analysis
            // before its method completed: `resource-incomplete` (PA-14).
            AnalysisOutcome::Failed(limit) => Self {
                value: TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: limit.limit,
                    value: limit.value,
                    required: None,
                }),
                label: ResultLabel::Failed,
                basis: SettlementBasis::Unavailable,
                execution: Execution::ResourceIncomplete,
                truth: Truth::Unavailable,
            },
        }
    }
}

fn max_depth(key: &ProtocolAnalysisKey) -> u64 {
    match key {
        ProtocolAnalysisKey::Projection(key) => key.bounds.max_depth,
        ProtocolAnalysisKey::Realizability(key) => key.bounds.max_depth,
    }
}
