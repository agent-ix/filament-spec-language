// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's product-build refusal settlement (FR-203).

use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::ExpansionLimit;
use ix_trace_rs::implements;
use std::sync::Arc;

use fsl_replay_base::exact_probabilistic::ExactProbBuildIssue;
use fsl_replay_base::proof_result::TerminalRecord;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_eval::simulation::model::RegionCause;
use fsl_replay_base::model_check::limits::meter_bound;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue, UnavailabilityCause};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::statistical::settle::vocabulary::SubjectLimits;

/// One exact-product build issue retained for replay-side settlement.
#[derive(Debug)]
pub struct ExactProbBuildRecord {
    value: fsl_replay_base::proof_result::TerminalValue,
    diagnostic: Option<CatalogCode>,
    region: Option<RegionCause>,
    backend_transition: Option<fsl_replay_base::reference_codec::ReferenceOutput>,
}

impl ExactProbBuildRecord {
    /// Retain the backend spelling prepared before the original runtime ended.
    #[must_use]
    pub fn with_backend_transition(
        mut self,
        transition: fsl_replay_base::reference_codec::ReferenceOutput,
    ) -> Self {
        self.backend_transition = Some(transition);
        self
    }

    /// Why the claim leaves digital clocks, when the run stopped because the
    /// region process it needs is not built.
    pub fn region_cause(&self) -> Option<RegionCause> {
        self.region
    }

    /// The FR-331 result kind this stop settles.
    #[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
    pub fn value(&self) -> &fsl_replay_base::proof_result::TerminalValue {
        &self.value
    }

    /// Its one diagnostic, when this is a failed result.
    pub fn diagnostic(&self) -> Option<CatalogCode> {
        self.diagnostic
    }

    /// Build this non-refuted EN-5 result's terminal record.
    #[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
    pub fn into_terminal(self, request_index: RequestIndex, backend: BackendId) -> TerminalRecord {
        let record = match (self.value, self.diagnostic) {
            (TerminalValue::Incomplete(cause), None) => {
                TerminalRecord::incomplete(request_index, backend, cause)
            }
            (TerminalValue::Inconclusive(cause), None) => {
                TerminalRecord::inconclusive(request_index, backend, cause)
            }
            (TerminalValue::Unsupported(cause), None) => {
                TerminalRecord::unsupported(request_index, backend, cause)
            }
            (TerminalValue::Failed, Some(diagnostic)) => {
                TerminalRecord::failed_with(request_index, backend, diagnostic)
            }
            _ => unreachable!("an exact build issue has a non-refuted terminal value"),
        };
        match self.backend_transition {
            Some(transition) => record.with_backend_transition(transition),
            None => record,
        }
    }
}

/// FR-203's exhaustive map for FR-196's build stops and predicate refusals.
/// # Errors
///
/// Returns the original physical native construction failure before publishing
/// a terminal record; a configured limit keeps its existing settlement rule.
// Keep the original issue intact so allocation locations and native outcomes
// survive this settlement boundary without cloning or reshaping them.
#[allow(clippy::result_large_err)]
#[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
pub fn settle_exact_prob_build_issue(
    issue: ExactProbBuildIssue,
    subject: SubjectLimits<'_>,
) -> Result<ExactProbBuildRecord, ExactProbBuildIssue> {
    let incomplete = |limit, value| ExactProbBuildRecord {
        value: TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }),
        diagnostic: None,
        region: None,
        backend_transition: None,
    };
    let failed = |diagnostic| ExactProbBuildRecord {
        value: TerminalValue::Failed,
        diagnostic: Some(diagnostic),
        region: None,
        backend_transition: None,
    };
    Ok(match issue {
        issue @ ExactProbBuildIssue::Expansion(fsl_eval::simulation::ExpansionStop {
            allocation_requested: Some(_),
            ..
        }) => return Err(issue),
        ExactProbBuildIssue::Limit { limit, value } => incomplete(limit, value),
        ExactProbBuildIssue::ResourceExhausted => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::Cancelled(source) => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::Cancelled { source }),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::PrecisionBudget { lower, upper } => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
                lower: Box::new(fsl_replay_base::result::terminal_data::ExactRational::new(lower)),
                upper: Box::new(fsl_replay_base::result::terminal_data::ExactRational::new(upper)),
            }),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::NotMarkov(cause) => ExactProbBuildRecord {
            value: TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(cause)),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::UndecidedSuccessor => ExactProbBuildRecord {
            value: TerminalValue::Inconclusive(InconclusiveCause::UndecidedSuccessor),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::Expansion(stop) => match stop.limit {
            Some(ExpansionLimit::EvaluationMeter(counter)) => incomplete(
                ModelCheckLimit::EvaluationMeter { counter },
                meter_bound(subject.meter, counter),
            ),
            Some(ExpansionLimit::MaxCandidates) => incomplete(
                ModelCheckLimit::MaxCandidates,
                subject.expansion.max_candidates,
            ),
            None if stop.is_internal_failure() => failed(BROKEN),
            None => failed(stop.cause),
        },
        ExactProbBuildIssue::Predicate(outcome) => {
            predicate(outcome, incomplete, failed).map_err(ExactProbBuildIssue::Predicate)?
        }
        ExactProbBuildIssue::PredicateShared(outcome) => {
            predicate_shared(outcome, incomplete, failed)?
        }
        ExactProbBuildIssue::BrokenInvariant => failed(BROKEN),
        ExactProbBuildIssue::Failed(diagnostic) => failed(diagnostic),
        // The missing required region MDP is incomplete, not a digital value
        // or an unsupported route.
        ExactProbBuildIssue::RegionNotBuilt(cause) => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::RouteUnavailableRegionMdp),
            diagnostic: None,
            region: Some(cause),
            backend_transition: None,
        },
        ExactProbBuildIssue::Unsupported(cause) => ExactProbBuildRecord {
            value: TerminalValue::Unsupported(cause),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
    })
}

const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");

#[implements("FR-203-AC-2", "FR-090-AC-27")]
#[allow(clippy::result_large_err)]
fn predicate_shared(
    outcome: Arc<ClauseOutcome>,
    incomplete: impl Fn(ModelCheckLimit, u64) -> ExactProbBuildRecord,
    failed: impl Fn(CatalogCode) -> ExactProbBuildRecord,
) -> Result<ExactProbBuildRecord, ExactProbBuildIssue> {
    Ok(match outcome.as_ref() {
        ClauseOutcome::Allocation { .. } => {
            return Err(ExactProbBuildIssue::PredicateShared(outcome))
        }
        ClauseOutcome::KernelRefused(refusal) => match (refusal.code(), refusal.cause()) {
            (Some(code), Some(cause)) => failed(CatalogCode::new(code, cause)),
            _ => failed(BROKEN),
        },
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => failed(*code),
        ClauseOutcome::Incomplete(value) => incomplete(
            ModelCheckLimit::EvaluationMeter {
                counter: value.limit_kind,
            },
            value.limit,
        ),
        ClauseOutcome::FamilyIncomplete(_) => {
            let cause = fsl_replay_base::result::terminal_data::RetainedClauseSemanticIncomplete::new(outcome)
                .map_err(ExactProbBuildIssue::PredicateShared)?;
            ExactProbBuildRecord {
                value: TerminalValue::Incomplete(
                    IncompleteCause::RetainedFamilySemanticIncomplete(cause),
                ),
                diagnostic: None,
                region: None,
                backend_transition: None,
            }
        }
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::NotBoolean => failed(BROKEN),
    })
}

#[implements("FR-203-AC-2", "FR-090-AC-27")]
#[allow(clippy::result_large_err)]
fn predicate(
    outcome: ClauseOutcome,
    incomplete: impl Fn(ModelCheckLimit, u64) -> ExactProbBuildRecord,
    failed: impl Fn(CatalogCode) -> ExactProbBuildRecord,
) -> Result<ExactProbBuildRecord, ClauseOutcome> {
    Ok(match outcome {
        outcome @ ClauseOutcome::Allocation { .. } => return Err(outcome),
        ClauseOutcome::KernelRefused(refusal) => match (refusal.code(), refusal.cause()) {
            (Some(code), Some(cause)) => failed(CatalogCode::new(code, cause)),
            _ => failed(BROKEN),
        },
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => failed(code),
        ClauseOutcome::Incomplete(value) => incomplete(
            ModelCheckLimit::EvaluationMeter {
                counter: value.limit_kind,
            },
            value.limit,
        ),
        ClauseOutcome::FamilyIncomplete(cause) => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause)),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::NotBoolean => failed(BROKEN),
    })
}
