// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's product-build refusal settlement (FR-203).

use filament_exact::Stop;
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::ExpansionLimit;
use ix_trace_rs::implements;
use std::sync::Arc;

use crate::TerminalRecord;
use fsl_eval::simulation::model::RegionCause;
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::exact_probabilistic::ExactProbBuildIssue;
use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue, UnavailabilityCause};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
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
/// Returns the original native stop when it has no portable stop record.
// Keep the original issue intact so allocation locations and native outcomes
// survive this settlement boundary without cloning or reshaping them.
#[allow(clippy::result_large_err)]
#[implements("FSpec-FR-331-AC-74", "FR-203-AC-2")]
pub fn settle_exact_prob_build_issue(
    issue: ExactProbBuildIssue,
    subject: SubjectLimits<'_>,
    exec: &Exec<'_>,
) -> Result<ExactProbBuildRecord, ExactProbBuildIssue> {
    let incomplete = |limit: ModelCheckLimit, value: u64| ExactProbBuildRecord {
        value: TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(limit.stop_record(value, None)),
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
        issue @ ExactProbBuildIssue::Expansion(
            fsl_eval::simulation::ExpansionFailure::Allocation { .. },
        ) => return Err(issue),
        ExactProbBuildIssue::Limit { limit, value } => incomplete(limit, value),
        ExactProbBuildIssue::ResourceExhausted => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::Cancelled(source) => ExactProbBuildRecord {
            value: TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(crate::settling::cancellation_stop(source)),
            }),
            diagnostic: None,
            region: None,
            backend_transition: None,
        },
        ExactProbBuildIssue::PrecisionBudget { lower, upper } => {
            let spell = |value| {
                fsl_replay_base::result::terminal_data::ExactRational::new(
                    value,
                    exec.bounds(),
                    exec.storage().budget(),
                )
            };
            match spell(lower).and_then(|lower| Ok((lower, spell(upper)?))) {
                Ok((lower, upper)) => ExactProbBuildRecord {
                    value: TerminalValue::Incomplete(IncompleteCause::PrecisionBudget {
                        lower: Box::new(lower),
                        upper: Box::new(upper),
                    }),
                    diagnostic: None,
                    region: None,
                    backend_transition: None,
                },
                Err(stop) => kernel_stopped(exec, stop)
                    .map_err(|stop| ExactProbBuildIssue::Expansion(stop.into()))?,
            }
        }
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
        ExactProbBuildIssue::Expansion(stop) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record)
                if record.setting == Some(ModelCheckLimit::MaxCandidates.setting()) =>
            {
                incomplete(
                    ModelCheckLimit::MaxCandidates,
                    subject.expansion.max_candidates,
                )
            }
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => ExactProbBuildRecord {
                value: TerminalValue::Incomplete(IncompleteCause::Stopped {
                    stop: exec.adopt_record(record),
                }),
                diagnostic: None,
                region: None,
                backend_transition: None,
            },
            fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                return Err(ExactProbBuildIssue::Expansion(stop));
            }
            fsl_eval::simulation::ExpansionFailure::Fault(code) => failed(code),
        },
        ExactProbBuildIssue::Predicate(outcome) => {
            predicate(outcome, failed, exec).map_err(ExactProbBuildIssue::Predicate)?
        }
        ExactProbBuildIssue::PredicateShared(outcome) => predicate_shared(outcome, failed, exec)?,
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

/// Settle a route stop or return the original kernel payload.
fn kernel_stopped(exec: &Exec<'_>, stop: Stop) -> Result<ExactProbBuildRecord, Stop> {
    let cause = match stop {
        Stop::Cancelled { cause } => IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(cause)),
        },
        stop => IncompleteCause::Stopped {
            stop: exec
                .stop_record(stop)
                .map_err(|fsl_foundation::stop_record::NotAStop(stop)| stop)?,
        },
    };
    Ok(ExactProbBuildRecord {
        value: TerminalValue::Incomplete(cause),
        diagnostic: None,
        region: None,
        backend_transition: None,
    })
}

fn stopped_record(
    exec: &Exec<'_>,
    stop: fsl_foundation::stop_record::StopRecord,
) -> ExactProbBuildRecord {
    ExactProbBuildRecord {
        value: TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: exec.adopt_record(stop),
        }),
        diagnostic: None,
        region: None,
        backend_transition: None,
    }
}

#[implements("FR-203-AC-2", "FR-090-AC-27")]
#[allow(clippy::result_large_err)]
fn predicate_shared(
    outcome: Arc<ClauseOutcome>,
    failed: impl Fn(CatalogCode) -> ExactProbBuildRecord,
    exec: &Exec<'_>,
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
        ClauseOutcome::KernelStopped(stop) => stopped_record(exec, stop.clone()),
        ClauseOutcome::FamilyIncomplete(_) => {
            let cause =
                fsl_replay_base::result::terminal_data::RetainedClauseSemanticIncomplete::new(
                    outcome,
                )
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
    failed: impl Fn(CatalogCode) -> ExactProbBuildRecord,
    exec: &Exec<'_>,
) -> Result<ExactProbBuildRecord, ClauseOutcome> {
    Ok(match outcome {
        outcome @ ClauseOutcome::Allocation { .. } => return Err(outcome),
        ClauseOutcome::KernelRefused(refusal) => match (refusal.code(), refusal.cause()) {
            (Some(code), Some(cause)) => failed(CatalogCode::new(code, cause)),
            _ => failed(BROKEN),
        },
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => failed(code),
        ClauseOutcome::KernelStopped(stop) => stopped_record(exec, stop),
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

#[cfg(test)]
mod tests {
    use super::kernel_stopped;
    use filament_exact::{CancelCause, PhysicalStop, Stop};
    use fsl_replay_base::proof_result::TerminalValue;
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use fsl_replay_base::test_support::FixtureContext;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-203-AC-28")]
    fn kernel_stop_preserves_native_allocation_and_portable_cancellation() {
        let fixture = FixtureContext::new();
        let exec = fixture.exec();
        let allocation = Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: 64,
        });
        assert_eq!(
            kernel_stopped(&exec, allocation.clone())
                .expect_err("allocation remains a native stop"),
            allocation,
        );

        let record = kernel_stopped(
            &exec,
            Stop::Cancelled {
                cause: CancelCause::Requested,
            },
        )
        .expect("cancellation settles incomplete");
        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled,
        ));
        assert!(record.diagnostic().is_none());
    }
}
