// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-192 (ADR-024 SV-1 to SV-5, SV-9, SV-10): the one settlement map from
//! an EN-4 result to an FSpec FR-331 terminal record.
//!
//! A completed run settles `measured` with its verdict, on the `measured`
//! axis and never `proved` or `refuted`; a stopped run settles `incomplete`
//! or `failed`; an unsupported run or a refusal settles `unsupported`,
//! `inconclusive` or `failed`; a `NotStatistical` refusal is a negotiation
//! outcome with no terminal record. No record carries an FR-242 truth or an
//! FR-243 basis: the record has neither.

use filament_exact::Stop;
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_foundation::exec::Exec;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

use crate::settling::{settled_record, SettledEvidence};
use crate::TerminalRecord;
use fsl_replay_base::limits::statistical_limits::StatisticalLimit;
use fsl_replay_base::model_check::bound::verdict::{Decision, UndecidedCause};
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::proof_result::certificate_refusals::ExactProbabilityGraphError;
use fsl_replay_base::proof_result::{
    InconclusiveCause, StatisticalRequestRefusal, TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::statistical::vocabulary::{
    OnEachRead, StatisticalOutcome, StatisticalRefusal, StatisticalStop, StatisticalUnsupported,
};
use fsl_semantics::model::observation::AdmissionFailure;

pub(crate) use fsl_replay_base::statistical::settle::vocabulary;
use vocabulary::UnsettledRefusal;
pub use vocabulary::{NotStatisticalRequest, SubjectLimits};
mod record;
pub use record::StatisticalRecord;

/// `runtime_invariant`/`established-invariant-broken`: the diagnostic of an
/// internal failure (ADR-013 O-16).
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");
const NOT_YET: CatalogCode = CatalogCode::new("unsupported_construct", "not-yet-implemented");

#[implements("FR-289-AC-3")]
fn statistical_record_of(value: TerminalValue) -> StatisticalRecord {
    StatisticalRecord {
        value,
        diagnostic: None,
    }
}

#[implements("FR-289-AC-3")]
fn statistical_record_failed(diagnostic: CatalogCode) -> StatisticalRecord {
    StatisticalRecord {
        value: TerminalValue::Failed,
        diagnostic: Some(diagnostic),
    }
}

/// `record` as the FR-331 terminal record of the item at `request_index`,
/// produced by `backend`, with its diagnostic.
#[implements("FR-289-AC-3")]
pub fn statistical_terminal_record(
    record: StatisticalRecord,
    request_index: RequestIndex,
    backend: BackendId,
) -> TerminalRecord {
    let terminal = settled_record(
        request_index,
        backend,
        record.value,
        SettledEvidence::default(),
    );
    let diagnostic = record.diagnostic.or(terminal.diagnostic());
    terminal.with_diagnostic(diagnostic)
}

/// FR-192: settle `outcome` as one terminal record. `subject` supplies the
/// configured bound an expansion stop naming a limit settles with.
#[implements("FR-262-AC-14", "FR-192-AC-7", "FSpec-FR-331-AC-87")]
pub fn settle_statistical(
    outcome: StatisticalOutcome,
    subject: SubjectLimits<'_>,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    Ok(match outcome {
        // FSpec FR-410 requires an `estimate` value of the verdict and of
        // every test row. A test that counted no sample, or a regenerative
        // run with no cycle of positive weight, has none (a test an
        // undefined sample rejected, and one whose first sample reached an
        // undecided successor, are the FR-409 rows without an estimate), so the run did not complete its method: it settles `incomplete`, naming
        // `max_samples` and the samples it counted, and no verdict is
        // written.
        StatisticalOutcome::Completed(verdict)
            if verdict.tests.iter().any(|test| {
                test.estimate.is_none()
                    && test.undefined.is_none()
                    && test.decision != Decision::Undecided(UndecidedCause::UndecidedSuccessor)
            }) =>
        {
            statistical_record_of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples),
                value: verdict.basis.samples,
                required: None,
            }))
        }
        StatisticalOutcome::Completed(verdict) => {
            statistical_record_of(TerminalValue::Measured(verdict))
        }
        StatisticalOutcome::Stopped { stop, .. } => match stop {
            StatisticalStop::Limit { limit, value } => {
                statistical_record_of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::Statistical(limit),
                    value,
                    required: None,
                }))
            }
            StatisticalStop::PreflightLimit {
                limit,
                value,
                required,
            } => statistical_record_of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::Statistical(limit),
                value,
                required: Some(required),
            })),
            StatisticalStop::FamilyIncomplete(cause) => statistical_record_of(
                TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause)),
            ),
            StatisticalStop::FamilyIncompleteShared(cause) => statistical_record_of(
                TerminalValue::Incomplete(IncompleteCause::SharedFamilySemanticIncomplete(cause)),
            ),
            StatisticalStop::Expansion(stop) => expansion_stop(stop, subject, exec)?,
            StatisticalStop::IdleTailUndecided(stop) => statistical_record_of(
                TerminalValue::Incomplete(IncompleteCause::IdleTailUndecided(stop)),
            ),
            StatisticalStop::AutomatonStates { value } => {
                statistical_record_of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxAutomatonStates,
                    value,
                    required: None,
                }))
            }
            StatisticalStop::Cancelled(source) => {
                statistical_record_of(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source,
                }))
            }
        },
        StatisticalOutcome::Unsupported { cause, .. } => {
            statistical_record_of(TerminalValue::Unsupported(match cause {
                StatisticalUnsupported::NotMarkov(cause) => UnavailabilityCause::NotMarkov(cause),
                StatisticalUnsupported::TotalAboveDrawRange { total } => {
                    UnavailabilityCause::TotalAboveDrawRange { total }
                }
                StatisticalUnsupported::NotStochastic { state, identity } => {
                    UnavailabilityCause::NotStochastic {
                        state: fsl_replay_base::proof_result::NotStochasticState::Model(state),
                        identity,
                    }
                }
                StatisticalUnsupported::NotStochasticIdleTail { state } => {
                    UnavailabilityCause::NotStochasticIdleTail { state }
                }
            }))
        }
    })
}

/// FR-192's expansion rows: a named limit settles `limit-reached` with its
/// configured bound; an unnamed stop settles `failed`, with
/// `runtime_invariant`/`established-invariant-broken` for an internal
/// failure and the stop's own cause otherwise.
fn expansion_stop(
    stop: ExpansionStop,
    subject: SubjectLimits<'_>,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    if stop.allocation_requested.is_some() || stop.kernel_stop().is_some() {
        return native_construction(stop, exec);
    }
    let reached = |limit, value| {
        statistical_record_of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }))
    };
    Ok(match stop.limit {
        // A value or storage limit with no kernel stop beside it names no
        // configured budget.
        Some(ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_)) => statistical_record_of(
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
        ),
        Some(ExpansionLimit::MaxCandidates) => reached(
            ModelCheckLimit::MaxCandidates,
            subject.expansion.max_candidates,
        ),
        None if stop.is_internal_failure() => statistical_record_failed(BROKEN),
        None => statistical_record_failed(stop.cause),
    })
}

/// Settle a portable stop while retaining its native payload on refusal.
fn kernel_stopped(exec: &Exec<'_>, stop: Stop) -> Result<StatisticalRecord, Stop> {
    let cause = match stop {
        Stop::Cancelled { cause } => IncompleteCause::Cancelled { source: cause },
        other => IncompleteCause::Stopped {
            stop: exec
                .stop_record(other)
                .map_err(|fsl_foundation::stop_record::NotAStop(stop)| stop)?,
        },
    };
    Ok(statistical_record_of(TerminalValue::Incomplete(cause)))
}

fn native_construction(
    stop: ExpansionStop,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    match stop.kernel_stop() {
        Some(kernel) => kernel_stopped(exec, kernel.clone())
            .map_err(|_| UnsettledRefusal::NativeConstruction(stop)),
        None => Err(UnsettledRefusal::NativeConstruction(stop)),
    }
}

fn admission_refused(
    failure: AdmissionFailure,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    match failure {
        AdmissionFailure::Stopped(stop) => kernel_stopped(exec, stop)
            .map_err(|stop| UnsettledRefusal::NativeConstruction(stop.into())),
        _ => Err(UnsettledRefusal::Admission),
    }
}

/// FR-192: settle `refusal`, a request EN-4 refused with no outcome.
///
/// # Errors
///
/// [`UnsettledRefusal`] for a `NotStatistical`, `RequiresBound`,
/// `Admission`, `Symmetry` or `Workers` refusal, which settles no terminal record.
#[implements("FR-192-AC-1", "FR-192-AC-7", "FR-875-AC-5")]
pub fn settle_statistical_refusal(
    refusal: StatisticalRefusal,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    let request = |refusal| {
        statistical_record_of(TerminalValue::Unsupported(
            UnavailabilityCause::StatisticalRequest(refusal),
        ))
    };
    Ok(match refusal {
        StatisticalRefusal::NativeConstruction(stop) => native_construction(stop, exec)?,
        StatisticalRefusal::NotStatistical { method, form } => {
            return Err(UnsettledRefusal::NotStatistical(NotStatisticalRequest {
                method,
                form,
            }))
        }
        StatisticalRefusal::RequiresBound(_) => return Err(UnsettledRefusal::RequiresBound),
        StatisticalRefusal::Admission(failure) => admission_refused(*failure, exec)?,
        StatisticalRefusal::Symmetry(_) => return Err(UnsettledRefusal::Symmetry),
        StatisticalRefusal::PredicateRefused(outcome) => predicate_refused(outcome, exec)?,
        StatisticalRefusal::PredicateShared(outcome) => predicate_shared(outcome, exec)?,
        StatisticalRefusal::GeneratorMismatch { .. } => {
            request(StatisticalRequestRefusal::GeneratorMismatch)
        }
        StatisticalRefusal::TooManyTests { .. } => request(StatisticalRequestRefusal::TooManyTests),
        StatisticalRefusal::TraceIndexRange { .. } => {
            request(StatisticalRequestRefusal::TraceIndexRange)
        }
        StatisticalRefusal::FractionForEvent => {
            request(StatisticalRequestRefusal::FractionForEvent)
        }
        StatisticalRefusal::OnEach(read) => settle_on_each(*read, exec)?,
        StatisticalRefusal::EveryScheduler => request(StatisticalRequestRefusal::EveryScheduler),
        StatisticalRefusal::ExactOnlyForm => request(StatisticalRequestRefusal::ExactOnlyForm),
        StatisticalRefusal::MissingConfidence => {
            request(StatisticalRequestRefusal::MissingConfidence)
        }
        StatisticalRefusal::Workers => return Err(UnsettledRefusal::Workers),
        StatisticalRefusal::ConfidenceBeyondPrecision => statistical_record_of(
            TerminalValue::Unsupported(UnavailabilityCause::ConfidenceBeyondPrecision),
        ),
        StatisticalRefusal::NoTest => statistical_record_of(TerminalValue::Inconclusive(
            InconclusiveCause::NoInitialState,
        )),
        StatisticalRefusal::NoInstance => {
            statistical_record_of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        StatisticalRefusal::Internal(fault) => statistical_record_failed(fault.catalog_code()),
    })
}

/// FR-875 "Profile boundary": the record of an `on each` claim requested with
/// statistical evidence.
#[implements("FR-875-AC-1", "FR-875-AC-5")]
fn settle_on_each(
    read: OnEachRead,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    use ExactProbabilityGraphError as Graph;
    use ProbabilityDocumentError as Document;
    let not_yet = || StatisticalRecord {
        diagnostic: Some(NOT_YET),
        ..statistical_record_of(TerminalValue::Unsupported(UnavailabilityCause::Disposition))
    };
    let cancelled = |source| {
        statistical_record_of(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source,
        }))
    };
    Ok(match read {
        OnEachRead::NoInitialState => statistical_record_of(TerminalValue::Inconclusive(
            InconclusiveCause::NoInitialState,
        )),
        OnEachRead::NoInstance => {
            statistical_record_of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        OnEachRead::Unimplemented => not_yet(),
        OnEachRead::Admission(failure) => admission_refused(*failure, exec)?,
        OnEachRead::Cancelled(cause)
        | OnEachRead::Document(
            Document::Cancelled(cause) | Document::Graph(Graph::Cancelled(cause)),
        ) => cancelled(cause),
        OnEachRead::Document(Document::Stopped(stop)) => {
            statistical_record_of(TerminalValue::Incomplete(IncompleteCause::Stopped { stop }))
        }
        OnEachRead::Document(Document::Kernel(stop)) => kernel_stopped(exec, *stop)
            .map_err(|stop| UnsettledRefusal::NativeConstruction(stop.into()))?,
        OnEachRead::Document(Document::Graph(Graph::NativeConstruction(stop))) => {
            native_construction(stop, exec)?
        }
        OnEachRead::Document(Document::Graph(Graph::RequiresBound)) => {
            return Err(UnsettledRefusal::RequiresBound)
        }
        OnEachRead::Document(Document::Graph(Graph::ExtentLimit)) => statistical_record_of(
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
        ),
        OnEachRead::Document(Document::Graph(Graph::NoInitialState)) => statistical_record_of(
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState),
        ),
        OnEachRead::Document(Document::Graph(Graph::NoInstance)) => {
            statistical_record_of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        OnEachRead::Document(
            Document::Graph(
                Graph::UnsupportedBinding | Graph::ExpansionRefused | Graph::ConflictingIdentity,
            )
            | Document::Unsupported,
        ) => not_yet(),
        OnEachRead::Document(_) => statistical_record_failed(BROKEN),
    })
}

/// Settle FR-192's `PredicateRefused` rows by EN-5's rules (FR-203).
/// Ordinary refusals keep their catalog diagnostics. Cancellation, bounded
/// execution stops and family incompletes settle incomplete with their
/// available causes. Allocation failures return the native outcome.
#[implements("FR-192-AC-7", "FR-090-AC-27")]
fn predicate_refused(
    outcome: ClauseOutcome,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    if let Some(record) = predicate_record(&outcome, exec) {
        return Ok(record);
    }
    match outcome {
        outcome @ (ClauseOutcome::Allocation { .. } | ClauseOutcome::KernelStopped(_)) => {
            Err(UnsettledRefusal::PredicateRefused(outcome))
        }
        ClauseOutcome::FamilyIncomplete(cause) => Ok(statistical_record_of(
            TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause)),
        )),
        _ => unreachable!("the borrowed classifier settled every other predicate outcome"),
    }
}

/// Settle through the same classification while retaining the authentic source.
#[implements("FR-192-AC-7", "FR-090-AC-27", "FSpec-FR-331-AC-87")]
fn predicate_shared(
    outcome: std::sync::Arc<ClauseOutcome>,
    exec: &Exec<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    if let Some(record) = predicate_record(outcome.as_ref(), exec) {
        return Ok(record);
    }
    if matches!(outcome.as_ref(), ClauseOutcome::FamilyIncomplete(_)) {
        let retained =
            fsl_replay_base::result::terminal_data::RetainedClauseSemanticIncomplete::new(outcome)
                .map_err(UnsettledRefusal::PredicateShared)?;
        return Ok(statistical_record_of(TerminalValue::Incomplete(
            IncompleteCause::RetainedFamilySemanticIncomplete(retained),
        )));
    }
    Err(UnsettledRefusal::PredicateShared(outcome))
}

/// Classification needs no payload copy; the two native cases retain custody above.
#[implements("FR-192-AC-7")]
fn predicate_record(outcome: &ClauseOutcome, exec: &Exec<'_>) -> Option<StatisticalRecord> {
    Some(match outcome {
        ClauseOutcome::Allocation { .. } | ClauseOutcome::FamilyIncomplete(_) => return None,
        ClauseOutcome::KernelRefused(refusal) => match (refusal.code(), refusal.cause()) {
            (Some(code), Some(cause)) => statistical_record_failed(CatalogCode::new(code, cause)),
            _ => statistical_record_failed(BROKEN),
        },
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => {
            statistical_record_failed(*code)
        }
        ClauseOutcome::KernelStopped(stop) => return kernel_stopped(exec, stop.clone()).ok(),
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::NotBoolean => statistical_record_failed(BROKEN),
    })
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::catalog::Category;
    use ix_trace_rs::trace;

    use super::*;

    #[test]
    #[trace("FR-192-AC-1", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_proof_remains_nonmeasurement() {
        use fsl_replay_base::proof_result::{Certification, ProofBasis};
        let value = TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 3 },
            certification: Certification::Certified,
        }
        .cap_certification_from_bytes();
        let record = statistical_record_of(value);
        assert_eq!(record.measured(), None);
        assert_eq!(record.category(), Category::Success);
        assert_eq!(
            record.value.certification(),
            Some(Certification::Uncertified)
        );
    }
}
