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

use filament_exact::ScalarLimits;
use filament_semantic_value::catalog::{CatalogCode, Category};
use fsl_eval::simulation::model::{ClauseOutcome, ExpansionLimits};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop};
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

use super::{
    ClaimForm, Decision, OnEachRead, StatisticalLimit, StatisticalMethod, StatisticalOutcome,
    StatisticalRefusal, StatisticalStop, StatisticalUnsupported, UndecidedCause,
};
use crate::model_check::limits::{meter_bound, ModelCheckLimit};
use crate::proof_result::{
    IncompleteCause, InconclusiveCause, StatisticalRequestRefusal, TerminalRecord, TerminalValue,
    UnavailabilityCause,
};
use crate::{ExactProbabilityGraphError, ProbabilityDocumentError};

/// `runtime_invariant`/`established-invariant-broken`: the diagnostic of an
/// internal failure (ADR-013 O-16).
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");
const NOT_YET: CatalogCode = CatalogCode::new("unsupported_construct", "not-yet-implemented");

/// The FR-120 limits of a statistical request's subject: the configured
/// bound a `Stopped` by an expansion that names a limit takes as its value,
/// since the stop carries only its cause and limit.
#[derive(Clone, Copy, Debug)]
pub struct SubjectLimits<'a> {
    /// The per-expansion candidate bound.
    pub expansion: ExpansionLimits,
    /// The evaluation meter budget.
    pub meter: &'a ScalarLimits,
}

/// One EN-4 item's terminal record (FR-192).
#[derive(Debug)]
pub struct StatisticalRecord {
    /// The terminal value.
    pub value: TerminalValue,
    /// The one diagnostic a `failed` record carries: an internal failure's
    /// `runtime_invariant`/`established-invariant-broken`, or the stop's own
    /// cause for an expansion stop that names no limit.
    pub diagnostic: Option<CatalogCode>,
}

impl StatisticalRecord {
    fn of(value: TerminalValue) -> Self {
        Self {
            value,
            diagnostic: None,
        }
    }

    fn failed(diagnostic: CatalogCode) -> Self {
        Self {
            value: TerminalValue::Failed,
            diagnostic: Some(diagnostic),
        }
    }

    /// The record's FSpec FR-409 `measured` decision; `None` for every
    /// record that is not `measured`.
    #[implements("FR-192-AC-1")]
    pub fn measured(&self) -> Option<Decision> {
        match self.value.native_value() {
            TerminalValue::Shared(_) => unreachable!("native_value resolves shared storage"),
            TerminalValue::Measured(verdict) => Some(verdict.decision),
            TerminalValue::Proved { .. }
            | TerminalValue::ProofView(_)
            | TerminalValue::Tested
            | TerminalValue::Refuted
            | TerminalValue::Declined { .. }
            | TerminalValue::Unsupported(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_)
            | TerminalValue::Inconclusive(_)
            | TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => None,
        }
    }

    /// The record's ADR-013 O-16 category.
    pub fn category(&self) -> Category {
        self.value.category()
    }

    /// This record as the FR-331 terminal record of the item at
    /// `request_index`, produced by `backend`, with its diagnostic.
    pub fn into_terminal(self, request_index: RequestIndex, backend: BackendId) -> TerminalRecord {
        let record = TerminalRecord::with_backend(request_index, backend, self.value);
        let diagnostic = self.diagnostic.or(record.diagnostic());
        record.with_diagnostic(diagnostic)
    }
}

/// FR-192's `NotStatistical` row: the method does not decide the claim's
/// form, so the request is a negotiation `invalid-request` with no terminal
/// record (FSpec FR-408 Admission, FR-331).
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{method:?} does not decide a {form:?} claim")]
pub struct NotStatisticalRequest {
    /// The requested method.
    pub method: StatisticalMethod,
    /// The claim's form.
    pub form: ClaimForm,
}

impl NotStatisticalRequest {
    /// The negotiation diagnostic, `invalid_capability`/`not-statistical`.
    pub const fn diagnostic(&self) -> CatalogCode {
        CatalogCode::new("invalid_capability", "not-statistical")
    }
}

/// A refusal FR-192 settles with no terminal record.
#[derive(Debug, thiserror::Error)]
pub enum UnsettledRefusal {
    /// The original native resource failure has no statistical verdict row.
    #[error("native model construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// An original owned predicate stop has no statistical verdict row.
    #[error("predicate construction stopped: {0:?}")]
    PredicateRefused(ClauseOutcome),
    /// An original shared predicate stop has no statistical verdict row.
    #[error("shared predicate construction stopped: {0:?}")]
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// FR-191's `Workers` refusal: invalid request input reported by EN-4's
    /// caller, not a terminal statistical outcome.
    #[error("statistical.workers must be greater than zero")]
    Workers,
    /// FR-192's `NotStatistical` row: a negotiation outcome.
    #[error(transparent)]
    NotStatistical(NotStatisticalRequest),
    /// The subject requires a bound (FR-101): a disposition, not an outcome
    /// (ADR-016 EX-8).
    #[error("the subject requires a bound")]
    RequiresBound,
    /// The subject did not admit (FR-120): FR-192's map has no row for it,
    /// so the refusal is the caller's to report as FR-106's admission
    /// failure.
    #[error("the subject did not admit")]
    Admission,
    /// A symmetry declaration of the request is malformed (FR-151): the
    /// request is invalid, so the refusal is the caller's to report.
    #[error("a symmetry declaration is malformed")]
    Symmetry,
}

impl UnsettledRefusal {
    /// Borrow the original physical request and available evaluation location.
    /// Non-allocation refusals have no allocation metadata.
    #[implements("FR-192-AC-7", "FSpec-FR-331-AC-74")]
    pub fn allocation(
        &self,
    ) -> Option<(
        usize,
        Option<&filament_semantic_value::location::ExpressionLocation>,
    )> {
        let outcome = match self {
            Self::NativeConstruction(stop) => {
                return stop.allocation_requested.map(|requested| (requested, None));
            }
            Self::PredicateRefused(outcome) => outcome,
            Self::PredicateShared(outcome) => outcome.as_ref(),
            Self::Workers
            | Self::NotStatistical(_)
            | Self::RequiresBound
            | Self::Admission
            | Self::Symmetry => return None,
        };
        match outcome {
            ClauseOutcome::Allocation {
                requested,
                location,
            } => Some((*requested, location.as_ref())),
            _ => None,
        }
    }
}

/// FR-192: settle `outcome` as one terminal record. `subject` supplies the
/// configured bound an expansion stop naming a limit settles with.
#[implements("FR-262-AC-14", "FR-192-AC-7", "FSpec-FR-331-AC-87")]
pub fn settle_statistical(
    outcome: StatisticalOutcome,
    subject: SubjectLimits<'_>,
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
            StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples),
                value: verdict.basis.samples,
                required: None,
            }))
        }
        StatisticalOutcome::Completed(verdict) => {
            StatisticalRecord::of(TerminalValue::Measured(verdict))
        }
        StatisticalOutcome::Stopped { stop, .. } => match stop {
            StatisticalStop::Limit { limit, value } => {
                StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::Statistical(limit),
                    value,
                    required: None,
                }))
            }
            StatisticalStop::PreflightLimit {
                limit,
                value,
                required,
            } => StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::Statistical(limit),
                value,
                required: Some(required),
            })),
            StatisticalStop::FamilyIncomplete(cause) => {
                StatisticalRecord::of(TerminalValue::Incomplete(
                    IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
                ))
            }
            StatisticalStop::FamilyIncompleteShared(cause) => StatisticalRecord::of(
                TerminalValue::Incomplete(IncompleteCause::SharedFamilySemanticIncomplete(cause)),
            ),
            StatisticalStop::Expansion(stop) => expansion_stop(&stop, subject)?,
            StatisticalStop::IdleTailUndecided(stop) => StatisticalRecord::of(
                TerminalValue::Incomplete(IncompleteCause::IdleTailUndecided(stop)),
            ),
            StatisticalStop::AutomatonStates { value } => {
                StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::MaxAutomatonStates,
                    value,
                    required: None,
                }))
            }
            StatisticalStop::Cancelled(source) => {
                StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                    source,
                }))
            }
        },
        StatisticalOutcome::Unsupported { cause, .. } => {
            StatisticalRecord::of(TerminalValue::Unsupported(match cause {
                StatisticalUnsupported::NotMarkov(cause) => UnavailabilityCause::NotMarkov(cause),
                StatisticalUnsupported::TotalAboveDrawRange { total } => {
                    UnavailabilityCause::TotalAboveDrawRange { total }
                }
                StatisticalUnsupported::NotStochastic { state, identity } => {
                    UnavailabilityCause::NotStochastic {
                        state: crate::proof_result::NotStochasticState::Model(state),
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
    stop: &ExpansionStop,
    subject: SubjectLimits<'_>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    if stop.allocation_requested.is_some() {
        return Err(UnsettledRefusal::NativeConstruction(*stop));
    }
    let reached = |limit, value| {
        StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }))
    };
    Ok(match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(counter)) => reached(
            ModelCheckLimit::EvaluationMeter { counter },
            meter_bound(subject.meter, counter),
        ),
        Some(ExpansionLimit::MaxCandidates) => reached(
            ModelCheckLimit::MaxCandidates,
            subject.expansion.max_candidates,
        ),
        None if stop.is_internal_failure() => StatisticalRecord::failed(BROKEN),
        None => StatisticalRecord::failed(stop.cause),
    })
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
) -> Result<StatisticalRecord, UnsettledRefusal> {
    let request = |refusal| {
        StatisticalRecord::of(TerminalValue::Unsupported(
            UnavailabilityCause::StatisticalRequest(refusal),
        ))
    };
    Ok(match refusal {
        StatisticalRefusal::NativeConstruction(stop) => {
            return Err(UnsettledRefusal::NativeConstruction(stop))
        }
        StatisticalRefusal::NotStatistical { method, form } => {
            return Err(UnsettledRefusal::NotStatistical(NotStatisticalRequest {
                method,
                form,
            }))
        }
        StatisticalRefusal::RequiresBound(_) => return Err(UnsettledRefusal::RequiresBound),
        StatisticalRefusal::Admission(_) => return Err(UnsettledRefusal::Admission),
        StatisticalRefusal::Symmetry(_) => return Err(UnsettledRefusal::Symmetry),
        StatisticalRefusal::PredicateRefused(outcome) => predicate_refused(outcome)?,
        StatisticalRefusal::PredicateShared(outcome) => predicate_shared(outcome)?,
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
        StatisticalRefusal::OnEach(read) => settle_on_each(*read)?,
        StatisticalRefusal::EveryScheduler => request(StatisticalRequestRefusal::EveryScheduler),
        StatisticalRefusal::ExactOnlyForm => request(StatisticalRequestRefusal::ExactOnlyForm),
        StatisticalRefusal::MissingConfidence => {
            request(StatisticalRequestRefusal::MissingConfidence)
        }
        StatisticalRefusal::Workers => return Err(UnsettledRefusal::Workers),
        StatisticalRefusal::ConfidenceBeyondPrecision => StatisticalRecord::of(
            TerminalValue::Unsupported(UnavailabilityCause::ConfidenceBeyondPrecision),
        ),
        StatisticalRefusal::NoTest => StatisticalRecord::of(TerminalValue::Inconclusive(
            InconclusiveCause::NoInitialState,
        )),
        StatisticalRefusal::NoInstance => {
            StatisticalRecord::of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        StatisticalRefusal::Internal(fault) => StatisticalRecord::failed(fault.catalog_code()),
    })
}

/// FR-875 "Profile boundary": the record of an `on each` claim requested with
/// statistical evidence.
#[implements("FR-875-AC-1", "FR-875-AC-5")]
fn settle_on_each(read: OnEachRead) -> Result<StatisticalRecord, UnsettledRefusal> {
    use ExactProbabilityGraphError as Graph;
    use ProbabilityDocumentError as Document;
    let not_yet = || StatisticalRecord {
        diagnostic: Some(NOT_YET),
        ..StatisticalRecord::of(TerminalValue::Unsupported(UnavailabilityCause::Disposition))
    };
    let cancelled = |source| {
        StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source,
        }))
    };
    Ok(match read {
        OnEachRead::NoInitialState => StatisticalRecord::of(TerminalValue::Inconclusive(
            InconclusiveCause::NoInitialState,
        )),
        OnEachRead::NoInstance => {
            StatisticalRecord::of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        OnEachRead::Unimplemented => not_yet(),
        OnEachRead::Admission(_) => return Err(UnsettledRefusal::Admission),
        OnEachRead::Cancelled(cause)
        | OnEachRead::Document(
            Document::Cancelled(cause) | Document::Graph(Graph::Cancelled(cause)),
        ) => cancelled(cause),
        OnEachRead::Document(Document::Graph(Graph::NativeConstruction(stop))) => {
            return Err(UnsettledRefusal::NativeConstruction(stop))
        }
        OnEachRead::Document(Document::Graph(Graph::RequiresBound)) => {
            return Err(UnsettledRefusal::RequiresBound)
        }
        OnEachRead::Document(Document::Graph(Graph::ExtentLimit)) => StatisticalRecord::of(
            TerminalValue::Incomplete(IncompleteCause::ResourceExhausted),
        ),
        OnEachRead::Document(Document::Graph(Graph::NoInitialState)) => StatisticalRecord::of(
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState),
        ),
        OnEachRead::Document(Document::Graph(Graph::NoInstance)) => {
            StatisticalRecord::of(TerminalValue::Inconclusive(InconclusiveCause::NoInstance))
        }
        OnEachRead::Document(
            Document::Graph(
                Graph::UnsupportedBinding | Graph::ExpansionRefused | Graph::ConflictingIdentity,
            )
            | Document::Unsupported,
        ) => not_yet(),
        OnEachRead::Document(_) => StatisticalRecord::failed(BROKEN),
    })
}

/// FR-192's `PredicateRefused` rows, settled as EN-5 settles it (FR-203): a
/// kernel refusal other than `CheckedInvariant`, or a family refusal, is
/// `failed` with the refusal's own code and cause; an exhausted accounting
/// counter is `incomplete` naming the counter and its configured bound
/// (FR-255 Behavior 9); every other outcome is a broken invariant.
#[implements("FR-192-AC-7", "FR-090-AC-27")]
fn predicate_refused(outcome: ClauseOutcome) -> Result<StatisticalRecord, UnsettledRefusal> {
    if let Some(record) = predicate_record(&outcome) {
        return Ok(record);
    }
    match outcome {
        outcome @ ClauseOutcome::Allocation { .. } => {
            Err(UnsettledRefusal::PredicateRefused(outcome))
        }
        ClauseOutcome::FamilyIncomplete(cause) => Ok(StatisticalRecord::of(
            TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(cause)),
        )),
        _ => unreachable!("the borrowed classifier settled every other predicate outcome"),
    }
}

/// Settle through the same classification while retaining the authentic source.
#[implements("FR-192-AC-7", "FR-090-AC-27", "FSpec-FR-331-AC-87")]
fn predicate_shared(
    outcome: std::sync::Arc<ClauseOutcome>,
) -> Result<StatisticalRecord, UnsettledRefusal> {
    if let Some(record) = predicate_record(outcome.as_ref()) {
        return Ok(record);
    }
    if matches!(outcome.as_ref(), ClauseOutcome::FamilyIncomplete(_)) {
        let retained = crate::proof_result::RetainedClauseSemanticIncomplete::new(outcome)
            .map_err(UnsettledRefusal::PredicateShared)?;
        return Ok(StatisticalRecord::of(TerminalValue::Incomplete(
            IncompleteCause::RetainedFamilySemanticIncomplete(retained),
        )));
    }
    Err(UnsettledRefusal::PredicateShared(outcome))
}

/// Classification needs no payload copy; the two native cases retain custody above.
#[implements("FR-192-AC-7")]
fn predicate_record(outcome: &ClauseOutcome) -> Option<StatisticalRecord> {
    Some(match outcome {
        ClauseOutcome::Allocation { .. } | ClauseOutcome::FamilyIncomplete(_) => return None,
        ClauseOutcome::KernelRefused(refusal) => match (refusal.code(), refusal.cause()) {
            (Some(code), Some(cause)) => StatisticalRecord::failed(CatalogCode::new(code, cause)),
            _ => StatisticalRecord::failed(BROKEN),
        },
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => {
            StatisticalRecord::failed(*code)
        }
        ClauseOutcome::Incomplete(incomplete) => {
            StatisticalRecord::of(TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::EvaluationMeter {
                    counter: incomplete.limit_kind,
                },
                value: incomplete.limit,
                required: None,
            }))
        }
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::NotBoolean => StatisticalRecord::failed(BROKEN),
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{CancelCause, Integer, Rational};
    use filament_semantic_value::catalog::InternalFault;
    use filament_semantic_value::model_transition::ModelTransition;
    use filament_semantic_value::selection::DefinitionRef;
    use fsl_foundation::AccountingSetting;
    use ix_trace_rs::trace;

    use super::*;
    use crate::outcome::{Operation, OutcomeDocument, OutcomeItem};
    use crate::statistical::{
        Coverage, StatisticalBasis, StatisticalConfidence, StatisticalLimit, StatisticalProvenance,
        StatisticalVerdict, TestResult, UndecidedCause,
    };

    #[test]
    #[trace("FR-192-AC-1", "FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn byte_read_proof_remains_nonmeasurement() {
        use crate::proof_result::{Certification, ProofBasis};
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 10,
            output_bytes: 4096,
        });
        owner.admit_work(2).unwrap();
        let value = TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 3 },
            certification: Certification::Certified,
        }
        .cap_certification_from_bytes();
        let prefix = (owner.work_units(), owner.output_bytes());
        let record = StatisticalRecord::of(value);
        assert_eq!(record.measured(), None);
        assert_eq!(record.category(), Category::Success);
        assert_eq!(
            record.value.certification(),
            Some(Certification::Uncertified)
        );
        assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
    }

    fn ratio(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("ratio")
    }

    fn basis() -> StatisticalBasis {
        let hundredth = ratio(1, 100);
        StatisticalBasis {
            method: StatisticalMethod::Okamoto,
            delay_grid_bits: None,
            confidence: StatisticalConfidence::new(
                hundredth.clone(),
                hundredth.clone(),
                hundredth.clone(),
            )
            .expect("confidence"),
            samples: 23_026,
            draws: 23_026,
            tests: 1,
            alpha_per_test: hundredth.clone(),
            beta_per_test: hundredth,
            coverage: Coverage::FiniteSample,
        }
    }

    /// A `tick` with no argument and no post-state.
    fn not_markov() -> fsl_eval::simulation::model::NotMarkov {
        let transition = fsl_eval::simulation::model::ScheduledIdentity {
            operation: r#""tick""#.to_owned(),
            receiver: filament_exact::ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                filament_exact::ObjectId::new("n").expect("a key"),
            ),
            arguments: Vec::new(),
        };
        let drawn_transition = ModelTransition::new(
            transition.operation.clone(),
            Some(
                fsl_eval::simulation::model::reference_canonical_text(&transition.receiver)
                    .expect("a receiver"),
            ),
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("a transition");
        fsl_eval::simulation::model::NotMarkov {
            state: fsl_eval::simulation::StateKey::from_canonical_bytes(b"\"healthy\"".to_vec()),
            transition,
            drawn_transition,
            random: Vec::new(),
            post_states: 0,
            post_state_examples: Vec::new(),
        }
    }

    fn provenance() -> StatisticalProvenance {
        StatisticalProvenance {
            seed: 7,
            sampler: DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1")
                .expect("sampler"),
            timed_horizon: None,
            delay_grid_bits: None,
            max_sample_steps: None,
            tests: Vec::new(),
        }
    }

    fn completed(decision: Decision) -> StatisticalOutcome {
        StatisticalOutcome::Completed(Box::new(StatisticalVerdict {
            decision,
            bound: crate::statistical::VerdictBound {
                form: crate::statistical::ClaimForm::Probability,
                comparison: crate::statistical::BoundComparison::GreaterOrEqual,
                threshold: ratio(99, 100),
                level: None,
            },
            estimate: Some(ratio(97, 100)),
            interval: Some((ratio(96, 100), ratio(98, 100))),
            quantile: None,
            basis: basis(),
            provenance: provenance(),
            tests: Vec::new(),
            witnesses: Vec::new(),
            witnesses_found: 0,
        }))
    }

    #[trace("FR-192-AC-1", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_measured_value_keeps_its_decision_and_terminal_storage() {
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
        use std::sync::Arc;
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 64,
            output_bytes: 65_536,
        });
        owner.admit_work(3).unwrap();
        let native = settle(completed(Decision::Rejected));
        let (original, value) = native.value.try_split_for_retention(&mut owner).unwrap();
        let TerminalValue::Shared(original) = original else {
            panic!("the fixture must exercise admitted shared measured storage");
        };
        let prefix = (owner.work_units(), owner.output_bytes());
        let record = StatisticalRecord {
            value,
            diagnostic: native.diagnostic,
        };
        assert_eq!(record.measured(), Some(Decision::Rejected));
        assert_eq!(record.category(), Category::Violation);
        let terminal = record.into_terminal(RequestIndex::new(0), BackendId::new("en-4"));
        assert!(std::ptr::eq(terminal.value(), original.native_value()));
        let TerminalValue::Shared(actual) = terminal.into_value() else {
            panic!("terminal conversion must keep the original retained source");
        };
        assert!(Arc::ptr_eq(&actual, &original));
        assert_eq!((owner.work_units(), owner.output_bytes()), prefix);
    }

    fn stopped(stop: StatisticalStop) -> StatisticalOutcome {
        StatisticalOutcome::Stopped {
            stop,
            partial: Box::new(basis()),
            provenance: provenance(),
        }
    }

    fn meter() -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 7,
            work_units: 4_096,
            result_units: 64,
            projection_bytes: 64,
        }
    }

    fn settle(outcome: StatisticalOutcome) -> StatisticalRecord {
        settle_statistical(
            outcome,
            SubjectLimits {
                expansion: ExpansionLimits { max_candidates: 2 },
                meter: &meter(),
            },
        )
        .expect("the fixture native construction succeeds")
    }

    /// `record`'s outcome item, as the wire writes it.
    fn wire(record: StatisticalRecord) -> serde_json::Value {
        let mut terminal = record.into_terminal(RequestIndex::new(0), BackendId::new("en-4"));
        serde_json::to_value(OutcomeItem::from_terminal(&mut terminal)).expect("an item")
    }

    fn assert_limit(actual: &TerminalValue, limit: ModelCheckLimit, value: u64) {
        let TerminalValue::Incomplete(IncompleteCause::LimitReached {
            limit: actual_limit,
            value: actual_value,
            required,
        }) = actual.native_value()
        else {
            panic!("expected a limit-reached terminal, got {actual:?}");
        };
        assert_eq!(*actual_limit, limit);
        assert_eq!(*actual_value, value);
        assert_eq!(*required, None);
    }

    /// EN-4 preserves terminal validation's diagnostic when its raw payload
    /// claims one successor or omits the required actual post-state evidence.
    #[trace("TC-622", "FR-187-AC-3", "TC-1166", "FR-192-AC-1")]
    #[test]
    fn malformed_not_markov_keeps_the_terminal_invariant_diagnostic() {
        for count in [1, 2, 4] {
            let mut cause = not_markov();
            cause.post_states = count;
            let record = settle(StatisticalOutcome::Unsupported {
                cause: StatisticalUnsupported::NotMarkov(Box::new(cause)),
                provenance: provenance(),
            });
            let wire = wire(record);
            assert_eq!(wire["result"], "failed", "{wire}");
            assert_eq!(wire["cause"]["kind"], "established-invariant-broken");
            assert!(wire["cause"].get("post_state_count").is_none(), "{wire}");
        }
    }

    /// FR-192's map from `StatisticalOutcome`: a completed run settles
    /// `measured` with its decision, accepted as success, rejected as a
    /// violation and undecided as inconclusive; a budget, an expansion that
    /// names a limit and a cancellation settle `incomplete` (the budget
    /// naming `statistical.<member>`, the expansion its configured bound);
    /// an expansion naming no limit settles `failed` with
    /// `runtime_invariant`/`established-invariant-broken` when internal and
    /// its own cause otherwise; an unsupported run settles `unsupported`
    /// with its cause.
    /// FR-409: a test whose first sample reaches an undecided successor
    /// counted nothing and has no estimate, and still settles `measured`
    /// `undecided` with cause `undecided-successor`, never `incomplete`.
    #[trace("TC-627", "FR-192-AC-1")]
    #[test]
    fn an_undecided_successor_without_an_estimate_settles_measured_undecided() {
        let undecided = Decision::Undecided(UndecidedCause::UndecidedSuccessor);
        let StatisticalOutcome::Completed(mut verdict) = completed(undecided) else {
            unreachable!("a completed outcome")
        };
        verdict.estimate = None;
        verdict.interval = None;
        verdict.tests = vec![TestResult {
            index: 0,
            initial: 0,
            binding: None,
            reference: None,
            decision: undecided,
            estimate: None,
            interval: None,
            quantile: None,
            samples: 0,
            draws: 0,
            undefined: None,
        }];
        let record = settle(StatisticalOutcome::Completed(verdict));
        assert_eq!(record.measured(), Some(undecided));
        let json = wire(record);
        assert_eq!(json["result"], "measured", "{json}");
        assert_eq!(json["measured"], "undecided", "{json}");
        assert_eq!(json["cause"]["kind"], "undecided-successor", "{json}");
        assert!(json["verdict"].is_object(), "{json}");
        assert!(json["verdict"].get("estimate").is_none(), "{json}");
    }

    #[trace("TC-627", "FR-192-AC-1")]
    #[test]
    fn each_outcome_row_settles_as_the_map_states() {
        for (decision, category) in [
            (Decision::Accepted, Category::Success),
            (Decision::Rejected, Category::Violation),
            (
                Decision::Undecided(UndecidedCause::IndifferenceRegion),
                Category::Inconclusive,
            ),
        ] {
            let outcome = completed(decision);
            let StatisticalOutcome::Completed(verdict) = &outcome else {
                unreachable!("a completed outcome")
            };
            let original = std::ptr::from_ref(verdict.as_ref());
            let record = settle(outcome);
            let TerminalValue::Measured(actual) = &record.value else {
                panic!("a completed run must remain measured");
            };
            assert_eq!(std::ptr::from_ref(actual.as_ref()), original);
            assert_eq!(record.measured(), Some(decision));
            assert_eq!(record.category(), category);
            assert_eq!(record.diagnostic, None);
            let json = wire(record);
            assert_eq!(json["result"], "measured");
            assert!(json.get("basis").is_none() && json.get("certification").is_none());
        }

        let budget = settle(stopped(StatisticalStop::Limit {
            limit: StatisticalLimit::MaxSamples,
            value: 5,
        }));
        let max_samples = ModelCheckLimit::Statistical(StatisticalLimit::MaxSamples);
        assert_limit(&budget.value, max_samples, 5);
        assert_eq!(max_samples.setting(), "statistical.max_samples");
        assert_eq!(max_samples.as_str(), "max_samples");
        assert_eq!(budget.category(), Category::Incomplete);
        assert_eq!(budget.measured(), None);
        let json = wire(budget);
        assert_eq!(json["cause"]["setting"], "statistical.max_samples");
        assert!(json.get("basis").is_none());

        let expansion = |limit, cause| {
            settle(stopped(StatisticalStop::Expansion(ExpansionStop {
                allocation_requested: None,
                cause,
                limit,
            })))
        };
        let exhausted = CatalogCode::new("resource_exhausted", "insufficient-next-charge");
        let metered = expansion(
            Some(ExpansionLimit::EvaluationMeter(
                filament_exact::LimitKind::WorkUnits,
            )),
            exhausted,
        );
        assert_limit(
            &metered.value,
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            4_096,
        );
        let json = wire(metered);
        assert_eq!(json["result"], "incomplete");
        assert_eq!(json["cause"]["kind"], "limit-reached");
        assert_eq!(json["cause"]["limit"], "work_units");
        assert_eq!(json["cause"]["value"], 4_096);
        assert_eq!(json["cause"]["setting"], "accounting.work_units");
        let integer_bits = wire(expansion(
            Some(ExpansionLimit::EvaluationMeter(
                filament_exact::LimitKind::IntegerBits,
            )),
            exhausted,
        ));
        assert_eq!(integer_bits["cause"]["limit"], "integer_bits");
        assert_eq!(integer_bits["cause"]["value"], 64);
        assert_eq!(integer_bits["cause"]["setting"], "accounting.integer_bits");
        let occurrences = expansion(
            Some(ExpansionLimit::EvaluationMeter(
                filament_exact::LimitKind::ValueOccurrences,
            )),
            exhausted,
        );
        assert_limit(
            &occurrences.value,
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::ValueOccurrences,
            },
            7,
        );
        let json = wire(occurrences);
        assert_eq!(json["cause"]["limit"], "value_occurrences");
        assert_eq!(json["cause"]["value"], 7);
        assert_eq!(json["cause"]["setting"], "accounting.value_occurrences");
        assert_limit(
            &expansion(Some(ExpansionLimit::MaxCandidates), exhausted).value,
            ModelCheckLimit::MaxCandidates,
            2,
        );
        let candidates = wire(expansion(Some(ExpansionLimit::MaxCandidates), exhausted));
        assert_eq!(candidates["cause"]["limit"], "max_candidates");
        assert_eq!(candidates["cause"]["value"], 2);
        assert_eq!(candidates["cause"]["setting"], "expansion.max_candidates");
        let internal = expansion(None, BROKEN);
        assert!(matches!(internal.value, TerminalValue::Failed));
        assert_eq!(internal.diagnostic, Some(BROKEN));
        assert_eq!(internal.category(), Category::InternalFailure);
        let refused = CatalogCode::new("unsupported_construct", "not-yet-implemented");
        assert!(!ExpansionStop {
            allocation_requested: None,
            cause: refused,
            limit: None
        }
        .is_internal_failure());
        let own = expansion(None, refused);
        assert!(matches!(own.value, TerminalValue::Failed));
        assert_eq!(own.diagnostic, Some(refused));

        assert_limit(
            &settle(stopped(StatisticalStop::AutomatonStates { value: 1 << 20 })).value,
            ModelCheckLimit::MaxAutomatonStates,
            1 << 20,
        );
        assert!(matches!(
            settle(stopped(StatisticalStop::Cancelled(CancelCause::Requested))).value,
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));

        let not_markov = Box::new(not_markov());
        let original = std::ptr::from_ref(not_markov.as_ref());
        let not_markov_record = settle(StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::NotMarkov(not_markov),
            provenance: provenance(),
        });
        let TerminalValue::Unsupported(UnavailabilityCause::NotMarkov(actual)) =
            &not_markov_record.value
        else {
            panic!("the not-Markov cause must be retained");
        };
        assert_eq!(std::ptr::from_ref(actual.as_ref()), original);
        assert_eq!(not_markov_record.category(), Category::Unsupported);
        assert!(wire(not_markov_record).get("basis").is_none());
        let total = Integer::from(7_i64);
        let range = settle(StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::TotalAboveDrawRange {
                total: total.clone(),
            },
            provenance: provenance(),
        });
        let TerminalValue::Unsupported(cause) = &range.value else {
            panic!("unsupported: {range:?}")
        };
        assert_eq!(cause, &UnavailabilityCause::TotalAboveDrawRange { total });
        assert_eq!(cause.as_str(), "total-above-draw-range");
        assert_eq!(cause.code(), None);
        assert_eq!(wire(range)["cause"]["total"], "7");
    }

    /// FR-254-AC-3/4 (TC-709): race and local time-lock refusals preserve
    /// their typed timed-state identity through EN-4 settlement.
    #[trace("TC-709", "FR-254-AC-3", "FR-254-AC-4")]
    #[test]
    fn timed_refusals_settle_with_the_named_timed_state() {
        let state = fsl_eval::simulation::StateKey::from_canonical_bytes(b"[0,[]]".to_vec());
        let identity = ModelTransition::new(
            r#"{"name":"timeout"}"#.to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("canonical typed operation");
        let race = settle(StatisticalOutcome::Unsupported {
            cause: StatisticalUnsupported::NotStochastic {
                state: state.clone(),
                identity,
            },
            provenance: provenance(),
        });
        assert_eq!(race.category(), Category::Unsupported);
        let race = wire(race);
        assert_eq!(race["result"], "unsupported");
        assert_eq!(race["cause"]["kind"], "not-stochastic");
        assert_eq!(race["cause"]["state"]["key"], "WzAsW11d");
        assert_eq!(race["cause"]["identity"]["type"], "transition");
        assert_eq!(
            race["cause"]["identity"]["operation"],
            r#"{"name":"timeout"}"#
        );
    }

    /// FR-192's refusal rows: `NoTest` settles `inconclusive`,
    /// `no-initial-state`; `ConfidenceBeyondPrecision` settles `unsupported`,
    /// `confidence-beyond-precision`; a request EN-4 cannot run as asked
    /// settles `unsupported_projection`/`unsupported-requested-capability`
    /// naming the refusal; `Internal` settles `failed` with
    /// `runtime_invariant`/`established-invariant-broken`; `NotStatistical`
    /// settles no record, with `invalid_capability`/`not-statistical`.
    #[trace("TC-627", "FR-192-AC-1")]
    #[trace("TC-630", "FR-195-AC-5")]
    #[test]
    fn each_refusal_row_settles_as_the_map_states() {
        let settled = |refusal: StatisticalRefusal| {
            settle_statistical_refusal(refusal).expect("a terminal record")
        };
        assert!(matches!(
            settle_statistical_refusal(StatisticalRefusal::Workers),
            Err(UnsettledRefusal::Workers)
        ));
        assert!(matches!(
            settled(StatisticalRefusal::NoTest).value,
            TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
        ));
        assert!(matches!(
            settled(StatisticalRefusal::NoInstance).value,
            TerminalValue::Inconclusive(InconclusiveCause::NoInstance)
        ));
        let precision = settled(StatisticalRefusal::ConfidenceBeyondPrecision);
        let TerminalValue::Unsupported(cause) = &precision.value else {
            panic!("unsupported: {precision:?}")
        };
        assert_eq!(cause.as_str(), "confidence-beyond-precision");

        let sampler =
            DefinitionRef::new("agent-ix", "filament.simulation.other/v1").expect("sampler");
        for (refusal, named) in [
            (
                StatisticalRefusal::GeneratorMismatch { supplied: sampler },
                StatisticalRequestRefusal::GeneratorMismatch,
            ),
            (
                StatisticalRefusal::TooManyTests { count: 1 << 33 },
                StatisticalRequestRefusal::TooManyTests,
            ),
            (
                StatisticalRefusal::TraceIndexRange {
                    max_draws: u64::MAX,
                    tests: 2,
                },
                StatisticalRequestRefusal::TraceIndexRange,
            ),
            (
                StatisticalRefusal::FractionForEvent,
                StatisticalRequestRefusal::FractionForEvent,
            ),
            (
                StatisticalRefusal::EveryScheduler,
                StatisticalRequestRefusal::EveryScheduler,
            ),
            (
                StatisticalRefusal::ExactOnlyForm,
                StatisticalRequestRefusal::ExactOnlyForm,
            ),
            (
                StatisticalRefusal::MissingConfidence,
                StatisticalRequestRefusal::MissingConfidence,
            ),
        ] {
            let record = settled(refusal);
            let TerminalValue::Unsupported(cause) = &record.value else {
                panic!("unsupported: {record:?}")
            };
            assert_eq!(cause, &UnavailabilityCause::StatisticalRequest(named));
            assert_eq!(cause.code(), Some("unsupported_projection"));
            assert_eq!(cause.as_str(), "unsupported-requested-capability");
            let json = wire(record);
            assert_eq!(json["cause"]["refusal"], named.as_str());
            if let Some(literal) = match named {
                StatisticalRequestRefusal::EveryScheduler => Some("every-scheduler"),
                StatisticalRequestRefusal::ExactOnlyForm => Some("exact-only-form"),
                StatisticalRequestRefusal::MissingConfidence => Some("missing-confidence"),
                _ => None,
            } {
                // FR-192's spellings, not the function under test's.
                assert_eq!(json["cause"]["refusal"], literal);
            }
            assert_eq!(json["cause"]["code"], "unsupported_projection");
        }

        let internal = settled(StatisticalRefusal::Internal(InternalFault::new(
            "statistical",
            "x",
        )));
        assert!(matches!(internal.value, TerminalValue::Failed));
        assert_eq!(internal.diagnostic, Some(BROKEN));
        let mut terminal = internal.into_terminal(RequestIndex::new(0), BackendId::new("en-4"));
        assert_eq!(terminal.diagnostic(), Some(BROKEN));
        let json = serde_json::to_value(OutcomeItem::from_terminal(&mut terminal)).unwrap();
        assert_eq!(json["result"], "failed");
        assert_eq!(json["cause"]["kind"], "established-invariant-broken");
        assert_eq!(json["cause"]["code"], "runtime_invariant");

        let negotiation = settle_statistical_refusal(StatisticalRefusal::NotStatistical {
            method: StatisticalMethod::Sprt,
            form: ClaimForm::MeanOfFraction,
        })
        .expect_err("no terminal record");
        let UnsettledRefusal::NotStatistical(negotiation) = negotiation else {
            panic!("a negotiation outcome: {negotiation:?}")
        };
        assert_eq!(
            negotiation.diagnostic(),
            CatalogCode::new("invalid_capability", "not-statistical")
        );
        let refused = StatisticalRefusal::Admission(Box::new(
            fsl_semantics::model::observation::AdmissionFailure::Fault(InternalFault::new(
                "statistical",
                "admits",
            )),
        ));
        assert!(matches!(
            settle_statistical_refusal(refused),
            Err(UnsettledRefusal::Admission)
        ));
    }

    #[trace("FR-192-AC-7", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_family_stop_settles_with_the_original_arc() {
        use std::sync::Arc;
        let source = Arc::new(fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".into(),
            cause: "missing-required-valuation".into(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        });
        let record = settle(stopped(StatisticalStop::FamilyIncompleteShared(
            Arc::clone(&source),
        )));
        let TerminalValue::Incomplete(IncompleteCause::SharedFamilySemanticIncomplete(actual)) =
            &record.value
        else {
            panic!("a shared family stop must keep its native incomplete cause");
        };
        assert!(Arc::ptr_eq(actual, &source));
        assert_eq!(record.category(), Category::Incomplete);
        assert_eq!(record.diagnostic, None);
    }

    fn predicate(outcome: ClauseOutcome) -> StatisticalRecord {
        settle_statistical_refusal(StatisticalRefusal::PredicateRefused(outcome))
            .expect("a refused predicate read settles a record")
    }

    #[trace("FR-192-AC-7", "FR-090-AC-27", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_predicate_settlement_retains_the_original_family_cause() {
        use std::sync::Arc;
        let source = Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
            fsl_foundation::semantic_incomplete::SemanticIncomplete {
                code: "unavailable_observation".into(),
                cause: "missing-required-valuation".into(),
                fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
                occurrence_index: Some(3),
                value_path: None,
                source: None,
            },
        )));
        let ClauseOutcome::FamilyIncomplete(original) = source.as_ref() else {
            unreachable!("the fixture carries a family incomplete cause");
        };
        let record =
            settle_statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)))
                .unwrap();
        let TerminalValue::Incomplete(IncompleteCause::RetainedFamilySemanticIncomplete(retained)) =
            &record.value
        else {
            panic!("a shared family cause must remain a typed incomplete result");
        };
        assert!(std::ptr::eq(retained.cause(), original.as_ref()));
        assert_eq!(retained.cause().code, "unavailable_observation");
        assert_eq!(retained.cause().cause, "missing-required-valuation");
        assert_eq!(retained.cause().occurrence_index, Some(3));
        assert_eq!(record.diagnostic, None);
    }

    #[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
    #[test]
    fn shared_predicate_allocation_returns_the_original_source_and_location() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use std::sync::Arc;
        let source = Arc::new(ClauseOutcome::Allocation {
            requested: 37,
            location: Some(ExpressionLocation::at(ExpressionOwner::Expression, &[2, 4])),
        });
        let refusal =
            settle_statistical_refusal(StatisticalRefusal::PredicateShared(Arc::clone(&source)))
                .expect_err("a physical allocation failure has no statistical verdict");
        let (requested, location) = refusal.allocation().expect("original allocation metadata");
        assert_eq!(requested, 37);
        let ClauseOutcome::Allocation {
            location: original, ..
        } = source.as_ref()
        else {
            unreachable!("the fixture retains an allocation source");
        };
        assert!(std::ptr::eq(location.unwrap(), original.as_ref().unwrap()));
        let UnsettledRefusal::PredicateShared(actual) = refusal else {
            panic!("the original shared allocation source must be returned");
        };
        assert!(Arc::ptr_eq(&actual, &source));
        let ClauseOutcome::Allocation {
            requested,
            location,
        } = actual.as_ref()
        else {
            unreachable!("the original source was retained");
        };
        assert_eq!(*requested, 37);
        let ClauseOutcome::Allocation {
            location: original, ..
        } = source.as_ref()
        else {
            unreachable!("the fixture is an allocation source");
        };
        assert!(std::ptr::eq(
            location.as_ref().unwrap(),
            original.as_ref().unwrap()
        ));
    }

    #[trace("FR-192-AC-7", "FSpec-FR-331-AC-74")]
    #[test]
    fn allocation_accessor_borrows_owned_native_metadata_and_refuses_other_stops() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        let location = ExpressionLocation::at(ExpressionOwner::Expression, &[5, 2]);
        let original_chain = location.chain_address();
        let refusal = settle_statistical_refusal(StatisticalRefusal::PredicateRefused(
            ClauseOutcome::Allocation {
                requested: 41,
                location: Some(location),
            },
        ))
        .expect_err("an owned physical allocation also has no statistical verdict");
        let (requested, location) = refusal.allocation().unwrap();
        assert_eq!(requested, 41);
        let location = location.unwrap();
        assert_eq!(location.chain_address(), original_chain);
        assert_eq!(location.origin, ExpressionOwner::Expression);
        assert_eq!(location.depth(), 2);
        assert_eq!(location.last_index(), Some(2));
        assert!(matches!(refusal, UnsettledRefusal::PredicateRefused(_)));

        let native = UnsettledRefusal::NativeConstruction(ExpansionStop::allocation(43));
        let (requested, location) = native.allocation().unwrap();
        assert_eq!(requested, 43);
        assert!(location.is_none());
        for refusal in [
            UnsettledRefusal::Workers,
            UnsettledRefusal::NativeConstruction(ExpansionStop {
                allocation_requested: None,
                cause: BROKEN,
                limit: None,
            }),
            UnsettledRefusal::PredicateRefused(ClauseOutcome::NotBoolean),
            UnsettledRefusal::PredicateShared(std::sync::Arc::new(ClauseOutcome::NotBoolean)),
        ] {
            assert!(refusal.allocation().is_none());
        }
    }

    #[trace("FR-192-AC-7")]
    #[test]
    fn shared_predicate_scalar_outcomes_use_the_owned_classification() {
        let cases: [fn() -> ClauseOutcome; 4] = [
            || ClauseOutcome::NotBoolean,
            || ClauseOutcome::KernelUndefined(filament_exact::Undefined::DivisionByZero),
            || {
                ClauseOutcome::FamilyRefused(CatalogCode::new(
                    "invalid_runtime_input",
                    "invalid-value",
                ))
            },
            || ClauseOutcome::Stopped(BROKEN),
        ];
        for source in cases {
            let owned = predicate(source());
            let shared = settle_statistical_refusal(StatisticalRefusal::PredicateShared(
                std::sync::Arc::new(source()),
            ))
            .unwrap();
            assert!(matches!(owned.value, TerminalValue::Failed));
            assert!(matches!(shared.value, TerminalValue::Failed));
            assert_eq!(shared.diagnostic, owned.diagnostic);
        }
        let record = settle_statistical_refusal(StatisticalRefusal::PredicateShared(
            std::sync::Arc::new(ClauseOutcome::Incomplete(filament_exact::Incomplete {
                limit_kind: filament_exact::LimitKind::WorkUnits,
                limit: 9,
                consumed: 9,
                next_charge: Integer::from(1_i64),
                charge_point: filament_exact::ChargePoint::TextInputBytes,
            })),
        ))
        .unwrap();
        assert_limit(
            &record.value,
            ModelCheckLimit::EvaluationMeter {
                counter: filament_exact::LimitKind::WorkUnits,
            },
            9,
        );
        assert_eq!(record.diagnostic, None);
    }

    /// FR-192-AC-7 (TC-1166): a refused predicate read settles as EN-5
    /// settles it. A kernel refusal other than `CheckedInvariant` is `failed`
    /// with its own code and cause; an exhausted counter is `incomplete`
    /// naming the counter and its bound; every other outcome is a broken
    /// invariant.
    #[trace("TC-1166", "FR-192-AC-7")]
    #[test]
    fn a_refused_predicate_read_settles_as_en5_does() {
        use filament_exact::{Incomplete, IntegerInterval, LimitKind, Refusal};

        let refused = predicate(ClauseOutcome::KernelRefused(Refusal::IntegerOutOfDomain {
            target: Box::new(IntegerInterval::spanning(
                Integer::from(0_i64),
                Integer::from(1_i64),
            )),
        }));
        assert!(matches!(refused.value, TerminalValue::Failed));
        assert_eq!(
            refused.diagnostic,
            Some(CatalogCode::new("integer_out_of_domain", "outside-domain"))
        );

        let family = CatalogCode::new("invalid_runtime_input", "invalid-value");
        assert_eq!(
            predicate(ClauseOutcome::FamilyRefused(family)).diagnostic,
            Some(family)
        );

        let exhausted = |limit_kind| {
            predicate(ClauseOutcome::Incomplete(Incomplete {
                limit_kind,
                limit: 9,
                consumed: 9,
                next_charge: Integer::from(1_i64),
                charge_point: filament_exact::ChargePoint::TextInputBytes,
            }))
        };
        let exhausted_text = exhausted(LimitKind::TextInputBytes);
        assert_limit(
            &exhausted_text.value,
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::TextInputBytes,
            },
            9,
        );
        assert_eq!(
            wire(exhausted_text)["cause"]["setting"],
            AccountingSetting::TextInputBytes.name()
        );
        let exhausted_work = exhausted(LimitKind::WorkUnits);
        assert_limit(
            &exhausted_work.value,
            ModelCheckLimit::EvaluationMeter {
                counter: LimitKind::WorkUnits,
            },
            9,
        );
        assert_eq!(
            wire(exhausted_work)["cause"]["setting"],
            AccountingSetting::WorkUnits.name()
        );

        for broken in [
            ClauseOutcome::NotBoolean,
            ClauseOutcome::KernelRefused(Refusal::CheckedInvariant {
                cause: filament_exact::CheckedInvariantCause::NativeIntegerCapacityBreach,
            }),
        ] {
            let record = predicate(broken);
            assert!(matches!(record.value, TerminalValue::Failed));
            assert_eq!(record.diagnostic, Some(BROKEN));
        }
    }

    /// FR-192: a `measured` item writes its result `measured`, its decision
    /// on the `measured` axis and no basis or certification; a rejected
    /// measurement makes the document's category a violation, and an
    /// accepted one success.
    #[trace("TC-627")]
    #[test]
    fn a_measured_item_writes_its_decision_and_no_basis() {
        let item = |decision| {
            let mut record = settle(completed(decision))
                .into_terminal(RequestIndex::new(0), BackendId::new("en-4"));
            OutcomeItem::from_terminal(&mut record)
        };
        let rejected = item(Decision::Rejected);
        let json = serde_json::to_value(&rejected).expect("an item");
        assert_eq!(json["result"], "measured");
        assert_eq!(json["measured"], "rejected");
        assert_eq!(json["category"], "violation");
        assert!(json.get("basis").is_none() && json.get("certification").is_none());

        let failing = OutcomeDocument::settled(Operation::Analyze, None, vec![rejected]);
        assert_eq!(failing.category(), Category::Violation);
        let passing =
            OutcomeDocument::settled(Operation::Analyze, None, vec![item(Decision::Accepted)]);
        assert_eq!(passing.category(), Category::Success);
    }
}
