// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `analyze` item adapters of the protocol analysis engine and its
//! settlement into FR-331 terminal records (ADR-036 PA-4, PA-20, FR-573).
//! [`projection_item`] and [`realizability_item`] are the only constructors
//! of the engine's work, so no caller can hand `analyze` a pre-built
//! result.

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_contract_model::CheckedPackageV2;
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_foundation::{BackendId, Code, RequestIndex};
use fsl_replay::protocol_analysis::SettleProtocolAnalysis as _;
use fsl_replay::protocol_analysis::{
    projection_counterexample_wire, realizability_counterexample_wire, AnalysisOutcome,
    ProtocolAnalysisCounterexample,
};
use fsl_replay::spine::{ProtocolAnalysisRecord, ProtocolAnalysisSettlement, ProtocolRecordError};
use fsl_replay::{DeclineCode, IncompleteCause, ProofRefusalCause, TerminalRecord};
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::manifest::BACKEND_ID;
use super::{
    ProjectionOutcome, ProjectionRefusal, ProjectionRequest, RealizabilityOutcome,
    RealizabilityRefusal, RealizabilityRequest,
};
use crate::analyze::{
    AnalyzeItem, AnalyzeLimits, EngineReport, ProtocolReplayInputs, Refusal, ReplayShape,
    SourceProvision, SubjectBinding,
};

/// Select the finite replay engine's domain limits from the wider analyze
/// request at the adapter boundary.
#[implements("FR-255-AC-63")]
pub(crate) fn finite_replay_limits(
    limits: AnalyzeLimits,
) -> super::finite_replay::FiniteReplayLimits {
    super::finite_replay::FiniteReplayLimits {
        subject: limits.subject,
        replay: limits.replay,
        derived_target: crate::analyze::derived_target(),
    }
}

fn finite_replay_fault() -> EngineReport {
    EngineReport::Refused(Refusal::Failed(CatalogCode::new(
        "runtime_invariant",
        "established-invariant-broken",
    )))
}

/// Settle an engine fault through analyzer refusal vocabulary.
#[implements("FSpec-FR-785-AC-2")]
fn finite_replay_report_fault(
    error: super::finite_replay::ReplayFault<fsl_replay::ModelCheckSettlementError>,
) -> EngineReport {
    use super::finite_replay::ReplayFault;
    match error {
        ReplayFault::PackageUse(failure) => EngineReport::Refused(Refusal::ReferenceOutput(
            Box::new(fsl_replay::ReferenceOutputError::UseSource(failure)),
        )),
        ReplayFault::PackageClause(error) => package_clause_failure(*error),
        ReplayFault::Admission(failure) => {
            if let fsl_semantics::model::observation::AdmissionFailure::Refused(record)
            | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) =
                failure.as_ref()
            {
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                    return crate::analyze::document::effect_decision::allocation_report(&record);
                }
            }
            EngineReport::Refused(crate::analyze::admission(&failure))
        }
        ReplayFault::Stopped(stop) => {
            EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
        ReplayFault::UnboundCapacity(capacities) => {
            EngineReport::Refused(Refusal::UnboundProtocolCapacities(capacities))
        }
        ReplayFault::RequiresBound => EngineReport::Refused(Refusal::RequiresBound),
        ReplayFault::ConflictingIdentity(conflict) => {
            EngineReport::Refused(crate::analyze::items::conflicting_identity(&conflict))
        }
        ReplayFault::Protocol | ReplayFault::Broken | ReplayFault::Settlement(_) => {
            finite_replay_fault()
        }
    }
}

fn finite_replay_refutation_report(
    fault: super::finite_replay::ReplayFault<fsl_replay::ModelCheckSettlementError>,
) -> Result<EngineReport, crate::analyze::AnalyzeRefusal> {
    match fault {
        super::finite_replay::ReplayFault::Settlement(error) => Ok(EngineReport::Refused(
            crate::analyze::model_settlement_refusal(*error)?,
        )),
        error => Ok(finite_replay_report_fault(error)),
    }
}

/// Keep package projection budgets and unavailable facts distinct from a
/// broken replay invariant.
#[implements("FR-941-AC-4", "FR-850-AC-2")]
fn package_clause_failure(error: fsl_eval::simulation::model::PendingClauseForm) -> EngineReport {
    use super::finite_replay::ReplayFault;
    use filament_semantic_value::catalog::CatalogCoded;
    use fsl_eval::simulation::model::PendingClauseForm;
    use fsl_semantics::check::PackageClauseRefusal;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    match error {
        PendingClauseForm::Use(error) => EngineReport::Refused(Refusal::ReferenceOutput(Box::new(
            fsl_replay::ReferenceOutputError::UseForm(Box::new(error)),
        ))),
        PendingClauseForm::BudgetUnavailable => EngineReport::Refused(Refusal::ReferenceOutput(
            Box::new(fsl_replay::ReferenceOutputError::BudgetUnavailable),
        )),
        PendingClauseForm::Read(fsl_package::BareClauseRefusal::Pending { fact, node }) => {
            let mut detail = serde_json::Map::new();
            detail.insert("fact".to_owned(), serde_json::json!(fact));
            detail.insert("node".to_owned(), serde_json::json!(node));
            EngineReport::Refused(Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            ))
        }
        PendingClauseForm::Build(
            PackageClauseRefusal::Horizon(limit)
            | PackageClauseRefusal::Domains(fsl_semantics::family::ClassifyFailure::Limit(limit)),
        ) => finite_replay_report_fault(ReplayFault::Admission(Box::new(
            AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
                catalog: limit.catalog_code(),
                fields: limit.catalog_fields().unwrap_or_default(),
                path: Vec::new(),
                kernel: None,
            })),
        ))),
        PendingClauseForm::Build(PackageClauseRefusal::Domains(
            fsl_semantics::family::ClassifyFailure::Fault(error),
        )) => EngineReport::Refused(Refusal::Failed(error.catalog_code())),
        PendingClauseForm::Build(PackageClauseRefusal::Profile(_)) => {
            EngineReport::Refused(Refusal::Unsupported(CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            )))
        }
        PendingClauseForm::Read(fsl_package::BareClauseRefusal::Selection(_))
        | PendingClauseForm::Build(
            PackageClauseRefusal::Arena
            | PackageClauseRefusal::Shape
            | PackageClauseRefusal::ClockBinding,
        ) => finite_replay_fault(),
    }
}

/// Construct the analyzer item and retain document/output responsibilities
/// in this adapter while the protocol engine replays its typed trace.
#[implements("FSpec-FR-520-AC-11", "FR-620-AC-22")]
pub(crate) fn finite_replay_item<'a>(
    index: RequestIndex,
    analysis: &crate::analyze::RunInput<'a>,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    protocol: &'a filament_checked::model::protocol::CheckedProtocol,
    trace: Result<super::finite_replay::SuppliedTrace, super::finite_replay::TraceDefect>,
) -> AnalyzeItem<'a> {
    let (package, input) = (analysis.package, &analysis.model);
    let invocation = analysis.invocation.clone();
    let source_observation = analysis.source_observation.clone();
    let input = input.clone();
    let engine_limits = finite_replay_limits(limits);
    let diagnostics =
        trace.is_ok() && crate::analyze::diagnostics::requires_grant(&input, protocol.name(), &[]);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let mut materializer = FiniteReplayMaterializer {
                package,
                input: &input,
                binding: &binding,
                limits: &limits,
                provision,
                backend: super::manifest::BACKEND_ID,
                invocation: invocation.as_ref(),
                source_observation: source_observation.as_ref(),
            };
            let trace = match trace {
                Ok(trace) => trace,
                Err(defect) => {
                    return Ok(EngineReport::FiniteReplay(Box::new(
                        super::finite_replay::FiniteReplayReport::Declined {
                            cause: defect.cause(),
                            position: defect.position(),
                            path: Some(defect.path().to_owned()).filter(|path| !path.is_empty()),
                        },
                    )));
                }
            };
            let subject = super::finite_replay::ReplaySubject {
                package,
                input: &input,
                binding: &binding,
                limits: &engine_limits,
                protocol,
            };
            let run = super::finite_replay::Run {
                binding: &binding,
                limits: &engine_limits,
                protocol,
                subject: &subject,
            };
            match super::finite_replay::replay_trace(
                &run,
                &trace,
                output_owner,
                cancel,
                &mut materializer,
                crate::analyze::checked_model_subject,
            ) {
                Ok(report) => Ok(EngineReport::FiniteReplay(Box::new(report))),
                Err(error @ super::finite_replay::ReplayFault::Settlement(_)) => {
                    finite_replay_refutation_report(error)
                }
                Err(error) => Ok(finite_replay_report_fault(error)),
            }
        },
    )
    .with_diagnostic_grant_requirement(diagnostics)
}

/// Analyzer item for finite replay over admitted package facts.
#[implements("FR-205-AC-1", "FR-941-AC-4", "FR-941-AC-5", "FR-850-AC-2")]
pub(crate) fn package_finite_replay_item<'a>(
    index: RequestIndex,
    run: super::finite_replay::PackageFiniteReplay<'a>,
    adapter_limits: AnalyzeLimits,
    protocol: String,
    trace: Result<super::finite_replay::SuppliedTrace, super::finite_replay::TraceDefect>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let input = run.package.input();
            let no_letters = crate::analyze::NoLetters;
            let mut materializer = PackageFiniteReplayMaterializer {
                bytes: run.bytes,
                input: &input,
                binding: &run.binding,
                limits: &adapter_limits,
                supply: run.supply,
                invocation: run.invocation.as_ref(),
                source_observation: run.source_observation.as_ref(),
            };
            let trace = match trace {
                Ok(trace) => trace,
                Err(defect) => {
                    return Ok(EngineReport::FiniteReplay(Box::new(
                        super::finite_replay::FiniteReplayReport::Declined {
                            cause: defect.cause(),
                            position: defect.position(),
                            path: Some(defect.path().to_owned()).filter(|path| !path.is_empty()),
                        },
                    )));
                }
            };
            match super::finite_replay::package_replay_trace(
                &run,
                &protocol,
                &trace,
                output_owner,
                cancel,
                &mut materializer,
                &no_letters,
                crate::analyze::checked_model_subject,
            ) {
                Ok(report) => Ok(EngineReport::FiniteReplay(Box::new(report))),
                Err(error @ super::finite_replay::ReplayFault::Settlement(_)) => {
                    finite_replay_refutation_report(error)
                }
                Err(error) => Ok(finite_replay_report_fault(error)),
            }
        },
    )
}

/// Analyzer-side implementation of finite replay's document materialization
/// boundary. It owns emission, source provisions and request limits; the
/// protocol engine supplies only its typed target and counterexample.
pub(crate) struct FiniteReplayMaterializer<'a> {
    pub(crate) package: &'a fsl_package::CheckedPackage,
    pub(crate) input: &'a fsl_eval::simulation::model::ModelCheckInput<'a>,
    pub(crate) binding: &'a SubjectBinding<'a>,
    pub(crate) limits: &'a AnalyzeLimits,
    pub(crate) provision: &'a SourceProvision,
    pub(crate) backend: &'static str,
    pub(crate) invocation: Option<&'a filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<&'a fsl_semantics::model::observation::DocumentRef>,
}

/// Project the native result only after the engine checks its consuming letters.
#[implements("FR-941-AC-4")]
fn finite_replay_evaluation(
    evaluated: Result<fsl_replay::ProtocolTraceEnd, fsl_replay::ReplayRefusal>,
) -> Result<
    Result<
        (
            Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
            Option<(u64, fsl_replay::UndefinedLocus)>,
        ),
        fsl_eval::simulation::ExpansionStop,
    >,
    (),
> {
    match evaluated.map_err(|_| ())? {
        fsl_replay::ProtocolTraceEnd::Evaluated(run) => Ok(Ok((run.outcome, run.undefined))),
        fsl_replay::ProtocolTraceEnd::Stopped(stop) => Ok(Err(stop)),
    }
}

impl super::finite_replay::FiniteReplayMaterializer for FiniteReplayMaterializer<'_> {
    type Evaluation = Result<fsl_replay::ProtocolTraceEnd, fsl_replay::ReplayRefusal>;
    type Replay = Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>;
    type SettlementError = fsl_replay::ModelCheckSettlementError;
    type Record = fsl_replay::ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition>;

    fn counterexample(
        record: &Self::Record,
    ) -> Option<
        &fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    > {
        record.counterexample.as_deref()
    }

    #[implements("FR-941-AC-4")]
    fn evaluate<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        payload: &fsl_replay::TemporalCounterexample<
            fsl_eval::simulation::protocol::ProtocolTransition,
        >,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        letters: &dyn fsl_eval::model_subject::ModelLetters,
        accounting: filament_exact::ScalarLimits,
    ) -> Self::Evaluation {
        fsl_replay::evaluate_protocol_trace(system, payload, clause, letters, accounting)
    }

    #[implements("FR-941-AC-4")]
    fn finish_evaluation(
        evaluated: Self::Evaluation,
    ) -> Result<
        Result<
            (
                Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
                Option<(u64, fsl_replay::UndefinedLocus)>,
            ),
            fsl_eval::simulation::ExpansionStop,
        >,
        (),
    > {
        finite_replay_evaluation(evaluated)
    }

    #[implements("FR-941-AC-4", "FR-941-AC-5")]
    fn settle(
        outcome: fsl_replay::ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
        limits: &fsl_replay::ModelCheckLimits,
        certificate: &fsl_replay::ProtocolCertificateRequest<'_>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
        replay: impl FnOnce(
            &fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
            &mut fsl_foundation::budget::OutputAdmission,
        ) -> Self::Replay,
    ) -> Result<
        fsl_replay::ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition>,
        Self::SettlementError,
    > {
        fsl_replay::settle_protocol_check(
            outcome,
            limits,
            certificate,
            output_owner,
            cancel,
            replay,
        )
    }

    #[implements("FSpec-FR-520-AC-11", "FR-620-AC-22")]
    fn materialize(
        &mut self,
        request: super::finite_replay::FiniteReplayMaterialization,
        payload: &fsl_replay::TemporalCounterexample<
            fsl_eval::simulation::protocol::ProtocolTransition,
        >,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> super::finite_replay::FiniteReplayMaterializationResult<Self::Replay> {
        let shape = request.shape;
        let analyzer_shape = ReplayShape {
            target: shape.target,
            members: shape.members,
            node: shape.node,
            occurrence: shape.occurrence,
            transcript: shape.transcript,
        };
        let inputs = ProtocolReplayInputs {
            reference_budget: crate::analyze::replay_budget(self.input),
            package: self.package,
            binding: self.binding,
            limits: self.limits,
            provision: self.provision,
            subject: request.subject,
            backend: self.backend,
            invocation: self.invocation,
            source_observation: self.source_observation,
        };
        let allocation = crate::analyze::document::effect_decision::ReplayAllocation::default();
        let replay = allocation.capture(crate::analyze::replay_protocol_over(
            &inputs,
            analyzer_shape,
            payload,
            output_owner,
        ));
        super::finite_replay::FiniteReplayMaterializationResult {
            replay,
            allocation_failure: allocation.take().map(|record| *record),
        }
    }
}

/// Package-route materializer. The caller's original bytes and limits stay in
/// the adapter; the protocol engine provides only its typed replay result.
pub(crate) struct PackageFiniteReplayMaterializer<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) input: &'a fsl_eval::simulation::model::ModelCheckInput<'a>,
    pub(crate) binding: &'a SubjectBinding<'a>,
    pub(crate) limits: &'a AnalyzeLimits,
    pub(crate) supply: fsl_replay::HandoffSupply<'a>,
    pub(crate) invocation: Option<&'a filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<&'a fsl_semantics::model::observation::DocumentRef>,
}

impl super::finite_replay::FiniteReplayMaterializer for PackageFiniteReplayMaterializer<'_> {
    type Evaluation = Result<fsl_replay::ProtocolTraceEnd, fsl_replay::ReplayRefusal>;
    type Replay = Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>;
    type SettlementError = fsl_replay::ModelCheckSettlementError;
    type Record = fsl_replay::ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition>;

    fn counterexample(
        record: &Self::Record,
    ) -> Option<
        &fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    > {
        record.counterexample.as_deref()
    }

    #[implements("FR-941-AC-4")]
    fn evaluate<M: fsl_eval::simulation::protocol::MemoryModel>(
        system: &fsl_eval::simulation::protocol::ProtocolSystem<'_, M>,
        payload: &fsl_replay::TemporalCounterexample<
            fsl_eval::simulation::protocol::ProtocolTransition,
        >,
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        letters: &dyn fsl_eval::model_subject::ModelLetters,
        accounting: filament_exact::ScalarLimits,
    ) -> Self::Evaluation {
        fsl_replay::evaluate_protocol_trace(system, payload, clause, letters, accounting)
    }

    #[implements("FR-941-AC-4")]
    fn finish_evaluation(
        evaluated: Self::Evaluation,
    ) -> Result<
        Result<
            (
                Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
                Option<(u64, fsl_replay::UndefinedLocus)>,
            ),
            fsl_eval::simulation::ExpansionStop,
        >,
        (),
    > {
        finite_replay_evaluation(evaluated)
    }

    #[implements("FR-941-AC-4", "FR-941-AC-5", "FR-941-AC-8")]
    fn settle(
        outcome: fsl_replay::ModelCheckOutcome<fsl_eval::simulation::protocol::ProtocolTransition>,
        limits: &fsl_replay::ModelCheckLimits,
        certificate: &fsl_replay::ProtocolCertificateRequest<'_>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        cancel: &filament_exact::Cancel,
        replay: impl FnOnce(
            &fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
            &mut fsl_foundation::budget::OutputAdmission,
        ) -> Self::Replay,
    ) -> Result<
        fsl_replay::ModelCheckRecord<fsl_eval::simulation::protocol::ProtocolTransition>,
        Self::SettlementError,
    > {
        fsl_replay::settle_protocol_check(
            outcome,
            limits,
            certificate,
            output_owner,
            cancel,
            replay,
        )
    }

    #[implements("FR-205-AC-1", "FR-941-AC-4", "FR-941-AC-5", "FR-850-AC-2")]
    fn materialize(
        &mut self,
        request: super::finite_replay::FiniteReplayMaterialization,
        payload: &fsl_replay::TemporalCounterexample<
            fsl_eval::simulation::protocol::ProtocolTransition,
        >,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> super::finite_replay::FiniteReplayMaterializationResult<Self::Replay> {
        let shape = request.shape;
        let analyzer_shape = ReplayShape {
            target: shape.target,
            members: shape.members,
            node: shape.node,
            occurrence: shape.occurrence,
            transcript: shape.transcript,
        };
        let allocation = crate::analyze::document::effect_decision::ReplayAllocation::default();
        let replay = allocation.capture((|| {
            let parts = crate::analyze::WireParts {
                package: crate::analyze::read_package(self.bytes, self.limits)?,
                dependencies: Vec::new(),
                binding: self.binding,
                limits: self.limits,
                byte_provision: Vec::new(),
                backend: super::manifest::BACKEND_ID,
                invocation: self.invocation,
                source_observation: self.source_observation,
            };
            if let Some(occurrence) = request.model_subject_occurrence.as_ref() {
                let (wire, target, envelope) = crate::analyze::request_and_envelope_model_subject(
                    parts,
                    occurrence,
                    payload,
                    output_owner,
                )?;
                fsl_replay::replay_protocol_trace_from_model_subject_package(
                    wire,
                    self.binding.packages,
                    target,
                    self.supply,
                    &request.subject,
                    &envelope,
                    crate::analyze::replay_budget(self.input),
                    request.limits.replay,
                )
            } else {
                let (wire, envelope) = crate::analyze::request_and_envelope(
                    parts,
                    analyzer_shape,
                    payload,
                    output_owner,
                )?;
                fsl_replay::replay_protocol_trace_from_package(
                    wire,
                    self.binding.packages,
                    self.supply,
                    &request.subject,
                    &envelope,
                    crate::analyze::replay_budget(self.input),
                    request.limits.replay,
                )
            }
        })());
        super::finite_replay::FiniteReplayMaterializationResult {
            replay,
            allocation_failure: allocation.take().map(|record| *record),
        }
    }
}

/// The result an analysis returned: its structural key, carried on the
/// result, and its outcome with the witness or the counterexample and its
/// FR-351 record (FR-572, FR-574).
#[derive(Debug)]
pub enum ProtocolAnalysisArtifact {
    /// A projection's result.
    Projection(Box<ProjectionOutcome>),
    /// A realizability result.
    Realizability(Box<RealizabilityOutcome>),
}

impl ProtocolAnalysisArtifact {
    /// Move out the decisive counterexample, retaining the original native evidence.
    #[must_use]
    pub fn into_counterexample(self) -> Option<ProtocolAnalysisCounterexample> {
        match self {
            Self::Projection(result) => match result.outcome {
                AnalysisOutcome::Refuted(found) => {
                    Some(ProtocolAnalysisCounterexample::Projection(Box::new(found)))
                }
                _ => None,
            },
            Self::Realizability(result) => match result.outcome {
                AnalysisOutcome::Refuted(found) => Some(
                    ProtocolAnalysisCounterexample::Realizability(Box::new(found)),
                ),
                _ => None,
            },
        }
    }

    /// The complete FR-331 body of a refutation, absent for other outcomes.
    pub(crate) fn counterexample_wire(
        &self,
    ) -> Option<Result<serde_json::Value, fsl_replay::CounterexampleWireError>> {
        match self {
            Self::Projection(result) => match &result.outcome {
                AnalysisOutcome::Refuted(found) => Some(projection_counterexample_wire(found)),
                _ => None,
            },
            Self::Realizability(result) => match &result.outcome {
                AnalysisOutcome::Refuted(found) => Some(realizability_counterexample_wire(found)),
                _ => None,
            },
        }
    }

    /// The result's FR-573 settlement.
    #[must_use]
    pub fn settlement(&self) -> ProtocolAnalysisSettlement {
        match self {
            Self::Projection(result) => ProtocolAnalysisSettlement::of(result),
            Self::Realizability(result) => ProtocolAnalysisSettlement::of(result),
        }
    }

    /// The result's FSpec FR-352 protocol-analysis record: its key, its
    /// settlement and, for a refutation, its counterexample's FR-351 record
    /// (ADR-036 PA-24). [`ProtocolAnalysisRecord::to_bytes`] writes it as
    /// `native-run-result/2`.
    ///
    /// # Errors
    ///
    /// [`ProtocolRecordError`] when the record breaks a rule of FSpec
    /// FR-352, which no settled result does.
    pub fn record(&self) -> Result<ProtocolAnalysisRecord, ProtocolRecordError> {
        let settlement = self.settlement();
        let key = match self {
            Self::Projection(result) => &result.key,
            Self::Realizability(result) => &result.key,
        };
        ProtocolAnalysisRecord::new(key.clone(), &settlement, self.separating_witness())
    }

    fn separating_witness(&self) -> Option<&fsl_replay::SeparatingWitnessRecord> {
        match self {
            Self::Projection(result) => match &result.outcome {
                AnalysisOutcome::Refuted(found) => Some(&found.separating_witness),
                _ => None,
            },
            Self::Realizability(result) => match &result.outcome {
                AnalysisOutcome::Refuted(found) => Some(found.separating_witness()),
                _ => None,
            },
        }
    }
}

fn invalid(cause: &'static str) -> EngineReport {
    EngineReport::Refused(Refusal::Declined(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(Code::InvalidRuntimeInput),
        CatalogCode::new("invalid_runtime_input", cause),
    ))
}

fn found(artifact: ProtocolAnalysisArtifact) -> EngineReport {
    EngineReport::ProtocolAnalysis(Box::new(artifact))
}

/// Retain one canonical item record across admission, search and final projection.
#[implements("FR-621-AC-37")]
fn accounted<E>(
    index: RequestIndex,
    run: impl FnOnce(
        &mut dyn FnMut(fsl_replay::protocol_analysis::RunBudget),
    ) -> Result<EngineReport, E>,
) -> Result<EngineReport, E> {
    let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
        index,
        fsl_replay::outcome::accounting::AccountingSettlement::Result,
    );
    let report = run(&mut |budget| {
        crate::analyze::accounting::update(&mut accounting, |record| {
            record.set_limit("max_states", budget.exploration.max_states)?;
            record.set_limit("max_transitions", budget.exploration.max_transitions)
        });
    })?;
    if let EngineReport::ProtocolAnalysis(artifact) = &report {
        let stop = match artifact.as_ref() {
            ProtocolAnalysisArtifact::Projection(result) => match &result.outcome {
                AnalysisOutcome::Failed(stop) => Some(stop),
                _ => None,
            },
            ProtocolAnalysisArtifact::Realizability(result) => match &result.outcome {
                AnalysisOutcome::Failed(stop) => Some(stop),
                _ => None,
            },
        };
        if let Some(stop) = stop {
            crate::analyze::accounting::update(&mut accounting, |record| {
                if matches!(
                    stop.limit,
                    fsl_replay::ModelCheckLimit::EvaluationMeter { .. }
                ) {
                    return Ok(());
                }
                record.set_limit(stop.limit.as_str(), stop.value)?;
                record.mark_reached(stop.limit.as_str())
            });
        }
    }
    Ok(report.with_accounting(accounting))
}

/// The `local-projection` item at `index` that projects `package`'s protocol
/// as `request` asks (FR-570). A request the engine refuses for an absent
/// key member, an unknown profile or role is `declined` `invalid-input`; a
/// read the package refuses is `failed`.
#[implements("FR-276-AC-7")]
pub fn projection_item<'a>(
    index: RequestIndex,
    package: &'a CheckedPackageV2,
    request: ProjectionRequest,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::LocalProjection,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel| match accounted(index, |capture| {
            Ok::<_, core::convert::Infallible>(
                match super::project::project_accounted(package, request, cancel, capture) {
                    Ok(result) => found(ProtocolAnalysisArtifact::Projection(Box::new(result))),
                    Err(ProjectionRefusal::Cancelled(source)) => {
                        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled {
                            source,
                        }))
                    }
                    Err(ProjectionRefusal::Missing(_)) => invalid("missing-member"),
                    Err(
                        ProjectionRefusal::InvalidProfile(_) | ProjectionRefusal::UnknownRole(_),
                    ) => invalid("invalid-value"),
                    Err(
                        ProjectionRefusal::View(_)
                        | ProjectionRefusal::Premises(_)
                        | ProjectionRefusal::Inconsistent(_)
                        | ProjectionRefusal::Structure(_),
                    ) => invariant_report(),
                },
            )
        }) {
            Ok(report) => report,
            Err(never) => match never {},
        },
    )
}

/// Like [`projection_item`], owning the admitted package for request-path
/// callers that emit and admit it during the analysis operation.
#[implements("FR-276-AC-7")]
pub(crate) fn projection_item_owned<'a>(
    index: RequestIndex,
    package: Box<CheckedPackageV2>,
    request: ProjectionRequest,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        index,
        Capability::LocalProjection,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel| match accounted(index, |capture| {
            Ok::<_, core::convert::Infallible>(
                match super::project::project_accounted(&package, request, cancel, capture) {
                    Ok(result) => found(ProtocolAnalysisArtifact::Projection(Box::new(result))),
                    Err(ProjectionRefusal::Cancelled(source)) => {
                        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled {
                            source,
                        }))
                    }
                    Err(ProjectionRefusal::Missing(_)) => invalid("missing-member"),
                    Err(
                        ProjectionRefusal::InvalidProfile(_) | ProjectionRefusal::UnknownRole(_),
                    ) => invalid("invalid-value"),
                    Err(
                        ProjectionRefusal::View(_)
                        | ProjectionRefusal::Premises(_)
                        | ProjectionRefusal::Inconsistent(_)
                        | ProjectionRefusal::Structure(_),
                    ) => invariant_report(),
                },
            )
        }) {
            Ok(report) => report,
            Err(never) => match never {},
        },
    )
}

/// The `realizability` item at `index` that decides `package`'s protocol as
/// `request` asks (FR-571). Refusals settle as for [`projection_item`]; a
/// run limit or the evaluation meter that stops the arena is the result's
/// own `failed` outcome, naming the limit and its value.
#[implements("FR-276-AC-7")]
pub fn realizability_item<'a>(
    index: RequestIndex,
    package: &'a CheckedPackageV2,
    request: RealizabilityRequest<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::Realizability,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_admission| {
            accounted(index, |capture| {
                Ok(
                    match super::realize::realize_accounted(
                        package,
                        request,
                        cancel,
                        capture,
                        output_admission,
                    ) {
                        Ok(result) => {
                            found(ProtocolAnalysisArtifact::Realizability(Box::new(result)))
                        }
                        Err(RealizabilityRefusal::Comparison(error)) => {
                            return Err(crate::analyze::AnalyzeRefusal::ProtocolComparison(error))
                        }
                        Err(RealizabilityRefusal::Cancelled(source)) => {
                            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled {
                                source,
                            }))
                        }
                        Err(RealizabilityRefusal::Missing(_)) => invalid("missing-member"),
                        Err(
                            RealizabilityRefusal::InvalidProfile(_)
                            | RealizabilityRefusal::PremiseFact(_),
                        ) => invalid("invalid-value"),
                        // FSpec FR-785-AC-3: a refused capacity binding.
                        Err(RealizabilityRefusal::Protocol(ProtocolRefusal::Capacity(refusal))) => {
                            invalid(refusal.cause())
                        }
                        Err(
                            RealizabilityRefusal::View(_)
                            | RealizabilityRefusal::Premises(_)
                            | RealizabilityRefusal::Admission(_)
                            | RealizabilityRefusal::Protocol(_)
                            | RealizabilityRefusal::UnnamedNode(_)
                            | RealizabilityRefusal::Stopped(_),
                        ) => invariant_report(),
                    },
                )
            })
        },
    )
}

/// Like [`realizability_item`], owning the admitted package for request-path
/// callers that emit and admit it during the analysis operation.
#[implements("FR-276-AC-7")]
pub(crate) fn realizability_item_owned<'a>(
    index: RequestIndex,
    package: Box<CheckedPackageV2>,
    request: RealizabilityRequest<'a>,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::Realizability,
        Some(DeclarationFamily::Protocol),
        Mode::Unbounded,
        BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_admission| {
            accounted(index, |capture| {
                Ok(
                    match super::realize::realize_accounted(
                        &package,
                        request,
                        cancel,
                        capture,
                        output_admission,
                    ) {
                        Ok(result) => {
                            found(ProtocolAnalysisArtifact::Realizability(Box::new(result)))
                        }
                        Err(RealizabilityRefusal::Comparison(error)) => {
                            return Err(crate::analyze::AnalyzeRefusal::ProtocolComparison(error))
                        }
                        Err(RealizabilityRefusal::Cancelled(source)) => {
                            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled {
                                source,
                            }))
                        }
                        Err(RealizabilityRefusal::Missing(_)) => invalid("missing-member"),
                        Err(
                            RealizabilityRefusal::InvalidProfile(_)
                            | RealizabilityRefusal::PremiseFact(_),
                        ) => invalid("invalid-value"),
                        Err(RealizabilityRefusal::Protocol(ProtocolRefusal::Capacity(refusal))) => {
                            invalid(refusal.cause())
                        }
                        Err(
                            RealizabilityRefusal::View(_)
                            | RealizabilityRefusal::Premises(_)
                            | RealizabilityRefusal::Admission(_)
                            | RealizabilityRefusal::Protocol(_)
                            | RealizabilityRefusal::UnnamedNode(_)
                            | RealizabilityRefusal::Stopped(_),
                        ) => invariant_report(),
                    },
                )
            })
        },
    )
}

/// Settle the engine's result as the item's FR-331 terminal record by the
/// FR-573 map; the record carries the result.
pub(crate) fn settle(
    artifact: ProtocolAnalysisArtifact,
    index: RequestIndex,
    backend: BackendId,
) -> (TerminalRecord, ProtocolAnalysisArtifact) {
    let key = match &artifact {
        ProtocolAnalysisArtifact::Projection(result) => &result.key,
        ProtocolAnalysisArtifact::Realizability(result) => &result.key,
    };
    (
        TerminalRecord::of_protocol_analysis(
            index,
            backend,
            artifact.settlement().value,
            Some(key.clone()),
            artifact
                .separating_witness()
                .map(|witness| witness.value_path.clone()),
        ),
        artifact,
    )
}

/// Builds the protocol-analysis runtime-invariant report.
fn invariant_report() -> crate::analyze::EngineReport {
    crate::analyze::EngineReport::Refused(crate::analyze::Refusal::Failed(
        filament_semantic_value::catalog::CatalogCode::new(
            "runtime_invariant",
            "established-invariant-broken",
        ),
    ))
}

#[cfg(test)]
mod tests {
    use super::finite_replay_limits;
    use crate::analyze::{AnalyzeLimits, DeadlineSupply};
    use fsl_eval::simulation::model::ExpansionLimits;
    use ix_trace_rs::trace;

    #[trace("FR-255-AC-63")]
    #[test]
    fn a_supplied_trace_replay_runs_under_the_callers_five_subject_limits() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.subject.meter.work_units = 7;
        limits.subject.observation.document_bytes = 11;
        limits.subject.normalization.declaration_records = 13;
        limits.subject.expansion = ExpansionLimits { max_candidates: 17 };
        limits.subject.emit = fsl_package_base::EmitLimits::new(19).with_read(limits.read);

        let selected = finite_replay_limits(limits).subject;

        assert_eq!(selected.meter.work_units, 7);
        assert_eq!(selected.observation.document_bytes, 11);
        assert_eq!(selected.normalization.declaration_records, 13);
        assert_eq!(selected.expansion.max_candidates, 17);
        assert_eq!(selected.emit.output_bytes, 19);
        assert_eq!(selected, limits.subject);
    }
}
