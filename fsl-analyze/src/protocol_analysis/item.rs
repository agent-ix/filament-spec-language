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
use fsl_engine_protocol::protocol_analysis::finite_replay::FiniteReplayEvaluationError;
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
    AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SourceProvision, SubjectBinding,
};

/// Select the finite replay engine's domain limits from the wider analyze
/// request at the adapter boundary.
#[implements("FR-255-AC-63")]
pub(crate) fn finite_replay_limits(
    limits: AnalyzeLimits,
) -> super::finite_replay::FiniteReplayLimits {
    super::finite_replay::FiniteReplayLimits {
        model_check: limits.engines.temporal_item().limits,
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
#[implements("FR-1051-AC-43")]
#[implements("FR-941-AC-14", "FR-941-AC-15", "FR-941-AC-16")]
fn finite_replay_report_fault(
    error: super::finite_replay::ReplayFault<fsl_replay::ModelCheckSettlementError>,
) -> EngineReport {
    use super::finite_replay::ReplayFault;
    use fsl_eval::simulation::ExpansionLimit;
    use fsl_replay::ModelCheckLimit;
    let reached = |limit, value| {
        EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
            limit,
            value,
            required: None,
        }))
    };
    match error {
        ReplayFault::Accounting(stop) => reached(
            ModelCheckLimit::EvaluationMeter {
                counter: stop.limit_kind,
            },
            stop.limit,
        ),
        ReplayFault::ExpansionLimit { limit, bound } => reached(
            match limit {
                ExpansionLimit::EvaluationMeter(counter) => {
                    ModelCheckLimit::EvaluationMeter { counter }
                }
                ExpansionLimit::MaxCandidates => ModelCheckLimit::MaxCandidates,
            },
            bound,
        ),
        ReplayFault::Cancelled(source) => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled { source }))
        }
        ReplayFault::PackageUse(failure) => EngineReport::Refused(Refusal::ReferenceOutput(
            Box::new(fsl_replay::ReferenceOutputError::UseSource(failure)),
        )),
        ReplayFault::PackageClause(error) => package_clause_failure(*error),
        ReplayFault::RequirementProvenance(error) => {
            EngineReport::Refused(Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                [("fact".to_owned(), serde_json::json!(error.to_string()))].into_iter().collect(),
            ))
        }
        ReplayFault::AmbiguousRequirementOwner => EngineReport::Refused(
            Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                [("fact".to_owned(), serde_json::json!("ambiguous_protocol_requirement_owner"))].into_iter().collect(),
            ),
        ),
        ReplayFault::RequirementPreparation(error) => {
            EngineReport::Refused(required_preparation_refusal(&error))
        }
        ReplayFault::Admission(failure) => {
            if let fsl_semantics::model::observation::AdmissionFailure::Refused(record)
            | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) =
                failure.as_ref()
            {
                if record.catalog == fsl_foundation::diagnostic::ALLOCATION_FAILED {
                    return crate::analyze::document::effect_decision::allocation_report(record);
                }
            }
            EngineReport::Refused(crate::analyze::admission(&failure))
        }
        ReplayFault::Stopped(stop) => {
            EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
        ReplayFault::Identity(error) => EngineReport::Refused(Refusal::Identity(error)),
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

fn required_preparation_refusal(error: &fsl_replay::NativeProtocolPrefixRefusal) -> Refusal {
    use fsl_replay::NativeProtocolPrefixRefusal as Stop;
    use super::recording::RecordingRefusal;
    if let Some((setting, amount, consumed, bound, locus)) = RecordingRefusal::native_prefix_limit(error) {
        let mut detail = serde_json::Map::from_iter([
            ("kind".to_owned(), serde_json::json!(setting.kind().catalog_cause())),
            ("setting".to_owned(), serde_json::json!(setting.name())),
            ("actual".to_owned(), serde_json::json!(amount)),
            ("consumed".to_owned(), serde_json::json!(consumed)),
            ("bound".to_owned(), serde_json::json!(bound)),
        ]);
        if let Some(locus) = locus {
            detail.insert("native_form".to_owned(), serde_json::json!(locus.form));
        }
        return Refusal::declined_with_detail(
            fsl_replay::ProofRefusalCause::Refused,
            fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
            RecordingRefusal::native_prefix_code(error),
            detail,
        );
    }
    match error {
        Stop::Cancelled(source) => Refusal::Incomplete(IncompleteCause::Cancelled { source: *source }),
        Stop::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )) => Refusal::Allocation { requested: *requested, location: None },
        _ => Refusal::Failed(RecordingRefusal::native_prefix_code(error)),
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
    use fsl_eval::simulation::model::PendingClauseForm;
    use fsl_semantics::check::PackageClauseRefusal;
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
        ) => EngineReport::Refused(package_clause_limit_refusal(&limit)),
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

pub(super) fn package_clause_limit_refusal(
    limit: &fsl_foundation::diagnostic::LimitExceeded,
) -> Refusal {
    use filament_semantic_value::catalog::CatalogCoded;
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};

    crate::analyze::admission(&AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
        catalog: limit.catalog_code(),
        fields: limit.catalog_fields().unwrap_or_default(),
        path: Vec::new(),
        kernel: None,
    })))
}

/// A denied or malformed trace never enters native work or requires a
/// diagnostic grant. Preserve strict reader pointers and typed budget stops.
#[implements(
    "FR-941-AC-10",
    "FR-941-AC-11",
    "FR-941-AC-12",
    "FR-941-AC-13",
    "FR-941-AC-15"
)]
fn unread_trace_item<'a>(
    index: RequestIndex,
    failure: fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError,
) -> AnalyzeItem<'a> {
    use super::finite_replay::{FiniteReplayReport, ReplayFault};
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_, _, _, _, _| {
            Ok(match failure {
                fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError::Defect(defect) => {
                    EngineReport::FiniteReplay(Box::new(FiniteReplayReport::Declined {
                        cause: defect.cause(),
                        position: defect.position(),
                        related: None,
                        path: Some(defect.path().to_owned()).filter(|path| !path.is_empty()),
                    }))
                }
                fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError::Accounting(stop) => {
                    finite_replay_report_fault(ReplayFault::Accounting(stop))
                }
                fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError::Cancelled(source) => {
                    finite_replay_report_fault(ReplayFault::Cancelled(source))
                }
                fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError::Broken => finite_replay_fault(),
            })
        },
    )
}

/// Construct the analyzer item and retain document/output responsibilities
/// in this adapter while the protocol engine replays its typed trace.
#[implements("FSpec-FR-520-AC-11", "FR-620-AC-22")]
#[implements("FR-941-AC-14", "FR-941-AC-15", "FR-941-AC-16")]
pub(crate) fn finite_replay_item<'a>(
    index: RequestIndex,
    analysis: &crate::analyze::RunInput<'a>,
    binding: &'a SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    protocol: &'a filament_checked::model::protocol::CheckedProtocol,
    trace: Result<
        super::finite_replay::FundedTrace,
        fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError,
    >,
) -> AnalyzeItem<'a> {
    let trace = match trace {
        Ok(trace) => trace,
        Err(failure) => return unread_trace_item(index, failure),
    };
    let (package, input) = (analysis.package, &analysis.model);
    let invocation = analysis.invocation.clone();
    let source_observation = analysis.source_observation.clone();
    let input = input.clone();
    let engine_limits = finite_replay_limits(limits);
    let diagnostics = crate::analyze::diagnostics::requires_grant(&input, protocol.name(), &[]);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let materializer = FiniteReplayMaterializer {
                package,
                binding,
                limits: &limits,
                provision,
                backend: super::manifest::BACKEND_ID,
                invocation: invocation.as_ref(),
                source_observation: source_observation.as_ref(),
            };
            let subject = super::finite_replay::ReplaySubject {
                package,
                input: &input,
                binding,
                limits: &engine_limits,
                protocol,
            };
            let run = super::finite_replay::Run {
                binding,
                limits: &engine_limits,
                protocol,
                subject: &subject,
            };
            match super::finite_replay::replay_trace(
                &run,
                &trace,
                output_owner,
                cancel,
                &super::finite_replay::FiniteReplayAcquisition::Source(&materializer),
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
#[implements("FR-941-AC-14", "FR-941-AC-15", "FR-941-AC-16")]
pub(crate) fn package_finite_replay_item<'a: 'b, 'b>(
    index: RequestIndex,
    run: impl FnOnce() -> super::finite_replay::PackageFiniteReplay<'a, 'b>,
    adapter_limits: AnalyzeLimits,
    protocol: String,
    trace: Result<
        super::finite_replay::FundedTrace,
        fsl_engine_protocol::protocol_analysis::finite_replay::TraceReadError,
    >,
) -> AnalyzeItem<'b> {
    let trace = match trace {
        Ok(trace) => trace,
        Err(failure) => return unread_trace_item(index, failure),
    };
    let run = run();
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let no_letters = crate::analyze::NoLetters;
            let materializer = PackageFiniteReplayMaterializer {
                bytes: run.bytes,
                binding: run.binding,
                limits: &adapter_limits,
                supply: run.supply,
                invocation: run.invocation.as_ref(),
                source_observation: run.source_observation.as_ref(),
            };
            match super::finite_replay::package_replay_trace(
                &run,
                &protocol,
                &trace,
                output_owner,
                cancel,
                &super::finite_replay::FiniteReplayAcquisition::Package(&materializer),
                &no_letters,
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
    pub(crate) binding: &'a SubjectBinding<'a>,
    pub(crate) limits: &'a AnalyzeLimits,
    pub(crate) provision: &'a SourceProvision,
    pub(crate) backend: &'static str,
    pub(crate) invocation: Option<&'a filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<&'a fsl_semantics::model::observation::DocumentRef>,
}

type FiniteReplayProjection = Result<
    Result<
        (
            Result<fsl_eval::temporal::TemporalOutcome, fsl_eval::temporal::TemporalRefusal>,
            Option<(u64, fsl_replay::UndefinedLocus)>,
        ),
        fsl_eval::simulation::ExpansionStop,
    >,
    FiniteReplayEvaluationError,
>;

/// Project the native result only after the engine checks its consuming letters.
#[implements("FR-941-AC-4")]
pub(super) fn finite_replay_evaluation(
    evaluated: Result<fsl_replay::ProtocolTraceEnd, fsl_replay::ReplayRefusal>,
) -> FiniteReplayProjection {
    match evaluated.map_err(|_| FiniteReplayEvaluationError::NativeReplayRefused)? {
        fsl_replay::ProtocolTraceEnd::Evaluated(run) => Ok(Ok((run.outcome, run.undefined))),
        fsl_replay::ProtocolTraceEnd::Stopped(stop) => Ok(Err(stop)),
    }
}

/// Package-route materializer. The caller's original bytes and limits stay in
/// the adapter; the protocol engine provides only its typed replay result.
pub(crate) struct PackageFiniteReplayMaterializer<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) binding: &'a SubjectBinding<'a>,
    pub(crate) limits: &'a AnalyzeLimits,
    pub(crate) supply: fsl_replay::HandoffSupply<'a>,
    pub(crate) invocation: Option<&'a filament_semantic_value::value_path::InvocationDocumentRef>,
    pub(crate) source_observation: Option<&'a fsl_semantics::model::observation::DocumentRef>,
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
            record.set_limit("max_states", budget.max_states)?;
            record.set_limit("max_transitions", budget.max_transitions)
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
