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
use fsl_engine_protocol::protocol_analysis::finite_replay::{
    FiniteReplayEvaluationError, SuppliedTrace, TraceReadError,
};
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_foundation::{BackendId, Code, RequestIndex};
use fsl_replay::IncompleteCause;
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::manifest::BACKEND_ID;
use crate::analyze::{
    AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SourceProvision, SubjectBinding,
};

mod native_analysis;
pub use fsl_replay::settle::protocol_analysis::ProtocolAnalysisArtifact;
pub use native_analysis::{projection_item, realizability_item};
pub(crate) use native_analysis::{projection_item_owned, realizability_item_owned};

/// Select the finite replay engine's domain limits from the wider analyze
/// request at the adapter boundary.
#[implements("FR-255-AC-63")]
pub(crate) fn finite_replay_limits(
    limits: AnalyzeLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<super::finite_replay::FiniteReplayLimits, filament_exact::Stop> {
    Ok(super::finite_replay::FiniteReplayLimits {
        model_check: limits.engines.temporal_item().limits,
        subject: limits.subject,
        replay: limits.replay,
        derived_target: crate::analyze::derived_target(bounds, storage)?,
    })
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
        ReplayFault::ExpansionLimit {
            limit: ExpansionLimit::MaxCandidates,
            bound,
        } => reached(ModelCheckLimit::MaxCandidates, bound),
        ReplayFault::ExpansionLimit {
            limit: ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_),
            ..
        } => EngineReport::Refused(Refusal::Incomplete(IncompleteCause::ResourceExhausted)),
        ReplayFault::Cancelled(source) => {
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::Cancelled { source }))
        }
        ReplayFault::Kernel(stop) => {
            EngineReport::Refused(crate::analyze::items::kernel_stop_refusal(stop))
        }
        ReplayFault::Incomplete(record) => {
            EngineReport::Refused(Refusal::Incomplete(crate::analyze::stop_cause(&record)))
        }
        ReplayFault::PackageUse(failure) => EngineReport::Refused(Refusal::ReferenceOutput(
            Box::new(fsl_replay::ReferenceOutputError::UseSource(failure)),
        )),
        ReplayFault::PackageClause(error) => package_clause_failure(*error),
        ReplayFault::RequirementProvenance(error) => {
            EngineReport::Refused(Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                [("fact".to_owned(), serde_json::json!(error.to_string()))]
                    .into_iter()
                    .collect(),
            ))
        }
        ReplayFault::AmbiguousRequirementOwner => {
            EngineReport::Refused(Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                [(
                    "fact".to_owned(),
                    serde_json::json!("ambiguous_protocol_requirement_owner"),
                )]
                .into_iter()
                .collect(),
            ))
        }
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
    use super::recording::RecordingRefusal;
    use fsl_replay::NativeProtocolPrefixRefusal as Stop;
    if let Some((setting, amount, locus)) = RecordingRefusal::native_prefix_limit(error) {
        let mut detail = serde_json::Map::from_iter([
            (
                "kind".to_owned(),
                serde_json::json!(setting.kind().catalog_cause()),
            ),
            ("setting".to_owned(), serde_json::json!(setting.name())),
            ("actual".to_owned(), serde_json::json!(amount)),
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
        Stop::Stopped { stop, .. } => kernel_stop_refusal_borrowed(stop),
        Stop::Key(fsl_eval::simulation::model::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        )) => Refusal::Allocation {
            requested: *requested,
            location: None,
        },
        _ => Refusal::Failed(RecordingRefusal::native_prefix_code(error)),
    }
}

/// Project a borrowed native stop without cloning its non-Clone kernel payload.
fn kernel_stop_refusal_borrowed(stop: &filament_exact::Stop) -> Refusal {
    use filament_exact::{PhysicalStop, Stop};
    use fsl_replay::IncompleteCause;

    match stop {
        Stop::Cancelled {
            cause: filament_exact::CancelCause::Deadline,
        } => Refusal::Incomplete(IncompleteCause::TimedOut),
        Stop::Cancelled { cause } => {
            Refusal::Incomplete(IncompleteCause::Cancelled { source: *cause })
        }
        Stop::ValueLimit { .. } | Stop::Physical(PhysicalStop::WorkspaceLimit { .. }) => {
            Refusal::Incomplete(IncompleteCause::ResourceExhausted)
        }
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => Refusal::Allocation {
            requested: *requested_bytes,
            location: None,
        },
        Stop::Physical(PhysicalStop::Capacity { .. }) | Stop::Semantic(_) => {
            Refusal::Failed(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken",
            ))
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
    use fsl_eval::simulation::model::PendingClauseForm;
    use fsl_semantics::source::PackageClauseRefusal;
    match error {
        PendingClauseForm::Use(error) => EngineReport::Refused(Refusal::ReferenceOutput(Box::new(
            fsl_replay::ReferenceOutputError::UseForm(Box::new(error)),
        ))),
        PendingClauseForm::ReferenceExecutionUnavailable => {
            EngineReport::Refused(Refusal::ReferenceOutput(Box::new(
                fsl_replay::ReferenceOutputError::BudgetUnavailable,
            )))
        }
        PendingClauseForm::Read(fsl_package::BareClauseRefusal::Pending { fact, node }) => {
            let mut detail = serde_json::Map::new();
            detail.insert("fact".to_owned(), serde_json::json!(fact));
            detail.insert("node".to_owned(), serde_json::json!(node));
            EngineReport::Refused(Refusal::unsupported_with_detail(
                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                detail,
            ))
        }
        PendingClauseForm::Read(fsl_package::BareClauseRefusal::Stopped(stop))
        | PendingClauseForm::Build(PackageClauseRefusal::Stopped(stop))
        | PendingClauseForm::Build(PackageClauseRefusal::Domains(
            fsl_semantics::family::ClassifyFailure::Stopped(stop),
        )) => {
            EngineReport::Refused(crate::analyze::items::kernel_stop_refusal(stop))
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
fn unread_trace_item<'a>(index: RequestIndex, failure: TraceReadError) -> AnalyzeItem<'a> {
    use super::finite_replay::{FiniteReplayReport, ReplayFault};
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |_, _, _, _, _| {
            Ok(match failure {
                TraceReadError::Defect(defect) => {
                    EngineReport::FiniteReplay(Box::new(FiniteReplayReport::Declined {
                        cause: defect.cause(),
                        position: defect.position(),
                        related: None,
                        path: Some(defect.path().to_owned()).filter(|path| !path.is_empty()),
                    }))
                }
                TraceReadError::Stopped(stop) => {
                    finite_replay_report_fault(ReplayFault::Kernel(stop))
                }
                TraceReadError::Cancelled(source) => {
                    finite_replay_report_fault(ReplayFault::Cancelled(source))
                }
                TraceReadError::Broken => finite_replay_fault(),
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
    trace: Result<SuppliedTrace, TraceReadError>,
) -> AnalyzeItem<'a> {
    let trace = match trace {
        Ok(trace) => trace,
        Err(failure) => return unread_trace_item(index, failure),
    };
    let (package, input) = (analysis.package, &analysis.model);
    let invocation = analysis.invocation.clone();
    let source_observation = analysis.source_observation.clone();
    let input = input.clone();
    let diagnostics = crate::analyze::diagnostics::requires_grant(&input, protocol.name(), &[]);
    AnalyzeItem::new_with_output_admission(
        index,
        Capability::FiniteReplay,
        Some(DeclarationFamily::Protocol),
        Mode::Bounded,
        super::manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let engine_limits = match finite_replay_limits(limits, exec.bounds(), exec.builder()) {
                Ok(limits) => limits,
                Err(stop) => {
                    return Ok(finite_replay_report_fault(
                        super::finite_replay::ReplayFault::Kernel(stop),
                    ));
                }
            };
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
                &mut exec,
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
    trace: Result<SuppliedTrace, TraceReadError>,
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
            let root = adapter_limits.route_root(cancel);
            let mut exec = root.exec();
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
                &mut exec,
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

#[cfg(test)]
mod tests {
    use super::finite_replay_limits;
    use crate::analyze::{AnalyzeLimits, DeadlineSupply};
    use fsl_eval::simulation::model::ExpansionLimits;
    use ix_trace_rs::trace;

    #[trace("FR-255-AC-63")]
    #[test]
    fn a_supplied_trace_replay_runs_under_the_callers_four_subject_limits() {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.subject.observation.document_bytes = 11;
        limits.subject.normalization.declaration_records = 13;
        limits.subject.expansion = ExpansionLimits { max_candidates: 17 };
        limits.subject.emit = fsl_package_base::EmitLimits::new(19).with_read(limits.read);

        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let selected = finite_replay_limits(limits, fixture.bounds(), fixture.storage())
            .unwrap()
            .subject;

        assert_eq!(selected.observation.document_bytes, 11);
        assert_eq!(selected.normalization.declaration_records, 13);
        assert_eq!(selected.expansion.max_candidates, 17);
        assert_eq!(selected.emit.output_bytes, 19);
        assert_eq!(selected, limits.subject);
    }
}
