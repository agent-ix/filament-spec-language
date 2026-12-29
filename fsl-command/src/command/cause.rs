// SPDX-License-Identifier: AGPL-3.0-or-later
//! Preserve each typed command cause and its original diagnostic fields.

use super::{package_read_limit_details, recording_read_code, RunCause, RunError};
use fsl_foundation::Code;
use fsl_replay::OutcomeLocus;
use ix_trace_rs::implements;

pub(super) fn i2_read_stop_record(
    refusal: &fsl_replay::spine::RunRefusal,
) -> Option<&fsl_foundation::stop_record::StopRecord> {
    match refusal {
        fsl_replay::spine::RunRefusal::Stopped(record)
            if record.setting == Some("i2.read_storage_bytes") =>
        {
            Some(record)
        }
        _ => None,
    }
}

pub(super) fn i2_read_stop_details(
    refusal: &fsl_replay::spine::RunRefusal,
) -> Option<serde_json::Map<String, serde_json::Value>> {
    use filament_exact::Needed;
    use fsl_foundation::stop_record::StopUnit;

    let record = i2_read_stop_record(refusal)?;
    let mut fields = serde_json::Map::from_iter([(
        "kind".to_owned(),
        serde_json::Value::String("input-bytes-exceeded".to_owned()),
    )]);
    if let Some(setting) = record.setting {
        fields.insert(
            "setting".to_owned(),
            serde_json::Value::String(setting.to_owned()),
        );
    }
    if let Some(bound) = record.bound {
        fields.insert(
            "bound".to_owned(),
            serde_json::Value::String(bound.to_string()),
        );
    }
    if let Some(needed) = record.needed {
        if needed.unit == StopUnit::Bytes {
            let actual = match needed.amount {
                Needed::Exact(amount) | Needed::AtLeast(amount) => amount.to_string(),
                Needed::Unrepresentable => "unrepresentable".to_owned(),
            };
            fields.insert("actual".to_owned(), serde_json::Value::String(actual));
        }
    }
    Some(fields)
}

#[implements("FR-1012-AC-19")]
pub(super) fn plan_predicate_catalog(
    original: &fsl_eval::simulation::model::SharedClauseOutcome,
) -> filament_semantic_value::catalog::CatalogCode {
    use filament_semantic_value::catalog::CatalogCode;
    use fsl_eval::simulation::model::ClauseOutcome;
    match &**original {
        ClauseOutcome::KernelRefused(refusal) => refusal.code().zip(refusal.cause()).map_or(
            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
            |(code, cause)| CatalogCode::new(code, cause),
        ),
        ClauseOutcome::FamilyRefused(code) | ClauseOutcome::Stopped(code) => *code,
        ClauseOutcome::KernelStopped(stop) => {
            let (code, cause) = fsl_replay_base::shared_wire::diagnostic::stop_catalog(stop);
            filament_semantic_value::catalog::CatalogCode::new(code.as_str(), cause)
        }
        _ => CatalogCode::new("runtime_invariant", "established-invariant-broken"),
    }
}

impl RunCause {
    /// Publish the caller's first stop when the child admission clock expires.
    #[implements("FR-296-AC-9", "FR-961-AC-5")]
    pub(super) fn retain_required_call_stop(&mut self, first: filament_exact::CancelCause) {
        use filament_exact::{CancelCause, Stop};
        use fsl_foundation::stop_record::interruption;
        use fsl_replay::spine::RunRefusal;

        match self {
            Self::InputCancelled { cause, .. } if *cause == CancelCause::Deadline => {
                *cause = first;
            }
            Self::SpineRun(refusal)
                if refusal.cancel_cause() == Some(CancelCause::Deadline)
                    || matches!(refusal.as_ref(), RunRefusal::Stopped(record)
                    if interruption(record) == Some(CancelCause::Deadline)) =>
            {
                **refusal = RunRefusal::Cancelled(first);
            }
            Self::NativeStop(Stop::Cancelled {
                cause: CancelCause::Deadline,
            })
            | Self::PackageReadStopped {
                stop:
                    Stop::Cancelled {
                        cause: CancelCause::Deadline,
                    },
                ..
            } => {
                *self = Self::SpineRun(Box::new(RunRefusal::Cancelled(first)));
            }
            _ => {}
        }
    }

    #[implements("FR-1012-AC-19")]
    pub(super) fn plan_timed_predicate_catalog(
        &self,
    ) -> Option<filament_semantic_value::catalog::CatalogCode> {
        let Self::PlanTimedPredicate(original) = self else {
            return None;
        };
        Some(plan_predicate_catalog(original))
    }

    #[implements("FR-1012-AC-19")]
    pub(super) fn plan_timed_predicate_details(
        &self,
    ) -> Option<serde_json::Map<String, serde_json::Value>> {
        use fsl_eval::simulation::model::ClauseOutcome;
        let Self::PlanTimedPredicate(original) = self else {
            return None;
        };
        let refusal = match &**original {
            ClauseOutcome::KernelRefused(refusal) => refusal,
            ClauseOutcome::KernelStopped(stop) => {
                return Some(super::stop_record_details(stop));
            }
            _ => return None,
        };
        // The details are spelled under the fixed writer context; a refusal
        // whose operands that context cannot spell is written without them.
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let record = fsl_foundation::diagnostic::kernel_refusal_record(
            refusal,
            None,
            &fsl_foundation::diagnostic::Spelling::new(bounds, storage),
        )
        .ok()
        .flatten()?;
        Some(
            record
                .fields()
                .iter()
                .map(|(name, value)| ((*name).to_owned(), serde_json::Value::String(value.clone())))
                .collect(),
        )
    }

    #[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
    pub(super) fn plan_transition_catalog(
        &self,
    ) -> Option<filament_semantic_value::catalog::CatalogCode> {
        use fsl_foundation::budget::{identity_code, transition_code};
        match self {
            Self::PlanTransition(original) => Some(transition_code(original)),
            Self::PlanTransitionIdentity(original) => Some(identity_code(original)),
            _ => None,
        }
    }

    #[implements("FR-259-AC-7", "FSpec-FR-331-AC-84")]
    pub(super) fn plan_transition_details(
        &self,
    ) -> serde_json::Result<Option<serde_json::Map<String, serde_json::Value>>> {
        use fsl_foundation::budget::{identity_details, transition_details};
        let details = match self {
            Self::PlanTransition(original) => {
                let details = transition_details(original)
                    .map_err(<serde_json::Error as serde::ser::Error>::custom)?;
                serde_json::to_value(details)?
            }
            Self::PlanTransitionIdentity(original) => {
                serde_json::to_value(identity_details(original))?
            }
            _ => return Ok(None),
        };
        match details {
            serde_json::Value::Object(fields) => Ok(Some(fields)),
            _ => Err(<serde_json::Error as serde::ser::Error>::custom(
                "native transition details are an object",
            )),
        }
    }

    // The boxed `#[source]` payloads are `Pin<Box<T>>`, not `Box<T>`: `Box<T>`
    // is itself an `Error`, so `source()` would yield the box. `Pin<Box<T>>`
    // is not, so `source()` yields the `T` that callers downcast to.
    pub(super) fn clause_output(
        error: impl Into<Box<fsl_replay::spine::NativeRunResultError>>,
    ) -> Self {
        Self::ClauseOutput(Box::into_pin(error.into()))
    }

    /// The codec failure a clause-output cause retains, when that is its source.
    pub(super) fn codec_failure(&self) -> Option<&fsl_replay::CauseCodecError> {
        match self {
            Self::ClauseOutput(source) => match &**source {
                fsl_replay::spine::NativeRunResultError::Witness(original) => Some(original),
                _ => None,
            },
            _ => None,
        }
    }

    /// FR-1047: the `details` of a missing-members or format refusal.
    pub(super) fn request_details(&self) -> Option<serde_json::Map<String, serde_json::Value>> {
        match self {
            Self::MissingMembers { missing, .. } => Some(serde_json::Map::from_iter([(
                "missing".to_owned(),
                serde_json::Value::Array(missing.clone()),
            )])),
            Self::FormatNotRead { accepted, .. } => Some(serde_json::Map::from_iter([
                (
                    "path".to_owned(),
                    serde_json::Value::String("/format".to_owned()),
                ),
                ("accepted".to_owned(), serde_json::json!(accepted)),
            ])),
            _ => None,
        }
    }

    /// Stable catalogued code for this cause, independent of its display message.
    #[implements("FR-286-AC-21", "FR-286-AC-43")]
    #[implements("FR-862-AC-3")]
    #[implements("FR-255-AC-68")]
    #[implements("FR-259-AC-7")]
    pub fn code(&self) -> Code {
        match self {
            Self::NativeStop(stop) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            Self::MonitorEmissionStop { stop } => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0
            }
            Self::ModelBasedPlan(error) => {
                use filament_semantic_value::catalog::CatalogCoded;
                Code::from_code(CatalogCoded::catalog_code(error.as_ref()).code())
                    .unwrap_or(Code::RuntimeInvariant)
            }
            Self::PlanTimedPredicate(_) => self
                .plan_timed_predicate_catalog()
                .and_then(|code| Code::from_code(code.code()))
                .unwrap_or(Code::RuntimeInvariant),
            Self::PlanTransition(_) | Self::PlanTransitionIdentity(_) => self
                .plan_transition_catalog()
                .and_then(|code| Code::from_code(code.code()))
                .unwrap_or(Code::InvalidRuntimeInput),
            Self::PlanEncoding(original) => match original {
                fsl_foundation::diagnostic::EncodingRefusal::Limit(_) => Code::StageLimitExceeded,
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. } => {
                    Code::ResourceExhausted
                }
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => {
                    Code::InvalidRuntimeInput
                }
            },
            Self::NativeConstruction { .. } | Self::PlanStorageCapacity { .. } => {
                Code::ResourceExhausted
            }
            Self::NativeConstructionShared(source) => match source.as_ref() {
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. } => {
                    Code::ResourceExhausted
                }
                _ => Code::RuntimeInvariant,
            },
            Self::NativeConstructionRetained(source) => match &**source {
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. } => {
                    Code::ResourceExhausted
                }
                _ => Code::RuntimeInvariant,
            },
            Self::ClauseOutput(_) if let Some(original) = self.codec_failure() => {
                original.catalog().0
            }
            Self::Io { .. } => Code::IoError,
            Self::InputCancelled { .. } => Code::Cancelled,
            Self::Json(_) => Code::InvalidRequest,
            Self::ClauseRequest { .. }
            | Self::MonitorTargetRequest { .. }
            | Self::RequiresDirectory { .. }
            | Self::ClocksGivenTwice
            | Self::OutputGivenTwice
            | Self::OverrideUnapplied { .. }
            | Self::OutputExists { .. }
            | Self::ExportProtocolRequest { .. } => Code::InvalidRequest,
            Self::ExportMapper { .. } => Code::RuntimeInvariant,
            Self::ExportRequest { .. } => Code::InvalidRuntimeInput,
            Self::PlanRequest { code, .. }
            | Self::SynthesisRequest { code, .. }
            | Self::ModelBasedTestRequest { code, .. } => *code,
            Self::Output(_) | Self::ClauseOutput(_) | Self::ExportOutput { .. } => {
                Code::OutputFailure
            }
            Self::TransferSelection { code, .. } => *code,
            Self::MissingMembers { .. } | Self::FormatNotRead { .. } => Code::InvalidRequest,
            Self::Limit(_) => Code::ResourceExhausted,
            Self::Identifier { .. } => Code::InvalidIdentifier,
            Self::Native(error) => error.code,
            Self::SynthesisUnsupported { .. } => Code::UnsupportedConstruct,
            Self::Source(error) => error.diagnostic.code,
            Self::ModelUnit(error) => {
                Code::from_code(error.diagnostic.code.as_str()).unwrap_or(Code::InvalidModelBinding)
            }
            Self::ModelPackageInput(refusal) => refusal.code,
            Self::UnitIntake(refusal) => refusal.cause.code(),
            Self::CompleteSelection(_)
            | Self::Libraries(_)
            | Self::CompleteRunSelection(_)
            | Self::EmptyCompileProgram => Code::InvalidRequest,
            Self::ExtractionRequiresRun => Code::ExtractionRequiresRun,
            Self::ExtractionPackageConflict => Code::ExtractionPackageConflict,
            Self::ExtractionClauseCount { .. } => Code::ExtractionClauseCount,
            #[cfg(feature = "filament-extraction")]
            Self::InvalidQuireContext { .. } => Code::InvalidQuireContext,
            #[cfg(feature = "filament-extraction")]
            Self::ExtractionFailure { code, .. } => *code,
            Self::Spine(failure) => failure.refusal.code(),
            Self::SpineInputLocus { failure, .. } => failure.refusal.code(),
            Self::CallSite(refusal) => refusal.code(),
            Self::ExtensionCatalog(_) => Code::InvalidPackage,
            Self::UnknownExtensionCapability(_) => Code::UnknownRequiredFeature,
            Self::SpineRun(refusal) if i2_read_stop_record(refusal).is_some() => {
                Code::StageLimitExceeded
            }
            Self::SpineRun(refusal) => refusal.code(),
            Self::CancelledCallRequirements(retained) => retained.refusal.code(),
            Self::UnknownRequirementClaim { .. } => Code::MissingDeclaration,
            Self::TemporalCorrection(_) => Code::InvalidRuntimeInput,
            Self::AnalyzeRequest { .. } | Self::ProveRequest { .. } => Code::InvalidRequest,
            Self::AnalyzeMemory { .. } => Code::InvalidRuntimeInput,
            Self::AnalyzePackage { code, .. } => *code,
            Self::AnalyzeComposition(refusal) => match refusal.as_ref() {
                fsl_analyze::analyze::document::CompositionSettlementRefusal::Request(refusal) => {
                    Code::from_code(refusal.code()).unwrap_or(Code::RuntimeInvariant)
                }
                fsl_analyze::analyze::document::CompositionSettlementRefusal::BudgetPoisoned => {
                    Code::RuntimeInvariant
                }
                _ if refusal.cancelled().is_some() => Code::Cancelled,
                _ => Code::InvalidRuntimeInput,
            },
            Self::PackageReadLimit { .. }
            | Self::PackageReadStopped { .. }
            | Self::MonitorEmissionLimit { .. } => Code::StageLimitExceeded,
            Self::NativeJoinLimit { .. } => Code::StageLimitExceeded,
            Self::AnalyzeNotYetImplemented { .. } => Code::UnsupportedConstruct,
            Self::AnalyzeAmbiguousTimedPrecondition { .. }
            | Self::AnalyzeAmbiguousTimedPostcondition { .. } => Code::UnsupportedConstruct,
            Self::TlCorrespondence { .. } | Self::IntegerDivisionLaw { .. } => Code::UnknownProfile,
            Self::TlClause { .. } => Code::MissingDeclaration,
            Self::SynthesisSnapshot { record, .. } | Self::TlSubject(record) => {
                Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput)
            }
            Self::TlFault(_) => Code::RuntimeInvariant,
            Self::AnalyzeUniverse(
                fsl_analyze::analyze::document::UniverseRefusal::Unprovisioned { .. },
            ) => Code::InvalidRequest,
            Self::AnalyzeUniverse(
                fsl_analyze::analyze::document::UniverseRefusal::Incomplete { .. },
            ) => Code::IncompletePopulation,
            Self::RecordingResultRead(error) => recording_read_code(error),
            Self::AnalyzeOutcomeRead(error) => recording_read_code(error),
            Self::AnalyzeRefused(refusal) => refusal
                .document()
                .diagnostics()
                .first()
                .and_then(|diagnostic| Code::from_code(diagnostic.code()))
                .unwrap_or(Code::RuntimeInvariant),
            Self::MonitorRefused(refusal) => refusal
                .document()
                .diagnostics()
                .first()
                .and_then(|diagnostic| Code::from_code(diagnostic.code()))
                .unwrap_or(Code::RuntimeInvariant),
            Self::MonitorPreparation(_) => Code::StageLimitExceeded,
            Self::AnalyzeEmission(cause) => cause.code(),
            Self::AnalyzeAccounting(original) => match original {
                fsl_replay::outcome::accounting::AccountingError::WarningStorageOverflow => {
                    Code::ResourceExhausted
                }
                fsl_replay::outcome::accounting::AccountingError::OutputAdmission(failure) => {
                    fsl_replay::output_admission_catalog(failure).0
                }
                _ => Code::RuntimeInvariant,
            },
            Self::PlanOutputAdmission(failure) => fsl_replay::output_admission_catalog(failure).0,
            Self::AnalyzeFault | Self::MonitorFault | Self::ItemsFault => Code::RuntimeInvariant,
            Self::ReplayRequest(_) => Code::InvalidRequest,
            Self::ReplayBytes { cause, .. } => cause.code(),
            Self::Replay(failure) => failure.refusal.code(),
            Self::ReplayOutput { error, .. } => error
                .output_admission_failure()
                .map_or(Code::OutputFailure, |failure| {
                    fsl_replay::output_admission_catalog(failure).0
                }),
        }
    }

    /// Whether the retained cause prevented completion.
    pub fn is_incomplete(&self) -> bool {
        self.code().is_incomplete()
    }

    /// The cause's ADR-013 O-16 category, whose
    /// [`Category::exit_code`](filament_semantic_value::catalog::Category::exit_code)
    /// is the command's exit status (FR-285): writing the outcome out is an
    /// internal failure, as is a broken S6a invariant (FR-100 "Internal
    /// failure at S6a"). Typed codec refusals retain their catalog category;
    /// every other cause takes its code's category.
    #[implements("FR-286-AC-21")]
    #[implements("FR-862-AC-3")]
    #[implements("FR-255-AC-68")]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        match self {
            Self::NativeStop(stop) => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop)
                    .0
                    .category()
            }
            Self::MonitorEmissionStop { stop } => {
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop)
                    .0
                    .category()
            }
            Self::ClauseOutput(_) if let Some(original) = self.codec_failure() => {
                original.catalog().0.category()
            }
            Self::Output(_)
            | Self::ClauseOutput(_)
            | Self::ExportOutput { .. }
            | Self::TlFault(_) => filament_semantic_value::catalog::Category::InternalFailure,
            Self::CallSite(refusal) => match **refusal {
                fsl_replay::CallSiteRefusal::Fault(_) => {
                    filament_semantic_value::catalog::Category::InternalFailure
                }
                _ => self.code().category(),
            },
            Self::SpineRun(refusal) if i2_read_stop_record(refusal).is_some() => {
                Code::StageLimitExceeded.category()
            }
            Self::SpineRun(refusal) => refusal.category(),
            Self::CancelledCallRequirements(retained) => retained.category,
            Self::AnalyzeRefused(refusal) => refusal.document().category(),
            Self::MonitorRefused(refusal) => refusal.document().category(),
            Self::AnalyzeFault => filament_semantic_value::catalog::Category::InternalFailure,
            Self::MonitorFault => filament_semantic_value::catalog::Category::InternalFailure,
            Self::ItemsFault => filament_semantic_value::catalog::Category::InternalFailure,
            Self::ReplayBytes { cause, .. } => cause.category(),
            Self::Replay(failure) => failure.outcome.category(),
            _ => self.code().category(),
        }
    }
}

impl RunError {
    #[implements("FR-286-AC-43", "FR-1012-AC-19")]
    pub(super) fn native_refusal_document(&self) -> fsl_replay::OutcomeDocument {
        use fsl_replay::{OutcomeDiagnostic, OutcomeDocument};

        let operation = self.operation;
        match &self.cause {
            RunCause::PlanTimedPredicate(_) => {
                let code = self.cause.plan_timed_predicate_catalog().unwrap_or(
                    filament_semantic_value::catalog::CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    ),
                );
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(code.cause()),
                        code.code(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(self.cause.plan_timed_predicate_details()),
                ])
            }
            RunCause::PlanTransition(_) | RunCause::PlanTransitionIdentity(_) => {
                let code = self.cause.plan_transition_catalog().unwrap_or(
                    filament_semantic_value::catalog::CatalogCode::new(
                        "runtime_invariant",
                        "established-invariant-broken",
                    ),
                );
                let details = match self.cause.plan_transition_details() {
                    Ok(details) => details,
                    Err(cause) => {
                        return OutcomeDocument::new(
                            operation,
                            None,
                            filament_semantic_value::catalog::Category::InternalFailure,
                        )
                        .with_diagnostics(vec![OutcomeDiagnostic::new(
                            Some("established-invariant-broken"),
                            Code::RuntimeInvariant.as_str(),
                            None,
                            cause.to_string(),
                        )]);
                    }
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(code.cause()),
                        code.code(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(details),
                ])
            }
            RunCause::PlanEncoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)) => {
                let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
                let locus = match limit.locus() {
                    Some(locus) => match fsl_replay::OutcomeLocus::of(locus, bounds, storage) {
                        Ok(locus) => Some(locus),
                        Err(stop) => {
                            return RunError::unlocated(operation, RunCause::NativeStop(stop))
                                .outcome_document();
                        }
                    },
                    None => None,
                };
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some(limit.kind().catalog_cause()),
                        Code::StageLimitExceeded.as_str(),
                        locus,
                        self.outcome_message(),
                    )
                    .with_details(Some(package_read_limit_details(limit, None))),
                ])
            }
            RunCause::PlanEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested,
            }) => OutcomeDocument::native_allocation(operation, *requested, None),
            RunCause::PlanStorageCapacity { requested } => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some("reservation-size-overflow"),
                        Code::ResourceExhausted.as_str(),
                        None,
                        self.outcome_message(),
                    )
                    .with_details(Some(serde_json::Map::from_iter([(
                        "requested".to_owned(),
                        serde_json::Value::String(requested.to_string()),
                    )]))),
                ])
            }
            RunCause::PlanEncoding(fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_)) => {
                OutcomeDocument::new(operation, None, self.category()).with_diagnostics(vec![
                    OutcomeDiagnostic::new(
                        Some("invalid-value"),
                        Code::InvalidRuntimeInput.as_str(),
                        None,
                        self.outcome_message(),
                    ),
                ])
            }
            RunCause::NativeConstruction {
                requested,
                location,
            } => OutcomeDocument::native_allocation(operation, *requested, location.as_ref()),
            RunCause::NativeConstructionShared(source) => match source.as_ref() {
                fsl_eval::simulation::model::ClauseOutcome::Allocation {
                    requested,
                    location,
                } => OutcomeDocument::native_allocation(operation, *requested, location.as_ref()),
                _ => OutcomeDocument::new(
                    operation,
                    None,
                    filament_semantic_value::catalog::Category::InternalFailure,
                )
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some("established-invariant-broken"),
                    Code::RuntimeInvariant.as_str(),
                    None,
                    self.cause.to_string(),
                )]),
            },
            RunCause::NativeConstructionRetained(source) => match &**source {
                fsl_eval::simulation::model::ClauseOutcome::Allocation {
                    requested,
                    location,
                } => OutcomeDocument::native_allocation(operation, *requested, location.as_ref()),
                _ => OutcomeDocument::new(
                    operation,
                    None,
                    filament_semantic_value::catalog::Category::InternalFailure,
                )
                .with_diagnostics(vec![OutcomeDiagnostic::new(
                    Some("established-invariant-broken"),
                    Code::RuntimeInvariant.as_str(),
                    None,
                    self.cause.to_string(),
                )]),
            },
            _ => OutcomeDocument::new(
                operation,
                None,
                filament_semantic_value::catalog::Category::InternalFailure,
            ),
        }
    }
}
