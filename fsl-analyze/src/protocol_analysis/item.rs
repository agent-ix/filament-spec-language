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
use fsl_replay::protocol_analysis::{
    AnalysisOutcome, ProtocolAnalysisCounterexample, ProtocolAnalysisSettlement,
};
use fsl_replay::spine::{ProtocolAnalysisRecord, ProtocolRecordError};
use fsl_replay::{DeclineCode, IncompleteCause, ProofRefusalCause, TerminalRecord};
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::manifest::BACKEND_ID;
use super::{
    ProjectionOutcome, ProjectionRefusal, ProjectionRequest, RealizabilityOutcome,
    RealizabilityRefusal, RealizabilityRequest,
};
use crate::analyze::{AnalyzeItem, EngineReport, Refusal};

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
                AnalysisOutcome::Refuted(found) => Some(found.to_wire()),
                _ => None,
            },
            Self::Realizability(result) => match &result.outcome {
                AnalysisOutcome::Refuted(found) => Some(found.to_wire()),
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
                            return Err(crate::analyze::AnalyzeRefusal::ProtocolComparison(
                                Box::new(error),
                            ))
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
                            return Err(crate::analyze::AnalyzeRefusal::ProtocolComparison(
                                Box::new(error),
                            ))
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
            artifact.settlement(),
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
