// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original-request native protocol execution and one-time publication.

use ix_trace_rs::implements;
use std::sync::Arc;

use filament_contract_model::CheckedPackageV2;
use filament_exact::{Cancel, ValueFundingError};
use filament_semantic_value::value_path::{
    ObservationIdentity, RuntimeValuePath, ValuePathSubject,
};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, VerdictCancellation};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_certificate_check::execute::ReplayRefusal;
use fsl_replay_engine::protocol_analysis::project::{
    ProjectionOutcome, ProjectionRefusal, ProjectionRequest,
};
use fsl_replay_engine::protocol_analysis::realize::{
    RealizabilityOutcome, RealizabilityRefusal, RealizabilityRequest,
};
use fsl_replay_engine::protocol_analysis::{
    projection_counterexample_wire, realizability_counterexample_wire, AnalysisOutcome,
    ProjectionCounterexample, ProjectionWitness, ProtocolAnalysisCounterexample,
    ProtocolAnalysisKey, RealizabilityCounterexample, RealizabilityWitness, RunBudget, RunLimit,
};
use fsl_replay_spine::spine::{
    ProtocolAnalysisRecord, ProtocolAnalysisSettlement, ProtocolRecordError,
};

use crate::TerminalRecord;
use map::SettleProtocolAnalysis as _;

mod map;

/// Read-only recording observations and the ordered terminals of its actual retained prefixes.
/// There is no conversion back to native execution or caller-selected row input.
pub struct RecordingArtifact<'r, 'model, 'input> {
    completion: fsl_replay_engine::protocol_analysis::recording::NativeRecordingCompletion<
        'r,
        'model,
        'input,
    >,
    prefix: usize,
}

impl RecordingArtifact<'_, '_, '_> {
    /// Share the original full assessment without copying its rows.
    pub fn assessment(
        &self,
    ) -> &Arc<fsl_replay_engine::protocol_analysis::recording::RecordingAssessment> {
        self.completion.assessment_handle()
    }

    /// The actual retained prefix count, if the native controller retained it.
    pub fn prefix_count(&self) -> Option<usize> {
        self.completion.prefixes().map(<[_]>::len)
    }
    /// The same ordered prefix observations, without an issuer input conversion.
    pub fn prefixes(
        &self,
    ) -> Option<&[Arc<fsl_replay_engine::protocol_analysis::recording::RecordingAssessment>]> {
        self.completion.prefixes()
    }

    /// Consume the next actual retained prefix's terminal in its original order.
    pub fn next_prefix(
        &mut self,
        backend: Option<BackendId>,
    ) -> Option<(
        Arc<fsl_replay_engine::protocol_analysis::recording::RecordingAssessment>,
        Option<TerminalRecord>,
    )> {
        let assessment = self.completion.prefixes()?.get(self.prefix)?;
        if backend
            .as_ref()
            .is_some_and(|backend| backend.as_str() != self.completion.backend())
        {
            return None;
        }
        self.prefix += 1;
        let terminal = backend.and_then(|backend| {
            recording_complete_value(self.completion.request_index(), backend, assessment)
        });
        Some((Arc::clone(assessment), terminal))
    }

    /// Consume the original result into observations; they cannot mint standing.
    pub fn into_observations(
        self,
    ) -> (
        Arc<fsl_replay_engine::protocol_analysis::recording::RecordingAssessment>,
        Option<Vec<Arc<fsl_replay_engine::protocol_analysis::recording::RecordingAssessment>>>,
        Option<
            Arc<fsl_replay_engine::protocol_analysis::recording::CheckedRecordingCounterexample>,
        >,
    ) {
        self.completion.into_observations()
    }
}

fn recording_complete_value(
    index: RequestIndex,
    backend: BackendId,
    assessment: &fsl_replay_engine::protocol_analysis::recording::RecordingAssessment,
) -> Option<TerminalRecord> {
    assessment.native_facts()?.instance_recovery_handle()?;
    let value = match assessment.global().label.as_str() {
        "proved" => TerminalValue::Proved {
            basis: fsl_replay_base::proof_result::ProofBasis::Exhaustive,
            certification: fsl_replay_base::proof_result::Certification::Uncertified,
        },
        "refuted" => TerminalValue::Refuted,
        "inconclusive" => TerminalValue::Inconclusive(
            fsl_replay_base::proof_result::InconclusiveCause::OpenHistory,
        ),
        _ => return Some(TerminalRecord::failed(index, backend)),
    };
    Some(crate::settling::checked_record_value(index, backend, value))
}

/// Consume one actual native recording execution into its original terminal and observations.
/// A stream prefix never supplies lifecycle proof standing.
pub fn settle_recording_native<'r, 'model, 'input>(
    mut completion: fsl_replay_engine::protocol_analysis::recording::NativeRecordingCompletion<
        'r,
        'model,
        'input,
    >,
    original_backend: Option<BackendId>,
) -> (
    Option<TerminalRecord>,
    RecordingArtifact<'r, 'model, 'input>,
) {
    let index = completion.request_index();
    let backend = if completion.is_stream_prefix() {
        completion.take_stream_backend()
    } else {
        original_backend
    };
    let backend = backend.filter(|backend| backend.as_str() == completion.backend());
    let assessment = completion.assessment();
    let terminal = if completion.is_stream_prefix() {
        backend.map(|backend| {
            if completion.stream_limit().is_some() {
                TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted)
            } else if assessment.global().complete {
                TerminalRecord::declined_with(
                    index,
                    backend,
                    fsl_replay_base::proof_result::ProofRefusalCause::IncompleteInput,
                    fsl_replay_base::proof_result::DeclineCode::Fsl(
                        fsl_foundation::Code::InvalidRuntimeInput,
                    ),
                    filament_semantic_value::catalog::CatalogCode::new(
                        "invalid_runtime_input",
                        "missing-member",
                    ),
                )
            } else {
                let value = if assessment.global().label == "refuted" {
                    TerminalValue::Refuted
                } else {
                    TerminalValue::Inconclusive(
                        fsl_replay_base::proof_result::InconclusiveCause::OpenHistory,
                    )
                };
                crate::settling::checked_record_value(index, backend, value)
            }
        })
    } else if assessment.global().label == "refuted" && !completion.has_checked_refutation() {
        None
    } else {
        backend.and_then(|backend| recording_complete_value(index, backend, assessment))
    };
    (
        terminal,
        RecordingArtifact {
            completion,
            prefix: 0,
        },
    )
}

#[cfg(test)]
mod tests;
#[cfg(test)]
mod wire_tests;

#[derive(Debug)]
enum Observations {
    Projection(AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>),
    Realizability(AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>),
}

/// Read-only observations of an already issued native terminal.
/// No constructor or consuming conversion grants settlement standing.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::settle::protocol_analysis::ProtocolAnalysisArtifact;
/// use fsl_replay_engine::protocol_analysis::project::ProjectionOutcome;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(observations: ProjectionOutcome) {
///     let _ = ProtocolAnalysisArtifact::Projection(Box::new(observations));
/// }
/// ```
///
/// ```compile_fail,E0451
/// use fsl_replay_settle::settle::protocol_analysis::ProtocolAnalysisArtifact;
/// use fsl_replay_spine::spine::ProtocolAnalysisSettlement;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(original: ProtocolAnalysisArtifact, settlement: ProtocolAnalysisSettlement) {
///     let _ = ProtocolAnalysisArtifact { settlement, ..original };
/// }
/// ```
///
/// ```
/// use fsl_replay_settle::settle::protocol_analysis::ProtocolAnalysisArtifact;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn read(issued: &ProtocolAnalysisArtifact) {
///     let _ = issued.settlement();
///     let _ = issued.record();
/// }
/// ```
#[derive(Debug)]
#[implements("FR-289-AC-3")]
pub struct ProtocolAnalysisArtifact {
    key: Arc<ProtocolAnalysisKey>,
    observations: Observations,
    settlement: ProtocolAnalysisSettlement,
}

impl ProtocolAnalysisArtifact {
    /// The actual immutable structural selection.
    pub fn key(&self) -> &ProtocolAnalysisKey {
        &self.key
    }

    /// The settlement already issued by the original native operation.
    pub fn settlement(&self) -> &ProtocolAnalysisSettlement {
        &self.settlement
    }

    /// The actual projection outcome, if this was a projection operation.
    pub fn projection_outcome(
        &self,
    ) -> Option<&AnalysisOutcome<ProjectionWitness, ProjectionCounterexample>> {
        match &self.observations {
            Observations::Projection(outcome) => Some(outcome),
            _ => None,
        }
    }

    /// The actual realizability outcome, if this was a strategy search.
    pub fn realizability_outcome(
        &self,
    ) -> Option<&AnalysisOutcome<RealizabilityWitness, RealizabilityCounterexample>> {
        match &self.observations {
            Observations::Realizability(outcome) => Some(outcome),
            _ => None,
        }
    }

    /// The decisive counterexample, relinquishing these readback observations.
    pub fn into_counterexample(self) -> Option<ProtocolAnalysisCounterexample> {
        match self.observations {
            Observations::Projection(AnalysisOutcome::Refuted(found)) => {
                Some(ProtocolAnalysisCounterexample::Projection(Box::new(found)))
            }
            Observations::Realizability(AnalysisOutcome::Refuted(found)) => Some(
                ProtocolAnalysisCounterexample::Realizability(Box::new(found)),
            ),
            _ => None,
        }
    }

    /// Encode the original decisive counterexample for output.
    pub fn counterexample_wire(
        &self,
    ) -> Option<
        Result<
            serde_json::Value,
            fsl_replay_base::outcome::counterexample::CounterexampleWireError,
        >,
    > {
        match &self.observations {
            Observations::Projection(AnalysisOutcome::Refuted(found)) => {
                Some(projection_counterexample_wire(found))
            }
            Observations::Realizability(AnalysisOutcome::Refuted(found)) => {
                Some(realizability_counterexample_wire(found))
            }
            _ => None,
        }
    }

    /// Encode the readback record of this actual issued result.
    pub fn record(&self) -> Result<ProtocolAnalysisRecord, ProtocolRecordError> {
        ProtocolAnalysisRecord::new(
            self.key.as_ref().clone(),
            &self.settlement,
            self.separating_witness(),
        )
    }

    /// The original decisive witness, without a consuming settlement conversion.
    pub fn separating_witness(&self) -> Option<&SeparatingWitnessRecord> {
        match &self.observations {
            Observations::Projection(AnalysisOutcome::Refuted(found)) => {
                Some(&found.separating_witness)
            }
            Observations::Realizability(AnalysisOutcome::Refuted(found)) => {
                Some(found.separating_witness())
            }
            _ => None,
        }
    }
}

/// Execute and publish a native projection under one exclusive original owner.
#[implements(
    "FR-289-AC-3",
    "FR-573-AC-1",
    "FR-573-AC-2",
    "FR-573-AC-3",
    "FR-573-AC-4",
    "FR-573-AC-5",
    "FR-573-AC-6",
    "FR-573-AC-7",
    "FR-1051-AC-43"
)]
pub fn settle_protocol_projection(
    index: RequestIndex,
    backend: BackendId,
    package: &CheckedPackageV2,
    request: &ProjectionRequest,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (Option<ProjectionOutcome>, ProjectionRefusal),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let (completed, budget) = fsl_replay_engine::protocol_analysis::project::project_native(
        package, request, cancel, output,
    );
    let completed = match completed {
        Ok(completed) => completed,
        Err(error) => return (Err((None, error)), (budget, None)),
    };
    finish_projection(index, backend, completed, budget, output)
}

#[implements("FR-289-AC-3", "FR-226-AC-13", "FR-621-AC-37")]
fn finish_projection(
    index: RequestIndex,
    backend: BackendId,
    completed: fsl_replay_engine::protocol_analysis::ProtocolAnalysisResult<
        '_,
        '_,
        ProjectionWitness,
        ProjectionCounterexample,
    >,
    budget: Option<RunBudget>,
    output: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (Option<ProjectionOutcome>, ProjectionRefusal),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let reached = reached(completed.outcome());
    let cancellation = VerdictCancellation::capture(completed.cancel());
    let (key, outcome) = completed.into_observations();
    if cancellation.cause().is_some() {
        return (
            Ok((cancelled(index, backend, cancellation), None)),
            (budget, reached),
        );
    }
    let settlement = ProtocolAnalysisSettlement::of(&key, &outcome);
    let result = publish(
        index,
        backend,
        key,
        Observations::Projection(outcome),
        settlement,
        cancellation,
        output,
    )
    .map_err(|(key, observations, error)| {
        let Observations::Projection(outcome) = observations else {
            unreachable!("projection retains its own observation kind")
        };
        (Some((key, outcome)), ProjectionRefusal::Retention(error))
    });
    (
        result.map(|(terminal, artifact)| (terminal, Some(artifact))),
        (budget, reached),
    )
}

/// Execute and publish a native realizability search under its original owner.
#[implements(
    "FR-289-AC-3",
    "FR-573-AC-1",
    "FR-573-AC-2",
    "FR-573-AC-3",
    "FR-573-AC-4",
    "FR-573-AC-5",
    "FR-573-AC-6",
    "FR-573-AC-7",
    "FR-1051-AC-43"
)]
pub fn settle_protocol_realizability<'p>(
    index: RequestIndex,
    backend: BackendId,
    package: &'p CheckedPackageV2,
    request: &RealizabilityRequest<'p>,
    cancel: &Cancel,
    output: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (
            Option<RealizabilityOutcome>,
            RealizabilityRefusal<ReplayRefusal>,
        ),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let (completed, budget) = fsl_replay_engine::protocol_analysis::realize::realize_native(
        package, request, cancel, output,
    );
    let completed = match completed {
        Ok(completed) => completed,
        Err(error) => return (Err((None, error)), (budget, None)),
    };
    finish_realizability(index, backend, completed, budget, output)
}

#[implements("FR-289-AC-3", "FR-226-AC-13", "FR-621-AC-37")]
fn finish_realizability(
    index: RequestIndex,
    backend: BackendId,
    completed: fsl_replay_engine::protocol_analysis::ProtocolAnalysisResult<
        '_,
        '_,
        RealizabilityWitness,
        RealizabilityCounterexample,
    >,
    budget: Option<RunBudget>,
    output: &mut OutputAdmission,
) -> (
    Result<
        (TerminalRecord, Option<ProtocolAnalysisArtifact>),
        (
            Option<RealizabilityOutcome>,
            RealizabilityRefusal<ReplayRefusal>,
        ),
    >,
    (Option<RunBudget>, Option<RunLimit>),
) {
    let reached = reached(completed.outcome());
    let cancellation = VerdictCancellation::capture(completed.cancel());
    let (key, outcome) = completed.into_observations();
    if cancellation.cause().is_some() {
        return (
            Ok((cancelled(index, backend, cancellation), None)),
            (budget, reached),
        );
    }
    let settlement = ProtocolAnalysisSettlement::of(&key, &outcome);
    let result = publish(
        index,
        backend,
        key,
        Observations::Realizability(outcome),
        settlement,
        cancellation,
        output,
    )
    .map_err(|(key, observations, error)| {
        let Observations::Realizability(outcome) = observations else {
            unreachable!("realizability retains its own observation kind")
        };
        (
            Some((key, outcome)),
            RealizabilityRefusal::Comparison(ReplayRefusal::ValueMaterialization(error)),
        )
    });
    (
        result.map(|(terminal, artifact)| (terminal, Some(artifact))),
        (budget, reached),
    )
}

fn reached<A, C>(outcome: &AnalysisOutcome<A, C>) -> Option<RunLimit> {
    match outcome {
        AnalysisOutcome::Failed(limit) => Some(limit.clone()),
        _ => None,
    }
}

#[implements("FR-226-AC-13", "FR-276-AC-4")]
fn cancelled(
    index: RequestIndex,
    backend: BackendId,
    cancellation: VerdictCancellation,
) -> TerminalRecord {
    let terminal = crate::settling::checked_record_value(
        index,
        backend,
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: cancellation
                .cause()
                .expect("the captured native decision was cancelled"),
        }),
    );
    crate::settling::record_provenance(
        terminal,
        crate::settling::RetainedProvenance {
            verdict_cancellation: Some(cancellation),
            ..Default::default()
        },
    )
}

#[implements("FR-289-AC-3", "FSpec-FR-331-AC-87")]
fn publish(
    index: RequestIndex,
    backend: BackendId,
    key: ProtocolAnalysisKey,
    observations: Observations,
    mut settlement: ProtocolAnalysisSettlement,
    cancellation: VerdictCancellation,
    output: &mut OutputAdmission,
) -> Result<
    (TerminalRecord, ProtocolAnalysisArtifact),
    (
        ProtocolAnalysisKey,
        Observations,
        ValueFundingError<OutputAdmissionFailure>,
    ),
> {
    let retained = (|| {
        output.admit_work(1).map_err(ValueFundingError::Policy)?;
        output
            .admit_output_materialization(
                std::mem::size_of::<ProtocolAnalysisArtifact>()
                    + std::mem::size_of::<ProtocolAnalysisKey>()
                    + 2 * std::mem::size_of::<usize>(),
            )
            .map_err(ValueFundingError::Policy)?;
        let witness = match &observations {
            Observations::Projection(AnalysisOutcome::Refuted(found)) => {
                Some(&found.separating_witness)
            }
            Observations::Realizability(AnalysisOutcome::Refuted(found)) => {
                Some(found.separating_witness())
            }
            _ => None,
        };
        witness
            .map(|witness| copy_root(&witness.value_path, output))
            .transpose()
    })();
    let root = match retained {
        Ok(root) => root,
        Err(error) => return Err((key, observations, error)),
    };
    let (native, terminal) = match settlement.value.try_split_for_retention(output) {
        Ok(values) => values,
        Err((_original, error)) => {
            return Err((key, observations, ValueFundingError::Policy(error)))
        }
    };
    settlement.value = native;
    let key = Arc::new(key);
    let terminal = crate::settling::checked_record_value(index, backend, terminal);
    let terminal = crate::settling::protocol_metadata(terminal, Arc::clone(&key), root);
    let terminal = crate::settling::record_provenance(
        terminal,
        crate::settling::RetainedProvenance {
            verdict_cancellation: Some(cancellation),
            ..Default::default()
        },
    );
    Ok((
        terminal,
        ProtocolAnalysisArtifact {
            key,
            observations,
            settlement,
        },
    ))
}

#[implements("FSpec-FR-331-AC-87")]
fn copy_root(
    path: &RuntimeValuePath,
    output: &mut OutputAdmission,
) -> Result<RuntimeValuePath, ValueFundingError<OutputAdmissionFailure>> {
    let ValuePathSubject::Object(object) = &path.subject else {
        unreachable!("the native assessed root is an object")
    };
    assert!(
        path.steps.is_empty(),
        "native assessed roots have no traversal steps"
    );
    let mut text = |value: &str| {
        output
            .admit_work(value.len() as u64)
            .map_err(ValueFundingError::Policy)?;
        output
            .admit_output_materialization(value.len())
            .map_err(ValueFundingError::Policy)?;
        let mut copied = String::new();
        copied
            .try_reserve_exact(value.len())
            .map_err(|_| ValueFundingError::Allocation {
                requested: value.len(),
            })?;
        copied.push_str(value);
        Ok::<_, ValueFundingError<OutputAdmissionFailure>>(copied)
    };
    let observation = ObservationIdentity {
        authority: text(&path.observation.authority)?,
        identity: text(&path.observation.identity)?,
    };
    let object =
        object.try_clone_with_funding(&mut |request| output.admit_value_funding(request))?;
    Ok(RuntimeValuePath {
        observation,
        subject: ValuePathSubject::Object(object),
        steps: Vec::new(),
    })
}
