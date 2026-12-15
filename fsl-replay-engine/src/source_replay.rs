// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind source compilation to the package writer. The checker retains the
//! request, its evidence and the admission and verdict operations.
//!
//! Source requests are private to this rank, including the typed model,
//! graph, protocol and claim continuations (FR-1051-AC-4).
//!
//! ```compile_fail,E0603
//! use fsl_replay_engine::certificate::source::SourceRequest;
//! use fsl_replay_spine::spine::SourceWriter;
//! fn substitute<W: SourceWriter, T>(request: SourceRequest<'_, T>) {
//!     let _ = request.compile::<W>();
//! }
//! ```

use crate::{
    certificate::{
        closed_form::check,
        source::{Compilation, SourcePhase, SourceRequest, SourceResult},
    },
    model_check::{graph_replay, replay},
    probability_certificate::{self as probability, CompiledProbability, ProbabilityPreparation},
    probability_certificate_wire as wire_check,
};
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::{model::ReferenceBudget, protocol::ProtocolTransition};
use fsl_package::UseEmissionBudget;
use fsl_package_base::PackageProvision;
use fsl_replay_base::{
    bounds::ReplayLimits,
    certificate::subject::vocabulary::ModelTraceSubject,
    model_check::{
        counterexample::TemporalCounterexample, replay::vocabulary::ProtocolTraceSubject,
    },
    result::ReplayResult,
    target::ModelSubjectTarget,
    witness::{FamilyPayload, WitnessEnvelope},
};
use fsl_replay_certificate_check::execute::recompile::{
    recompile_with_temporal_selections_and_counter, NoopParseCallCounter,
};
use fsl_replay_certificate_check::model_check::replay::ModelTraceReplayResult;
use fsl_replay_certificate_check::request::ReplayRequest;
use fsl_replay_certificate_check::{
    certificate::closed_form::{
        check::{CertificateRefusal, ClaimTriple, ClosedFormResult},
        recompute::ClosedFormCheck,
    },
    execute::ReplayRefusal,
    model_check::replay::{ModelSubjectReplayEvidence, ModelTraceEvidence},
    probability_certificate::{
        ExactProbabilityCertificateCheck, ProbabilityPackageRequest, ProbabilitySourceError,
        ProbabilitySourceLimits, ProbabilitySourceRequest,
    },
    probability_certificate_wire::{CertificateCheck, ProbabilityCertificateWireError},
    request::decoder::ReplayRequestWire,
};
use fsl_replay_spine::spine::{self, DependencyInput};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::borrow::Borrow;
use std::ops::ControlFlow;

use crate::probability_certificate::{ProbabilityTask, ProbabilityWork};

impl ProbabilityWork<'_, '_> {
    /// Execute the checker-selected operation once with the production writer.
    #[implements("FR-282-AC-20", "FR-875-AC-9", "FR-875-AC-10")]
    pub fn compile(self) {
        match self.0 {
            ProbabilityTask::Certificate { request, reply } => {
                *reply = Some(request.compile());
            }
            ProbabilityTask::Kernel {
                subject,
                options,
                reply,
            } => {
                *reply = Some(
                    fsl_replay_spine::spine::check::<UseEmissionBudget>(subject, options)
                        .map(|stage| stage.into_value()),
                );
            }
        }
    }
}

const NO_TEMPORAL_SELECTIONS: &[fsl_package_base::TemporalClockSelection] = &[];

/// Drive the checker with the exact request and limits it admitted.
fn run_source<'a, I, T: AsRef<Compilation>, V, E>(
    input: I,
    check: fn(SourcePhase<I, SourceResult<T>>) -> Result<ControlFlow<V, SourceRequest<'a, T>>, E>,
) -> Result<V, E> {
    let mut phase = SourcePhase::Input(input);
    loop {
        match check(phase)? {
            ControlFlow::Break(verdict) => return Ok(verdict),
            ControlFlow::Continue(request) => {
                phase = SourcePhase::Compiled(request.compile());
            }
        }
    }
}

/// Replay an ordinary model trace with the original entry cancellation poll.
pub fn replay_model_trace<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            (),
            ModelTraceEvidence { subject, envelope },
            reference_budget,
            NO_TEMPORAL_SELECTIONS,
            replay_limits,
            cancel,
        ),
        replay::replay_model_trace,
    )
}

/// Replay a trace with the selected temporal clocks.
pub fn replay_model_trace_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    evidence: ModelTraceEvidence<'_, P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            (),
            evidence,
            reference_budget,
            temporal_selections,
            replay_limits,
            cancel,
        ),
        replay::replay_model_trace_with_temporal_selections,
    )
}

/// Replay the selected model subject against its witness.
pub fn replay_model_subject<P: FamilyPayload + Borrow<TemporalCounterexample>>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    evidence: ModelSubjectReplayEvidence<'_, P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            evidence.target,
            ModelTraceEvidence {
                subject: evidence.subject,
                envelope: evidence.envelope,
            },
            reference_budget,
            NO_TEMPORAL_SELECTIONS,
            replay_limits,
            cancel,
        ),
        replay::replay_model_subject,
    )
}

/// Replay a protocol trace with the selected clocks.
pub fn replay_protocol_trace_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            (),
            subject,
            envelope,
            reference_budget,
            temporal_selections,
            replay_limits,
            cancel,
        ),
        replay::replay_protocol_trace_with_temporal_selections,
    )
}

/// Replay the protocol trace for its generated model root.
pub fn replay_protocol_trace_from_model_subject<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            target,
            subject,
            envelope,
            reference_budget,
            NO_TEMPORAL_SELECTIONS,
            replay_limits,
            cancel,
        ),
        replay::replay_protocol_trace_from_model_subject,
    )
}

/// Replay the protocol repeat occurrence with the selected clocks.
pub fn replay_protocol_model_subject_with_temporal_selections<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    target: ModelSubjectTarget,
    protocol_occurrence: &OccurrenceKey,
    subject: &ProtocolTraceSubject,
    envelope: &WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            (target, protocol_occurrence),
            subject,
            envelope,
            reference_budget,
            temporal_selections,
            replay_limits,
            cancel,
        ),
        replay::replay_protocol_model_subject_with_temporal_selections,
    )
}

/// Replay a graph witness without additional temporal selections.
pub fn replay_model_graph(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    provision: &PackageProvision,
    expected: Option<&fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            subject,
            NO_TEMPORAL_SELECTIONS,
            provision,
            expected,
            None,
            reference_budget,
            identity,
            replay_limits,
            &Cancel::new(),
        ),
        graph_replay::replay_model_graph,
    )
}

/// Replay a graph witness with the selected clocks.
pub fn replay_model_graph_with_temporal_selections(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    temporal_clock_selections: &[fsl_package_base::TemporalClockSelection],
    provision: &PackageProvision,
    expected: Option<&fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            subject,
            temporal_clock_selections,
            provision,
            expected,
            None,
            reference_budget,
            identity,
            replay_limits,
            &Cancel::new(),
        ),
        graph_replay::replay_model_graph_with_temporal_selections,
    )
}

/// Replay a graph witness under the original cancellation handle.
pub fn replay_model_graph_with_cancel_and_temporal_selections(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    temporal_clock_selections: &[fsl_package_base::TemporalClockSelection],
    provision: &PackageProvision,
    expected: Option<&fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&filament_exact::ObjectReference>>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            subject,
            temporal_clock_selections,
            provision,
            expected,
            expected_over,
            reference_budget,
            identity,
            replay_limits,
            cancel,
        ),
        graph_replay::replay_model_graph_with_cancel_and_temporal_selections,
    )
}

/// Compile the requested source and check its closed-form result.
pub fn check_closed_form(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    item: &fsl_package_base::ObligationIdentity,
    claim: &ClaimTriple,
    result: &ClosedFormResult,
    cancel: &Cancel,
) -> Result<ClosedFormCheck, CertificateRefusal> {
    run_source(
        (request, packages, item, claim, result, cancel),
        check::check_closed_form,
    )
}

fn run_probability<'a, I, E: From<ProbabilitySourceError>>(
    input: I,
    check: fn(
        SourcePhase<I, probability::CompiledProbability<'a>>,
    )
        -> Result<ControlFlow<CertificateCheck, probability::ProbabilityPreparation<'a>>, E>,
) -> Result<CertificateCheck, E> {
    let mut phase = SourcePhase::Input(input);
    loop {
        match check(phase)? {
            ControlFlow::Break(verdict) => return Ok(verdict),
            ControlFlow::Continue(request) => {
                phase = SourcePhase::Compiled(request.compile()?);
            }
        }
    }
}

/// Compile the supplied package and independently check its probability certificate.
pub fn check_probability_certificate_package(
    parser_context: &fsl_cst::ParserContext,
    request: ProbabilityPackageRequest<'_>,
    limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilitySourceError> {
    run_probability(
        (parser_context, request, limits, cancel),
        probability::check_probability_certificate_package,
    )
}

/// Compile the supplied source and independently check its probability certificate.
pub fn check_probability_certificate_source(
    parser_context: &fsl_cst::ParserContext,
    request: ProbabilitySourceRequest<'_>,
    limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<ExactProbabilityCertificateCheck, ProbabilitySourceError> {
    run_probability(
        (parser_context, request, limits, cancel),
        probability::check_probability_certificate_source,
    )
}

/// Check the certificate against the source and exact claim in the request.
pub fn check_probability_certificate(
    request: ReplayRequest,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    certificate: &[u8],
    limits: ProbabilitySourceLimits,
    cancel: &Cancel,
) -> Result<CertificateCheck, ProbabilityCertificateWireError> {
    run_probability(
        (&request, packages, subject, certificate, limits, cancel),
        wire_check::check_probability_certificate,
    )
}

impl<T: AsRef<Compilation>> SourceRequest<'_, T> {
    /// Compile in the producer. Keep refusals in the same envelope so the
    /// checker applies its original cancellation and refusal precedence.
    fn compile(self) -> SourceResult<T> {
        let (request, limits) = self.subject.as_ref();
        let compiled = recompile_with_temporal_selections_and_counter::<UseEmissionBudget, _>(
            request,
            self.packages,
            limits,
            self.selections,
            &mut NoopParseCallCounter,
            self.cancel,
        );
        SourceResult {
            compiled,
            subject: self.subject,
        }
    }
}

impl<'a> ProbabilityPreparation<'a> {
    /// Run S3 and S4 under the original request. E4 is needed only for
    /// package comparison or the held certificate's structural node IDs.
    #[implements("FR-282-AC-20")]
    fn compile(mut self) -> Result<CompiledProbability<'a>, ProbabilitySourceError> {
        let emit = self.emitted.is_some() || self.checked_for_emission.is_some();
        let checked = match self.checked_for_emission.take() {
            Some(checked) => checked,
            None => spine::check::<UseEmissionBudget>(
                &self.parsed,
                spine::UnitCheckOptions::new(
                    self.package_name.clone(),
                    &self.models,
                    &DependencyInput::default(),
                    self.limits.spine,
                    self.cancel,
                ),
            )
            .map_err(|failure| ProbabilitySourceError::Compile(Box::new(failure)))?
            .into_value(),
        };
        let emission = if emit {
            Some(
                spine::package::<UseEmissionBudget>(
                    &checked,
                    self.limits.spine.package,
                    self.cancel,
                )
                .map_err(|failure| match &failure {
                    fsl_foundation::diagnostic::StageFailure::Refused(refusal)
                        if matches!(
                            refusal.as_ref(),
                            spine::CompileRefusal::Emit(
                                spine::EmitRefusal::SourceUseContextChanged,
                                _
                            )
                        ) =>
                    {
                        ProbabilitySourceError::PackageMismatch
                    }
                    _ => ProbabilitySourceError::Compile(Box::new(failure)),
                })?
                .into_value(),
            )
        } else {
            None
        };
        Ok(CompiledProbability {
            request: self,
            checked,
            emission,
        })
    }
}
