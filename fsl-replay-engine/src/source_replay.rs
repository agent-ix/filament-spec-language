// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind source compilation to the package writer. The checker retains the
//! request, its evidence and the admission and verdict operations.

use ix_trace_rs::implements;
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::{model::ReferenceBudget, protocol::ProtocolTransition};
use fsl_package::UseEmissionBudget;
use fsl_package_base::PackageProvision;
use fsl_replay_base::{
    bounds::ReplayLimits,
    certificate::subject::vocabulary::ModelTraceSubject,
    model_check::{
        counterexample::TemporalCounterexample,
        replay::vocabulary::{ModelTraceReplayResult, ProtocolTraceSubject},
    },
    request::ReplayRequest,
    result::ReplayResult,
    target::ModelSubjectTarget,
    witness::{FamilyPayload, WitnessEnvelope},
};
use fsl_replay_certificate_check::certificate::source::{SourcePhase, SourceRequest, SourceResult};
use fsl_replay_certificate_check::{
    certificate::closed_form::{
        check::{self, CertificateRefusal, ClaimTriple, ClosedFormResult},
        recompute::ClosedFormCheck,
    },
    execute::ReplayRefusal,
    model_check::{
        graph_replay,
        replay::{self, ModelSubjectReplayEvidence, ModelTraceEvidence},
    },
    probability_certificate::{
        self as probability, ExactProbabilityCertificateCheck, ProbabilityPackageRequest,
        ProbabilitySourceError, ProbabilitySourceLimits, ProbabilitySourceRequest,
    },
    probability_certificate_wire::{
        self as wire_check, CertificateCheck, ProbabilityCertificateWireError,
    },
    request::decoder::ReplayRequestWire,
};
use fsl_semantics::model::intake::ModelPackageInput;
use std::borrow::Borrow;
use std::ops::ControlFlow;

use crate::probability_certificate::{ProbabilityWork, Task};

impl ProbabilityWork<'_, '_> {
    /// Execute the checker-selected operation once with the production writer.
    #[implements("FR-282-AC-20", "FR-875-AC-9", "FR-875-AC-10")]
    pub fn compile(self) {
        match self.0 {
            Task::Certificate { request, reply } => {
                *reply = Some(request.compile::<UseEmissionBudget>());
            }
            Task::Kernel { subject, options, reply } => {
                *reply = Some(
                    fsl_replay_spine::spine::check::<UseEmissionBudget>(subject, options)
                        .map(|stage| stage.into_value()),
                );
            }
        }
    }
}

const NO_TEMPORAL_SELECTIONS: &[fsl_package_base::TemporalClockSelection] = &[];

/// Drive the checker through admission and compilation. Only the checker
/// chooses what to compile, how to handle a refusal and when to return.
fn run_source<'a, I, T, V, E>(
    input: I,
    check: fn(SourcePhase<I, SourceResult<T>>) -> Result<ControlFlow<V, SourceRequest<'a, T>>, E>,
) -> Result<V, E> {
    let mut phase = SourcePhase::Input(input);
    loop {
        match check(phase)? {
            ControlFlow::Break(verdict) => return Ok(verdict),
            ControlFlow::Continue(request) => {
                phase = SourcePhase::Compiled(request.compile::<UseEmissionBudget>());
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
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            subject,
            NO_TEMPORAL_SELECTIONS,
            provision,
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
    replay_limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    run_source(
        (
            wire,
            packages,
            subject,
            temporal_clock_selections,
            provision,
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
                phase = SourcePhase::Compiled(request.compile::<UseEmissionBudget>()?);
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
