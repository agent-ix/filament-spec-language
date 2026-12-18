// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-bound graph replay. Only a private compilation can resume this entry.

use crate::certificate::source::{SourcePhase, SourceRequest, SourceResult};
use filament_exact::Cancel;
use fsl_package_base::PackageProvision;
use fsl_replay_base::{
    bounds::ReplayLimits, certificate::subject::vocabulary::ModelTraceSubject, result::ReplayResult,
};
use fsl_replay_certificate_check::{
    execute::ReplayRefusal,
    model_check::graph_replay::{self, GraphInput},
    request::decoder::ReplayRequestWire,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::ops::ControlFlow;
use fsl_foundation::budget::OutputAdmission;

/// Original model owners and graph evidence borrowed for preflight.
struct GraphReplayEvidence<'a> {
    packages: &'a ModelPackageInput,
    subject: &'a ModelTraceSubject,
    temporal_clock_selections: &'a [fsl_package_base::TemporalClockSelection],
    provision: &'a PackageProvision,
    expected: Option<&'a fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&'a filament_exact::ObjectReference>>,
}

/// Validate the graph envelope before the producer recompiles the request.
#[implements("FR-170-AC-4")]
fn prepare_model_graph<'a>(
    wire: ReplayRequestWire,
    evidence: GraphReplayEvidence<'a>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
    cancel: &'a Cancel,
) -> Result<SourceRequest<'a, GraphInput<'a>>, ReplayRefusal> {
    let GraphReplayEvidence {
        packages,
        subject,
        temporal_clock_selections,
        provision,
        expected,
        expected_over,
    } = evidence;
    let subject = graph_replay::preflight_graph(
        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput { wire, packages },
        subject,
        provision,
        expected,
        expected_over,
        fsl_replay_certificate_check::model_check::graph_replay::GraphReplayControls {
            reference_budget,
            identity,
            replay_limits,
            cancel,
        },
    )?;
    Ok(SourceRequest {
        packages,
        selections: temporal_clock_selections,
        cancel,
        subject,
    })
}

/// Replay the graph evidence against the package of this same request.
#[implements("FR-170-AC-5", "FR-170-AC-7")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-1051-AC-4")]
pub fn replay_model_graph<'a>(step: GraphReplay<'a>) -> GraphVerdict<'a> {
    replay_model_graph_with_temporal_selections(step)
}

/// The original source inputs or the compilation the checker requested.
/// The default entry supplies an empty selection and a fresh cancellation handle.
pub type GraphReplay<'a> = SourcePhase<
    (
        ReplayRequestWire,
        &'a ModelPackageInput,
        &'a ModelTraceSubject,
        &'a [fsl_package_base::TemporalClockSelection],
        &'a PackageProvision,
        Option<&'a fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
        Option<Option<&'a filament_exact::ObjectReference>>,
        Option<fsl_eval::simulation::model::ReferenceBudget>,
        filament_semantic_value::identity_limits::IdentityLimits,
        ReplayLimits,
        &'a Cancel,
    ),
    SourceResult<GraphInput<'a>>,
>;

/// Compilation is a request for work, never a successful graph verdict.
pub type GraphVerdict<'a> =
    Result<ControlFlow<ReplayResult, SourceRequest<'a, GraphInput<'a>>>, ReplayRefusal>;

/// Replay a graph with the original temporal selections.
pub fn replay_model_graph_with_temporal_selections<'a>(step: GraphReplay<'a>) -> GraphVerdict<'a> {
    replay_model_graph_with_cancel_and_temporal_selections(step)
}

/// Admit the envelope once and check the retained evidence after compilation.
#[implements("FR-170-AC-5", "FR-170-AC-7")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-1051-AC-4")]
pub fn replay_model_graph_with_cancel_and_temporal_selections<'a>(
    step: GraphReplay<'a>,
) -> GraphVerdict<'a> {
    match step {
        SourcePhase::Input((
            wire,
            packages,
            subject,
            selections,
            provision,
            expected,
            expected_over,
            reference_budget,
            identity,
            limits,
            cancel,
        )) => prepare_model_graph(
            wire,
            GraphReplayEvidence {
                packages,
                subject,
                temporal_clock_selections: selections,
                provision,
                expected,
                expected_over,
            },
            reference_budget,
            identity,
            limits,
            cancel,
        )
        .map(ControlFlow::Continue),
        SourcePhase::Compiled(source) => check_graph(source).map(ControlFlow::Break),
    }
}

#[implements("FR-170-AC-4", "FR-170-AC-5", "FR-170-AC-7")]
fn check_graph(source: SourceResult<GraphInput<'_>>) -> Result<ReplayResult, ReplayRefusal> {
    let compiled = source.compiled?;
    graph_replay::check_graph(source.subject, &compiled)
}

/// Replay source graph evidence using the owning request's work and retention limits.
pub fn replay_model_graph_with_owner(
    wire: ReplayRequestWire,
    packages: &ModelPackageInput,
    subject: &ModelTraceSubject,
    selections: &[fsl_package_base::TemporalClockSelection],
    provision: &PackageProvision,
    expected: Option<&fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&filament_exact::ObjectReference>>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
    cancel: &Cancel,
    output_owner: &mut OutputAdmission,
    retained: &fsl_foundation::budget::Budget,
) -> Result<ReplayResult, ReplayRefusal> {
    let input = prepare_model_graph(
        wire,
        GraphReplayEvidence {
            packages,
            subject,
            temporal_clock_selections: selections,
            provision,
            expected,
            expected_over,
        },
        reference_budget,
        identity,
        replay_limits,
        cancel,
    )?;
    let source = input.compile();
    let compiled = source.compiled?;
    graph_replay::check_graph_with_owner_and_retained(
        source.subject,
        &compiled,
        output_owner,
        retained,
    )
}
