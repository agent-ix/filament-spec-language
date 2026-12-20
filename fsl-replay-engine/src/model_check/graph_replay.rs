// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-bound graph replay. Only a private compilation can resume this entry.

use crate::certificate::source::{Compilation, SourcePhase, SourceRequest, SourceResult};
use fsl_eval::context::EvalContext;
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

/// Original model owners and graph evidence borrowed for preflight.
struct GraphReplayEvidence<'a> {
    packages: &'a ModelPackageInput,
    subject: &'a ModelTraceSubject,
    temporal_clock_selections: &'a [fsl_package_base::TemporalClockSelection],
    provision: &'a PackageProvision,
    expected: Option<&'a fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcome>,
    expected_over: Option<Option<&'a filament_exact::ObjectReference>>,
}

/// The admitted graph input and the route's context it is checked under
/// after compilation.
pub struct GraphSubject<'a, 'b> {
    input: GraphInput<'a>,
    ctx: &'a mut EvalContext<'b>,
}

impl AsRef<Compilation> for GraphSubject<'_, '_> {
    fn as_ref(&self) -> &Compilation {
        self.input.as_ref()
    }
}

/// Validate the graph envelope before the producer recompiles the request.
#[implements("FR-170-AC-4")]
fn prepare_model_graph<'a, 'b>(
    wire: ReplayRequestWire,
    evidence: GraphReplayEvidence<'a>,
    reference_budget: Option<fsl_eval::simulation::model::ReferenceBudget>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    replay_limits: ReplayLimits,
    ctx: &'a mut EvalContext<'b>,
) -> Result<SourceRequest<'a, GraphSubject<'a, 'b>>, ReplayRefusal> {
    let GraphReplayEvidence {
        packages,
        subject,
        temporal_clock_selections,
        provision,
        expected,
        expected_over,
    } = evidence;
    let bounds = ctx.bounds();
    let input = graph_replay::preflight_graph(
        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput { wire, packages },
        subject,
        provision,
        expected,
        expected_over,
        fsl_replay_certificate_check::model_check::graph_replay::GraphReplayControls {
            reference_budget,
            identity,
            replay_limits,
            ctx: &mut *ctx,
        },
    )?;
    Ok(SourceRequest {
        packages,
        selections: temporal_clock_selections,
        bounds,
        subject: GraphSubject { input, ctx },
    })
}

/// Replay the graph evidence against the package of this same request.
#[implements("FR-170-AC-5", "FR-170-AC-7")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-1051-AC-4")]
pub fn replay_model_graph<'a, 'b>(step: GraphReplay<'a, 'b>) -> GraphVerdict<'a, 'b> {
    replay_model_graph_with_temporal_selections(step)
}

/// The original source inputs or the compilation the checker requested.
/// Every entry carries the route's context over the caller's cancellation.
pub type GraphReplay<'a, 'b> = SourcePhase<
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
        &'a mut EvalContext<'b>,
    ),
    SourceResult<GraphSubject<'a, 'b>>,
>;

/// Compilation is a request for work, never a successful graph verdict.
pub type GraphVerdict<'a, 'b> =
    Result<ControlFlow<ReplayResult, SourceRequest<'a, GraphSubject<'a, 'b>>>, ReplayRefusal>;

/// Replay a graph with the original temporal selections.
pub fn replay_model_graph_with_temporal_selections<'a, 'b>(
    step: GraphReplay<'a, 'b>,
) -> GraphVerdict<'a, 'b> {
    replay_model_graph_with_cancel_and_temporal_selections(step)
}

/// Admit the envelope once and check the retained evidence after compilation.
#[implements("FR-170-AC-5", "FR-170-AC-7")]
#[implements("FR-1051-AC-20", "FR-1051-AC-21")]
#[implements("FR-1051-AC-4")]
pub fn replay_model_graph_with_cancel_and_temporal_selections<'a, 'b>(
    step: GraphReplay<'a, 'b>,
) -> GraphVerdict<'a, 'b> {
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
            ctx,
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
            ctx,
        )
        .map(ControlFlow::Continue),
        SourcePhase::Compiled(source) => check_graph(source).map(ControlFlow::Break),
    }
}

#[implements("FR-170-AC-4", "FR-170-AC-5", "FR-170-AC-7")]
fn check_graph(source: SourceResult<GraphSubject<'_, '_>>) -> Result<ReplayResult, ReplayRefusal> {
    let compiled = source.compiled?;
    let GraphSubject { input, ctx } = source.subject;
    graph_replay::check_graph(input, &compiled, ctx)
}
