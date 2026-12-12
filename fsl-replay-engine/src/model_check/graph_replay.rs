// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-bound graph replay. Only a private compilation can resume this entry.

use crate::certificate::source::{SourcePhase, SourceRequest, SourceResult};
use filament_exact::Cancel;
use fsl_package_base::PackageProvision;
use fsl_replay_base::{
    bounds::ReplayLimits, certificate::subject::vocabulary::ModelTraceSubject,
    result::ReplayResult, witness::ReplaySource,
};
use fsl_replay_certificate_check::{
    execute::ReplayRefusal,
    model_check::graph_replay,
    request::decoder::{self, ReplayRequestWire},
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::ops::ControlFlow;

/// Checker-owned inputs for a source graph replay.
pub struct GraphInput<'a> {
    subject: &'a ModelTraceSubject,
    provision: &'a PackageProvision,
    cancel: &'a Cancel,
}

/// Validate the graph envelope before the producer recompiles the request.
#[implements("FR-170-AC-4")]
fn prepare_model_graph<'a>(
    wire: ReplayRequestWire,
    packages: &'a ModelPackageInput,
    subject: &'a ModelTraceSubject,
    temporal_clock_selections: &'a [fsl_package_base::TemporalClockSelection],
    provision: &'a PackageProvision,
    replay_limits: ReplayLimits,
    cancel: &'a Cancel,
) -> Result<SourceRequest<'a, GraphInput<'a>>, ReplayRefusal> {
    let request = decoder::decode(wire, replay_limits)?;
    let ReplaySource::ModelGraph(envelope) = request.source() else {
        return Err(ReplayRefusal::WrongModelGraphSource);
    };
    let envelope = envelope.as_ref();
    if request.obligation_identity() != envelope.claim_triple() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "obligation_identity",
        });
    }
    if request.profile_selections() != envelope.profile_selections() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "profile_selections",
        });
    }
    if request.declared_domains() != envelope.declared_domains() {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "declared_domains",
        });
    }

    Ok(SourceRequest::new(
        Ok(request),
        packages,
        temporal_clock_selections,
        replay_limits,
        GraphInput {
            subject,
            provision,
            cancel,
        },
    ))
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
        SourcePhase::Input((wire, packages, subject, selections, provision, limits, cancel)) => {
            prepare_model_graph(
                wire, packages, subject, selections, provision, limits, cancel,
            )
            .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(source) => check_graph(source).map(ControlFlow::Break),
    }
}

#[implements("FR-170-AC-4", "FR-170-AC-5", "FR-170-AC-7")]
fn check_graph(source: SourceResult<GraphInput<'_>>) -> Result<ReplayResult, ReplayRefusal> {
    let GraphInput {
        subject,
        provision,
        cancel,
    } = source.subject;
    let (request, caller, compiled) = source.compiled?;
    graph_replay::check_graph(
        subject,
        provision,
        cancel,
        &request,
        &caller,
        compiled.checked.package(),
        &compiled.packages,
    )
}
