// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-bound admission and resumption for model and protocol traces.

use crate::certificate::source::{Compilation, SourcePhase, SourceRequest, SourceResult};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{model::ReferenceBudget, protocol::ProtocolTransition};
use fsl_replay_base::{
    bounds::ReplayLimits,
    model_check::{
        counterexample::TemporalCounterexample, replay::vocabulary::ProtocolTraceSubject,
    },
    target::ModelSubjectTarget,
    witness::{FamilyPayload, WitnessEnvelope},
};
use fsl_replay_certificate_check::model_check::replay::ModelTraceReplayResult;
use fsl_replay_certificate_check::{
    execute::ReplayRefusal,
    model_check::replay::{self, poll_cancel, ModelTraceEvidence},
    request::decoder::ReplayRequestWire,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;
use std::borrow::Borrow;
use std::ops::ControlFlow;

/// Only the original selector branch can resume a compiled trace. The marker
/// lives here so the independent preflight never takes a caller-chosen type.
pub struct Selected<T, S>(T, std::marker::PhantomData<S>);

impl<T: AsRef<Compilation>, S> AsRef<Compilation> for Selected<T, S> {
    fn as_ref(&self) -> &Compilation {
        self.0.as_ref()
    }
}

type TraceInput<'a, 'b, P, S = ()> = Selected<replay::TraceInput<'a, 'b, P>, S>;
type ProtocolInput<'a, 'b, P, S = ()> = Selected<replay::ProtocolInput<'a, 'b, P>, S>;

/// FR-128: replay `envelope`'s model counterexample over `subject`, with
/// FR-098's request `wire` supplying the package reference, the byte
/// provision (domain packages by package identity and initial-state snapshots by
/// document labels) and the limits. Replay reads the authored clause's atoms
/// from its own recompiled package and admitted model (FR-125).
///
/// Refuses, with no partial result, when the request does not decode, by
/// FR-098's recompile rules, for a counterexample
/// of a clause the recompiled package does not hold or whose occurrence or
/// fairness set differ, when the subject does not admit (FR-106's record),
/// on an `initial_state` outside the subject, on a step that is not
/// enabled, on a post-state key no successor has, on a loop that does
/// not close, on a `terminal-stutter` loop at a state that is not terminal,
/// and on an unfair lasso. An expansion that stops while replaying
/// completes no value and settles `NoValue`.
/// The envelope may retain the native payload by value or borrow it; replay
/// reads the same original payload through either representation.
///
/// # Errors
///
/// [`ReplayRefusal`] as above.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
pub fn replay_model_trace<'a, 'b, P: FamilyPayload + Borrow<TemporalCounterexample>>(
    step: ModelReplay<'a, 'b, P>,
) -> TraceVerdict<'a, TraceInput<'a, 'b, P>> {
    if let SourcePhase::Input((_, _, _, _, _, _, _, ctx)) = &step {
        poll_cancel(ctx)?;
    }
    replay_model_trace_with_temporal_selections(step)
}

/// The branch and its evidence are retained through the requested compilation.
pub type ModelReplay<'a, 'b, P, S = ()> = SourcePhase<
    (
        ReplayRequestWire,
        &'a ModelPackageInput,
        S,
        ModelTraceEvidence<'a, P>,
        Option<ReferenceBudget>,
        &'a [fsl_package_base::TemporalClockSelection],
        ReplayLimits,
        &'a mut EvalContext<'b>,
    ),
    SourceResult<TraceInput<'a, 'b, P, S>>,
>;

/// Either the verdict or a request for the source of this exact witness.
pub type TraceVerdict<'a, T> =
    Result<ControlFlow<ModelTraceReplayResult, SourceRequest<'a, T>>, ReplayRefusal>;

/// Check a model trace with explicitly selected clocks.
#[implements(
    "FR-1051-AC-4",
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13"
)]
#[implements("FR-128-AC-20")]
#[implements("FR-1051-AC-20")]
pub fn replay_model_trace_with_temporal_selections<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample>,
>(
    step: ModelReplay<'a, 'b, P>,
) -> TraceVerdict<'a, TraceInput<'a, 'b, P>> {
    match step {
        SourcePhase::Input((wire, packages, (), evidence, budget, clocks, limits, ctx)) => {
            prepare_model_trace(
                wire,
                packages,
                None,
                evidence,
                budget,
                TraceReplayControls {
                    temporal_selections: clocks,
                    replay_limits: limits,
                    ctx,
                },
            )
            .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(source) => {
            replay_model_trace_with_target(source).map(ControlFlow::Break)
        }
    }
}

/// Replay the typed subject with the same target and envelope through compilation.
#[implements("FR-071-AC-34", "FR-128-AC-19")]
pub fn replay_model_subject<'a, 'b, P: FamilyPayload + Borrow<TemporalCounterexample>>(
    step: ModelReplay<'a, 'b, P, ModelSubjectTarget>,
) -> TraceVerdict<'a, TraceInput<'a, 'b, P, ModelSubjectTarget>> {
    match step {
        SourcePhase::Input((wire, packages, target, evidence, budget, clocks, limits, ctx)) => {
            prepare_model_trace(
                wire,
                packages,
                Some(target),
                evidence,
                budget,
                TraceReplayControls {
                    temporal_selections: clocks,
                    replay_limits: limits,
                    ctx,
                },
            )
            .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(source) => {
            replay_model_trace_with_target(source).map(ControlFlow::Break)
        }
    }
}

/// Original clock selections, effective replay limits and cancellation.
struct TraceReplayControls<'a, 'b> {
    temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
    replay_limits: ReplayLimits,
    ctx: &'a mut EvalContext<'b>,
}

/// Validate the target before recompiling the source request.
#[implements("FR-071-AC-34", "FR-128-AC-19", "FR-128-AC-20")]
fn prepare_model_trace<'a, 'b, P: FamilyPayload + Borrow<TemporalCounterexample>, S>(
    wire: ReplayRequestWire,
    packages: &'a ModelPackageInput,
    model_target: Option<ModelSubjectTarget>,
    evidence: ModelTraceEvidence<'a, P>,
    reference_budget: Option<ReferenceBudget>,
    controls: TraceReplayControls<'a, 'b>,
) -> Result<SourceRequest<'a, TraceInput<'a, 'b, P, S>>, ReplayRefusal> {
    let TraceReplayControls {
        temporal_selections,
        replay_limits,
        ctx,
    } = controls;
    let bounds = ctx.bounds();
    let subject = replay::preflight_model_trace(
        wire,
        packages,
        model_target,
        evidence,
        reference_budget,
        replay_limits,
        ctx,
    )?;
    Ok(SourceRequest {
        packages,
        selections: temporal_selections,
        bounds,
        subject: Selected(subject, std::marker::PhantomData),
    })
}

#[implements(
    "FR-128-AC-1",
    "FR-128-AC-4",
    "FR-128-AC-5",
    "FR-128-AC-13",
    "FR-128-AC-20"
)]
fn replay_model_trace_with_target<P: FamilyPayload + Borrow<TemporalCounterexample>, S>(
    source: SourceResult<TraceInput<'_, '_, P, S>>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let compiled = source
        .compiled
        .map_err(|error| replay::trace_refusal(&source.subject.0, error))?;
    replay::check_model_trace(source.subject.0, &compiled)
}

/// The selected protocol occurrence travels with its model root.
pub type ProtocolReplayInput<'a, 'b, P, S = ()> = SourcePhase<
    (
        ReplayRequestWire,
        &'a ModelPackageInput,
        S,
        &'a ProtocolTraceSubject,
        &'a WitnessEnvelope<P>,
        Option<ReferenceBudget>,
        &'a [fsl_package_base::TemporalClockSelection],
        ReplayLimits,
        &'a mut EvalContext<'b>,
    ),
    SourceResult<ProtocolInput<'a, 'b, P, S>>,
>;

/// Check the protocol occurrence bound to the supplied model root.
#[implements("FR-071-AC-34", "FR-941-AC-8")]
pub fn replay_protocol_trace_from_model_subject<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    step: ProtocolReplayInput<'a, 'b, P, ModelSubjectTarget>,
) -> TraceVerdict<'a, ProtocolInput<'a, 'b, P, ModelSubjectTarget>> {
    match step {
        SourcePhase::Input((
            wire,
            packages,
            target,
            subject,
            envelope,
            budget,
            clocks,
            limits,
            ctx,
        )) => prepare_protocol_trace(
            wire,
            packages,
            Some((target, None)),
            subject,
            envelope,
            budget,
            TraceReplayControls {
                temporal_selections: clocks,
                replay_limits: limits,
                ctx,
            },
        )
        .map(ControlFlow::Continue),
        SourcePhase::Compiled(source) => replay_protocol_trace(source).map(ControlFlow::Break),
    }
}

/// Check the protocol subject with the selected temporal clocks.
#[implements("FR-071-AC-34", "FR-217-AC-1", "FR-730-AC-1")]
pub fn replay_protocol_model_subject_with_temporal_selections<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    step: ProtocolReplayInput<'a, 'b, P, (ModelSubjectTarget, &'a OccurrenceKey)>,
) -> TraceVerdict<'a, ProtocolInput<'a, 'b, P, (ModelSubjectTarget, &'a OccurrenceKey)>> {
    match step {
        SourcePhase::Input((
            wire,
            packages,
            (target, occurrence),
            subject,
            envelope,
            budget,
            clocks,
            limits,
            ctx,
        )) => prepare_protocol_trace(
            wire,
            packages,
            Some((target, Some(occurrence))),
            subject,
            envelope,
            budget,
            TraceReplayControls {
                temporal_selections: clocks,
                replay_limits: limits,
                ctx,
            },
        )
        .map(ControlFlow::Continue),
        SourcePhase::Compiled(source) => replay_protocol_trace(source).map(ControlFlow::Break),
    }
}

/// Select a protocol trace from the original envelope or a typed model subject.
#[implements(
    "FR-071-AC-34",
    "FR-941-AC-8",
    "FR-217-AC-1",
    "FR-730-AC-1",
    "FR-850-AC-2"
)]
fn prepare_protocol_trace<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
    S,
>(
    wire: ReplayRequestWire,
    packages: &'a ModelPackageInput,
    selection: Option<(ModelSubjectTarget, Option<&'a OccurrenceKey>)>,
    subject: &'a ProtocolTraceSubject,
    envelope: &'a WitnessEnvelope<P>,
    reference_budget: Option<ReferenceBudget>,
    controls: TraceReplayControls<'a, 'b>,
) -> Result<SourceRequest<'a, ProtocolInput<'a, 'b, P, S>>, ReplayRefusal> {
    let TraceReplayControls {
        temporal_selections,
        replay_limits,
        ctx,
    } = controls;
    let bounds = ctx.bounds();
    let subject = replay::preflight_protocol_trace(
        fsl_replay_certificate_check::model_check::replay::ReplayRequestInput { wire, packages },
        selection,
        subject,
        envelope,
        fsl_replay_certificate_check::model_check::replay::ReplayControls {
            reference_budget,
            replay_limits,
            ctx,
        },
    )?;
    Ok(SourceRequest {
        packages,
        selections: temporal_selections,
        bounds,
        subject: Selected(subject, std::marker::PhantomData),
    })
}

/// FR-217 (ADR-027 PX-2): replay `envelope`'s protocol counterexample over
/// `subject` by [`replay_model_trace`]'s rules, re-executing each step
/// through the subject's protocol system under its resolved memory models
/// and store buffer bound (FR-227): a step whose recomputed post-state
/// differs under them refuses on its state key, and one whose recomputed
/// memory component differs from the one it carries refuses
/// [`ModelTraceRefusal::MemoryComponent`] (ADR-025 MK-2). An authored
/// clause's payload carries the fairness set the recompiled clause and
/// protocol give, scheduler constraints included (FR-212), and a lasso's
/// loop must be fair under it over FR-212's classes, enabledness read from
/// the protocol system at every loop state. For a deadlock it checks that
/// no protocol step is enabled at the last state, that some protocol
/// instance is live there, and that the blocked threads recompute equal to
/// the payload's.
///
/// # Errors
///
/// [`ReplayRefusal`] as [`replay_model_trace`] returns it; a protocol that
/// does not build refuses with its own code, a payload fairness set that
/// differs from the recompiled one refuses `stale_dependency`/
/// `content-mismatch`, and an unfair lasso `invalid_runtime_input`/
/// `invalid-value`.
///
/// `temporal_clock_selections` are the explicit clock configurations the
/// recompilation reads.
#[implements(
    "FR-1051-AC-4",
    "FR-217-AC-1",
    "FR-217-AC-2",
    "FR-217-AC-3",
    "FR-217-AC-10"
)]
#[implements("FR-1051-AC-20")]
pub fn replay_protocol_trace_with_temporal_selections<
    'a,
    'b,
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
>(
    step: ProtocolReplayInput<'a, 'b, P>,
) -> TraceVerdict<'a, ProtocolInput<'a, 'b, P>> {
    match step {
        SourcePhase::Input((
            wire,
            packages,
            (),
            subject,
            envelope,
            budget,
            clocks,
            limits,
            ctx,
        )) => prepare_protocol_trace(
            wire,
            packages,
            None,
            subject,
            envelope,
            budget,
            TraceReplayControls {
                temporal_selections: clocks,
                replay_limits: limits,
                ctx,
            },
        )
        .map(ControlFlow::Continue),
        SourcePhase::Compiled(source) => replay_protocol_trace(source).map(ControlFlow::Break),
    }
}

#[implements("FR-217-AC-1", "FR-217-AC-2", "FR-217-AC-3", "FR-217-AC-10")]
fn replay_protocol_trace<
    P: FamilyPayload + Borrow<TemporalCounterexample<ProtocolTransition>>,
    S,
>(
    source: SourceResult<ProtocolInput<'_, '_, P, S>>,
) -> Result<ModelTraceReplayResult, ReplayRefusal> {
    let compiled = source.compiled?;
    replay::check_protocol_trace(source.subject.0, &compiled)
}
