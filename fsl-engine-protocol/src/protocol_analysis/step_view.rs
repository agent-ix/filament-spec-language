// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-578: the engine walker for a protocol step view. The analyzer reads
//! the clause's dynamic constructs and step names from the linked package,
//! then supplies them with the subject to the producer's step view.

use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames;
use fsl_replay_base::refinement::vocabulary::{
    ProtocolStepView, StepViewRefusal, UnsteppedConstruct,
};
mod implementation;
pub use implementation::projected::{
    ConcreteRefinementRun, ProtocolRefinementGraph, ProtocolRefinementView, RefinementEdge,
    RefinementLabel, RefinementPathError,
};
use implementation::step_view_over;
use ix_trace_rs::implements;

/// FR-578: read the stepped part of an already admitted protocol subject.
/// The analyzer supplies checked-package names and dynamic constructs.
///
/// # Errors
///
/// [`StepViewRefusal`] when the protocol cannot be read, the subject does
/// not admit, an expansion stops, a state is undetermined or cut, a step's
/// node has no unique name, or the protocol reaches more than `max_states`
/// states.
#[implements("FR-578-AC-1", "FR-578-AC-2", "FR-578-AC-4", "FR-578-AC-7")]
pub fn protocol_step_view(
    unstepped: Vec<UnsteppedConstruct>,
    names: &ArenaNames,
    subject: &ProtocolSubject<'_>,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolStepView, StepViewRefusal> {
    step_view_over(unstepped, names, subject, max_states, ctx)
}

/// Build the channel-only projection over an admitted protocol subject.
///
/// # Errors
/// Returns the exact view's refusals, bounding reachable FR-205 classes.
#[implements("FR-578-AC-8")]
pub fn protocol_refinement_view<'a>(
    unstepped: Vec<UnsteppedConstruct>,
    names: ArenaNames,
    subject: &ProtocolSubject<'a>,
    visible_channels: &[filament_contract_model::CheckedNodeId],
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<ProtocolRefinementView<'a>, StepViewRefusal> {
    implementation::projected::refinement_view_over(
        unstepped,
        names,
        subject,
        visible_channels,
        max_states,
        ctx,
    )
}
