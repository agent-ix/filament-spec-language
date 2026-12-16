// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer integration for independent realizability counterexample replay.

use filament_contract_model::CheckedPackageV2;
use fsl_replay::protocol_analysis::ProtocolPremises;
use ix_trace_rs::implements;

#[cfg(feature = "test-support")]
pub use fsl_replay_engine::protocol_analysis::realize::realize_tampered_observing as realize_tampered;
pub use fsl_replay_engine::protocol_analysis::realize::{
    realize_observing as realize, replay_counterexample_observing as replay_counterexample,
    replay_strategy_observing as replay_strategy,
};

/// Read the constructs of the clause that the evaluator steps only up to a
/// bound: `activation on each`, then each replicated role.
#[implements("FR-578-AC-3")]
fn dynamic_constructs(
    package: &CheckedPackageV2,
    protocol: &filament_contract_model::CheckedNodeId,
) -> Result<Vec<fsl_replay::UnsteppedConstruct>, fsl_package::protocol_view::ViewRefusal> {
    use fsl_package::protocol_view::{
        clause_activation, protocol_view, role_is_replicated, ClauseActivation, ViewRefusal,
    };
    let view = protocol_view(package, protocol)?;
    let node = |id: &filament_contract_model::CheckedNodeId| {
        package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| &node.node_id == id)
            .ok_or_else(|| ViewRefusal::UnknownProtocol { node: id.clone() })
    };
    let mut found = Vec::new();
    if clause_activation(node(view.clause())?)? == ClauseActivation::Each {
        found.push(fsl_replay::UnsteppedConstruct::ActivationOnEach(
            view.clause().clone(),
        ));
    }
    for role in view.roles() {
        if role_is_replicated(node(role)?)? {
            found.push(fsl_replay::UnsteppedConstruct::ReplicatedRole(
                (*role).clone(),
            ));
        }
    }
    Ok(found)
}

/// FR-578: build the analyzer-owned names and dynamic construct view before
/// handing the evaluator subject to the engine's finite step walker.
#[implements(
    "FR-578-AC-1",
    "FR-578-AC-2",
    "FR-578-AC-3",
    "FR-578-AC-4",
    "FR-578-AC-7"
)]
pub fn protocol_step_view(
    package: &CheckedPackageV2,
    protocol: &filament_contract_model::CheckedNodeId,
    subject: &fsl_eval::model_subject::ProtocolSubject<'_>,
    max_states: usize,
) -> Result<fsl_replay::ProtocolStepView, fsl_replay::StepViewRefusal> {
    let unstepped = dynamic_constructs(package, protocol)?;
    let names = fsl_replay::spine::arena_names(package, protocol, &ProtocolPremises::default())?;
    fsl_engine_protocol::protocol_analysis::step_view::protocol_step_view(
        unstepped, &names, subject, max_states,
    )
}

/// Project the linked protocol onto sends and receives on the selected
/// checked channels. All other steps are internal. Only this observer,
/// which reads no occurrence identities, may use the returned graph.
///
/// # Errors
/// Returns the exact view's refusals, counting FR-205 classes for the limit.
#[implements("FR-578-AC-8")]
pub fn protocol_refinement_view<'a>(
    package: &CheckedPackageV2,
    protocol: &filament_contract_model::CheckedNodeId,
    subject: &fsl_eval::model_subject::ProtocolSubject<'a>,
    visible_channels: &[filament_contract_model::CheckedNodeId],
    max_states: usize,
) -> Result<super::ProtocolRefinementView<'a>, fsl_replay::StepViewRefusal> {
    let unstepped = dynamic_constructs(package, protocol)?;
    let names = fsl_replay::spine::arena_names(package, protocol, &ProtocolPremises::default())?;
    fsl_engine_protocol::protocol_analysis::step_view::protocol_refinement_view(
        unstepped,
        names,
        subject,
        visible_channels,
        max_states,
    )
}
