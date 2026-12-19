// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer integration for independent realizability counterexample replay.

use filament_contract_model::{CheckedNodeId, CheckedPackage as IrCheckedPackage};
use filament_exact::Cancel;
use fsl_engine_protocol::protocol_analysis::realize::RealizabilityRoutePreparation;
use fsl_replay::{
    protocol_analysis::{
        ProtocolPremises, RealizabilityCounterexample, RealizabilityOutcome, RealizabilityRefusal,
        RealizabilityRequest, RealizabilityWitness,
    },
    ReplayRefusal,
};
use ix_trace_rs::implements;

pub(crate) struct AnalyzerRoutePreparation;

impl RealizabilityRoutePreparation for AnalyzerRoutePreparation {
    fn premises(
        &self,
        package: &IrCheckedPackage,
        protocol: &CheckedNodeId,
    ) -> Result<ProtocolPremises, fsl_replay_base::protocol_analysis::vocabulary::PremiseRefusal>
    {
        fsl_replay::spine::protocol_premises_from_view(package, protocol)
    }

    fn arena_names(
        &self,
        package: &IrCheckedPackage,
        protocol: &CheckedNodeId,
        premises: &ProtocolPremises,
    ) -> Result<
        fsl_replay_base::protocol_analysis::arena::vocabulary::ArenaNames,
        fsl_package::protocol_view::ViewRefusal,
    > {
        fsl_replay::spine::arena_names(package, protocol, premises)
    }
}

/// Run the native realizability algorithm using analyzer-owned route preparation.
pub fn realize(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal<ReplayRefusal>> {
    fsl_engine_protocol::protocol_analysis::realize::realize_observing(
        package,
        request,
        cancel,
        output,
        &AnalyzerRoutePreparation,
    )
}

/// Replay a counterexample under the analyzer-owned route preparation.
pub fn replay_counterexample(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    counterexample: &RealizabilityCounterexample,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<
    Option<
        Result<
            (),
            fsl_replay_base::protocol_analysis::realizability_replay::vocabulary::RealizabilityDisagreement,
        >,
    >,
    RealizabilityRefusal<ReplayRefusal>,
>{
    fsl_engine_protocol::protocol_analysis::realize::replay_counterexample_observing(
        package,
        request,
        counterexample,
        output,
        &AnalyzerRoutePreparation,
    )
}

/// Replay a strategy witness under the analyzer-owned route preparation.
pub fn replay_strategy(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    witness: &RealizabilityWitness,
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal<ReplayRefusal>> {
    fsl_engine_protocol::protocol_analysis::realize::replay_strategy_observing(
        package,
        request,
        witness,
        output,
        &AnalyzerRoutePreparation,
    )
}

/// Run a test-only edited counterexample using analyzer-owned route preparation.
#[cfg(feature = "test-support")]
pub fn realize_tampered(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    output: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal<ReplayRefusal>> {
    fsl_engine_protocol::protocol_analysis::realize::realize_tampered_observing(
        package,
        request,
        edit,
        output,
        &AnalyzerRoutePreparation,
    )
}

/// Read the constructs of the clause that the evaluator steps only up to a
/// bound: `activation on each`, then each replicated role.
#[implements("FR-578-AC-3")]
fn dynamic_constructs(
    package: &IrCheckedPackage,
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
    package: &IrCheckedPackage,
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
    package: &IrCheckedPackage,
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
