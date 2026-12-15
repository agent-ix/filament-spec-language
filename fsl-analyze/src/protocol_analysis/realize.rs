// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer integration for independent realizability counterexample replay.

use filament_contract_model::CheckedPackageV2;
use filament_exact::Cancel;
use fsl_engine_protocol::protocol_analysis::realize::RealizabilityOperations;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::protocol_analysis::arena::vocabulary::{ArenaNames, FindingValue, RoleStep};
use fsl_replay::protocol_analysis::arena::{self, Arena, ArenaError, Seen};
use fsl_replay::protocol_analysis::{
    replay_realizability_counterexample, AssessedRoot, AssessedRootDraft, ProtocolPremises,
    RealizabilityCounterexample, RealizabilityDisagreement, RealizabilityWitness, RunBudget,
};
use ix_trace_rs::implements;

use super::{RealizabilityOutcome, RealizabilityRefusal, RealizabilityRequest};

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

/// The analyzer owns every binding from the protocol engine to the replay
/// arena and its request-funded errors.
struct ProtocolRealizabilityOperations;

fn refusal_from_arena(error: ArenaError) -> RealizabilityRefusal {
    match error {
        ArenaError::WitnessComparison(refusal) => RealizabilityRefusal::Comparison(*refusal),
        ArenaError::WitnessCodec(error) => {
            RealizabilityRefusal::Comparison(fsl_replay::ReplayRefusal::WitnessCodec(error))
        }
        ArenaError::Protocol(refusal) => RealizabilityRefusal::Protocol(refusal),
        ArenaError::Admission(failure) => {
            RealizabilityRefusal::Comparison(fsl_replay::ReplayRefusal::OutputAdmission(failure))
        }
        ArenaError::ValueCopy(original) => RealizabilityRefusal::Comparison(
            fsl_replay::ReplayRefusal::ValueMaterialization(original),
        ),
        ArenaError::View(refusal) => RealizabilityRefusal::View(refusal),
        ArenaError::Stopped(stop) => RealizabilityRefusal::Stopped(stop),
        ArenaError::UnnamedNode(path) => RealizabilityRefusal::UnnamedNode(path),
    }
}

impl RealizabilityOperations for ProtocolRealizabilityOperations {
    type ComparisonError = fsl_replay::ReplayRefusal;
    type Arena<'system, 'model>
        = Arena<'system, 'model>
    where
        'model: 'system;
    type History = Seen;
    type Root = AssessedRoot;

    #[implements("FR-571-AC-4")]
    fn premises(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
    ) -> Result<ProtocolPremises, RealizabilityRefusal> {
        fsl_replay::spine::protocol_premises_from_view(package, protocol)
            .map_err(RealizabilityRefusal::Premises)
    }

    #[implements("FR-571-AC-4")]
    fn arena_names(
        &self,
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
        premises: &ProtocolPremises,
    ) -> Result<ArenaNames, RealizabilityRefusal> {
        fsl_replay::spine::arena_names(package, protocol, premises)
            .map_err(RealizabilityRefusal::View)
    }

    #[implements("FSpec-FR-331-AC-87")]
    fn assessed_root(
        &self,
        draft: Option<AssessedRootDraft>,
    ) -> Result<Self::Root, RealizabilityRefusal> {
        AssessedRoot::new(draft).map_err(RealizabilityRefusal::Missing)
    }

    #[implements("FSpec-FR-331-AC-87")]
    fn record(
        &self,
        root: &Self::Root,
        obligation: &filament_contract_model::CheckedNodeId,
        position: usize,
    ) -> Result<fsl_replay::SeparatingWitnessRecord, RealizabilityRefusal> {
        root.record(obligation, position)
            .map_err(RealizabilityRefusal::Missing)
    }

    fn arena<'system, 'model>(
        &self,
        system: &'system fsl_eval::simulation::protocol::ProtocolSystem<
            'model,
            fsl_eval::simulation::protocol::Sc,
        >,
        names: ArenaNames,
    ) -> Self::Arena<'system, 'model>
    where
        'model: 'system,
    {
        Arena { system, names }
    }

    fn system<'borrow, 'system, 'model>(
        &'borrow self,
        arena: &'borrow Self::Arena<'system, 'model>,
    ) -> &'borrow fsl_eval::simulation::protocol::ProtocolSystem<
        'model,
        fsl_eval::simulation::protocol::Sc,
    >
    where
        'model: 'system,
    {
        arena.system
    }

    fn names<'borrow, 'system, 'model>(
        &'borrow self,
        arena: &'borrow Self::Arena<'system, 'model>,
    ) -> &'borrow ArenaNames
    where
        'model: 'system,
    {
        &arena.names
    }

    fn history(&self, roles: usize) -> Self::History {
        Seen::new(roles)
    }

    #[implements("FR-571-AC-4")]
    fn bind<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        state: &fsl_eval::simulation::protocol::ProtocolState<fsl_eval::simulation::protocol::Sc>,
        history: Self::History,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self::History, RealizabilityRefusal>
    where
        'model: 'system,
    {
        arena
            .bind(state, history, owner)
            .map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn extended(
        &self,
        history: &Self::History,
        step: Option<&RoleStep>,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Self::History, RealizabilityRefusal> {
        history.extended(step, owner).map_err(refusal_from_arena)
    }

    fn exceeds(&self, history: &Self::History, max_history: u64) -> bool {
        history.exceeds(max_history)
    }

    #[implements("FR-571-AC-4")]
    fn observations(
        &self,
        history: &Self::History,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Vec<fsl_replay::protocol_analysis::ObservationClass>, RealizabilityRefusal> {
        history.observations(owner).map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn classify<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        transition: &fsl_eval::simulation::protocol::ProtocolTransition,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Option<RoleStep>, RealizabilityRefusal>
    where
        'model: 'system,
    {
        arena
            .classify(transition, owner)
            .map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn finding_value(
        &self,
        findings: &[fsl_eval::simulation::model::ModelFinding],
    ) -> Option<FindingValue> {
        arena::finding_value(findings)
    }

    #[implements("FR-573-AC-2")]
    #[implements("FR-573-AC-3")]
    fn replay_counterexample<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        key: &fsl_replay::protocol_analysis::ProtocolAnalysisKey,
        root: &Self::Root,
        counterexample: &RealizabilityCounterexample,
        owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Result<(), RealizabilityDisagreement>, RealizabilityRefusal>
    where
        'model: 'system,
    {
        replay_realizability_counterexample(arena, key, root, counterexample, owner)
            .map_err(refusal_from_arena)
    }
}

/// Decide whether local strategies realize the protocol (FR-571).
///
/// # Errors
///
/// Retains the engine's admission and cancellation refusals.
#[implements("FR-276-AC-7")]
pub fn realize(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize(
        &ProtocolRealizabilityOperations,
        package,
        request,
        cancel,
        output_admission,
    )
}

#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub(crate) fn realize_accounted(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize_accounted(
        &ProtocolRealizabilityOperations,
        package,
        request,
        cancel,
        capture,
        output_admission,
    )
}

/// Pass forced refutations through `edit` before independent replay.
///
/// # Errors
///
/// Retains the engine's admission and replay refusals.
#[cfg(feature = "test-support")]
pub fn realize_tampered(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize_tampered(
        &ProtocolRealizabilityOperations,
        package,
        request,
        edit,
        output_admission,
    )
}

/// Replay a counterexample over the request's independently admitted arena.
///
/// # Errors
///
/// Retains the engine's admission and replay refusals.
pub fn replay_counterexample(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    counterexample: &RealizabilityCounterexample,
    output_admission: &mut OutputAdmission,
) -> Result<Option<Result<(), RealizabilityDisagreement>>, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::replay_counterexample(
        &ProtocolRealizabilityOperations,
        package,
        request,
        counterexample,
        output_admission,
    )
}

/// Replay a strategy witness over the request's analyzer-owned arena.
#[implements("FSpec-FR-331-AC-87")]
pub fn replay_strategy(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    witness: &RealizabilityWitness,
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::replay_strategy(
        &ProtocolRealizabilityOperations,
        package,
        request,
        witness,
        output_admission,
    )
}
