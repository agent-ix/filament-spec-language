// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete native arena operations shared by observational and native execution.

use super::{
    RealizabilityOperations, RealizabilityOutcome, RealizabilityRequest,
    RealizabilityRoutePreparation,
};
use crate::protocol_analysis::arena::vocabulary::{ArenaNames, FindingValue, RoleStep};
use crate::protocol_analysis::arena::{self, Arena, ArenaError, Seen};
use crate::protocol_analysis::{
    replay_realizability_counterexample, AssessedRoot, AssessedRootDraft, ProtocolPremises,
    RealizabilityCounterexample, RealizabilityDisagreement, RealizabilityWitness, RunBudget,
};
use filament_contract_model::CheckedPackage as IrCheckedPackage;
use filament_exact::Cancel;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_engine::execute::ReplayRefusal;
use ix_trace_rs::implements;
type RealizabilityRefusal = super::RealizabilityRefusal<ReplayRefusal>;

pub(super) struct ProtocolRealizabilityOperations<'a> {
    pub(super) route: &'a dyn RealizabilityRoutePreparation,
}

fn refusal_from_arena(error: ArenaError) -> RealizabilityRefusal {
    match error {
        ArenaError::WitnessComparison(refusal) => RealizabilityRefusal::Comparison(*refusal),
        ArenaError::WitnessCodec(error) => {
            RealizabilityRefusal::Comparison(ReplayRefusal::WitnessCodec(error))
        }
        ArenaError::Protocol(refusal) => RealizabilityRefusal::Protocol(refusal),
        ArenaError::Admission(failure) => {
            RealizabilityRefusal::Comparison(ReplayRefusal::OutputAdmission(failure))
        }
        ArenaError::ValueCopy(original) => {
            RealizabilityRefusal::Comparison(ReplayRefusal::ValueMaterialization(original))
        }
        ArenaError::View(refusal) => RealizabilityRefusal::View(refusal),
        ArenaError::Stopped(stop) => RealizabilityRefusal::Stopped(stop),
        ArenaError::UnnamedNode(path) => RealizabilityRefusal::UnnamedNode(path),
    }
}

impl RealizabilityOperations for ProtocolRealizabilityOperations<'_> {
    type ComparisonError = ReplayRefusal;
    type Arena<'system, 'model>
        = Arena<'system, 'model>
    where
        'model: 'system;
    type History = Seen;
    type Root = AssessedRoot;

    #[implements("FR-571-AC-4")]
    fn premises(
        &self,
        package: &IrCheckedPackage,
        protocol: &filament_contract_model::CheckedNodeId,
    ) -> Result<ProtocolPremises, RealizabilityRefusal> {
        self.route
            .premises(package, protocol)
            .map_err(RealizabilityRefusal::Premises)
    }

    #[implements("FR-571-AC-4")]
    fn arena_names(
        &self,
        package: &IrCheckedPackage,
        protocol: &filament_contract_model::CheckedNodeId,
        premises: &ProtocolPremises,
    ) -> Result<ArenaNames, RealizabilityRefusal> {
        self.route
            .arena_names(package, protocol, premises)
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
    ) -> Result<SeparatingWitnessRecord, RealizabilityRefusal> {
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
    ) -> Result<Vec<crate::protocol_analysis::ObservationClass>, RealizabilityRefusal> {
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
        key: &crate::protocol_analysis::ProtocolAnalysisKey,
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
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::realize(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        cancel,
        output_admission,
    )
}

#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub(super) fn realize_accounted(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::realize_accounted(
        &ProtocolRealizabilityOperations { route },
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
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    edit: &dyn Fn(&mut RealizabilityCounterexample),
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::realize_tampered(
        &ProtocolRealizabilityOperations { route },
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
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    counterexample: &RealizabilityCounterexample,
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
) -> Result<Option<Result<(), RealizabilityDisagreement>>, RealizabilityRefusal> {
    super::replay_counterexample(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        counterexample,
        output_admission,
    )
}

/// Replay a strategy witness over the request's analyzer-owned arena.
#[implements("FSpec-FR-331-AC-87")]
pub fn replay_strategy(
    package: &IrCheckedPackage,
    request: RealizabilityRequest<'_>,
    witness: &RealizabilityWitness,
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::replay_strategy(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        witness,
        output_admission,
    )
}
