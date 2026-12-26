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
    RealizabilityCounterexample, RealizabilityDisagreement, RealizabilityWitness,
};
use filament_contract_model::CheckedPackageV2;
use filament_exact::StorageLease;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::identity_text::WireLimits;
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
        package: &CheckedPackageV2,
        protocol: &filament_contract_model::CheckedNodeId,
    ) -> Result<ProtocolPremises, RealizabilityRefusal> {
        self.route
            .premises(package, protocol)
            .map_err(RealizabilityRefusal::Premises)
    }

    #[implements("FR-571-AC-4")]
    fn arena_names(
        &self,
        package: &CheckedPackageV2,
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

    fn history(
        &self,
        roles: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::History, RealizabilityRefusal> {
        Seen::new(roles, &WireLimits::new(ctx.bounds(), ctx.builder())).map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn bind<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        state: &fsl_eval::simulation::protocol::ProtocolState<fsl_eval::simulation::protocol::Sc>,
        history: Self::History,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::History, RealizabilityRefusal>
    where
        'model: 'system,
    {
        arena
            .bind(state, history, ctx.bounds())
            .map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn extended(
        &self,
        history: &Self::History,
        step: Option<&RoleStep>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::History, RealizabilityRefusal> {
        history
            .extended(step, &WireLimits::new(ctx.bounds(), ctx.builder()))
            .map_err(refusal_from_arena)
    }

    fn exceeds(&self, history: &Self::History, max_history: u64) -> bool {
        history.exceeds(max_history)
    }

    #[implements("FR-571-AC-4")]
    fn observations(
        &self,
        history: &Self::History,
        ctx: &EvalContext<'_>,
        storage: &mut StorageLease,
    ) -> Result<Vec<crate::protocol_analysis::ObservationClass>, RealizabilityRefusal> {
        history
            .observations(ctx.bounds(), storage)
            .map_err(refusal_from_arena)
    }

    #[implements("FR-571-AC-4")]
    fn classify<'system, 'model>(
        &self,
        arena: &Self::Arena<'system, 'model>,
        transition: &fsl_eval::simulation::protocol::ProtocolTransition,
        ctx: &EvalContext<'_>,
        storage: &mut StorageLease,
    ) -> Result<Option<RoleStep>, RealizabilityRefusal>
    where
        'model: 'system,
    {
        arena
            .classify(transition, ctx.bounds(), storage)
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
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), RealizabilityDisagreement>, RealizabilityRefusal>
    where
        'model: 'system,
    {
        replay_realizability_counterexample(arena, key, root, counterexample, owner, ctx)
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
    output_admission: &mut OutputAdmission,
    route: &dyn RealizabilityRoutePreparation,
    ctx: &mut EvalContext<'_>,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::realize(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        output_admission,
        ctx,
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
    route: &dyn RealizabilityRoutePreparation,
    ctx: &mut EvalContext<'_>,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::realize_tampered(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        edit,
        output_admission,
        ctx,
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
    route: &dyn RealizabilityRoutePreparation,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Result<(), RealizabilityDisagreement>>, RealizabilityRefusal> {
    super::replay_counterexample(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        counterexample,
        output_admission,
        ctx,
    )
}

/// Replay a strategy witness over the request's analyzer-owned arena.
#[implements("FSpec-FR-331-AC-87")]
pub fn replay_strategy(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    witness: &RealizabilityWitness,
    route: &dyn RealizabilityRoutePreparation,
    ctx: &mut EvalContext<'_>,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    super::replay_strategy(
        &ProtocolRealizabilityOperations { route },
        package,
        request,
        witness,
        ctx,
    )
}
