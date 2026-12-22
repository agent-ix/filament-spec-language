// SPDX-License-Identifier: AGPL-3.0-or-later
//! Wire admission adapters for typed clause replay.

use crate::spine;
use crate::spine::clause::{DerivationRefusal, FrameReplayResult, StateClauseReplayResult};
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_base::result::StateClauseCounterexample;
use fsl_replay_base::witness::{FrameCounterexample, WitnessEnvelope};
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use ix_trace_rs::implements;
/// Decode a frame replay request before passing typed request data to the spine.
#[implements("FR-116-AC-1")]
pub fn replay_frame(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    envelope: &WitnessEnvelope<FrameCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    cancel: &filament_exact::Cancel,
) -> Result<FrameReplayResult, ReplayRefusal> {
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)?;
    let mut ctx = fsl_eval::context::EvalContext::route_root_with_owner(
        bounds,
        storage.clone(),
        cancel,
        fsl_replay_spine::route::STORAGE_SETTINGS,
    );
    spine::clause::frame_replay::replay_frame(request, packages, envelope, replay_limits, &mut ctx)
}

/// Decode a state-clause replay request before passing typed request data to the spine.
#[implements("FR-122-AC-1")]
pub fn replay_state_clause(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    cancel: &filament_exact::Cancel,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits)?;
    let mut ctx = fsl_eval::context::EvalContext::route_root_with_owner(
        bounds,
        storage.clone(),
        cancel,
        fsl_replay_spine::route::STORAGE_SETTINGS,
    );
    spine::clause::state_clause_replay::replay_state_clause(
        request,
        packages,
        envelope,
        replay_limits,
        &mut ctx,
    )
}

/// Decode a state-clause request before deriving its settled witness.
#[implements("FR-269-AC-1")]
pub fn derive_state_clause_witness(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Option<SeparatingWitnessRecord>, DerivationRefusal> {
    let request =
        fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits).map_err(ReplayRefusal::Request)?;
    let mut ctx = fsl_eval::context::EvalContext::route_root_with_owner(
        bounds,
        storage.clone(),
        cancel,
        fsl_replay_spine::route::STORAGE_SETTINGS,
    );
    spine::clause::derive_state_clause_witness_from_request(
        request,
        packages,
        envelope,
        replay_limits,
        &mut ctx,
    )
}
