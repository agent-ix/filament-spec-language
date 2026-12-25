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
/// The bounds one replay run is charged against: each counter the lower of the
/// caller's and the request's effective value limit (FR-255 Behavior 10), over
/// the caller's cancellation handle.
fn run_bounds(
    caller: &filament_exact::Bounds,
    request: filament_exact::ValueLimits,
) -> filament_exact::Bounds {
    let limits = caller.limits();
    fsl_replay_spine::route::route_bounds(
        filament_exact::ValueLimits {
            integer_bits: limits.integer_bits.min(request.integer_bits),
            decimal_digits: limits.decimal_digits.min(request.decimal_digits),
            scale_expansion: limits.scale_expansion.min(request.scale_expansion),
            text_input_bytes: limits.text_input_bytes.min(request.text_input_bytes),
            text_scalars: limits.text_scalars.min(request.text_scalars),
            normalized_scalars: limits.normalized_scalars.min(request.normalized_scalars),
            unit_edges: limits.unit_edges.min(request.unit_edges),
            value_occurrences: limits.value_occurrences.min(request.value_occurrences),
        },
        caller.cancel(),
    )
}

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
    let request = fsl_replay_certificate_check::request::decoder::decode_with_owner(
        wire,
        replay_limits,
        bounds,
        storage,
    )?;
    let bounds = run_bounds(bounds, request.value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx_with_owner(&bounds, storage.clone(), cancel);
    spine::clause::frame_replay::replay_frame(request, packages, envelope, replay_limits, &mut ctx)
}

/// Decode a state-clause replay request before passing typed request data to the spine.
#[implements("FR-122-AC-1", "FR-122-AC-7")]
pub fn replay_state_clause(
    wire: ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    cancel: &filament_exact::Cancel,
) -> Result<StateClauseReplayResult, ReplayRefusal> {
    let request = fsl_replay_certificate_check::request::decoder::decode_with_owner(
        wire,
        replay_limits,
        bounds,
        storage,
    )?;
    let bounds = run_bounds(bounds, request.value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx_with_owner(&bounds, storage.clone(), cancel);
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
    wire: &ReplayRequestWire,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    envelope: &WitnessEnvelope<StateClauseCounterexample>,
    replay_limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Option<SeparatingWitnessRecord>, DerivationRefusal> {
    let request = fsl_replay_certificate_check::request::decoder::decode_borrowed_with_owner(
        wire,
        replay_limits,
        bounds,
        storage,
    )
    .map_err(ReplayRefusal::Request)?;
    let bounds = run_bounds(bounds, request.value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx_with_owner(&bounds, storage.clone(), cancel);
    spine::clause::derive_state_clause_witness_from_request(
        request,
        packages,
        envelope,
        replay_limits,
        &mut ctx,
    )
}
