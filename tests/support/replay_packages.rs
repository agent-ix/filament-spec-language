// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private package inputs and replay jobs shared by replay-owner unit tests.
#![cfg(test)]

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_engine::execute::{replay, ReplayJob, ReplayRoute};

include!("replay_package_input.rs");

pub(crate) fn replay_with_fixture_packages(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_with_temporal_selections(wire, limits, &[])
}

pub(crate) fn replay_with_temporal_selections(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = package_input_for_wire(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits)
        .map_err(ReplayRefusal::Request)?;
    let cancel = filament_exact::Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(request.value_limits(), &cancel);
    let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, Default::default());
    let storage = ctx.builder().clone();
    replay(ReplayJob {
        route: ReplayRoute::Source {
            temporal_selections,
        },
        ..ReplayJob::new(
            Ok(request),
            &packages,
            limits,
            &mut ctx,
            &mut output_owner,
            &storage,
        )
    })
}
