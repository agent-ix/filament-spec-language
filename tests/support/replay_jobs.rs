// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay jobs the execution tests share.
#![cfg(test)]

include!("replay_job.rs");

pub(crate) fn replay_with_temporal_selections(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let cancel = filament_exact::Cancel::new();
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel);
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        route: fsl_replay_engine::execute::ReplayRoute::Source {
            temporal_selections: selections,
        },
        ..fsl_replay_engine::execute::ReplayJob::new(
            request,
            &packages,
            limits,
            &mut ctx,
            &mut owner,
            fixture.storage(),
        )
    })
}

pub(crate) fn replay_with_cancel(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        ..fsl_replay_engine::execute::ReplayJob::new(
            request,
            &packages,
            limits,
            &mut ctx,
            &mut owner,
            fixture.storage(),
        )
    })
}

pub(crate) fn replay_with_cancel_and_temporal_selections(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        route: fsl_replay_engine::execute::ReplayRoute::Source {
            temporal_selections: selections,
        },
        ..fsl_replay_engine::execute::ReplayJob::new(
            request,
            &packages,
            limits,
            &mut ctx,
            &mut owner,
            fixture.storage(),
        )
    })
}
