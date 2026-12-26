// SPDX-License-Identifier: AGPL-3.0-or-later
// The replay jobs the execution tests share.

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

pub(crate) fn replay(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_source_fixture(wire, &[], limits, &filament_exact::Cancel::new())
}

fn replay_source_fixture(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits)
        .map_err(ReplayRefusal::Request)?;
    let fixture = FixtureContext::new()
        .with_limits(request.value_limits())
        .with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        route: fsl_replay_engine::execute::ReplayRoute::Source {
            temporal_selections: selections,
        },
        ..fsl_replay_engine::execute::ReplayJob::new(
            Ok(request),
            &packages,
            limits,
            &mut ctx,
            &mut owner,
            fixture.storage(),
        )
    })
}

pub(crate) fn test_output_owner(
    _wire: &ReplayRequestWire,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        // Output preparation is bounded independently of evaluator execution.
        // Tests that exercise output exhaustion supply a
        // deliberately bounded owner at the call site.
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    })
}
