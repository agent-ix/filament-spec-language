// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private package inputs and replay jobs shared by replay-owner unit tests.
#![cfg(test)]

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;

include!("replay_package_input.rs");

pub(crate) fn replay_with_fixture_packages(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = package_input_for_wire(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut ctx = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let storage = ctx.builder().clone();
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob::new(
        request,
        &packages,
        limits,
        &mut ctx,
        &mut output_owner,
        &storage,
    ))
}
