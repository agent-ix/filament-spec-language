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
            work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            output_bytes: u64::MAX,
        },
    );
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob::new(
        request,
        &packages,
        limits,
        fixture.bounds().cancel(),
        &mut output_owner,
    ))
}
