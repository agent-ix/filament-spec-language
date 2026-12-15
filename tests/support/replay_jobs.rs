// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay jobs the execution tests share.
#![cfg(test)]

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::result::ReplayResult;
use fsl_replay_certificate_check::execute::refusal::ReplayRefusal;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;

pub(crate) fn replay(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob::new(
        request, &packages, limits, &mut owner,
    ))
}

pub(crate) fn test_output_owner(
    _wire: &ReplayRequestWire,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        // Output preparation is funded independently of the replay's kernel
        // accounting limit. Tests that exercise output exhaustion supply a
        // deliberately bounded owner at the call site.
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    })
}

pub(crate) fn replay_with_temporal_selections(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut owner = test_output_owner(&wire);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, limits);
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        route: fsl_replay_engine::execute::ReplayRoute::Source {
            temporal_selections: selections,
        },
        ..fsl_replay_engine::execute::ReplayJob::new(request, &packages, limits, &mut owner)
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
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        cancel: Some(cancel),
        ..fsl_replay_engine::execute::ReplayJob::new(request, &packages, limits, &mut owner)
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
    fsl_replay_engine::execute::replay(fsl_replay_engine::execute::ReplayJob {
        route: fsl_replay_engine::execute::ReplayRoute::Source {
            temporal_selections: selections,
        },
        cancel: Some(cancel),
        ..fsl_replay_engine::execute::ReplayJob::new(request, &packages, limits, &mut owner)
    })
}
