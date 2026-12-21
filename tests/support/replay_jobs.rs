// SPDX-License-Identifier: AGPL-3.0-or-later
//! The replay jobs the execution tests share.
#![cfg(test)]

include!("replay_job.rs");

pub(crate) fn replay_with_temporal_selections(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_source_fixture(wire, selections, limits, &filament_exact::Cancel::new())
}

pub(crate) fn replay_with_cancel(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_source_fixture(wire, &[], limits, cancel)
}

pub(crate) fn replay_with_cancel_and_temporal_selections(
    wire: ReplayRequestWire,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ReplayResult, ReplayRefusal> {
    replay_source_fixture(wire, selections, limits, cancel)
}
