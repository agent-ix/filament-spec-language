// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer integration for independent realizability counterexample replay.

use filament_contract_model::CheckedPackageV2;
use filament_exact::Cancel;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay::protocol_analysis::{
    replay_realizability_counterexample, RealizabilityCounterexample, RealizabilityDisagreement,
    RunBudget,
};
use ix_trace_rs::implements;

use super::{RealizabilityOutcome, RealizabilityRefusal, RealizabilityRequest};

/// Decide whether local strategies realize the protocol (FR-571).
///
/// # Errors
///
/// Retains the engine's admission and cancellation refusals.
#[implements("FR-276-AC-7")]
pub fn realize(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize(
        package,
        request,
        cancel,
        output_admission,
        replay_realizability_counterexample,
    )
}

#[implements("FR-621-AC-37")]
#[implements("FR-276-AC-7")]
pub(crate) fn realize_accounted(
    package: &CheckedPackageV2,
    request: RealizabilityRequest<'_>,
    cancel: &Cancel,
    capture: &mut dyn FnMut(RunBudget),
    output_admission: &mut OutputAdmission,
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize_accounted(
        package,
        request,
        cancel,
        capture,
        output_admission,
        replay_realizability_counterexample,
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
) -> Result<RealizabilityOutcome, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::realize_tampered(
        package,
        request,
        edit,
        output_admission,
        replay_realizability_counterexample,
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
) -> Result<Option<Result<(), RealizabilityDisagreement>>, RealizabilityRefusal> {
    fsl_engine_protocol::protocol_analysis::realize::replay_counterexample(
        package,
        request,
        counterexample,
        output_admission,
        replay_realizability_counterexample,
    )
}
