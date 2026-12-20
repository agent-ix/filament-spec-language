// SPDX-License-Identifier: AGPL-3.0-or-later
//! Workload premises borrowed from the carried probability model.
use super::*;
use ix_trace_rs::implements;

/// The workload weight of `operation`. A weight of zero is refused here: the
/// workload would never take the operation, so the product cannot be built
/// from it (`admit_workload` refuses an enabled operation with no positive
/// weight before a state is expanded, and this refuses it where a weight is
/// read).
#[implements("FR-940-AC-39")]
pub(super) fn workload_weight(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    operation: &str,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    let filament_checked::model::probabilistic::ProbScheduler::Workload(name) = &claim.scheduler()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let probabilistic = system.input().probabilistic;
    let workload = probabilistic
        .workload(name)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let weight = workload
        .operations()
        .iter()
        .find(|(weighted, _)| {
            system.operation_text(weighted.declaring().clone(), weighted.name()) == Some(operation)
        })
        .map(|(_, weight)| weight)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    if weight.is_zero() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    meter.copy(weight)
}

/// Under a workload every operation enabled at a reached state must be
/// positively weighted. The workload resolves a state by its weights, so an
/// operation without one cannot be dropped from the product: the checker
/// would see a time-lock or a single choice where the engine sees a race.
#[implements("FR-940-AC-39")]
pub(super) fn admit_workload(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    actions: &[fsl_eval::simulation::model::Action],
) -> Result<(), ProbabilityDocumentError> {
    let filament_checked::model::probabilistic::ProbScheduler::Workload(name) = &claim.scheduler()
    else {
        return Ok(());
    };
    let probabilistic = system.input().probabilistic;
    let workload = probabilistic
        .workload(name)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    for action in actions {
        let weighted = workload.operations().iter().any(|(weighted, weight)| {
            !weight.is_zero()
                && system.operation_text(weighted.declaring().clone(), weighted.name())
                    == Some(action.identity.operation.as_str())
        });
        if !weighted {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    Ok(())
}
