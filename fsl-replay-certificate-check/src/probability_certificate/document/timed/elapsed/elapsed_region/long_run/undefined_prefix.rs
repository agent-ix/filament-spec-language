// SPDX-License-Identifier: AGPL-3.0-or-later
//! The existing complete original-plan law for a first undefined race.

use super::*;
use crate::probability_certificate::document::ProbabilityDocumentLimits;
use crate::probability_certificate::ProbabilityCheck;
use filament_exact::Cancel;
use ix_trace_rs::implements;

/// A sufficient first-race proof. The initial point is independently obtained
/// from the original timed system; no later rational Ready representative is
/// substituted. Plan selection fixes neither a future random draw nor a post.
#[implements(
    "FR-196-AC-30",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
#[allow(clippy::too_many_arguments)]
pub(in crate::probability_certificate) fn first_free_undefined_race(
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    initial: &TimedState,
    over: Option<&ObjectReference>,
    elapsed: &Rational,
    selected: &ScheduledIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, Error> {
    if !matches!(
        original.form(),
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Delay),
            ..
        }
    ) || !matches!(original.scheduler(), ProbScheduler::Every)
        || original.activation().is_each()
        || crate::probability_certificate::document::timed::admission::delays_of(
            timed.system(),
            original,
        )? != fsl_eval::simulation::model::DelayClass::Free
    {
        return Err(unavailable());
    }
    let mut budget = Budget {
        limits,
        cancel,
        meter,
        storage,
    };
    let grid = grid::reconstruct(timed, original, &mut budget)?;
    let ready = Frame::initial(timed, initial, &grid.caps, &mut budget)?;
    match activation::observation(&ready, timed, original, over, None, grid.scale, &mut budget) {
        Ok(_) => {}
        Err(Error::UndefinedPredicate(_)) => return Ok(false),
        Err(error) => return Err(error),
    }
    let selected = {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            limits.storage_bytes,
            cancel,
        );
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let pending = timed
            .system()
            .pending_key_bytes_with_budget(selected, &[], identity, &admission.meter().ctx())
            .map_err(|error| admission.refusal(error))?;
        Schedule::read_pending_with_budget(
            &pending,
            identity,
            admission.meter().bounds(),
            admission.meter().storage(),
        )
        .map_err(|error| admission.refusal(error))?
    };
    let plans = plans::enumerate(
        &ready,
        &[],
        &super::SourceContext::new(timed, &grid.caps, grid.scale),
        &mut budget,
    )?;
    let mut unresolved_tie = false;
    for plan in plans {
        budget.work(plan.tie.len().saturating_add(1))?;
        if plan.tie.binary_search(&selected).is_err()
            || !plan
                .cell
                .contains_initial_fire(elapsed, grid.scale, &mut budget)?
        {
            continue;
        }
        if plan.tie.len() != 1 {
            unresolved_tie = true;
            continue;
        }
        return Ok(true);
    }
    if unresolved_tie {
        return Err(unavailable());
    }
    Ok(false)
}
