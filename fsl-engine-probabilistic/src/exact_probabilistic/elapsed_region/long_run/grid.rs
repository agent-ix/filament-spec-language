// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original authored constants and carry-closed region caps.

use crate::exact_probabilistic::route::ProbabilityFunding;
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::Rational;
use fsl_eval::simulation::model::{ModelKeyError, TimedSystem};
use fsl_replay_base::limits::model_check_limits::ExactProbLimits;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::{One, ToPrimitive};

pub struct Grid {
    pub scale: u64,
    pub caps: Vec<u64>,
}

type Error = crate::exact_probabilistic::reset_long_run::BuildError;

fn limit(limit: ModelCheckLimit, value: u64) -> Error {
    crate::exact_probabilistic::ProductRefusal::Stopped(
        crate::exact_probabilistic::ProductStop::Limit { limit, value },
    )
    .into()
}

fn denied<'fund>(budget: &mut impl ProbabilityFunding<'fund>) -> ProbabilityDocumentError {
    budget.refusal(ModelKeyError::Denied)
}

/// Model constraints include every authored enabledness predicate.
/// P adds its clock atoms before carry closure. S3 admits activation guards
/// only as data predicates, so they contribute no additional clock atoms.
/// Resets and every Given support contribute denominators, including disabled
/// nested Fresh constructors, without inventing additional clock boundaries.
#[implements("FR-196-AC-27", "FR-196-AC-30", "FR-204-AC-45", "FR-924-AC-10")]
pub fn derive<'fund>(
    timed: &TimedSystem<'_, '_>,
    claim: fsl_semantics::source::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &filament_exact::Cancel,
    budget: &mut impl ProbabilityFunding<'fund>,
) -> Result<Grid, Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch.into());
    };
    if u64::try_from(timed.places().len()).unwrap_or(u64::MAX) > limits.max_clocks {
        return Err(limit(
            ModelCheckLimit::ExactProbMaxClocks,
            limits.max_clocks,
        ));
    }
    let mut constraints = timed
        .compared_constraints_with_budget(budget, cancel)
        .map_err(|error| budget.refusal(error))?;
    for part in predicate.clock_parts().into_iter().flatten() {
        budget.poll().map_err(|_| denied(budget))?;
        budget
            .reserve_storage(super::super::storage_bytes(
                part.clocks().len().saturating_mul(std::mem::size_of::<
                    &filament_checked::model::timed::CheckedClockConstraint,
                >()),
            ))
            .map_err(|_| denied(budget))?;
        constraints.extend(part.clocks().iter());
    }
    let resets = crate::exact_probabilistic::reset_long_run::source_reset_values_with_budget(
        timed,
        |bytes, _work| {
            budget
                .reserve_storage(super::super::storage_bytes(bytes))
                .map_err(|_| denied(budget))?;
            budget.poll().map_err(|_| denied(budget))
        },
    )?;
    let mut scale = BigInt::one();
    let mut note = |value: &Rational| -> Result<(), Error> {
        budget.poll().map_err(|_| denied(budget))?;
        if value.max_part_bits() > limits.max_rational_bits {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxRationalBits,
                limits.max_rational_bits,
            ));
        }
        let bits = scale
            .bits()
            .saturating_add(value.denominator().magnitude_bits());
        budget
            .reserve_storage(bits.div_ceil(8))
            .map_err(|_| denied(budget))?;
        scale = scale.lcm(value.denominator().as_big());
        if scale
            .to_u64()
            .is_none_or(|factor| factor > limits.max_clock_scale)
        {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxClockScale,
                limits.max_clock_scale,
            ));
        }
        Ok(())
    };
    for value in constraints.iter().map(|atom| atom.bound()).chain(resets) {
        note(value)?;
    }
    for delay in timed.system().input().probabilistic.delays() {
        if let DelayDistribution::Discrete(values) = delay.distribution() {
            for (delay, _) in values {
                note(delay)?;
            }
        }
    }
    let scale = scale
        .to_u64()
        .filter(|scale| *scale > 0)
        .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
    budget
        .reserve_storage(super::super::storage_bytes(
            timed
                .model()
                .clocks()
                .len()
                .saturating_mul(std::mem::size_of::<u64>()),
        ))
        .map_err(|_| denied(budget))?;
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for atom in constraints {
        budget.poll().map_err(|_| denied(budget))?;
        // Negative atoms have no boundary in the nonnegative clock domain.
        if atom.bound().numerator().is_negative() {
            continue;
        }
        let value = super::super::super::units(atom.bound(), scale)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let target = largest
            .get_mut(atom.clock().index())
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        *target = (*target).max(value);
    }
    timed
        .raise_clock_caps_with_budget(&mut largest, budget, cancel)
        .map_err(|error| budget.refusal(error))?;
    budget
        .reserve_storage(super::super::storage_bytes(
            timed
                .places()
                .len()
                .saturating_mul(std::mem::size_of::<u64>()),
        ))
        .map_err(|_| denied(budget))?;
    let mut caps = Vec::with_capacity(timed.places().len());
    for place in timed.places() {
        budget.poll().map_err(|_| denied(budget))?;
        let largest = largest
            .get(place.clock().index())
            .copied()
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        if largest > limits.max_clock_cap {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxClockCap,
                limits.max_clock_cap,
            ));
        }
        let value = largest
            .checked_add(1)
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        caps.push(value);
    }
    Ok(Grid { scale, caps })
}
