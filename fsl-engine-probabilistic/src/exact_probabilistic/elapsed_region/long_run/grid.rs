// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original authored constants and carry-closed region caps.

use crate::exact_probabilistic::item::{Fail, ItemExec};
use crate::exact_probabilistic::route::ProbabilityFunding;
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Integer, IntegerArithmetic, Rational};
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay_base::limits::model_check_limits::ExactProbLimits;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentError;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;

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
    budget.denied()
}

/// The least common multiple of two positive integers, under the item's bounds.
fn lcm(item: &ItemExec<'_>, left: &Integer, right: &Integer) -> Result<Integer, Fail> {
    let mut divisor = item.copy_integer(left)?;
    let mut remainder = item.copy_integer(right)?;
    while !remainder.is_zero() {
        let (_, next) = item.floor_div_mod(&divisor, &remainder)?;
        divisor = remainder;
        remainder = next;
    }
    let (quotient, _) = item.floor_div_mod(left, &divisor)?;
    item.integer_arithmetic(IntegerArithmetic::Multiply(&quotient, right))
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
    let compared = {
        let item = budget.item();
        timed.compared_constraints_with_budget(&item.ctx())
    };
    let mut constraints = match compared {
        Ok(constraints) => constraints,
        Err(error) => return Err(Error::Document(budget.refusal(error))),
    };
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
    let mut scale = Integer::from(1_u64);
    let mut note = |value: &Rational| -> Result<(), Error> {
        budget.poll().map_err(|_| denied(budget))?;
        if value.max_part_bits() > limits.max_rational_bits {
            return Err(limit(
                ModelCheckLimit::ExactProbMaxRationalBits,
                limits.max_rational_bits,
            ));
        }
        scale = {
            let item = budget.item();
            lcm(item, &scale, value.denominator())?
        };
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
    for value in constraints
        .iter()
        .map(|atom| -> &Rational { atom.bound() })
        .chain(resets)
    {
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
        let value = {
            let item = budget.item();
            super::super::super::units(item, atom.bound(), scale)?
        }
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        let target = largest
            .get_mut(atom.clock().index())
            .ok_or(ProbabilityDocumentError::ObjectiveMismatch)?;
        *target = (*target).max(value);
    }
    let raised = {
        let item = budget.item();
        timed.raise_clock_caps_with_budget(&mut largest, &item.ctx())
    };
    if let Err(error) = raised {
        return Err(Error::Document(budget.refusal(error)));
    }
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
