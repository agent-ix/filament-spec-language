// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent full-LCD and constraint-cap reconstruction from original input.

use super::{reset_long_run, unavailable, Budget, Error};
use filament_exact::Rational;
use fsl_eval::simulation::model::TimedSystem;
use fsl_semantics::check::{CheckedProbabilisticClaim, ProbForm, Weighting};
use ix_trace_rs::implements;
use num_integer::Integer as _;
use num_traits::ToPrimitive;

pub(super) struct SourceGrid {
    pub(super) scale: u64,
    pub(super) caps: Vec<u64>,
}

/// Reset/Fresh and Given support constants refine the LCD, not clock caps.
/// Caps use every original compared atom and P atom, then close backward
/// through the existing independent Replay carry-provenance owner.
#[implements("FR-921-AC-31", "FR-921-AC-33", "FR-922-AC-8", "FSpec-FR-725-AC-19")]
pub(super) fn reconstruct(
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    budget: &mut Budget<'_>,
) -> Result<SourceGrid, Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &original.form
    else {
        return Err(Error::ObjectiveMismatch);
    };
    let static_constants = reset_long_run::source_clock_constants_with_budget(
        timed.model(),
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )?;
    let mut compared = crate::timed::clock_constraints_with_budget(timed, &mut |work, storage| {
        budget.work(work)?;
        budget.retain(storage)
    })?;
    if let Some(parts) = predicate.clock_parts() {
        for part in parts {
            budget.work(1)?;
            budget.retain(
                part.clocks()
                    .len()
                    .saturating_mul(std::mem::size_of::<&fsl_semantics::check::ClockConstraint>()),
            )?;
            compared.extend(part.clocks());
        }
    }
    let mut lcd = num_bigint::BigInt::from(1_u64);
    for value in static_constants
        .iter()
        .map(|(_, value)| *value)
        .chain(compared.iter().map(|constraint| constraint.bound()))
    {
        include_denominator(&mut lcd, value, budget)?;
    }
    for delay in timed.system().input().probabilistic.delays() {
        budget.work(1)?;
        let operation = delay.operation();
        if !original
            .subject
            .owns(operation.model(), &operation.key().package)
        {
            continue;
        }
        let filament_checked::model::probabilistic::DelayDistribution::Discrete(support) =
            delay.distribution()
        else {
            return Err(unavailable());
        };
        for (duration, _) in support {
            include_denominator(&mut lcd, duration, budget)?;
        }
    }
    let scale = lcd
        .to_u64()
        .filter(|scale| *scale > 0 && *scale <= crate::probability_certificate::document::MAX_COUNT)
        .ok_or_else(unavailable)?;
    budget.retain(
        timed
            .model()
            .clocks()
            .len()
            .saturating_mul(std::mem::size_of::<u64>()),
    )?;
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for constraint in compared {
        budget.work(1)?;
        let entry = largest
            .get_mut(constraint.clock().index())
            .ok_or_else(unavailable)?;
        let bound = budget.ticks(constraint.bound(), scale)?;
        if bound.is_negative() {
            continue;
        }
        *entry = (*entry).max(bound.as_big().to_u64().ok_or_else(unavailable)?);
    }
    crate::timed::follow_carries_with_budget(timed, &mut largest, &mut |work, storage| {
        budget.work(work)?;
        budget.retain(storage)
    })?;
    budget.retain(
        timed
            .places()
            .len()
            .saturating_mul(std::mem::size_of::<u64>()),
    )?;
    let mut caps = Vec::with_capacity(timed.places().len());
    for place in timed.places() {
        budget.work(1)?;
        let cap = largest
            .get(place.clock().index())
            .and_then(|value| value.checked_add(1))
            .filter(|cap| *cap <= crate::probability_certificate::document::MAX_COUNT)
            .ok_or_else(unavailable)?;
        caps.push(cap);
    }
    Ok(SourceGrid { scale, caps })
}

#[implements("FR-921-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
fn include_denominator(
    lcd: &mut num_bigint::BigInt,
    value: &Rational,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    budget.work(1)?;
    crate::probability_certificate::document::check_scalar(value, budget.limits)?;
    *lcd = lcd.lcm(value.denominator().as_big());
    let bits = lcd.bits();
    if bits > budget.limits.scalar_bits {
        return Err(crate::probability_certificate::document::exceeded(
            crate::probability_certificate::document::ProbabilityDocumentLimit::RationalBits,
            budget.limits.scalar_bits,
            bits,
        ));
    }
    Ok(())
}
