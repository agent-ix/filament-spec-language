// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent full-LCD and constraint-cap reconstruction from original input.

use super::{reset_long_run, unavailable, Budget, Error};
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_exact::{Integer, IntegerArithmetic, Rational};
use fsl_eval::simulation::model::TimedSystem;
use ix_trace_rs::implements;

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
    budget: &mut Budget<'_, '_>,
) -> Result<SourceGrid, Error> {
    let ProbForm::LongRunFraction {
        predicate,
        weight: Some(Weighting::Delay),
        ..
    } = &original.form()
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
    let mut compared = reset_long_run::source_constraints_with_budget(
        timed,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )?;
    if let Some(parts) = predicate.clock_parts() {
        for part in parts {
            budget.work(1)?;
            budget.retain(part.clocks().len().saturating_mul(std::mem::size_of::<
                &filament_checked::model::timed::CheckedClockConstraint,
            >()))?;
            compared.extend(part.clocks().iter());
        }
    }
    let mut lcd = Integer::one();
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
            .subject()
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
    let facts = reset_long_run::source_clock_facts_with_budget(
        timed.system(),
        timed,
        scale,
        &compared,
        &mut reset_long_run::ScaleAdmission {
            limits: budget.limits,
            cancel: budget.cancel,
            meter: budget.meter,
            storage: budget.storage,
        },
    )?;
    let caps = facts.caps;
    if caps
        .iter()
        .any(|cap| *cap > crate::probability_certificate::document::MAX_COUNT)
    {
        return Err(unavailable());
    }
    Ok(SourceGrid { scale, caps })
}

#[implements("FR-921-AC-31", "FR-921-AC-33", "FSpec-FR-725-AC-19")]
fn include_denominator(
    lcd: &mut Integer,
    value: &Rational,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    budget.work(1)?;
    crate::probability_certificate::document::check_scalar(value, budget.limits)?;
    // lcm(lcd, d) = lcd * den(lcd / d): the reduced quotient's denominator
    // is d / gcd(lcd, d).
    let quotient = budget.meter.ratio(lcd, value.denominator())?;
    *lcd = budget
        .meter
        .integer_arithmetic(IntegerArithmetic::Multiply(lcd, quotient.denominator()))?;
    let bits = lcd.magnitude_bits();
    if bits > budget.limits.scalar_bits {
        return Err(crate::probability_certificate::document::exceeded(
            crate::probability_certificate::document::ProbabilityDocumentLimit::RationalBits,
            budget.limits.scalar_bits,
            bits,
        ));
    }
    Ok(())
}
