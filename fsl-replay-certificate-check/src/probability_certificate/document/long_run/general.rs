// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite General core progress and controller-specific elapsed-rate bounds.

use crate::probability_certificate::document::{
    arithmetic, check_scalar, timed, ProbabilityDocumentError, ProbabilityDocumentLimits,
};
use crate::probability_certificate::rational;
use filament_exact::{Cancel, Integer, Rational};
use ix_trace_rs::implements;

/// Verify every recurrent class of a selected finite core has positive
/// elapsed. Actual observations and authored fairness belong to the full
/// accepting component's independently derived cover, not this core.
#[allow(clippy::too_many_arguments)]
#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(in crate::probability_certificate::document) fn positive_core_elapsed(
    chain: &[Vec<(usize, Rational)>],
    elapsed: &[Rational],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    if chain.len() != elapsed.len() || chain.is_empty() {
        return Err(ProbabilityDocumentError::MalformedMember("components"));
    }
    let edges = chain
        .iter()
        .map(Vec::len)
        .fold(0_usize, usize::saturating_add);
    timed::reserve_storage(
        storage,
        chain
            .len()
            .saturating_mul(2 * std::mem::size_of::<Vec<usize>>())
            .saturating_add(edges.saturating_mul(2 * std::mem::size_of::<usize>())),
        limits,
    )?;
    let mut adjacency = vec![Vec::new(); chain.len()];
    let mut reverse = vec![Vec::new(); chain.len()];
    for (state, branches) in chain.iter().enumerate() {
        timed::charge_work(meter, cancel, 1)?;
        check_scalar(&elapsed[state], limits)?;
        if elapsed[state] < rational(0) {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
        let mut mass = rational(0);
        for (target, probability) in branches {
            timed::charge_work(meter, cancel, 1)?;
            check_scalar(probability, limits)?;
            if *target >= chain.len() || probability < &rational(0) {
                return Err(ProbabilityDocumentError::MalformedMember("components"));
            }
            mass = arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, probability),
                meter,
                cancel,
            )?;
            check_scalar(&mass, limits)?;
            if probability > &rational(0) {
                adjacency[state].push(*target);
                reverse[*target].push(state);
            }
        }
        if mass != rational(1) {
            return Err(ProbabilityDocumentError::MalformedMember("components"));
        }
    }
    let (_, classes, bottom) =
        crate::probability_certificate::bottom_components(&adjacency, &reverse, &mut |_| {
            timed::charge_work(meter, cancel, 1)
        })?;
    for (class, bottom) in classes.iter().zip(bottom) {
        if !bottom {
            continue;
        }
        let mut positive = false;
        for state in class {
            timed::charge_work(meter, cancel, 1)?;
            positive |= elapsed[*state] > rational(0);
        }
        if !positive {
            return Ok(false);
        }
    }
    Ok(true)
}

/// A positive lower bound on the selected delta-controller's elapsed rate.
/// The finite cover uses every internal action; its support was independently
/// checked irreducible, with an actual observation and positive elapsed.
#[allow(clippy::too_many_arguments)]
#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(in crate::probability_certificate::document) fn approximation_rate_bound(
    states: usize,
    most_actions: usize,
    least_branch: &Rational,
    least_positive_elapsed: &Rational,
    delta: &Rational,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
) -> Result<Rational, ProbabilityDocumentError> {
    if states == 0
        || most_actions == 0
        || delta <= &rational(0)
        || delta >= &rational(1)
        || least_branch <= &rational(0)
        || least_branch > &rational(1)
        || least_positive_elapsed <= &rational(0)
    {
        return Err(ProbabilityDocumentError::MalformedMember("components"));
    }
    for value in [least_branch, least_positive_elapsed, delta] {
        check_scalar(value, limits)?;
    }
    let divisor = Rational::from_integer(Integer::from(
        u64::try_from(most_actions).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
    ));
    let weighted = arithmetic(
        filament_exact::RationalArithmetic::Multiply(delta, least_branch),
        meter,
        cancel,
    )?;
    check_scalar(&weighted, limits)?;
    let step = arithmetic(
        filament_exact::RationalArithmetic::Divide(&weighted, &divisor),
        meter,
        cancel,
    )?;
    check_scalar(&step, limits)?;
    // At most states-1 support edges reach an elapsed-positive action's
    // source, followed by that action. Every such choice/edge has mass >=step.
    let mut probability = rational(1);
    for _ in 0..states {
        probability = arithmetic(
            filament_exact::RationalArithmetic::Multiply(&probability, &step),
            meter,
            cancel,
        )?;
        check_scalar(&probability, limits)?;
    }
    let duration = arithmetic(
        filament_exact::RationalArithmetic::Multiply(&probability, least_positive_elapsed),
        meter,
        cancel,
    )?;
    check_scalar(&duration, limits)?;
    let count = Rational::from_integer(Integer::from(
        u64::try_from(states).map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
    ));
    let rate = arithmetic(
        filament_exact::RationalArithmetic::Divide(&duration, &count),
        meter,
        cancel,
    )?;
    check_scalar(&rate, limits)?;
    Ok(rate)
}
