// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-law closure endpoint realization and elapsed telescoping checks.

use filament_exact::RationalArithmetic;
use ix_trace_rs::implements;

use super::interval::Interval;
use super::kernel::Source;
use super::product::Product;
use super::proper::Budget;
use super::{outside, zero};
use crate::probability_certificate::document::ProbabilityDocumentError as Error;
use crate::ProductAction;

/// Every wait primitive has the tracking-coordinate cost and moves forward
/// in (actual region, closure corner) order. Every operation has an unchanged
/// complete source law and a zero-reset post. Every source closure endpoint
/// has a delay-only path from its original zero root to its actual law cell.
#[implements("FR-921-AC-37", "FR-922-AC-15", "FR-922-AC-16", "FR-921-AC-29")]
pub(super) fn check(
    source: &Source,
    product: &Product,
    budget: &mut Budget<'_>,
) -> Result<(), Error> {
    if product.roots.len() != source.roots.len() || product.roots.is_empty() {
        return Err(outside());
    }
    for (root, start) in product.roots.iter().enumerate() {
        budget.work(1)?;
        let node = product.nodes.get(*start).ok_or_else(outside)?;
        if node.root != root
            || node.elapsed != zero()
            || node.span.lower != zero()
            || !node.span.lower_included
        {
            return Err(outside());
        }
    }
    for (at, node) in product.nodes.iter().enumerate() {
        budget.work(1)?;
        if source.roots[node.root].goal {
            if !node.actions.is_empty() || node.elapsed != zero() {
                return Err(outside());
            }
            continue;
        }
        if node.actions.is_empty() {
            return Err(outside());
        }
        for (choice, action) in node.actions.iter().enumerate() {
            budget.work(1)?;
            match &action.name {
                ProductAction::UnitDelay => {
                    let [(next, probability)] = action.successors.as_slice() else {
                        return Err(outside());
                    };
                    let next = product.nodes.get(*next).ok_or_else(outside)?;
                    if *probability != super::one() || next.root != node.root {
                        return Err(outside());
                    }
                    let elapsed = budget
                        .calculate(RationalArithmetic::Subtract(&next.elapsed, &node.elapsed))?;
                    if elapsed != action.cost || budget.compare(&elapsed, &zero())?.is_lt() {
                        return Err(outside());
                    }
                    let lower = budget.compare(&next.span.lower, &node.span.lower)?;
                    let later_region = lower.is_gt()
                        || (lower.is_eq() && node.span.lower_included && !next.span.lower_included);
                    let same_region = next.span.lower == node.span.lower
                        && next.span.lower_included == node.span.lower_included;
                    if !later_region
                        && !(same_region && budget.compare(&next.elapsed, &node.elapsed)?.is_gt())
                    {
                        return Err(outside());
                    }
                }
                ProductAction::Identity(_) => {
                    let mut matched = false;
                    for law in 0..source.roots[node.root].actions.len() {
                        if operation(source, product, at, choice, law, budget)? {
                            matched = true;
                            break;
                        }
                    }
                    if !matched {
                        return Err(outside());
                    }
                }
                _ => return Err(outside()),
            }
        }
    }
    for (root, start) in product.roots.iter().enumerate() {
        if source.roots[root].goal {
            continue;
        }
        budget.work(product.nodes.len())?;
        budget.retain(product.nodes.len())?;
        let mut reached = vec![false; product.nodes.len()];
        reached[*start] = true;
        loop {
            let mut changed = false;
            for (at, node) in product.nodes.iter().enumerate() {
                budget.work(1)?;
                if !reached[at] {
                    continue;
                }
                for action in &node.actions {
                    budget.work(1)?;
                    if matches!(action.name, ProductAction::UnitDelay) {
                        for (target, _) in &action.successors {
                            budget.work(1)?;
                            if !reached[*target] {
                                reached[*target] = true;
                                changed = true;
                            }
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        for (law, action) in source.roots[root].actions.iter().enumerate() {
            for endpoint in [&action.lower, &action.upper] {
                let mut represented = false;
                for (at, node) in product.nodes.iter().enumerate() {
                    budget.work(1)?;
                    if !reached[at] || &node.elapsed != endpoint {
                        continue;
                    }
                    for choice in 0..node.actions.len() {
                        if operation(source, product, at, choice, law, budget)? {
                            represented = true;
                            break;
                        }
                    }
                }
                if !represented {
                    return Err(outside());
                }
            }
        }
    }
    Ok(())
}

fn operation(
    source: &Source,
    product: &Product,
    at: usize,
    choice: usize,
    law: usize,
    budget: &mut Budget<'_>,
) -> Result<bool, Error> {
    budget.work(1)?;
    let node = product.nodes.get(at).ok_or_else(outside)?;
    let source_action = source.roots[node.root]
        .actions
        .get(law)
        .ok_or_else(outside)?;
    let action = node.actions.get(choice).ok_or_else(outside)?;
    let ProductAction::Identity(schedule) = &action.name else {
        return Ok(false);
    };
    let expected = source.schedules[node.root].get(law).ok_or_else(outside)?;
    budget.work(
        schedule
            .as_bytes()
            .len()
            .saturating_add(expected.as_bytes().len()),
    )?;
    if schedule.as_bytes() != expected.as_bytes() || action.cost != zero() {
        return Ok(false);
    }
    let interval = Interval {
        lower: budget.copy(&source_action.lower)?,
        lower_included: source_action.lower_included,
        upper: Some((
            budget.copy(&source_action.upper)?,
            source_action.upper_included,
        )),
    };
    if !interval.covers(&node.span, budget)?
        || budget.compare(&node.elapsed, &source_action.lower)?.is_lt()
        || budget.compare(&node.elapsed, &source_action.upper)?.is_gt()
        || action.successors.len() != source_action.successors.len()
    {
        return Ok(false);
    }
    let mut total = zero();
    for ((target, probability), (expected_root, expected_probability)) in
        action.successors.iter().zip(&source_action.successors)
    {
        budget.work(1)?;
        let after = product.nodes.get(*target).ok_or_else(outside)?;
        if probability != expected_probability
            || *target != product.roots[*expected_root]
            || after.root != *expected_root
            || after.elapsed != zero()
        {
            return Ok(false);
        }
        total = budget.calculate(RationalArithmetic::Add(&total, probability))?;
    }
    Ok(total == super::one())
}
