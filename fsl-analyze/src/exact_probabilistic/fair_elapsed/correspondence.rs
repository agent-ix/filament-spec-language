// SPDX-License-Identifier: AGPL-3.0-or-later
//! Continuation values on actual native regions and their closure corners.

use filament_exact::{OrderingOperator, Rational, RationalArithmetic};
use fsl_replay::ClockPlace;
use ix_trace_rs::implements;

use super::grid::{ratio, Grid};
use super::proper::Context;
use super::{fault, zero};
use crate::exact_probabilistic::reset_long_run::Source;
use crate::exact_probabilistic::unbounded::{Graph, UnboundedObjective};
use crate::exact_probabilistic::ProductRefusal;

/// The actual region determines future law availability; its corner supplies
/// only the elapsed coordinate. Ended singleton laws are never recovered from
/// an open cell's closure. Integral source boundaries avoid sampled membership.
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-15", "FR-198-AC-11", "FR-198-AC-15")]
pub(super) fn value(
    source: &Source,
    grid: &Grid,
    target: bool,
    root_values: &[Rational],
    root: usize,
    actual: ClockPlace,
    corner: u64,
    objective: UnboundedObjective,
    cx: &mut Context<'_>,
) -> Result<Option<Rational>, ProductRefusal> {
    cx.step()?;
    let state = source
        .states
        .get(root)
        .ok_or_else(|| fault("corner-source-root"))?;
    let laws = grid
        .laws
        .get(root)
        .ok_or_else(|| fault("corner-source-law-boundaries"))?;
    if root_values.len() != source.states.len() || laws.len() != state.choices.len() {
        return Err(fault("corner-source-values"));
    }
    if target {
        if !root_values[root].is_zero() {
            return Err(fault("corner-target-zero"));
        }
        return Ok(Some(zero()));
    }
    let mut best = None;
    for (choice, (lower, upper)) in state.choices.iter().zip(laws) {
        cx.step()?;
        let future = match actual {
            ClockPlace::Integer(at) => {
                *upper > at || (*upper == at && choice.interval.upper_closed)
            }
            ClockPlace::Open { integer, .. } => *upper > integer,
            ClockPlace::Saturated => return Ok(None),
        };
        if !future {
            continue;
        }
        let endpoint = match objective {
            UnboundedObjective::Min => (*lower).max(corner),
            UnboundedObjective::Max => *upper,
        };
        let Some(delay) = endpoint.checked_sub(corner) else {
            return Ok(None);
        };
        let mut candidate = ratio(delay, grid.scale, cx)?;
        for draw in &choice.draws {
            cx.step()?;
            let [to] = draw.posts.as_slice() else {
                return Err(fault("corner-single-post"));
            };
            let value = root_values
                .get(*to)
                .ok_or_else(|| fault("corner-post-root"))?;
            let weighted = cx.arithmetic(RationalArithmetic::Multiply(&draw.probability, value))?;
            candidate = cx.arithmetic(RationalArithmetic::Add(&candidate, &weighted))?;
        }
        let improves = match (&best, objective) {
            (None, UnboundedObjective::Min | UnboundedObjective::Max) => true,
            (Some(best), UnboundedObjective::Min) => {
                cx.order(OrderingOperator::Less, &candidate, best)?
            }
            (Some(best), UnboundedObjective::Max) => {
                cx.order(OrderingOperator::Greater, &candidate, best)?
            }
        };
        if improves {
            best = Some(candidate);
        }
    }
    Ok(best)
}

/// Check every native Bellman row, with one tight action at each pretarget
/// vertex. Universal properness is established separately; it rules out the
/// spurious finite solutions that zero-reward control cycles could support.
#[implements("FR-922-AC-15", "FR-198-AC-15")]
pub(super) fn check(
    graph: &Graph<'_>,
    target: &[bool],
    values: &[Rational],
    objective: UnboundedObjective,
    cx: &mut Context<'_>,
) -> Result<(), ProductRefusal> {
    if graph.choices.len() != values.len() || target.len() != values.len() {
        return Err(fault("ordinary-corner-value-domain"));
    }
    for (state, value) in values.iter().enumerate() {
        cx.value(value)?;
        if cx.order(OrderingOperator::Less, value, &zero())? || (target[state] && !value.is_zero())
        {
            return Err(fault("ordinary-corner-nonnegative-stopped-value"));
        }
    }
    for state in 0..values.len() {
        cx.step()?;
        if target[state] {
            continue;
        }
        let mut tight = false;
        for action in &graph.choices[state] {
            cx.step()?;
            let mut expected = zero();
            for edge in &action.edges {
                cx.step()?;
                let continuation = values
                    .get(edge.to.index())
                    .ok_or_else(|| fault("ordinary-corner-value-successor"))?;
                let total = cx.arithmetic(RationalArithmetic::Add(&edge.elapsed, continuation))?;
                let weighted =
                    cx.arithmetic(RationalArithmetic::Multiply(&edge.probability, &total))?;
                expected = cx.arithmetic(RationalArithmetic::Add(&expected, &weighted))?;
            }
            let violates = match objective {
                UnboundedObjective::Min => {
                    cx.order(OrderingOperator::Less, &expected, &values[state])?
                }
                UnboundedObjective::Max => {
                    cx.order(OrderingOperator::Greater, &expected, &values[state])?
                }
            };
            if violates {
                return Err(fault("ordinary-corner-bellman-inequality"));
            }
            tight |= expected == values[state];
        }
        if !tight {
            return Err(fault("ordinary-corner-bellman-tight-action"));
        }
    }
    Ok(())
}
