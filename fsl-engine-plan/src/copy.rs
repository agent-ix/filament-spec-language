// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit copies of the exact values the search retains twice, each
//! admitted against the route's bounds and builder storage. The kernel values
//! have no `Clone`.

use filament_exact::{Integer, Rational};
use fsl_eval::automaton::{PolicyStateError, StepPolicy};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay_base::plan_certificate_transport::TimedCertificateCell;

use crate::plan_search::{PlanOutcome, PlanScenario};

/// A copy of `value`.
pub(crate) fn rational(value: &Rational, ctx: &EvalContext<'_>) -> Result<Rational, PolicyStateError> {
    Ok(value.checked_copy(ctx.bounds(), ctx.builder())?)
}

/// A copy of `value`, when there is one.
pub(crate) fn optional_rational(
    value: Option<&Rational>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Rational>, PolicyStateError> {
    value.map(|value| rational(value, ctx)).transpose()
}

/// A copy of one dense cell's bounds.
pub(crate) fn cell(
    cell: &TimedCertificateCell,
    ctx: &EvalContext<'_>,
) -> Result<TimedCertificateCell, PolicyStateError> {
    let mut bounds = Vec::new();
    crate::route::growth(&mut bounds, cell.0.len(), &crate::route::RouteParts::of(ctx))?;
    for bound in &cell.0 {
        bounds.push(match bound {
            Some((value, strict)) => Some((integer(value, ctx)?, *strict)),
            None => None,
        });
    }
    Ok((bounds, cell.1))
}

/// A copy of `value`.
pub(crate) fn integer(value: &Integer, ctx: &EvalContext<'_>) -> Result<Integer, PolicyStateError> {
    Ok(value.checked_copy(ctx.bounds(), ctx.builder())?)
}

/// A copy of one weighted outcome: its state, mass and monitors.
pub(crate) fn outcome(
    outcome: &PlanOutcome,
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<PlanOutcome, PolicyStateError> {
    Ok(PlanOutcome {
        state: system
            .clone_state_with_budget(&outcome.state, system.identity_limits(), ctx)
            .map_err(PolicyStateError::NativeKey)?,
        probability: rational(&outcome.probability, ctx)?,
        monitors: StepPolicy::copy_states(&outcome.monitors, ctx)?,
    })
}

/// A copy of one adversarial scenario.
pub(crate) fn scenario(
    scenario: &PlanScenario,
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<PlanScenario, PolicyStateError> {
    let mut outcomes = Vec::new();
    crate::route::growth(
        &mut outcomes,
        scenario.outcomes.len(),
        &crate::route::RouteParts::of(ctx),
    )?;
    for item in &scenario.outcomes {
        outcomes.push(outcome(item, system, ctx)?);
    }
    Ok(PlanScenario { outcomes })
}

/// A copy of every scenario of `scenarios`.
pub(crate) fn scenarios(
    scenarios: &[PlanScenario],
    system: &ModelSystem<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<PlanScenario>, PolicyStateError> {
    let mut copied = Vec::new();
    crate::route::growth(&mut copied, scenarios.len(), &crate::route::RouteParts::of(ctx))?;
    for item in scenarios {
        copied.push(scenario(item, system, ctx)?);
    }
    Ok(copied)
}

/// A copy of one kernel value under the route's bounds.
pub(crate) fn value(
    value: &filament_exact::Value,
    route: &crate::route::RouteParts<'_>,
) -> Result<filament_exact::Value, filament_exact::Stop> {
    value.checked_copy(route.bounds(), route.storage())
}

/// A copy of a slice of kernel values under the route's bounds.
pub(crate) fn values(
    values: &[filament_exact::Value],
    route: &crate::route::RouteParts<'_>,
) -> Result<Vec<filament_exact::Value>, filament_exact::Stop> {
    let mut copied = Vec::new();
    crate::route::growth(&mut copied, values.len(), route)?;
    for item in values {
        copied.push(value(item, route)?);
    }
    Ok(copied)
}
