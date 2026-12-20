// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent finite core/cover mixture in an already accepting source E.

use super::{numerical, unavailable, AcceptingComponent, Budget, Error, SourceGraph};
use crate::{LongRunPolicyChoice, LongRunPolicyRow, LongRunProbabilityComponent, ProductAction};
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;
use std::collections::BTreeMap;

pub(super) struct FiniteApproximation {
    #[cfg(test)]
    pub(super) policy: Vec<LongRunPolicyRow>,
    #[cfg(test)]
    pub(super) chain: Vec<Vec<(usize, Rational)>>,
    #[cfg(test)]
    pub(super) elapsed: Vec<Rational>,
    /// This delta-controller's independently derived strictly positive rate.
    /// Geometric error is chosen only AFTER this value exists.
    pub(super) rate: Rational,
}

#[implements(
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-22"
)]
pub(super) fn construct(
    graph: &SourceGraph,
    component: &AcceptingComponent,
    core: &LongRunProbabilityComponent,
    minimum: bool,
    delta: &Rational,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<FiniteApproximation>, Error> {
    let zero = budget.meter.integer(0)?;
    let one = budget.meter.integer(1)?;
    if budget.meter.le(delta, &zero)? || budget.meter.ge(delta, &one)? {
        return Err(unavailable());
    }
    if graph
        .check_core(component, core, minimum, budget)?
        .is_some()
    {
        return Ok(None);
    }
    // Source acceptance was established on the WHOLE E before this function:
    // all internal source actions together have original fairness, GF actual
    // observations, and elapsed. No fairness/observation property is imposed
    // on the possibly nonobserving optimal core by this construction.
    let keys = component.keys.iter().collect::<Vec<_>>();
    budget.retain(keys.len().saturating_mul(384))?;
    let positions = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (*key, index))
        .collect::<BTreeMap<_, _>>();
    let offered = core
        .policy
        .as_deref()
        .ok_or(Error::MissingMember("policy"))?;
    let core_mass = crate::probability_certificate::document::arithmetic(
        filament_exact::RationalArithmetic::Subtract(&one, delta),
        budget.meter,
        budget.cancel,
    )?;
    let mut policy = Vec::with_capacity(keys.len());
    let mut chain = Vec::with_capacity(keys.len());
    let mut elapsed = Vec::with_capacity(keys.len());
    for (key, row) in keys.iter().zip(offered) {
        budget.work(1)?;
        let node = graph.nodes.get(*key).ok_or_else(unavailable)?;
        let LongRunPolicyChoice::Deterministic(selected) = &row.choice else {
            return Err(unavailable());
        };
        let internal = node
            .actions
            .iter()
            .filter(|action| {
                action
                    .successors
                    .iter()
                    .all(|(next, _)| component.keys.contains(next))
            })
            .collect::<Vec<_>>();
        if internal.is_empty() {
            return Err(unavailable());
        }
        budget.retain(
            internal
                .len()
                .saturating_mul(std::mem::size_of::<(ProductAction, Rational)>()),
        )?;
        let divisor = budget.meter.from_integer(&Integer::from(
            u64::try_from(internal.len()).map_err(|_| Error::KeySizeOverflow)?,
        ))?;
        let share = crate::probability_certificate::document::arithmetic(
            filament_exact::RationalArithmetic::Divide(delta, &divisor),
            budget.meter,
            budget.cancel,
        )?;
        let mut choices = Vec::with_capacity(internal.len());
        let mut successors = BTreeMap::<usize, Rational>::new();
        let mut time = budget.meter.copy(&zero)?;
        for action in internal {
            budget.work(1)?;
            let mut weight = budget.meter.copy(&share)?;
            if &action.choice == selected {
                weight = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Add(&weight, &core_mass),
                    budget.meter,
                    budget.cancel,
                )?;
            }
            crate::probability_certificate::document::check_scalar(&weight, budget.limits)?;
            if budget.meter.le(&weight, &zero)? {
                return Err(unavailable());
            }
            let bytes = match &action.choice {
                ProductAction::Identity(schedule) => schedule.as_bytes().len(),
                ProductAction::PostState(key) => key.as_bytes().len(),
                ProductAction::UnitDelay
                | ProductAction::EnterIdleTail
                | ProductAction::IdleDelay
                | ProductAction::IdleObserve => 0,
                _ => return Err(unavailable()),
            };
            budget.retain(bytes)?;
            choices.push((action.choice.clone(), budget.meter.copy(&weight)?));
            let weighted_time = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&weight, &action.elapsed),
                budget.meter,
                budget.cancel,
            )?;
            time = crate::probability_certificate::document::arithmetic(
                filament_exact::RationalArithmetic::Add(&time, &weighted_time),
                budget.meter,
                budget.cancel,
            )?;
            crate::probability_certificate::document::check_scalar(&time, budget.limits)?;
            for (target, probability) in &action.successors {
                budget.work(1)?;
                let index = *positions.get(target).ok_or_else(unavailable)?;
                let weighted = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&weight, probability),
                    budget.meter,
                    budget.cancel,
                )?;
                let old = successors.get(&index).unwrap_or(&zero);
                let probability = crate::probability_certificate::document::arithmetic(
                    filament_exact::RationalArithmetic::Add(old, &weighted),
                    budget.meter,
                    budget.cancel,
                )?;
                crate::probability_certificate::document::check_scalar(
                    &probability,
                    budget.limits,
                )?;
                if !successors.contains_key(&index) {
                    budget.retain(std::mem::size_of::<(usize, Rational)>().saturating_add(128))?;
                }
                successors.insert(index, probability);
            }
        }
        policy.push(LongRunPolicyRow {
            state: (*key).clone(),
            choice: if choices.len() == 1 {
                LongRunPolicyChoice::Deterministic(choices.remove(0).0)
            } else {
                LongRunPolicyChoice::Randomized(choices)
            },
        });
        chain.push(successors.into_iter().collect::<Vec<_>>());
        elapsed.push(time);
    }
    if !numerical::positive_core_elapsed(
        &chain,
        &elapsed,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )? {
        return Ok(None);
    }
    budget.retain(
        keys.len()
            .saturating_mul(2 * std::mem::size_of::<Vec<usize>>())
            .saturating_add(graph.edges.saturating_mul(2 * std::mem::size_of::<usize>())),
    )?;
    let adjacency = chain
        .iter()
        .map(|row| row.iter().map(|(next, _)| *next).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let mut reverse = vec![Vec::new(); keys.len()];
    for (at, row) in adjacency.iter().enumerate() {
        for next in row {
            budget.work(1)?;
            reverse[*next].push(at);
        }
    }
    let (_, classes, bottom) =
        crate::probability_certificate::bottom_components(&adjacency, &reverse, &mut |_| {
            crate::probability_certificate::document::timed::charge_work(
                budget.meter,
                budget.cancel,
                1,
            )
        })?;
    if classes
        .iter()
        .zip(bottom)
        .filter(|(_, bottom)| *bottom)
        .count()
        != 1
        || !classes.iter().any(|class| class.len() == keys.len())
    {
        return Ok(None);
    }
    // Each core bottom class already has positive denominator and common rho
    // by check_core. Finite-chain perturbation therefore preserves that common
    // recurrent limit as delta tends to zero; feasible bias alone was not used.
    let rate = graph.controller_rate(component, delta, budget)?;
    Ok(Some(FiniteApproximation {
        #[cfg(test)]
        policy,
        #[cfg(test)]
        chain,
        #[cfg(test)]
        elapsed,
        rate,
    }))
}
