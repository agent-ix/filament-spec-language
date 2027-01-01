// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-198/FR-1042 interval iteration for finite expected-reward values.

use crate::exact_probabilistic::item::{is_negative, is_positive, ItemExec};
use crate::exact_probabilistic::Q;
use filament_exact::Rational;
use ix_trace_rs::implements;

use super::finite_horizon::round;
use super::unbounded::{reward_value, Graph};
use super::{Dyadic, ExactProbLimits, ProbProduct, UnboundedError, UnboundedObjective};

/// Threshold-directed outcome for expected total reward.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExpectedRewardOutcome {
    /// The exact solver established the value (including positive infinity).
    Exact(super::UnboundedResult),
    /// Outward-rounded endpoints separate the requested threshold.
    Bounds {
        /// Lower endpoints in product-state order.
        lower: Vec<Dyadic>,
        /// Upper endpoints in product-state order.
        upper: Vec<Dyadic>,
        /// Dyadic precision used by the interval.
        precision_bits: u32,
        /// Bellman sweeps performed across all precision levels.
        sweeps: u64,
    },
    /// Some initial state's interval still straddles the threshold at the
    /// precision limit.
    PrecisionBudget {
        /// Lower endpoints in product-state order.
        lower: Vec<Dyadic>,
        /// Upper endpoints in product-state order.
        upper: Vec<Dyadic>,
    },
}

/// Use monotone Bellman iteration to bound an expected total reward.
#[implements("FR-198-AC-10", "FR-203-AC-24")]
pub fn decide_expected_reward_threshold(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<ExpectedRewardOutcome, UnboundedError> {
    if target.len() != product.states.len()
        || limits.precision_bits == 0
        || limits.max_precision_bits < limits.precision_bits
    {
        return Err(UnboundedError::InvalidState);
    }
    let count = target.len();
    let zero = item.zero()?;
    let terminals = target
        .iter()
        .map(|target| target.then(|| zero.clone()))
        .collect::<Vec<_>>();
    let graph = Graph::with_terminals(product, &terminals, item)?;
    let can_avoid = graph.can_avoid_target(target, item)?;
    let almost_sure_reach = graph.almost_sure_reach(target, item)?;
    let infinite = match objective {
        UnboundedObjective::Max => can_avoid,
        UnboundedObjective::Min => almost_sure_reach.iter().map(|reaches| !reaches).collect(),
    };
    let zero_reward_end = if objective == UnboundedObjective::Min {
        zero_reward_end_states(&graph, target, &infinite, reward, item)?
    } else {
        vec![false; count]
    };
    let initials = product
        .initial
        .iter()
        .map(|(_, _, state)| state.index())
        .collect::<Vec<_>>();
    if initials.is_empty() || initials.iter().any(|initial| *initial >= count) {
        return Err(UnboundedError::InvalidState);
    }
    if infinite.iter().any(|is_infinite| *is_infinite) {
        return Ok(ExpectedRewardOutcome::Exact(super::decide_expected_reward(
            product, target, reward, objective, limits, item,
        )?));
    }
    let mut smallest_probability: Option<Q> = None;
    let mut largest_reward = zero.clone();
    for (index, choices) in graph.choices.iter().enumerate() {
        if target[index] || infinite[index] || zero_reward_end[index] {
            continue;
        }
        if choices.is_empty() {
            return Err(UnboundedError::MissingAction);
        }
        for choice in choices {
            for edge in &choice.edges {
                if is_positive(&edge.probability) {
                    let smaller = match smallest_probability.as_ref() {
                        None => true,
                        Some(current) => item.lt(&edge.probability, current)?,
                    };
                    if smaller {
                        smallest_probability = Some(edge.probability.clone());
                    }
                }
                let edge_reward = reward_value(edge, reward, item)?;
                if is_negative(&edge_reward) {
                    return Err(UnboundedError::MissingReward);
                }
                largest_reward = item.max(&largest_reward, &edge_reward)?;
            }
        }
    }
    let Some(min_probability) = smallest_probability else {
        return Err(UnboundedError::InvalidProbability);
    };
    let steps = u32::try_from(count.max(1)).map_err(|_| UnboundedError::MaxRationalBits)?;
    let mut escape_probability = item.one()?;
    for _ in 0..steps {
        escape_probability = item.mul(&escape_probability, &min_probability)?;
    }
    let states =
        item.integer(i64::try_from(count.max(1)).map_err(|_| UnboundedError::InvalidState)?)?;
    let scaled_reward = item.mul(&largest_reward, &states)?;
    let upper_seed = item
        .div(&scaled_reward, &escape_probability)?
        .ok_or(UnboundedError::InvalidProbability)?;
    let mut precision = limits.precision_bits;
    let mut total_sweeps = 0_u64;
    loop {
        let mut lower = vec![zero.clone(); count];
        let mut upper = vec![upper_seed.clone(); count];
        for state in 0..count {
            if target[state] || infinite[state] || zero_reward_end[state] {
                lower[state] = zero.clone();
                upper[state] = zero.clone();
            }
        }
        for _ in 0..limits.max_iterations {
            let mut next_lower = lower.clone();
            let mut next_upper = upper.clone();
            for state in 0..count {
                if target[state] || infinite[state] || zero_reward_end[state] {
                    continue;
                }
                let mut action_lowers = Vec::new();
                let mut action_uppers = Vec::new();
                for choice in &graph.choices[state] {
                    if choice.edges.iter().any(|edge| infinite[edge.to.index()]) {
                        continue;
                    }
                    let mut low = zero.clone();
                    let mut high = zero.clone();
                    for edge in &choice.edges {
                        let earned = reward_value(edge, reward, item)?;
                        let low_total = item.add(&earned, &lower[edge.to.index()])?;
                        let low_term = item.mul(&edge.probability, &low_total)?;
                        low = item.add(&low, &low_term)?;
                        let high_total = item.add(&earned, &upper[edge.to.index()])?;
                        let high_term = item.mul(&edge.probability, &high_total)?;
                        high = item.add(&high, &high_term)?;
                    }
                    action_lowers.push(low);
                    action_uppers.push(high);
                }
                if action_lowers.is_empty() {
                    return Err(UnboundedError::InvalidState);
                }
                let low = select_action_value(&action_lowers, objective, item)?;
                let high = select_action_value(&action_uppers, objective, item)?;
                next_lower[state] = round_rational(&low, precision, false, item)?;
                next_upper[state] = round_rational(&high, precision, true, item)?;
            }
            lower = next_lower;
            upper = next_upper;
            total_sweeps = total_sweeps.saturating_add(1);
            let mut decided = true;
            for &initial in &initials {
                if !(item.gt(&lower[initial], threshold)? || item.lt(&upper[initial], threshold)?) {
                    decided = false;
                    break;
                }
            }
            if decided {
                return Ok(ExpectedRewardOutcome::Bounds {
                    lower: dyadics(&lower, precision, false, item)?,
                    upper: dyadics(&upper, precision, true, item)?,
                    precision_bits: precision,
                    sweeps: total_sweeps,
                });
            }
        }
        if precision >= limits.max_precision_bits {
            return Ok(ExpectedRewardOutcome::PrecisionBudget {
                lower: dyadics(&lower, precision, false, item)?,
                upper: dyadics(&upper, precision, true, item)?,
            });
        }
        precision = precision.saturating_mul(2).min(limits.max_precision_bits);
    }
}

fn select_action_value(
    values: &[Q],
    objective: UnboundedObjective,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    let mut selected: Option<Q> = None;
    for value in values {
        selected = Some(match selected {
            None => value.clone(),
            Some(current) => match objective {
                UnboundedObjective::Min => item.min(&current, value)?,
                UnboundedObjective::Max => item.max(&current, value)?,
            },
        });
    }
    match selected {
        Some(value) => Ok(value),
        None => Ok(item.zero()?),
    }
}

/// The least fixed point contains states with a zero-reward policy that can
/// remain outside the target forever. It is worth zero for the minimum.
fn zero_reward_end_states(
    graph: &Graph<'_>,
    target: &[bool],
    infinite: &[bool],
    reward: &str,
    item: &ItemExec<'_>,
) -> Result<Vec<bool>, UnboundedError> {
    let mut states = target
        .iter()
        .zip(infinite)
        .map(|(target, infinite)| !target && !infinite)
        .collect::<Vec<_>>();
    loop {
        let mut changed = false;
        for (index, choices) in graph.choices.iter().enumerate() {
            if !states[index] {
                continue;
            }
            let mut can_stay_at_zero = false;
            for choice in choices {
                let mut all_zero = true;
                for edge in &choice.edges {
                    if !states[edge.to.index()] || !reward_value(edge, reward, item)?.is_zero() {
                        all_zero = false;
                        break;
                    }
                }
                if all_zero {
                    can_stay_at_zero = true;
                    break;
                }
            }
            if !can_stay_at_zero {
                states[index] = false;
                changed = true;
            }
        }
        if !changed {
            return Ok(states);
        }
    }
}

/// `value` rounded to `2^-precision`, outward when `upward`, as the rational
/// it denotes.
fn round_rational(
    value: &Rational,
    precision: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    Ok(round(value, precision, upward, item)?.rational(item)?)
}

fn dyadics(
    values: &[Q],
    precision: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Vec<Dyadic>, UnboundedError> {
    values
        .iter()
        .map(|value| Ok(round(value, precision, upward, item)?))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::item::fixture::item;
    use crate::exact_probabilistic::{ProbEdge, ProbKey, ProbStateId, ProductAction, ProductKind};
    use filament_exact::{Integer, Value};
    use ix_trace_rs::trace;

    fn rational(numerator: i64, denominator: i64) -> Q {
        item().small(numerator, denominator).unwrap()
    }

    fn reward_list(
        name: &filament_exact::Identifier,
        amount: i64,
    ) -> crate::exact_probabilistic::Rewards {
        item()
            .boxed(vec![(name.clone(), Value::Integer(Integer::from(amount)))])
            .unwrap()
    }

    fn at(value: &Dyadic) -> Q {
        value.rational(&item()).unwrap()
    }

    fn ge(left: &Q, right: &Q) -> bool {
        item().ge(left, right).unwrap()
    }

    fn le(left: &Q, right: &Q) -> bool {
        item().le(left, right).unwrap()
    }

    fn gt(left: &Q, right: &Q) -> bool {
        item().gt(left, right).unwrap()
    }

    #[test]
    fn retry_reward_bounds_enclose_two_and_separate_three_halves() {
        let reward = crate::exact_probabilistic::item::fixture::identifier(&item(), "R");
        let edge = |from, to, probability| ProbEdge {
            from: ProbStateId(from),
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: ProbStateId(to),
            probability,
            elapsed: rational(0, 1),
            rewards: reward_list(&reward, 1),
        };
        let product = ProbProduct {
            states: (0..2)
                .map(|state| ProbKey {
                    binding: None,
                    activation_binding: None,
                    model: vec![state],
                    monitor: None,
                    accumulator: None,
                    pending: None,
                    certificate_state: None,
                })
                .collect(),
            kind: ProductKind::Dtmc,
            edges: vec![edge(0, 0, rational(1, 2)), edge(0, 1, rational(1, 2))],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let limits = ExactProbLimits {
            precision_bits: 4,
            max_precision_bits: 16,
            max_rational_bits: 1,
            ..ExactProbLimits::default()
        };
        let ExpectedRewardOutcome::Bounds {
            lower,
            upper,
            precision_bits,
            ..
        } = decide_expected_reward_threshold(
            &product,
            &[false, true],
            "R",
            UnboundedObjective::Min,
            &rational(3, 2),
            &limits,
            &item(),
        )
        .unwrap()
        else {
            panic!("the retry chain should separate the threshold by interval iteration");
        };
        assert!(ge(&at(&lower[0]), &rational(3, 2)));
        assert!(le(&at(&lower[0]), &rational(2, 1)));
        assert!(ge(&at(&upper[0]), &rational(2, 1)));
        assert!(precision_bits <= limits.max_precision_bits);
    }

    /// Trace: FR-198-AC-10.
    #[trace("TC-633", "FR-198-AC-10")]
    #[test]
    fn expected_reward_threshold_bounds_both_objectives_of_a_multi_action_mdp() {
        use crate::exact_probabilistic::{ProbStateId, ProductAction, ProductKind};

        let states: Vec<_> = (0..2)
            .map(|state| ProbKey {
                binding: None,
                activation_binding: None,
                model: vec![state],
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            })
            .collect();
        let ids = [ProbStateId(0), ProbStateId(1)];
        let action_states = states.clone();
        let reward = crate::exact_probabilistic::item::fixture::identifier(&item(), "cost");
        let edge = |choice: usize, probability: (i64, i64), amount: i64| ProbEdge {
            from: ids[0],
            choice: ProductAction::PostState(Box::new(action_states[choice].clone())),
            action: None,
            draw: None,
            to: ids[1],
            probability: rational(probability.0, probability.1),
            elapsed: rational(0, 1),
            rewards: reward_list(&reward, amount),
        };
        let product = ProbProduct {
            states,
            kind: ProductKind::Mdp,
            edges: vec![
                edge(0, (1, 10), 2),
                edge(0, (9, 10), 1),
                edge(1, (1, 5), 2),
                edge(1, (4, 5), 1),
            ],
            initial: vec![(0, None, ids[0])],
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let limits = ExactProbLimits {
            max_rational_bits: 3,
            max_iterations: 100,
            precision_bits: 4,
            max_precision_bits: 4,
            ..ExactProbLimits::default()
        };

        let minimum = decide_expected_reward_threshold(
            &product,
            &[false, true],
            "cost",
            UnboundedObjective::Min,
            &rational(1, 1),
            &limits,
            &item(),
        )
        .unwrap();
        let ExpectedRewardOutcome::Bounds { lower, upper, .. } = minimum else {
            panic!("the minimum must be separated above threshold 1");
        };
        assert!(le(&rational(1, 1), &at(&lower[0])));
        assert!(le(&at(&lower[0]), &rational(11, 10)));
        assert!(le(&rational(11, 10), &at(&upper[0])));

        let maximum = decide_expected_reward_threshold(
            &product,
            &[false, true],
            "cost",
            UnboundedObjective::Max,
            &rational(6, 5),
            &limits,
            &item(),
        )
        .unwrap();
        let ExpectedRewardOutcome::PrecisionBudget { lower, upper } = maximum else {
            panic!("the maximum threshold is exact, so its interval cannot separate it");
        };
        assert!(le(&at(&lower[0]), &rational(6, 5)));
        assert!(le(&rational(6, 5), &at(&upper[0])));
    }

    /// Two retry loops into state 2, costing 2 expected from state 0 and 40
    /// from state 1. A threshold one of them equals never separates, so the
    /// interval runs to the precision limit; one both clear stops only when
    /// both have separated, in either initial order.
    #[trace("FR-203-AC-24", "FR-198-AC-10")]
    #[test]
    fn expected_reward_interval_stops_and_budgets_over_every_initial_state() {
        let reward = crate::exact_probabilistic::item::fixture::identifier(&item(), "cost");
        let edge = |from, to, probability, cost: i64| ProbEdge {
            from: ProbStateId(from),
            choice: ProductAction::TerminalStutter,
            action: None,
            draw: None,
            to: ProbStateId(to),
            probability,
            elapsed: rational(0, 1),
            rewards: reward_list(&reward, cost),
        };
        for order in [[0, 1], [1, 0]] {
            let product = ProbProduct {
                states: (0..3)
                    .map(|state| ProbKey {
                        binding: None,
                        activation_binding: None,
                        model: vec![state],
                        monitor: None,
                        accumulator: None,
                        pending: None,
                        certificate_state: None,
                    })
                    .collect(),
                kind: ProductKind::Dtmc,
                edges: vec![
                    edge(0, 0, rational(1, 2), 1),
                    edge(0, 2, rational(1, 2), 1),
                    edge(1, 1, rational(9, 10), 4),
                    edge(1, 2, rational(1, 10), 4),
                ],
                initial: order
                    .iter()
                    .enumerate()
                    .map(|(index, state)| (index as u32, None, ProbStateId(*state)))
                    .collect(),
                decided: Vec::new(),
                labels: Vec::new(),
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            };
            let limits = ExactProbLimits {
                precision_bits: 8,
                max_precision_bits: 8,
                max_iterations: 400,
                ..ExactProbLimits::default()
            };
            let decide = |threshold: Q| {
                decide_expected_reward_threshold(
                    &product,
                    &[false, false, true],
                    "cost",
                    UnboundedObjective::Min,
                    &threshold,
                    &limits,
                    &item(),
                )
                .unwrap()
            };
            let ExpectedRewardOutcome::Bounds { lower, upper, .. } = decide(rational(1, 1)) else {
                panic!("both initial states clear 1: {order:?}");
            };
            assert!(gt(&at(&lower[0]), &rational(1, 1)));
            assert!(gt(&at(&lower[1]), &rational(1, 1)) && ge(&at(&upper[1]), &rational(40, 1)));
            let ExpectedRewardOutcome::PrecisionBudget { lower, upper } = decide(rational(2, 1))
            else {
                panic!("state 0 equals the threshold: {order:?}");
            };
            assert!(le(&at(&lower[0]), &rational(2, 1)) && ge(&at(&upper[0]), &rational(2, 1)));
            assert!(gt(&at(&lower[1]), &rational(2, 1)) && ge(&at(&upper[1]), &rational(40, 1)));
        }
    }
}
