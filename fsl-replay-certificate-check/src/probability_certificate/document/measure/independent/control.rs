// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-position semantics owned by the finite-horizon certificate checker.

use super::{arithmetic, boxed, completed, whole, zero};
use crate::certificate::exact_ops;
use crate::probability_certificate::ProbabilityCheck;
use filament_exact::{
    Identifier, OrderedOperands, OrderingOperator, Rational, RationalArithmetic, Value,
};
use fsl_eval::probabilistic::{
    Accumulator, Amount, DeadlinePhase, FormulaState, MeasureError, MeasurePhase, MeasurePlan,
    MonitorState,
};
use ix_trace_rs::implements;

#[implements("FR-196-AC-7", "FR-196-AC-11")]
pub(in crate::probability_certificate) fn is_decided(control: MonitorState) -> bool {
    match control {
        MonitorState::Formula(state) => matches!(state, FormulaState::Decided(_)),
        MonitorState::Measure { phase, .. } => matches!(
            phase,
            MeasurePhase::Complete | MeasurePhase::Censored | MeasurePhase::Unactivated
        ),
        MonitorState::Fraction { remaining } => remaining == 0,
        MonitorState::Deadline { phase, .. } => !matches!(phase, DeadlinePhase::Pending),
    }
}

#[implements("FR-196-AC-7", "FR-196-AC-11")]
pub(in crate::probability_certificate) fn initial_control(
    plan: &MeasurePlan<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<(Option<MonitorState>, Option<Accumulator>), MeasureError> {
    match plan {
        MeasurePlan::Measure { reward, within, .. } => Ok((
            Some(MonitorState::Measure {
                remaining: *within,
                phase: MeasurePhase::Inactive,
            }),
            Some(amount_accumulator(
                reward.is_none(),
                false,
                Amount::Exact(zero(meter)?),
            )),
        )),
        MeasurePlan::Fraction { window, weight } => {
            fraction_initial(*window, weight.is_some(), meter)
        }
    }
}

#[implements("FR-196-AC-7", "FR-196-AC-11")]
pub(in crate::probability_certificate) fn start(
    plan: &MeasurePlan<'_>,
    truths: &[bool],
    meter: &ProbabilityCheck<'_>,
) -> Result<(Option<MonitorState>, Option<Accumulator>), MeasureError> {
    match plan {
        MeasurePlan::Measure {
            reward,
            threshold,
            within,
        } => {
            let [from, until] = truths else {
                return Err(MeasureError::Broken("a-measure-reads-two-predicates"));
            };
            position(
                reward.is_none(),
                *within,
                activation(*from, *until),
                Amount::Exact(zero(meter)?),
                threshold,
                meter,
            )
        }
        MeasurePlan::Fraction { window, weight } => {
            fraction_initial(*window, weight.is_some(), meter)
        }
    }
}

fn fraction_initial(
    window: u64,
    weighted: bool,
    meter: &ProbabilityCheck<'_>,
) -> Result<(Option<MonitorState>, Option<Accumulator>), MeasureError> {
    let remaining = window
        .checked_add(1)
        .ok_or(MeasureError::Broken("fraction-window-overflow"))?;
    let sums = if weighted {
        Accumulator::WeightedFraction {
            true_sum: zero(meter)?,
            total_sum: zero(meter)?,
        }
    } else {
        Accumulator::CountFraction {
            true_count: 0,
            position_count: 0,
        }
    };
    Ok((Some(MonitorState::Fraction { remaining }), Some(sums)))
}

#[implements("FR-196-AC-7", "FR-196-AC-11")]
pub(in crate::probability_certificate) fn reads_post(
    plan: &MeasurePlan<'_>,
    control: Option<MonitorState>,
) -> bool {
    !matches!(
        (plan, control),
        (
            MeasurePlan::Fraction { .. },
            Some(MonitorState::Fraction { remaining: 1 })
        )
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-7", "FR-196-AC-11")]
pub(in crate::probability_certificate) fn step(
    plan: &MeasurePlan<'_>,
    monitor: Option<MonitorState>,
    accumulator: Option<&Accumulator>,
    source: &[bool],
    post: &[bool],
    rewards: &[(Identifier, Value)],
    meter: &ProbabilityCheck<'_>,
) -> Result<(Option<MonitorState>, Option<Accumulator>), MeasureError> {
    match (plan, monitor, accumulator) {
        (
            MeasurePlan::Measure {
                reward, threshold, ..
            },
            Some(MonitorState::Measure { remaining, phase }),
            Some(held),
        ) => {
            let [from, until] = post else {
                return Err(MeasureError::Broken("a-measure-reads-two-predicates"));
            };
            let remaining = remaining
                .checked_sub(1)
                .ok_or(MeasureError::Broken("a-decided-state-is-not-stepped"))?;
            let amount = match held {
                Accumulator::Steps { amount, .. } | Accumulator::Reward { amount, .. } => amount,
                _ => return Err(MeasureError::Broken("a-measure-holds-an-amount")),
            };
            let (next_phase, amount) = match phase {
                MeasurePhase::Inactive => (activation(*from, *until), amount.clone()),
                MeasurePhase::Active => {
                    let contribution = match reward {
                        Some(name) => magnitude(rewards, name, meter)?,
                        None => whole(1, meter)?,
                    };
                    let sum = match amount {
                        Amount::Exact(sum) => Amount::Exact(boxed(
                            arithmetic(RationalArithmetic::Add(sum, &contribution), meter)?,
                            meter,
                        )?),
                        Amount::AboveBound => Amount::AboveBound,
                        Amount::Censored => Amount::Censored,
                    };
                    (
                        if *until {
                            MeasurePhase::Complete
                        } else {
                            MeasurePhase::Active
                        },
                        sum,
                    )
                }
                MeasurePhase::Complete | MeasurePhase::Censored | MeasurePhase::Unactivated => {
                    return Err(MeasureError::Broken("a-decided-state-is-not-stepped"))
                }
            };
            position(
                reward.is_none(),
                remaining,
                next_phase,
                amount,
                threshold,
                meter,
            )
        }
        (
            MeasurePlan::Fraction { weight, .. },
            Some(MonitorState::Fraction { remaining }),
            Some(held),
        ) => {
            let remaining = remaining
                .checked_sub(1)
                .ok_or(MeasureError::Broken("a-decided-state-is-not-stepped"))?;
            let [holds] = source else {
                return Err(MeasureError::Broken("a-fraction-reads-one-predicate"));
            };
            let sums = match (held, weight) {
                (
                    Accumulator::CountFraction {
                        true_count,
                        position_count,
                    },
                    None,
                ) => Accumulator::CountFraction {
                    true_count: true_count
                        .checked_add(u64::from(*holds))
                        .ok_or(MeasureError::Broken("fraction-count-overflow"))?,
                    position_count: position_count
                        .checked_add(1)
                        .ok_or(MeasureError::Broken("fraction-count-overflow"))?,
                },
                (
                    Accumulator::WeightedFraction {
                        true_sum,
                        total_sum,
                    },
                    Some(name),
                ) => {
                    let contribution = magnitude(rewards, name, meter)?;
                    Accumulator::WeightedFraction {
                        true_sum: if *holds {
                            boxed(
                                arithmetic(
                                    RationalArithmetic::Add(true_sum, &contribution),
                                    meter,
                                )?,
                                meter,
                            )?
                        } else {
                            true_sum.clone()
                        },
                        total_sum: boxed(
                            arithmetic(RationalArithmetic::Add(total_sum, &contribution), meter)?,
                            meter,
                        )?,
                    }
                }
                _ => return Err(MeasureError::Broken("a-fraction-holds-its-sums")),
            };
            if remaining == 0 {
                if let Accumulator::WeightedFraction {
                    true_sum,
                    total_sum,
                } = &sums
                {
                    if total_sum.is_zero() {
                        arithmetic(RationalArithmetic::Divide(true_sum, total_sum), meter)?;
                    }
                }
            }
            Ok((Some(MonitorState::Fraction { remaining }), Some(sums)))
        }
        _ => Err(MeasureError::Broken("control-matches-plan")),
    }
}

fn activation(from: bool, until: bool) -> MeasurePhase {
    match (from, until) {
        (false, _) => MeasurePhase::Inactive,
        (true, false) => MeasurePhase::Active,
        (true, true) => MeasurePhase::Complete,
    }
}

fn amount_accumulator(steps: bool, activated: bool, amount: Amount) -> Accumulator {
    if steps {
        Accumulator::Steps { activated, amount }
    } else {
        Accumulator::Reward { activated, amount }
    }
}

fn position(
    steps: bool,
    remaining: u64,
    phase: MeasurePhase,
    amount: Amount,
    threshold: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<(Option<MonitorState>, Option<Accumulator>), MeasureError> {
    let activated = phase != MeasurePhase::Inactive;
    let amount = match amount {
        Amount::Exact(value) if activated => {
            let above = completed(meter.order(
                OrderingOperator::Greater,
                OrderedOperands::Rationals(&value, threshold),
            ))?;
            if above {
                Amount::AboveBound
            } else {
                Amount::Exact(value)
            }
        }
        other => other,
    };
    let (phase, amount) = match (phase, remaining) {
        (MeasurePhase::Inactive, 0) => (MeasurePhase::Unactivated, amount),
        (MeasurePhase::Active, 0) => (MeasurePhase::Censored, Amount::Censored),
        (phase, _) => (phase, amount),
    };
    Ok((
        Some(MonitorState::Measure { remaining, phase }),
        Some(amount_accumulator(steps, activated, amount)),
    ))
}

// Reading a contribution does not spend the reward graph's edge counter.
fn magnitude(
    rewards: &[(Identifier, Value)],
    name: &Identifier,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, MeasureError> {
    let (_, value) = rewards
        .iter()
        .find(|(candidate, _)| candidate == name)
        .ok_or(MeasureError::Broken("a-step-carries-every-reward"))?;
    match value {
        Value::Integer(value) => Ok(exact_ops::whole(value, meter)?),
        Value::Quantity(value) => Ok(exact_ops::copy_rational(value.magnitude(), meter)?),
        _ => Err(MeasureError::Broken("a-reward-is-an-integer-or-a-quantity")),
    }
}
