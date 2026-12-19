// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim-relative fraction restoration under the existing model-key budget.

use filament_canonical::{Node, NodeRef};
use filament_exact::{
    Integer, OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic,
};
use fsl_eval::probabilistic::{Accumulator, MeasurePlan, MonitorState};
use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreBudget, ModelRestoreError as Stop};
use ix_trace_rs::implements;

/// Validate canonical fields without a claim, or their full meaning after the
/// caller joins the objective to the actual checked claim's control plan.
#[implements("FR-196-AC-9")]
pub(in crate::probability_certificate) fn preflight(
    objective: &super::super::MeasureObjective,
    claim: Option<&MeasurePlan<'_>>,
    control: NodeRef<'_>,
    accumulator: NodeRef<'_>,
    max_bytes: u64,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<(), Stop> {
    if matches!(objective.kind, "fraction" | "weighted-fraction") {
        let weighted = objective.kind == "weighted-fraction";
        if weighted != objective.reward.is_some() {
            return Err(Stop::Malformed("control"));
        }
        match claim {
            Some(plan) => {
                fraction_control(plan, control, accumulator, max_bytes, budget)?;
            }
            None => {
                fraction_fields(None, weighted, control, accumulator, max_bytes, budget)?;
            }
        }
        if let Some(reward) = &objective.reward {
            let [_, descriptor, unit, _, _] = parts::<5>(accumulator)?;
            super::key::validate_descriptor(reward, descriptor, unit, max_bytes, budget)?;
        }
        return Ok(());
    }
    budget
        .work(1)
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    budget
        .reserve(16 * std::mem::size_of::<NodeRef<'_>>())
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    let [tag, remaining, phase] = parts::<3>(control)?;
    let remaining = count(remaining, budget)?;
    let phase = text(phase)?;
    if text(tag)? != "measure" {
        return Err(Stop::Malformed("control"));
    }
    let threshold = match claim {
        Some(MeasurePlan::Measure {
            within,
            threshold,
            reward,
        }) if reward.is_some() == objective.reward.is_some() && remaining <= *within => {
            Some(threshold)
        }
        Some(_) => return Err(Stop::Malformed("control")),
        None => None,
    };
    let expected_activation = match phase {
        "inactive" if remaining > 0 => false,
        "unactivated" if remaining == 0 => false,
        "active" if remaining > 0 => true,
        "complete" => true,
        "censored" if remaining == 0 => true,
        _ => return Err(Stop::Malformed("control")),
    };
    let (activated, amount) = match objective.kind {
        "steps" if objective.reward.is_none() => {
            let [tag, activated, amount] = parts::<3>(accumulator)?;
            if text(tag)? != "steps" {
                return Err(Stop::Malformed("accumulator"));
            }
            (activated, amount)
        }
        "accumulate" if objective.reward.is_some() => {
            let [tag, activated, descriptor, unit, amount] = parts::<5>(accumulator)?;
            if text(tag)? != "reward" {
                return Err(Stop::Malformed("accumulator"));
            }
            super::key::validate_descriptor(
                objective
                    .reward
                    .as_ref()
                    .ok_or(Stop::Malformed("accumulator"))?,
                descriptor,
                unit,
                max_bytes,
                budget,
            )?;
            (activated, amount)
        }
        _ => return Err(Stop::Malformed("accumulator")),
    };
    if !matches!(activated.node(), Node::Bool(actual) if actual == expected_activation) {
        return Err(Stop::Malformed("control"));
    }
    if let Node::Array(items) = amount.node() {
        if items.len() == 1 {
            let [tag] = parts::<1>(amount)?;
            return match text(tag)? {
                "censored" if phase == "censored" => Ok(()),
                "above-bound" if expected_activation && phase != "censored" => Ok(()),
                _ => Err(Stop::Malformed("accumulator")),
            };
        }
    }
    if phase == "censored" {
        return Err(Stop::Malformed("accumulator"));
    }
    let amount = if objective.kind == "steps" {
        Rational::from_integer(integer(amount, budget)?)
    } else {
        rational(amount, max_bytes, budget)?
    };
    if !expected_activation && !amount.is_zero() {
        return Err(Stop::Malformed("accumulator"));
    }
    if let Some(threshold) = threshold.filter(|_| expected_activation) {
        if !less_or_equal(&amount, threshold, budget)? {
            return Err(Stop::Malformed("accumulator"));
        }
    }
    Ok(())
}

#[implements("FR-196-AC-9")]
fn count(node: NodeRef<'_>, budget: &mut dyn ModelRestoreBudget) -> Result<u64, Stop> {
    let value = text(node)?;
    budget
        .work(u64::try_from(value.len()).map_err(|_| Stop::Key(ModelKeyError::SizeOverflow))?)
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    canonical_integer(value)?;
    value.parse().map_err(|_| Stop::Malformed("control"))
}

#[implements("FR-196-AC-9")]
fn canonical_integer(value: &str) -> Result<(), Stop> {
    if value.is_empty()
        || value.len() > 1 && value.starts_with('0')
        || !value.bytes().all(|byte| byte.is_ascii_digit())
    {
        return Err(Stop::Malformed("accumulator"));
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-9")]
pub(in crate::probability_certificate) fn fraction_control(
    plan: &MeasurePlan<'_>,
    control: NodeRef<'_>,
    accumulator: NodeRef<'_>,
    max_bytes: u64,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<(MonitorState, Accumulator), Stop> {
    let MeasurePlan::Fraction { window, weight } = plan else {
        return Err(Stop::Malformed("control"));
    };
    fraction_fields(
        Some(*window),
        weight.is_some(),
        control,
        accumulator,
        max_bytes,
        budget,
    )
}

/// A missing window denotes raw canonical admission, not a fabricated claim.
#[implements("FR-196-AC-9")]
fn fraction_fields(
    window: Option<u64>,
    weighted: bool,
    control: NodeRef<'_>,
    accumulator: NodeRef<'_>,
    max_bytes: u64,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<(MonitorState, Accumulator), Stop> {
    budget
        .work(1)
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    budget
        .reserve(16 * std::mem::size_of::<NodeRef<'_>>())
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    let [tag, remaining, phase] = parts::<3>(control)?;
    if text(tag)? != "fraction" {
        return Err(Stop::Malformed("control"));
    }
    let remaining = count(remaining, budget)?;
    let positions = window
        .map(|window| window.checked_add(1).ok_or(Stop::Malformed("control")))
        .transpose()?;
    let phase = text(phase)?;
    if !matches!(phase, "complete" | "collecting")
        || positions.is_some_and(|positions| {
            remaining > positions
                || phase
                    != if remaining == 0 {
                        "complete"
                    } else {
                        "collecting"
                    }
        })
    {
        return Err(Stop::Malformed("control"));
    }
    let sums = match weighted {
        false => {
            let [tag, truths, count] = parts::<3>(accumulator)?;
            if text(tag)? != "count-fraction" {
                return Err(Stop::Malformed("control"));
            }
            let true_count = self::count(truths, budget)?;
            let position_count = self::count(count, budget)?;
            if true_count > position_count
                || positions.is_some_and(|positions| {
                    position_count.checked_add(remaining) != Some(positions)
                })
            {
                return Err(Stop::Malformed("control"));
            }
            Accumulator::CountFraction {
                true_count,
                position_count,
            }
        }
        true => {
            let [tag, _, _, truths, total] = parts::<5>(accumulator)?;
            if text(tag)? != "weighted-fraction" {
                return Err(Stop::Malformed("control"));
            }
            let true_sum = rational(truths, max_bytes, budget)?;
            let total_sum = rational(total, max_bytes, budget)?;
            let zero = Rational::from_integer(Integer::zero());
            for (left, right) in [(&zero, &true_sum), (&true_sum, &total_sum)] {
                if !less_or_equal(left, right, budget)? {
                    return Err(Stop::Malformed("control"));
                }
            }
            if positions == Some(remaining) && (!true_sum.is_zero() || !total_sum.is_zero())
                || remaining == 0 && total_sum.is_zero()
            {
                return Err(Stop::Malformed("control"));
            }
            Accumulator::WeightedFraction {
                true_sum,
                total_sum,
            }
        }
    };
    Ok((MonitorState::Fraction { remaining }, sums))
}

#[implements("FR-196-AC-9")]
fn parts<const N: usize>(node: NodeRef<'_>) -> Result<[NodeRef<'_>; N], Stop> {
    let Node::Array(mut items) = node.node() else {
        return Err(Stop::Malformed("control"));
    };
    if items.len() != N {
        return Err(Stop::Malformed("control"));
    }
    let mut parts = [node; N];
    for part in &mut parts {
        *part = items.next().ok_or(Stop::Malformed("control"))?;
    }
    Ok(parts)
}

fn text(node: NodeRef<'_>) -> Result<&str, Stop> {
    match node.node() {
        Node::String(text) => Ok(text),
        _ => Err(Stop::Malformed("control")),
    }
}

fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(filament_exact::Stop::Semantic(_)) => Err(Stop::Malformed("accumulator")),
        Outcome::Stopped(stop) => Err(Stop::KernelStop(Box::new(stop))),
    }
}

fn less_or_equal(
    left: &Rational,
    right: &Rational,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<bool, Stop> {
    let (bounds, storage) = budget.bounds();
    completed(filament_exact::order_numbers(
        OrderingOperator::LessOrEqual,
        OrderedOperands::Rationals(left, right),
        bounds,
        storage,
    ))
}

fn divide(
    numerator: &Rational,
    denominator: &Rational,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<Rational, Stop> {
    let (bounds, storage) = budget.bounds();
    completed(filament_exact::evaluate_rational_arithmetic(
        RationalArithmetic::Divide(numerator, denominator),
        None,
        bounds,
        storage,
    ))
}

#[implements("FR-196-AC-9")]
fn integer(node: NodeRef<'_>, budget: &mut dyn ModelRestoreBudget) -> Result<Integer, Stop> {
    let text = text(node)?;
    budget
        .work(
            u64::try_from(text.len().saturating_mul(text.len()))
                .map_err(|_| Stop::Key(ModelKeyError::SizeOverflow))?,
        )
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    budget
        .reserve(text.len().saturating_mul(4))
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    canonical_integer(text)?;
    let value = text.parse().map_err(|_| Stop::Malformed("accumulator"))?;
    budget
        .integer(&value)
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    Ok(value)
}

#[implements("FR-196-AC-9")]
fn rational(
    node: NodeRef<'_>,
    max_bytes: u64,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<Rational, Stop> {
    let [numerator, denominator] = parts::<2>(node)?;
    let original_numerator = text(numerator)?;
    let original_denominator = text(denominator)?;
    let numerator = Rational::from_integer(integer(numerator, budget)?);
    let denominator = Rational::from_integer(integer(denominator, budget)?);
    let value = divide(&numerator, &denominator, budget)?;
    for (value, original) in [
        (value.numerator(), original_numerator),
        (value.denominator(), original_denominator),
    ] {
        let canonical =
            fsl_foundation::scalar_wire::integer_text(value, max_bytes, Some(&mut *budget))
                .map_err(super::key::encoding_error)?;
        budget
            .work(
                u64::try_from(original.len())
                    .map_err(|_| Stop::Key(ModelKeyError::SizeOverflow))?,
            )
            .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
        if canonical != original {
            return Err(Stop::Malformed("accumulator"));
        }
    }
    Ok(value)
}
