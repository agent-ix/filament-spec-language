// SPDX-License-Identifier: AGPL-3.0-or-later
//! Claim-relative fraction restoration under the existing model-key budget.

use filament_exact::{
    Integer, OrderedOperands, OrderingOperator, Outcome, Rational, RationalArithmetic,
};
use fsl_eval::probabilistic::{Accumulator, MeasurePlan, MonitorState};
use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreBudget, ModelRestoreError as Stop};
use quire_canonical::{Node, NodeRef};
use ix_trace_rs::implements;

#[ix_trace_rs::string_edge]
#[implements("FR-196-AC-9")]
pub(in crate::probability_certificate) fn fraction_control(
    plan: &MeasurePlan<'_>,
    control: NodeRef<'_>,
    accumulator: NodeRef<'_>,
    budget: &mut dyn ModelRestoreBudget,
) -> Result<(MonitorState, Accumulator), Stop> {
    let MeasurePlan::Fraction { window, weight } = plan else {
        return Err(Stop::Malformed("control"));
    };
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
    let remaining: u64 = text(remaining)?
        .parse()
        .map_err(|_| Stop::Malformed("control"))?;
    let positions = window.checked_add(1).ok_or(Stop::Malformed("control"))?;
    if remaining > positions
        || text(phase)?
            != if remaining == 0 {
                "complete"
            } else {
                "collecting"
            }
    {
        return Err(Stop::Malformed("control"));
    }
    let sums = match weight {
        None => {
            let [tag, truths, count] = parts::<3>(accumulator)?;
            if text(tag)? != "count-fraction" {
                return Err(Stop::Malformed("control"));
            }
            let true_count: u64 = text(truths)?
                .parse()
                .map_err(|_| Stop::Malformed("control"))?;
            let position_count: u64 = text(count)?
                .parse()
                .map_err(|_| Stop::Malformed("control"))?;
            if true_count > position_count
                || position_count.checked_add(remaining) != Some(positions)
            {
                return Err(Stop::Malformed("control"));
            }
            Accumulator::CountFraction {
                true_count,
                position_count,
            }
        }
        Some(_) => {
            let [tag, _, _, truths, total] = parts::<5>(accumulator)?;
            if text(tag)? != "weighted-fraction" {
                return Err(Stop::Malformed("control"));
            }
            let true_sum = rational(truths, budget)?;
            let total_sum = rational(total, budget)?;
            let zero = Rational::from_integer(Integer::zero());
            for (left, right) in [(&zero, &true_sum), (&true_sum, &total_sum)] {
                if !completed(filament_exact::order_numbers(
                    OrderingOperator::LessOrEqual,
                    OrderedOperands::Rationals(left, right),
                    budget.meter(),
                ))? {
                    return Err(Stop::Malformed("control"));
                }
            }
            if remaining == positions && (!true_sum.is_zero() || !total_sum.is_zero())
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

fn parts<const N: usize>(node: NodeRef<'_>) -> Result<[NodeRef<'_>; N], Stop> {
    let Node::Array(items) = node.node() else {
        return Err(Stop::Malformed("control"));
    };
    if items.len() != N {
        return Err(Stop::Malformed("control"));
    }
    items
        .collect::<Vec<_>>()
        .try_into()
        .map_err(|_| Stop::Malformed("control"))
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
        Outcome::Incomplete(error) => Err(Stop::Accounting(Box::new(error))),
        Outcome::Undefined(_) | Outcome::Refused(_) => Err(Stop::Malformed("accumulator")),
    }
}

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
    let value = text.parse().map_err(|_| Stop::Malformed("accumulator"))?;
    budget
        .integer(&value)
        .map_err(|_| Stop::Key(ModelKeyError::Denied))?;
    Ok(value)
}

fn rational(node: NodeRef<'_>, budget: &mut dyn ModelRestoreBudget) -> Result<Rational, Stop> {
    let [numerator, denominator] = parts::<2>(node)?;
    let numerator = Rational::from_integer(integer(numerator, budget)?);
    let denominator = Rational::from_integer(integer(denominator, budget)?);
    completed(filament_exact::evaluate_rational_arithmetic(
        RationalArithmetic::Divide(&numerator, &denominator),
        None,
        budget.meter(),
    ))
}
