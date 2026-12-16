// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent affine interpretation of the plan's checked time expressions.

use filament_checked::node::NodeKind;
use filament_exact::{
    ArithmeticOperator, Charge, ChargePoint, Integer, NodeKey, Quantity, Rational, Value, ValueType,
};
use fsl_eval::automaton::{
    copy_policy_delay, copy_policy_integer, grow_policy_storage, policy_number, PolicyStateError,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::value::plan_nodes::{is_field, PlanNode};
use ix_trace_rs::implements;

/// The interpretation `slope * clock + offset` of one selected original term.
struct Affine {
    delay: bool,
    slope: Rational,
    offset: Rational,
}

#[implements("FR-1012-AC-18", "FSpec-FR-808-AC-3")]
pub(super) fn has_elapsed_minimum<'a, N: PlanNode<'a>>(
    original: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &ModelSystem<'_>,
) -> Result<bool, PolicyStateError> {
    Ok(affine(original, plan, step, system)?
        .is_some_and(|form| !form.delay && form.slope.numerator() > &Integer::zero()))
}

#[implements("FR-1012-AC-18", "FSpec-FR-808-AC-2")]
pub(super) fn goal_cuts<'a, N: PlanNode<'a>>(
    root: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &ModelSystem<'_>,
) -> Result<Vec<(bool, Rational)>, PolicyStateError> {
    let mut result = Vec::new();
    let mut pending = Vec::new();
    grow_policy_storage(&mut pending, 1, &mut system.evaluation_meter())?;
    pending.push(root);
    while let Some(node) = pending.pop() {
        work(system)?;
        if let NodeKind::Order(_, _, left, right) | NodeKind::Equality(_, _, left, right) =
            node.kind()
        {
            let left = node.at(*left);
            let right = node.at(*right);
            let pair = match (quantity_literal(left), quantity_literal(right)) {
                (None, Some(bound)) => Some((left, bound)),
                (Some(bound), None) => Some((right, bound)),
                _ => None,
            };
            if let Some((expression, bound)) = pair {
                if matches!(expression.value_type(), ValueType::Quantity(unit) if unit == bound.unit())
                {
                    if let Some(form) = affine(expression, plan, step, system)? {
                        let relative = policy_number(system, |mut fund| {
                            bound.magnitude().sub_with_funding(&form.offset, &mut fund)
                        })?;
                        let cut = policy_number(system, |mut fund| {
                            relative.div_with_funding(&form.slope, &mut fund)
                        })?
                        .ok_or(PolicyStateError::Invalid)?;
                        grow_policy_storage(&mut result, 1, &mut system.evaluation_meter())?;
                        result.push((form.delay, cut));
                        continue;
                    }
                }
            }
        }
        if is_field(node, plan, "elapsed") || is_field(node, step, "delay") {
            return Err(PolicyStateError::UnsupportedGoalComparison);
        }
        let children = node.children();
        grow_policy_storage(&mut pending, children.len(), &mut system.evaluation_meter())?;
        pending.extend(children.rev());
    }
    Ok(result)
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn affine<'a, N: PlanNode<'a>>(
    mut node: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &ModelSystem<'_>,
) -> Result<Option<Affine>, PolicyStateError> {
    let ValueType::Quantity(unit) = node.value_type() else {
        return Ok(None);
    };
    let mut slope = Rational::from_integer(Integer::one());
    let mut offset = Rational::from_integer(Integer::zero());
    loop {
        work(system)?;
        if !matches!(node.value_type(), ValueType::Quantity(actual) if actual == unit) {
            return Ok(None);
        }
        let delay = is_field(node, step, "delay");
        if delay || is_field(node, plan, "elapsed") {
            return Ok(Some(Affine {
                delay,
                slope,
                offset,
            }));
        }
        match node.kind() {
            NodeKind::QuantityScale { quantity, factor }
            | NodeKind::QuantityScaleDiv { quantity, factor } => {
                let Some(factor) = factor_value(node.at(*factor), system)? else {
                    return Ok(None);
                };
                if factor.is_zero() {
                    return Ok(None);
                }
                slope = match node.kind() {
                    NodeKind::QuantityScaleDiv { .. } => policy_number(system, |mut fund| {
                        slope.div_with_funding(&factor, &mut fund)
                    })?
                    .ok_or(PolicyStateError::Invalid)?,
                    _ => policy_number(system, |mut fund| {
                        slope.mul_with_funding(&factor, &mut fund)
                    })?,
                };
                node = node.at(*quantity);
            }
            NodeKind::Quantity(
                operator @ (ArithmeticOperator::Add | ArithmeticOperator::Subtract),
                left,
                right,
            ) => {
                let left = node.at(*left);
                let right = node.at(*right);
                let subtract = *operator == ArithmeticOperator::Subtract;
                let (child, constant, negate_child, subtract_constant) =
                    match (quantity_literal(left), quantity_literal(right)) {
                        (None, Some(constant)) => (left, constant, false, subtract),
                        (Some(constant), None) => (right, constant, subtract, false),
                        _ => return Ok(None),
                    };
                if constant.unit() != unit {
                    return Ok(None);
                }
                let adjustment = policy_number(system, |mut fund| {
                    slope.mul_with_funding(constant.magnitude(), &mut fund)
                })?;
                offset = policy_number(system, |mut fund| {
                    if subtract_constant {
                        offset.sub_with_funding(&adjustment, &mut fund)
                    } else {
                        offset.add_with_funding(&adjustment, &mut fund)
                    }
                })?;
                if negate_child {
                    slope = policy_number(system, |mut fund| slope.neg_with_funding(&mut fund))?;
                }
                node = child;
            }
            _ => return Ok(None),
        }
    }
}

fn quantity_literal<'a, N: PlanNode<'a>>(node: N) -> Option<&'a Quantity> {
    match node.kind() {
        NodeKind::Literal(index) => match N::literal(index) {
            Value::Quantity(value) => Some(value),
            _ => None,
        },
        _ => None,
    }
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19")]
fn factor_value<'a, N: PlanNode<'a>>(
    mut node: N,
    system: &ModelSystem<'_>,
) -> Result<Option<Rational>, PolicyStateError> {
    let mut negative = false;
    loop {
        work(system)?;
        match node.kind() {
            NodeKind::Coerce(inner, _) => node = node.at(*inner),
            NodeKind::Negate(inner)
            | NodeKind::RationalNegate(inner, _)
            | NodeKind::DecimalNegate(inner, _) => {
                negative = !negative;
                node = node.at(*inner);
            }
            NodeKind::Literal(index) => {
                let value = match N::literal(index) {
                    Value::Integer(value) => copy_policy_integer(system, value)?,
                    Value::Rational(value) => {
                        copy_policy_delay(system, value, &mut system.evaluation_meter())?
                    }
                    Value::Decimal(value) => policy_number(system, |mut fund| {
                        value.normalized().to_rational_with_funding(&mut fund)
                    })?,
                    _ => return Ok(None),
                };
                if negative {
                    return policy_number(system, |mut fund| value.neg_with_funding(&mut fund))
                        .map(Some);
                }
                return Ok(Some(value));
            }
            _ => return Ok(None),
        }
    }
}

fn work(system: &ModelSystem<'_>) -> Result<(), PolicyStateError> {
    system
        .evaluation_meter()
        .charge(Charge::new(ChargePoint::ModelCandidate).work(Integer::one()))
        .map_err(PolicyStateError::Accounting)
}
