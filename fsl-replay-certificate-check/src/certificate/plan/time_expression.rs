// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent affine interpretation of the plan's checked time expressions.

use filament_checked::node::NodeKind;
use filament_exact::{
    ArithmeticOperator, Integer, NodeKey, Quantity, Rational, RationalArithmetic, Value, ValueType,
};
use fsl_eval::automaton::{
    copy_policy_delay, copy_policy_integer, grow_policy_storage, PolicyStateError,
};

use crate::certificate::exact_ops;
use fsl_eval::context::EvalContext;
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
    exec: &EvalContext<'_>,
) -> Result<bool, PolicyStateError> {
    Ok(affine(original, plan, step, exec)?
        .is_some_and(|form| !form.delay && form.slope.numerator() > &Integer::zero()))
}

#[implements("FR-1012-AC-18", "FSpec-FR-808-AC-2")]
pub(super) fn goal_cuts<'a, N: PlanNode<'a>>(
    root: N,
    plan: &NodeKey,
    step: &NodeKey,
    exec: &EvalContext<'_>,
) -> Result<Vec<(bool, Rational)>, PolicyStateError> {
    let mut result = Vec::new();
    let mut pending = Vec::new();
    grow_policy_storage(&mut pending, 1, exec)?;
    pending.push(root);
    while let Some(node) = pending.pop() {
        work(exec)?;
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
                    if let Some(form) = affine(expression, plan, step, exec)? {
                        let relative = exact_ops::rational(
                            RationalArithmetic::Subtract(bound.magnitude(), &form.offset),
                            exec,
                        )?;
                        if form.slope.is_zero() {
                            return Err(PolicyStateError::Invalid);
                        }
                        let cut = exact_ops::rational(
                            RationalArithmetic::Divide(&relative, &form.slope),
                            exec,
                        )?;
                        grow_policy_storage(&mut result, 1, exec)?;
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
        grow_policy_storage(&mut pending, children.len(), exec)?;
        pending.extend(children.rev());
    }
    Ok(result)
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn affine<'a, N: PlanNode<'a>>(
    mut node: N,
    plan: &NodeKey,
    step: &NodeKey,
    exec: &EvalContext<'_>,
) -> Result<Option<Affine>, PolicyStateError> {
    let ValueType::Quantity(unit) = node.value_type() else {
        return Ok(None);
    };
    let mut slope = exact_ops::whole(&Integer::one(), exec)?;
    let mut offset = exact_ops::whole(&Integer::zero(), exec)?;
    loop {
        work(exec)?;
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
                let Some(factor) = factor_value(node.at(*factor), exec)? else {
                    return Ok(None);
                };
                if factor.is_zero() {
                    return Ok(None);
                }
                slope = match node.kind() {
                    NodeKind::QuantityScaleDiv { .. } => {
                        exact_ops::rational(RationalArithmetic::Divide(&slope, &factor), exec)?
                    }
                    _ => exact_ops::rational(RationalArithmetic::Multiply(&slope, &factor), exec)?,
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
                let adjustment = exact_ops::rational(
                    RationalArithmetic::Multiply(&slope, constant.magnitude()),
                    exec,
                )?;
                offset = exact_ops::rational(
                    if subtract_constant {
                        RationalArithmetic::Subtract(&offset, &adjustment)
                    } else {
                        RationalArithmetic::Add(&offset, &adjustment)
                    },
                    exec,
                )?;
                if negate_child {
                    slope = exact_ops::rational(RationalArithmetic::Negate(&slope), exec)?;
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
    exec: &EvalContext<'_>,
) -> Result<Option<Rational>, PolicyStateError> {
    let mut negative = false;
    loop {
        work(exec)?;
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
                    Value::Integer(value) => copy_policy_integer(exec, value)?,
                    Value::Rational(value) => copy_policy_delay(value, exec)?,
                    Value::Decimal(value) => value
                        .normalized()
                        .to_rational(exec.bounds(), exec.builder())?,
                    _ => return Ok(None),
                };
                if negative {
                    return Ok(Some(exact_ops::rational(
                        RationalArithmetic::Negate(&value),
                        exec,
                    )?));
                }
                return Ok(Some(value));
            }
            _ => return Ok(None),
        }
    }
}

/// Observe cancellation and the deadline at each node visited.
fn work(exec: &EvalContext<'_>) -> Result<(), PolicyStateError> {
    exec.bounds().poll().map_err(PolicyStateError::from)
}
