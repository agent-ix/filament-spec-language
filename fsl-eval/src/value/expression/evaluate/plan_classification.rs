// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan cost and field classification over the evaluator's original node sources.

use filament_checked::node::{Arithmetic, CheckedNode, NodeKind, Visit};
use filament_checked::CheckedBody;
use filament_exact::{NodeKey, Value, ValueType};

use super::plan_nodes::PlanNode;
use ix_trace_rs::implements;

/// Whether an original checked body reads a field of this exact plan record.
pub fn plan_reads_field(body: &CheckedBody, record: &NodeKey, field: &str) -> bool {
    reads_field(body.root(), record, field)
}

/// Whether a checked objective is an additive sum of independent plan steps.
#[implements("FSpec-FR-802-AC-7")]
pub fn plan_is_step_sum(body: &CheckedBody, plan: &NodeKey) -> bool {
    is_step_sum(body.root(), plan)
}

/// Select the sum part of a root sum plus an admitted numeric constant.
#[implements("FSpec-FR-802-AC-7")]
pub fn plan_step_sum_node(root: CheckedNode<'_>) -> CheckedNode<'_> {
    step_sum_node(root)
}

/// Whether an original admitted node reads a field of this exact record.
pub fn reads_field<'a, N: PlanNode<'a>>(root: N, record: &NodeKey, field: &str) -> bool {
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        if matches!(node.kind(), NodeKind::Field { field: read, .. }
            if read.name() == field && &read.declaration() == record)
        {
            return true;
        }
        pending.extend(node.children());
    }
    false
}

/// Whether this original objective is exactly the selected record field.
/// A larger expression containing the field has a different extremum and
/// cannot inherit that field's raw lower bound.
#[implements("FR-1012-AC-19", "FSpec-FR-802-AC-5", "FSpec-FR-808-AC-3")]
pub fn is_field<'a, N: PlanNode<'a>>(root: N, record: &NodeKey, name: &str) -> bool {
    matches!(root.kind(), NodeKind::Field { field, .. }
        if field.name() == name && &field.declaration() == record)
}


/// Whether increasing elapsed time strictly increases this original objective.
/// A literal quantity offset and a nonzero fixed scale preserve strict
/// monotonicity. Subtracting the elapsed term or a negative scale reverses it.
/// The ordinary evaluator will read the exact objective at the zone endpoint.
#[implements("FR-1012-AC-19", "FSpec-FR-802-AC-5", "FSpec-FR-808-AC-3")]
pub fn elapsed_objective_increases<'a, N: PlanNode<'a>>(
    mut node: N,
    plan: &NodeKey,
) -> bool {
    use filament_exact::ArithmeticOperator::{Add, Subtract};

    let mut increases = true;
    loop {
        if is_field(node, plan, "elapsed") {
            return increases;
        }
        match node.kind() {
            NodeKind::QuantityScale { quantity, factor }
            | NodeKind::QuantityScaleDiv { quantity, factor } => {
                let Some(positive) = literal_nonzero_sign(node.at(*factor)) else {
                    return false;
                };
                increases = increases == positive;
                node = node.at(*quantity);
            }
            NodeKind::Quantity(op @ (Add | Subtract), left, right) => {
                let (left, right) = (node.at(*left), node.at(*right));
                if matches!(right.kind(), NodeKind::Literal(literal)
                    if matches!(N::literal(literal), Value::Quantity(_)))
                {
                    node = left;
                } else if matches!(left.kind(), NodeKind::Literal(literal)
                    if matches!(N::literal(literal), Value::Quantity(_)))
                {
                    increases = increases != (*op == Subtract);
                    node = right;
                } else {
                    return false;
                }
            }
            _ => return false,
        }
    }
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
fn literal_nonzero_sign<'a, N: PlanNode<'a>>(mut node: N) -> Option<bool> {
    use std::cmp::Ordering;

    let mut negate = false;
    loop {
        match node.kind() {
            NodeKind::Coerce(child, _) => node = node.at(*child),
            NodeKind::Negate(child)
            | NodeKind::RationalNegate(child, _)
            | NodeKind::DecimalNegate(child, _) => {
                negate = !negate;
                node = node.at(*child);
            }
            NodeKind::Literal(literal) => {
                let zero = filament_exact::Integer::zero();
                let comparison = match N::literal(literal) {
                    Value::Integer(integer) => integer.cmp(&zero),
                    Value::Rational(rational) => rational.numerator().cmp(&zero),
                    Value::Decimal(decimal) => decimal.representation().coefficient().cmp(&zero),
                    _ => return None,
                };
                return match comparison {
                    Ordering::Equal => None,
                    Ordering::Less => Some(negate),
                    Ordering::Greater => Some(!negate),
                };
            }
            _ => return None,
        }
    }
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn affine_comparison_boundary<'a, N: PlanNode<'a>>(
    mut expression: N,
    other: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &crate::simulation::model::ModelSystem<'_>,
) -> Result<Option<(bool, filament_exact::Rational)>, crate::automaton::PolicyStateError> {
    use crate::automaton::{policy_number, PolicyStateError};
    use filament_exact::{ArithmeticOperator, Charge, ChargePoint, Integer};
    use std::borrow::Cow;

    let Some(literal) = quantity_literal(other) else {
        return Ok(None);
    };
    let unit = literal.unit();
    let mut point = Cow::Borrowed(literal.magnitude());
    loop {
        system.evaluation_meter().charge(
            Charge::new(ChargePoint::ModelCandidate).work(Integer::one()),
        ).map_err(PolicyStateError::Accounting)?;
        if !matches!(expression.value_type(), ValueType::Quantity(actual) if actual == unit) {
            return Ok(None);
        }
        if is_field(expression, plan, "elapsed") {
            return comparison_bound(system, false, point).map(Some);
        }
        if is_field(expression, step, "delay") {
            return comparison_bound(system, true, point).map(Some);
        }
        match expression.kind() {
            NodeKind::QuantityScale { quantity, factor }
            | NodeKind::QuantityScaleDiv { quantity, factor } => {
                let Some(factor) = original_factor(expression.at(*factor), system)? else {
                    return Ok(None);
                };
                if factor.is_zero() {
                    return Ok(None);
                }
                point = Cow::Owned(if matches!(expression.kind(), NodeKind::QuantityScale { .. }) {
                    policy_number(system, |mut fund| point.div_with_funding(&factor, &mut fund))?
                        .ok_or(PolicyStateError::Invalid)?
                } else {
                    policy_number(system, |mut fund| point.mul_with_funding(&factor, &mut fund))?
                });
                expression = expression.at(*quantity);
            }
            NodeKind::Quantity(op @ (ArithmeticOperator::Add | ArithmeticOperator::Subtract), left, right) => {
                let (left, right) = (expression.at(*left), expression.at(*right));
                if let Some(constant) = quantity_literal(right).filter(|q| q.unit() == unit) {
                    point = Cow::Owned(if *op == ArithmeticOperator::Add {
                        policy_number(system, |mut fund| point.sub_with_funding(constant.magnitude(), &mut fund))?
                    } else {
                        policy_number(system, |mut fund| point.add_with_funding(constant.magnitude(), &mut fund))?
                    });
                    expression = left;
                } else if let Some(constant) = quantity_literal(left).filter(|q| q.unit() == unit) {
                    point = Cow::Owned(if *op == ArithmeticOperator::Add {
                        policy_number(system, |mut fund| point.sub_with_funding(constant.magnitude(), &mut fund))?
                    } else {
                        policy_number(system, |mut fund| constant.magnitude().sub_with_funding(&point, &mut fund))?
                    });
                    expression = right;
                } else {
                    return Ok(None);
                }
            }
            _ => return Ok(None),
        }
    }
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn comparison_bound(
    system: &crate::simulation::model::ModelSystem<'_>,
    delay: bool,
    point: std::borrow::Cow<'_, filament_exact::Rational>,
) -> Result<(bool, filament_exact::Rational), crate::automaton::PolicyStateError> {
    let point = match point {
        std::borrow::Cow::Owned(point) => point,
        std::borrow::Cow::Borrowed(point) => {
            crate::automaton::copy_policy_delay(system, point, &mut system.evaluation_meter())?
        }
    };
    Ok((delay, point))
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn quantity_literal<'a, N: PlanNode<'a>>(node: N) -> Option<&'a filament_exact::Quantity> {
    if let NodeKind::Literal(literal) = node.kind() {
        if let Value::Quantity(quantity) = N::literal(literal) {
            return Some(quantity);
        }
    }
    None
}

#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn original_factor<'a, N: PlanNode<'a>>(
    mut node: N,
    system: &crate::simulation::model::ModelSystem<'_>,
) -> Result<Option<filament_exact::Rational>, crate::automaton::PolicyStateError> {
    use crate::automaton::{copy_policy_delay, copy_policy_integer, policy_number};

    let mut negate = false;
    loop {
        match node.kind() {
            NodeKind::Coerce(child, _) => node = node.at(*child),
            NodeKind::Negate(child)
            | NodeKind::RationalNegate(child, _)
            | NodeKind::DecimalNegate(child, _) => {
                negate = !negate;
                node = node.at(*child);
            }
            NodeKind::Literal(literal) => {
                let value = N::literal(literal);
                let factor = match value {
                    Value::Integer(integer) => Some(copy_policy_integer(system, integer)?),
                    Value::Rational(rational) => Some(copy_policy_delay(
                        system, rational, &mut system.evaluation_meter(),
                    )?),
                    Value::Decimal(decimal) => Some(policy_number(system, |mut fund| {
                        decimal.normalized().to_rational_with_funding(&mut fund)
                    })?),
                    _ => None,
                };
                return factor.map(|factor| if negate {
                    policy_number(system, |mut fund| factor.neg_with_funding(&mut fund))
                } else {
                    Ok(factor)
                }).transpose();
            }
            _ => return Ok(None),
        }
    }
}

/// Original time comparisons whose truth is uniform within a cell.
/// `false` selects total elapsed time and `true` selects step delays.
/// An original read outside those comparisons has no proof from these bounds.
///
/// # Errors
/// The original evaluation session refused retaining or scanning the bounds.
#[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn plan_time_boundaries<'a, N: PlanNode<'a>>(
    root: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &crate::simulation::model::ModelSystem<'_>,
) -> Result<Option<Vec<(bool, filament_exact::Rational)>>, crate::automaton::PolicyStateError> {
    use crate::automaton::grow_policy_storage;
    use filament_exact::{Charge, ChargePoint};

    let mut output = Vec::new();
    let mut pending = Vec::new();
    grow_policy_storage(&mut pending, 1, &mut system.evaluation_meter())?;
    pending.push(root);
    while let Some(node) = pending.pop() {
        system.evaluation_meter()
            .charge(Charge::new(ChargePoint::ModelCandidate).work(filament_exact::Integer::one()))
            .map_err(crate::automaton::PolicyStateError::Accounting)?;
        let operands = match node.kind() {
            NodeKind::Order(_, _, left, right) | NodeKind::Equality(_, _, left, right) => {
                Some((node.at(*left), node.at(*right)))
            }
            _ => None,
        };
        if let Some((left, right)) = operands {
            let bound = match affine_comparison_boundary(left, right, plan, step, system)? {
                None => affine_comparison_boundary(right, left, plan, step, system)?,
                some => some,
            };
            if let Some(bound) = bound {
                grow_policy_storage(&mut output, 1, &mut system.evaluation_meter())?;
                output.push(bound);
                continue;
            }
        }
        if is_field(node, plan, "elapsed") || is_field(node, step, "delay") {
            return Ok(None);
        }
        let children = node.children();
        grow_policy_storage(&mut pending, children.len(), &mut system.evaluation_meter())?;
        pending.extend(children.rev());
    }
    Ok(Some(output))
}

/// Whether the original objective is a sum of independent step costs.
#[implements("FSpec-FR-802-AC-7")]
pub fn is_step_sum<'a, N: PlanNode<'a>>(root: N, plan: &NodeKey) -> bool {
    let root = step_sum_node(root);
    if !matches!(
        root.value_type(),
        ValueType::Integer | ValueType::Int(_) | ValueType::Rational(_) | ValueType::Decimal(_)
    ) {
        return false;
    }
    if matches!(root.kind(), NodeKind::Field { field, .. }
        if field.name() == "length" && &field.declaration() == plan)
    {
        return true;
    }
    let NodeKind::Query {
        visit: Visit::Sum,
        source,
        body: term,
        ..
    } = root.kind()
    else {
        return false;
    };
    if !matches!(root.at(*source).kind(), NodeKind::Field { field, .. }
        if field.name() == "steps" && &field.declaration() == plan)
    {
        return false;
    }
    let mut pending = vec![root.at(*term)];
    while let Some(node) = pending.pop() {
        let reads_plan = match node.kind() {
            NodeKind::Local(_) => node.value_type() == &ValueType::Composite(plan.clone()),
            NodeKind::Field { field, .. } => &field.declaration() == plan,
            _ => false,
        };
        if reads_plan {
            return false;
        }
        pending.extend(node.children());
    }
    true
}

/// Borrow the independent sum before an admitted constant offset.
#[implements("FSpec-FR-802-AC-7")]
pub fn step_sum_node<'a, N: PlanNode<'a>>(root: N) -> N {
    let (left, right) = match root.kind() {
        NodeKind::Arithmetic(Arithmetic::Add, left, right)
        | NodeKind::Rational {
            operator: filament_exact::ArithmeticOperator::Add,
            left,
            right,
            ..
        }
        | NodeKind::Decimal {
            operator: filament_exact::ArithmeticOperator::Add,
            left,
            right,
            ..
        } => (root.at(*left), root.at(*right)),
        _ => return root,
    };
    if matches!(
        left.kind(),
        NodeKind::Query {
            visit: Visit::Sum,
            ..
        }
    ) && constant_offset(right)
    {
        left
    } else {
        root
    }
}

#[implements("FSpec-FR-802-AC-7")]
fn constant_offset<'a, N: PlanNode<'a>>(mut node: N) -> bool {
    loop {
        match node.kind() {
            NodeKind::Literal(literal) => {
                return matches!(
                    N::literal(literal),
                    Value::Integer(_) | Value::Rational(_) | Value::Decimal(_)
                );
            }
            NodeKind::Negate(inner)
            | NodeKind::RationalNegate(inner, _)
            | NodeKind::DecimalNegate(inner, _)
            | NodeKind::Coerce(inner, _) => node = node.at(*inner),
            _ => return false,
        }
    }
}
