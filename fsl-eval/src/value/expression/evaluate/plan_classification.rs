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

/// Direct original time comparisons whose truth is uniform within a cell.
/// `false` selects total elapsed time and `true` selects step delays.
/// An original read outside those comparisons has no proof from these bounds.
///
/// # Errors
/// The original evaluation session refused retaining or scanning the bounds.
pub fn plan_time_boundaries<'a, N: PlanNode<'a>>(
    root: N,
    plan: &NodeKey,
    step: &NodeKey,
    system: &crate::simulation::model::ModelSystem<'_>,
) -> Result<Option<Vec<(bool, filament_exact::Rational)>>, crate::automaton::PolicyStateError> {
    use crate::automaton::{copy_policy_delay, grow_policy_storage};
    use filament_exact::{Charge, ChargePoint};

    let time_field = |node| {
        if is_field(node, plan, "elapsed") {
            Some(false)
        } else if is_field(node, step, "delay") {
            Some(true)
        } else {
            None
        }
    };
    let mut output = Vec::new();
    let mut pending = Vec::new();
    let mut meter = system.evaluation_meter();
    grow_policy_storage(&mut pending, 1, &mut meter)?;
    pending.push(root);
    while let Some(node) = pending.pop() {
        meter
            .charge(Charge::new(ChargePoint::ModelCandidate).work(filament_exact::Integer::one()))
            .map_err(crate::automaton::PolicyStateError::Accounting)?;
        let operands = match node.kind() {
            NodeKind::Order(_, _, left, right) | NodeKind::Equality(_, _, left, right) => {
                Some((node.at(*left), node.at(*right)))
            }
            _ => None,
        };
        if let Some((left, right)) = operands {
            let candidate = match (time_field(left), time_field(right)) {
                (Some(field), None) => Some((field, left, right)),
                (None, Some(field)) => Some((field, right, left)),
                _ => None,
            };
            if let Some((field, time, literal)) = candidate {
                let NodeKind::Literal(value) = literal.kind() else {
                    return Ok(None);
                };
                let Value::Quantity(quantity) = N::literal(value) else {
                    return Ok(None);
                };
                if !matches!(time.value_type(), ValueType::Quantity(unit) if unit == quantity.unit()) {
                    return Ok(None);
                }
                let bound = copy_policy_delay(system, quantity.magnitude(), &mut meter)?;
                grow_policy_storage(&mut output, 1, &mut meter)?;
                output.push((field, bound));
                let children = time.children();
                grow_policy_storage(&mut pending, children.len(), &mut meter)?;
                pending.extend(children.rev());
                continue;
            }
        }
        if time_field(node).is_some() {
            return Ok(None);
        }
        let children = node.children();
        grow_policy_storage(&mut pending, children.len(), &mut meter)?;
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
