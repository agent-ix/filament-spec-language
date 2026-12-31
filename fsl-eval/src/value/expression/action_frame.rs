// SPDX-License-Identifier: AGPL-3.0-or-later
//! Extract total top-level alternatives for a finite action frame.
//! Predicate compilation and evaluation still belong to the checked evaluator.

use filament_checked::node::{Connective, NodeKind};
use filament_exact::{Bounds, IntegerInterval, PhysicalStop, Stop, Value, ValueType};
use filament_semantic_value::declaration::{EqualityOperator, FieldRef};

use super::evaluate::node_source::NodeSource;
use super::evaluate::reader_source::ReaderNode;
use crate::simulation::ExpansionFailure;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FrameScalar {
    Boolean(bool),
    Integer(i128),
}

pub(crate) enum FrameOperand {
    Literal(FrameScalar),
    Argument(usize),
    Parent(FieldRef),
    Post(FieldRef),
}

pub(crate) struct TotalFrameAlternatives(pub(crate) Vec<Vec<(FrameOperand, FrameOperand)>>);

impl TotalFrameAlternatives {
    pub(crate) fn checked(
        clause: &filament_checked::model::state_clause::CheckedStateClause,
        bounds: &Bounds,
    ) -> Result<Option<Self>, Stop> {
        alternatives(clause.body().root(), bounds)
    }

    pub(crate) fn package(
        clause: &fsl_package_read::BareStateClause,
        bounds: &Bounds,
    ) -> Result<Option<Self>, Stop> {
        alternatives(ReaderNode::root(clause.projection()), bounds)
    }
}

pub(crate) fn checked_literals_live(
    graph: &filament_checked::CheckedGraph,
    clause: &filament_checked::model::state_clause::CheckedStateClause,
    bounds: &Bounds,
    live: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Result<bool, ExpansionFailure>,
) -> Result<bool, ExpansionFailure> {
    literals_live(clause.body().root(), Some(graph), bounds, live)
}

pub(crate) fn package_literals_live(
    clause: &fsl_package_read::BareStateClause,
    bounds: &Bounds,
    live: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Result<bool, ExpansionFailure>,
) -> Result<bool, ExpansionFailure> {
    literals_live(ReaderNode::root(clause.projection()), None, bounds, live)
}

fn literals_live<'a, N: NodeSource<'a>>(
    root: N,
    graph: Option<&'a filament_checked::CheckedGraph>,
    bounds: &Bounds,
    mut live: impl FnMut(&filament_exact::EffectiveId, &[u8]) -> Result<bool, ExpansionFailure>,
) -> Result<bool, ExpansionFailure> {
    let mut pending = Vec::new();
    let mut calls = Vec::new();
    push(&mut pending, root).map_err(ExpansionFailure::from_stop)?;
    while let Some(node) = pending.pop() {
        bounds.poll().map_err(ExpansionFailure::from_stop)?;
        match node.kind() {
            NodeKind::ReferenceLiteral {
                object_type,
                identity,
            } => {
                if !live(object_type, identity)? {
                    return Ok(false);
                }
            }
            NodeKind::Literal(literal) => {
                if let Value::Reference(reference) = N::literal(literal) {
                    if !live(
                        reference.object_type(),
                        reference.object().as_str().as_bytes(),
                    )? {
                        return Ok(false);
                    }
                }
            }
            NodeKind::Call { function, .. } if !calls.contains(function) => {
                push(&mut calls, *function).map_err(ExpansionFailure::from_stop)?;
                if let Some(callee) = node.callee(graph, *function) {
                    push(&mut pending, callee.body).map_err(ExpansionFailure::from_stop)?;
                }
            }
            _ => {}
        }
        node.try_for_each_child(&mut |child| push(&mut pending, child))
            .map_err(ExpansionFailure::from_stop)?;
    }
    Ok(true)
}

fn alternatives<'a, N: NodeSource<'a>>(
    root: N,
    bounds: &Bounds,
) -> Result<Option<TotalFrameAlternatives>, Stop> {
    if !matches!(root.kind(), NodeKind::Connective(Connective::Or, ..)) {
        return Ok(None);
    }
    let mut branches = Vec::new();
    let mut alternatives = Vec::new();
    push(&mut branches, root)?;
    while let Some(branch) = branches.pop() {
        bounds.poll()?;
        if let NodeKind::Connective(Connective::Or, _, left, right) = branch.kind() {
            push(&mut branches, branch.at(*right))?;
            push(&mut branches, branch.at(*left))?;
            continue;
        }
        let mut pending = Vec::new();
        let mut equations = Vec::new();
        let mut writes = false;
        push(&mut pending, branch)?;
        while let Some(node) = pending.pop() {
            bounds.poll()?;
            match node.kind() {
                NodeKind::Connective(Connective::And, _, left, right) => {
                    push(&mut pending, node.at(*right))?;
                    push(&mut pending, node.at(*left))?;
                }
                NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                    let (Some(left), Some(right)) =
                        (operand(node.at(*left)), operand(node.at(*right)))
                    else {
                        return Ok(None);
                    };
                    match (&left, &right) {
                        (FrameOperand::Post(_), FrameOperand::Post(_)) => return Ok(None),
                        (FrameOperand::Post(_), _) | (_, FrameOperand::Post(_)) => writes = true,
                        _ => {}
                    }
                    push(&mut equations, (left, right))?;
                }
                _ => return Ok(None),
            }
        }
        // A wholly predecessor-only arm is already handled by the ordinary
        // guarded narrowing path, which defines a different frame rank range.
        if !writes {
            return Ok(None);
        }
        push(&mut alternatives, equations)?;
    }
    Ok(Some(TotalFrameAlternatives(alternatives)))
}

fn operand<'a, N: NodeSource<'a>>(mut node: N) -> Option<FrameOperand> {
    // The checker retains Integer literals and inserts a range obligation
    // when a bounded field supplies their comparison type. Strip that node
    // only when the complete source range (or the literal) fits.
    while let NodeKind::Coerce(child, target) = node.kind() {
        let source = node.at(*child);
        if !coercion_is_total(source, target) {
            return None;
        }
        node = source;
    }
    if !matches!(
        node.value_type(),
        ValueType::Boolean | ValueType::Int(_) | ValueType::Integer
    ) {
        return None;
    }
    match node.kind() {
        NodeKind::Literal(literal) => {
            FrameScalar::from_value(N::literal(literal)).map(FrameOperand::Literal)
        }
        NodeKind::Local(slot) => slot.checked_sub(1).map(FrameOperand::Argument),
        NodeKind::Pre(field) => field_ref(node.at(*field)).map(FrameOperand::Parent),
        _ => field_ref(node).map(FrameOperand::Post),
    }
}

fn coercion_is_total<'a, N: NodeSource<'a>>(source: N, target: &IntegerInterval) -> bool {
    if let NodeKind::Literal(literal) = source.kind() {
        if let Value::Integer(value) = N::literal(literal) {
            return target.lower() <= value && value <= target.upper();
        }
    }
    matches!(source.value_type(), ValueType::Int(range)
        if target.lower() <= range.lower() && range.upper() <= target.upper())
}

fn field_ref<'a, N: NodeSource<'a>>(node: N) -> Option<FieldRef> {
    let NodeKind::Attribute {
        reference,
        field,
        optional: false,
        ..
    } = node.kind()
    else {
        return None;
    };
    matches!(node.at(*reference).kind(), NodeKind::Local(0)).then(|| field.clone())
}

impl FrameScalar {
    pub(crate) fn from_value(value: &Value) -> Option<Self> {
        match value {
            Value::Boolean(value) => Some(Self::Boolean(*value)),
            Value::Integer(value) => value.to_i128().map(Self::Integer),
            _ => None,
        }
    }
}

fn push<T>(items: &mut Vec<T>, item: T) -> Result<(), Stop> {
    items.try_reserve(1).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: std::mem::size_of::<T>(),
        })
    })?;
    items.push(item);
    Ok(())
}
