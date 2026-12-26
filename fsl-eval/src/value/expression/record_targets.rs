// SPDX-License-Identifier: AGPL-3.0-or-later
//! Required scalar fields a protocol constraint can narrow before construction.

use filament_checked::node::{Connective, NodeKind};
use filament_exact::{FieldValue, Integer, OrderingOperator, Stop, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, EqualityOperator, TypeEnvironment};
use fsl_package_read::{BarePackage, ProtocolSlotDescriptor};
use ix_trace_rs::implements;

use super::evaluate::node_source::NodeSource;
use super::evaluate::reader_source::ReaderNode;
use crate::context::EvalContext;

pub(crate) enum RecordTarget {
    Equal(String, Value),
    Upper(String, Integer),
}

/// Read a package control with its admitted expression and binder identities.
#[implements("FR-206-AC-14")]
pub(crate) fn package_targets(
    package: &BarePackage<'_>,
    slot: &crate::value::ProtocolSlot,
    binder: &filament_exact::NodeKey,
    keys: &[Option<filament_exact::NodeKey>],
    frame: &[Option<Value>],
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<Vec<RecordTarget>, Stop> {
    let descriptor =
        ProtocolSlotDescriptor::new(slot.node.clone(), slot.member.clone(), slot.index);
    let bounds = super::bare::slot_read_bounds(ctx.bounds());
    let selected = match package.select_protocol_slot(&descriptor, &bounds, ctx.builder()) {
        Ok(selected) => selected,
        Err(failure) => return selection_failure(&failure),
    };
    let projection = match package.project_protocol_slot(&selected, &bounds, ctx.builder()) {
        Ok(projection) => projection,
        Err(failure) => return selection_failure(&failure),
    };
    let Some(binder) = projection.local_slot(binder) else {
        return Ok(Vec::new());
    };
    targets(
        ReaderNode::root(&projection),
        binder,
        |local| {
            let source = selected
                .sources()
                .iter()
                .find(|source| source.index() == local)?;
            let position = keys
                .iter()
                .position(|key| key.as_ref() == Some(source.binder()))?;
            frame.get(position)?.as_ref()
        },
        types,
        ctx,
    )
}

fn selection_failure(
    failure: &fsl_package_read::BareSelectionFailure,
) -> Result<Vec<RecordTarget>, Stop> {
    // Leave semantic selection errors to the normal constraint evaluation.
    super::bare::selection_stop(failure).map_or_else(|| Ok(Vec::new()), Err)
}

/// Read only the leading conjuncts whose false values cannot hide a finding.
/// Both routes work over their own checked nodes and find locals by the frame
/// authority of that route.
#[implements("FR-206-AC-14", "FR-206-AC-15")]
pub(crate) fn targets<'a, 'v, N: NodeSource<'a>>(
    root: N,
    binder: usize,
    local: impl Fn(usize) -> Option<&'v Value>,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<Vec<RecordTarget>, Stop> {
    let mut targets = Vec::new();
    let mut pending = vec![root];
    while let Some(node) = pending.pop() {
        ctx.bounds().poll()?;
        let target = match node.kind() {
            NodeKind::Connective(Connective::And, _, left, right) => {
                pending.push(node.at(*right));
                pending.push(node.at(*left));
                continue;
            }
            NodeKind::Literal(value) if matches!(N::literal(value), Value::Boolean(_)) => continue,
            NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                let (left, right) = (node.at(*left), node.at(*right));
                let operands = binder_field(left, binder)
                    .map(|field| (field, right))
                    .or_else(|| binder_field(right, binder).map(|field| (field, left)));
                match operands {
                    Some(((field, ty), rhs)) => scalar(rhs, &local, types, ctx)?
                        .filter(|value| same_scalar(ty, value))
                        .map(|value| RecordTarget::Equal(field.to_owned(), value)),
                    None => None,
                }
            }
            NodeKind::Order(OrderingOperator::LessOrEqual, _, left, right) => {
                let Some((field, ValueType::Int(_))) = binder_field(node.at(*left), binder) else {
                    break;
                };
                match scalar(node.at(*right), &local, types, ctx)? {
                    Some(Value::Integer(value)) => {
                        Some(RecordTarget::Upper(field.to_owned(), value))
                    }
                    _ => None,
                }
            }
            NodeKind::Not(inner) => boolean_target(node.at(*inner), binder, false),
            _ => boolean_target(node, binder, true),
        };
        let Some(target) = target else { break };
        targets.push(target);
    }
    Ok(targets)
}

fn boolean_target<'a>(
    node: impl NodeSource<'a>,
    binder: usize,
    value: bool,
) -> Option<RecordTarget> {
    let (name, ValueType::Boolean) = binder_field(node, binder)? else {
        return None;
    };
    Some(RecordTarget::Equal(name.to_owned(), Value::Boolean(value)))
}

fn binder_field<'a, N: NodeSource<'a>>(
    mut node: N,
    binder: usize,
) -> Option<(&'a str, &'a ValueType)> {
    while let NodeKind::Coerce(child, target) = node.kind() {
        let inner = node.at(*child);
        let ValueType::Int(source) = inner.value_type() else {
            return None;
        };
        if target.lower() > source.lower() || source.upper() > target.upper() {
            return None;
        }
        node = inner;
    }
    match node.kind() {
        NodeKind::Field {
            operand,
            field,
            optional: false,
        } if matches!(node.at(*operand).kind(), NodeKind::Local(slot) if *slot == binder) => {
            Some((field.name(), node.value_type()))
        }
        _ => None,
    }
}

fn same_scalar(ty: &ValueType, value: &Value) -> bool {
    matches!(
        (ty, value),
        (ValueType::Boolean, Value::Boolean(_))
            | (ValueType::Int(_), Value::Integer(_))
            | (ValueType::Enum(_), Value::Enum(_))
    )
}

fn scalar<'a, 'v, N: NodeSource<'a>>(
    mut node: N,
    local: &impl Fn(usize) -> Option<&'v Value>,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    // A conversion can refuse. Keep every conversion's domain when looking
    // through one for a binder-independent operand.
    let mut intervals = Vec::new();
    while let NodeKind::Coerce(child, interval) = node.kind() {
        ctx.bounds().poll()?;
        intervals.push(interval);
        node = node.at(*child);
    }
    let value = match node.kind() {
        NodeKind::Literal(value) => Some(N::literal(value)),
        NodeKind::Local(slot) => local(*slot),
        NodeKind::Field {
            operand,
            field,
            optional: false,
        } => {
            let operand = node.at(*operand);
            let NodeKind::Local(slot) = operand.kind() else {
                return Ok(None);
            };
            let Some(Value::Composite(value)) = local(*slot) else {
                return Ok(None);
            };
            let declaration = field.declaration();
            if value.declaration() != &declaration {
                return Ok(None);
            }
            let Some(record) = types.composite(&declaration, ctx.bounds(), ctx.builder())? else {
                return Ok(None);
            };
            let CompositeShape::Record(fields) = record.shape() else {
                return Ok(None);
            };
            let Some(index) = fields
                .iter()
                .position(|candidate| candidate.name() == field.name())
            else {
                return Ok(None);
            };
            match value.slots().get(index) {
                Some(FieldValue::Present(value)) => Some(value),
                _ => None,
            }
        }
        _ => None,
    };
    let Some(value @ (Value::Boolean(_) | Value::Integer(_) | Value::Enum(_))) = value else {
        return Ok(None);
    };
    for interval in intervals {
        let Value::Integer(value) = value else {
            return Ok(None);
        };
        if value < interval.lower() || value > interval.upper() {
            return Ok(None);
        }
    }
    value.checked_copy(ctx.bounds(), ctx.builder()).map(Some)
}
