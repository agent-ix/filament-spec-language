// SPDX-License-Identifier: AGPL-3.0-or-later
//! Extract total top-level alternatives for a finite action frame.
//! Predicate compilation and evaluation still belong to the checked evaluator.

use filament_checked::node::{Connective, NodeKind};
use filament_exact::{
    Bounds, IntegerInterval, OrderingOperator, PhysicalStop, Stop, Value, ValueType,
};
use filament_semantic_value::declaration::{EqualityOperator, FieldRef};

use super::evaluate::node_source::NodeSource;
use super::evaluate::reader_source::ReaderNode;
use crate::simulation::ExpansionFailure;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FrameScalar {
    Boolean(bool),
    Integer(i128),
    Enumeration(u32),
    Binary64(u64),
}

#[derive(Clone)]
pub(crate) enum FrameOperand {
    Literal(FrameScalar),
    Argument(usize),
    Parent(FieldRef),
    Post(FieldRef),
}

#[derive(Clone)]
pub(crate) struct FrameTest {
    pub(crate) left: FrameOperand,
    pub(crate) right: FrameOperand,
    pub(crate) comparison: FrameComparison,
}

#[derive(Clone, Copy)]
pub(crate) enum FrameComparison {
    Equal(bool),
    IntegerOrder(OrderingOperator, bool),
}

impl FrameComparison {
    pub(crate) fn accepts(self, left: FrameScalar, right: FrameScalar) -> Option<bool> {
        match (self, left, right) {
            (Self::Equal(equal), left, right) => Some((left == right) == equal),
            (
                Self::IntegerOrder(operator, expected),
                FrameScalar::Integer(left),
                FrameScalar::Integer(right),
            ) => Some(operator.holds(left.cmp(&right)) == expected),
            _ => None,
        }
    }
}

type Arms = Vec<Vec<FrameTest>>;
pub(crate) struct TotalFrameAlternatives(pub(crate) Arms);

// Keep reusable preparation proportional to the supported guarded shape.
// Larger boolean products are evaluated by the original checked clause.
const ARM_LIMIT: usize = 256;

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

    pub(crate) fn and(self, other: Self, bounds: &Bounds) -> Result<Option<Self>, Stop> {
        conjunction(&self.0, &other.0, bounds).map(|arms| arms.map(Self))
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
    boolean_arms(root, false, 0, bounds).map(|arms| arms.map(TotalFrameAlternatives))
}

fn boolean_arms<'a, N: NodeSource<'a>>(
    node: N,
    inverted: bool,
    depth: u8,
    bounds: &Bounds,
) -> Result<Option<Arms>, Stop> {
    bounds.poll()?;
    if depth >= 64 {
        return Ok(None);
    }
    match node.kind() {
        NodeKind::Not(child) => boolean_arms(node.at(*child), !inverted, depth + 1, bounds),
        NodeKind::Connective(connective, _, left, right) => {
            let (negate_left, conjunction) = match connective {
                Connective::And => (false, !inverted),
                Connective::Or => (false, inverted),
                Connective::Implies => (true, inverted),
            };
            let left_inverted = inverted ^ negate_left;
            let Some(mut left) = boolean_arms(node.at(*left), left_inverted, depth + 1, bounds)?
            else {
                return Ok(None);
            };
            let Some(right) = boolean_arms(node.at(*right), inverted, depth + 1, bounds)? else {
                return Ok(None);
            };
            if conjunction {
                return self::conjunction(&left, &right, bounds);
            }
            if left.len().saturating_add(right.len()) > ARM_LIMIT {
                return Ok(None);
            }
            for arm in right {
                push(&mut left, arm)?;
            }
            Ok(Some(left))
        }
        NodeKind::Equality(operator, _, left, right) => {
            let left = node.at(*left);
            let right = node.at(*right);
            if matches!(left.value_type(), ValueType::Enum(_))
                || matches!(right.value_type(), ValueType::Enum(_))
            {
                if left.value_type() != right.value_type() {
                    return Ok(None);
                }
            }
            let (Some(left), Some(right)) = (operand(left, false), operand(right, false)) else {
                return Ok(None);
            };
            let equal = match operator {
                EqualityOperator::Equal => !inverted,
                EqualityOperator::NotEqual => inverted,
            };
            one_test(FrameTest {
                left,
                right,
                comparison: FrameComparison::Equal(equal),
            })
        }
        NodeKind::Order(operator, _, left, right) => {
            let left = node.at(*left);
            let right = node.at(*right);
            if !matches!(left.value_type(), ValueType::Int(_) | ValueType::Integer)
                || !matches!(right.value_type(), ValueType::Int(_) | ValueType::Integer)
            {
                return Ok(None);
            }
            let (Some(left), Some(right)) = (operand(left, false), operand(right, false)) else {
                return Ok(None);
            };
            one_test(FrameTest {
                left,
                right,
                comparison: FrameComparison::IntegerOrder(*operator, !inverted),
            })
        }
        NodeKind::IeeeBitIdentical(left, right) => {
            let (Some(left), Some(right)) = (
                operand(node.at(*left), true),
                operand(node.at(*right), true),
            ) else {
                return Ok(None);
            };
            one_test(FrameTest {
                left,
                right,
                comparison: FrameComparison::Equal(!inverted),
            })
        }
        _ if matches!(node.value_type(), ValueType::Boolean) => {
            let Some(left) = operand(node, false) else {
                return Ok(None);
            };
            one_test(FrameTest {
                left,
                right: FrameOperand::Literal(FrameScalar::Boolean(!inverted)),
                comparison: FrameComparison::Equal(true),
            })
        }
        _ => Ok(None),
    }
}

fn one_test(test: FrameTest) -> Result<Option<Arms>, Stop> {
    let mut arm = Vec::new();
    push(&mut arm, test)?;
    let mut arms = Vec::new();
    push(&mut arms, arm)?;
    Ok(Some(arms))
}

fn conjunction(left: &Arms, right: &Arms, bounds: &Bounds) -> Result<Option<Arms>, Stop> {
    if left.len().saturating_mul(right.len()) > ARM_LIMIT {
        return Ok(None);
    }
    let mut joined = Vec::new();
    for left in left {
        for right in right {
            bounds.poll()?;
            let mut arm = Vec::new();
            for test in left.iter().chain(right) {
                push(&mut arm, test.clone())?;
            }
            push(&mut joined, arm)?;
        }
    }
    Ok(Some(joined))
}

fn operand<'a, N: NodeSource<'a>>(mut node: N, bit_identity: bool) -> Option<FrameOperand> {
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
    let admissible = match node.value_type() {
        ValueType::Float(float) => {
            bit_identity && float.width() == filament_exact::IeeeWidth::Binary64
        }
        ValueType::Boolean | ValueType::Int(_) | ValueType::Integer | ValueType::Enum(_) => {
            !bit_identity
        }
        _ => false,
    };
    if !admissible {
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
            Value::Enum(value) => Some(Self::Enumeration(value.rank())),
            Value::Float(value) if value.width() == filament_exact::IeeeWidth::Binary64 => {
                Some(Self::Binary64(value.bits()))
            }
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
