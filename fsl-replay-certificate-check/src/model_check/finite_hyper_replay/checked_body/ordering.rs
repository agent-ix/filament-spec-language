// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned recognition of the checked IEEE ordering expansion.

use super::bare_cursor::Cursor;
use filament_checked::node::{Connective, NodeKind, Slot};
use filament_exact::{IeeeValue, IeeeWidth, Value};

#[derive(Clone, Copy)]
pub(super) enum Position {
    Ordering,
    Parts,
    Tail,
    NotPart,
    Part,
}

impl Position {
    pub(super) fn left(self) -> Option<Self> {
        match self {
            Self::Ordering => Some(Self::Parts),
            Self::Parts => Some(Self::Part),
            Self::Tail | Self::NotPart | Self::Part => None,
        }
    }

    pub(super) fn right<'a, C: Cursor<'a>>(self, operand: C) -> Position {
        match self {
            Self::Ordering => Self::Tail,
            Self::Tail if matches!(operand.kind(), NodeKind::Not(_)) => Self::NotPart,
            Self::Parts | Self::Tail | Self::NotPart | Self::Part => Self::Part,
        }
    }
}

/// Whether an applied node is evaluated standalone: an ordering part decides
/// without its own evaluation (FR-397 "Ordering parts").
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Application {
    Standalone,
    OrderingPart,
}

/// The one local or IEEE literal an ordering operand reads.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OperandRead {
    Local(Slot),
    Literal(IeeeValue),
}

fn operand_read<'a, C: Cursor<'a>>(node: C) -> Option<OperandRead> {
    match node.kind() {
        NodeKind::Local(slot) => Some(OperandRead::Local(*slot)),
        NodeKind::Literal(literal) => match &literal.0 {
            Value::Float(value) => Some(OperandRead::Literal(*value)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `node` is `numeric_equal(a, b)` whose operands read `a` and `b`.
fn numeric_equal_of<'a, C: Cursor<'a>>(
    node: C,
    a: &Option<OperandRead>,
    b: &Option<OperandRead>,
) -> bool {
    let NodeKind::IeeeNumericEquality(left, right) = node.kind() else {
        return false;
    };
    operand_read(node.at(*left)) == *a && operand_read(node.at(*right)) == *b
}

/// FR-397 "Ordering parts": whether `node` is an ordering composition,
/// `and(and(ne(x, x), ne(y, y)), and(total(x, y), not(ne(x, y))))` or its
/// `or(total(x, y), ne(x, y))` tail, with `x` and `y` each one local or
/// literal read. Read from node kinds, operator identities and operand reads
/// only, so the source and the package route decide alike.
pub(super) fn composition<'a, C: Cursor<'a>>(node: C) -> bool {
    let NodeKind::Connective(Connective::And, _, parts, tail) = node.kind() else {
        return false;
    };
    let (parts, tail) = (node.at(*parts), node.at(*tail));
    let NodeKind::Connective(Connective::And, _, left, right) = parts.kind() else {
        return false;
    };
    let (left, right) = (parts.at(*left), parts.at(*right));
    let (NodeKind::IeeeNumericEquality(x, _), NodeKind::IeeeNumericEquality(y, _)) =
        (left.kind(), right.kind())
    else {
        return false;
    };
    let x = operand_read(left.at(*x));
    let y = operand_read(right.at(*y));
    if x.is_none()
        || y.is_none()
        || !numeric_equal_of(left, &x, &x)
        || !numeric_equal_of(right, &y, &y)
    {
        return false;
    }
    let NodeKind::Connective(connective, _, total, equal) = tail.kind() else {
        return false;
    };
    let (total, equal) = (tail.at(*total), tail.at(*equal));
    let NodeKind::IeeeTotalOrder(_, a, b) = total.kind() else {
        return false;
    };
    if operand_read(total.at(*a)) != x || operand_read(total.at(*b)) != y {
        return false;
    }
    match connective {
        Connective::And => match equal.kind() {
            NodeKind::Not(inner) => numeric_equal_of(equal.at(*inner), &x, &y),
            _ => false,
        },
        Connective::Or => numeric_equal_of(equal, &x, &y),
        Connective::Implies => false,
    }
}

pub(super) fn numeric_equal(left: IeeeValue, right: IeeeValue) -> Option<bool> {
    if left.width() != right.width() {
        return None;
    }
    if left.is_nan() || right.is_nan() {
        return Some(false);
    }
    let magnitude = match left.width() {
        IeeeWidth::Binary32 => 0x7fff_ffff,
        IeeeWidth::Binary64 => 0x7fff_ffff_ffff_ffff,
    };
    Some(
        left.bits() == right.bits()
            || (left.bits() & magnitude == 0 && right.bits() & magnitude == 0),
    )
}
