// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare total integer tests over checked C1 field IDs. A conjunction may
//! bind a post-state field only when its equality is unconditional.

use super::super::native_expansion::read_packed_bits;
use super::super::native_ir::{
    NativeClause, NativeExpression as Expr, NativeLiteral, NativeObservation, NativeValueDomain,
};
use super::super::{walk::stop, ExpansionFailure, BROKEN};
use super::bind::Plan;
use fsl_eval_kernel::row_view::{FieldId, RowRef};

#[derive(Clone, Copy)]
pub(super) enum Phase {
    Guard,
    Relation,
    Invariant,
}

#[derive(Clone, Copy)]
enum Operand {
    Field(u32, bool),
    Integer(u64),
}

fn interval(domain: &NativeValueDomain) -> Option<(u64, u64)> {
    let NativeValueDomain::Integer { lower, upper, .. } = domain else {
        return None;
    };
    Some((lower.parse().ok()?, upper.parse().ok()?))
}

fn operand(clause: &NativeClause, mut index: usize, phase: Phase) -> Option<Operand> {
    let mut before = false;
    for _ in 0..clause.nodes.len() {
        let node = clause.nodes.get(index)?;
        match node.expression {
            Expr::IntegerIdentity(child) => index = child,
            Expr::Coerce { value, .. } => {
                let (lo, hi) = interval(&clause.nodes.get(value)?.domain)?;
                let (a, b) = interval(&node.domain)?;
                if lo < a || hi > b {
                    return None;
                }
                index = value;
            }
            Expr::Pre(child) if matches!(phase, Phase::Relation) => {
                before = true;
                index = child;
            }
            Expr::Literal(NativeLiteral::Integer(rank)) => {
                let (lo, hi) = interval(&node.domain)?;
                let value = lo.checked_add(rank)?;
                return (value <= hi).then_some(Operand::Integer(value));
            }
            Expr::Field {
                object,
                field,
                observation,
            } => {
                if let Some(object) = object {
                    let Expr::Local(slot) = clause.nodes.get(object)?.expression else {
                        return None;
                    };
                    clause
                        .parameters
                        .iter()
                        .find(|p| p.slot == slot && p.name.as_deref() == Some("self"))?;
                }
                let post = match (phase, observation) {
                    (Phase::Invariant, NativeObservation::Current)
                    | (Phase::Guard | Phase::Relation, NativeObservation::Pre) => false,
                    (Phase::Relation, NativeObservation::Post) => !before,
                    _ => return None,
                };
                return Some(Operand::Field(field, post));
            }
            _ => return None,
        }
    }
    None
}

#[derive(Clone, Copy)]
enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

enum Test {
    Constant(bool),
    Field {
        id: FieldId,
        comparison: Comparison,
        literal: u64,
    },
}

impl Test {
    fn evaluate(&self, layout: &Plan, parent: RowRef<'_>) -> Result<bool, ExpansionFailure> {
        match *self {
            Test::Constant(value) => Ok(value),
            Test::Field {
                id,
                comparison,
                literal,
            } => {
                let &(start, width, max) = layout
                    .fields
                    .get(id.ordinal() as usize)
                    .ok_or_else(|| stop(BROKEN))?;
                let value = read_packed_bits(parent.bytes(), start, usize::from(width))
                    .filter(|value| *value <= u128::from(max))
                    .ok_or_else(|| stop(BROKEN))?;
                let literal = u128::from(literal);
                Ok(match comparison {
                    Comparison::Eq => value == literal,
                    Comparison::Ne => value != literal,
                    Comparison::Lt => value < literal,
                    Comparison::Le => value <= literal,
                    Comparison::Gt => value > literal,
                    Comparison::Ge => value >= literal,
                })
            }
        }
    }
}

/// AND of ordered alternatives. All operands are total and owner-resolved.
/// No DNF expansion, recursion, or evaluation-time allocation.
#[derive(Default)]
pub(super) struct Conditions {
    terms: Vec<Test>,
    ends: Vec<usize>,
}

impl Conditions {
    pub(super) fn holds(&self, layout: &Plan, row: RowRef<'_>) -> Result<bool, ExpansionFailure> {
        let mut start = 0;
        for &end in &self.ends {
            let mut matched = false;
            for test in &self.terms[start..end] {
                if test.evaluate(layout, row)? {
                    matched = true;
                    break;
                }
            }
            if !matched {
                return Ok(false);
            }
            start = end;
        }
        Ok(true)
    }

    pub(super) fn bind(
        &mut self,
        clause: &NativeClause,
        phase: Phase,
        field: impl Fn(u32) -> Option<FieldId>,
        mut assign: impl FnMut(u32, u64) -> Option<()>,
    ) -> Option<()> {
        let mut pending = vec![clause.root];
        let mut alternatives = Vec::new();
        let mut remaining = clause.nodes.len();
        while let Some(root) = pending.pop() {
            if let Expr::And(left, right) = clause.nodes.get(root)?.expression {
                remaining = remaining.checked_sub(1)?;
                pending.extend([right, left]);
                continue;
            }
            let start = self.terms.len();
            alternatives.push(root);
            while let Some(index) = alternatives.pop() {
                remaining = remaining.checked_sub(1)?;
                let (a, b, comparison) = match clause.nodes.get(index)?.expression {
                    Expr::Or(a, b) => {
                        alternatives.extend([b, a]);
                        continue;
                    }
                    Expr::Literal(NativeLiteral::Boolean(value)) => {
                        self.terms.push(Test::Constant(value));
                        continue;
                    }
                    Expr::Equal(a, b) => (a, b, Comparison::Eq),
                    Expr::NotEqual(a, b) => (a, b, Comparison::Ne),
                    Expr::Less(a, b) => (a, b, Comparison::Lt),
                    Expr::LessEqual(a, b) => (a, b, Comparison::Le),
                    Expr::Greater(a, b) => (a, b, Comparison::Gt),
                    Expr::GreaterEqual(a, b) => (a, b, Comparison::Ge),
                    _ => return None,
                };
                let (Operand::Field(slot, post), Operand::Integer(literal)) =
                    (operand(clause, a, phase)?, operand(clause, b, phase)?)
                else {
                    return None;
                };
                let id = field(slot)?;
                if post {
                    if index != root || !matches!(comparison, Comparison::Eq) {
                        return None;
                    }
                    assign(slot, literal)?;
                } else {
                    self.terms.push(Test::Field {
                        id,
                        comparison,
                        literal,
                    });
                }
            }
            if self.terms.len() != start {
                self.ends.push(self.terms.len());
            }
        }
        Some(())
    }
}
