// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct checked Boolean reads. Each branch points at an earlier read or
//! a final answer, so even deeply nested clauses need no runtime stack.

use super::*;
use crate::simulation::runtime_contract::RowLayoutErrorCode;
use fsl_eval_kernel::row_view::RowField;
use filament_checked::node::{CheckedLiteral, CheckedNode, Connective};
use filament_exact::Value;
use filament_semantic_value::declaration::EqualityOperator;

#[derive(Clone, Copy)]
enum Target {
    Return(bool),
    Read(usize),
}

#[derive(Clone, Copy)]
struct Branch {
    yes: Target,
    no: Target,
}

impl Branch {
    fn select(self, truth: bool) -> Target {
        if truth {
            self.yes
        } else {
            self.no
        }
    }

    fn inverted(self) -> Self {
        Self {
            yes: self.no,
            no: self.yes,
        }
    }
}

struct Read<F> {
    field: F,
    presence: bool,
    branch: Branch,
}

pub(super) struct BooleanReads {
    start: Target,
    reads: Vec<Read<RowField>>,
}

enum Pending<'a> {
    Left(CheckedNode<'a>, Connective, Branch),
    Otherwise(CheckedNode<'a>, CheckedNode<'a>, Branch),
    Condition(CheckedNode<'a>, Target),
}

fn literal(node: CheckedNode<'_>) -> Option<bool> {
    match node.kind() {
        NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => Some(*value),
        _ => None,
    }
}

impl BooleanReads {
    /// Bind both branches before publishing anything. An unsupported operand
    /// keeps the entire expression in the checked evaluator.
    #[implements("FR-1097-AC-10")]
    pub(super) fn bind(
        mut node: CheckedNode<'_>,
        mut resolve: impl FnMut(&FieldRef) -> Result<RowField, RowLayoutError>,
    ) -> Result<Option<Self>, RowLayoutError> {
        let mut unbound = Vec::new();
        let mut pending = Vec::new();
        let mut branch = Branch {
            yes: Target::Return(true),
            no: Target::Return(false),
        };
        let allocation = |_| RowLayoutError::new(RowLayoutErrorCode::Allocation);
        // A shared subexpression must not cause exponential unfolding.
        let mut remaining = node.body().len();
        loop {
            if remaining == 0 || !matches!(node.value_type(), ValueType::Boolean) {
                return Ok(None);
            }
            remaining -= 1;
            let target = match node.kind() {
                NodeKind::Not(child) => {
                    branch = branch.inverted();
                    node = node.at(*child);
                    continue;
                }
                NodeKind::Connective(op, _, left, right) => {
                    pending.try_reserve(1).map_err(allocation)?;
                    pending.push(Pending::Left(node.at(*left), *op, branch));
                    node = node.at(*right);
                    continue;
                }
                NodeKind::If {
                    condition,
                    then,
                    otherwise,
                } => {
                    pending.try_reserve(1).map_err(allocation)?;
                    pending.push(Pending::Otherwise(
                        node.at(*condition),
                        node.at(*otherwise),
                        branch,
                    ));
                    node = node.at(*then);
                    continue;
                }
                NodeKind::Equality(op, _, left, right) => {
                    let (left, right) = (node.at(*left), node.at(*right));
                    let (operand, expected) = if let Some(value) = literal(right) {
                        (left, value)
                    } else if let Some(value) = literal(left) {
                        (right, value)
                    } else {
                        return Ok(None);
                    };
                    if expected == matches!(op, EqualityOperator::NotEqual) {
                        branch = branch.inverted();
                    }
                    node = operand;
                    continue;
                }
                NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => branch.select(*value),
                NodeKind::Present(_) | NodeKind::Attribute { .. } => {
                    let (access, presence) = match node.kind() {
                        NodeKind::Present(child) => (node.at(*child), true),
                        _ => (node, false),
                    };
                    let NodeKind::Attribute {
                        reference,
                        field,
                        optional,
                        ..
                    } = access.kind()
                    else {
                        return Ok(None);
                    };
                    if *optional != presence
                        || !matches!(access.at(*reference).kind(), NodeKind::Local(0))
                    {
                        return Ok(None);
                    }
                    unbound.try_reserve(1).map_err(allocation)?;
                    let index = unbound.len();
                    unbound.push(Read {
                        field,
                        presence,
                        branch,
                    });
                    Target::Read(index)
                }
                _ => return Ok(None),
            };
            match pending.pop() {
                None => {
                    // Resolve only after admitting the whole expression. An
                    // unsupported left operand must not expose a layout error
                    // from a right operand the evaluator might never visit.
                    let mut reads = Vec::new();
                    reads.try_reserve_exact(unbound.len()).map_err(allocation)?;
                    for read in unbound {
                        reads.push(Read {
                            field: resolve(read.field)?,
                            presence: read.presence,
                            branch: read.branch,
                        });
                    }
                    return Ok(Some(Self {
                        start: target,
                        reads,
                    }));
                }
                Some(Pending::Left(left, op, outer)) => {
                    node = left;
                    branch = match op {
                        Connective::And => Branch {
                            yes: target,
                            no: outer.no,
                        },
                        Connective::Or => Branch {
                            yes: outer.yes,
                            no: target,
                        },
                        Connective::Implies => Branch {
                            yes: target,
                            no: outer.yes,
                        },
                    };
                }
                Some(Pending::Otherwise(condition, otherwise, outer)) => {
                    pending.push(Pending::Condition(condition, target));
                    node = otherwise;
                    branch = outer;
                }
                Some(Pending::Condition(condition, yes)) => {
                    node = condition;
                    branch = Branch { yes, no: target };
                }
            }
        }
    }

    #[implements("FR-1097-AC-10")]
    pub(super) fn evaluate(
        &self,
        layout: &impl RowLayout,
        observation: Observation<'_>,
        eval: &EvalContext<'_>,
    ) -> Result<PredicateReading, ExpansionFailure> {
        let mut target = self.start;
        loop {
            let index = match target {
                Target::Return(true) => return Ok(PredicateReading::True),
                Target::Return(false) => return Ok(PredicateReading::False),
                Target::Read(index) => index,
            };
            eval.poll()
                .map_err(|record| ExpansionFailure::Stopped(*record))?;
            let read = &self.reads[index];
            let value = layout
                .read(observation.row, &read.field)
                .map_err(|_| stop(BROKEN))?;
            let truth = match (read.presence, value) {
                (false, ValueRef::Bool(value)) => value,
                // Present on an optional attribute observes the outer slot, as in
                // composite::project. A present payload may itself be Option::None.
                (true, slot) => !matches!(slot, ValueRef::Absent | ValueRef::Null),
                _ => return Err(stop(BROKEN)),
            };
            target = read.branch.select(truth);
        }
    }
}
