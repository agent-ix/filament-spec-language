// SPDX-License-Identifier: AGPL-3.0-or-later
//! Necessary conditions for a successful frame. A disjunction is a union
//! of constraints on the original frame digits, never a list of new events.
use super::{
    allocation_failed, meter_table, position, target, Binding, Comparison, CompileError, Domain,
    Expr, NativeClause, NativeFrameAction, NativeFrameObject, NativeKernelPreparationMeter,
    NativeOperation, Position, Right, RunError, Target, TargetObject,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::ExpansionFailure;
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
pub(super) enum Term {
    Guard(usize),
    Equation(Target),
    End,
}

/// Only split top-level alternatives. Distributing nested disjunctions could
/// grow a checked DAG exponentially. Reused subtrees keep the original walk.
#[implements("FR-120-AC-29", "FR-1070-AC-1")]
pub(super) fn prepare(
    clause: &NativeClause,
    pre: &[bool],
    meter: &mut dyn NativeKernelPreparationMeter,
    retain: &mut impl FnMut(usize),
) -> Result<Box<[Term]>, CompileError> {
    // Hoist only total scalar expressions on the live receiver. In particular
    // a coercion or an unwrap in a disabled arm must never stop this walk.
    for node in &clause.nodes {
        meter
            .visit()
            .map_err(|_| CompileError::PreparationStopped)?;
        match node.expression {
            Expr::Field { object, .. } => {
                if let Some(object) = object {
                    let Expr::Local(slot) = clause.nodes[object].expression else {
                        return Ok(Box::default());
                    };
                    if !clause
                        .parameters
                        .iter()
                        .any(|p| p.slot == slot && p.name.as_deref() == Some("self"))
                    {
                        return Ok(Box::default());
                    }
                }
                if !matches!(
                    node.domain,
                    Domain::Integer { .. } | Domain::Boolean | Domain::Enumeration { .. }
                ) {
                    return Ok(Box::default());
                }
            }
            Expr::Unwrap(_) | Expr::Coerce { .. } | Expr::IeeeEqual(..) => {
                return Ok(Box::default())
            }
            _ => {}
        }
    }
    let mut arms = vec![clause.root];
    let mut visited = vec![false; pre.len()];
    let mut terms = Vec::new();
    while let Some(root) = arms.pop() {
        if let Expr::Or(left, right) = clause.nodes[root].expression {
            if std::mem::replace(&mut visited[root], true) {
                return Ok(Box::default());
            }
            arms.extend([right, left]);
            continue;
        }
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            meter
                .visit()
                .map_err(|_| CompileError::PreparationStopped)?;
            if std::mem::replace(&mut visited[index], true) {
                return Ok(Box::default());
            }
            if pre[index] {
                terms.push(Term::Guard(index));
            } else if let Expr::And(left, right) = clause.nodes[index].expression {
                pending.extend([right, left]);
            } else if let Some(
                equation @ Target {
                    comparison: Comparison::Equal,
                    object: TargetObject::Receiver,
                    ..
                },
            ) = target(clause, index, pre)
            {
                terms.push(Term::Equation(equation));
            } else {
                return Ok(Box::default());
            }
        }
        terms.push(Term::End);
    }
    meter_table::<Term>(meter, terms.len())?;
    for term in &terms {
        match term {
            Term::Guard(index)
            | Term::Equation(Target {
                right: Right::Node(index),
                ..
            }) => retain(*index),
            _ => {}
        }
    }
    Ok(terms.into_boxed_slice())
}

pub(in super::super) struct Solutions(Vec<Vec<(usize, u128)>>);

impl Solutions {
    pub(in super::super) fn contains(&self, locals: &[u128]) -> bool {
        self.0.iter().any(|row| {
            row.iter()
                .all(|&(slot, rank)| locals.get(slot) == Some(&rank))
        })
    }
}

/// Bind simultaneous writes against the immutable predecessor. Never change
/// the odometer: it is the authority for aliases, duplicates, charges and
/// stops, and surviving trials still execute the checked predicate.
#[implements("FR-120-AC-29", "FR-1070-AC-1")]
pub(super) fn solve(
    terms: &[Term],
    operation: &NativeOperation,
    binding: &Binding<'_>,
    read: impl Fn(usize) -> Result<u128, RunError>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Solutions>, RunError> {
    let clause = binding.clause;
    let mut rows = Vec::new();
    let mut row = Vec::new();
    let mut enabled = true;
    for &term in terms {
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        match term {
            Term::End => {
                if enabled {
                    rows.try_reserve(1).map_err(|_| allocation_failed())?;
                    rows.push(std::mem::take(&mut row));
                }
                row.clear();
                enabled = true;
            }
            _ if !enabled => continue,
            Term::Guard(i) => enabled = read(i)? != 0,
            Term::Equation(target) => {
                let Some((receiver, field)) = binding.target_field(&target)? else {
                    return Ok(None);
                };
                let mut slots = operation.frame.iter().filter_map(|action| match action {
                    NativeFrameAction::WriteField {
                        object,
                        field,
                        value_slot,
                    } if *field == target.field
                        && match object {
                            NativeFrameObject::Receiver(0) => true,
                            NativeFrameObject::Fixed(id) => *id as usize == receiver,
                            _ => false,
                        } =>
                    {
                        Some(*value_slot as usize)
                    }
                    _ => None,
                });
                let Some(slot) = slots.next() else {
                    return Ok(None);
                };
                if slots.next().is_some() {
                    return Ok(None);
                }
                let rank = match target.right {
                    Right::Boolean(value) => u128::from(value),
                    Right::Node(i) => {
                        match position(read(i)?, &clause.nodes[i].domain, &field.domain)? {
                            Position::Inside(rank) => rank,
                            _ => {
                                enabled = false;
                                continue;
                            }
                        }
                    }
                };
                row.try_reserve(1).map_err(|_| allocation_failed())?;
                row.push((slot, rank));
            }
        }
    }
    Ok(Some(Solutions(rows)))
}
