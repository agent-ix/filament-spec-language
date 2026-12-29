// SPDX-License-Identifier: AGPL-3.0-or-later
//! A guarded arithmetic result may exceed the assignment type only on
//! paths that cannot reach that assignment. Prove this before export.
use super::{
    clone_value_domain_metered, NativeExpression as Expr, NativeExpressionNode as Node,
    NativeIrExportError, NativeIrUnsupported, NativeValueDomain as Domain,
};
use ix_trace_rs::implements;

#[implements("FR-1070-AC-5")]
pub(super) fn prove<E>(
    nodes: &mut [Node],
    root: usize,
    pending: &[usize],
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<(), NativeIrExportError<E>> {
    if pending.is_empty() {
        return Ok(());
    }
    // A shared node may be evaluated outside the guard. Require a unique
    // path up to the dominating conjunction, including the comparison.
    let mut parent = vec![None; nodes.len()];
    for (index, node) in nodes.iter().enumerate() {
        meter().map_err(NativeIrExportError::Meter)?;
        let mut link = |child: usize| {
            parent[child] = Some(if parent[child].is_some() {
                usize::MAX
            } else {
                index
            });
        };
        match node.expression {
            Expr::IntegerAdd(a, b)
            | Expr::IntegerSubtract(a, b, _)
            | Expr::And(a, b)
            | Expr::Or(a, b)
            | Expr::Implies(a, b)
            | Expr::Equal(a, b)
            | Expr::NotEqual(a, b)
            | Expr::IeeeEqual(a, b)
            | Expr::Less(a, b)
            | Expr::LessEqual(a, b)
            | Expr::Greater(a, b)
            | Expr::GreaterEqual(a, b) => {
                link(a);
                link(b);
            }
            Expr::Pre(a)
            | Expr::Some(a)
            | Expr::Not(a)
            | Expr::IntegerIdentity(a)
            | Expr::Present(a)
            | Expr::Unwrap(a)
            | Expr::IntegerModulo(a, ..)
            | Expr::Coerce { value: a, .. }
            | Expr::Field {
                object: Some(a), ..
            } => link(a),
            Expr::Literal(_) | Expr::Local(_) | Expr::Field { object: None, .. } => {}
        }
    }
    for &index in pending {
        let fail = || NativeIrExportError::Unsupported {
            kind: NativeIrUnsupported::Expression,
            locus: nodes[index].locus.clone(),
        };
        let Expr::Coerce { value, .. } = nodes[index].expression else {
            return Err(fail());
        };
        let mut current = parent[index]
            .filter(|p| *p < nodes.len())
            .ok_or_else(fail)?;
        if !matches!(nodes[current].expression, Expr::Equal(..)) {
            return Err(fail());
        }
        loop {
            meter().map_err(NativeIrExportError::Meter)?;
            if current == root {
                return Err(fail());
            }
            let next = parent[current]
                .filter(|p| *p < nodes.len())
                .ok_or_else(fail)?;
            let Expr::And(left, right) = nodes[next].expression else {
                return Err(fail());
            };
            if current == right {
                let mut guard = left;
                while let Expr::And(first, _) = nodes[guard].expression {
                    meter().map_err(NativeIrExportError::Meter)?;
                    guard = first;
                }
                if proves_range(nodes, guard, value, index) == Some(true) {
                    break;
                }
            }
            current = next;
        }
        // The sole use compares mathematical integers. Keep the operand's
        // origin so speculative computation outside the guard is total too.
        let domain = clone_value_domain_metered(&nodes[value].domain, meter)?;
        nodes[index].expression = Expr::IntegerIdentity(value);
        nodes[index].domain = domain;
    }
    Ok(())
}

fn endpoints(node: &Node) -> Option<(i64, i64)> {
    let Domain::Integer { lower, upper, .. } = &node.domain else {
        return None;
    };
    Some((lower.parse().ok()?, upper.parse().ok()?))
}

fn pre_field(nodes: &[Node], mut i: usize) -> Option<(Option<u32>, u32)> {
    let mut pre = false;
    loop {
        match nodes[i].expression {
            Expr::IntegerIdentity(child) => i = child,
            Expr::Pre(child) => {
                pre = true;
                i = child;
            }
            Expr::Field {
                object,
                field,
                observation,
            } if pre || observation == super::NativeObservation::Pre => {
                let slot = match object {
                    None => None,
                    Some(id) => {
                        let Expr::Local(slot) = nodes[id].expression else {
                            return None;
                        };
                        Some(slot)
                    }
                };
                return Some((slot, field));
            }
            _ => return None,
        }
    }
}

fn proves_range(nodes: &[Node], guard: usize, value: usize, target: usize) -> Option<bool> {
    let (field, delta) = match nodes[value].expression {
        Expr::IntegerAdd(field, rhs) | Expr::IntegerSubtract(field, rhs, _) => {
            let (lo, hi) = endpoints(&nodes[rhs])?;
            if lo != hi {
                return None;
            }
            (
                field,
                if matches!(nodes[value].expression, Expr::IntegerAdd(..)) {
                    lo
                } else {
                    lo.checked_neg()?
                },
            )
        }
        _ => return None,
    };
    let (mut lo, mut hi) = endpoints(&nodes[field])?;
    let (read, limit) = match nodes[guard].expression {
        Expr::Less(a, b)
        | Expr::LessEqual(a, b)
        | Expr::Greater(a, b)
        | Expr::GreaterEqual(a, b) => (a, b),
        _ => return None,
    };
    if pre_field(nodes, read)? != pre_field(nodes, field)? {
        return None;
    }
    let (min, max) = endpoints(&nodes[limit])?;
    match nodes[guard].expression {
        Expr::Less(..) => hi = hi.min(max.checked_sub(1)?),
        Expr::LessEqual(..) => hi = hi.min(max),
        Expr::Greater(..) => lo = lo.max(min.checked_add(1)?),
        Expr::GreaterEqual(..) => lo = lo.max(min),
        _ => return None,
    }
    let (lower, upper) = endpoints(&nodes[target])?;
    Some(lo.checked_add(delta)? >= lower && hi.checked_add(delta)? <= upper)
}
