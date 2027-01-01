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
    parameters: &[super::NativeParameter],
    guards: &[super::NativeClause],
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
            | Expr::IntegerMultiply(a, b)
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
            | Expr::IntegerQuotient(a, ..)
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
        // Only a mandatory precondition on the same receiver can dominate
        // an entire postcondition. Clause-local slot numbers alone do not
        // establish that two reads belong to the same object.
        let mut proved = false;
        for guard in guards {
            meter().map_err(NativeIrExportError::Meter)?;
            if proves_range(
                nodes,
                &guard.nodes,
                guard.root,
                value,
                index,
                Some((parameters, &guard.parameters)),
            ) == Some(true)
            {
                proved = true;
                break;
            }
        }
        while !proved {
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
                if proves_range(nodes, nodes, guard, value, index, None) == Some(true) {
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

type PreField = (Option<u32>, u32);

fn pre_field(nodes: &[Node], mut i: usize) -> Option<PreField> {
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

enum PreRangeBasis {
    Field(PreField),
    Sum(PreField, PreField),
}

fn pre_range_basis(nodes: &[Node], index: usize) -> Option<PreRangeBasis> {
    if let Expr::IntegerAdd(left, right) = nodes[index].expression {
        let left = pre_field(nodes, left)?;
        let right = pre_field(nodes, right)?;
        (left.0 == right.0).then_some(PreRangeBasis::Sum(left, right))
    } else {
        pre_field(nodes, index).map(PreRangeBasis::Field)
    }
}

fn proves_range(
    nodes: &[Node],
    guard_nodes: &[Node],
    guard: usize,
    value: usize,
    target: usize,
    cross_clause: Option<(&[super::NativeParameter], &[super::NativeParameter])>,
) -> Option<bool> {
    let (basis, delta) = match nodes[value].expression {
        Expr::IntegerAdd(..)
            if matches!(pre_range_basis(nodes, value), Some(PreRangeBasis::Sum(..))) =>
        {
            (value, 0)
        }
        Expr::IntegerAdd(basis, rhs) | Expr::IntegerSubtract(basis, rhs, _) => {
            let (lo, hi) = endpoints(&nodes[rhs])?;
            if lo != hi {
                return None;
            }
            (
                basis,
                if matches!(nodes[value].expression, Expr::IntegerAdd(..)) {
                    lo
                } else {
                    lo.checked_neg()?
                },
            )
        }
        _ => return None,
    };
    let (mut lo, mut hi) = endpoints(&nodes[basis])?;
    let (read, limit) = match guard_nodes[guard].expression {
        Expr::Less(a, b)
        | Expr::LessEqual(a, b)
        | Expr::Greater(a, b)
        | Expr::GreaterEqual(a, b) => (a, b),
        _ => return None,
    };
    // An inherited operation can have a more narrowly applicable guard.
    if cross_clause.is_some()
        && guard_nodes[guard].locus.declaration != nodes[target].locus.declaration
    {
        return None;
    }
    let same_field = |(value_slot, value_field): PreField, (read_slot, read_field): PreField| {
        let is_self = |slot: Option<u32>, parameters: &[super::NativeParameter]| {
            slot.is_none_or(|slot| {
                parameters
                    .iter()
                    .any(|p| p.slot == slot && p.name.as_deref() == Some("self"))
            })
        };
        value_field == read_field
            && match cross_clause {
                Some((value_parameters, guard_parameters)) => {
                    is_self(value_slot, value_parameters) && is_self(read_slot, guard_parameters)
                }
                None => value_slot == read_slot,
            }
    };
    let matches = match (
        pre_range_basis(nodes, basis)?,
        pre_range_basis(guard_nodes, read)?,
    ) {
        (PreRangeBasis::Field(value), PreRangeBasis::Field(read)) => same_field(value, read),
        (PreRangeBasis::Sum(a, b), PreRangeBasis::Sum(c, d)) => {
            same_field(a, c) && same_field(b, d)
        }
        _ => false,
    };
    if !matches {
        return None;
    }
    let (min, max) = endpoints(&guard_nodes[limit])?;
    match guard_nodes[guard].expression {
        Expr::Less(..) => hi = hi.min(max.checked_sub(1)?),
        Expr::LessEqual(..) => hi = hi.min(max),
        Expr::Greater(..) => lo = lo.max(min.checked_add(1)?),
        Expr::GreaterEqual(..) => lo = lo.max(min),
        _ => return None,
    }
    let (lower, upper) = endpoints(&nodes[target])?;
    Some(lo.checked_add(delta)? >= lower && hi.checked_add(delta)? <= upper)
}

#[cfg(test)]
mod tests {
    use super::super::{NativeIrNodeIdentity, NativeLiteral, NativeObservation, NativeSourceLocus};
    use super::*;
    use filament_checked::key::DeclarationKey;
    use filament_exact::Integer;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-1070-AC-5")]
    fn narrowing_requires_a_dominating_guard_on_the_same_pre_field() {
        let key = DeclarationKey {
            package: "test/guards".into(),
            node: "ix://test/guards/Cell".into(),
        };
        let locus = NativeSourceLocus {
            declaration: key.clone(),
            node: NativeIrNodeIdentity::Declaration(key),
            artifact_id: None,
            coordinates: None,
        };
        let int = |lo: i64, hi: i64| Domain::Integer {
            lower: lo.to_string(),
            upper: hi.to_string(),
            lower_value: Arc::new(Integer::from(lo)),
            upper_value: Arc::new(Integer::from(hi)),
        };
        let node = |expression, domain| Node {
            expression,
            domain,
            locus: locus.clone(),
        };
        let field = |field, observation| {
            node(
                Expr::Field {
                    object: None,
                    field,
                    observation,
                },
                int(0, 2),
            )
        };
        let template = vec![
            field(0, NativeObservation::Pre),
            field(1, NativeObservation::Pre),
            field(0, NativeObservation::Post),
            node(Expr::Literal(NativeLiteral::Integer(0)), int(2, 2)),
            node(Expr::Literal(NativeLiteral::Integer(0)), int(1, 1)),
            node(Expr::IntegerAdd(0, 4), int(1, 3)),
            node(
                Expr::Coerce {
                    value: 5,
                    lower: "0".into(),
                    upper: "2".into(),
                },
                int(0, 2),
            ),
            node(Expr::Equal(2, 6), Domain::Boolean),
        ];
        let mut pre = template.clone();
        pre.push(node(Expr::Less(0, 3), Domain::Boolean));
        assert_eq!(
            proves_range(&template, &pre, 8, 5, 6, Some((&[], &[]))),
            Some(true)
        );
        for entry in &mut pre {
            entry.locus.declaration.node = "ix://test/guards/Derived".into();
        }
        assert_eq!(
            proves_range(&template, &pre, 8, 5, 6, Some((&[], &[]))),
            None
        );
        for (guard, root, admitted) in [
            (Expr::Less(0, 3), Expr::And(8, 7), true),
            (Expr::Less(0, 3), Expr::And(7, 8), false),
            (Expr::Less(1, 3), Expr::And(8, 7), false),
            (Expr::Less(2, 3), Expr::And(8, 7), false),
            (Expr::LessEqual(0, 3), Expr::And(8, 7), false),
            (Expr::Less(0, 3), Expr::Or(8, 7), false),
        ] {
            let mut nodes = template.clone();
            nodes.push(node(guard, Domain::Boolean));
            nodes.push(node(root, Domain::Boolean));
            let result = prove(&mut nodes, 9, &[6], &[], &[], &mut || Ok::<(), ()>(()));
            if admitted {
                result.unwrap();
                assert_eq!(nodes[6].domain, int(1, 3));
                assert_eq!(nodes[6].expression, Expr::IntegerIdentity(5));
            } else {
                assert!(matches!(result, Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression, locus: actual,
                }) if actual == locus));
            }
        }
        for (guard_sum, root, admitted) in [
            (8, Expr::And(10, 7), true),
            (9, Expr::And(10, 7), false),
            (8, Expr::And(7, 10), false),
        ] {
            let mut nodes = template.clone();
            nodes[5] = node(Expr::IntegerAdd(0, 1), int(0, 4));
            nodes.push(node(Expr::IntegerAdd(0, 1), int(0, 4)));
            nodes.push(node(Expr::IntegerAdd(0, 0), int(0, 4)));
            nodes.push(node(Expr::LessEqual(guard_sum, 3), Domain::Boolean));
            nodes.push(node(root, Domain::Boolean));
            let result = prove(&mut nodes, 11, &[6], &[], &[], &mut || Ok::<(), ()>(()));
            if admitted {
                result.unwrap();
                assert_eq!(nodes[6].expression, Expr::IntegerIdentity(5));
                assert_eq!(nodes[6].domain, int(0, 4));
            } else {
                assert!(matches!(result, Err(NativeIrExportError::Unsupported {
                    kind: NativeIrUnsupported::Expression, locus: actual,
                }) if actual == locus));
            }
        }
    }
}
