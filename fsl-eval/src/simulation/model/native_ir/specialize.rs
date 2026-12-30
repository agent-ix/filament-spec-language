// SPDX-License-Identifier: AGPL-3.0-or-later
//! Specialize checked calls and finite population quantifiers before binding
//! a fixed, entirely present row. This walk never runs during exploration.

use super::*;
use filament_checked::node::{CheckedNode, Visit};
use filament_checked::CheckedGraph;

pub(super) enum Term {
    Original,
    Node(Vec<(usize, usize)>),
    Member(u32),
    Boolean(bool),
    Fold(bool, usize, usize),
}

pub(super) struct Item<'a> {
    pub node: CheckedNode<'a>,
    pub term: Term,
}

enum Work<'a> {
    Enter(CheckedNode<'a>),
    Emit(CheckedNode<'a>, usize),
    Call(usize, usize),
    Leave(usize),
    Bind(usize, usize),
    Pop,
    Fold(CheckedNode<'a>, bool),
}

pub(super) fn expand<'a, E>(
    root: CheckedNode<'a>,
    graph: &'a CheckedGraph,
    layout: &NativeStateLayout,
    locus: &NativeSourceLocus,
    meter: &mut impl FnMut() -> Result<(), E>,
) -> Result<(Vec<Item<'a>>, usize), NativeIrExportError<E>> {
    let refuse = || NativeIrExportError::Unsupported {
        kind: NativeIrUnsupported::Expression,
        locus: locus.clone(),
    };
    let mut work = vec![Work::Enter(root)];
    let mut output = Vec::new();
    let mut values = Vec::new();
    let mut locals = Vec::<(usize, usize)>::new();
    let mut scope = 0;
    let mut calls = Vec::new();
    // A nested quantifier or call can expand exponentially. Decline the
    // specialization before constructing an unbounded expression arena.
    const LIMIT: usize = 65_536;
    let mut remaining = LIMIT;
    while let Some(task) = work.pop() {
        meter().map_err(NativeIrExportError::Meter)?;
        remaining = remaining.checked_sub(1).ok_or_else(refuse)?;
        if output.len() > LIMIT || work.len() > LIMIT {
            return Err(refuse());
        }
        match task {
            Work::Enter(node) => match node.kind() {
                NodeKind::Local(slot) => {
                    if let Some((_, index)) = locals[scope..].iter().rev().find(|(s, _)| s == slot)
                    {
                        values.push(*index);
                    } else if calls.is_empty() {
                        work.push(Work::Emit(node, values.len()));
                    } else {
                        return Err(refuse());
                    }
                }
                NodeKind::Call {
                    function,
                    arguments,
                } => {
                    if calls.contains(function) || arguments.len() > LIMIT {
                        return Err(refuse());
                    }
                    work.push(Work::Call(*function, values.len()));
                    work.extend(arguments.iter().rev().map(|id| Work::Enter(node.at(*id))));
                }
                NodeKind::Query {
                    visit,
                    source,
                    slot,
                    body,
                    ..
                } => {
                    let all = match visit {
                        Visit::Forall => true,
                        Visit::Exists => false,
                        _ => return Err(refuse()),
                    };
                    let population = match node.at(*source).kind() {
                        NodeKind::PopulationObjects { population }
                        | NodeKind::NamedPopulation { population, .. } => population,
                        NodeKind::AllInstances { population } => {
                            match node.at(*population).kind() {
                                NodeKind::NamedPopulation { population, .. } => population,
                                _ => return Err(refuse()),
                            }
                        }
                        _ => return Err(refuse()),
                    };
                    // Empty or unbound populations require the semantic population
                    // catalog. This specialization uses only exact occupied rows.
                    if !layout
                        .objects
                        .iter()
                        .any(|o| &o.identity.population == population)
                    {
                        return Err(refuse());
                    }
                    values.push(output.len());
                    output.push(Item {
                        node,
                        term: Term::Boolean(all),
                    });
                    for object in layout
                        .objects
                        .iter()
                        .rev()
                        .filter(|o| &o.identity.population == population)
                    {
                        meter().map_err(NativeIrExportError::Meter)?;
                        if work.len() >= LIMIT
                            || (1 + output.len()).saturating_mul(layout.references.len()) > LIMIT
                        {
                            return Err(refuse());
                        }
                        let rank = layout
                            .references
                            .iter()
                            .position(|r| object.contains_reference(r))
                            .and_then(|r| u32::try_from(r).ok())
                            .ok_or_else(refuse)?;
                        work.extend([
                            Work::Fold(node, all),
                            Work::Pop,
                            Work::Enter(node.at(*body)),
                            Work::Bind(*slot, output.len()),
                        ]);
                        output.push(Item {
                            node,
                            term: Term::Member(rank),
                        });
                    }
                }
                _ => {
                    work.push(Work::Emit(node, values.len()));
                    work.extend(node.children_iter().rev().map(Work::Enter));
                }
            },
            Work::Call(function, start) => {
                let callee = graph
                    .functions()
                    .function_state(function)
                    .ok_or_else(refuse)?;
                if callee.parameters().len() != values.len() - start {
                    return Err(refuse());
                }
                calls.push(function);
                work.push(Work::Leave(scope));
                scope = locals.len();
                locals.extend(values.drain(start..).enumerate());
                work.push(Work::Enter(callee.body()));
            }
            Work::Leave(previous) => {
                calls.pop();
                locals.truncate(scope);
                scope = previous;
            }
            Work::Bind(slot, index) => locals.push((slot, index)),
            Work::Pop => {
                locals.pop();
            }
            Work::Fold(node, all) => {
                let right = values.pop().ok_or_else(refuse)?;
                let left = values.pop().ok_or_else(refuse)?;
                values.push(output.len());
                output.push(Item {
                    node,
                    term: Term::Fold(all, left, right),
                });
            }
            Work::Emit(node, start) => {
                let children = node
                    .children_iter()
                    .map(|n| n.id().index())
                    .zip(values.drain(start..))
                    .collect();
                values.push(output.len());
                output.push(Item {
                    node,
                    term: Term::Node(children),
                });
            }
        }
    }
    let [root] = values.as_slice() else {
        return Err(refuse());
    };
    Ok((output, *root))
}
