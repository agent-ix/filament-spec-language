// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared iterative Tarjan traversal for checker dependency graphs.

use std::collections::TryReserveError;

#[derive(Clone, Copy)]
pub(crate) enum ChargeKind {
    WorkAdmission,
    WorkRootLoop,
    WorkRootVisit,
    WorkTraversal,
    WorkEdge,
    WorkStack,
    WorkOutput,
    Storage,
}

pub(crate) trait VisitBound {
    type Error;

    fn charge(
        &mut self,
        kind: ChargeKind,
        amount: u128,
        row: Option<usize>,
    ) -> Result<(), Self::Error>;
}

#[derive(Debug)]
pub(crate) enum Error<E> {
    StepCounter(E),
    InvalidSuccessor {
        row: usize,
        index: usize,
        len: usize,
    },
    Allocation(TryReserveError),
}

fn room<T, M: VisitBound>(
    meter: &mut M,
    list: &mut Vec<T>,
    additional: usize,
    row: Option<usize>,
) -> Result<(), Error<M::Error>> {
    let needed = list.len() as u128 + additional as u128;
    if needed > list.capacity() as u128 {
        let target = needed.max(list.capacity().saturating_mul(2) as u128);
        meter
            .charge(ChargeKind::Storage, target, row)
            .map_err(Error::StepCounter)?;
        let target = usize::try_from(target).unwrap_or(usize::MAX);
        list.try_reserve_exact(target.saturating_sub(list.len()))
            .map_err(Error::Allocation)?;
    }
    Ok(())
}

/// Return all strongly connected components in Tarjan completion order, with
/// each component's members in Tarjan stack-pop order.
pub(crate) fn components<M: VisitBound>(
    successors: &[Vec<usize>],
    meter: &mut M,
) -> Result<Vec<Vec<usize>>, Error<M::Error>> {
    let count = successors.len();
    meter
        .charge(ChargeKind::WorkAdmission, count as u128, None)
        .map_err(Error::StepCounter)?;
    meter
        .charge(ChargeKind::Storage, 5, None)
        .map_err(Error::StepCounter)?;
    let mut index: Vec<Option<usize>> = Vec::new();
    room(meter, &mut index, count, None)?;
    index.resize(count, None);
    let mut low: Vec<usize> = Vec::new();
    room(meter, &mut low, count, None)?;
    low.resize(count, 0);
    let mut on_stack: Vec<bool> = Vec::new();
    room(meter, &mut on_stack, count, None)?;
    on_stack.resize(count, false);
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0usize;
    let mut components: Vec<Vec<usize>> = Vec::new();
    for root in 0..count {
        meter
            .charge(ChargeKind::WorkRootLoop, 1, Some(root))
            .map_err(Error::StepCounter)?;
        if index.get(root).copied().flatten().is_some() {
            continue;
        }
        meter
            .charge(ChargeKind::WorkRootVisit, 1, Some(root))
            .map_err(Error::StepCounter)?;
        meter
            .charge(ChargeKind::Storage, 1, Some(root))
            .map_err(Error::StepCounter)?;
        let mut work: Vec<(usize, usize)> = Vec::new();
        room(meter, &mut work, 1, Some(root))?;
        work.push((root, 0));
        room(meter, &mut stack, 1, Some(root))?;
        index[root] = Some(next_index);
        low[root] = next_index;
        on_stack[root] = true;
        next_index += 1;
        stack.push(root);
        while let Some(&(node, edge)) = work.last() {
            meter
                .charge(ChargeKind::WorkTraversal, 1, Some(node))
                .map_err(Error::StepCounter)?;
            let next = successors
                .get(node)
                .and_then(|list| list.get(edge))
                .copied();
            if let Some(next) = next {
                meter
                    .charge(ChargeKind::WorkEdge, 1, Some(node))
                    .map_err(Error::StepCounter)?;
                if next >= count {
                    return Err(Error::InvalidSuccessor {
                        row: node,
                        index: next,
                        len: count,
                    });
                }
                if let Some(top) = work.last_mut() {
                    top.1 += 1;
                }
                match index.get(next).copied().flatten() {
                    None => {
                        room(meter, &mut stack, 1, Some(next))?;
                        room(meter, &mut work, 1, Some(next))?;
                        index[next] = Some(next_index);
                        low[next] = next_index;
                        on_stack[next] = true;
                        next_index += 1;
                        stack.push(next);
                        work.push((next, 0));
                    }
                    Some(reached) if on_stack.get(next).copied().unwrap_or(false) => {
                        low[node] = low[node].min(reached);
                    }
                    Some(_) => {}
                }
                continue;
            }
            work.pop();
            let node_low = low[node];
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(node_low);
            }
            if index[node] == Some(node_low) {
                meter
                    .charge(ChargeKind::Storage, 1, Some(node))
                    .map_err(Error::StepCounter)?;
                let mut component = Vec::new();
                while let Some(&member) = stack.last() {
                    meter
                        .charge(ChargeKind::WorkStack, 1, Some(member))
                        .map_err(Error::StepCounter)?;
                    room(meter, &mut component, 1, Some(member))?;
                    stack.pop();
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                meter
                    .charge(ChargeKind::WorkOutput, component.len() as u128, Some(node))
                    .map_err(Error::StepCounter)?;
                room(meter, &mut components, 1, Some(node))?;
                components.push(component);
            }
        }
    }
    Ok(components)
}

pub(crate) struct Unmetered;

impl VisitBound for Unmetered {
    type Error = std::convert::Infallible;

    fn charge(
        &mut self,
        _kind: ChargeKind,
        _amount: u128,
        _row: Option<usize>,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
}
