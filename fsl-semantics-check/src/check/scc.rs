// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared iterative Tarjan traversal for checker dependency graphs.

use std::collections::TryReserveError;

pub(crate) trait VisitBound {
    type Error;

    fn poll(&mut self) -> Result<(), Self::Error>;
    fn visit(&mut self, row: usize) -> Result<(), Self::Error>;
    fn reserve_entries(&mut self, amount: u128) -> Result<(), Self::Error>;
}

#[derive(Debug)]
pub(crate) enum Error<E> {
    Stopped(E),
    InvalidSuccessor {
        row: usize,
        index: usize,
        len: usize,
    },
    Allocation(TryReserveError),
}

fn room<T, M: VisitBound>(
    provision: &mut M,
    list: &mut Vec<T>,
    additional: usize,
) -> Result<(), Error<M::Error>> {
    let needed = list.len() as u128 + additional as u128;
    if needed > list.capacity() as u128 {
        let target = needed.max(list.capacity().saturating_mul(2) as u128);
        provision.reserve_entries(target).map_err(Error::Stopped)?;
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
    provision: &mut M,
) -> Result<Vec<Vec<usize>>, Error<M::Error>> {
    let count = successors.len();
    provision.poll().map_err(Error::Stopped)?;
    provision.reserve_entries(5).map_err(Error::Stopped)?;
    let mut index: Vec<Option<usize>> = Vec::new();
    room(provision, &mut index, count)?;
    index.resize(count, None);
    let mut low: Vec<usize> = Vec::new();
    room(provision, &mut low, count)?;
    low.resize(count, 0);
    let mut on_stack: Vec<bool> = Vec::new();
    room(provision, &mut on_stack, count)?;
    on_stack.resize(count, false);
    let mut stack: Vec<usize> = Vec::new();
    let mut next_index = 0usize;
    let mut components: Vec<Vec<usize>> = Vec::new();
    for root in 0..count {
        provision.poll().map_err(Error::Stopped)?;
        if index.get(root).copied().flatten().is_some() {
            continue;
        }
        provision.visit(root).map_err(Error::Stopped)?;
        provision.reserve_entries(1).map_err(Error::Stopped)?;
        let mut work: Vec<(usize, usize)> = Vec::new();
        room(provision, &mut work, 1)?;
        work.push((root, 0));
        room(provision, &mut stack, 1)?;
        index[root] = Some(next_index);
        low[root] = next_index;
        on_stack[root] = true;
        next_index += 1;
        stack.push(root);
        while let Some(&(node, edge)) = work.last() {
            provision.poll().map_err(Error::Stopped)?;
            let next = successors
                .get(node)
                .and_then(|list| list.get(edge))
                .copied();
            if let Some(next) = next {
                provision.visit(node).map_err(Error::Stopped)?;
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
                        room(provision, &mut stack, 1)?;
                        room(provision, &mut work, 1)?;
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
                provision.reserve_entries(1).map_err(Error::Stopped)?;
                let mut component = Vec::new();
                while let Some(&member) = stack.last() {
                    provision.poll().map_err(Error::Stopped)?;
                    room(provision, &mut component, 1)?;
                    stack.pop();
                    on_stack[member] = false;
                    component.push(member);
                    if member == node {
                        break;
                    }
                }
                provision.poll().map_err(Error::Stopped)?;
                room(provision, &mut components, 1)?;
                components.push(component);
            }
        }
    }
    Ok(components)
}

pub(crate) struct Unbounded;

impl VisitBound for Unbounded {
    type Error = std::convert::Infallible;

    fn poll(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn visit(&mut self, _row: usize) -> Result<(), Self::Error> {
        Ok(())
    }

    fn reserve_entries(&mut self, _amount: u128) -> Result<(), Self::Error> {
        Ok(())
    }
}
