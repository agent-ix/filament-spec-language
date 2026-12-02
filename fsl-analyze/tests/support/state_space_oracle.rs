// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent finite-state breadth-first enumeration for integration tests.
//!
//! Keep this module deliberately small: its only inputs are Rust values and a
//! caller-supplied transition relation. It must not depend on an FSL crate.

use std::collections::{HashSet, VecDeque};
use std::hash::Hash;

/// Number of reachable vertices and directed transition edges.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Counts {
    pub(crate) states: usize,
    pub(crate) edges: usize,
}

/// Enumerate the reachable graph from `initial` in breadth-first order.
///
/// Edge count includes every successor returned for every reachable source;
/// state count deduplicates equal states. Test relations should not return a
/// duplicate edge unless parallel edges are part of the model.
pub(crate) fn enumerate<S, F, I>(initial: S, mut successors: F) -> Counts
where
    S: Clone + Eq + Hash,
    F: FnMut(&S) -> I,
    I: IntoIterator<Item = S>,
{
    let mut reached = HashSet::from([initial.clone()]);
    let mut pending = VecDeque::from([initial]);
    let mut edges = 0usize;

    while let Some(state) = pending.pop_front() {
        for next in successors(&state) {
            edges = edges.checked_add(1).expect("small oracle edge count");
            if reached.insert(next.clone()) {
                pending.push_back(next);
            }
        }
    }

    Counts {
        states: reached.len(),
        edges,
    }
}
