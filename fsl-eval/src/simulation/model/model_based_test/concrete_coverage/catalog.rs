// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense request-local transition facts for guided selection.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::{ConcreteModelEdge, ConcreteModelPair, OutgoingRows};
use crate::simulation::StateKey;
use ix_trace_rs::implements;

/// A catalog fact could not be tied to its complete outgoing rows.
pub(super) struct CatalogInvariantError;

/// Dense indexes over the exact outgoing rows retained by bounded closure.
/// The catalog borrows the closure's edge and pair storage, so it adds only
/// index storage and cannot become a second transition source.
pub(super) struct PreparedTransitionCatalog<'a> {
    edges: Vec<&'a Arc<ConcreteModelEdge>>,
    pairs: Vec<&'a ConcreteModelPair>,
    edge_ids: BTreeMap<Arc<ConcreteModelEdge>, usize>,
    pair_ids: BTreeMap<(usize, usize), usize>,
    outgoing: BTreeMap<StateKey, Vec<usize>>,
}

impl<'a> PreparedTransitionCatalog<'a> {
    /// Build dense IDs in the closure's exact outgoing order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn from_parts(
        feasible_pairs: &BTreeSet<ConcreteModelPair>,
        outgoing_rows: &'a OutgoingRows,
    ) -> Result<Self, CatalogInvariantError> {
        let mut edges = Vec::with_capacity(outgoing_rows.edges.len());
        let mut edge_ids = BTreeMap::new();
        let mut outgoing = BTreeMap::new();
        for (source_index, source) in outgoing_rows.states.iter().enumerate() {
            let start = outgoing_rows.offsets[source_index];
            let end = outgoing_rows.offsets[source_index + 1];
            let mut row = Vec::with_capacity(end - start);
            for edge in &outgoing_rows.edges[start..end] {
                let id = edges.len();
                edge_ids.insert(edge.clone(), id);
                edges.push(edge);
                row.push(id);
            }
            outgoing.insert(source.clone(), row);
        }

        let mut pairs = Vec::with_capacity(feasible_pairs.len());
        let mut pair_ids = BTreeMap::new();
        for pair in feasible_pairs {
            let first = edge_ids
                .get(&pair.first)
                .copied()
                .ok_or(CatalogInvariantError)?;
            let second = edge_ids
                .get(&pair.second)
                .copied()
                .ok_or(CatalogInvariantError)?;
            let id = pairs.len();
            pairs.push(pair);
            pair_ids.insert((first, second), id);
        }

        Ok(Self {
            edges,
            pairs,
            edge_ids,
            pair_ids,
            outgoing,
        })
    }

    /// Resolve an exact row member while preserving the closure's row order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn successor_id(
        &self,
        source: &StateKey,
        wanted: &ConcreteModelEdge,
    ) -> Option<usize> {
        self.outgoing
            .get(source)?
            .iter()
            .copied()
            .find(|id| self.edges[*id].as_ref() == wanted)
    }

    /// Resolve a consecutive feasible pair to its dense identifier.
    pub(super) fn pair_id(&self, first: usize, second: usize) -> Option<usize> {
        self.pair_ids.get(&(first, second)).copied()
    }

    /// Return the exact borrowed transition stored at `id`.
    pub(super) fn edge(&self, id: usize) -> Option<&'a Arc<ConcreteModelEdge>> {
        self.edges.get(id).copied()
    }

    /// Return the exact borrowed consecutive pair stored at `id`.
    pub(super) fn pair(&self, id: usize) -> Option<&'a ConcreteModelPair> {
        self.pairs.get(id).copied()
    }
}

/// Incremental dense coverage membership for one guided request.
#[derive(Clone)]
pub(super) struct CoverageIndex {
    edges: Vec<u64>,
    pairs: Vec<u64>,
}

impl CoverageIndex {
    /// Empty index sized for the request's exact bounded catalog.
    pub(super) fn empty(catalog: &PreparedTransitionCatalog<'_>) -> Self {
        Self {
            edges: vec![0; words(catalog.edges.len())],
            pairs: vec![0; words(catalog.pairs.len())],
        }
    }

    /// Whether an edge has already been committed by an earlier window.
    pub(super) fn has_edge(&self, id: usize) -> bool {
        contains(&self.edges, id)
    }

    /// Whether a pair has already been committed by an earlier window.
    pub(super) fn has_pair(&self, id: usize) -> bool {
        contains(&self.pairs, id)
    }

    /// Mark the exact catalog edge as observed.
    pub(super) fn observe_edge(&mut self, id: usize) {
        insert(&mut self.edges, id);
    }

    /// Mark the exact catalog pair as observed.
    pub(super) fn observe_pair(&mut self, id: usize) {
        insert(&mut self.pairs, id);
    }
}

fn words(items: usize) -> usize {
    let bits = u64::BITS as usize;
    items / bits + usize::from(items % bits != 0)
}

fn contains(words: &[u64], id: usize) -> bool {
    words
        .get(id / u64::BITS as usize)
        .is_some_and(|word| word & (1 << (id % u64::BITS as usize)) != 0)
}

fn insert(words: &mut [u64], id: usize) {
    if let Some(word) = words.get_mut(id / u64::BITS as usize) {
        *word |= 1 << (id % u64::BITS as usize);
    }
}

#[cfg(test)]
mod tests {
    use super::{contains, insert, words};
    use ix_trace_rs::trace;

    #[trace("FR-1074-AC-4", "FR-1074-AC-6")]
    #[test]
    fn dense_membership_spans_words_and_ignores_out_of_range_ids() {
        let mut index = vec![0; words(130)];
        insert(&mut index, 0);
        insert(&mut index, 63);
        insert(&mut index, 64);
        insert(&mut index, 129);
        insert(&mut index, 130);

        assert!(contains(&index, 0));
        assert!(contains(&index, 63));
        assert!(contains(&index, 64));
        assert!(contains(&index, 129));
        assert!(!contains(&index, 130));
        assert!(!contains(&index, 128));
    }

    #[trace("FR-1074-AC-4")]
    #[test]
    fn committed_coverage_is_incremental_and_window_snapshots_stay_frozen() {
        let mut committed = vec![0; words(130)];
        let first_window = committed.clone();
        insert(&mut committed, 64);

        assert!(!contains(&first_window, 64));
        assert!(contains(&committed, 64));
        assert!(!contains(&committed, 65));
    }
}
