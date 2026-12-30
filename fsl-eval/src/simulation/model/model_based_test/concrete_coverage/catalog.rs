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
    outgoing_rows: &'a OutgoingRows,
    pairs: Vec<&'a ConcreteModelPair>,
    pair_ids: BTreeMap<(usize, usize), usize>,
}

impl<'a> PreparedTransitionCatalog<'a> {
    /// Build dense IDs in the closure's exact outgoing order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn from_parts(
        feasible_edges: &'a BTreeSet<Arc<ConcreteModelEdge>>,
        feasible_pairs: &'a BTreeSet<ConcreteModelPair>,
        outgoing_rows: &'a OutgoingRows,
    ) -> Result<Self, CatalogInvariantError> {
        if outgoing_rows.edges.len() != feasible_edges.len()
            || outgoing_rows.states.len().checked_add(1) != Some(outgoing_rows.offsets.len())
            || outgoing_rows.offsets.first() != Some(&0)
            || outgoing_rows.offsets.last() != Some(&outgoing_rows.edges.len())
        {
            return Err(CatalogInvariantError);
        }
        let mut seen_sources = BTreeSet::new();
        let mut edge_ids = BTreeMap::new();
        for (source_index, source) in outgoing_rows.states.iter().enumerate() {
            if !seen_sources.insert(source) {
                return Err(CatalogInvariantError);
            }
            let start = *outgoing_rows
                .offsets
                .get(source_index)
                .ok_or(CatalogInvariantError)?;
            let end = *outgoing_rows
                .offsets
                .get(source_index + 1)
                .ok_or(CatalogInvariantError)?;
            if start > end || end > outgoing_rows.edges.len() {
                return Err(CatalogInvariantError);
            }
            for (relative_index, edge) in outgoing_rows.edges[start..end].iter().enumerate() {
                if &edge.source != source
                    || !feasible_edges.contains(edge)
                    || outgoing_rows.edges[start..start + relative_index]
                        .iter()
                        .any(|previous| previous == edge)
                    || edge_ids
                        .insert(edge.clone(), start + relative_index)
                        .is_some()
                {
                    return Err(CatalogInvariantError);
                }
            }
        }

        let mut pairs = Vec::with_capacity(feasible_pairs.len());
        let mut pair_ids = BTreeMap::new();
        for pair in feasible_pairs {
            if pair.first.target != pair.second.source {
                return Err(CatalogInvariantError);
            }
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
            if pair_ids.insert((first, second), id).is_some() {
                return Err(CatalogInvariantError);
            }
        }

        Ok(Self {
            outgoing_rows,
            pairs,
            pair_ids,
        })
    }

    /// Resolve an exact row member while preserving the closure's row order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn successor_id(
        &self,
        source: &StateKey,
        wanted: &ConcreteModelEdge,
    ) -> Option<usize> {
        let source_index = self
            .outgoing_rows
            .states
            .iter()
            .position(|candidate| candidate == source)?;
        let start = *self.outgoing_rows.offsets.get(source_index)?;
        let end = *self.outgoing_rows.offsets.get(source_index + 1)?;
        self.outgoing_rows
            .edges
            .get(start..end)?
            .iter()
            .position(|edge| edge.as_ref() == wanted)
            .map(|relative| start + relative)
    }

    /// Whether the prepared relation contains a complete row for `source`.
    pub(super) fn contains_source(&self, source: &StateKey) -> bool {
        self.outgoing_rows
            .states
            .iter()
            .any(|candidate| candidate == source)
    }

    /// Resolve a consecutive feasible pair to its dense identifier.
    pub(super) fn pair_id(&self, first: usize, second: usize) -> Option<usize> {
        self.pair_ids.get(&(first, second)).copied()
    }

    /// Return the exact borrowed transition stored at `id`.
    pub(super) fn edge(&self, id: usize) -> Option<&'a Arc<ConcreteModelEdge>> {
        self.outgoing_rows.edges.get(id)
    }

    /// Return the exact borrowed consecutive pair stored at `id`.
    pub(super) fn pair(&self, id: usize) -> Option<&'a ConcreteModelPair> {
        self.pairs.get(id).copied()
    }
}

/// Incremental dense coverage membership for one guided request.
#[derive(Clone)]
pub(super) struct CoverageIndex {
    edges: DenseBits,
    pairs: DenseBits,
}

impl CoverageIndex {
    /// Empty index sized for the request's exact bounded catalog.
    pub(super) fn empty(catalog: &PreparedTransitionCatalog<'_>) -> Self {
        Self {
            edges: DenseBits::empty(catalog.outgoing_rows.edges.len()),
            pairs: DenseBits::empty(catalog.pairs.len()),
        }
    }

    /// Whether an edge has already been committed by an earlier window.
    pub(super) fn has_edge(&self, id: usize) -> bool {
        self.edges.contains(id)
    }

    /// Whether a pair has already been committed by an earlier window.
    pub(super) fn has_pair(&self, id: usize) -> bool {
        self.pairs.contains(id)
    }

    /// Mark the exact catalog edge as observed.
    pub(super) fn observe_edge(&mut self, id: usize) {
        self.edges.insert(id);
    }

    /// Mark the exact catalog pair as observed.
    pub(super) fn observe_pair(&mut self, id: usize) {
        self.pairs.insert(id);
    }
}

#[derive(Clone)]
struct DenseBits {
    len: usize,
    words: Vec<u64>,
}

impl DenseBits {
    fn empty(len: usize) -> Self {
        Self {
            len,
            words: vec![0; words(len)],
        }
    }

    fn contains(&self, id: usize) -> bool {
        id < self.len
            && self
                .words
                .get(id / u64::BITS as usize)
                .is_some_and(|word| word & (1 << (id % u64::BITS as usize)) != 0)
    }

    fn insert(&mut self, id: usize) {
        if id >= self.len {
            return;
        }
        if let Some(word) = self.words.get_mut(id / u64::BITS as usize) {
            *word |= 1 << (id % u64::BITS as usize);
        }
    }
}

fn words(items: usize) -> usize {
    let bits = u64::BITS as usize;
    items / bits + usize::from(items % bits != 0)
}

#[cfg(test)]
mod tests {
    use super::DenseBits;
    use ix_trace_rs::trace;

    #[trace("FR-1074-AC-4", "FR-1074-AC-6")]
    #[test]
    fn dense_membership_spans_words_and_ignores_out_of_range_ids() {
        let mut index = DenseBits::empty(130);
        index.insert(0);
        index.insert(63);
        index.insert(64);
        index.insert(129);
        index.insert(130);

        assert!(index.contains(0));
        assert!(index.contains(63));
        assert!(index.contains(64));
        assert!(index.contains(129));
        assert!(!index.contains(130));
        assert!(!index.contains(128));
    }

    #[trace("FR-1074-AC-4")]
    #[test]
    fn committed_coverage_is_incremental_and_window_snapshots_stay_frozen() {
        let mut committed = DenseBits::empty(130);
        let first_window = committed.clone();
        committed.insert(64);

        assert!(!first_window.contains(64));
        assert!(committed.contains(64));
        assert!(!committed.contains(65));
    }
}
