// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense request-local transition facts for guided selection.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use super::super::super::ModelFinding;
use super::{
    BoundedCoverageLimits, BoundedCoverageStop, ConcreteModelEdge, ConcreteModelPair, CoverageSet,
    ModelSimState, ModelSystem, ModelTransition, OutgoingRows,
};
use crate::context::EvalContext;
use crate::simulation::order;
use crate::simulation::{SimulationTraceStep, StateKey};
use ix_trace_rs::implements;

/// The exact source row and incoming edge whose ordered expansion is appended.
pub(super) struct CatalogBinding<'a> {
    pub(super) source_key: &'a StateKey,
    pub(super) incoming: Option<&'a Arc<ConcreteModelEdge>>,
    pub(super) publish_row: bool,
}

/// Bounded storage and visit accounting for one catalog build.
pub(super) struct CatalogBuildBudget<'a> {
    pub(super) remaining_bytes: &'a mut usize,
    pub(super) transition_visits: &'a mut usize,
    pub(super) limits: BoundedCoverageLimits,
}

impl CoverageSet {
    /// Append one already ordered model expansion to the request-local catalog.
    ///
    /// The binding is checked against the original model predecessor before any
    /// row is published. Successors are consumed in the order supplied by the
    /// shared ordered-expansion producer; this function never expands or sorts.
    #[implements("FR-1074-AC-6")]
    pub(super) fn append_model_expansion(
        &mut self,
        binding: &CatalogBinding<'_>,
        source: &ModelSystem<'_>,
        predecessor: &ModelSimState,
        expansion: &order::Expanded<ModelTransition, ModelSimState, ModelFinding>,
        ctx: &mut EvalContext<'_>,
        budget: &mut CatalogBuildBudget<'_>,
    ) -> Result<Vec<Arc<ConcreteModelEdge>>, BoundedCoverageStop> {
        let predecessor_key = source
            .canonical_state_key_ref_with_identity(
                predecessor,
                super::super::super::identity_limits(),
                ctx,
            )
            .map_err(|error| match error {
                crate::simulation::StateKeyError::Encoding(refusal) => {
                    BoundedCoverageStop::Ordering(refusal)
                }
                crate::simulation::StateKeyError::Stopped(stop) => BoundedCoverageStop::Expansion(
                    Box::new(crate::simulation::ExpansionFailure::Stopped(stop)),
                ),
                crate::simulation::StateKeyError::NotAStop(stop) => BoundedCoverageStop::Expansion(
                    Box::new(crate::simulation::ExpansionFailure::from_stop(stop.0)),
                ),
            })?;
        if predecessor_key != binding.source_key {
            return Err(BoundedCoverageStop::Expansion(Box::new(
                crate::simulation::ExpansionFailure::fault(
                    filament_semantic_value::catalog::CatalogCode::new(
                        "runtime_invariant",
                        "catalog-source-mismatch",
                    ),
                ),
            )));
        }

        let successors = match expansion {
            order::Expanded::Successors { successors, .. } => successors,
            order::Expanded::Stopped(cause) => {
                return Err(BoundedCoverageStop::Expansion(Box::new(cause.clone())))
            }
        };
        let mut edges = Vec::with_capacity(successors.len());
        let mut previous = None::<Arc<ConcreteModelEdge>>;
        let known_row = (!binding.publish_row)
            .then(|| self.outgoing.row_range(binding.source_key))
            .flatten();
        for (index, successor) in successors.iter().enumerate() {
            if let Some(cause) = ctx.bounds().cancel().cause() {
                return Err(BoundedCoverageStop::Cancelled(cause));
            }
            if *budget.transition_visits == budget.limits.max_transition_visits {
                return Err(BoundedCoverageStop::TransitionLimit(
                    budget.limits.max_transition_visits,
                ));
            }
            *budget.transition_visits += 1;
            let ordinal = previous
                .as_ref()
                .filter(|edge| edge.transition == successor.transition)
                .map_or(0, |edge| edge.ordinal + 1);
            // Different provenance can expand the same key. Reuse the exact
            // row member only when its full coordinate still agrees.
            let known = known_row
                .as_ref()
                .and_then(|row| self.outgoing.edges.get(row.clone())?.get(index))
                .filter(|edge| {
                    edge.ordinal == ordinal
                        && edge.transition == successor.transition
                        && edge.target == successor.key
                })
                .cloned();
            let edge = match known {
                Some(edge) => self
                    .record_pair(binding.incoming, &edge, budget.remaining_bytes)
                    .map(|()| edge),
                None => self.record(
                    ConcreteModelEdge {
                        source: binding.source_key.clone(),
                        transition: successor.transition.clone(),
                        ordinal,
                        target: successor.key.clone(),
                    },
                    binding.incoming,
                    budget.remaining_bytes,
                ),
            }
            .ok_or(BoundedCoverageStop::ReportBytes(
                budget.limits.max_report_bytes,
            ))?;
            if binding.publish_row {
                self.outgoing
                    .append(edge.clone(), budget.remaining_bytes)
                    .ok_or(BoundedCoverageStop::ReportBytes(
                        budget.limits.max_report_bytes,
                    ))?;
            }
            previous = Some(edge.clone());
            edges.push(edge);
        }
        if binding.publish_row {
            self.outgoing.finish();
        }
        Ok(edges)
    }
}

/// A catalog fact could not be tied to its complete outgoing rows.
#[derive(Debug)]
pub(super) struct CatalogInvariantError;

/// Dense state identity within one validated transition catalog.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct CatalogStateId(usize);

/// Dense edge identity within one validated transition catalog.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct CatalogEdgeId(usize);

/// Dense adjacent-pair identity within one validated transition catalog.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(super) struct CatalogPairId(usize);

/// Dense indexes over the exact outgoing rows retained by bounded closure.
/// The catalog borrows the closure's edge and pair storage, so it adds only
/// index storage and cannot become a second transition source.
pub(super) struct PreparedTransitionCatalog<'a> {
    outgoing_rows: &'a OutgoingRows,
    state_ids: BTreeMap<&'a StateKey, CatalogStateId>,
    pairs: Vec<&'a ConcreteModelPair>,
    pair_ids: BTreeMap<(CatalogEdgeId, CatalogEdgeId), CatalogPairId>,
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
        let mut state_ids = BTreeMap::new();
        let mut edge_ids = BTreeMap::new();
        for (source_index, source) in outgoing_rows.states.iter().enumerate() {
            if state_ids
                .insert(source, CatalogStateId(source_index))
                .is_some()
            {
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
                        .insert(edge.clone(), CatalogEdgeId(start + relative_index))
                        .is_some()
                {
                    return Err(CatalogInvariantError);
                }
            }
        }
        if edge_ids.len() != feasible_edges.len() {
            return Err(CatalogInvariantError);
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
            let id = CatalogPairId(pairs.len());
            pairs.push(pair);
            if pair_ids.insert((first, second), id).is_some() {
                return Err(CatalogInvariantError);
            }
        }

        Ok(Self {
            outgoing_rows,
            state_ids,
            pairs,
            pair_ids,
        })
    }

    /// Resolve an exact row member while preserving the closure's row order.
    #[implements("FR-1074-AC-6")]
    pub(super) fn successor_id(
        &self,
        source: &StateKey,
        wanted: &SimulationTraceStep<ModelTransition>,
    ) -> Option<CatalogEdgeId> {
        let source_index = self.state_id(source)?.0;
        let start = *self.outgoing_rows.offsets.get(source_index)?;
        let end = *self.outgoing_rows.offsets.get(source_index + 1)?;
        self.outgoing_rows
            .edges
            .get(start..end)?
            .iter()
            .position(|edge| {
                edge.ordinal == wanted.ordinal
                    && edge.transition == wanted.transition
                    && edge.target == wanted.key
            })
            .map(|offset| CatalogEdgeId(start + offset))
    }

    /// Whether the prepared relation contains a complete row for `source`.
    pub(super) fn contains_source(&self, source: &StateKey) -> bool {
        self.state_id(source).is_some()
    }

    /// Resolve a canonical state key to its dense request-local identity.
    pub(super) fn state_id(&self, state: &StateKey) -> Option<CatalogStateId> {
        self.state_ids.get(state).copied()
    }

    /// Number of complete finite states retained by the catalog.
    pub(super) fn state_count(&self) -> usize {
        self.outgoing_rows.states.len()
    }

    /// Number of exact feasible edges in the finite denominator.
    pub(super) fn edge_count(&self) -> usize {
        self.outgoing_rows.edges.len()
    }

    /// Number of exact feasible adjacent pairs in the finite denominator.
    pub(super) fn pair_count(&self) -> usize {
        self.pairs.len()
    }

    /// Resolve a consecutive feasible pair to its dense identifier.
    pub(super) fn pair_id(
        &self,
        first: CatalogEdgeId,
        second: CatalogEdgeId,
    ) -> Option<CatalogPairId> {
        self.pair_ids.get(&(first, second)).copied()
    }

    /// Return the exact borrowed transition stored at `id`.
    pub(super) fn edge(&self, id: CatalogEdgeId) -> Option<&'a Arc<ConcreteModelEdge>> {
        self.outgoing_rows.edges.get(id.0)
    }

    /// Return the exact borrowed consecutive pair stored at `id`.
    pub(super) fn pair(&self, id: CatalogPairId) -> Option<&'a ConcreteModelPair> {
        self.pairs.get(id.0).copied()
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
            edges: DenseBits::empty(catalog.edge_count()),
            pairs: DenseBits::empty(catalog.pair_count()),
        }
    }

    /// Whether an edge has already been committed by an earlier window.
    pub(super) fn has_edge(&self, id: CatalogEdgeId) -> bool {
        self.edges.contains(id.0)
    }

    /// Whether a pair has already been committed by an earlier window.
    pub(super) fn has_pair(&self, id: CatalogPairId) -> bool {
        self.pairs.contains(id.0)
    }

    /// Mark the exact catalog edge as observed.
    pub(super) fn observe_edge(&mut self, id: CatalogEdgeId) {
        self.edges.insert(id.0);
    }

    /// Mark the exact catalog pair as observed.
    pub(super) fn observe_pair(&mut self, id: CatalogPairId) {
        self.pairs.insert(id.0);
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
    use super::super::{ConcreteModelEdge, ConcreteModelPair, OutgoingRows};
    use super::{DenseBits, PreparedTransitionCatalog};
    use ix_trace_rs::trace;
    use std::collections::BTreeSet;
    use std::sync::Arc;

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

    #[trace("FR-1074-AC-6")]
    #[test]
    fn empty_catalog_requires_the_canonical_empty_offsets() {
        let feasible_edges = BTreeSet::<Arc<ConcreteModelEdge>>::new();
        let feasible_pairs = BTreeSet::<ConcreteModelPair>::new();
        let outgoing = OutgoingRows {
            states: Vec::new(),
            edges: Vec::new(),
            offsets: vec![0],
        };

        let catalog =
            PreparedTransitionCatalog::from_parts(&feasible_edges, &feasible_pairs, &outgoing)
                .expect("empty rows use one zero offset");

        assert_eq!(catalog.state_count(), 0);
        assert_eq!(catalog.edge_count(), 0);
        assert_eq!(catalog.pair_count(), 0);

        let malformed = OutgoingRows {
            offsets: Vec::new(),
            ..outgoing
        };
        assert!(PreparedTransitionCatalog::from_parts(
            &feasible_edges,
            &feasible_pairs,
            &malformed,
        )
        .is_err());
    }
}
