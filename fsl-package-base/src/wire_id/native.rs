// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical structural codec borrowed by native input preparation.

use super::preparation::{GraphProvision, RowProvision};
use super::*;
use core::mem::size_of;
use filament_contract_model::{
    with_checked_node_order, CheckedNodeComparisonError, CheckedNodeOrderIndex,
    CheckedTraversalBudget, NativeJoinLocusSource,
};
use filament_exact::{Stop, StorageLease};
use ix_trace_rs::implements;

/// A native caller's unchanged stop or the original structural codec failure.
#[derive(Debug, thiserror::Error)]
pub enum NativeWireGraphError<E> {
    /// The original caller refused the next operation.
    #[error("native structural preparation stopped: {0:?}")]
    Funding(E),
    /// The original structural identity refusal.
    #[error(transparent)]
    Wire(#[from] WireIdError),
    /// The original canonical key comparison/copy recipe refused.
    #[error(transparent)]
    Preparation(#[from] preparation::WireGraphPreparationError),
    /// An admitted native allocation failed.
    #[error(transparent)]
    Allocation(#[from] TryReserveError),
    /// A native comparison could not allocate its original continuation.
    #[error("native structural comparison allocation of {requested} bytes failed")]
    NativeAllocation {
        /// The original owner's whole request.
        requested: usize,
        /// The original allocator failure.
        source: TryReserveError,
    },
    /// A structural position or length cannot be represented.
    #[error("native structural preparation size overflow")]
    SizeOverflow,
}

impl<E: From<Stop>> From<Stop> for NativeWireGraphError<E> {
    fn from(stop: Stop) -> Self {
        Self::Funding(stop.into())
    }
}

/// Dense ranks for a borrowed batch of identities in the original native
/// `CheckedNodeId` order. Equal identities have equal ranks; the ranks remain
/// valid for the input batch only.
#[doc(hidden)]
pub struct NativeIdRanks {
    ranks: Vec<usize>,
    _held: StorageLease,
}

#[implements("FR-940-AC-67", "FR-940-AC-76")]
fn compare_native_rank_positions<B: CheckedTraversalBudget + ?Sized>(
    index: &CheckedNodeOrderIndex<'_, '_>,
    left: usize,
    right: usize,
    budget: &mut B,
) -> Result<std::cmp::Ordering, CheckedNodeComparisonError<B::Error>> {
    let left_rank = index
        .rank_at(left, budget, locus())?
        .expect("the left batch position has a native rank");
    let right_rank = index
        .rank_at(right, budget, locus())?
        .expect("the right batch position has a native rank");
    Ok(left_rank.cmp(&right_rank).then_with(|| left.cmp(&right)))
}

#[implements("FR-940-AC-67", "FR-940-AC-76")]
fn sift_native_rank_heap<B: CheckedTraversalBudget + ?Sized>(
    positions: &mut [usize],
    mut root: usize,
    end: usize,
    index: &CheckedNodeOrderIndex<'_, '_>,
    budget: &mut B,
) -> Result<(), CheckedNodeComparisonError<B::Error>> {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            return Ok(());
        }
        let right = left + 1;
        let child = if right < end
            && compare_native_rank_positions(index, positions[left], positions[right], budget)?
                .is_lt()
        {
            right
        } else {
            left
        };
        if compare_native_rank_positions(index, positions[root], positions[child], budget)?.is_lt()
        {
            positions.swap(root, child);
            root = child;
        } else {
            return Ok(());
        }
    }
}

impl NativeIdRanks {
    /// The number of IDs in the batch.
    pub fn len(&self) -> usize {
        self.ranks.len()
    }

    /// Whether the batch has no IDs.
    pub fn is_empty(&self) -> bool {
        self.ranks.is_empty()
    }

    /// The dense native-order rank at the original batch position.
    pub fn rank_at(&self, position: usize) -> Option<usize> {
        self.ranks.get(position).copied()
    }
}

struct Native<'a, B: ?Sized> {
    budget: &'a mut B,
    held: StorageLease,
}

impl<'a, B: CheckedTraversalBudget + ?Sized> Native<'a, B> {
    fn new(budget: &'a mut B) -> Result<Self, NativeWireGraphError<B::Error>> {
        let held = budget
            .storage()
            .reserve(0)
            .map_err(|stop| NativeWireGraphError::Funding(stop.into()))?;
        Ok(Self { budget, held })
    }
}

fn locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "model-input-graph",
    }
}

impl<B: CheckedTraversalBudget + ?Sized> Native<'_, B> {
    #[implements("FR-226-AC-13", "FR-940-AC-67", "FR-940-AC-76")]
    fn poll(&self) -> Result<(), NativeWireGraphError<B::Error>> {
        self.budget
            .bounds()
            .poll()
            .map_err(|stop| NativeWireGraphError::Funding(stop.into()))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn storage(&mut self, bytes: u128) -> Result<(), NativeWireGraphError<B::Error>> {
        self.poll()?;
        let total = u128::from(self.held.bytes()).saturating_add(bytes);
        let total = u64::try_from(total).map_err(|_| NativeWireGraphError::SizeOverflow)?;
        self.held
            .resize(total)
            .map_err(|stop| NativeWireGraphError::Funding(stop.into()))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn compare_keys(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<std::cmp::Ordering, NativeWireGraphError<B::Error>> {
        self.poll()?;
        Ok(left.cmp(right))
    }
}

impl<B: CheckedTraversalBudget + ?Sized> KeyProvision for Native<'_, B> {
    type Error = NativeWireGraphError<B::Error>;
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn retain(&mut self, bytes: u128) -> Result<(), Self::Error> {
        self.storage(bytes)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn work(&mut self) -> Result<(), Self::Error> {
        self.poll()
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn steps(&mut self, _units: u128) -> Result<(), Self::Error> {
        self.poll()
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn room<T>(&mut self, values: &mut Vec<T>) -> Result<(), Self::Error> {
        self.poll()?;
        if values.len() == values.capacity() {
            self.storage(size_of::<T>() as u128)?;
            values.try_reserve_exact(1)?;
        }
        Ok(())
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn text(&mut self, text: &str) -> Result<String, Self::Error> {
        self.poll()?;
        self.storage(text.len() as u128)?;
        let mut result = String::new();
        result.try_reserve_exact(text.len())?;
        result.push_str(text);
        Ok(result)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.poll()?;
        self.storage(size_of::<(usize, (Arc<CheckedNodeId>, NodeKey))>() as u128)?;
        cache.by_operand.try_reserve(1)?;
        Ok(())
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        self.poll()?;
        NodeKey::construct(
            package,
            path,
            ordinal,
            self.budget.bounds(),
            self.budget.storage(),
        )
        .map_err(|stop| match stop {
            Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => {
                Self::Error::Wire(WireIdError::Key(error))
            }
            stop => Self::Error::Funding(stop.into()),
        })
    }
}

impl<B: CheckedTraversalBudget + ?Sized> KeyWork for Native<'_, B> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        self.poll()?;
        self.storage(size_of::<Arc<str>>() as u128)?;
        Ok(Arc::clone(value))
    }
}

impl<B: CheckedTraversalBudget + ?Sized> GraphProvision for Native<'_, B> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn id_reference(&mut self, id: &Arc<CheckedNodeId>) -> Result<Arc<CheckedNodeId>, Self::Error> {
        self.poll()?;
        self.storage(size_of::<Arc<CheckedNodeId>>() as u128)?;
        Ok(Arc::clone(id))
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn root(&mut self) -> Result<(), Self::Error> {
        self.storage(size_of::<NodeKey>() as u128)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn position(&mut self, at: usize) -> Result<u64, Self::Error> {
        u64::try_from(at).map_err(|_| Self::Error::SizeOverflow)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn reference(&mut self, key: &NodeKey) -> Result<NodeKey, Self::Error> {
        self.poll()?;
        self.storage(size_of::<NodeKey>() as u128)?;
        Ok(key.clone())
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn add_index(
        &mut self,
        _index: &mut GraphIndex,
        ordered_index: &mut Vec<(NodeKey, u64)>,
        key: &NodeKey,
        at: u64,
    ) -> Result<(), Self::Error> {
        self.poll()?;
        let mut low = 0;
        let mut high = ordered_index.len();
        while low < high {
            self.poll()?;
            let middle = low + (high - low) / 2;
            match self.compare_keys(&ordered_index[middle].0, key)? {
                std::cmp::Ordering::Less => low = middle + 1,
                std::cmp::Ordering::Greater => high = middle,
                std::cmp::Ordering::Equal => {
                    // The original inverse map keeps the last graph position.
                    ordered_index[middle].1 = at;
                    return Ok(());
                }
            }
        }
        let copy = self.reference(key)?;
        self.room(ordered_index)?;
        ordered_index.insert(low, (copy, at));
        Ok(())
    }
}

/// Admit canonical key comparisons for every possible entry of a map.
///
/// # Errors
/// Preserves the caller's first stop or the canonical recipe's original failure.
#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub fn admit_node_key_comparisons_native<B: CheckedTraversalBudget + ?Sized>(
    key: &NodeKey,
    entries: usize,
    budget: &mut B,
) -> Result<(), NativeWireGraphError<B::Error>> {
    preparation::admit_node_key_comparisons_with(key, entries, budget).map_err(
        |error| match error {
            preparation::WireGraphPreparationError::Stopped(stop) => {
                NativeWireGraphError::Funding(stop.into())
            }
            other => NativeWireGraphError::Preparation(other),
        },
    )
}

impl<B: CheckedTraversalBudget + ?Sized> RowProvision for Native<'_, B> {
    fn admit_row_slot<T>(&mut self) -> Result<(), Self::Error> {
        self.poll()?;
        self.storage(size_of::<T>() as u128)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn compare_ids(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<std::cmp::Ordering, Self::Error> {
        with_checked_node_order(&[left, right], self.budget, locus(), |index, budget| {
            let left = index
                .rank_at(0, budget, locus())?
                .expect("the first original identity exists");
            let right = index
                .rank_at(1, budget, locus())?
                .expect("the second original identity exists");
            Ok(left.cmp(&right))
        })
        .map_err(|error| match error {
            CheckedNodeComparisonError::Budget(original) => Self::Error::Funding(original),
            CheckedNodeComparisonError::Allocation { requested, source } => {
                Self::Error::NativeAllocation { requested, source }
            }
        })
    }
}

impl WireGraph {
    /// Prepare the native graph and retain the admission that owns its row order.
    ///
    /// # Errors
    /// Preserves the original caller stop and structural or allocation failure.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn try_of_admitted_package_native<B: CheckedTraversalBudget + ?Sized>(
        package: &filament_contract_model::CheckedPackageV2,
        budget: &mut B,
    ) -> Result<Self, NativeWireGraphError<B::Error>> {
        let graph = package.resolved_graph();
        let mut keys = Self::try_with_operand_rows_native(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            budget,
        )?;
        keys.admission = Some(package.admission_binding());
        Ok(keys)
    }

    /// Whether this graph was prepared from the package's original admission.
    #[implements("FR-940-AC-67")]
    pub fn belongs_to(&self, package: &filament_contract_model::CheckedPackageV2) -> bool {
        self.admission
            .as_ref()
            .is_some_and(|binding| package.retains(binding))
    }

    /// Prepare the canonical borrowed graph using original native events.
    ///
    /// # Errors
    /// Preserves the original caller stop and structural/allocation failure.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn try_with_operand_rows_native<'a, B: CheckedTraversalBudget + ?Sized>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        rows: &[Vec<CheckedOperandEntry>],
        budget: &mut B,
    ) -> Result<Self, NativeWireGraphError<B::Error>> {
        preparation::with_rows(ids, rows, &mut Native::new(budget)?)
    }

    /// Resolve a structural key with the same original native context.
    ///
    /// # Errors
    /// Preserves the first caller stop, including comparison misses.
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub fn try_key_native<B: CheckedTraversalBudget + ?Sized>(
        &self,
        id: &CheckedNodeId,
        budget: &mut B,
    ) -> Result<NodeKey, NativeWireGraphError<B::Error>> {
        self.key_with_provision(id, &mut Native::new(budget)?)
    }
}

/// Compare borrowed canonical keys through Exact's structural order.
///
/// # Errors
/// Preserves the caller's first stop.
#[implements("FR-940-AC-67")]
pub fn compare_node_keys_native<B: CheckedTraversalBudget + ?Sized>(
    left: &NodeKey,
    right: &NodeKey,
    budget: &mut B,
) -> Result<std::cmp::Ordering, NativeWireGraphError<B::Error>> {
    Native::new(budget)?.compare_keys(left, right)
}

/// Compare exactly the original borrowed IDs under their native caller.
///
/// # Errors
/// The unchanged caller stop or native comparison allocation failure.
#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub fn compare_node_ids_native<B: CheckedTraversalBudget + ?Sized>(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut B,
) -> Result<std::cmp::Ordering, NativeWireGraphError<B::Error>> {
    Native::new(budget)?.compare_ids(left, right)
}

/// Build one funded native identity-order table for the complete borrowed
/// batch and return a dense rank for each original input position. This lets
/// callers compare many IDs without rebuilding the checked structural order
/// for every pair.
///
/// Equal IDs receive equal ranks. The result owns its rank vector under the
/// same storage owner; the input IDs remain borrowed and are not copied.
#[doc(hidden)]
#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub fn rank_node_ids_native<B: CheckedTraversalBudget + ?Sized>(
    ids: &[&CheckedNodeId],
    budget: &mut B,
) -> Result<NativeIdRanks, NativeWireGraphError<B::Error>> {
    let rank_bytes = ids
        .len()
        .checked_mul(size_of::<usize>())
        .ok_or(NativeWireGraphError::SizeOverflow)?;
    let position_bytes = ids
        .len()
        .checked_mul(size_of::<usize>())
        .ok_or(NativeWireGraphError::SizeOverflow)?;
    let rank_storage = u64::try_from(rank_bytes).map_err(|_| NativeWireGraphError::SizeOverflow)?;
    let position_storage =
        u64::try_from(position_bytes).map_err(|_| NativeWireGraphError::SizeOverflow)?;
    with_checked_node_order(ids, budget, locus(), |index, budget| {
        let _ranked_held = budget
            .storage()
            .reserve(position_storage)
            .map_err(|stop| CheckedNodeComparisonError::Budget(stop.into()))?;
        let mut ordered = Vec::new();
        ordered.try_reserve_exact(ids.len()).map_err(|source| {
            CheckedNodeComparisonError::Allocation {
                requested: position_bytes,
                source,
            }
        })?;
        ordered.extend(0..ids.len());
        let len = ordered.len();
        for root in (0..len / 2).rev() {
            sift_native_rank_heap(&mut ordered, root, len, &index, budget)?;
        }
        for end in (1..ordered.len()).rev() {
            ordered.swap(0, end);
            sift_native_rank_heap(&mut ordered, 0, end, &index, budget)?;
        }

        let held = budget
            .storage()
            .reserve(rank_storage)
            .map_err(|stop| CheckedNodeComparisonError::Budget(stop.into()))?;
        let mut ranks = Vec::new();
        ranks.try_reserve_exact(ids.len()).map_err(|source| {
            CheckedNodeComparisonError::Allocation {
                requested: rank_bytes,
                source,
            }
        })?;
        ranks.resize(ids.len(), 0);
        let mut dense = 0;
        let mut previous = None;
        for position in ordered {
            let rank = index
                .rank_at(position, budget, locus())?
                .expect("each input identity has a native rank");
            if previous.is_some_and(|prior| prior != rank) {
                dense += 1;
            }
            ranks[position] = dense;
            previous = Some(rank);
        }
        Ok(NativeIdRanks { ranks, _held: held })
    })
    .map_err(|error| match error {
        CheckedNodeComparisonError::Budget(original) => NativeWireGraphError::Funding(original),
        CheckedNodeComparisonError::Allocation { requested, source } => {
            NativeWireGraphError::NativeAllocation { requested, source }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire_id::test_limits::{limits, limits_cancelled};
    use filament_contract_model::CheckedNativeTraversalBudget;
    use ix_trace_rs::trace;

    fn original_id() -> CheckedNodeId {
        CheckedNodeId {
            package: "native-input".into(),
            path: vec![
                CheckedNodePathSegment::Name("claim".into()),
                CheckedNodePathSegment::Name("Task".into()),
            ],
            ordinal: 0,
        }
    }

    #[trace("FR-940-AC-67", "FR-940-AC-76")]
    #[test]
    fn native_identity_rank_batch_preserves_order_and_equal_id_ranks() {
        let first = original_id();
        let equal = original_id();
        let mut later = original_id();
        later.ordinal = 1;
        let ids = [&later, &first, &equal];
        let (bounds, storage) = limits();
        let ranks = rank_node_ids_native(
            &ids,
            &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
        )
        .expect("the native identity table admits the small batch");

        assert_eq!(ranks.rank_at(1), ranks.rank_at(2));
        assert!(ranks.rank_at(1) < ranks.rank_at(0));
        for (left_at, left) in ids.iter().enumerate() {
            for (right_at, right) in ids.iter().enumerate() {
                let (bounds, storage) = limits();
                let order = compare_node_ids_native(
                    left,
                    right,
                    &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
                )
                .expect("the pairwise native comparison admits the small fixture");
                assert_eq!(
                    ranks
                        .rank_at(left_at)
                        .expect("left identity has a rank")
                        .cmp(&ranks.rank_at(right_at).expect("right identity has a rank")),
                    order
                );
            }
        }
    }

    #[trace("FR-940-AC-67", "FR-940-AC-76")]
    #[test]
    fn original_held_constructor_preserves_pre_call_cancellation() {
        let id = original_id();
        let (bounds, storage) = limits_cancelled(CancelCause::Deadline);
        let result = Native::new(&mut CheckedNativeTraversalBudget::new(&bounds, &storage))
            .and_then(|mut native| native.resolve_held(&id, HeldIn::Document { keys: &[] }, 0));
        assert!(matches!(
            result,
            Err(NativeWireGraphError::Funding(Stop::Cancelled {
                cause: CancelCause::Deadline
            }))
        ));
        assert_eq!(storage.live(), 0);
    }
}

#[cfg(test)]
mod ordered_index_tests;
