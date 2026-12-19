// SPDX-License-Identifier: AGPL-3.0-or-later
//! The canonical structural codec borrowed by native input preparation.

use super::preparation::{GraphProvision, RowProvision};
use super::*;
use core::mem::size_of;
use filament_contract_model::{
    with_checked_node_order, CheckedNodeComparisonError, CheckedTraversalBudget,
    NativeJoinLocusSource,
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
    fn work_units(&mut self, _units: u128) -> Result<(), Self::Error> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use filament_contract_model::{CheckedNativeTraversalBudget, CheckedTraversalBudgetError};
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
    fn original_held_constructor_prepays_exact_boundary_and_one_below() {
        let id = original_id();
        let work = 1 + 5 * id.path.len() as u64;
        for bound in [work, work - 1] {
            let cancel = Cancel::new();
            let mut original = NativeJoinBudget::new(bound, 1000);
            let result = Native {
                budget: &mut CheckedNativeTraversalBudget::new(&mut original, &cancel),
            }
            .resolve_held(&id, HeldIn::Document { keys: &[] }, 0);
            if bound == work {
                assert_eq!(result.unwrap(), id);
                assert_eq!(original.consumed().work, work);
            } else {
                let Err(NativeWireGraphError::Funding(CheckedTraversalBudgetError::Exhausted {
                    denied,
                    bound: actual_bound,
                    paid,
                    ..
                })) = result
                else {
                    panic!("the whole original constructor must be denied before its unpaid call");
                };
                assert_eq!(actual_bound, bound);
                assert_eq!(denied.amount, u128::from(work));
                assert_eq!(paid.work, 0);
                assert_eq!(original.consumed().work, 0);
            }
        }
    }

    #[trace("FR-940-AC-67", "FR-940-AC-76")]
    #[test]
    fn original_held_constructor_preserves_pre_call_cancellation() {
        let id = original_id();
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let mut original = NativeJoinBudget::new(1000, 1000);
        let result = Native {
            budget: &mut CheckedNativeTraversalBudget::new(&mut original, &cancel),
        }
        .resolve_held(&id, HeldIn::Document { keys: &[] }, 0);
        assert!(matches!(
            result,
            Err(NativeWireGraphError::Funding(
                CheckedTraversalBudgetError::Cancelled {
                    cause: CancelCause::Deadline,
                    ..
                }
            ))
        ));
        assert_eq!(original.consumed().work, 0);
        assert_eq!(original.consumed().storage, 0);
    }
}

#[cfg(test)]
mod ordered_index_tests;
