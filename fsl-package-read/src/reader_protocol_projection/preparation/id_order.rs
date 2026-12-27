// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rows ordered by a node identity, so a caller finds a row without a scan.

use std::cell::RefCell;
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::ops::Range;

use filament_contract_model::{
    AdmissionBinding, CheckedNodeId, CheckedNodePathSegment, CheckedPackageV2,
    CheckedSemanticNodeV2,
};
use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use super::super::BuildError;
use super::map_funding::MapFunding;
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::introduced_binders::BinderBudget;
use crate::wire_id::WireGraphPreparationError;

/// Row positions, with the storage reserved for them.
pub(crate) struct Positions {
    rows: Vec<usize>,
    _held: Option<StorageLease>,
}

impl Positions {
    /// Room for `rows` positions, reserved from `storage` before allocation.
    #[implements("NFR-011-AC-5")]
    fn leased(rows: usize, storage: &StorageBudget) -> Result<Self, Stop> {
        let bytes = rows.saturating_mul(std::mem::size_of::<usize>());
        let held = storage.reserve(bytes as u64)?;
        let mut positions = Vec::new();
        positions.try_reserve_exact(rows).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: bytes,
            })
        })?;
        Ok(Self {
            rows: positions,
            _held: Some(held),
        })
    }
}

/// The comparisons and storage of an [`IdOrder`], under its caller's bounds.
pub(crate) trait OrderFunding {
    type Error;
    /// Poll or charge one ordering comparison.
    fn work(&mut self) -> Result<(), Self::Error>;
    /// Compare two ids in the native identity order.
    fn compare(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error>;
    /// Room for `rows` row positions.
    fn positions(&mut self, rows: usize) -> Result<Positions, Self::Error>;
}

impl OrderFunding for InputPreparation<'_> {
    type Error = InputPreparationFailure;
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn work(&mut self) -> Result<(), Self::Error> {
        Ok(self.poll()?)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn compare(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error> {
        self.poll()?;
        Ok(crate::wire_id::compare_node_ids_native(left, right, self)?)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-39")]
    fn positions(&mut self, rows: usize) -> Result<Positions, Self::Error> {
        Ok(Positions::leased(rows, self.storage_owner())?)
    }
}

/// A binder budget's comparisons and storage.
pub(super) struct Budgeted<'b>(pub(super) &'b mut dyn BinderBudget);

impl OrderFunding for Budgeted<'_> {
    type Error = WireGraphPreparationError;
    #[implements("NFR-011-AC-5")]
    fn work(&mut self) -> Result<(), Self::Error> {
        Ok(self.0.step()?)
    }
    #[implements("NFR-011-AC-5")]
    fn compare(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error> {
        self.0.step()?;
        super::compare_node_ids(left, right, &mut *self.0)
    }
    #[implements("NFR-011-AC-5")]
    fn positions(&mut self, rows: usize) -> Result<Positions, Self::Error> {
        Ok(Positions::leased(rows, self.0.storage())?)
    }
}

/// The ordinary reader compares and allocates without admission.
impl OrderFunding for Option<MapFunding<'_>> {
    type Error = BuildError;
    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    fn work(&mut self) -> Result<(), Self::Error> {
        if let Some(caller) = *self {
            caller.work(1)?;
        }
        Ok(())
    }
    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    fn compare(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error> {
        match *self {
            Some(caller) => {
                caller.work(1)?;
                caller.compare(left, right)
            }
            None => Ok(left.cmp(right)),
        }
    }
    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    fn positions(&mut self, rows: usize) -> Result<Positions, Self::Error> {
        match *self {
            Some(caller) => Positions::leased(rows, caller.storage_budget())
                .map_err(|stop| caller.codec_failure(stop.into())),
            None => Ok(Positions {
                rows: Vec::with_capacity(rows),
                _held: None,
            }),
        }
    }
}

/// The positions of some rows in ascending order of the id each row holds.
/// Rows with equal ids keep their row order. Every read passes the same
/// `id_at` the order was built with.
pub(crate) struct IdOrder(Positions);

#[implements("NFR-011-AC-5", "FR-752-AC-26")]
fn compare_rank_rows<F: OrderFunding + ?Sized>(
    rows: &[usize],
    left: usize,
    right: usize,
    rank_at: &impl Fn(usize) -> usize,
    funding: &mut F,
) -> Result<Ordering, F::Error> {
    funding.work()?;
    let left_row = rows[left];
    let right_row = rows[right];
    Ok((rank_at(left_row), left_row).cmp(&(rank_at(right_row), right_row)))
}

#[implements("NFR-011-AC-5", "FR-752-AC-26")]
fn sift_rank_heap<F: OrderFunding + ?Sized>(
    rows: &mut [usize],
    mut root: usize,
    end: usize,
    rank_at: &impl Fn(usize) -> usize,
    funding: &mut F,
) -> Result<(), F::Error> {
    loop {
        let left = root * 2 + 1;
        if left >= end {
            return Ok(());
        }
        let right = left + 1;
        let child =
            if right < end && compare_rank_rows(rows, left, right, rank_at, funding)?.is_lt() {
                right
            } else {
                left
            };
        if compare_rank_rows(rows, root, child, rank_at, funding)?.is_lt() {
            rows.swap(root, child);
            root = child;
        } else {
            return Ok(());
        }
    }
}

#[implements("NFR-011-AC-5", "FR-752-AC-26")]
fn sort_rows_by_rank<F: OrderFunding + ?Sized>(
    rows: &mut [usize],
    rank_at: &impl Fn(usize) -> usize,
    funding: &mut F,
) -> Result<(), F::Error> {
    let len = rows.len();
    for root in (0..len / 2).rev() {
        sift_rank_heap(rows, root, len, rank_at, funding)?;
    }
    for end in (1..len).rev() {
        rows.swap(0, end);
        sift_rank_heap(rows, 0, end, rank_at, funding)?;
    }
    Ok(())
}

impl IdOrder {
    /// Order rows by ranks already produced by the native identity table.
    /// Ties retain input row order, matching [`Self::new`].
    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    pub(crate) fn new_by_rank<F: OrderFunding + ?Sized>(
        len: usize,
        rank_at: impl Fn(usize) -> usize,
        funding: &mut F,
    ) -> Result<Self, F::Error> {
        let mut ordered = funding.positions(len)?;
        ordered.rows.extend(0..len);
        sort_rows_by_rank(&mut ordered.rows, &rank_at, funding)?;
        Ok(Self(ordered))
    }

    /// Order `len` rows by the id `id_at` gives each. Rows already in order
    /// cost one comparison each.
    #[implements("NFR-011-AC-5")]
    pub(crate) fn new<'r, F: OrderFunding + ?Sized>(
        len: usize,
        id_at: impl Fn(usize) -> &'r CheckedNodeId,
        funding: &mut F,
    ) -> Result<Self, F::Error> {
        let mut ordered = funding.positions(len)?;
        ordered.rows.extend(0..len);
        let mut merged = funding.positions(len)?;
        let mut width = 1;
        while width < len {
            let rows = &ordered.rows;
            merged.rows.clear();
            let mut start = 0;
            while start < len {
                let middle = start.saturating_add(width).min(len);
                let end = middle.saturating_add(width).min(len);
                let (mut left, mut right) = (start, middle);
                let crossed = middle < end
                    && funding
                        .compare(id_at(rows[middle - 1]), id_at(rows[middle]))?
                        .is_gt();
                while crossed && left < middle && right < end {
                    if funding
                        .compare(id_at(rows[left]), id_at(rows[right]))?
                        .is_gt()
                    {
                        merged.rows.push(rows[right]);
                        right += 1;
                    } else {
                        merged.rows.push(rows[left]);
                        left += 1;
                    }
                }
                merged.rows.extend_from_slice(&rows[left..middle]);
                merged.rows.extend_from_slice(&rows[right..end]);
                start = end;
            }
            std::mem::swap(&mut ordered, &mut merged);
            width = width.saturating_mul(2);
        }
        Ok(Self(ordered))
    }

    /// The places in this order of the rows that hold `id`, in row order.
    #[implements("NFR-011-AC-5")]
    pub(crate) fn group<'r, F: OrderFunding + ?Sized>(
        &self,
        id: &CheckedNodeId,
        id_at: impl Fn(usize) -> &'r CheckedNodeId,
        funding: &mut F,
    ) -> Result<Range<usize>, F::Error> {
        let start = self.bound(0, id, &id_at, funding, Ordering::is_lt)?;
        let end = self.bound(start, id, &id_at, funding, Ordering::is_le)?;
        Ok(start..end)
    }

    /// The positions whose precomputed scalar identity rank equals `rank`.
    /// Every binary-search comparison is still polled by the original caller.
    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    pub(crate) fn group_rank<E>(
        &self,
        rank: usize,
        rank_at: impl Fn(usize) -> usize,
        mut work: impl FnMut() -> Result<(), E>,
    ) -> Result<Range<usize>, E> {
        let start = self.bound_rank(0, rank, &rank_at, &mut work, Ordering::is_lt)?;
        let end = self.bound_rank(start, rank, &rank_at, &mut work, Ordering::is_le)?;
        Ok(start..end)
    }

    #[implements("NFR-011-AC-5", "FR-752-AC-26")]
    fn bound_rank<E>(
        &self,
        from: usize,
        rank: usize,
        rank_at: &impl Fn(usize) -> usize,
        work: &mut impl FnMut() -> Result<(), E>,
        before: fn(Ordering) -> bool,
    ) -> Result<usize, E> {
        let (mut low, mut high) = (from, self.0.rows.len());
        while low < high {
            work()?;
            let middle = low + (high - low) / 2;
            if before(rank_at(self.0.rows[middle]).cmp(&rank)) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok(low)
    }

    /// The first place at or after `from` whose id does not compare to `id`
    /// as `before` accepts.
    #[implements("NFR-011-AC-5")]
    fn bound<'r, F: OrderFunding + ?Sized>(
        &self,
        from: usize,
        id: &CheckedNodeId,
        id_at: &impl Fn(usize) -> &'r CheckedNodeId,
        funding: &mut F,
        before: fn(Ordering) -> bool,
    ) -> Result<usize, F::Error> {
        let (mut low, mut high) = (from, self.0.rows.len());
        while low < high {
            let middle = low + (high - low) / 2;
            if before(funding.compare(id_at(self.0.rows[middle]), id)?) {
                low = middle + 1;
            } else {
                high = middle;
            }
        }
        Ok(low)
    }

    /// The row at `place`.
    pub(crate) fn row(&self, place: usize) -> usize {
        self.0.rows[place]
    }
}

/// The node order of each package a preparation has looked a node up in,
/// built at the first lookup and kept while the preparation lives.
#[derive(Default)]
pub(crate) struct NodeOrders(RefCell<Vec<(AdmissionBinding, IdOrder)>>);

impl NodeOrders {
    /// The graph position of the node `id` names in `package`; the last one
    /// when several nodes share the id.
    #[implements("NFR-011-AC-5", "FR-940-AC-67", "FR-940-AC-39")]
    pub(crate) fn position<F: OrderFunding + ?Sized>(
        &self,
        package: &CheckedPackageV2,
        id: &CheckedNodeId,
        funding: &mut F,
    ) -> Result<Option<usize>, F::Error> {
        let nodes = &package.resolved_graph().nodes;
        let id_at = |row: usize| &nodes[row].node_id;
        let mut orders = self.0.borrow_mut();
        let held = match orders
            .iter()
            .position(|(binding, _)| package.retains(binding))
        {
            Some(held) => held,
            None => {
                let order = IdOrder::new(nodes.len(), id_at, funding)?;
                orders.push((package.admission_binding(), order));
                orders.len() - 1
            }
        };
        let order = &orders[held].1;
        let mut places = order.group(id, id_at, funding)?;
        Ok(places.next_back().map(|place| order.row(place)))
    }

    /// The node [`Self::position`] finds.
    #[implements("NFR-011-AC-5", "FR-940-AC-67", "FR-940-AC-39")]
    pub(crate) fn node<'p, F: OrderFunding + ?Sized>(
        &self,
        package: &'p CheckedPackageV2,
        id: &CheckedNodeId,
        funding: &mut F,
    ) -> Result<Option<&'p CheckedSemanticNodeV2>, F::Error> {
        let position = self.position(package, id, funding)?;
        Ok(position.map(|position| &package.resolved_graph().nodes[position]))
    }
}

/// Whether `id` holds no nested node identity. Comparing such an id with any
/// other allocates nothing, so an ordered table may be read by it without
/// funding a comparison.
#[implements("NFR-011-AC-5")]
pub(in crate::reader_protocol_projection) fn is_flat(id: &CheckedNodeId) -> bool {
    !id.path
        .iter()
        .any(|segment| matches!(segment, CheckedNodePathSegment::Node(_)))
}

/// The value `table` holds for `id`: read directly for a flat id, and found by
/// comparing each key through `same` for a nested one. A direct read polls
/// nothing, so a bounded caller observes its bounds before the call.
#[implements("NFR-011-AC-5")]
pub(in crate::reader_protocol_projection) fn table_value<'t, V, E>(
    table: &'t BTreeMap<CheckedNodeId, V>,
    id: &CheckedNodeId,
    mut same: impl FnMut(&CheckedNodeId) -> Result<bool, E>,
) -> Result<Option<&'t V>, E> {
    if is_flat(id) {
        return Ok(table.get(id));
    }
    for (key, value) in table {
        if same(key)? {
            return Ok(Some(value));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests;
