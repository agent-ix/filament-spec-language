// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-funded siblings of the original structural graph constructors.

use ix_trace_rs::implements;

use super::*;
use crate::native_row::NativeLedger;
use filament_exact::{NodePathIter, Stop};

use std::cmp::Ordering;
use std::collections::{HashSet, TryReserveError};

use filament_contract_model::{
    with_checked_node_order, CheckedNodeComparisonError, CheckedTraversalBudget, NativeJoinLocus,
    NativeJoinLocusSource,
};

use fsl_foundation::node_identity::{project_node_key, NodeIdentitySink};

/// The caller's bounds and storage owner, lent to the native traversals; a
/// stop of either is returned as [`WireGraphPreparationError::Stopped`].
struct Admission<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
}

impl<'a> Admission<'a> {
    fn of<B: CheckedTraversalBudget + ?Sized>(budget: &'a B) -> Self {
        Self {
            bounds: budget.bounds(),
            storage: budget.storage(),
        }
    }
}

impl CheckedTraversalBudget for Admission<'_> {
    type Error = WireGraphPreparationError;
    fn bounds(&self) -> &filament_exact::Bounds {
        self.bounds
    }
    fn storage(&self) -> &filament_exact::StorageBudget {
        self.storage
    }
}

/// Compare exactly these original IDs through the SDK's native continuation
/// machine. The two borrowed inputs are known before entering the rank factory;
/// only their Ordering escapes. No rank is exposed or used as a node identity.
/// This also admits nested native comparison scratch before its actual growth.
///
/// # Errors
/// The caller's unchanged first admission marker, unrepresentable work/storage
/// length, or the original native continuation allocation request and failure.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
pub fn compare_node_ids_with<B: CheckedTraversalBudget + ?Sized>(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut B,
) -> Result<Ordering, WireGraphPreparationError> {
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "reader_preparation",
    };
    let ids = [left, right];
    let mut admission = Admission::of(&*budget);
    with_checked_node_order(&ids, &mut admission, locus, |index, budget| {
        let left = index
            .rank_at(0, budget, locus)?
            .expect("the first of two original inputs has a native rank");
        let right = index
            .rank_at(1, budget, locus)?
            .expect("the second of two original inputs has a native rank");
        Ok(left.cmp(&right))
    })
    .map_err(|error| match error {
        CheckedNodeComparisonError::Budget(original) => original,
        CheckedNodeComparisonError::Allocation { requested, source } => {
            WireGraphPreparationError::NativeAllocation { requested, source }
        }
    })
}

/// Visit original borrowed reference targets through the SDK's bounded
/// selected/reference machine, including specialized and nominal bodies.
/// The visitor receives the same caller; no intermediate reference Vec, ID
/// clone, replacement traversal or allowance is constructed by this wrapper.
///
/// # Errors
/// The unchanged callback/admission error or original native allocation
/// carrier, including the native owner's declared overflow representation.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
pub fn visit_node_references_with<'term>(
    term: &'term filament_contract_model::CheckedTerm,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    visitor: &mut impl FnMut(&'term CheckedNodeId) -> Result<(), Stop>,
) -> Result<(), filament_contract_model::CheckedReferenceTraversalError<Stop>> {
    term.visit_reference_targets_bounded(bounds, storage, visitor)
}

/// Original graph-conversion and storage failures under an explicit caller.
/// `Stopped` carries the first original stop of that caller's bounds or storage
/// owner. No allowance or cancellation token is minted.
#[derive(Debug, thiserror::Error)]
pub enum WireGraphPreparationError {
    /// The caller's bounds, cancellation or storage owner stopped the operation.
    #[error("wire graph preparation stopped: {0:?}")]
    Stopped(Stop),
    /// The paid native Vec/String/HashMap reservation failed. Preserve the
    /// original TryReserveError; HashMap exposes no portable bucket byte size.
    #[error(transparent)]
    Allocation(#[from] TryReserveError),
    /// An original native traversal reported its whole continuation request.
    /// Unlike a local HashMap reservation, the native owner exposes this size.
    #[error("native preparation allocation of {requested} bytes failed")]
    NativeAllocation {
        /// Original native request, not a logical retained-byte conversion.
        requested: usize,
        /// Original native allocator failure.
        source: TryReserveError,
    },
    /// The original charged reference walk's native allocation failure.
    /// Budget failures are returned directly, so this native carrier's caller
    /// type is uninhabited and needs no box/allocation on a stopped path.
    #[error(transparent)]
    References(filament_contract_model::CheckedReferenceTraversalError<core::convert::Infallible>),
    /// Original body-cursor semantic or physical allocation failure. Caller
    /// budget errors are returned directly and never wrapped with a new cause.
    #[error(transparent)]
    Body(filament_contract_model::CheckedBodyLocationCursorError<core::convert::Infallible>),
    /// The original native integer/unit copy allocation refusal.
    #[error(transparent)]
    Integer(filament_exact::IntegerError),
    /// Original native Text payload validation or storage failure.
    #[error(transparent)]
    TextPayload(filament_exact::TextPayloadError),
    /// Original native Text normalization buffer failure.
    #[error(transparent)]
    TextStorage(filament_exact::TextReservationError),
    /// Original funded field-owner semantic/allocation failure. Its caller
    /// marker is returned directly, retaining the original first stop.
    #[error(transparent)]
    Fields(filament_contract_model::CheckedModelFieldReadError<core::convert::Infallible>),
    /// A requested logical storage/work size cannot be represented.
    #[error("wire graph preparation size overflow")]
    SizeOverflow,
    /// The unchanged original structural graph refusal.
    #[error(transparent)]
    Wire(#[from] WireIdError),
}

impl From<Stop> for WireGraphPreparationError {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => {
                Self::Wire(WireIdError::Key(error))
            }
            stop => Self::Stopped(stop),
        }
    }
}

pub(super) trait GraphProvision: KeyWork {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn held_copy(
        &mut self,
        id: &CheckedNodeId,
        admitted_node_count: usize,
    ) -> Result<(), Self::Error> {
        // IR's original rebuild_held_id is indivisible: setup + at most five
        // primitive operations per path segment (classify, bounds/index lookup,
        // shared handle, push, refusal branch). Graph operands use indexed get,
        // so the admitted-node-count coefficient is zero: 1 + 5*L + 0*N.
        // The caller polls before and after; there is no interior native poll.
        let path_length = id.path.len() as u128;
        let _admitted_node_count = admitted_node_count;
        self.steps(0)?;
        self.steps(1 + 5 * path_length)?;
        self.retain(2 + 2 * path_length)
    }
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn resolve_held(
        &mut self,
        id: &CheckedNodeId,
        held: HeldIn<'_>,
        admitted_node_count: usize,
    ) -> Result<CheckedNodeId, Self::Error> {
        self.held_copy(id, admitted_node_count)?;
        let resolved = resolve_held_id(id, held)
            .map_err(|refusal| held_error(id, refusal, admitted_node_count, None));
        let after = self.steps(0);
        match resolved {
            Err(original) => Err(original.into()),
            Ok(resolved) => {
                after?;
                Ok(resolved)
            }
        }
    }
    fn id_reference(&mut self, id: &Arc<CheckedNodeId>) -> Result<Arc<CheckedNodeId>, Self::Error>;
    fn root(&mut self) -> Result<(), Self::Error>;
    fn position(&mut self, position: usize) -> Result<u64, Self::Error>;
    fn reference(&mut self, key: &NodeKey) -> Result<NodeKey, Self::Error>;
    fn add_index(
        &mut self,
        index: &mut GraphIndex,
        _ordered_index: &mut Vec<(NodeKey, u64)>,
        key: &NodeKey,
        position: u64,
    ) -> Result<(), Self::Error>;
}

pub(super) trait RowProvision: GraphProvision {
    fn compare_ids(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error>;

    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn copy_id(&mut self, id: &CheckedNodeId) -> Result<CheckedNodeId, Self::Error> {
        let package = self.shared_text(&id.package)?;
        let mut path = Vec::new();
        for segment in &id.path {
            self.work()?;
            self.room(&mut path)?;
            path.push(match segment {
                CheckedNodePathSegment::Name(text) => {
                    CheckedNodePathSegment::Name(self.shared_text(text)?)
                }
                CheckedNodePathSegment::Node(node) => {
                    CheckedNodePathSegment::Node(self.id_reference(node)?)
                }
                CheckedNodePathSegment::Index(index) => CheckedNodePathSegment::Index(*index),
                CheckedNodePathSegment::Operand(slot) => CheckedNodePathSegment::Operand(*slot),
                CheckedNodePathSegment::Dependency { package, node } => {
                    CheckedNodePathSegment::Dependency {
                        package: self.shared_text(package)?,
                        node: *node,
                    }
                }
            });
        }
        Ok(CheckedNodeId {
            package,
            path,
            ordinal: id.ordinal,
        })
    }

    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn copy_row(
        &mut self,
        row: &[CheckedOperandEntry],
    ) -> Result<Vec<CheckedOperandEntry>, Self::Error> {
        let mut result = Vec::new();
        for entry in row {
            self.work()?;
            self.room(&mut result)?;
            result.push(match entry {
                CheckedOperandEntry::Node(index) => CheckedOperandEntry::Node(*index),
                CheckedOperandEntry::Dependency(CheckedDependencyOperand { package, node }) => {
                    CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                        package: self.shared_text(package)?,
                        node: *node,
                    })
                }
            });
        }
        Ok(result)
    }
}

impl RowProvision for CallerKey<'_> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn compare_ids(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error> {
        #[cfg(test)]
        {
            self.slot_comparisons += 1;
        }
        compare_node_ids_with(left, right, &mut self.ledger)
    }
}

impl GraphProvision for BoundedKey<'_> {
    fn id_reference(&mut self, id: &Arc<CheckedNodeId>) -> Result<Arc<CheckedNodeId>, Self::Error> {
        Ok(Arc::clone(id))
    }
    #[implements("FR-226-AC-13")]
    fn root(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn position(&mut self, position: usize) -> Result<u64, Self::Error> {
        Ok(position as u64)
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self, key: &NodeKey) -> Result<NodeKey, Self::Error> {
        Ok(key.clone())
    }
    #[implements("FR-226-AC-13")]
    fn add_index(
        &mut self,
        index: &mut GraphIndex,
        _ordered_index: &mut Vec<(NodeKey, u64)>,
        key: &NodeKey,
        position: u64,
    ) -> Result<(), Self::Error> {
        graph_index_insert_unmetered(index, key, position);
        Ok(())
    }
}

/// The shared original post-order constructor, cycle checks and native
/// held-ID validation. Local wrapper storage uses the selected provision.
#[implements("FR-226-AC-13")]
fn build<'a, P: GraphProvision>(
    ids: impl IntoIterator<Item = &'a CheckedNodeId>,
    provision: &mut P,
) -> Result<WireGraph, P::Error> {
    build_with_indices(ids, provision, indices)
}

#[implements("FR-226-AC-13")]
fn build_with_indices<'a, P: GraphProvision>(
    ids: impl IntoIterator<Item = &'a CheckedNodeId>,
    provision: &mut P,
    mut enumerate: impl FnMut(&'a CheckedNodeId, &mut P) -> Result<Vec<u64>, P::Error>,
) -> Result<WireGraph, P::Error> {
    provision.root()?;
    let mut borrowed = Vec::new();
    for id in ids {
        provision.work()?;
        provision.room(&mut borrowed)?;
        borrowed.push(id);
    }
    let ids = borrowed;
    let len = ids.len();
    let position = |index: u64| {
        usize::try_from(index)
            .ok()
            .filter(|at| *at < len)
            .ok_or(WireIdError::IndexOutOfRange { index, len })
    };
    let pending_id = Arc::new(CheckedNodeId {
        package: "".into(),
        path: Vec::new(),
        ordinal: 0,
    });
    let mut resolved = Vec::new();
    let mut cache = StructuralKeys::default();
    let mut keys: Vec<Option<NodeKey>> = Vec::new();
    let mut open = Vec::new();
    for _ in 0..len {
        provision.work()?;
        provision.room(&mut keys)?;
        keys.push(None);
        let pending = provision.id_reference(&pending_id)?;
        provision.room(&mut resolved)?;
        resolved.push(pending);
        provision.room(&mut open)?;
        open.push(false);
    }
    for root in 0..len {
        provision.work()?;
        if keys[root].is_some() {
            continue;
        }
        open[root] = true;
        let operands = enumerate(ids[root], provision)?;
        let mut stack = Vec::new();
        provision.room(&mut stack)?;
        stack.push((root, operands, 0_usize));
        while let Some((node, operands, next)) = stack.last_mut() {
            provision.work()?;
            let node = *node;
            if let Some(&operand) = operands.get(*next) {
                *next += 1;
                let at = position(operand)?;
                if keys[at].is_some() {
                    continue;
                }
                if open[at] {
                    return Err(WireIdError::Cycle { node: at }.into());
                }
                open[at] = true;
                let operands = enumerate(ids[at], provision)?;
                provision.room(&mut stack)?;
                stack.push((at, operands, 0));
                continue;
            }
            let held =
                provision.resolve_held(ids[node], HeldIn::Document { keys: &resolved }, len)?;
            let key = cache.key_with(&held, provision)?;
            resolved[node] = Arc::new(held);
            keys[node] = Some(key);
            open[node] = false;
            stack.pop();
        }
    }
    let mut finished = Vec::new();
    let mut index = HashMap::new();
    let mut ordered_index = Vec::new();
    for key in keys.into_iter().flatten() {
        provision.work()?;
        let position = provision.position(finished.len())?;
        provision.add_index(&mut index, &mut ordered_index, &key, position)?;
        provision.room(&mut finished)?;
        finished.push(key);
    }
    Ok(WireGraph {
        admission: None,
        keys: finished,
        resolved,
        index,
        ordered_index,
        slots: SlotIndex::default(),
        rows: Vec::new(),
    })
}

#[implements("FR-226-AC-13", "FR-356-AC-5")]
pub(super) fn new_bounded<'a>(
    ids: impl IntoIterator<Item = &'a CheckedNodeId>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<WireGraph, WireIdError> {
    let mut index_free = HashSet::new();
    build_with_indices(ids, &mut BoundedKey { bounds, storage }, |id, provision| {
        indices_with_empty_memo(id, &mut index_free, provision)
    })
}

/// A completed subtree that emitted no indices can be skipped on later visits.
/// Borrowed roots and their immutable Arc operands keep these addresses live
/// throughout one constructor call. This proves absence, not ID validity.
#[implements("FR-356-AC-5")]
fn indices_with_empty_memo<P: KeyWork>(
    id: &CheckedNodeId,
    index_free: &mut HashSet<*const CheckedNodeId>,
    provision: &mut P,
) -> Result<Vec<u64>, P::Error> {
    let mut found = Vec::new();
    if index_free.contains(&std::ptr::from_ref(id)) {
        return Ok(found);
    }
    let mut pending = vec![(id, id.path.iter(), 0)];
    while let Some((current, segments, entered)) = pending.last_mut() {
        provision.work()?;
        match segments.next() {
            Some(CheckedNodePathSegment::Index(index)) => found.push(*index),
            Some(CheckedNodePathSegment::Node(nested)) => {
                if !index_free.contains(&std::ptr::from_ref(nested.as_ref())) {
                    pending.push((nested.as_ref(), nested.path.iter(), found.len()));
                }
            }
            Some(
                CheckedNodePathSegment::Name(_)
                | CheckedNodePathSegment::Operand(_)
                | CheckedNodePathSegment::Dependency { .. },
            ) => {}
            None => {
                if *entered == found.len() {
                    index_free.insert(std::ptr::from_ref(*current));
                }
                pending.pop();
            }
        }
    }
    Ok(found)
}

#[implements("FR-226-AC-13")]
#[cfg(test)]
#[allow(
    dead_code,
    reason = "used by the wire ID index-segment stress test through the parent module"
)]
pub(super) fn index_segments_unmetered(
    id: &CheckedNodeId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Vec<u64> {
    indices(id, &mut BoundedKey { bounds, storage })
        .expect("index enumeration makes no fallible conversion under test limits")
}

#[implements("FR-226-AC-13")]
fn indices<P: KeyWork>(id: &CheckedNodeId, provision: &mut P) -> Result<Vec<u64>, P::Error> {
    let mut found = Vec::new();
    let mut pending = Vec::new();
    provision.room(&mut pending)?;
    pending.push(id.path.iter());
    while let Some(segments) = pending.last_mut() {
        provision.work()?;
        match segments.next() {
            Some(CheckedNodePathSegment::Index(index)) => {
                provision.room(&mut found)?;
                found.push(*index);
            }
            Some(CheckedNodePathSegment::Node(nested)) => {
                provision.room(&mut pending)?;
                pending.push(nested.path.iter());
            }
            Some(
                CheckedNodePathSegment::Name(_)
                | CheckedNodePathSegment::Operand(_)
                | CheckedNodePathSegment::Dependency { .. },
            ) => {}
            None => {
                pending.pop();
            }
        }
    }
    Ok(found)
}

struct CallerKey<'a> {
    ledger: NativeLedger<'a>,
    #[cfg(test)]
    room_growth: RoomGrowth,
    #[cfg(test)]
    slot_comparisons: usize,
}

#[cfg(test)]
#[derive(Clone, Copy)]
enum RoomGrowth {
    Geometric,
    ParentPerEntry,
}

impl<'a> CallerKey<'a> {
    fn of<B: CheckedTraversalBudget + ?Sized>(
        budget: &'a B,
    ) -> Result<Self, WireGraphPreparationError> {
        Ok(Self {
            ledger: NativeLedger::of(budget)?,
            #[cfg(test)]
            room_growth: RoomGrowth::ParentPerEntry,
            #[cfg(test)]
            slot_comparisons: 0,
        })
    }

    #[cfg(test)]
    fn with_geometric_room_growth<B: CheckedTraversalBudget + ?Sized>(
        budget: &'a B,
    ) -> Result<Self, WireGraphPreparationError> {
        Ok(Self {
            ledger: NativeLedger::of(budget)?,
            room_growth: RoomGrowth::Geometric,
            slot_comparisons: 0,
        })
    }
}

impl CallerKey<'_> {
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), WireGraphPreparationError> {
        Ok(self.ledger.reserve_bytes(bytes as u128)?)
    }
    #[implements("FR-226-AC-13")]
    fn work_amount(&mut self, _amount: usize) -> Result<(), WireGraphPreparationError> {
        Ok(self.ledger.poll()?)
    }
    #[implements("FR-226-AC-13")]
    fn compare_keys(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<Ordering, WireGraphPreparationError> {
        self.ledger.poll()?;
        Ok(left.cmp(right))
    }
}

impl KeyProvision for CallerKey<'_> {
    type Error = WireGraphPreparationError;
    #[implements("FR-226-AC-13")]
    fn work(&mut self) -> Result<(), Self::Error> {
        self.work_amount(1)
    }
    #[implements("FR-226-AC-13")]
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn steps(&mut self, _units: u128) -> Result<(), Self::Error> {
        Ok(self.ledger.poll()?)
    }
    #[implements("FR-226-AC-13")]
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        self.work()?;
        #[cfg(test)]
        if matches!(self.room_growth, RoomGrowth::Geometric) {
            if list.len() < list.capacity() {
                return Ok(());
            }
            let required = list.len().checked_add(1).ok_or(Self::Error::SizeOverflow)?;
            let grown = list.capacity().checked_mul(2).unwrap_or(required);
            let capacity = grown.max(required);
            let added = capacity
                .checked_sub(list.capacity())
                .ok_or(Self::Error::SizeOverflow)?;
            let bytes = added
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(Self::Error::SizeOverflow)?;
            self.storage(bytes)?;
            list.try_reserve_exact(capacity - list.len())?;
            return Ok(());
        }
        self.storage(std::mem::size_of::<T>())?;
        list.try_reserve_exact(1)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        self.work_amount(value.len())?;
        self.storage(value.len())?;
        let mut text = String::new();
        text.try_reserve_exact(value.len())?;
        text.push_str(value);
        Ok(text)
    }
    #[implements("FR-226-AC-13")]
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.work()?;
        self.storage(256)?;
        cache.by_operand.try_reserve(1)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        self.work_amount(package.len())?;
        for segment in &path {
            self.work()?;
            if let PathSegment::Text(text) = segment {
                self.work_amount(text.len())?;
            }
        }
        // The recipe's raw path Vec and Exact's final direct-path Vec are
        // distinct owned arrays. Package/text/child handles move into Exact:
        // their earlier text()/reference() charges are transferred, not paid
        // twice. The graph entry256 is distinct from this native node256.
        self.storage(256)?;
        self.storage(8)?;
        self.storage(
            path.len()
                .checked_mul(std::mem::size_of::<PathSegment>())
                .ok_or(Self::Error::SizeOverflow)?,
        )?;
        Ok(NodeKey::construct(
            package,
            path,
            ordinal,
            self.ledger.bounds(),
            self.ledger.owner(),
        )?)
    }
}

impl KeyWork for CallerKey<'_> {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        self.work()?;
        self.storage(8)?;
        Ok(Arc::clone(value))
    }
}

impl GraphProvision for CallerKey<'_> {
    fn id_reference(&mut self, id: &Arc<CheckedNodeId>) -> Result<Arc<CheckedNodeId>, Self::Error> {
        self.work()?;
        self.storage(8)?;
        Ok(Arc::clone(id))
    }

    #[implements("FR-226-AC-13")]
    fn root(&mut self) -> Result<(), Self::Error> {
        self.storage(256)
    }
    #[implements("FR-226-AC-13")]
    fn position(&mut self, position: usize) -> Result<u64, Self::Error> {
        u64::try_from(position).map_err(|_| Self::Error::SizeOverflow)
    }
    #[implements("FR-226-AC-13")]
    fn reference(&mut self, key: &NodeKey) -> Result<NodeKey, Self::Error> {
        self.work()?;
        self.storage(8)?;
        Ok(key.clone())
    }
    #[implements("FR-226-AC-13")]
    fn add_index(
        &mut self,
        index: &mut GraphIndex,
        _ordered_index: &mut Vec<(NodeKey, u64)>,
        key: &NodeKey,
        position: u64,
    ) -> Result<(), Self::Error> {
        self.work()?;
        let hash = graph_index_hash(key);
        if let Some(bucket) = index.get_mut(&hash) {
            for entry in bucket.iter_mut() {
                if self.compare_keys(&entry.0, key)?.is_eq() {
                    self.work()?;
                    entry.1 = position;
                    return Ok(());
                }
            }
            let copy = self.reference(key)?;
            self.storage(256)?;
            self.room(bucket)?;
            bucket.push((copy, position));
            return Ok(());
        }
        let copy = self.reference(key)?;
        self.storage(256)?;
        let mut bucket = Vec::new();
        self.room(&mut bucket)?;
        bucket.push((copy, position));
        index.try_reserve(1)?;
        index.insert(hash, bucket);
        Ok(())
    }
}

fn comparison_profile_with<B: CheckedTraversalBudget + ?Sized>(
    key: &NodeKey,
    budget: &B,
) -> Result<(usize, usize), WireGraphPreparationError> {
    let mut sink = KeyComparison {
        ledger: NativeLedger::of(budget)?,
        structure: 0,
        text: 0,
        depth: 0,
    };
    project_node_key(key, &mut sink)?;
    let amount = sink
        .structure
        .checked_add(sink.text)
        .and_then(|total| sink.structure.checked_mul(total))
        .ok_or(WireGraphPreparationError::SizeOverflow)?;
    Ok((amount, sink.depth))
}

fn reserve_path_stack_slot<T>(stack: &mut Vec<T>) -> Result<(), TryReserveError> {
    stack.try_reserve(1)
}

struct KeyComparison<'a> {
    ledger: NativeLedger<'a>,
    structure: usize,
    text: usize,
    depth: usize,
}
impl NodeIdentitySink for KeyComparison<'_> {
    type Error = WireGraphPreparationError;
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.ledger.poll()?;
        self.structure = self
            .structure
            .checked_add(2)
            .ok_or(Self::Error::SizeOverflow)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn name(&mut self, _: &'static str) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        self.text = self
            .text
            .checked_add(value.len())
            .ok_or(Self::Error::SizeOverflow)?;
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn end_object(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<NodePathIter<'a>>,
        path: NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        self.depth = self.depth.max(
            stack
                .len()
                .checked_add(1)
                .ok_or(Self::Error::SizeOverflow)?,
        );
        self.ledger.poll()?;
        self.ledger
            .reserve_bytes(std::mem::size_of::<NodePathIter<'a>>() as u128)?;
        reserve_path_stack_slot(stack)?;
        stack.push(path);
        Ok(())
    }
}

impl WireGraph {
    /// Rebuild the original document graph with caller admission for local
    /// wrapper operations and structural-key construction.
    /// Graph/root entries use the FR-255 logical fixed-entry estimate (256),
    /// references eight bytes, vector entries their element size and text its
    /// UTF-8 length. Exact's constructor admits its own real fixed metadata and
    /// transferred path storage before growth; moved text is never billed twice.
    ///
    /// # Errors
    /// The unchanged structural refusal, native allocation or caller denial.
    #[implements("FR-226-AC-13")]
    pub fn try_new_with<'a>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        budget: &mut (impl CheckedTraversalBudget + ?Sized),
    ) -> Result<Self, WireGraphPreparationError> {
        build(ids, &mut CallerKey::of(&*budget)?)
    }
}

impl WireGraph {
    /// The original row-resolving constructor, borrowing admitted ids rather
    /// than first making an unadmitted `Vec<CheckedNodeId>`. Only new copies,
    /// native key references, map entries and working lists are charged.
    ///
    /// # Errors
    /// The original row-count/slot/cycle/key refusal, caller denial, allocator
    /// refusal or unrepresentable reservation. The caller's adapter preserves
    /// the original stop.
    #[implements("FR-226-AC-13")]
    pub fn try_with_operand_rows<'a>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        rows: &[Vec<CheckedOperandEntry>],
        budget: &mut (impl CheckedTraversalBudget + ?Sized),
    ) -> Result<Self, WireGraphPreparationError> {
        with_rows(ids, rows, &mut CallerKey::of(&*budget)?)
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-76")]
pub(super) fn with_rows<'a, P: RowProvision>(
    ids: impl IntoIterator<Item = &'a CheckedNodeId>,
    rows: &[Vec<CheckedOperandEntry>],
    provision: &mut P,
) -> Result<WireGraph, P::Error> {
    let mut borrowed = Vec::new();
    for id in ids {
        provision.work()?;
        provision.room(&mut borrowed)?;
        borrowed.push(id);
    }
    if borrowed.len() != rows.len() {
        return Err(WireIdError::OperandRowCount {
            nodes: borrowed.len(),
            rows: rows.len(),
        }
        .into());
    }
    let mut resolved = Vec::new();
    for (id, row) in borrowed.iter().zip(rows) {
        provision.work()?;
        let mut copy = provision.copy_id(id)?;
        resolve_slots_using(&mut copy, row, provision)?;
        provision.room(&mut resolved)?;
        resolved.push(copy);
    }
    let mut graph = build(resolved.iter(), provision)?;
    for row in rows {
        let row = provision.copy_row(row)?;
        provision.room(&mut graph.rows)?;
        graph.rows.push(row);
    }
    graph.slots = SlotIndex::Caller(Vec::new());
    for (position, id) in borrowed.into_iter().enumerate() {
        let mut holds_slot = false;
        for segment in &id.path {
            provision.work()?;
            if matches!(segment, CheckedNodePathSegment::Operand(_)) {
                holds_slot = true;
                break;
            }
        }
        if holds_slot {
            let SlotIndex::Caller(slots) = &mut graph.slots else {
                unreachable!("this constructor selected the caller-funded slot index");
            };
            let mut found = None;
            for (at, (candidate, _)) in slots.iter().enumerate() {
                provision.work()?;
                if provision.compare_ids(candidate, id)?.is_eq() {
                    found = Some(at);
                    break;
                }
            }
            if let Some(at) = found {
                slots[at].1 = None;
            } else {
                let copy = provision.copy_id(id)?;
                provision.retain(256)?;
                provision.room(slots)?;
                slots.push((copy, Some(position)));
            }
        }
    }
    Ok(graph)
}

/// Copy one original checked-ID link under this caller. Arc-held package,
/// names and nested IDs remain original shared payloads; only the new path
/// buffer and each new strong reference are admitted. No recursive ID clone
/// or structural normalization is performed.
///
/// # Errors
/// The original caller denial, vector reservation refusal or size overflow.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
pub fn try_clone_node_id_with(
    id: &CheckedNodeId,
    budget: &mut (impl CheckedTraversalBudget + ?Sized),
) -> Result<CheckedNodeId, WireGraphPreparationError> {
    let mut ledger = NativeLedger::of(&*budget)?;
    ledger.poll()?;
    ledger.reserve_bytes(8)?;
    let package = Arc::clone(&id.package);
    let mut path = Vec::new();
    for segment in &id.path {
        ledger.poll()?;
        ledger.reserve_bytes(std::mem::size_of::<CheckedNodePathSegment>() as u128)?;
        path.try_reserve_exact(1)?;
        path.push(match segment {
            CheckedNodePathSegment::Name(text) => {
                ledger.reserve_bytes(8)?;
                CheckedNodePathSegment::Name(Arc::clone(text))
            }
            CheckedNodePathSegment::Node(node) => {
                ledger.reserve_bytes(8)?;
                CheckedNodePathSegment::Node(Arc::clone(node))
            }
            CheckedNodePathSegment::Index(index) => CheckedNodePathSegment::Index(*index),
            CheckedNodePathSegment::Operand(slot) => CheckedNodePathSegment::Operand(*slot),
            CheckedNodePathSegment::Dependency { package, node } => {
                ledger.reserve_bytes(8)?;
                CheckedNodePathSegment::Dependency {
                    package: Arc::clone(package),
                    node: *node,
                }
            }
        });
    }
    Ok(CheckedNodeId {
        package,
        path,
        ordinal: id.ordinal,
    })
}

impl WireGraph {
    /// The original document-held key lookup and native held-ID validation,
    /// with local structural-key copies admitted by this same caller.
    ///
    /// # Errors
    /// The original graph/slot/key refusal or caller/native allocation stop.
    #[implements("FR-226-AC-13")]
    #[doc(hidden)]
    pub fn try_key_with(
        &self,
        id: &CheckedNodeId,
        budget: &mut (impl CheckedTraversalBudget + ?Sized),
    ) -> Result<NodeKey, WireGraphPreparationError> {
        self.key_with_provision(id, &mut CallerKey::of(&*budget)?)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    pub(super) fn key_with_provision<P: RowProvision>(
        &self,
        id: &CheckedNodeId,
        provision: &mut P,
    ) -> Result<NodeKey, P::Error> {
        provision.work()?;
        for (candidate, position) in self.slots.iter() {
            provision.work()?;
            if provision.compare_ids(candidate, id)?.is_eq() {
                if let Some(position) = position {
                    return provision.reference(&self.keys[*position]);
                }
                // Preserve the original ambiguous-slot fallback and refusal.
                break;
            }
        }
        let held = provision.resolve_held(
            id,
            HeldIn::Document {
                keys: &self.resolved,
            },
            self.resolved.len(),
        )?;
        self.key_of_held_using(id, &held, None, provision)
    }
}

/// Admit the original allocation-free native NodeKey comparison recipe for
/// every possible entry of an actual map operation. Identity inspection uses
/// the shared projection and admits its own traversal stack before growth.
/// This never admits CheckedNodeId's different, private Ord spill path.
///
/// # Errors
/// The caller's original admission refusal or actual traversal reservation.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
pub fn admit_node_key_comparisons_with(
    key: &NodeKey,
    entries: usize,
    budget: &mut (impl CheckedTraversalBudget + ?Sized),
) -> Result<(), WireGraphPreparationError> {
    if entries == 0 {
        return Ok(());
    }
    let (one, _) = comparison_profile_with(key, &*budget)?;
    one.checked_mul(entries)
        .ok_or(WireGraphPreparationError::SizeOverflow)?;
    Ok(budget.bounds().poll()?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire_id::test_limits::limits;
    use filament_contract_model::CheckedNativeTraversalBudget;
    use ix_trace_rs::trace;

    fn id(name: &str, tail: Vec<CheckedNodePathSegment>) -> CheckedNodeId {
        let mut path = vec![CheckedNodePathSegment::Name(Arc::from(name))];
        path.extend(tail);
        CheckedNodeId {
            package: Arc::from("paid-native-graph"),
            path,
            ordinal: 0,
        }
    }

    fn node(name: &str, children: Vec<NodeKey>) -> NodeKey {
        let (bounds, storage) = limits();
        let mut path = vec![PathSegment::Text(name.to_owned())];
        path.extend(children.into_iter().map(PathSegment::Node));
        NodeKey::construct("paid-native-graph".to_owned(), path, 0, &bounds, &storage)
            .expect("native expected identity")
    }

    #[test]
    fn deep_projection_stack_capacity_requests_grow_quadratically_not_cubically() {
        fn requested_profile_bytes(depth: usize) -> u64 {
            let mut key = node("leaf", Vec::new());
            for _ in 0..depth {
                key = node("nested", vec![key]);
            }

            let (bounds, storage) = limits();
            let budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
            let mut profile = None;
            let _ = allocation_counter::measure(|| {});
            let measured = allocation_counter::measure(|| {
                profile = Some(comparison_profile_with(&key, &budget));
            });
            profile
                .expect("profile ran")
                .expect("deep key profile succeeds");
            measured.bytes_total
        }

        let four_thousand_terms = u128::from(requested_profile_bytes(4_000)) * 4_000;
        let twelve_thousand_five_hundred_terms =
            u128::from(requested_profile_bytes(12_500)) * 12_500;

        println!(
            "projected requested stack bytes: 4,000 terms={four_thousand_terms}, 12,500 terms={twelve_thousand_five_hundred_terms}"
        );

        assert!(four_thousand_terms > 0);
        assert!(
            twelve_thousand_five_hundred_terms <= four_thousand_terms.saturating_mul(16),
            "12,500-term projected requests should stay near quadratic scaling: 4,000 terms requested {four_thousand_terms} bytes, 12,500 terms requested {twelve_thousand_five_hundred_terms} bytes"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn caller_room_growth_bounds_spare_capacity_for_projection_vectors() {
        for count in [500, 1_000, 4_000, 12_500, 25_000] {
            let base = id("projection", Vec::new());
            let key = node("projection", Vec::new());
            let slot_count = count / 20;
            let ids: Vec<_> = (0..count)
                .map(|index| {
                    let path = if index < slot_count {
                        vec![CheckedNodePathSegment::Operand(0)]
                    } else {
                        Vec::new()
                    };
                    id(&format!("projection-{index}"), path)
                })
                .collect();
            let rows: Vec<Vec<CheckedOperandEntry>> = (0..count)
                .map(|index| {
                    if index < slot_count {
                        vec![CheckedOperandEntry::Node(
                            u64::try_from(slot_count + index).expect("fixture row index fits"),
                        )]
                    } else {
                        Vec::new()
                    }
                })
                .collect();
            for (label, geometric_room) in [("parent", false), ("geometric", true)] {
                let (bounds, _) = limits();
                let storage = filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Workspace,
                    1 << 34,
                );
                let budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
                let mut provision = if geometric_room {
                    CallerKey::with_geometric_room_growth(&budget)
                        .expect("geometric caller storage owner admits")
                } else {
                    CallerKey::of(&budget).expect("caller storage owner admits")
                };
                let mut borrowed = Vec::new();
                let mut resolved = Vec::new();
                let mut projected_rows = Vec::new();
                let mut keys = Vec::new();
                let mut reallocation_request_bytes = [0_u128; 4];
                let mut copied_bytes = [0_u128; 4];
                let vector_profile = allocation_counter::measure(|| {
                    for _ in 0..count {
                        let previous = borrowed.capacity();
                        provision.room(&mut borrowed).expect("borrowed room admits");
                        if borrowed.capacity() > previous {
                            reallocation_request_bytes[0] += (borrowed.capacity()
                                * std::mem::size_of::<&CheckedNodeId>())
                                as u128;
                            copied_bytes[0] +=
                                (previous * std::mem::size_of::<&CheckedNodeId>()) as u128;
                        }
                        borrowed.push(&base);
                        let previous = resolved.capacity();
                        provision.room(&mut resolved).expect("resolved room admits");
                        if resolved.capacity() > previous {
                            reallocation_request_bytes[1] += (resolved.capacity()
                                * std::mem::size_of::<CheckedNodeId>())
                                as u128;
                            copied_bytes[1] +=
                                (previous * std::mem::size_of::<CheckedNodeId>()) as u128;
                        }
                        resolved.push(base.clone());
                        let previous = projected_rows.capacity();
                        provision
                            .room(&mut projected_rows)
                            .expect("row room admits");
                        if projected_rows.capacity() > previous {
                            reallocation_request_bytes[2] += (projected_rows.capacity()
                                * std::mem::size_of::<Vec<CheckedOperandEntry>>())
                                as u128;
                            copied_bytes[2] += (previous
                                * std::mem::size_of::<Vec<CheckedOperandEntry>>())
                                as u128;
                        }
                        projected_rows.push(Vec::<CheckedOperandEntry>::new());
                        let previous = keys.capacity();
                        provision.room(&mut keys).expect("key room admits");
                        if keys.capacity() > previous {
                            reallocation_request_bytes[3] +=
                                (keys.capacity() * std::mem::size_of::<Option<NodeKey>>()) as u128;
                            copied_bytes[3] +=
                                (previous * std::mem::size_of::<Option<NodeKey>>()) as u128;
                        }
                        keys.push(Some(key.clone()));
                    }
                });
                let capacities = [
                    borrowed.capacity(),
                    resolved.capacity(),
                    projected_rows.capacity(),
                    keys.capacity(),
                ];
                let capacity_bytes = [
                    capacities[0] * std::mem::size_of::<&CheckedNodeId>(),
                    capacities[1] * std::mem::size_of::<CheckedNodeId>(),
                    capacities[2] * std::mem::size_of::<Vec<CheckedOperandEntry>>(),
                    capacities[3] * std::mem::size_of::<Option<NodeKey>>(),
                ];
                let owner_live_bytes = storage.live();
                assert!(capacities.iter().all(|capacity| *capacity >= count));
                if geometric_room {
                    assert!(capacities.iter().all(|capacity| *capacity < count * 2));
                }
                println!(
                    "{label} projection vectors: rows={count}, live_owners=[borrowed_refs:{}B, resolved_ids:{}B, projected_rows:{}B, node_keys:{}B], storage_owner_live_bytes={owner_live_bytes}, live_allocator_bytes={}, peak_allocator_bytes={}, allocation_requests_bytes={}, reallocation_request_bytes={reallocation_request_bytes:?}, copied_bytes={copied_bytes:?}",
                    capacity_bytes[0], capacity_bytes[1], capacity_bytes[2], capacity_bytes[3],
                    vector_profile.bytes_current, vector_profile.bytes_max, vector_profile.bytes_total
                );
                drop(provision);
                drop((borrowed, resolved, projected_rows, keys));

                let (bounds, storage) = limits();
                let budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
                let mut provision = if geometric_room {
                    CallerKey::with_geometric_room_growth(&budget)
                        .expect("geometric with_rows owner admits")
                } else {
                    CallerKey::of(&budget).expect("with_rows owner admits")
                };
                let mut graph = None;
                let started = std::time::Instant::now();
                let measured = allocation_counter::measure(|| {
                    graph = Some(
                        with_rows(ids.iter(), &rows, &mut provision)
                            .expect("measured projection rows admit"),
                    );
                });
                let elapsed = started.elapsed();
                let owner_live_bytes = storage.live();
                assert_eq!(
                    graph.as_ref().expect("measured graph exists").keys().len(),
                    count
                );
                println!(
                    "{label} with_rows: rows={count}, operand_slot_rows={slot_count}, slot_comparisons={}, live_owner_bytes={owner_live_bytes}, allocations={}, peak_allocations={}, live_allocator_bytes={}, peak_allocator_bytes={}, wall_us={}",
                    provision.slot_comparisons,
                    measured.count_total,
                    measured.count_max,
                    measured.bytes_current,
                    measured.bytes_max,
                    elapsed.as_micros()
                );
            }
        }
    }

    #[test]
    fn deep_projection_stack_admission_refuses_before_allocating() {
        let key = node("root", Vec::new());
        let (bounds, _) = limits();
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        let budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
        let _ = allocation_counter::measure(|| {});
        let mut result = None;
        let measured = allocation_counter::measure(|| {
            result = Some(comparison_profile_with(&key, &budget));
        });

        assert!(matches!(
            result.expect("profile ran"),
            Err(WireGraphPreparationError::Stopped(Stop::Physical(_)))
        ));
        assert_eq!(measured.count_total, 0);
    }

    fn assert_index_memo_matches_scanner_across_shared_positive_and_empty_roots(
    ) -> Result<(), WireIdError> {
        use CheckedNodePathSegment::{Dependency, Index, Node, Operand};
        let (bounds, storage) = limits();
        let empty = Arc::new(id("empty", Vec::new()));
        let positive = Arc::new(id(
            "positive",
            vec![Index(3), Node(empty.clone()), Index(1)],
        ));
        let roots = [
            id(
                "first",
                vec![
                    Node(positive.clone()),
                    Node(empty.clone()),
                    Node(positive.clone()),
                ],
            ),
            id(
                "empty-root",
                vec![
                    Node(empty),
                    Operand(7),
                    Dependency {
                        package: "foreign".into(),
                        node: 8,
                    },
                ],
            ),
            id("later", vec![Index(2), Node(positive)]),
        ];
        let mut memo = HashSet::new();
        for (root, expected) in roots.iter().zip([vec![3, 1, 3, 1], vec![], vec![2, 3, 1]]) {
            let original = indices(
                root,
                &mut BoundedKey {
                    bounds: &bounds,
                    storage: &storage,
                },
            )
            .unwrap();
            assert_eq!(original, expected);
            assert_eq!(
                indices_with_empty_memo(
                    root,
                    &mut memo,
                    &mut BoundedKey {
                        bounds: &bounds,
                        storage: &storage,
                    },
                )?,
                original
            );
        }
        assert!(!memo.contains(&std::ptr::from_ref(&roots[0])));
        assert!(memo.contains(&std::ptr::from_ref(&roots[1])));
        Ok(())
    }

    #[trace("FSpec-FR-322-AC-280")]
    #[test]
    fn ordinary_index_memo_admits_forward_reference_with_original_resolved_key(
    ) -> Result<(), WireIdError> {
        assert_index_memo_matches_scanner_across_shared_positive_and_empty_roots()?;
        use CheckedNodePathSegment::{Index, Node};
        let (bounds, storage) = limits();
        let shared = Arc::new(id("shared", Vec::new()));
        let ids = [
            id("root", vec![Index(1), Node(shared.clone())]),
            id("later", vec![Node(shared)]),
        ];
        let shared = node("shared", Vec::new());
        let later = node("later", vec![shared.clone()]);
        let root = node("root", vec![later.clone(), shared]);
        let graph =
            WireGraph::new(ids.iter(), &bounds, &storage).expect("ordinary forward index admits");
        assert_eq!(graph.keys(), &[root.clone(), later]);
        assert_eq!(graph.key(&ids[0], &bounds, &storage).unwrap(), root);
        Ok(())
    }

    #[trace("FSpec-FR-322-AC-279", "FSpec-FR-322-AC-280")]
    #[test]
    fn ordinary_index_memo_preserves_first_cycle_range_and_index_free_validation() {
        use CheckedNodePathSegment::{Dependency, Index, Node, Operand};
        let (bounds, storage) = limits();
        for (first, second, expected) in [
            (1, 9, WireIdError::Cycle { node: 0 }),
            (9, 1, WireIdError::IndexOutOfRange { index: 9, len: 2 }),
        ] {
            let ids = [
                id("root", vec![Index(first), Index(second)]),
                id("back", vec![Index(0)]),
            ];
            match WireGraph::new(ids.iter(), &bounds, &storage) {
                Ok(_) => panic!("ordinary graph must refuse"),
                Err(error) => assert_eq!(error, expected),
            }
        }
        for (segment, expected) in [
            (Operand(7), WireIdError::OperandSlot { slot: 7 }),
            (
                Dependency {
                    package: "foreign".into(),
                    node: 8,
                },
                WireIdError::DependencyPosition {
                    package: "foreign".into(),
                    node: 8,
                },
            ),
        ] {
            let shared = Arc::new(id("bad", vec![segment]));
            let ids = [
                id("first", vec![Node(shared.clone())]),
                id("second", vec![Node(shared)]),
            ];
            match WireGraph::new(ids.iter(), &bounds, &storage) {
                Ok(_) => panic!("ordinary graph must refuse"),
                Err(error) => assert_eq!(error, expected),
            }
        }
        let mut malformed = id("bad", Vec::new());
        malformed.package = "".into();
        assert!(
            WireGraph::new([&malformed], &bounds, &storage).is_err(),
            "absence of indices is not native identity validity"
        );
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn paid_original_graph_keeps_forward_operand_keys_and_last_index() {
        let (bounds, storage) = limits();
        let ids = [
            id("root", vec![CheckedNodePathSegment::Operand(0)]),
            id("leaf", Vec::new()),
            id("leaf", Vec::new()),
        ];
        let rows = [vec![CheckedOperandEntry::Node(1)], Vec::new(), Vec::new()];
        let ordinary =
            WireGraph::with_operand_rows(&ids, &rows, &bounds, &storage).expect("original graph");
        let paid = WireGraph::try_with_operand_rows(
            ids.iter(),
            &rows,
            &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
        )
        .expect("paid same original constructor");
        let leaf = node("leaf", Vec::new());
        let root = node("root", vec![leaf.clone()]);
        assert_eq!(paid.keys(), &[root, leaf.clone(), leaf.clone()]);
        assert_eq!(paid.keys(), ordinary.keys());
        assert_eq!(
            paid.index_of(&leaf),
            Some(2),
            "original duplicate-key index remains last graph position"
        );
        assert_eq!(
            paid.key(&ids[0], &bounds, &storage)
                .expect("original slot-form lookup"),
            paid.keys()[0]
        );
    }

    #[trace("FR-226-AC-16")]
    #[test]
    fn paid_original_graph_preserves_cycle_slot_and_deep_ambiguity_refusals() {
        let (bounds, storage) = limits();
        let mut budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
        let cyclic = [id("cycle", vec![CheckedNodePathSegment::Index(0)])];
        assert!(matches!(
            WireGraph::try_new_with(cyclic.iter(), &mut budget),
            Err(WireGraphPreparationError::Wire(WireIdError::Cycle {
                node: 0
            }))
        ));
        let nested = || {
            let mut current = id("nested", Vec::new());
            for _ in 0..128 {
                current = id(
                    "nested",
                    vec![CheckedNodePathSegment::Node(Arc::new(current))],
                );
            }
            current
        };
        let ids = [
            id(
                "slot",
                vec![
                    CheckedNodePathSegment::Node(Arc::new(nested())),
                    CheckedNodePathSegment::Operand(0),
                ],
            ),
            id(
                "slot",
                vec![
                    CheckedNodePathSegment::Node(Arc::new(nested())),
                    CheckedNodePathSegment::Operand(0),
                ],
            ),
            id("leaf", Vec::new()),
        ];
        let rows = [
            vec![CheckedOperandEntry::Node(2)],
            vec![CheckedOperandEntry::Node(2)],
            Vec::new(),
        ];
        let graph = WireGraph::try_with_operand_rows(ids.iter(), &rows, &mut budget)
            .expect("distinct deep operands remain original native keys");
        assert_eq!(graph.keys()[0], graph.keys()[1]);
        assert!(
            matches!(
                graph.try_key_with(&ids[0], &mut budget),
                Err(WireGraphPreparationError::Wire(WireIdError::OperandSlot {
                    slot: 0
                }))
            ),
            "raw slot-form ambiguity is preserved, not replaced by resolved-key equality"
        );
        let invalid_rows = [vec![CheckedOperandEntry::Node(2)], Vec::new(), Vec::new()];
        assert!(matches!(
            WireGraph::try_with_operand_rows(ids.iter(), &invalid_rows, &mut budget),
            Err(WireGraphPreparationError::Wire(WireIdError::OperandSlot {
                slot: 0
            }))
        ));
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_original_graph_observes_a_pre_cancelled_handle() {
        let ids = [id("leaf", Vec::new())];
        let (bounds, storage) =
            crate::wire_id::test_limits::limits_cancelled(filament_exact::CancelCause::Deadline);
        let result = WireGraph::try_new_with(
            ids.iter(),
            &mut CheckedNativeTraversalBudget::new(&bounds, &storage),
        );
        assert!(matches!(
            result,
            Err(WireGraphPreparationError::Stopped(
                filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Deadline
                }
            ))
        ));
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_original_graph_stops_on_a_small_storage_budget() {
        let ids = [
            id("root", vec![CheckedNodePathSegment::Index(1)]),
            id("leaf", Vec::new()),
        ];
        let (bounds, funded) = limits();
        WireGraph::try_new_with(
            ids.iter(),
            &mut CheckedNativeTraversalBudget::new(&bounds, &funded),
        )
        .expect("a funded owner builds the graph");
        let empty = filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        let result = WireGraph::try_new_with(
            ids.iter(),
            &mut CheckedNativeTraversalBudget::new(&bounds, &empty),
        );
        assert!(matches!(
            result,
            Err(WireGraphPreparationError::Stopped(
                filament_exact::Stop::Physical(_)
            ))
        ));
        assert_eq!(empty.live(), 0);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_wire_graph_key_comparison_stops_before_the_index_changes() {
        let key = node("duplicate", Vec::new());
        let (bounds, storage) =
            crate::wire_id::test_limits::limits_cancelled(filament_exact::CancelCause::Deadline);
        let budget = CheckedNativeTraversalBudget::new(&bounds, &storage);
        let mut index = GraphIndex::from([(graph_index_hash(&key), vec![(key.clone(), 7)])]);
        let result = CallerKey::of(&budget)
            .and_then(|mut provision| provision.add_index(&mut index, &mut Vec::new(), &key, 9));
        assert!(matches!(
            result,
            Err(WireGraphPreparationError::Stopped(
                filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Deadline
                }
            ))
        ));
        assert_eq!(index[&graph_index_hash(&key)], [(key.clone(), 7)]);
    }
}
