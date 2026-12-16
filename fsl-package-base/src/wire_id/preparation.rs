// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-funded siblings of the original structural graph constructors.

use ix_trace_rs::implements;

use super::*;
use filament_exact::{IntegerDecimalBudget, NodePathIter};
use fsl_foundation::budget::{admit_value_funding_request, DiagnosticPreparationBudget};

use std::cmp::Ordering;
use std::collections::HashSet;

use filament_contract_model::{
    with_checked_node_order, CheckedNodeComparisonError, CheckedTraversalBudget,
    CheckedTraversalCharge, NativeJoinLocus, NativeJoinLocusSource,
};

use fsl_foundation::node_identity::{project_node_key, NodeIdentitySink};

/// Borrows the same diagnostic construction adapter; it owns no counters.
/// IR publishes its initialized owned LENGTH separately from native logical
/// units and allocator reservation capacity. This caller's retention policy
/// consumes only that owned LENGTH. An allocator reservation checks the same
/// caller's existing first-stop/cancellation state without relabelling capacity
/// as retained data. The SDK performs and reports its actual fallible reserve.
struct TraversalAdmission<'a, B: IntegerDecimalBudget + ?Sized> {
    budget: &'a mut B,
}

impl<B: IntegerDecimalBudget + ?Sized> CheckedTraversalBudget for TraversalAdmission<'_, B> {
    type Error = WireGraphPreparationError;

    #[implements("FR-226-AC-13")]
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        match event {
            CheckedTraversalCharge::Work { units, .. } => self
                .budget
                .work(u64::try_from(units).map_err(|_| Self::Error::SizeOverflow)?)
                .map_err(|_| Self::Error::Denied),
            CheckedTraversalCharge::Storage { footprint, .. } => self
                .budget
                .reserve(
                    usize::try_from(footprint.owned_bytes)
                        .map_err(|_| Self::Error::SizeOverflow)?,
                )
                .map_err(|_| Self::Error::Denied),
            CheckedTraversalCharge::AllocationReservation { .. } => {
                self.budget.work(0).map_err(|_| Self::Error::Denied)
            }
        }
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
pub fn compare_node_ids_with<B: IntegerDecimalBudget + ?Sized>(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut B,
) -> Result<Ordering, WireGraphPreparationError> {
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "reader_preparation",
    };
    let ids = [left, right];
    let mut admission = TraversalAdmission { budget };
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

/// Visit original borrowed reference targets through the SDK's same charged
/// selected/reference machine, including specialized and nominal bodies.
/// The visitor receives the same caller; no intermediate reference Vec, ID
/// clone, replacement traversal or allowance is constructed by this wrapper.
///
/// # Errors
/// The unchanged callback/admission error or original native allocation
/// carrier, including the native owner's declared overflow representation.
#[implements("FR-226-AC-13")]
#[doc(hidden)]
pub fn visit_node_references_with<'term, B: IntegerDecimalBudget + ?Sized>(
    term: &'term filament_contract_model::CheckedTerm,
    budget: &mut B,
    visitor: &mut impl FnMut(&'term CheckedNodeId, &mut B) -> Result<(), WireGraphPreparationError>,
) -> Result<(), WireGraphPreparationError> {
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form: "reader_preparation",
    };
    let mut admission = TraversalAdmission { budget };
    term.visit_reference_targets_with_budget(&mut admission, locus, |id, admission| {
        visitor(id, &mut *admission.budget)
    })
    .map_err(|original| match original {
        filament_contract_model::CheckedReferenceTraversalError::Budget(original) => original,
        filament_contract_model::CheckedReferenceTraversalError::Allocation { requested } => {
            WireGraphPreparationError::References(
                filament_contract_model::CheckedReferenceTraversalError::Allocation { requested },
            )
        }
    })
}

/// Original graph-conversion and storage failures under an explicit caller.
/// `Denied` leaves the first original charge/cancellation with that caller's
/// IntegerDecimalBudget adapter. No allowance or cancellation token is minted.
#[derive(Debug, thiserror::Error)]
pub enum WireGraphPreparationError {
    /// The caller denied storage/work before the operation.
    #[error("wire graph preparation admission denied")]
    Denied,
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
    /// Original IR literal-owner allocation failure, without erasing its
    /// integer/buffer distinction or request data. Caller errors return direct.
    #[error(transparent)]
    Literal(filament_contract_model::CheckedLiteralReadError<core::convert::Infallible>),
    /// The original native identity-copy allocation/layout refusal. Its
    /// policy marker is returned directly after preserving the caller stop.
    #[error("native identity copy failed: {0:?}")]
    IdentityCopy(filament_exact::IdentityCopyError<core::convert::Infallible>),
    /// The original native integer/unit copy allocation refusal.
    #[error(transparent)]
    Integer(filament_exact::IntegerReserveError),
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
        self.work_units(0)?;
        self.work_units(1 + 5 * path_length)?;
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
        let after = self.work_units(0);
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

impl<B: DiagnosticPreparationBudget + ?Sized> RowProvision for CallerKey<'_, B> {
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn compare_ids(
        &mut self,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<Ordering, Self::Error> {
        compare_node_ids_with(left, right, self.budget)
    }
}

impl GraphProvision for UnmeteredKey {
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
pub(super) fn new_unmetered<'a>(
    ids: impl IntoIterator<Item = &'a CheckedNodeId>,
) -> Result<WireGraph, WireIdError> {
    let mut index_free = HashSet::new();
    build_with_indices(ids, &mut UnmeteredKey, |id, _| {
        Ok(indices_with_empty_memo(id, &mut index_free))
    })
}

/// A completed subtree that emitted no indices can be skipped on later visits.
/// Borrowed roots and their immutable Arc operands keep these addresses live
/// throughout one constructor call. This proves absence, not ID validity.
#[implements("FR-356-AC-5")]
fn indices_with_empty_memo(
    id: &CheckedNodeId,
    index_free: &mut HashSet<*const CheckedNodeId>,
) -> Vec<u64> {
    let mut found = Vec::new();
    if index_free.contains(&std::ptr::from_ref(id)) {
        return found;
    }
    let mut pending = vec![(id, id.path.iter(), 0)];
    while let Some((current, segments, entered)) = pending.last_mut() {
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
    found
}

#[implements("FR-226-AC-13")]
#[cfg(test)]
#[allow(
    dead_code,
    reason = "used by the wire ID index-segment stress test through the parent module"
)]
pub(super) fn index_segments_unmetered(id: &CheckedNodeId) -> Vec<u64> {
    indices(id, &mut UnmeteredKey)
        .expect("unmetered index enumeration makes no fallible conversion")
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

struct CallerKey<'a, B: ?Sized> {
    budget: &'a mut B,
}

impl<B: DiagnosticPreparationBudget + ?Sized> CallerKey<'_, B> {
    #[implements("FR-226-AC-13")]
    fn storage(&mut self, bytes: usize) -> Result<(), WireGraphPreparationError> {
        self.budget
            .reserve(bytes)
            .map_err(|_| WireGraphPreparationError::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn work_amount(&mut self, amount: usize) -> Result<(), WireGraphPreparationError> {
        let amount = u64::try_from(amount).map_err(|_| WireGraphPreparationError::SizeOverflow)?;
        self.budget
            .work(amount)
            .map_err(|_| WireGraphPreparationError::Denied)
    }
    #[implements("FR-226-AC-13")]
    fn compare_keys(
        &mut self,
        left: &NodeKey,
        right: &NodeKey,
    ) -> Result<Ordering, WireGraphPreparationError> {
        left.compare_with_funding(right, &mut |request| {
            admit_value_funding_request(
                request,
                self.budget,
                &mut || WireGraphPreparationError::Denied,
                &mut || WireGraphPreparationError::SizeOverflow,
            )
        })
        .map_err(|error| match error {
            filament_exact::IdentityCopyError::Policy(error) => error,
            filament_exact::IdentityCopyError::Allocation { requested } => {
                WireGraphPreparationError::IdentityCopy(
                    filament_exact::IdentityCopyError::Allocation { requested },
                )
            }
            filament_exact::IdentityCopyError::Capacity { requested } => {
                WireGraphPreparationError::IdentityCopy(
                    filament_exact::IdentityCopyError::Capacity { requested },
                )
            }
        })
    }
}

impl<B: DiagnosticPreparationBudget + ?Sized> KeyProvision for CallerKey<'_, B> {
    type Error = WireGraphPreparationError;
    #[implements("FR-226-AC-13")]
    fn work(&mut self) -> Result<(), Self::Error> {
        self.work_amount(1)
    }
    #[implements("FR-226-AC-13")]
    #[implements("FR-940-AC-67", "FR-940-AC-76")]
    fn work_units(&mut self, units: u128) -> Result<(), Self::Error> {
        self.budget
            .work(u64::try_from(units).map_err(|_| Self::Error::SizeOverflow)?)
            .map_err(|_| Self::Error::Denied)
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        self.work()?;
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
        let mut inputs = Some((package, path));
        self.budget
            .construct_node_input(&mut |permit| {
                let (package, path) = inputs
                    .take()
                    .expect("the controlled original node constructor runs once");
                NodeKey::try_new_with(package, path, ordinal, &mut |requested| permit(requested))
            })
            .map_err(|error| match error {
                filament_exact::NodeKeyConstructionError::Policy(_) => Self::Error::Denied,
                filament_exact::NodeKeyConstructionError::Construction(error) => {
                    Self::Error::Wire(WireIdError::Key(error))
                }
            })
    }
}

impl<B: DiagnosticPreparationBudget + ?Sized> KeyWork for CallerKey<'_, B> {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        self.work()?;
        self.storage(8)?;
        Ok(Arc::clone(value))
    }
}

impl<B: DiagnosticPreparationBudget + ?Sized> GraphProvision for CallerKey<'_, B> {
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
            for at in 0..bucket.len() {
                if self.compare_keys(&bucket[at].0, key)?.is_eq() {
                    self.work()?;
                    bucket[at].1 = position;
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

fn comparison_profile_with<B: IntegerDecimalBudget + ?Sized>(
    key: &NodeKey,
    budget: &mut B,
) -> Result<(usize, usize), WireGraphPreparationError> {
    let mut sink = KeyComparison {
        budget,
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

struct KeyComparison<'a, B: ?Sized> {
    budget: &'a mut B,
    structure: usize,
    text: usize,
    depth: usize,
}
impl<B: IntegerDecimalBudget + ?Sized> NodeIdentitySink for KeyComparison<'_, B> {
    type Error = WireGraphPreparationError;
    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.budget.work(1).map_err(|_| Self::Error::Denied)?;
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
        self.budget.work(1).map_err(|_| Self::Error::Denied)?;
        self.budget
            .reserve(std::mem::size_of::<NodePathIter<'a>>())
            .map_err(|_| Self::Error::Denied)?;
        stack.try_reserve_exact(1)?;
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
        budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
    ) -> Result<Self, WireGraphPreparationError> {
        build(ids, &mut CallerKey { budget })
    }
}

impl WireGraph {
    /// The original row-resolving constructor, borrowing admitted ids rather
    /// than first making an unadmitted `Vec<CheckedNodeId>`. Only new copies,
    /// native key references, map entries and working lists are charged.
    ///
    /// # Errors
    /// The original row-count/slot/cycle/key refusal, caller denial, allocator
    /// refusal or unrepresentable reservation. A denial's cause stays with the
    /// same caller adapter, never a fresh NativeJoinBudget.
    #[implements("FR-226-AC-13")]
    pub fn try_with_operand_rows<'a>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        rows: &[Vec<CheckedOperandEntry>],
        budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
    ) -> Result<Self, WireGraphPreparationError> {
        with_rows(ids, rows, &mut CallerKey { budget })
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<CheckedNodeId, WireGraphPreparationError> {
    budget
        .work(1)
        .map_err(|_| WireGraphPreparationError::Denied)?;
    budget
        .reserve(8)
        .map_err(|_| WireGraphPreparationError::Denied)?;
    let package = Arc::clone(&id.package);
    let mut path = Vec::new();
    for segment in &id.path {
        budget
            .work(1)
            .map_err(|_| WireGraphPreparationError::Denied)?;
        budget
            .reserve(std::mem::size_of::<CheckedNodePathSegment>())
            .map_err(|_| WireGraphPreparationError::Denied)?;
        path.try_reserve_exact(1)?;
        path.push(match segment {
            CheckedNodePathSegment::Name(text) => {
                budget
                    .reserve(8)
                    .map_err(|_| WireGraphPreparationError::Denied)?;
                CheckedNodePathSegment::Name(Arc::clone(text))
            }
            CheckedNodePathSegment::Node(node) => {
                budget
                    .reserve(8)
                    .map_err(|_| WireGraphPreparationError::Denied)?;
                CheckedNodePathSegment::Node(Arc::clone(node))
            }
            CheckedNodePathSegment::Index(index) => CheckedNodePathSegment::Index(*index),
            CheckedNodePathSegment::Operand(slot) => CheckedNodePathSegment::Operand(*slot),
            CheckedNodePathSegment::Dependency { package, node } => {
                budget
                    .reserve(8)
                    .map_err(|_| WireGraphPreparationError::Denied)?;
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
        budget: &mut (impl DiagnosticPreparationBudget + ?Sized),
    ) -> Result<NodeKey, WireGraphPreparationError> {
        self.key_with_provision(id, &mut CallerKey { budget })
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
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<(), WireGraphPreparationError> {
    if entries == 0 {
        return Ok(());
    }
    let (one, _) = comparison_profile_with(key, budget)?;
    let amount = one
        .checked_mul(entries)
        .ok_or(WireGraphPreparationError::SizeOverflow)?;
    budget
        .work(u64::try_from(amount).map_err(|_| WireGraphPreparationError::SizeOverflow)?)
        .map_err(|_| WireGraphPreparationError::Denied)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        Cancel, CancelCause, Charge, ChargePoint, EffectiveId, Integer, NodeKey,
        NodeKeyConstructionError, ObjectReference, Reservation, ReservationDenied, ScalarLimits,
        UnitId, Value, ValueType,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget, DiagnosticPreparationBudget};
    use ix_trace_rs::trace;

    struct Admission<'a> {
        owner: &'a DiagnosticBudget,
        stopped: Option<BudgetStop>,
    }
    impl Admission<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
            result.map_err(|stop| {
                if self.stopped.is_none() {
                    self.stopped = Some(stop);
                }
                ReservationDenied
            })
        }
    }
    impl Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture request fits u64")),
            )
        }
    }
    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }
    impl DiagnosticPreparationBudget for Admission<'_> {
        fn retain_value_input(&mut self, _: &Value) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec copies no native Value")
        }

        fn retain_reference_input(&mut self, _: &ObjectReference) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec constructs references")
        }

        fn retain_enum_members_input(
            &mut self,
            _: &filament_semantic_value::enumeration::EnumMemberIndex,
        ) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec copies no enum index")
        }

        fn retain_type_input(&mut self, _: &ValueType) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec moves type descriptors")
        }

        fn retain_node_input(&mut self, _: &NodeKey) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec constructs node keys")
        }

        fn retain_effective_input(&mut self, _: &EffectiveId) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec has no effective identity input")
        }

        fn retain_unit_input(&mut self, _: &UnitId) -> Result<(), ReservationDenied> {
            unreachable!("the original graph codec has no unit input")
        }

        fn permit_allocation(&mut self, _: usize) -> Result<(), ReservationDenied> {
            self.work(0)
        }

        fn construct_type_input(
            &mut self,
            _: &mut dyn FnMut(
                &mut dyn DiagnosticPreparationBudget,
            ) -> Result<ValueType, ReservationDenied>,
        ) -> Result<ValueType, ReservationDenied> {
            unreachable!("the original graph codec has no type constructor")
        }

        fn construct_node_input(
            &mut self,
            build: &mut dyn FnMut(
                &mut dyn FnMut(usize) -> Result<(), ReservationDenied>,
            )
                -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>>,
        ) -> Result<NodeKey, NodeKeyConstructionError<ReservationDenied>> {
            let this = std::cell::RefCell::new(self);
            build(&mut |requested| this.borrow_mut().permit_allocation(requested))
        }
    }
    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 1_000_000,
            value_occurrences: 1_000_000,
            work_units,
            result_units: 1_000_000,
            projection_bytes: 1_000_000,
        }
    }
    fn id(name: &str, tail: Vec<CheckedNodePathSegment>) -> CheckedNodeId {
        let mut path = vec![CheckedNodePathSegment::Name(Arc::from(name))];
        path.extend(tail);
        CheckedNodeId {
            package: Arc::from("paid-native-graph"),
            path,
            ordinal: 0,
        }
    }

    fn assert_index_memo_matches_scanner_across_shared_positive_and_empty_roots() {
        use CheckedNodePathSegment::{Dependency, Index, Node, Operand};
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
            let original = indices(root, &mut UnmeteredKey).unwrap();
            assert_eq!(original, expected);
            assert_eq!(indices_with_empty_memo(root, &mut memo), original);
        }
        assert!(!memo.contains(&std::ptr::from_ref(&roots[0])));
        assert!(memo.contains(&std::ptr::from_ref(&roots[1])));
    }

    #[trace("FSpec-FR-322-AC-280")]
    #[test]
    fn ordinary_index_memo_admits_forward_reference_with_original_resolved_key() {
        assert_index_memo_matches_scanner_across_shared_positive_and_empty_roots();
        use CheckedNodePathSegment::{Index, Node};
        let shared = Arc::new(id("shared", Vec::new()));
        let ids = [
            id("root", vec![Index(1), Node(shared.clone())]),
            id("later", vec![Node(shared)]),
        ];
        let shared = NodeKey::new(
            "paid-native-graph",
            vec![PathSegment::Text("shared".into())],
            0,
        )
        .unwrap();
        let later = NodeKey::new(
            "paid-native-graph",
            vec![
                PathSegment::Text("later".into()),
                PathSegment::Node(shared.clone()),
            ],
            0,
        )
        .unwrap();
        let root = NodeKey::new(
            "paid-native-graph",
            vec![
                PathSegment::Text("root".into()),
                PathSegment::Node(later.clone()),
                PathSegment::Node(shared),
            ],
            0,
        )
        .unwrap();
        let graph = WireGraph::new(ids.iter()).expect("ordinary forward index admits");
        assert_eq!(graph.keys(), &[root.clone(), later]);
        assert_eq!(graph.key(&ids[0]).unwrap(), root);
    }

    #[trace("FSpec-FR-322-AC-279", "FSpec-FR-322-AC-280")]
    #[test]
    fn ordinary_index_memo_preserves_first_cycle_range_and_index_free_validation() {
        use CheckedNodePathSegment::{Dependency, Index, Node, Operand};
        for (first, second, expected) in [
            (1, 9, WireIdError::Cycle { node: 0 }),
            (9, 1, WireIdError::IndexOutOfRange { index: 9, len: 2 }),
        ] {
            let ids = [
                id("root", vec![Index(first), Index(second)]),
                id("back", vec![Index(0)]),
            ];
            match WireGraph::new(ids.iter()) {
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
            match WireGraph::new(ids.iter()) {
                Ok(_) => panic!("ordinary graph must refuse"),
                Err(error) => assert_eq!(error, expected),
            }
        }
        let mut malformed = id("bad", Vec::new());
        malformed.package = "".into();
        assert!(
            WireGraph::new([&malformed]).is_err(),
            "absence of indices is not native identity validity"
        );
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn paid_original_graph_keeps_forward_operand_keys_and_last_index() {
        let ids = [
            id("root", vec![CheckedNodePathSegment::Operand(0)]),
            id("leaf", Vec::new()),
            id("leaf", Vec::new()),
        ];
        let rows = [vec![CheckedOperandEntry::Node(1)], Vec::new(), Vec::new()];
        let ordinary = WireGraph::with_operand_rows(&ids, &rows).expect("original native graph");
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(10_000_000), &cancel);
        let mut budget = Admission {
            owner: &owner,
            stopped: None,
        };
        let paid = WireGraph::try_with_operand_rows(ids.iter(), &rows, &mut budget)
            .expect("paid same original constructor");
        let leaf = NodeKey::new(
            "paid-native-graph",
            vec![PathSegment::Text("leaf".to_owned())],
            0,
        )
        .expect("native expected identity");
        let root = NodeKey::new(
            "paid-native-graph",
            vec![
                PathSegment::Text("root".to_owned()),
                PathSegment::Node(leaf.clone()),
            ],
            0,
        )
        .expect("native expected operand identity");
        assert_eq!(paid.keys(), &[root, leaf.clone(), leaf.clone()]);
        assert_eq!(paid.keys(), ordinary.keys());
        assert_eq!(
            paid.index_of(&leaf),
            Some(2),
            "original duplicate-key index remains last graph position"
        );
        assert_eq!(
            paid.key(&ids[0]).expect("original slot-form lookup"),
            paid.keys()[0]
        );
        assert!(budget.stopped.is_none());
        assert!(owner.usage().retained_bytes > 0);
        assert_eq!(cancel.tripped(), None);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_wire_graph_insert_work_tracks_entries_in_both_orders() {
        fn insertion_work(entries: usize, reverse: bool) -> (u64, GraphIndex) {
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, limits(100_000_000), &cancel);
            let mut budget = Admission {
                owner: &owner,
                stopped: None,
            };
            let keys = (0..entries)
                .map(|at| {
                    NodeKey::new(
                        "paid-native-graph",
                        vec![PathSegment::Text(format!("key-{at:04}"))],
                        0,
                    )
                    .expect("fixed-size comparison key")
                })
                .collect::<Vec<_>>();
            let mut provision = CallerKey {
                budget: &mut budget,
            };
            let mut index = HashMap::new();
            let mut ordered_index = Vec::new();
            for position in 0..entries {
                let at = if reverse {
                    entries - position - 1
                } else {
                    position
                };
                let key = &keys[at];
                provision
                    .add_index(&mut index, &mut ordered_index, key, at as u64)
                    .expect("sufficient comparison grant");
            }
            assert_eq!(ordered_index.len(), 0, "bucket map is the caller index");
            assert_eq!(index.values().map(Vec::len).sum::<usize>(), entries);
            (owner.usage().work_units, index)
        }

        let (sixteen, _) = insertion_work(16, false);
        let (thirty_two, _) = insertion_work(32, false);
        let (reverse_thirty_two, _) = insertion_work(32, true);
        assert!(sixteen > 0);
        assert!(thirty_two > sixteen);
        assert!(
            thirty_two < sixteen * 3,
            "doubling entries should have proportional work, not quadratic movement: 16={sixteen}, 32={thirty_two}"
        );
        assert_eq!(
            reverse_thirty_two, thirty_two,
            "reverse insertion performs no ordered-Vec shifts"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_wire_graph_funded_key_comparison_stops_before_unpaid_work() {
        fn compare(
            work_limit: u64,
            cancelled: bool,
        ) -> (
            Result<Ordering, WireGraphPreparationError>,
            Option<BudgetStop>,
            fsl_foundation::budget::DiagnosticUsage,
        ) {
            let cancel = Cancel::new();
            if cancelled {
                cancel.cancel(CancelCause::Deadline);
            }
            let owner = DiagnosticBudget::new(1_000_000, limits(work_limit), &cancel);
            let mut budget = Admission {
                owner: &owner,
                stopped: None,
            };
            let left = NodeKey::new(
                "paid-native-graph",
                vec![PathSegment::Text("shared-prefix-left".to_owned())],
                0,
            )
            .expect("valid left key");
            let right = NodeKey::new(
                "paid-native-graph",
                vec![PathSegment::Text("shared-prefix-right".to_owned())],
                0,
            )
            .expect("valid right key");
            let result = CallerKey {
                budget: &mut budget,
            }
            .compare_keys(&left, &right);
            let stopped = budget.stopped.clone();
            drop(budget);
            (result, stopped, owner.usage())
        }

        let (funded, funded_stop, measured) = compare(100_000, false);
        assert!(matches!(funded, Ok(Ordering::Less)));
        assert_eq!(funded_stop, None);
        assert!(measured.work_units > 1);

        let (one_short, short_stop, short_usage) = compare(measured.work_units - 1, false);
        assert!(matches!(one_short, Err(WireGraphPreparationError::Denied)));
        assert!(matches!(short_stop, Some(BudgetStop::Accounting(_))));
        assert!(short_usage.work_units <= measured.work_units - 1);

        let key = NodeKey::new(
            "paid-native-graph",
            vec![PathSegment::Text("s".repeat(128))],
            0,
        )
        .expect("valid duplicate key");
        let equal_compare_work = {
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(1_000_000, limits(100_000), &cancel);
            let mut budget = Admission {
                owner: &owner,
                stopped: None,
            };
            let comparison = CallerKey {
                budget: &mut budget,
            }
            .compare_keys(&key, &key)
            .expect("funded duplicate comparison");
            assert_eq!(comparison, Ordering::Equal);
            owner.usage().work_units
        };
        let cancel = Cancel::new();
        // The insertion spends one work unit on its index entry before the
        // comparator. This leaves the comparator exactly one unit short.
        let owner = DiagnosticBudget::new(1_000_000, limits(equal_compare_work), &cancel);
        let mut budget = Admission {
            owner: &owner,
            stopped: None,
        };
        let mut index = GraphIndex::from([(graph_index_hash(&key), vec![(key.clone(), 7)])]);
        let mut provision = CallerKey {
            budget: &mut budget,
        };
        let error = provision.add_index(&mut index, &mut Vec::new(), &key, 9);
        assert!(matches!(error, Err(WireGraphPreparationError::Denied)));
        drop(provision);
        assert!(matches!(budget.stopped, Some(BudgetStop::Accounting(_))));
        assert_eq!(index[&graph_index_hash(&key)][0].1, 7);
        drop(budget);
        assert!(owner.usage().work_units <= equal_compare_work);

        let (cancelled, cancel_stop, cancel_usage) = compare(100_000, true);
        assert!(matches!(cancelled, Err(WireGraphPreparationError::Denied)));
        assert_eq!(
            cancel_stop,
            Some(BudgetStop::Cancelled(CancelCause::Deadline))
        );
        assert_eq!(cancel_usage.work_units, 0);
    }

    type PaidFixtureOutcome = (
        Option<Vec<NodeKey>>,
        Option<BudgetStop>,
        fsl_foundation::budget::DiagnosticUsage,
        Option<CancelCause>,
    );

    /// Bypass the public paid dispatch and explicitly select its original scanner.
    /// The empty-row fixture needs only the owner's copy/container protocol;
    /// it has no slot-bearing ID and needs no slot-index state machine.
    fn original_scanner_fixture_reference(
        ids: &[CheckedNodeId],
        empty_rows: bool,
        budget: &mut Admission<'_>,
    ) -> Result<WireGraph, WireGraphPreparationError> {
        let mut provision = CallerKey { budget };
        if !empty_rows {
            return build_with_indices(ids.iter(), &mut provision, indices);
        }
        let mut borrowed = Vec::new();
        for id in ids {
            provision.work()?;
            provision.room(&mut borrowed)?;
            borrowed.push(id);
        }
        let mut copied = Vec::new();
        for id in borrowed {
            provision.work()?;
            let mut copy = provision.copy_id(id)?;
            resolve_slots_using(&mut copy, &[], &mut provision)?;
            provision.room(&mut copied)?;
            copied.push(copy);
        }
        let mut graph = build_with_indices(copied.iter(), &mut provision, indices)?;
        for _ in ids {
            let row = provision.copy_row(&[])?;
            provision.room(&mut graph.rows)?;
            graph.rows.push(row);
        }
        graph.slots = SlotIndex::Caller(Vec::new());
        for id in ids {
            for _ in &id.path {
                provision.work()?;
            }
        }
        Ok(graph)
    }

    fn run_paid_shared_fixture(
        ids: &[CheckedNodeId],
        reference: bool,
        empty_rows: bool,
        bytes: u64,
        work: u64,
        cancelled: bool,
    ) -> PaidFixtureOutcome {
        let cancel = Cancel::new();
        if cancelled {
            cancel.cancel(CancelCause::Deadline);
        }
        let owner = DiagnosticBudget::new(bytes, limits(work), &cancel);
        let mut budget = Admission {
            owner: &owner,
            stopped: None,
        };
        let result = if reference {
            original_scanner_fixture_reference(ids, empty_rows, &mut budget)
        } else if empty_rows {
            let rows = vec![Vec::new(); ids.len()];
            WireGraph::try_with_operand_rows(ids.iter(), &rows, &mut budget)
        } else {
            WireGraph::try_new_with(ids.iter(), &mut budget)
        };
        let keys = match result {
            Ok(graph) => Some(graph.keys().to_vec()),
            Err(WireGraphPreparationError::Denied) => None,
            Err(error) => panic!("the finite paid fixture has no structural refusal: {error:?}"),
        };
        assert_eq!(cancel.cause(), cancelled.then_some(CancelCause::Deadline));
        (keys, budget.stopped, owner.usage(), cancel.tripped())
    }

    fn assert_original_scanner_schedule_for_paid_fixture(empty_rows: bool) {
        let shared = Arc::new(id(
            "shared",
            vec![CheckedNodePathSegment::Node(Arc::new(id(
                "leaf",
                Vec::new(),
            )))],
        ));
        let ids = [
            id("a", vec![CheckedNodePathSegment::Node(shared.clone())]),
            id("b", vec![CheckedNodePathSegment::Node(shared)]),
        ];
        let run = |reference, bytes, work, cancelled| {
            run_paid_shared_fixture(&ids, reference, empty_rows, bytes, work, cancelled)
        };
        use fsl_foundation::budget::DiagnosticUsage;
        let reference = run(true, 1_000_000, 10_000_000, false);
        assert!(reference.0.is_some());
        assert_eq!(reference.1, None);
        let exact = reference.2;
        assert!(exact.work_units > 0 && exact.retained_bytes > 0);
        eprintln!("original-scanner reference empty_rows={empty_rows}: {exact:?}");
        for (bytes, work) in [
            (exact.retained_bytes, exact.work_units),
            (exact.retained_bytes + 1, exact.work_units),
            (exact.retained_bytes, exact.work_units + 1),
        ] {
            let expected = run(true, bytes, work, false);
            assert_eq!(expected, reference);
            assert_eq!(run(false, bytes, work, false), expected);
        }
        for bytes in [0, exact.retained_bytes - 1] {
            let expected = run(true, bytes, 10_000_000, false);
            assert!(expected.0.is_none());
            assert!(matches!(&expected.1, Some(BudgetStop::Limit(_))));
            assert_eq!(run(false, bytes, 10_000_000, false), expected);
        }
        for work in [0, exact.work_units - 1] {
            let expected = run(true, 1_000_000, work, false);
            assert!(expected.0.is_none());
            assert!(matches!(&expected.1, Some(BudgetStop::Accounting(_))));
            assert_eq!(run(false, 1_000_000, work, false), expected);
        }
        let cancelled = run(true, 1_000_000, 10_000_000, true);
        assert_eq!(cancelled.0, None);
        assert_eq!(
            cancelled.1,
            Some(BudgetStop::Cancelled(CancelCause::Deadline))
        );
        assert_eq!(
            cancelled.2,
            DiagnosticUsage {
                work_units: 0,
                retained_bytes: 0
            }
        );
        // DiagnosticBudget forwards the request cause to its own meter.
        assert_eq!(cancelled.3, None);
        assert_eq!(run(false, 1_000_000, 10_000_000, true), cancelled);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_shared_index_free_subtree_keeps_frozen_charge_schedule() {
        assert_original_scanner_schedule_for_paid_fixture(false);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_empty_rows_keep_original_scanner_charge_schedule() {
        assert_original_scanner_schedule_for_paid_fixture(true);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_original_graph_has_exact_storage_work_and_original_cancel_stops() {
        let ids = [
            id("root", vec![CheckedNodePathSegment::Index(1)]),
            id("leaf", Vec::new()),
        ];
        let run = |bytes, work| {
            let cancel = Cancel::new();
            let owner = DiagnosticBudget::new(bytes, limits(work), &cancel);
            let mut budget = Admission {
                owner: &owner,
                stopped: None,
            };
            let result = WireGraph::try_new_with(ids.iter(), &mut budget);
            (result, budget.stopped, owner.usage(), cancel.tripped())
        };
        let (result, stopped, measured, _) = run(1_000_000, 10_000_000);
        assert!(result.is_ok());
        assert!(stopped.is_none());
        for bound in [0, measured.retained_bytes - 1] {
            let (result, stopped, used, cancel) = run(bound, 10_000_000);
            assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
            assert!(matches!(stopped, Some(BudgetStop::Limit(_))));
            assert!(used.retained_bytes <= bound);
            assert_eq!(cancel, None);
        }
        for bound in [measured.retained_bytes, measured.retained_bytes + 1] {
            let (result, stopped, used, _) = run(bound, measured.work_units);
            assert!(result.is_ok());
            assert!(stopped.is_none());
            assert_eq!(used, measured);
        }
        let (result, stopped, used, _) = run(1_000_000, measured.work_units - 1);
        assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
        assert!(matches!(stopped, Some(BudgetStop::Accounting(_))));
        assert!(used.work_units < measured.work_units);
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let owner = DiagnosticBudget::new(1_000_000, limits(10_000_000), &cancel);
        let mut budget = Admission {
            owner: &owner,
            stopped: None,
        };
        assert!(matches!(
            WireGraph::try_new_with(ids.iter(), &mut budget),
            Err(WireGraphPreparationError::Denied)
        ));
        assert!(matches!(
            budget.stopped,
            Some(BudgetStop::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert_eq!(owner.usage().work_units, 0);
    }

    #[trace("FR-226-AC-16")]
    #[test]
    fn paid_original_graph_preserves_cycle_slot_and_deep_ambiguity_refusals() {
        let cyclic = [id("cycle", vec![CheckedNodePathSegment::Index(0)])];
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(10_000_000, limits(100_000_000), &cancel);
        let mut budget = Admission {
            owner: &owner,
            stopped: None,
        };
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
        assert!(
            budget.stopped.is_none(),
            "structural refusals are not fabricated budget denials"
        );
    }
    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn native_deep_slot_disambiguation_keeps_the_original_refusal_at_exact_bounds() {
        let nested = || {
            let mut current = id("nested", Vec::new());
            for _ in 0..96 {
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
        let run = |retained, work| {
            let cancel = Cancel::new();
            let _counting = cancel.count_charges();
            let owner = DiagnosticBudget::new(retained, limits(work), &cancel);
            let mut budget = Admission {
                owner: &owner,
                stopped: None,
            };
            let result = (|| {
                let graph = WireGraph::try_with_operand_rows(ids.iter(), &rows, &mut budget)?;
                match graph.try_key_with(&ids[0], &mut budget) {
                    Err(WireGraphPreparationError::Wire(WireIdError::OperandSlot { slot: 0 })) => {
                        Ok(())
                    }
                    Err(original) => Err(original),
                    Ok(_) => panic!("equal raw slot forms from different holders remain ambiguous"),
                }
            })();
            assert_eq!(cancel.charges(), 0);
            (result, owner.usage(), budget.stopped)
        };
        let (result, measured, stopped) = run(10_000_000, 100_000_000);
        result.expect("the original typed ambiguity was preserved after paid inspection");
        assert!(stopped.is_none());
        assert!(measured.retained_bytes > 0);
        assert!(measured.work_units > 0);
        for retained in [
            0,
            measured.retained_bytes - 1,
            measured.retained_bytes,
            measured.retained_bytes + 1,
        ] {
            let (result, used, stopped) = run(retained, 100_000_000);
            if retained < measured.retained_bytes {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Limit(original)) = stopped else {
                    panic!("original retention stop");
                };
                assert_eq!(
                    original.setting(),
                    fsl_foundation::Setting::AnalysisRetainedBytes
                );
                assert_eq!(original.configured_bound(), retained);
                assert!(used.retained_bytes <= retained);
            } else {
                result.expect("exact retained prefix reaches the same native ambiguity");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
        for work in [
            0,
            measured.work_units - 1,
            measured.work_units,
            measured.work_units + 1,
        ] {
            let (result, used, stopped) = run(10_000_000, work);
            if work < measured.work_units {
                assert!(matches!(result, Err(WireGraphPreparationError::Denied)));
                let Some(BudgetStop::Accounting(original)) = stopped else {
                    panic!("original work stop");
                };
                assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                assert_eq!(original.limit, work);
                assert!(used.work_units <= work);
            } else {
                result.expect("exact work prefix reaches the same native ambiguity");
                assert!(stopped.is_none());
                assert_eq!(used, measured);
            }
        }
    }
}
