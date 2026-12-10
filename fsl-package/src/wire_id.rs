// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-322 "Operand index segments": the one conversion between a
//! structural [`NodeKey`] and a checked-package [`CheckedNodeId`].
//!
//! A document-held `node_id` holds each operand node as the index segment
//! `{"node": i}`, `i` the operand's position in the same document's
//! `semantic_graph.nodes`. A node-held ID uses `{"operand": k}`, naming
//! entry `k` of its holding node's operand row. The structural key holds the operand's
//! own key instead. [`WireGraph`] is one document's graph: it rebuilds the
//! key of every graph node once, sharing each operand key wherever it is
//! named, and converts any id the document holds in either direction.
//!
//! [`structural_id`] writes the structural form, each operand as a shared
//! [`CheckedNodePathSegment::Node`]; it is what the emitter builds before the
//! graph order (and so every index) is known.
//!
//! Every walk uses an explicit stack, so the depth of an operand chain never
//! consumes the call stack.

use ix_trace_rs::implements;

use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeList};
use std::collections::{BTreeMap, HashMap, TryReserveError};
use std::convert::Infallible;
use std::sync::Arc;

use filament_contract_model::{
    resolve_held_id, CheckedDependencyOperand, CheckedNodeId, CheckedNodePathSegment,
    CheckedOperandEntry, HeldIdRefusal, HeldIn, NativeJoinBudget, NativeJoinChargeKind,
    NativeJoinDeniedCharge, NativeJoinLocus,
};
use filament_exact::{Cancel, CancelCause, InvalidNodeKey, NodeKey, PathSegment};
use filament_semantic_value::identity_limits::IdentityLimits;
use serde::Deserialize;

mod preparation;
pub use preparation::{
    admit_node_key_comparisons_with, compare_node_ids_with, try_clone_node_id_with,
    visit_node_references_with, WireGraphPreparationError,
};

/// Why a node id could not be converted.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum WireIdError {
    /// The graph does not supply exactly one operand row per node.
    #[error("graph has {nodes} nodes but {rows} operand rows")]
    OperandRowCount {
        /// Number of graph nodes.
        nodes: usize,
        /// Number of operand rows.
        rows: usize,
    },
    /// An index segment names no node of the document's graph.
    #[error("index segment {index} names no node of a {len}-node graph")]
    IndexOutOfRange {
        /// The index the segment holds.
        index: u64,
        /// The graph's node count.
        len: usize,
    },
    /// A node-held id spells a path segment its holder does not hold: an index
    /// segment names a node of the document's graph, which only a
    /// document-held id spells (FSpec FR-322), so a node-held id holding one is
    /// refused, whether or not the index is in range.
    #[error("path segment {slot} of a node-held id is not an operand of its holder")]
    NotHeldHere {
        /// The position of the segment in the id's path.
        slot: usize,
    },
    /// Graph node `node` reaches itself through own-path index segments.
    #[error("graph node {node} reaches itself through its own path's index segments")]
    Cycle {
        /// The graph index of the node whose key is defined by itself.
        node: usize,
    },
    /// An index segment was read with no graph to resolve it against.
    #[error("index segment {index} has no graph to resolve against")]
    NoGraph {
        /// The index the segment holds.
        index: u64,
    },
    /// An operand slot was read where only keys are admitted: a slot names an
    /// entry of the holding node's operand row, which this reader never holds.
    #[error("operand slot {slot} has no operand row to resolve against")]
    OperandSlot {
        /// The slot the segment holds.
        slot: u64,
    },
    /// A dependency position was read where only keys are admitted: it names
    /// a node by its position in a dependency's graph, which this reader never
    /// holds.
    #[error("dependency position {package}#{node} has no dependency graph to resolve against")]
    DependencyPosition {
        /// The selected dependency the position is in.
        package: String,
        /// The position in that dependency's graph.
        node: u64,
    },
    /// An operand of the key is not a node of the document's graph, so the
    /// key has no wire form there.
    #[error("operand {operand} of the key is not a node of the graph")]
    OperandNotInGraph {
        /// The operand key.
        operand: NodeKey,
    },
    /// The path holds an operand where a declared, string-only path is
    /// required (a `dependency_reference` `node`).
    #[error("the path of {key} holds an operand where only strings are admitted")]
    NotDeclared {
        /// The key whose path holds an operand.
        key: NodeKey,
    },
    /// The rebuilt key is not a well-formed node identity.
    #[error(transparent)]
    Key(#[from] InvalidNodeKey),
}

/// Structural ids built for one task (an emission, a refinement encoding),
/// each operand id interned: every structural id built through one
/// `StructuralIds` holds one shared operand id per operand node, so building
/// one is linear in its own path and equal operands are one allocation.
#[derive(Debug, Default)]
pub struct StructuralIds {
    interned: std::cell::RefCell<HashMap<NodeKey, Arc<CheckedNodeId>>>,
}

impl StructuralIds {
    /// Read identities emitted by this task while retaining the original
    /// operand keys. An inspection view can then share its nested keys with
    /// the source graph as well as with its other inspection entries.
    pub fn key_reader(&self) -> StructuralKeys {
        StructuralKeys {
            by_operand: self
                .interned
                .borrow()
                .iter()
                .map(|(key, id)| (Arc::as_ptr(id), (id.clone(), key.clone())))
                .collect(),
        }
    }

    /// The structural form of `key`: each operand is a
    /// [`CheckedNodePathSegment::Node`] holding the operand's own id, shared
    /// with every other id built here that names that operand.
    pub fn id(&self, key: &NodeKey) -> CheckedNodeId {
        match materialize_id(key, &mut self.interned.borrow_mut(), &mut Unmetered) {
            Ok(id) => id,
            Err(never) => match never {},
        }
    }
}

/// The structural form of `key` on its own: [`StructuralIds::id`] with
/// operands shared within this one id.
pub fn structural_id(key: &NodeKey) -> CheckedNodeId {
    StructuralIds::default().id(key)
}

/// A structural-id materialization stopped before an unpaid allocation.
#[derive(Debug, thiserror::Error)]
pub enum StructuralIdMaterializationError {
    /// The caller's actual native ledger denied its next logical charge.
    #[error("native structural-id charge denied: {0:?}")]
    Budget(NativeJoinDeniedCharge),
    /// A paid working list or package string could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] TryReserveError),
}

/// Materialize the original structural identity under the caller's one budget.
///
/// Work visits and copies are charged before they happen. Logical storage
/// charges cover each temporary container, its reserved entries, every owned
/// UTF-8 byte, and each newly retained shared id/cache entry. The conversion
/// never resets the ledger and uses the same identity traversal and operand
/// interning as [`structural_id`]. It does not meter a later encoder's heap.
///
/// # Errors
///
/// The original native denial or a paid list/string reservation failure.
pub fn try_structural_id(
    key: &NodeKey,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<CheckedNodeId, StructuralIdMaterializationError> {
    let mut provision = Metered { budget, locus };
    provision.storage(1)?;
    materialize_id(key, &mut HashMap::new(), &mut provision)
}

trait Materialization {
    type Error;

    fn work(&mut self, amount: u128) -> Result<(), Self::Error>;
    fn storage(&mut self, amount: u128) -> Result<(), Self::Error>;
    fn room<T>(&mut self, list: &mut Vec<T>, additional: usize) -> Result<(), Self::Error>;
    fn text(&mut self, text: &str) -> Result<Arc<str>, Self::Error>;
    fn cache_room(
        &mut self,
        cache: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    ) -> Result<(), Self::Error>;

    fn path(&mut self, key: &NodeKey) -> Result<Vec<PathSegment>, Self::Error> {
        self.storage(1)?;
        let mut segments = key.view().path();
        loop {
            self.work(1)?;
            let Some(segment) = segments.next() else {
                break;
            };
            self.storage(1)?;
            if let filament_exact::PathSegmentView::Text(text) = segment {
                self.storage(2 + text.len() as u128)?;
                self.work(text.len() as u128)?;
            }
        }
        // The kernel copies exactly these direct text segments; nested keys
        // are shallow owner handles. All logical copies were paid above.
        Ok(key.path())
    }
}

struct Unmetered;

impl Materialization for Unmetered {
    type Error = Infallible;

    fn work(&mut self, _: u128) -> Result<(), Infallible> {
        Ok(())
    }
    fn storage(&mut self, _: u128) -> Result<(), Infallible> {
        Ok(())
    }
    fn room<T>(&mut self, list: &mut Vec<T>, additional: usize) -> Result<(), Infallible> {
        list.reserve(additional);
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<Arc<str>, Infallible> {
        Ok(Arc::from(text))
    }
    fn cache_room(
        &mut self,
        _: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    ) -> Result<(), Infallible> {
        Ok(())
    }
}

struct Metered<'a> {
    budget: &'a mut NativeJoinBudget,
    locus: NativeJoinLocus,
}

impl Materialization for Metered<'_> {
    type Error = StructuralIdMaterializationError;

    fn work(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.budget
            .accounted_charge(NativeJoinChargeKind::Work, amount, self.locus)
            .map_err(StructuralIdMaterializationError::Budget)
    }
    fn storage(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.budget
            .accounted_charge(NativeJoinChargeKind::Storage, amount, self.locus)
            .map_err(StructuralIdMaterializationError::Budget)
    }
    fn room<T>(&mut self, list: &mut Vec<T>, additional: usize) -> Result<(), Self::Error> {
        let Some(needed) = list.len().checked_add(additional) else {
            self.storage(list.len() as u128 + additional as u128)?;
            list.try_reserve_exact(additional)?;
            return Ok(());
        };
        if needed > list.capacity() {
            let target = needed.max(list.capacity().saturating_mul(2));
            self.storage(target as u128)?;
            list.try_reserve_exact(target - list.len())?;
        }
        Ok(())
    }
    fn text(&mut self, text: &str) -> Result<Arc<str>, Self::Error> {
        self.storage(2 + text.len() as u128)?;
        self.work(text.len() as u128)?;
        let mut owned = String::new();
        owned.try_reserve_exact(text.len())?;
        owned.push_str(text);
        Ok(Arc::from(owned.into_boxed_str()))
    }
    fn cache_room(
        &mut self,
        cache: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    ) -> Result<(), Self::Error> {
        // One retained map entry. Payload/path strings and shared id are
        // charged separately; this is logical storage, not a table-layout estimate.
        self.storage(1)?;
        cache.try_reserve(1)?;
        Ok(())
    }
}

fn materialize_id<P: Materialization>(
    key: &NodeKey,
    done: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    provision: &mut P,
) -> Result<CheckedNodeId, P::Error> {
    provision.work(1)?;
    let segments = provision.path(key)?;
    provision.storage(1)?;
    let mut path = Vec::new();
    provision.room(&mut path, segments.len())?;
    for segment in segments {
        provision.work(1)?;
        path.push(match segment {
            PathSegment::Text(text) => CheckedNodePathSegment::Name(text.into()),
            PathSegment::Node(operand) => {
                CheckedNodePathSegment::Node(intern(done, &operand, provision)?)
            }
        });
    }
    Ok(CheckedNodeId {
        package: provision.text(key.package())?,
        path,
        ordinal: key.ordinal(),
    })
}

/// The one shared iterative operand conversion, with allocation policy kept
/// separate from structural identity decisions.
fn intern<P: Materialization>(
    done: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    key: &NodeKey,
    provision: &mut P,
) -> Result<Arc<CheckedNodeId>, P::Error> {
    provision.storage(1)?;
    let mut pending = Vec::new();
    provision.room(&mut pending, 1)?;
    pending.push((key.clone(), false));
    while let Some((node, expanded)) = pending.pop() {
        provision.work(1)?;
        if done.contains_key(&node) {
            continue;
        }
        let path = provision.path(&node)?;
        if !expanded {
            provision.room(&mut pending, 1)?;
            pending.push((node.clone(), true));
            for segment in &path {
                provision.work(1)?;
                if let PathSegment::Node(operand) = segment {
                    if !done.contains_key(operand) {
                        provision.room(&mut pending, 1)?;
                        pending.push((operand.clone(), false));
                    }
                }
            }
            continue;
        }
        provision.storage(1)?;
        let mut converted = Vec::new();
        provision.room(&mut converted, path.len())?;
        for segment in path {
            provision.work(1)?;
            converted.push(match segment {
                PathSegment::Text(text) => CheckedNodePathSegment::Name(text.into()),
                PathSegment::Node(operand) => CheckedNodePathSegment::Node(done[&operand].clone()),
            });
        }
        let id = CheckedNodeId {
            package: provision.text(node.package())?,
            path: converted,
            ordinal: node.ordinal(),
        };
        provision.storage(1)?;
        provision.cache_room(done)?;
        done.insert(node, Arc::new(id));
    }
    Ok(done[key].clone())
}

/// The structural keys of structural ids, each distinct operand id converted
/// once (by identity of its shared allocation), so converting every id of a
/// package is linear in the package. The memo holds each allocation it keys
/// by, so no address it has seen is reused while it lives.
#[derive(Default)]
pub struct StructuralKeys {
    by_operand: HashMap<*const CheckedNodeId, (Arc<CheckedNodeId>, NodeKey)>,
}

/// Why a bounded structural-key conversion stopped.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum StructuralKeyMaterializationError {
    /// A reference is not a document-independent structural identity.
    #[error(transparent)]
    Wire(#[from] WireIdError),
    /// The caller's original cumulative native allowance denied a charge.
    #[error(
        "native structural-key charge denied: {denied:?} (bound {configured_bound}, locus {locus:?})"
    )]
    Budget {
        /// The original first unpaid resource and attempted cumulative amount.
        denied: NativeJoinDeniedCharge,
        /// The original configured bound for that resource.
        configured_bound: u64,
        /// The original non-owning locus on the shared invocation ledger.
        locus: Option<NativeJoinLocus>,
    },
    /// A prepaid working container or string could not reserve storage.
    #[error(transparent)]
    Allocation(#[from] TryReserveError),
}

trait KeyProvision {
    type Error: From<WireIdError>;
    fn retain(&mut self, _amount: u128) -> Result<(), Self::Error> {
        Ok(())
    }
    fn work(&mut self) -> Result<(), Self::Error>;
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error>;
    fn text(&mut self, value: &str) -> Result<String, Self::Error>;
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error>;
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error>;
}

trait KeyWork: KeyProvision {
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error>;
}

struct UnmeteredKey;

impl KeyProvision for UnmeteredKey {
    type Error = WireIdError;
    fn work(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        list.reserve(1);
        Ok(())
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        Ok(value.to_owned())
    }
    fn cache_room(&mut self, _: &mut StructuralKeys) -> Result<(), Self::Error> {
        Ok(())
    }
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        Ok(NodeKey::new(package, path, ordinal)?)
    }
}

impl KeyWork for UnmeteredKey {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        Ok(Arc::clone(value))
    }
}

struct MeteredKey<'a> {
    budget: &'a mut NativeJoinBudget,
    locus: NativeJoinLocus,
}

impl MeteredKey<'_> {
    fn charge(
        &mut self,
        kind: NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), StructuralKeyMaterializationError> {
        self.budget
            .accounted_charge(kind, amount, self.locus)
            .map_err(|denied| StructuralKeyMaterializationError::Budget {
                configured_bound: match denied.kind {
                    NativeJoinChargeKind::Work => self.budget.work_limit(),
                    NativeJoinChargeKind::Storage => self.budget.storage_limit(),
                },
                locus: self.budget.first_unpaid_locus(),
                denied,
            })
    }
    fn storage(&mut self, amount: u128) -> Result<(), StructuralKeyMaterializationError> {
        self.charge(NativeJoinChargeKind::Storage, amount)
    }
}

impl KeyProvision for MeteredKey<'_> {
    type Error = StructuralKeyMaterializationError;
    fn retain(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.storage(amount)
    }
    fn work(&mut self) -> Result<(), Self::Error> {
        self.charge(NativeJoinChargeKind::Work, 1)
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        if list.len() == list.capacity() {
            let additional = list.len().max(1);
            self.storage(1 + list.len() as u128 + additional as u128)?;
            list.try_reserve_exact(additional)?;
        }
        Ok(())
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        self.work()?;
        self.charge(NativeJoinChargeKind::Work, value.len() as u128)?;
        if !value.is_empty() {
            self.storage(1 + value.len() as u128)?;
        }
        let mut text = String::new();
        text.try_reserve_exact(value.len())?;
        text.push_str(value);
        Ok(text)
    }
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.storage(1)?;
        cache.by_operand.try_reserve(1)?;
        Ok(())
    }
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        self.work()?;
        NodeKey::try_new_with(package, path, ordinal, &mut |bytes| {
            self.storage(1 + bytes as u128)
        })
        .map_err(|error| match error {
            filament_exact::NodeKeyConstructionError::Policy(error) => error,
            filament_exact::NodeKeyConstructionError::Construction(error) => {
                Self::Error::Wire(WireIdError::Key(error))
            }
        })
    }
}

impl KeyWork for MeteredKey<'_> {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        self.storage(1)?;
        Ok(Arc::clone(value))
    }
}

impl StructuralKeys {
    /// The key of `id`, which holds no index segment.
    ///
    /// # Errors
    ///
    /// [`WireIdError::NoGraph`] at an index segment, or [`WireIdError::Key`].
    pub fn key(&mut self, id: &CheckedNodeId) -> Result<NodeKey, WireIdError> {
        self.key_with(id, &mut UnmeteredKey)
    }

    /// Convert only this identity's requested shared descendants under the
    /// caller's cumulative allowance. Cached operands retain their paid keys;
    /// each actual new copy/reservation is prepaid, including Exact's opaque
    /// constructor reservations. No package graph or fresh budget is built.
    pub fn try_key(
        &mut self,
        id: &CheckedNodeId,
        budget: &mut NativeJoinBudget,
        locus: NativeJoinLocus,
    ) -> Result<NodeKey, StructuralKeyMaterializationError> {
        self.key_with(id, &mut MeteredKey { budget, locus })
    }

    fn key_with<P: KeyProvision>(
        &mut self,
        id: &CheckedNodeId,
        provision: &mut P,
    ) -> Result<NodeKey, P::Error> {
        provision.work()?;
        // Explicit post-order over operand allocations not yet converted.
        let mut pending = Vec::new();
        for segment in &id.path {
            provision.work()?;
            if let CheckedNodePathSegment::Node(operand) = segment {
                provision.room(&mut pending)?;
                pending.push((Arc::clone(operand), false));
            }
        }
        while let Some((node, expanded)) = pending.pop() {
            provision.work()?;
            if self.by_operand.contains_key(&Arc::as_ptr(&node)) {
                continue;
            }
            if !expanded {
                provision.room(&mut pending)?;
                pending.push((Arc::clone(&node), true));
                for segment in &node.path {
                    provision.work()?;
                    if let CheckedNodePathSegment::Node(operand) = segment {
                        if !self.by_operand.contains_key(&Arc::as_ptr(operand)) {
                            provision.room(&mut pending)?;
                            pending.push((Arc::clone(operand), false));
                        }
                    }
                }
                continue;
            }
            let key = self.shallow(&node, provision)?;
            provision.cache_room(self)?;
            self.by_operand.insert(Arc::as_ptr(&node), (node, key));
        }
        self.shallow(id, provision)
    }

    /// The key of `id`, every operand already converted.
    fn shallow<P: KeyProvision>(
        &self,
        id: &CheckedNodeId,
        provision: &mut P,
    ) -> Result<NodeKey, P::Error> {
        let mut path = Vec::new();
        for segment in &id.path {
            provision.work()?;
            provision.room(&mut path)?;
            path.push(match segment {
                CheckedNodePathSegment::Name(name) => PathSegment::Text(provision.text(name)?),
                CheckedNodePathSegment::Index(index) => {
                    return Err(WireIdError::NoGraph { index: *index }.into());
                }
                CheckedNodePathSegment::Operand(slot) => {
                    return Err(WireIdError::OperandSlot { slot: *slot }.into());
                }
                CheckedNodePathSegment::Dependency { package, node } => {
                    return Err(WireIdError::DependencyPosition {
                        package: provision.text(package)?,
                        node: *node,
                    }
                    .into());
                }
                CheckedNodePathSegment::Node(operand) => {
                    PathSegment::Node(self.by_operand[&Arc::as_ptr(operand)].1.clone())
                }
            });
        }
        let package = provision.text(&id.package)?;
        provision.key(package, path, id.ordinal)
    }
}

/// The wire form of a declared node's key, whose path is its declaration
/// path, all strings: a `dependency_reference` `node` (FR-322 "Dependency
/// references").
///
/// # Errors
///
/// [`WireIdError::NotDeclared`] when the path holds an operand.
pub fn declared_id(key: &NodeKey) -> Result<CheckedNodeId, WireIdError> {
    let path = key
        .view()
        .path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => {
                Ok(CheckedNodePathSegment::Name(text.into()))
            }
            filament_exact::PathSegmentView::Node(_) => {
                Err(WireIdError::NotDeclared { key: key.clone() })
            }
        })
        .collect::<Result<_, _>>()?;
    Ok(CheckedNodeId {
        package: key.package().into(),
        path,
        ordinal: key.ordinal(),
    })
}

/// The key of `id` when it holds no index segment: a structural id, or the
/// id of a declared node. This is the one conversion from a structural id to
/// a [`NodeKey`] (FSpec FR-322 "Operand index segments"): it accepts name and
/// node segments, and refuses an index, operand or dependency segment, which
/// a holder resolves first ([`WireGraph`], [`resolve_held_id`]).
///
/// # Errors
///
/// [`WireIdError::NoGraph`] at an index segment, or [`WireIdError::Key`].
pub fn structural_key(id: &CheckedNodeId) -> Result<NodeKey, WireIdError> {
    StructuralKeys::default().key(id)
}

/// The refusal of [`resolve_held_id`] on `id`, as the wire error that names
/// the segment `refusal` points at. `len` is the holding graph's node count and
/// `row` the holding node's operand row when the id is node-held.
fn held_error(
    id: &CheckedNodeId,
    refusal: HeldIdRefusal,
    len: usize,
    row: Option<&[CheckedOperandEntry]>,
) -> WireIdError {
    let at = |slot: usize| id.path.get(slot);
    match refusal {
        HeldIdRefusal::Foreign { package, node } => WireIdError::DependencyPosition {
            package: package.to_string(),
            node,
        },
        // A node-held id holds operand slots only: an index segment, in range
        // or not, is the document's form and not the holder's.
        HeldIdRefusal::NotHeldHere { slot }
            if row.is_some() && matches!(at(slot), Some(CheckedNodePathSegment::Index(_))) =>
        {
            WireIdError::NotHeldHere { slot }
        }
        HeldIdRefusal::NotHeldHere { slot } | HeldIdRefusal::OutOfRange { slot } => {
            match at(slot) {
                Some(CheckedNodePathSegment::Index(index)) => {
                    WireIdError::IndexOutOfRange { index: *index, len }
                }
                Some(CheckedNodePathSegment::Operand(operand)) => {
                    match row
                        .and_then(|row| usize::try_from(*operand).ok().and_then(|at| row.get(at)))
                    {
                        Some(CheckedOperandEntry::Node(index)) => {
                            WireIdError::IndexOutOfRange { index: *index, len }
                        }
                        _ => WireIdError::OperandSlot { slot: *operand },
                    }
                }
                _ => WireIdError::OperandSlot { slot: slot as u64 },
            }
        }
    }
}

/// Why a slot key's assumptions differ from the declaration-derived slots.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum AssumptionsRefusal {
    /// The key carries no assumptions but the declaration derives some.
    #[error("missing declaration-derived assumption slots")]
    Missing,
    /// The assumptions are not an array.
    #[error("assumptions must be slot indices")]
    NotSlotIndices,
    /// The assumptions differ from the derived slots.
    #[error("assumptions differ from the declaration-derived slots")]
    Differ,
}

/// Why a canonical document's operand index segments cannot be walked.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum OperandIndexError {
    /// The bytes are no canonical document.
    #[error("invalid canonical operand index")]
    Unreadable,
    /// An index segment is not a number.
    #[error("invalid canonical operand index")]
    IndexNotNumber,
    /// An index segment is not an unsigned integer.
    #[error("invalid canonical operand index")]
    IndexNotU64,
    /// A dependency position names no package string.
    #[error("invalid canonical dependency package")]
    DependencyPackage,
}

/// Why a checked-package document or JSON id has no graph or id conversion.
#[derive(Debug, thiserror::Error)]
pub enum WireGraphError {
    /// The original cumulative native allowance refused materialization.
    #[error(transparent)]
    Materialization(#[from] StructuralKeyMaterializationError),
    /// The original invocation stop handle was observed.
    #[error("identity projection cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// Original caller-funded key traversal could not be completed.
    #[error(transparent)]
    Preparation(#[from] WireGraphPreparationError),
    /// A structural identity exceeded the invocation's identity byte bound.
    #[error(transparent)]
    IdentityLimit(filament_canonical::LimitExceeded),
    /// The shared canonical encoder refused an admitted projection.
    #[error(transparent)]
    Canonical(filament_canonical::Error),
    /// Component metadata does not name the claim's authenticated owner.
    #[error("component package differs from the claim owner")]
    ComponentPackage,
    /// The document is no JSON of the graph's shape.
    #[error("{0}")]
    Document(serde_json::Error),
    /// The document has no `semantic_graph.nodes` array.
    #[error("the document has no semantic_graph.nodes array")]
    NoNodes,
    /// A graph node has no `node_id`.
    #[error("a semantic_graph node has no node_id")]
    NodeWithoutId,
    /// A JSON node id is unreadable.
    #[error("{0}")]
    NodeIdRead(serde_json::Error),
    /// The `operand_rows` are unreadable.
    #[error("{0}")]
    OperandRows(serde_json::Error),
    /// A resolved node id does not write as JSON.
    #[error("{0}")]
    IdWrite(serde_json::Error),
    /// A structural key does not convert to or from its JSON form.
    #[error("{0}")]
    NodeWire(fsl_foundation::node_wire::NodeWireError),
    /// A node id has no key or wire form in the graph.
    #[error(transparent)]
    Id(#[from] WireIdError),
    /// A component key's assumptions differ from the declared slots.
    #[error(transparent)]
    Assumptions(#[from] AssumptionsRefusal),
}

/// The JSON node id `value` as a [`CheckedNodeId`], read from the borrowed
/// tree: writing it out as text first would recurse once per level of
/// whatever it holds (ADR-030 D-1), and a flat node id does not.
fn id_of_value(value: &serde_json::Value) -> Result<CheckedNodeId, WireGraphError> {
    CheckedNodeId::deserialize(value).map_err(WireGraphError::NodeIdRead)
}

/// The index segments `id` holds anywhere in its path, in path order.
#[implements("FR-226-AC-13")]
#[cfg(test)]
#[allow(
    dead_code,
    reason = "called by the 100,000-node wire ID stress test in the test module"
)]
fn index_segments(id: &CheckedNodeId) -> Vec<u64> {
    preparation::index_segments_unmetered(id)
}

#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn admit_id<P: KeyProvision>(id: &CheckedNodeId, provision: &mut P) -> Result<(), P::Error> {
    provision.work()?;
    provision.retain(2 + id.package.len() as u128 + id.path.len() as u128)?;
    for segment in &id.path {
        provision.work()?;
        match segment {
            CheckedNodePathSegment::Name(text) => provision.retain(1 + text.len() as u128)?,
            CheckedNodePathSegment::Dependency { package, .. } => {
                provision.retain(1 + package.len() as u128)?
            }
            _ => {}
        }
    }
    Ok(())
}

#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn index_segments_with<P: KeyProvision>(
    id: &CheckedNodeId,
    provision: &mut P,
) -> Result<Vec<u64>, P::Error> {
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

/// The checked-package document `wire` with every operand slot a node holds
/// replaced by the index segment of the node its row names, and its
/// `operand_rows` removed: the resolved form, in which a node's ids name
/// graph positions directly (IR's `resolved_graph`). A foreign `{package, node}` key holds no slot and is
/// left alone.
///
/// # Errors
///
/// A message when the document has no `semantic_graph.nodes` and
/// `operand_rows` arrays, or a slot names no entry of its node's row.
pub fn resolve_operand_slots(wire: &mut serde_json::Value) -> Result<(), WireGraphError> {
    let graph = WireGraph::of_package_value(wire)?;
    let semantic_graph = &mut wire["semantic_graph"];
    let nodes = semantic_graph["nodes"]
        .as_array_mut()
        .ok_or(WireGraphError::NoNodes)?;
    for (holder, node) in nodes.iter_mut().enumerate() {
        *node = graph.document_value_in_row(holder, node)?;
    }
    semantic_graph
        .as_object_mut()
        .unwrap()
        .remove("operand_rows");
    Ok(())
}

/// Walk node-ID paths in canonical order, excluding data and foreign graph
/// references: every document index segment `{"node": i}` is an
/// [`CheckedOperandEntry::Node`], and every dependency position
/// `{"node": j, "package": p}` held in a path is an
/// [`CheckedOperandEntry::Dependency`].
///
/// # Errors
///
/// Refuses an unreadable canonical document or a non-integer index segment.
#[ix_trace_rs::string_edge]
pub fn canonical_operand_entries(
    bytes: &[u8],
    byte_limit: u64,
) -> Result<Vec<CheckedOperandEntry>, OperandIndexError> {
    use filament_canonical::{Items, Members, Node, NodeRef};
    enum Pending<'a> {
        Value(NodeRef<'a>),
        Members(Members<'a>),
        Items(Items<'a>),
    }
    let document =
        filament_canonical::read(bytes, byte_limit).map_err(|_| OperandIndexError::Unreadable)?;
    let mut pending = vec![Pending::Value(document.root())];
    let mut indices = Vec::new();
    while let Some(next) = pending.pop() {
        match next {
            Pending::Value(value) => match value.node() {
                Node::Object(members) => {
                    let member_count = members.clone().count();
                    if (member_count == 2
                        || (member_count == 3
                            && value.get("term").is_some_and(|term| {
                                matches!(term.node(), Node::String("dependency_reference"))
                            })))
                        && value.get("package").is_some()
                        && value.get("node").is_some()
                    {
                        continue;
                    }
                    let is_id = member_count == 3
                        && value.get("package").is_some()
                        && value.get("ordinal").is_some()
                        && value.get("path").is_some();
                    if is_id {
                        let Some(path) = value.get("path") else {
                            continue;
                        };
                        let Node::Array(segments) = path.node() else {
                            continue;
                        };
                        for segment in segments {
                            if let Some(index) = segment.get("node") {
                                let Node::Number(number) = index.node() else {
                                    return Err(OperandIndexError::IndexNotNumber);
                                };
                                let node: u64 = number
                                    .text()
                                    .parse()
                                    .map_err(|_| OperandIndexError::IndexNotU64)?;
                                indices.push(match segment.get("package") {
                                    None => CheckedOperandEntry::Node(node),
                                    Some(package) => {
                                        let Node::String(package) = package.node() else {
                                            return Err(OperandIndexError::DependencyPackage);
                                        };
                                        CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                                            package: package.into(),
                                            node,
                                        })
                                    }
                                });
                            }
                        }
                    } else {
                        pending.push(Pending::Members(members));
                    }
                }
                Node::Array(items) => pending.push(Pending::Items(items)),
                Node::Null | Node::Bool(_) | Node::Number(_) | Node::String(_) => {}
            },
            Pending::Members(mut members) => {
                if let Some((_, value)) = members.next() {
                    pending.push(Pending::Members(members));
                    pending.push(Pending::Value(value));
                }
            }
            Pending::Items(mut items) => {
                if let Some(value) = items.next() {
                    pending.push(Pending::Items(items));
                    pending.push(Pending::Value(value));
                }
            }
        }
    }
    Ok(indices)
}

/// FR-322 "Operand index segments": `node`, one semantic node as JSON, with
/// every index segment of every node id it holds replaced by an operand slot
/// numbered by first occurrence in the node's canonical (RFC 8785) member
/// order, and the row listing the graph index each slot names. The emitter
/// uses the same canonical index walk, so an authored document and an
/// emitted one number slots identically. An `{package, node}` foreign key
/// keeps its index segments: they name the dependency's graph.
pub fn number_index_segments(node: &mut serde_json::Value) -> Vec<u64> {
    use serde_json::Value;
    let bytes = filament_canonical::to_vec(&*node, filament_canonical::Limits::new(u64::MAX))
        .expect("a JSON inspection value has a canonical encoding");
    let mut row = Vec::new();
    let mut slots = HashMap::new();
    for index in canonical_operand_entries(&bytes, u64::MAX)
        .expect("a resolved inspection value has integer graph indices")
        .into_iter()
        .filter_map(|entry| match entry {
            CheckedOperandEntry::Node(index) => Some(index),
            CheckedOperandEntry::Dependency(_) => None,
        })
    {
        if let std::collections::hash_map::Entry::Vacant(entry) = slots.entry(index) {
            entry.insert(u64::try_from(row.len()).expect("operand row length fits a graph index"));
            row.push(index);
        }
    }
    let mut pending = vec![node];
    while let Some(current) = pending.pop() {
        match current {
            Value::Array(items) => pending.extend(items.iter_mut()),
            Value::Object(object) => {
                let is_id = object.len() == 3
                    && object.contains_key("package")
                    && object.contains_key("path")
                    && object.contains_key("ordinal");
                if is_id {
                    if let Some(Value::Array(path)) = object.get_mut("path") {
                        for segment in path.iter_mut() {
                            let index = segment
                                .as_object()
                                .filter(|member| member.len() == 1)
                                .and_then(|member| member.get("node"))
                                .and_then(Value::as_u64);
                            if let Some(index) = index {
                                *segment = serde_json::json!({"operand": slots[&index]});
                            }
                        }
                    }
                } else if !foreign_id_container(object) {
                    pending.extend(object.values_mut());
                }
            }
            _ => {}
        }
    }
    row
}

/// The inverse of [`resolve_operand_slots`] for a document authored in
/// resolved form: when it has `semantic_graph.nodes` and no `operand_rows`,
/// each node is written through [`number_index_segments`] and `operand_rows`
/// is added. Any other document is left alone.
pub fn write_operand_rows(wire: &mut serde_json::Value) {
    let Some(graph) = wire.get_mut("semantic_graph") else {
        return;
    };
    if graph.get("operand_rows").is_some() {
        return;
    }
    let Some(nodes) = graph
        .get_mut("nodes")
        .and_then(serde_json::Value::as_array_mut)
    else {
        return;
    };
    let rows: Vec<Vec<u64>> = nodes.iter_mut().map(number_index_segments).collect();
    graph["operand_rows"] = serde_json::json!(rows);
}

#[cfg(any(test, feature = "test-support"))]
/// The checked-package document `bytes` as JSON in its resolved form
/// ([`resolve_operand_slots`]).
///
/// # Errors
///
/// The JSON reader's message, or the [`resolve_operand_slots`] refusal.
pub fn resolved_package_value(bytes: &[u8]) -> Result<serde_json::Value, WireGraphError> {
    let mut wire: serde_json::Value =
        serde_json::from_slice(bytes).map_err(WireGraphError::Document)?;
    resolve_operand_slots(&mut wire)?;
    Ok(wire)
}

/// Whether `value` is a node id object whose path holds a nested node id: the
/// structural form an engine builds before the graph order is known.
fn is_nested_structural(value: &serde_json::Value) -> bool {
    value
        .get("path")
        .and_then(serde_json::Value::as_array)
        .is_some_and(|path| {
            path.iter().any(|segment| {
                segment.get("package").is_some()
                    && segment.get("path").is_some()
                    && segment.get("ordinal").is_some()
            })
        })
}

/// Whether `object` is a foreign id container, `{package, node}` or a
/// `dependency_reference`: it names a node of another package by string, and
/// no id walk converts what it holds.
pub fn foreign_id_container(object: &serde_json::Map<String, serde_json::Value>) -> bool {
    (object.len() == 2
        || (object.len() == 3
            && object.get("term").and_then(serde_json::Value::as_str)
                == Some("dependency_reference")))
        && object.contains_key("package")
        && object.contains_key("node")
}

/// Whether `object` is an FSpec FR-412 certificate identity, `{node_id,
/// model, ordinal}`. Its `node_id` is certificate identity JSON, the FR-201
/// structural id with every operand nested (FSpec `CertificateNodeId`), and
/// never a document-held id, so no id walk converts what it holds.
pub fn certificate_identity(object: &serde_json::Map<String, serde_json::Value>) -> bool {
    object.len() == 3
        && object.contains_key("node_id")
        && object.contains_key("model")
        && object.contains_key("ordinal")
}

/// Why a component-guarantee slot key (FSpec FR-322 "Scope") has no
/// structural form.
#[derive(Debug, thiserror::Error)]
pub enum ComponentKeyRefusal {
    /// The key's guarantee names no component, or its subject identity
    /// carries a package other than the component's: `invalid_runtime_input`
    /// / `invalid-value` at the key, before any range check.
    #[error("the key's subject identity is not that of the guarantee's component package")]
    Package,
    /// An index segment is not below the component graph's node count:
    /// `malformed_wire`, with no cause, at the `node` member `pointer` names,
    /// relative to the key.
    #[error("index segment {index} at {pointer} names no node of a {len}-node component graph")]
    IndexOutOfRange {
        /// The RFC 6901 pointer of the segment's `node` member, relative to
        /// the key.
        pointer: String,
        /// The index the segment holds.
        index: u64,
        /// The component graph's node count.
        len: usize,
    },
    /// Some other id of the key does not resolve.
    #[error("{0}")]
    Unresolved(WireGraphError),
}

/// The package identity a `component-guarantee` key's subject identity
/// carries: the subject identity of a component is `<package> using <model>`.
/// `None` when the key carries no subject identity.
#[implements("FR-1044-AC-15")]
pub fn key_subject_package(key: &serde_json::Value) -> Option<&str> {
    let identity = key["temporal"]["subject"]["identity"].as_str()?;
    Some(
        identity
            .split_once(" using ")
            .map_or(identity, |(package, _)| package),
    )
}

/// Whether `value` holds an index segment `{"node": i}` in a node id's path.
pub fn key_holds_index_segment(value: &serde_json::Value) -> bool {
    let mut pending = vec![value];
    while let Some(current) = pending.pop() {
        match current {
            serde_json::Value::Object(members) => {
                let indexed = members
                    .get("path")
                    .and_then(serde_json::Value::as_array)
                    .is_some_and(|path| {
                        path.iter().any(|segment| {
                            segment.as_object().is_some_and(|segment| {
                                segment.len() == 1 && segment.contains_key("node")
                            })
                        })
                    });
                if indexed {
                    return true;
                }
                pending.extend(members.values());
            }
            serde_json::Value::Array(items) => pending.extend(items.iter()),
            _ => {}
        }
    }
    false
}

/// One step of an RFC 6901 pointer, ordered as the document's canonical
/// bytes order it: array positions numerically, member names bytewise.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Step {
    Position(usize),
    Name(String),
}

fn pointer_of(steps: &[Step]) -> String {
    steps
        .iter()
        .map(|step| match step {
            Step::Position(at) => format!("/{at}"),
            Step::Name(name) => format!("/{}", name.replace('~', "~0").replace('/', "~1")),
        })
        .collect()
}

/// The RFC 6901 pointer, relative to `value`, of the `node` member of the
/// first index segment (`{"node": i}`, `i` not below `len`) in a node id's
/// `path` anywhere under `value`, in the order of the document's canonical
/// bytes, with that index.
fn out_of_range_segment(value: &serde_json::Value, len: usize) -> Option<(String, u64)> {
    let mut pending: Vec<(Vec<Step>, &serde_json::Value)> = vec![(Vec::new(), value)];
    let mut found: Option<(Vec<Step>, u64)> = None;
    while let Some((steps, current)) = pending.pop() {
        match current {
            serde_json::Value::Object(members) => {
                if let Some(path) = members.get("path").and_then(serde_json::Value::as_array) {
                    for (at, segment) in path.iter().enumerate() {
                        let Some(index) = segment
                            .as_object()
                            .filter(|segment| segment.len() == 1)
                            .and_then(|segment| segment.get("node"))
                            .and_then(serde_json::Value::as_u64)
                        else {
                            continue;
                        };
                        if usize::try_from(index).map_or(true, |index| index >= len) {
                            let mut here = steps.clone();
                            here.extend([
                                Step::Name("path".to_owned()),
                                Step::Position(at),
                                Step::Name("node".to_owned()),
                            ]);
                            if found.as_ref().is_none_or(|(best, _)| here < *best) {
                                found = Some((here, index));
                            }
                        }
                    }
                }
                for (name, member) in members {
                    let mut here = steps.clone();
                    here.push(Step::Name(name.clone()));
                    pending.push((here, member));
                }
            }
            serde_json::Value::Array(items) => {
                for (at, item) in items.iter().enumerate() {
                    let mut here = steps.clone();
                    here.push(Step::Position(at));
                    pending.push((here, item));
                }
            }
            _ => {}
        }
    }
    found.map(|(steps, index)| (pointer_of(&steps), index))
}

/// FSpec FR-322 "Scope" (NI-28): the key of a `component-guarantee` slot
/// carries the subject identity of the package of the slot's component
/// (`package`, `None` when the guarantee names no `components` entry).
///
/// # Errors
///
/// [`ComponentKeyRefusal::Package`].
#[implements("FR-1044-AC-15")]
#[implements("FSpec-FR-492-AC-18")]
pub fn check_component_key_package(
    package: Option<&str>,
    key: &serde_json::Value,
) -> Result<(), ComponentKeyRefusal> {
    let Some(package) = package else {
        return Err(ComponentKeyRefusal::Package);
    };
    if key_subject_package(key) != Some(package)
        || key
            .get("component_package")
            .and_then(serde_json::Value::as_str)
            .is_some_and(|component_package| component_package != package)
    {
        return Err(ComponentKeyRefusal::Package);
    }
    Ok(())
}

/// Check the slot indices against the owning declaration's derived vector.
/// Equality also binds each index to that declaration's component guarantee,
/// rather than resolving an integer in a package's semantic graph.
#[implements("FR-530-AC-10", "FR-1044-AC-15")]
#[implements("FSpec-FR-492-AC-18")]
fn check_component_assumptions(
    key: &serde_json::Value,
    expected: &[usize],
) -> Result<(), AssumptionsRefusal> {
    let carried = key
        .pointer(ASSUMPTIONS)
        .ok_or(AssumptionsRefusal::Missing)?;
    let slots = carried
        .as_array()
        .ok_or(AssumptionsRefusal::NotSlotIndices)?;
    if slots.len() != expected.len() || !expected.windows(2).all(|pair| pair[0] < pair[1]) {
        return Err(AssumptionsRefusal::Differ);
    }
    for (slot, expected) in slots.iter().zip(expected) {
        if slot.as_u64().and_then(|slot| usize::try_from(slot).ok()) != Some(*expected) {
            return Err(AssumptionsRefusal::Differ);
        }
    }
    Ok(())
}

/// FSpec FR-322 "Scope": the structural form of the `component-guarantee`
/// slot `key` of a `composition` item, whose node ids index `graph`, the
/// graph of the package of the slot's component (`package`, `None` when the
/// guarantee names no `components` entry). The check of the subject identity
/// precedes the range check. `assumptions` is the owning declaration's derived
/// peer slot vector; those indices remain unchanged in either identity form.
///
/// # Errors
///
/// [`ComponentKeyRefusal`].
#[implements("FR-1044-AC-15", "FR-530-AC-10")]
#[implements("FSpec-FR-492-AC-18")]
pub fn component_key_structural(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
) -> Result<serde_json::Value, ComponentKeyRefusal> {
    check_component_key_package(package, key)?;
    check_component_assumptions(key, assumptions)
        .map_err(|refusal| ComponentKeyRefusal::Unresolved(refusal.into()))?;
    let len = graph.keys().len();
    if let Some((pointer, index)) = out_of_range_segment(key, len) {
        return Err(ComponentKeyRefusal::IndexOutOfRange {
            pointer,
            index,
            len,
        });
    }
    graph
        .structural_value(key)
        .map_err(ComponentKeyRefusal::Unresolved)
}

/// Resolve a component key under its original accounting, identity and stop
/// authority. Package and source-assumption checks precede operand resolution.
///
/// # Errors
/// The original native or stop refusal, metadata mismatch or graph refusal.
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub fn component_key_structural_accounted(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
    native: &mut NativeJoinBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<serde_json::Value, WireGraphError> {
    let mut provision = AccountedGraph {
        native,
        identity,
        cancel,
    };
    provision.encode(key, u64::MAX)?;
    check_component_key_package(package, key).map_err(|_| WireGraphError::ComponentPackage)?;
    check_component_assumptions(key, assumptions)?;
    // The shared resolver checks every held operand against this exact graph.
    graph.identity_value(key, None, IdentityView::Structural, Some(&mut provision))
}

/// FSpec FR-322 "Scope": the document-held form of the `component-guarantee`
/// key `key` (structural), its ids written against `graph`, the graph of the
/// slot's component package. The subject's `assumptions` stay the owning
/// declaration's derived peer slot indices, checked against `assumptions`.
///
/// # Errors
///
/// The message of the first id that has no held form.
#[implements("FR-1044-AC-15", "FR-530-AC-10")]
#[implements("FSpec-FR-492-AC-18")]
pub fn component_key_held(
    graph: &WireGraph,
    key: &serde_json::Value,
    assumptions: &[usize],
) -> Result<serde_json::Value, WireGraphError> {
    let package = key
        .get("component_package")
        .and_then(serde_json::Value::as_str)
        .ok_or(WireGraphError::ComponentPackage)?;
    if key
        .pointer("/claim/node/package")
        .and_then(serde_json::Value::as_str)
        != Some(package)
    {
        return Err(WireGraphError::ComponentPackage);
    }
    check_component_assumptions(key, assumptions)?;
    graph.document_value(key)
}

/// The pointer of the component key's declaration-owned peer assumptions.
const ASSUMPTIONS: &str = "/assumptions";

/// One checked-package document's `semantic_graph`: the rebuilt key of every
/// node, by graph index, and the index of every key.
#[derive(Clone, Default)]
pub struct WireGraph {
    keys: Vec<NodeKey>,
    /// Each node's id with its operands resolved, in graph order.
    resolved: Vec<Arc<CheckedNodeId>>,
    index: HashMap<NodeKey, u64>,
    slots: SlotIndex,
    rows: Vec<Vec<CheckedOperandEntry>>,
}

/// One original slot-disambiguation index. The ordinary route keeps its
/// existing tree. The caller-funded route keeps admitted native IDs in input
/// order and compares them only through the original SDK's budgeted machine.
#[derive(Clone)]
enum SlotIndex {
    Ordinary(BTreeMap<CheckedNodeId, Option<usize>>),
    Caller(Vec<(CheckedNodeId, Option<usize>)>),
}

impl Default for SlotIndex {
    #[implements("FR-226-AC-13")]
    fn default() -> Self {
        Self::Ordinary(BTreeMap::new())
    }
}

impl SlotIndex {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn get_accounted(
        &self,
        id: &CheckedNodeId,
        provision: &mut AccountedGraph<'_>,
    ) -> Result<Option<usize>, WireGraphError> {
        match self {
            Self::Ordinary(slots) => Ok(slots.get(id).copied().flatten()),
            Self::Caller(slots) => {
                for (candidate, position) in slots {
                    provision.work()?;
                    let mut comparison = AccountedComparison {
                        owner: provision,
                        failure: None,
                    };
                    let compared = compare_node_ids_with(candidate, id, &mut comparison);
                    if let Some(failure) = comparison.failure {
                        return Err(failure);
                    }
                    match compared {
                        Ok(std::cmp::Ordering::Equal) => return Ok(*position),
                        Ok(_) => {}
                        Err(error) => return Err(WireGraphError::Preparation(error)),
                    }
                }
                Ok(None)
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn iter(&self) -> impl Iterator<Item = (&CheckedNodeId, &Option<usize>)> {
        let (ordinary, caller) = match self {
            Self::Ordinary(values) => (Some(values.iter()), None),
            Self::Caller(values) => (
                None,
                Some(values.iter().map(|(id, position)| (id, position))),
            ),
        };
        ordinary
            .into_iter()
            .flatten()
            .chain(caller.into_iter().flatten())
    }

    // This is the existing, deliberately unmetered key API. The paid API below
    // uses the actual caller for every ID comparison, on either storage kind.
    #[implements("FR-226-AC-13")]
    fn existing_position(&self, id: &CheckedNodeId) -> Option<&Option<usize>> {
        match self {
            Self::Ordinary(values) => values.get(id),
            Self::Caller(values) => values
                .iter()
                .find(|(candidate, _)| candidate == id)
                .map(|(_, position)| position),
        }
    }
}

/// Bridges native ID comparison through the same invocation budget used by
/// the accounted graph projection, retaining the original denial cause.
struct AccountedComparison<'a, 'b> {
    owner: &'a mut AccountedGraph<'b>,
    failure: Option<WireGraphError>,
}

impl filament_exact::Reservation for AccountedComparison<'_, '_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        match self
            .owner
            .charge(NativeJoinChargeKind::Storage, bytes as u128)
        {
            Ok(()) => Ok(()),
            Err(error) => {
                self.failure = Some(error);
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}

impl filament_exact::IntegerDecimalBudget for AccountedComparison<'_, '_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        match self.owner.charge(NativeJoinChargeKind::Work, units as u128) {
            Ok(()) => Ok(()),
            Err(error) => {
                self.failure = Some(error);
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}

#[derive(Deserialize)]
struct PackageGraphEnvelope {
    semantic_graph: Option<PackageGraphDocument>,
}

#[derive(Deserialize)]
struct PackageGraphDocument {
    nodes: Option<Vec<PackageGraphNode>>,
    operand_rows: Option<Vec<Vec<CheckedOperandEntry>>>,
}

#[derive(Deserialize)]
struct PackageGraphNode {
    node_id: Option<CheckedNodeId>,
}

#[derive(Clone, Copy)]
enum IdentityView {
    Structural,
    Document,
}

/// The caller-funded constructor's in-place operand substitution.
#[implements("FR-226-AC-13")]
fn resolve_slots_using<P: KeyWork>(
    id: &mut CheckedNodeId,
    row: &[CheckedOperandEntry],
    provision: &mut P,
) -> Result<(), P::Error> {
    for segment in &mut id.path {
        provision.work()?;
        if let CheckedNodePathSegment::Operand(slot) = segment {
            let entry = usize::try_from(*slot)
                .ok()
                .and_then(|slot| row.get(slot))
                .ok_or(WireIdError::OperandSlot { slot: *slot })?;
            *segment = match entry {
                CheckedOperandEntry::Node(index) => CheckedNodePathSegment::Index(*index),
                CheckedOperandEntry::Dependency(CheckedDependencyOperand { package, node }) => {
                    CheckedNodePathSegment::Dependency {
                        package: provision.shared_text(package)?,
                        node: *node,
                    }
                }
            };
        }
    }
    Ok(())
}

/// The keys in graph order; the index is derived from them, and a hash map's
/// iteration order would make two equal graphs format differently.
impl DebugWith for WireGraph {
    fn fmt_with(
        &self,
        formatter: &mut std::fmt::Formatter<'_>,
        table: &DebugTable,
    ) -> std::fmt::Result {
        formatter
            .debug_struct("WireGraph")
            .field("keys", &NodeList(self.keys.iter(), table))
            .finish_non_exhaustive()
    }
}

impl std::fmt::Debug for WireGraph {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// Admission for graph reconstruction and the shared canonical projection.
struct AccountedGraph<'a> {
    native: &'a mut NativeJoinBudget,
    cancel: &'a Cancel,
    identity: IdentityLimits,
}

impl AccountedGraph<'_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn poll(&self) -> Result<(), WireGraphError> {
        if self.cancel.poll() {
            return Err(WireGraphError::Cancelled(
                self.cancel.cause().unwrap_or(CancelCause::Requested),
            ));
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn charge(&mut self, kind: NativeJoinChargeKind, amount: u128) -> Result<(), WireGraphError> {
        self.poll()?;
        MeteredKey {
            budget: self.native,
            locus: graph_locus(),
        }
        .charge(kind, amount)?;
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn bytes(&mut self, bytes: &[u8]) -> Result<(), WireGraphError> {
        self.poll()?;
        for chunk in bytes.chunks(4096) {
            self.charge(NativeJoinChargeKind::Work, chunk.len() as u128)?;
            self.charge(NativeJoinChargeKind::Storage, chunk.len() as u128)?;
        }
        Ok(())
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn encode<T: filament_canonical::Encode + ?Sized>(
        &mut self,
        value: &T,
        bound: u64,
    ) -> Result<Vec<u8>, WireGraphError> {
        struct Admission<'a, 'b, 'c> {
            owner: &'a std::cell::RefCell<&'b mut AccountedGraph<'c>>,
            failure: &'a std::cell::RefCell<Option<WireGraphError>>,
        }
        impl filament_canonical::Reservation for Admission<'_, '_, '_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn reserve(
                &mut self,
                bytes: usize,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                self.request(filament_canonical::ReservationRequest::Capacity { bytes })
            }
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn request(
                &mut self,
                request: filament_canonical::ReservationRequest,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                let (kind, amount) = match request {
                    filament_canonical::ReservationRequest::Work { units, .. } => {
                        (NativeJoinChargeKind::Work, units)
                    }
                    filament_canonical::ReservationRequest::Initialized { bytes, .. }
                    | filament_canonical::ReservationRequest::Capacity { bytes } => {
                        (NativeJoinChargeKind::Storage, bytes)
                    }
                    _ => return Ok(()),
                };
                match self.owner.borrow_mut().charge(kind, amount as u128) {
                    Ok(()) => Ok(()),
                    Err(error) => {
                        *self.failure.borrow_mut() = Some(error);
                        Err(filament_canonical::ReservationDenied)
                    }
                }
            }
        }
        struct Output<'a, 'b, 'c> {
            admission: Admission<'a, 'b, 'c>,
            bytes: Vec<u8>,
        }
        impl filament_canonical::Sink for Output<'_, '_, '_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), filament_canonical::Error> {
                use filament_canonical::Reservation;
                self.admission.reserve(bytes.len()).map_err(|_| {
                    filament_canonical::Error::ReservationDenied {
                        requested: bytes.len(),
                    }
                })?;
                self.bytes.write_bytes(bytes)
            }
        }
        self.poll()?;
        let owner = std::cell::RefCell::new(self);
        let failure = std::cell::RefCell::new(None);
        let mut output = Output {
            admission: Admission {
                owner: &owner,
                failure: &failure,
            },
            bytes: Vec::new(),
        };
        let mut admission = Admission {
            owner: &owner,
            failure: &failure,
        };
        let result = filament_canonical::encode_with_reservation(
            &mut output,
            value,
            filament_canonical::Limits::new(bound),
            &mut admission,
        );
        if let Some(error) = failure.borrow_mut().take() {
            return Err(error);
        }
        match result {
            Ok(_) => Ok(output.bytes),
            Err(filament_canonical::Error::Limit(limit)) => {
                Err(WireGraphError::IdentityLimit(limit))
            }
            Err(error) => Err(WireGraphError::Canonical(error)),
        }
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn structural_json(&mut self, key: &NodeKey) -> Result<serde_json::Value, WireGraphError> {
        struct Node<'a>(&'a NodeKey);
        impl filament_canonical::Encode for Node<'_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn encode_into<S: filament_canonical::Sink + ?Sized>(
                &self,
                writer: &mut filament_canonical::Writer<'_, S>,
            ) -> Result<(), filament_canonical::Error> {
                fsl_foundation::node_wire::encode_node_key(self.0, writer)
            }
        }
        self.encode(&Node(key), self.identity.input_bytes)?;
        let mut sink = IdentityValue {
            owner: self,
            frames: Vec::new(),
            result: None,
        };
        fsl_foundation::node_wire::project_node_key(key, &mut sink)?;
        sink.result.take().ok_or(WireGraphError::NodeWire(
            fsl_foundation::node_wire::NodeWireError::Shape,
        ))
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn structural_key(&mut self, value: &serde_json::Value) -> Result<NodeKey, WireGraphError> {
        let bytes = self.encode(value, self.identity.input_bytes)?;
        let text = std::str::from_utf8(&bytes).map_err(|_| {
            WireGraphError::NodeWire(fsl_foundation::node_wire::NodeWireError::Shape)
        })?;
        struct Admission<'a, 'b> {
            owner: &'a mut AccountedGraph<'b>,
            failure: Option<WireGraphError>,
        }
        impl Admission<'_, '_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn admit(
                &mut self,
                kind: NativeJoinChargeKind,
                amount: u128,
            ) -> Result<(), filament_exact::ReservationDenied> {
                self.owner.charge(kind, amount).map_err(|error| {
                    self.failure = Some(error);
                    filament_exact::ReservationDenied
                })
            }
        }
        impl filament_exact::Reservation for Admission<'_, '_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
                self.admit(NativeJoinChargeKind::Storage, bytes as u128)
            }
        }
        impl filament_exact::IntegerDecimalBudget for Admission<'_, '_> {
            #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
            fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
                self.admit(NativeJoinChargeKind::Work, u128::from(units))
            }
        }
        let mut admission = Admission {
            owner: self,
            failure: None,
        };
        let result =
            fsl_foundation::node_wire::node_key_from_text_with_budget(text, &mut admission);
        match admission.failure {
            Some(error) => Err(error),
            None => result.map_err(WireGraphError::NodeWire),
        }
    }
}

/// JSON storage for events produced by the shared identity projection.
struct IdentityValue<'a, 'b> {
    owner: &'a mut AccountedGraph<'b>,
    frames: Vec<(serde_json::Value, Option<&'static str>)>,
    result: Option<serde_json::Value>,
}

impl Drop for IdentityValue<'_, '_> {
    fn drop(&mut self) {
        for (value, _) in self.frames.drain(..) {
            fsl_foundation::node_wire::discard_node_json(value);
        }
        if let Some(value) = self.result.take() {
            fsl_foundation::node_wire::discard_node_json(value);
        }
    }
}

impl IdentityValue<'_, '_> {
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn push(&mut self, value: serde_json::Value) -> Result<(), WireGraphError> {
        let admission = (|| {
            self.owner.work()?;
            self.owner.retain(1)?;
            if let Some((serde_json::Value::Array(items), _)) = self.frames.last_mut() {
                self.owner.room(items)?;
            }
            Ok(())
        })();
        if let Err(error) = admission {
            fsl_foundation::node_wire::discard_node_json(value);
            return Err(error);
        }
        match self.frames.last_mut() {
            Some((serde_json::Value::Object(object), name)) => {
                if let Some(name) = name.take() {
                    object.insert(name.to_owned(), value);
                } else {
                    fsl_foundation::node_wire::discard_node_json(value);
                    return Err(WireGraphError::NodeWire(
                        fsl_foundation::node_wire::NodeWireError::Shape,
                    ));
                }
            }
            Some((serde_json::Value::Array(items), _)) => items.push(value),
            None => self.result = Some(value),
            Some(_) => {
                fsl_foundation::node_wire::discard_node_json(value);
                return Err(WireGraphError::NodeWire(
                    fsl_foundation::node_wire::NodeWireError::Shape,
                ));
            }
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn close(&mut self) -> Result<(), WireGraphError> {
        let (value, _) = self.frames.pop().ok_or(WireGraphError::NodeWire(
            fsl_foundation::node_wire::NodeWireError::Shape,
        ))?;
        self.push(value)
    }
}

impl fsl_foundation::node_wire::NodeIdentitySink for IdentityValue<'_, '_> {
    type Error = WireGraphError;
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.owner.work()
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        self.owner.room(&mut self.frames)?;
        self.frames
            .push((serde_json::Value::Object(serde_json::Map::new()), None));
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        self.owner.retain(1 + name.len() as u128)?;
        if let Some((_, field)) = self.frames.last_mut() {
            *field = Some(name);
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Self::Error> {
        self.push(serde_json::Value::Number(ordinal.into()))
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        let text = self.owner.text(text)?;
        self.push(serde_json::Value::String(text))
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        self.owner.room(&mut self.frames)?;
        self.frames
            .push((serde_json::Value::Array(Vec::new()), None));
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn end_array(&mut self) -> Result<(), Self::Error> {
        self.close()
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.close()
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<filament_exact::NodePathIter<'a>>,
        path: filament_exact::NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        self.owner.room(stack)?;
        stack.push(path);
        Ok(())
    }
}

#[implements("FSpec-FR-492-AC-19")]
fn graph_locus() -> NativeJoinLocus {
    NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "composition_graph_identity",
    }
}

impl KeyProvision for AccountedGraph<'_> {
    type Error = WireGraphError;
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn retain(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.charge(NativeJoinChargeKind::Storage, amount)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn work(&mut self) -> Result<(), Self::Error> {
        self.charge(NativeJoinChargeKind::Work, 1)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        self.poll()?;
        if list.len() == list.capacity() {
            let additional = list.len().max(1);
            self.retain(1 + list.len() as u128 + additional as u128)?;
            list.try_reserve_exact(additional)
                .map_err(StructuralKeyMaterializationError::Allocation)?;
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        self.poll()?;
        Ok(MeteredKey {
            budget: self.native,
            locus: graph_locus(),
        }
        .text(value)?)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.poll()?;
        Ok(MeteredKey {
            budget: self.native,
            locus: graph_locus(),
        }
        .cache_room(cache)?)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error> {
        self.poll()?;
        Ok(MeteredKey {
            budget: self.native,
            locus: graph_locus(),
        }
        .key(package, path, ordinal)?)
    }
}

impl WireGraph {
    /// Rebuild the key of each node whose own `node_id` is `ids`, in graph
    /// order. Each index segment names a node of this same graph, which may
    /// come earlier or later in graph order; each named node is resolved once.
    ///
    /// # Errors
    ///
    /// [`WireIdError::IndexOutOfRange`], [`WireIdError::Cycle`] when a node's
    /// key is defined in terms of itself, or [`WireIdError::Key`].
    #[implements("FR-226-AC-13")]
    pub fn new<'a>(ids: impl IntoIterator<Item = &'a CheckedNodeId>) -> Result<Self, WireIdError> {
        preparation::new_unmetered(ids)
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn new_with<'a, P: KeyProvision>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        provision: &mut P,
    ) -> Result<Self, P::Error> {
        let mut collected = Vec::new();
        for id in ids {
            provision.work()?;
            provision.room(&mut collected)?;
            collected.push(id);
        }
        let ids = collected;
        let len = ids.len();
        let position = |index: u64| {
            usize::try_from(index)
                .ok()
                .filter(|at| *at < len)
                .ok_or(WireIdError::IndexOutOfRange { index, len })
        };
        provision.retain(1 + len as u128 * 4)?;
        let mut keys: Vec<Option<NodeKey>> = vec![None; len];
        let pending_id = Arc::new(CheckedNodeId {
            package: "".into(),
            path: Vec::new(),
            ordinal: 0,
        });
        let mut resolved: Vec<Arc<CheckedNodeId>> = vec![pending_id; len];
        let mut cache = StructuralKeys::default();
        let mut open = vec![false; len];
        for root in 0..len {
            if keys[root].is_some() {
                continue;
            }
            open[root] = true;
            let mut stack = Vec::new();
            provision.room(&mut stack)?;
            stack.push((root, index_segments_with(ids[root], provision)?, 0_usize));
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
                    let segments = index_segments_with(ids[at], provision)?;
                    provision.room(&mut stack)?;
                    stack.push((at, segments, 0));
                    continue;
                }
                // Every operand is resolved before its holder, so the keys the
                // holder names are in `resolved`.
                admit_id(ids[node], provision)?;
                let held = resolve_held_id(ids[node], HeldIn::Document { keys: &resolved })
                    .map_err(|refusal| held_error(ids[node], refusal, len, None))?;
                let key = cache.key_with(&held, provision)?;
                provision.retain(1)?;
                resolved[node] = Arc::new(held);
                keys[node] = Some(key);
                open[node] = false;
                stack.pop();
            }
        }
        provision.retain(1 + len as u128 * 2)?;
        let keys: Vec<NodeKey> = keys.into_iter().flatten().collect();
        let index = keys
            .iter()
            .enumerate()
            .map(|(at, key)| (key.clone(), at as u64))
            .collect();
        Ok(Self {
            keys,
            resolved,
            index,
            slots: SlotIndex::default(),
            rows: Vec::new(),
        })
    }

    /// Resolve node-held IDs through their corresponding operand rows.
    ///
    /// # Errors
    ///
    /// Refuses missing rows, invalid slots, graph indices and cycles.
    #[implements("IR-FR-038-AC-671")]
    #[implements("FR-226-AC-13")]
    pub fn with_operand_rows(
        ids: &[CheckedNodeId],
        rows: &[Vec<CheckedOperandEntry>],
    ) -> Result<Self, WireIdError> {
        Self::with_operand_rows_with(ids, rows, &mut UnmeteredKey)
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn with_operand_rows_with<P: KeyProvision>(
        ids: &[CheckedNodeId],
        rows: &[Vec<CheckedOperandEntry>],
        provision: &mut P,
    ) -> Result<Self, P::Error> {
        if ids.len() != rows.len() {
            return Err(WireIdError::OperandRowCount {
                nodes: ids.len(),
                rows: rows.len(),
            }
            .into());
        }
        let mut resolved = Vec::new();
        for (id, row) in ids.iter().zip(rows) {
            provision.work()?;
            admit_id(id, provision)?;
            provision.room(&mut resolved)?;
            let held = resolve_held_id(
                id,
                HeldIn::NodeIndex {
                    row,
                    nodes: ids.len(),
                },
            )
            .map_err(|refusal| held_error(id, refusal, ids.len(), Some(row)))?;
            resolved.push(held);
        }
        let mut graph = Self::new_with(&resolved, provision)?;
        provision.retain(1 + rows.len() as u128)?;
        for row in rows {
            provision.work()?;
            provision.retain(1 + row.len() as u128)?;
            for entry in row {
                provision.work()?;
                if let CheckedOperandEntry::Dependency(dependency) = entry {
                    provision.retain(dependency.package.len() as u128)?;
                }
            }
        }
        graph.rows = rows.to_vec();
        for (position, id) in ids.iter().enumerate() {
            provision.work()?;
            if id
                .path
                .iter()
                .any(|segment| matches!(segment, CheckedNodePathSegment::Operand(_)))
            {
                admit_id(id, provision)?;
                provision.retain(1)?;
                let SlotIndex::Ordinary(slots) = &mut graph.slots else {
                    unreachable!("the ordinary constructor starts with its original tree");
                };
                slots
                    .entry(id.clone())
                    .and_modify(|entry| *entry = None)
                    .or_insert(Some(position));
            }
        }
        Ok(graph)
    }

    /// Resolve an ID held by the node at `holder`, using that node's row.
    ///
    /// # Errors
    ///
    /// Refuses a missing holder, an invalid slot or an invalid graph index.
    pub fn key_in_row(&self, holder: usize, id: &CheckedNodeId) -> Result<NodeKey, WireIdError> {
        if self.rows.is_empty() {
            return self.key(id);
        }
        let row = self.rows.get(holder).ok_or(WireIdError::IndexOutOfRange {
            index: holder as u64,
            len: self.rows.len(),
        })?;
        let held = resolve_held_id(
            id,
            HeldIn::Node {
                row,
                keys: &self.resolved,
            },
        )
        .map_err(|refusal| held_error(id, refusal, self.keys.len(), Some(row)))?;
        self.key_of_held(id, &held, Some(row))
    }

    /// `id`, held by the node at `holder`, with each operand slot replaced by
    /// what that node's row names: an index segment, or a dependency position.
    /// Local positions are range-checked against this graph, and dependency
    /// positions stay in the shared resolver's index form.
    #[implements("IR-FR-038-AC-671")]
    fn resolved_in_row(
        &self,
        holder: usize,
        id: &CheckedNodeId,
    ) -> Result<CheckedNodeId, WireIdError> {
        if self.rows.is_empty() {
            return Ok(id.clone());
        }
        let row = self.rows.get(holder).ok_or(WireIdError::IndexOutOfRange {
            index: holder as u64,
            len: self.rows.len(),
        })?;
        resolve_held_id(
            id,
            HeldIn::NodeIndex {
                row,
                nodes: self.keys.len(),
            },
        )
        .map_err(|refusal| held_error(id, refusal, self.keys.len(), Some(row)))
    }

    /// The graph of the checked-package document `bytes`, read from its
    /// node IDs and corresponding `semantic_graph.operand_rows`.
    ///
    /// # Errors
    ///
    /// [`WireGraphError`] when the bytes hold no such graph, or the
    /// [`WireGraph::new`] refusal.
    pub fn read_package_bytes(bytes: &[u8]) -> Result<Self, WireGraphError> {
        let envelope: PackageGraphEnvelope =
            serde_json::from_slice(bytes).map_err(WireGraphError::Document)?;
        let graph = envelope.semantic_graph.ok_or(WireGraphError::NoNodes)?;
        let nodes = graph.nodes.ok_or(WireGraphError::NoNodes)?;
        let ids = nodes
            .into_iter()
            .map(|node| node.node_id.ok_or(WireGraphError::NodeWithoutId))
            .collect::<Result<Vec<_>, _>>()?;
        match graph.operand_rows {
            Some(rows) => Ok(Self::with_operand_rows(&ids, &rows)?),
            None => Ok(Self::new(&ids)?),
        }
    }

    /// Read the existing graph shape under the original cumulative native
    /// ledger and stop handle, admitting parse storage before parsing and each
    /// graph/key allocation before retaining it.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn read_package_bytes_accounted(
        bytes: &[u8],
        native: &mut NativeJoinBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<Self, WireGraphError> {
        let mut provision = AccountedGraph {
            native,
            identity,
            cancel,
        };
        provision.bytes(bytes)?;
        let envelope: PackageGraphEnvelope =
            serde_json::from_slice(bytes).map_err(WireGraphError::Document)?;
        let graph = envelope.semantic_graph.ok_or(WireGraphError::NoNodes)?;
        let nodes = graph.nodes.ok_or(WireGraphError::NoNodes)?;
        let mut ids = Vec::new();
        for node in nodes {
            provision.work()?;
            provision.room(&mut ids)?;
            ids.push(node.node_id.ok_or(WireGraphError::NodeWithoutId)?);
        }
        match graph.operand_rows {
            Some(rows) => Self::with_operand_rows_with(&ids, &rows, &mut provision),
            None => Self::new_with(&ids, &mut provision),
        }
    }

    /// The graph of the checked-package document `envelope`, already parsed.
    ///
    /// # Errors
    ///
    /// As [`WireGraph::read_package_bytes`].
    pub fn of_package_value(envelope: &serde_json::Value) -> Result<Self, WireGraphError> {
        let nodes = envelope["semantic_graph"]["nodes"]
            .as_array()
            .ok_or(WireGraphError::NoNodes)?;
        let ids = nodes
            .iter()
            .map(|node| id_of_value(&node["node_id"]))
            .collect::<Result<Vec<_>, _>>()?;
        if envelope["semantic_graph"].get("operand_rows").is_none() {
            return Ok(Self::new(&ids)?);
        }
        let rows: Vec<Vec<CheckedOperandEntry>> =
            Deserialize::deserialize(&envelope["semantic_graph"]["operand_rows"])
                .map_err(WireGraphError::OperandRows)?;
        Ok(Self::with_operand_rows(&ids, &rows)?)
    }

    /// The graph whose nodes, in graph order, are the JSON `nodes`.
    ///
    /// # Errors
    ///
    /// As [`WireGraph::read_package_bytes`].
    pub fn of_node_values(nodes: &[serde_json::Value]) -> Result<Self, WireGraphError> {
        let ids = nodes
            .iter()
            .map(|node| id_of_value(&node["node_id"]))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self::new(&ids)?)
    }

    /// The key of the JSON node id `id` this document holds.
    ///
    /// # Errors
    ///
    /// The JSON reader's message, or the [`WireGraph::key`] refusal.
    pub fn key_of_value(&self, id: &serde_json::Value) -> Result<NodeKey, WireGraphError> {
        Ok(self.key(&id_of_value(id)?)?)
    }

    /// The wire id of `key` in this document, as JSON.
    ///
    /// # Errors
    ///
    /// As [`WireGraph::wire_id`].
    pub fn wire_value(&self, key: &NodeKey) -> Result<serde_json::Value, WireIdError> {
        let id = self.wire_id(key)?;
        Ok(serde_json::to_value(&id).expect("an index-segment node id is plain JSON"))
    }

    /// `value`, a JSON value this document holds, with every node id in it
    /// (an object of exactly `package`, `path` and `ordinal`) written as its
    /// structural key's FR-201 identity value, operands nested: the form two
    /// documents' values compare in, whatever their graph orders.
    ///
    /// # Errors
    ///
    /// The [`WireGraph::key_of_value`] refusal of the first id that does not
    /// resolve.
    pub fn structural_value(
        &self,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(value, None, IdentityView::Structural, None)
    }

    /// Convert a node-held JSON value using its holder's operand row.
    ///
    /// # Errors
    ///
    /// Refuses invalid slots, graph indices or structural identities.
    pub fn structural_value_in_row(
        &self,
        holder: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(value, Some(holder), IdentityView::Structural, None)
    }

    /// Inspect a node-held JSON value with its local operand slots written
    /// as document-held graph indices. Foreign package references retain
    /// their own graph's indices. This is an inspection value, not V2 wire.
    ///
    /// # Errors
    ///
    /// Refuses invalid local slots, indices or structural identities.
    pub fn document_value_in_row(
        &self,
        holder: usize,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(value, Some(holder), IdentityView::Document, None)
    }

    /// `value`, a JSON value a result document holds, with every node id in
    /// it written in this document's held form: each nested operand id of a
    /// structural id becomes the index segment `{"node": i}` of this graph's
    /// node. A foreign `{package, node}` or `dependency_reference` container
    /// is left as it is, as every other id walk leaves it, and so is a
    /// [`certificate_identity`].
    ///
    /// # Errors
    ///
    /// Refuses an id that is no structural key or names an operand outside
    /// this graph.
    pub fn document_value(
        &self,
        value: &serde_json::Value,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(value, None, IdentityView::Document, None)
    }

    /// Resolve document-held identities with the original accounting and stop
    /// authority. Structural expansion observes the original identity byte limit.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn structural_value_accounted(
        &self,
        value: &serde_json::Value,
        native: &mut NativeJoinBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            None,
            IdentityView::Structural,
            Some(&mut AccountedGraph {
                native,
                identity,
                cancel,
            }),
        )
    }

    /// Write identities in their document-held form using the same original
    /// authority as structural projection.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn document_value_accounted(
        &self,
        value: &serde_json::Value,
        native: &mut NativeJoinBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            None,
            IdentityView::Document,
            Some(&mut AccountedGraph {
                native,
                identity,
                cancel,
            }),
        )
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn identity_value(
        &self,
        value: &serde_json::Value,
        holder: Option<usize>,
        view: IdentityView,
        mut provision: Option<&mut AccountedGraph<'_>>,
    ) -> Result<serde_json::Value, WireGraphError> {
        if let Some(owner) = provision.as_deref_mut() {
            // Admit the input copy through the existing canonical event walker;
            // identity limits apply to each expanded identity below.
            owner.encode(value, u64::MAX)?;
        }
        let mut value = value.clone();
        let mut pending = vec![(&mut value, holder)];
        while let Some((current, mut holder)) = pending.pop() {
            if let Some(owner) = provision.as_deref_mut() {
                owner.work()?;
            }
            if current
                .as_object()
                .is_some_and(|object| foreign_id_container(object) || certificate_identity(object))
            {
                continue;
            }
            if holder.is_none() && !self.rows.is_empty() && current.get("node_tag").is_some() {
                let id = id_of_value(&current["node_id"])?;
                let key = match provision.as_deref_mut() {
                    Some(owner) => self.key_accounted(&id, owner)?,
                    None => self.key(&id)?,
                };
                holder = self
                    .index_of(&key)
                    .and_then(|index| usize::try_from(index).ok());
            }
            let is_id = current.as_object().is_some_and(|object| {
                object.len() == 3
                    && object.contains_key("package")
                    && object.contains_key("path")
                    && object.contains_key("ordinal")
            });
            if is_id {
                if let Some(owner) = provision.as_deref_mut() {
                    owner.encode(current, owner.identity.input_bytes)?;
                }
                if matches!(view, IdentityView::Document) && is_nested_structural(current) {
                    let key = match provision.as_deref_mut() {
                        Some(owner) => owner.structural_key(current)?,
                        None => fsl_foundation::node_wire::node_key_from_json(current)
                            .map_err(WireGraphError::NodeWire)?,
                    };
                    *current = self.wire_value(&key)?;
                    continue;
                }
                let id = id_of_value(current)?;
                let id = match holder {
                    Some(holder) => self.resolved_in_row(holder, &id)?,
                    None => id,
                };
                // A dependency position names a node of another package's
                // graph: the document view keeps it as the wire writes it.
                let names_dependency = id
                    .path
                    .iter()
                    .any(|segment| matches!(segment, CheckedNodePathSegment::Dependency { .. }));
                if names_dependency && matches!(view, IdentityView::Document) {
                    *current = serde_json::to_value(&id).map_err(WireGraphError::IdWrite)?;
                    continue;
                }
                let key = match provision.as_deref_mut() {
                    Some(owner) => self.key_accounted(&id, owner)?,
                    None => self.key(&id)?,
                };
                *current = match view {
                    IdentityView::Structural => match provision.as_deref_mut() {
                        Some(owner) => owner.structural_json(&key)?,
                        None => fsl_foundation::node_wire::node_key_to_json(&key)
                            .map_err(WireGraphError::NodeWire)?,
                    },
                    IdentityView::Document => self.wire_value(&key)?,
                };
                continue;
            }
            match current {
                serde_json::Value::Object(object) => {
                    pending.extend(object.values_mut().map(|value| (value, holder)))
                }
                serde_json::Value::Array(items) => {
                    pending.extend(items.iter_mut().map(|value| (value, holder)))
                }
                _ => {}
            }
        }
        Ok(value)
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn key_accounted(
        &self,
        id: &CheckedNodeId,
        provision: &mut AccountedGraph<'_>,
    ) -> Result<NodeKey, WireGraphError> {
        provision.work()?;
        if let Some(position) = self.slots.get_accounted(id, provision)? {
            return Ok(self.keys[position].clone());
        }
        admit_id(id, provision)?;
        let held = resolve_held_id(
            id,
            HeldIn::Document {
                keys: &self.resolved,
            },
        )
        .map_err(|refusal| held_error(id, refusal, self.keys.len(), None))?;
        let mut cache = StructuralKeys::default();
        for (segment, resolved) in id.path.iter().zip(&held.path) {
            provision.work()?;
            if let (CheckedNodePathSegment::Index(index), CheckedNodePathSegment::Node(operand)) =
                (segment, resolved)
            {
                if let Some(key) = usize::try_from(*index)
                    .ok()
                    .and_then(|index| self.keys.get(index))
                {
                    provision.cache_room(&mut cache)?;
                    cache
                        .by_operand
                        .insert(Arc::as_ptr(operand), (Arc::clone(operand), key.clone()));
                }
            }
        }
        cache.key_with(&held, provision)
    }

    /// The rebuilt keys, in graph order.
    pub fn keys(&self) -> &[NodeKey] {
        &self.keys
    }

    /// The graph index of `key`, when it is a node of this graph.
    pub fn index_of(&self, key: &NodeKey) -> Option<u64> {
        self.index.get(key).copied()
    }

    /// The key of a document-held `id`: each index segment names the node
    /// of this graph at that index. A slot-form own ID also resolves when
    /// exactly one graph node has those bytes. For other node-held IDs,
    /// use [`Self::key_in_row`] with their holding node's position.
    ///
    /// # Errors
    ///
    /// [`WireIdError::IndexOutOfRange`], [`WireIdError::OperandSlot`] for an
    /// ambiguous or unscoped slot-form ID, or [`WireIdError::Key`].
    #[implements("FR-226-AC-13")]
    pub fn key(&self, id: &CheckedNodeId) -> Result<NodeKey, WireIdError> {
        if let Some(Some(position)) = self.slots.existing_position(id) {
            return Ok(self.keys[*position].clone());
        }
        let held = resolve_held_id(
            id,
            HeldIn::Document {
                keys: &self.resolved,
            },
        )
        .map_err(|refusal| held_error(id, refusal, self.keys.len(), None))?;
        self.key_of_held(id, &held, None)
    }

    /// The key of `held`, `id` resolved. The operands the graph holds are
    /// keyed already; seed them so only this id's own path is converted. `row`
    /// is the holding node's operand row when `id` is node-held.
    fn key_of_held(
        &self,
        id: &CheckedNodeId,
        held: &CheckedNodeId,
        row: Option<&[CheckedOperandEntry]>,
    ) -> Result<NodeKey, WireIdError> {
        self.key_of_held_using(id, held, row, &mut UnmeteredKey)
    }

    fn key_of_held_using<P: preparation::GraphProvision>(
        &self,
        id: &CheckedNodeId,
        held: &CheckedNodeId,
        row: Option<&[CheckedOperandEntry]>,
        provision: &mut P,
    ) -> Result<NodeKey, P::Error> {
        let mut cache = StructuralKeys::default();
        for (segment, key) in id.path.iter().zip(held.path.iter()) {
            let at = match (segment, row) {
                (CheckedNodePathSegment::Index(at), _) => Some(*at),
                (CheckedNodePathSegment::Operand(slot), Some(row)) => usize::try_from(*slot)
                    .ok()
                    .and_then(|slot| row.get(slot))
                    .and_then(|entry| match entry {
                        CheckedOperandEntry::Node(index) => Some(*index),
                        CheckedOperandEntry::Dependency(_) => None,
                    }),
                _ => None,
            };
            if let (Some(at), CheckedNodePathSegment::Node(operand)) = (at, key) {
                if let Some(key) = usize::try_from(at).ok().and_then(|at| self.keys.get(at)) {
                    let held = provision.id_reference(operand)?;
                    let key = provision.reference(key)?;
                    provision.cache_room(&mut cache)?;
                    cache.by_operand.insert(Arc::as_ptr(operand), (held, key));
                }
            }
        }
        cache.key_with(held, provision)
    }

    /// The wire id of `key` in this document: its own path, each operand
    /// written as the index segment of that operand's node.
    ///
    /// # Errors
    ///
    /// [`WireIdError::OperandNotInGraph`] when an operand is not a node of
    /// this graph.
    pub fn wire_id(&self, key: &NodeKey) -> Result<CheckedNodeId, WireIdError> {
        let path = key
            .path()
            .into_iter()
            .map(|segment| match segment {
                PathSegment::Text(text) => Ok(CheckedNodePathSegment::Name(text.into())),
                PathSegment::Node(operand) => self
                    .index_of(&operand)
                    .map(CheckedNodePathSegment::Index)
                    .ok_or(WireIdError::OperandNotInGraph { operand }),
            })
            .collect::<Result<_, _>>()?;
        Ok(CheckedNodeId {
            package: key.package().into(),
            path,
            ordinal: key.ordinal(),
        })
    }
}

#[cfg(all(test, feature = "test-heavy"))]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-322-AC-280: only a complete nested node identity is structural; a
    /// path segment with incidental identity-like fields remains ordinary
    /// data.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn nested_structural_identity_requires_all_node_id_fields() {
        let nested = serde_json::json!({
            "package": "p",
            "path": [{"package": "q", "path": ["expression", "literal"], "ordinal": 0}],
            "ordinal": 0,
        });
        assert!(is_nested_structural(&nested));

        let partial = serde_json::json!({
            "package": "p",
            "path": [{"package": "q", "path": ["expression", "literal"]}],
            "ordinal": 0,
        });
        assert!(!is_nested_structural(&partial));
    }

    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn operand_slots_use_the_holding_rows_and_ambiguous_ids_are_refused() {
        let keys = chain(2);
        let mut ids = wire_ids(&keys);
        ids[1].path.pop();
        ids[1].path.push(CheckedNodePathSegment::Operand(0));
        ids[2].path.pop();
        ids[2].path.push(CheckedNodePathSegment::Operand(0));
        assert_eq!(ids[1], ids[2]);
        let row = |index| vec![CheckedOperandEntry::Node(index)];
        let rows = vec![vec![], row(0), row(1)];
        let graph = WireGraph::with_operand_rows(&ids, &rows).unwrap();
        assert_eq!(graph.keys(), keys);
        assert_eq!(graph.key_in_row(1, &ids[1]).unwrap(), keys[1]);
        assert_eq!(graph.key_in_row(2, &ids[2]).unwrap(), keys[2]);
        assert!(matches!(
            graph.key(&ids[1]),
            Err(WireIdError::OperandSlot { slot: 0 })
        ));
        assert!(matches!(
            WireGraph::with_operand_rows(&ids, &[vec![], vec![], row(1)]),
            Err(WireIdError::OperandSlot { slot: 0 })
        ));
        assert!(matches!(
            WireGraph::with_operand_rows(&ids, &[vec![], row(2), row(1)]),
            Err(WireIdError::Cycle { .. })
        ));
        assert_eq!(
            WireGraph::with_operand_rows(&ids, &[vec![], row(3), row(1)]).unwrap_err(),
            WireIdError::IndexOutOfRange { index: 3, len: 3 }
        );
        assert_eq!(
            WireGraph::with_operand_rows(&ids, &[]).unwrap_err(),
            WireIdError::OperandRowCount { nodes: 3, rows: 0 }
        );
    }

    fn index_holder_graph(row: Vec<CheckedOperandEntry>) -> WireGraph {
        let ids = ["left", "right"].map(|name| CheckedNodeId {
            package: "p".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal: 0,
        });
        WireGraph::with_operand_rows(&ids, &[row, vec![]]).expect("two independent graph nodes")
    }

    #[trace("IR-FR-038-AC-671")]
    #[test]
    fn node_index_views_follow_the_holder_table_and_preserve_wire_errors() {
        use CheckedNodePathSegment::{Dependency, Index, Name, Node, Operand};

        let graph = index_holder_graph(vec![
            CheckedOperandEntry::Node(1),
            CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                package: "lib".into(),
                node: 7,
            }),
            CheckedOperandEntry::Node(2),
            CheckedOperandEntry::Node(u64::MAX),
        ]);
        let nested = Arc::new(CheckedNodeId {
            package: "p".into(),
            path: vec![Name("nested".into())],
            ordinal: 3,
        });
        let foreign = Dependency {
            package: "lib".into(),
            node: 7,
        };
        let cases = [
            (
                "name",
                vec![Name("reference".into())],
                Ok(vec![Name("reference".into())]),
            ),
            (
                "structural",
                vec![Node(Arc::clone(&nested))],
                Ok(vec![Node(nested)]),
            ),
            ("index", vec![Index(1)], Ok(vec![Index(1)])),
            ("local slot", vec![Operand(0)], Ok(vec![Index(1)])),
            (
                "dependency slot",
                vec![Operand(1)],
                Ok(vec![foreign.clone()]),
            ),
            ("dependency", vec![foreign.clone()], Ok(vec![foreign])),
            (
                "index at bound",
                vec![Index(2)],
                Err(WireIdError::IndexOutOfRange { index: 2, len: 2 }),
            ),
            (
                "largest index",
                vec![Index(u64::MAX)],
                Err(WireIdError::IndexOutOfRange {
                    index: u64::MAX,
                    len: 2,
                }),
            ),
            (
                "row index at bound",
                vec![Operand(2)],
                Err(WireIdError::IndexOutOfRange { index: 2, len: 2 }),
            ),
            (
                "largest row index",
                vec![Operand(3)],
                Err(WireIdError::IndexOutOfRange {
                    index: u64::MAX,
                    len: 2,
                }),
            ),
            (
                "slot at bound",
                vec![Operand(4)],
                Err(WireIdError::OperandSlot { slot: 4 }),
            ),
            (
                "largest slot",
                vec![Operand(u64::MAX)],
                Err(WireIdError::OperandSlot { slot: u64::MAX }),
            ),
        ];
        for (name, path, expected) in cases {
            let id = CheckedNodeId {
                package: "owner".into(),
                path,
                ordinal: 11,
            };
            let expected = expected.map(|path| CheckedNodeId {
                package: "owner".into(),
                path,
                ordinal: 11,
            });
            assert_eq!(graph.resolved_in_row(0, &id), expected, "FSL: {name}");
            let row = &graph.rows[0];
            let provider = resolve_held_id(&id, HeldIn::NodeIndex { row, nodes: 2 })
                .map_err(|refusal| held_error(&id, refusal, 2, Some(row)));
            assert_eq!(provider, expected, "provider: {name}");
        }

        let empty = index_holder_graph(vec![]);
        let id = CheckedNodeId {
            package: "owner".into(),
            path: vec![Operand(0)],
            ordinal: 11,
        };
        assert_eq!(
            empty.resolved_in_row(0, &id),
            Err(WireIdError::OperandSlot { slot: 0 })
        );
        assert_eq!(
            graph.resolved_in_row(2, &id),
            Err(WireIdError::IndexOutOfRange { index: 2, len: 2 })
        );
    }

    #[trace("IR-FR-038-AC-671")]
    #[test]
    fn a_dependency_document_view_refuses_its_out_of_range_local_position() {
        let graph = index_holder_graph(vec![CheckedOperandEntry::Dependency(
            CheckedDependencyOperand {
                package: "lib".into(),
                node: 7,
            },
        )]);
        let mut id = CheckedNodeId {
            package: "lib".into(),
            path: vec![
                CheckedNodePathSegment::Name("reference".into()),
                CheckedNodePathSegment::Operand(0),
                CheckedNodePathSegment::Index(1),
            ],
            ordinal: 9,
        };
        let expected = serde_json::json!({
            "package": "lib",
            "path": ["reference", {"package": "lib", "node": 7}, {"node": 1}],
            "ordinal": 9,
        });
        assert_eq!(
            graph
                .document_value_in_row(0, &serde_json::to_value(&id).unwrap())
                .unwrap(),
            expected
        );
        *id.path.last_mut().unwrap() = CheckedNodePathSegment::Index(2);
        let error = WireIdError::IndexOutOfRange { index: 2, len: 2 };
        assert_eq!(graph.resolved_in_row(0, &id), Err(error.clone()));
        assert_eq!(
            graph
                .document_value_in_row(0, &serde_json::to_value(&id).unwrap())
                .map_err(|found| found.to_string()),
            Err(error.to_string())
        );
    }

    #[trace("IR-FR-038-AC-671")]
    #[test]
    fn several_holder_faults_are_reported_by_node_then_path_position() {
        let id = |path| CheckedNodeId {
            package: "p".into(),
            path,
            ordinal: 0,
        };
        let rows = vec![vec![], vec![]];
        let ids = [
            id(vec![CheckedNodePathSegment::Index(2)]),
            id(vec![CheckedNodePathSegment::Operand(0)]),
        ];
        assert_eq!(
            WireGraph::with_operand_rows(&ids, &rows).unwrap_err(),
            WireIdError::IndexOutOfRange { index: 2, len: 2 }
        );
        for (path, expected) in [
            (
                vec![
                    CheckedNodePathSegment::Index(2),
                    CheckedNodePathSegment::Operand(0),
                ],
                WireIdError::IndexOutOfRange { index: 2, len: 2 },
            ),
            (
                vec![
                    CheckedNodePathSegment::Operand(0),
                    CheckedNodePathSegment::Index(2),
                ],
                WireIdError::OperandSlot { slot: 0 },
            ),
        ] {
            let ids = [
                id(path),
                id(vec![CheckedNodePathSegment::Name("valid".into())]),
            ];
            assert_eq!(
                WireGraph::with_operand_rows(&ids, &rows).unwrap_err(),
                expected
            );
        }
    }

    /// An index segment of a node-held id is refused as not held there
    /// (FSpec FR-322), with an in-range index too: `key_in_row` names the real
    /// cause, not an out-of-range index.
    #[test]
    fn a_node_held_id_with_an_index_segment_is_not_held_here() {
        let keys = chain(2);
        let by_index = wire_ids(&keys);
        let mut ids = by_index.clone();
        ids[1].path.pop();
        ids[1].path.push(CheckedNodePathSegment::Operand(0));
        ids[2].path.pop();
        ids[2].path.push(CheckedNodePathSegment::Operand(0));
        let row = |index| vec![CheckedOperandEntry::Node(index)];
        let graph = WireGraph::with_operand_rows(&ids, &[vec![], row(0), row(1)]).unwrap();
        let slot = by_index[1].path.len() - 1;
        assert_eq!(by_index[1].path[slot], CheckedNodePathSegment::Index(0));
        assert_eq!(
            graph.key_in_row(1, &by_index[1]).unwrap_err(),
            WireIdError::NotHeldHere { slot }
        );
    }

    /// Current checked-package documents may already hold resolved node IDs
    /// and omit operand rows; byte and value readers interpret that form alike.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn package_bytes_without_operand_rows_read_as_a_resolved_graph() {
        let keys = chain(2);
        let ids = wire_ids(&keys);
        let envelope = serde_json::json!({
            "semantic_graph": {
                "nodes": ids.iter().map(|node_id| serde_json::json!({"node_id": node_id})).collect::<Vec<_>>()
            }
        });
        let bytes = serde_json::to_vec(&envelope).expect("the package value encodes");

        let from_bytes = WireGraph::read_package_bytes(&bytes).expect("the graph reads from bytes");
        let from_value =
            WireGraph::of_package_value(&envelope).expect("the graph reads from value");
        assert_eq!(from_bytes.keys(), keys);
        assert_eq!(from_bytes.keys(), from_value.keys());
    }

    fn text(value: &str) -> PathSegment {
        PathSegment::Text(value.to_owned())
    }

    fn integer() -> NodeKey {
        NodeKey::new("p", vec![text("scalar_type"), text("integer")], 0).unwrap()
    }

    fn chain(length: usize) -> Vec<NodeKey> {
        let mut keys = vec![integer()];
        for _ in 0..length {
            let previous = keys.last().unwrap().clone();
            keys.push(
                NodeKey::new(
                    "p",
                    vec![
                        text("expression"),
                        text("application"),
                        text("+"),
                        PathSegment::Node(previous),
                    ],
                    0,
                )
                .unwrap(),
            );
        }
        keys
    }

    #[implements("FR-226-AC-13")]
    fn wire_ids(keys: &[NodeKey]) -> Vec<CheckedNodeId> {
        let graph = WireGraph {
            keys: keys.to_vec(),
            resolved: Vec::new(),
            slots: SlotIndex::default(),
            rows: Vec::new(),
            index: keys
                .iter()
                .enumerate()
                .map(|(at, key)| (key.clone(), at as u64))
                .collect(),
        };
        keys.iter().map(|key| graph.wire_id(key).unwrap()).collect()
    }

    /// FR-322-AC-281: a left-nested chain of 100,000 applications writes one
    /// index segment per operand, and rebuilds 100,001 distinct keys, each
    /// holding its predecessor's key as its last path element.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-281")]
    #[test]
    fn a_100000_node_chain_round_trips_through_index_segments() {
        let keys = chain(100_000);
        let ids = wire_ids(&keys);
        assert_eq!(ids[1].path.last(), Some(&CheckedNodePathSegment::Index(0)));
        assert!(ids.iter().all(|id| index_segments(id).len() <= 1));
        let graph = WireGraph::new(&ids).unwrap();
        assert_eq!(graph.keys().len(), keys.len());
        // One deep comparison: two independently built chains compare in
        // time linear in their depth.
        assert_eq!(graph.keys().last(), keys.last());
        let distinct: std::collections::HashSet<_> = graph.keys().iter().collect();
        assert_eq!(distinct.len(), 100_001);
        for (at, key) in graph.keys().iter().enumerate().skip(1) {
            assert_eq!(
                key.path().last(),
                Some(&PathSegment::Node(graph.keys()[at - 1].clone()))
            );
        }
    }

    /// FR-322 "Order": an index segment may name a later node.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn an_index_segment_naming_a_later_node_resolves() {
        let keys = chain(3);
        let mut ids = wire_ids(&keys);
        ids.reverse();
        for id in &mut ids {
            for segment in &mut id.path {
                if let CheckedNodePathSegment::Index(index) = segment {
                    *index = 3 - *index;
                }
            }
        }
        let graph = WireGraph::new(&ids).unwrap();
        let mut expected = keys.clone();
        expected.reverse();
        assert_eq!(graph.keys(), expected.as_slice());
    }

    /// FR-322-AC-279 and AC-280: an index past the graph, a self-naming node
    /// and two nodes naming each other are refused.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-279")]
    #[test]
    fn out_of_range_and_cyclic_index_segments_are_refused() {
        let node = |index: u64| CheckedNodeId {
            package: "p".into(),
            path: vec![
                CheckedNodePathSegment::Name("expression".into()),
                CheckedNodePathSegment::Index(index),
            ],
            ordinal: 0,
        };
        assert_eq!(
            WireGraph::new([&node(4)]).unwrap_err(),
            WireIdError::IndexOutOfRange { index: 4, len: 1 }
        );
        assert_eq!(
            WireGraph::new([&node(0)]).unwrap_err(),
            WireIdError::Cycle { node: 0 }
        );
        assert!(matches!(
            WireGraph::new([&node(1), &node(0)]).unwrap_err(),
            WireIdError::Cycle { .. }
        ));
    }

    /// The structural form shares an operand named twice.
    #[test]
    fn structural_id_round_trips_and_shares_operands() {
        let integer = integer();
        let pair = NodeKey::new(
            "p",
            vec![
                text("composite_type"),
                text("map"),
                PathSegment::Node(integer.clone()),
                PathSegment::Node(integer),
            ],
            0,
        )
        .unwrap();
        let id = structural_id(&pair);
        let (CheckedNodePathSegment::Node(left), CheckedNodePathSegment::Node(right)) =
            (&id.path[2], &id.path[3])
        else {
            panic!("two operands");
        };
        assert!(Arc::ptr_eq(left, right));
        assert_eq!(structural_key(&id).unwrap(), pair);
    }

    /// FR-322 "Dependency references": a declared id holds only strings.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-278")]
    #[test]
    fn a_declared_id_refuses_an_operand() {
        let keys = chain(1);
        assert!(declared_id(&keys[0]).is_ok());
        assert!(matches!(
            declared_id(&keys[1]),
            Err(WireIdError::NotDeclared { .. })
        ));
    }

    /// The inverse memo preserves the emitter's original operand storage,
    /// so formatting an inspection view beside its source graph never has
    /// to compare separately allocated copies of their entire chains.
    /// Provenance: QSL-1358, QSL-381; component sharing regression.
    #[test]
    fn emitted_identity_inspection_reuses_original_operand_keys() {
        let keys = chain(2_000);
        let ids = StructuralIds::default();
        let id = ids.id(keys.last().unwrap());
        let rebuilt = ids.key_reader().key(&id).unwrap();
        assert_eq!(rebuilt, *keys.last().unwrap());
        let PathSegment::Node(operand) = rebuilt.path().pop().unwrap() else {
            panic!("the chain ends in its operand");
        };
        assert!(
            std::ptr::eq(operand.package(), keys[keys.len() - 2].package()),
            "the inverse memo retains the original operand's shared storage"
        );
    }
    #[ix_trace_rs::trace("TC-1081", "FR-251-AC-49")]
    #[test]
    fn charged_structural_materialization_preserves_original_ids_and_shared_operands() {
        let keys = chain(2);
        let key = NodeKey::new(
            "example/charged-node",
            vec![
                PathSegment::Node(keys[1].clone()),
                PathSegment::Node(keys[1].clone()),
            ],
            7,
        )
        .unwrap();
        let locus = NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::ReachedRow(37),
            form: "fsl_authority_selection",
        };
        let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
        budget.resume();
        let actual = try_structural_id(&key, &mut budget, locus).unwrap();
        assert_eq!(actual, structural_id(&key));
        let (CheckedNodePathSegment::Node(left), CheckedNodePathSegment::Node(right)) =
            (&actual.path[0], &actual.path[1])
        else {
            panic!("original operand paths");
        };
        assert!(Arc::ptr_eq(left, right));
        let total = budget.consumed();
        let mut exact = NativeJoinBudget::new(total.work, total.storage);
        exact.resume();
        assert_eq!(try_structural_id(&key, &mut exact, locus).unwrap(), actual);
        assert_eq!(exact.consumed(), total);
        for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
            let mut short = NativeJoinBudget::new(
                total.work - u64::from(kind == NativeJoinChargeKind::Work),
                total.storage - u64::from(kind == NativeJoinChargeKind::Storage),
            );
            short.resume();
            let error = try_structural_id(&key, &mut short, locus).unwrap_err();
            let StructuralIdMaterializationError::Budget(denied) = error else {
                panic!("the original native ledger denies before materialization");
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(Some(denied), short.first_unpaid());
            assert_eq!(short.first_unpaid_locus(), Some(locus));
        }
        let mut reused = NativeJoinBudget::new(total.work * 2, total.storage * 2 - 1);
        reused.resume();
        try_structural_id(&key, &mut reused, locus).unwrap();
        let prefix = reused.consumed();
        assert!(matches!(
            try_structural_id(&key, &mut reused, locus),
            Err(StructuralIdMaterializationError::Budget(_))
        ));
        assert!(reused.consumed().work >= prefix.work);
        assert!(reused.consumed().storage >= prefix.storage);
    }

    fn dependency_id() -> CheckedNodeId {
        CheckedNodeId {
            package: "pkg".into(),
            path: vec![
                CheckedNodePathSegment::Name("clause".into()),
                CheckedNodePathSegment::Dependency {
                    package: "test/producer".into(),
                    node: 7,
                },
            ],
            ordinal: 0,
        }
    }

    /// FR-322 "Operand index segments": a canonical document's index segment
    /// is a local entry, and one carrying a package is a dependency entry.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn canonical_entries_separate_local_and_dependency_segments() {
        let document = serde_json::json!({
            "a": {"package": "pkg", "ordinal": 0, "path": [{"node": 3}]},
            "b": {"package": "pkg", "ordinal": 0, "path": [
                {"node": 5, "package": "test/producer"}
            ]},
        });
        let bytes = serde_json::to_vec(&document).unwrap();
        assert_eq!(
            canonical_operand_entries(&bytes, 1 << 20).unwrap(),
            vec![
                CheckedOperandEntry::Node(3),
                CheckedOperandEntry::Dependency(CheckedDependencyOperand {
                    package: "test/producer".into(),
                    node: 5,
                }),
            ]
        );
    }

    /// A key reader holds no dependency graph, so it refuses a position.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn a_dependency_position_has_no_key() {
        assert_eq!(
            StructuralKeys::default().key(&dependency_id()).unwrap_err(),
            WireIdError::DependencyPosition {
                package: "test/producer".to_owned(),
                node: 7,
            }
        );
    }

    /// The one structural-id conversion accepts name and node segments and
    /// refuses every segment a holder resolves first.
    #[test]
    fn the_structural_key_accepts_names_and_nodes_only() {
        let keys = chain(1);
        let ids = wire_ids(&keys);
        let structural = structural_id(&keys[1]);
        assert_eq!(structural_key(&structural).unwrap(), keys[1]);
        // The document-held form of the same node holds an index segment.
        assert_eq!(
            structural_key(&ids[1]).unwrap_err(),
            WireIdError::NoGraph { index: 0 }
        );
        let mut operand = ids[1].clone();
        operand.path.pop();
        operand.path.push(CheckedNodePathSegment::Operand(3));
        assert_eq!(
            structural_key(&operand).unwrap_err(),
            WireIdError::OperandSlot { slot: 3 }
        );
        assert!(matches!(
            structural_key(&dependency_id()),
            Err(WireIdError::DependencyPosition { node: 7, .. })
        ));
    }

    /// The document view keeps a dependency position as the wire writes it.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-280")]
    #[test]
    fn the_document_view_keeps_a_dependency_position_inline() {
        let ids = wire_ids(&chain(1));
        let graph = WireGraph::new(&ids).unwrap();
        let held = serde_json::to_value(dependency_id()).unwrap();
        let value = serde_json::json!({"clause": held.clone()});
        assert_eq!(graph.document_value_in_row(0, &value).unwrap(), value);
        // The structural view has no key for it.
        assert!(graph.structural_value_in_row(0, &value).is_err());
    }

    /// The graph of FSpec's `positive-dependency-library.json`
    /// (package `test/predicates`, 19 nodes).
    fn library_graph() -> WireGraph {
        let (_, bytes) =
            filament_specification::published_files("proposals/checked-package-v2/fixtures/")
                .find(|(path, _)| path.ends_with("positive-dependency-library.json"))
                .expect("the published library fixture");
        WireGraph::read_package_bytes(bytes).expect("the library's graph")
    }

    const LIBRARY: &str = "test/predicates";

    /// A `component-guarantee` key whose `claim` node is the library node
    /// `["composite_type", "set", {"node": index}]`.
    fn library_key(index: u64, identity: &str) -> serde_json::Value {
        serde_json::json!({"component_package": identity.split_once(" using ").map_or(identity, |(package, _)| package),
            "assumptions": [], "claim": {"node": {"package": LIBRARY, "ordinal": 0,
            "path": ["composite_type", "set", {"node": index}]},
            "occurrence": {"role": "claim", "ordinal": 0}},
            "temporal": {"subject": {"identity": identity}}})
    }

    /// FR-322-AC-520 (NI-25): the key's claim node, written with index
    /// segments of the component's graph, rebuilds to the structural key of
    /// library node 8, and the written form resolves back to the held one.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_component_key_resolves_in_the_component_graph() {
        let graph = library_graph();
        let held = library_key(6, "test/predicates using m");
        let structural =
            component_key_structural(&graph, Some(LIBRARY), &held, &[]).expect("resolves");
        let node = fsl_foundation::node_wire::node_key_to_json(&graph.keys()[8]).expect("json");
        assert_eq!(structural["claim"]["node"], node);
        assert_eq!(
            component_key_held(&graph, &structural, &[]).expect("held"),
            held
        );
    }

    /// FR-322-AC-520 (NI-26): an `interface` id, written in the component's
    /// graph, rebuilds to the key of library node 15.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn an_interface_id_resolves_in_the_component_graph() {
        let graph = library_graph();
        let held = serde_json::json!({"package": LIBRARY, "ordinal": 0,
            "path": ["composite_type", "reference", {"node": 14}]});
        let structural = graph.structural_value(&held).expect("resolves");
        assert_eq!(
            structural,
            fsl_foundation::node_wire::node_key_to_json(&graph.keys()[15]).expect("json")
        );
        assert_eq!(graph.document_value(&structural).expect("held"), held);
    }

    /// FR-322-AC-520 (NI-27): an index not below the library's 19 nodes is
    /// refused at the segment's `node` member.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_component_key_index_out_of_range_names_its_member() {
        let held = library_key(19, "test/predicates using m");
        let refusal = component_key_structural(&library_graph(), Some(LIBRARY), &held, &[]);
        assert!(
            matches!(
                &refusal,
                Err(ComponentKeyRefusal::IndexOutOfRange { pointer, index: 19, len: 19 })
                    if pointer == "/claim/node/path/2/node"
            ),
            "{refusal:?}"
        );
    }

    /// FR-322-AC-520 (NI-28): a key of another package, or of a guarantee
    /// naming no component, is refused before the range check, with or
    /// without an index segment.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn a_component_key_of_another_package_is_refused_before_the_range_check() {
        let graph = library_graph();
        let foreign = library_key(19, "other using m");
        assert!(matches!(
            component_key_structural(&graph, Some(LIBRARY), &foreign, &[]),
            Err(ComponentKeyRefusal::Package)
        ));
        assert!(matches!(
            component_key_structural(
                &graph,
                None,
                &library_key(6, "test/predicates using m"),
                &[]
            ),
            Err(ComponentKeyRefusal::Package)
        ));
        let plain = serde_json::json!({"claim": {"node": {"package": LIBRARY, "ordinal": 0,
            "path": ["x"]}}, "temporal": {"subject": {"identity": "other using m"}}});
        assert!(!key_holds_index_segment(&plain));
        assert!(matches!(
            check_component_key_package(Some(LIBRARY), &plain),
            Err(ComponentKeyRefusal::Package)
        ));
    }

    /// FR-322-AC-520: the first out-of-range segment in canonical order is
    /// named, so position 2 precedes position 10.
    #[ix_trace_rs::trace("FSpec-TC-233", "FSpec-FR-322-AC-520")]
    #[test]
    fn the_first_out_of_range_segment_is_in_canonical_order() {
        let mut path = vec![serde_json::json!("p"); 12];
        path[10] = serde_json::json!({"node": 40});
        path[2] = serde_json::json!({"node": 50});
        let value = serde_json::json!({"claim": {"node": {"path": path}}});
        assert_eq!(
            out_of_range_segment(&value, 19),
            Some(("/claim/node/path/2/node".to_owned(), 50))
        );
    }

    /// Structural conversion pays only newly materialized descendants, keeps
    /// exact finite limits and preserves the original first unpaid charge.
    #[ix_trace_rs::trace("TC-1081", "FR-251-AC-49")]
    #[test]
    fn structural_key_materialization_preserves_paid_cache_and_exact_bounds() {
        let child = Arc::new(CheckedNodeId {
            package: "owner".into(),
            path: vec![CheckedNodePathSegment::Name("child".into())],
            ordinal: 0,
        });
        let root = CheckedNodeId {
            package: "owner".into(),
            path: vec![
                CheckedNodePathSegment::Name("root".into()),
                CheckedNodePathSegment::Node(Arc::clone(&child)),
                CheckedNodePathSegment::Node(child),
            ],
            ordinal: 0,
        };
        let locus = NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "composition_slot_key",
        };
        let child_key =
            NodeKey::new("owner", vec![text("child")], 0).expect("independent child key");
        let expected = NodeKey::new(
            "owner",
            vec![
                text("root"),
                PathSegment::Node(child_key.clone()),
                PathSegment::Node(child_key),
            ],
            0,
        )
        .expect("independent root key");
        assert_eq!(
            StructuralKeys::default().key(&root).expect("legacy key"),
            expected
        );
        let mut keys = StructuralKeys::default();
        let mut budget = NativeJoinBudget::new(1_000_000, 1_000_000);
        assert_eq!(
            keys.try_key(&root, &mut budget, locus).expect("paid key"),
            expected
        );
        let first = budget.consumed();
        assert!(first.work > 0 && first.storage > 0);
        assert_eq!(
            keys.by_operand.len(),
            1,
            "the shared descendant is converted once"
        );
        assert_eq!(
            keys.try_key(&root, &mut budget, locus)
                .expect("paid cached key"),
            expected
        );
        let second = budget.consumed();
        assert!(second.work - first.work < first.work);
        assert!(second.storage - first.storage < first.storage);
        assert_eq!(keys.by_operand.len(), 1);
        let mut exact = NativeJoinBudget::new(first.work, first.storage);
        assert_eq!(
            StructuralKeys::default()
                .try_key(&root, &mut exact, locus)
                .expect("exact allowance"),
            expected
        );
        assert_eq!(exact.consumed(), first);
        for (work, storage, kind) in [
            (first.work - 1, 1_000_000, NativeJoinChargeKind::Work),
            (1_000_000, first.storage - 1, NativeJoinChargeKind::Storage),
        ] {
            let mut budget = NativeJoinBudget::new(work, storage);
            let mut keys = StructuralKeys::default();
            let error = keys
                .try_key(&root, &mut budget, locus)
                .expect_err("one unpaid unit");
            let StructuralKeyMaterializationError::Budget {
                denied,
                configured_bound,
                locus: original,
            } = error
            else {
                panic!("the native denial remains typed");
            };
            assert_eq!(denied.kind, kind);
            assert_eq!(Some(denied), budget.first_unpaid());
            assert_eq!(
                configured_bound,
                match kind {
                    NativeJoinChargeKind::Work => work,
                    NativeJoinChargeKind::Storage => storage,
                }
            );
            assert_eq!(original, Some(locus));
            let consumed = budget.consumed();
            assert!(matches!(keys.try_key(&root, &mut budget, locus),
                Err(StructuralKeyMaterializationError::Budget { denied: repeated, .. }) if repeated == denied));
            assert_eq!(budget.consumed(), consumed);
        }
        let malformed = CheckedNodeId {
            package: "owner".into(),
            path: vec![CheckedNodePathSegment::Index(2)],
            ordinal: 0,
        };
        assert!(matches!(
            StructuralKeys::default().try_key(
                &malformed,
                &mut NativeJoinBudget::new(1_000_000, 1_000_000),
                locus
            ),
            Err(StructuralKeyMaterializationError::Wire(
                WireIdError::NoGraph { index: 2 }
            ))
        ));
    }
}

#[cfg(test)]
mod accounted_graph_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn bytes(depth: usize) -> Vec<u8> {
        let mut nodes =
            vec![serde_json::json!({"node_id": {"package":"p", "path":["leaf"], "ordinal":0}})];
        for index in 1..=depth {
            nodes.push(serde_json::json!({"node_id": {"package":"p", "path":["fork", {"node":index-1}, {"node":index-1}], "ordinal":0}}));
        }
        serde_json::to_vec(&serde_json::json!({"semantic_graph":{"nodes":nodes}})).unwrap()
    }

    #[trace("FSpec-FR-492-AC-19", "FR-621-AC-35")]
    #[test]
    fn accounted_graph_expansion_stops_at_identity_bound_before_exponential_copy() {
        let cancel = Cancel::new();
        let identity = IdentityLimits::default().with_input_bytes(256);
        let mut native = NativeJoinBudget::new(1_000_000, 1_000_000);
        let graph =
            WireGraph::read_package_bytes_accounted(&bytes(28), &mut native, identity, &cancel)
                .expect("shared graph is linear");
        let held = serde_json::json!({"package":"p", "path":["held", {"node":28}], "ordinal":0});
        let before = native.consumed();
        let error = graph
            .structural_value_accounted(&held, &mut native, identity, &cancel)
            .expect_err("expanded identity exceeds 256 bytes");
        assert!(
            matches!(error, WireGraphError::IdentityLimit(limit) if limit.bound == 256 && limit.required > 256)
        );
        assert!(
            native.consumed().work - before.work < 10_000,
            "refusal precedes the billion-node expansion"
        );
        assert!(
            native.first_unpaid().is_none(),
            "the identity ceiling, not native exhaustion, stopped expansion"
        );
    }

    #[trace("FSpec-FR-492-AC-19", "FR-621-AC-35", "FR-620-AC-21")]
    #[test]
    fn accounted_graph_roundtrip_retains_original_denial_and_cancel_cause() {
        let cancel = Cancel::new();
        let identity = IdentityLimits::default();
        let mut native = NativeJoinBudget::new(1_000_000, 1_000_000);
        let graph =
            WireGraph::read_package_bytes_accounted(&bytes(2), &mut native, identity, &cancel)
                .unwrap();
        let held = serde_json::json!({"package":"p", "path":["held", {"node":2}], "ordinal":0});
        let structural = graph
            .structural_value_accounted(&held, &mut native, identity, &cancel)
            .unwrap();
        assert_eq!(structural, graph.structural_value(&held).unwrap());
        assert_eq!(
            graph
                .document_value_accounted(&structural, &mut native, identity, &cancel)
                .unwrap(),
            held
        );
        let paid = native.consumed();
        assert!(paid.work > 0 && paid.storage > 0);
        let mut exhausted = NativeJoinBudget::new(0, 1_000_000);
        let error =
            WireGraph::read_package_bytes_accounted(&bytes(2), &mut exhausted, identity, &cancel)
                .unwrap_err();
        assert!(
            matches!(error, WireGraphError::Materialization(StructuralKeyMaterializationError::Budget {denied, configured_bound:0, locus:Some(_)} ) if Some(denied) == exhausted.first_unpaid())
        );
        let mut stopped = NativeJoinBudget::new(1_000_000, 1_000_000);
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            graph.structural_value_accounted(&held, &mut stopped, identity, &cancel),
            Err(WireGraphError::Cancelled(CancelCause::Requested))
        ));
        assert_eq!(stopped.consumed().work, 0);
        assert_eq!(stopped.consumed().storage, 0);
    }
}

#[cfg(test)]
mod component_slot_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn assumed_key() -> (WireGraph, serde_json::Value) {
        let own = WireGraph::of_package_value(&serde_json::json!({"semantic_graph": {"nodes": [
            {"node_id": {"package": "a", "path": ["g"], "ordinal": 0}}
        ]}}))
        .expect("graph");
        let structural = serde_json::json!({"claim": {"node":
            {"package": "a", "path": ["g"], "ordinal": 0}},
            "component_package": "a", "assumptions": [3, 7],
            "temporal": {"subject": {"identity": "a using m"}}});
        (own, structural)
    }

    #[trace("FSpec-FR-492-AC-18")]
    #[test]
    fn component_metadata_stays_separate_and_foreign_owners_refuse_in_both_forms() {
        let (graph, key) = assumed_key();
        assert!(key["temporal"]["subject"].get("assumptions").is_none());
        let mut foreign = key.clone();
        foreign["component_package"] = serde_json::json!("foreign");
        assert!(matches!(
            component_key_held(&graph, &foreign, &[3, 7]),
            Err(WireGraphError::ComponentPackage)
        ));
        assert!(matches!(
            component_key_structural(&graph, Some("a"), &foreign, &[3, 7]),
            Err(ComponentKeyRefusal::Package)
        ));
        let mut missing = key;
        missing
            .as_object_mut()
            .expect("key")
            .remove("component_package");
        assert!(matches!(
            component_key_held(&graph, &missing, &[3, 7]),
            Err(WireGraphError::ComponentPackage)
        ));
        assert!(matches!(
            component_key_structural(&graph, Some("a"), &missing, &[3, 7]),
            Err(ComponentKeyRefusal::Package)
        ));
    }

    /// Slot indices survive either identity form and are checked against
    /// the declaration's vector, independently of semantic graph size.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn assumption_slot_indices_preserve_the_declaration_binding() {
        let (own, structural) = assumed_key();
        let held = component_key_held(&own, &structural, &[3, 7]).expect("held");
        assert_eq!(held["assumptions"], serde_json::json!([3, 7]));
        assert_eq!(
            component_key_structural(&own, Some("a"), &held, &[3, 7]).expect("resolves"),
            structural
        );
    }

    /// Both conversion directions refuse another declaration's vector and
    /// values outside the strictly ascending integer-slot representation.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn malformed_assumption_slot_indices_are_refused() {
        let (own, structural) = assumed_key();
        assert!(component_key_held(&own, &structural, &[3, 8]).is_err());
        assert!(component_key_held(&own, &structural, &[]).is_err());
        for malformed in [
            serde_json::json!([7, 3]),
            serde_json::json!([3, 3]),
            serde_json::json!([-1, 7]),
            serde_json::json!([3.0, 7]),
            serde_json::json!(["3", 7]),
            serde_json::json!(null),
            serde_json::json!([{"package": "a", "path": ["g"], "ordinal": 0}, 7]),
        ] {
            let mut key = structural.clone();
            key["assumptions"] = malformed;
            assert!(component_key_held(&own, &key, &[3, 7]).is_err());
            assert!(component_key_structural(&own, Some("a"), &key, &[3, 7]).is_err());
        }
    }

    /// The assumption check refuses with the typed reason.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn assumption_refusals_are_typed() {
        let (own, structural) = assumed_key();
        assert!(matches!(
            component_key_held(&own, &structural, &[3, 8]),
            Err(WireGraphError::Assumptions(AssumptionsRefusal::Differ))
        ));
        let mut key = structural.clone();
        key["assumptions"] = serde_json::json!(null);
        assert_eq!(
            check_component_assumptions(&key, &[3, 7]),
            Err(AssumptionsRefusal::NotSlotIndices)
        );
        assert_eq!(
            check_component_assumptions(&serde_json::json!({}), &[3]),
            Err(AssumptionsRefusal::Missing)
        );
    }

    /// A document without a graph and unreadable operand bytes are typed.
    #[trace("FR-530-AC-10")]
    #[test]
    fn graph_and_operand_index_refusals_are_typed() {
        assert!(matches!(
            WireGraph::of_package_value(&serde_json::json!({})),
            Err(WireGraphError::NoNodes)
        ));
        assert_eq!(
            canonical_operand_entries(b"not canonical", 64),
            Err(OperandIndexError::Unreadable)
        );
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod key_order_tests {
    use super::*;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    /// FR-400-AC-8: node keys and their structural ids sort alike, over
    /// packages, ordinals of one and two digits, prefixes and nested keys,
    /// so a row order taken by either stays the same bytes.
    #[trace("FR-400-AC-8")]
    #[test]
    fn node_key_order_is_structural_id_order() {
        let key = |package: &str, path: Vec<PathSegment>, ordinal: u64| {
            NodeKey::new(package, path, ordinal).expect("a valid structural key")
        };
        let text = |value: &str| PathSegment::Text(value.to_owned());
        let mut keys = Vec::new();
        for package in ["a", "a/b", "b"] {
            for ordinal in [0, 2, 10] {
                for path in [vec![text("m")], vec![text("m"), text("n")], vec![text("z")]] {
                    keys.push(key(package, path, ordinal));
                }
            }
        }
        for child in keys.clone().into_iter().step_by(4) {
            keys.push(key(
                "a",
                vec![text("m"), PathSegment::Node(child.clone())],
                0,
            ));
            keys.push(key("a", vec![PathSegment::Node(child.clone())], 1));
            keys.push(key(
                "a",
                vec![PathSegment::Node(child.clone()), text("m")],
                0,
            ));
        }
        for left in &keys {
            for right in &keys {
                assert_eq!(
                    left.cmp(right),
                    structural_id(left).cmp(&structural_id(right)),
                    "{left} against {right}"
                );
            }
        }
    }
}
