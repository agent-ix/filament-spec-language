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
use std::hash::{DefaultHasher, Hash, Hasher};
use std::sync::Arc;

use crate::native_row::{NativeChargeKind, NativeLedger};
use filament_contract_model::{
    resolve_held_id, CheckedDependencyOperand, CheckedNodeId, CheckedNodePathSegment,
    CheckedOperandEntry, CheckedTraversalBudget, HeldIdRefusal, HeldIn, NativeJoinLocus,
};
use filament_exact::{Bounds, Cancel, CancelCause, InvalidNodeKey, NodeKey, PathSegment, Stop, StorageBudget};

/// Bytes charged for one retained entry or container header of a structural
/// identity whose true size the conversion does not measure.
const UNIT: u128 = 32;
use filament_semantic_value::identity_limits::IdentityLimits;
use serde::Deserialize;

/// Caller-funded graph lookup buckets, keyed by NodeKey's cached hash digest.
pub(super) type GraphIndex = HashMap<u64, Vec<(NodeKey, u64)>>;

#[implements("FR-226-AC-13")]
pub(super) fn graph_index_hash(key: &NodeKey) -> u64 {
    let mut hasher = DefaultHasher::new();
    key.hash(&mut hasher);
    hasher.finish()
}

#[implements("FR-226-AC-13")]
pub(super) fn graph_index_insert_unmetered(index: &mut GraphIndex, key: &NodeKey, position: u64) {
    let bucket = index.entry(graph_index_hash(key)).or_default();
    if let Some((_, previous)) = bucket.iter_mut().find(|(candidate, _)| candidate == key) {
        *previous = position;
    } else {
        bucket.push((key.clone(), position));
    }
}

mod native;
mod preparation;
pub use native::{
    admit_node_key_comparisons_native, compare_node_ids_native, compare_node_keys_native,
    NativeWireGraphError,
};
pub use preparation::WireGraphPreparationError;
#[doc(hidden)]
pub use preparation::{
    admit_node_key_comparisons_with, compare_node_ids_with, try_clone_node_id_with,
    visit_node_references_with,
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
    #[error("operand {operand:?} of the key is not a node of the graph")]
    OperandNotInGraph {
        /// The operand key.
        operand: NodeKey,
    },
    /// The path holds an operand where a declared, string-only path is
    /// required (a `dependency_reference` `node`).
    #[error("the path of {key:?} holds an operand where only strings are admitted")]
    NotDeclared {
        /// The key whose path holds an operand.
        key: NodeKey,
    },
    /// The rebuilt key is not a well-formed node identity.
    #[error(transparent)]
    Key(#[from] InvalidNodeKey),
    /// The caller's bounds, cancellation or live storage owner stopped the
    /// conversion.
    #[error("identity conversion stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for WireIdError {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => Self::Key(error),
            stop => Self::Stopped(stop),
        }
    }
}

/// Structural ids built for one task (an emission, a refinement encoding),
/// each operand id interned: every structural id built through one
/// `StructuralIds` holds one shared operand id per operand node, so building
/// one is linear in its own path and equal operands are one allocation.
#[derive(Debug, Default)]
#[doc(hidden)]
pub struct StructuralIds {
    interned: std::cell::RefCell<HashMap<NodeKey, Arc<CheckedNodeId>>>,
}

impl StructuralIds {
    /// Read identities emitted by this task while retaining the original
    /// operand keys. An inspection view can then share its nested keys with
    /// the source graph as well as with its other inspection entries.
    #[doc(hidden)]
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
    #[doc(hidden)]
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
    /// The caller's bounds, cancellation or live storage owner stopped the
    /// next charge.
    #[error("native structural-id conversion stopped at {locus:?}: {stop:?}")]
    Stopped {
        /// The caller's original stop.
        stop: Stop,
        /// The caller's non-owning locus for this conversion.
        locus: NativeJoinLocus,
    },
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
    budget: &impl CheckedTraversalBudget,
    locus: NativeJoinLocus,
) -> Result<CheckedNodeId, StructuralIdMaterializationError> {
    let ledger = NativeLedger::of(budget)
        .map_err(|stop| StructuralIdMaterializationError::Stopped { stop, locus })?;
    let mut provision = Metered { ledger, locus };
    provision.storage(UNIT)?;
    materialize_id(key, &mut HashMap::new(), &mut provision)
}

/// Materialize one structural identity under the caller's value and storage
/// owners. The storage lease remains live through the complete conversion.
pub fn try_structural_id_bounded(
    key: &NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<CheckedNodeId, BoundedStructuralIdError> {
    let mut provision = BoundedMaterialization {
        bounds,
        storage,
        held: None,
    };
    provision.storage(UNIT)?;
    materialize_id(key, &mut HashMap::new(), &mut provision)
}

/// A bounded structural identity conversion stopped or could not grow a
/// paid temporary container.
#[derive(Debug, thiserror::Error)]
pub enum BoundedStructuralIdError {
    /// Bounds or the storage owner stopped the conversion.
    #[error("bounds or the storage owner stopped the conversion")]
    Stopped(Stop),
    /// A paid temporary container could not allocate.
    #[error(transparent)]
    Allocation(#[from] TryReserveError),
}

struct BoundedMaterialization<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
    held: Option<filament_exact::StorageLease>,
}

impl Materialization for BoundedMaterialization<'_> {
    type Error = BoundedStructuralIdError;

    fn work(&mut self, _amount: u128) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(BoundedStructuralIdError::Stopped)
    }

    fn storage(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(BoundedStructuralIdError::Stopped)?;
        let amount = u64::try_from(amount).map_err(|_| {
            BoundedStructuralIdError::Stopped(Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                },
            ))
        })?;
        match self.held.as_mut() {
            Some(lease) => {
                let total = lease.bytes().checked_add(amount).ok_or_else(|| {
                    BoundedStructuralIdError::Stopped(Stop::Physical(
                        filament_exact::PhysicalStop::Capacity {
                            requested: filament_exact::Needed::Unrepresentable,
                        },
                    ))
                })?;
                lease
                    .resize(total)
                    .map_err(BoundedStructuralIdError::Stopped)
            }
            None => {
                self.held = Some(
                    self.storage
                        .reserve(amount)
                        .map_err(BoundedStructuralIdError::Stopped)?,
                );
                Ok(())
            }
        }
    }

    fn room<T>(&mut self, list: &mut Vec<T>, additional: usize) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(BoundedStructuralIdError::Stopped)?;
        let needed = list.len().checked_add(additional).ok_or_else(|| {
            BoundedStructuralIdError::Stopped(Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Unrepresentable,
                },
            ))
        })?;
        if needed > list.capacity() {
            let target = needed.max(list.capacity().saturating_mul(2));
            self.storage(
                (target.saturating_sub(list.capacity()) as u128)
                    .saturating_mul(core::mem::size_of::<T>() as u128),
            )?;
            list.try_reserve_exact(target.saturating_sub(list.len()))?;
        }
        Ok(())
    }

    fn text(&mut self, text: &str) -> Result<Arc<str>, Self::Error> {
        self.bounds.poll().map_err(BoundedStructuralIdError::Stopped)?;
        Ok(Arc::from(text))
    }

    fn cache_room(
        &mut self,
        cache: &mut HashMap<NodeKey, Arc<CheckedNodeId>>,
    ) -> Result<(), Self::Error> {
        self.bounds.poll().map_err(BoundedStructuralIdError::Stopped)?;
        if cache.len() == cache.capacity() {
            let target = cache.len().saturating_add(1).max(cache.capacity().saturating_mul(2));
            self.storage(
                (target.saturating_sub(cache.capacity()) as u128)
                    .saturating_mul(core::mem::size_of::<(NodeKey, Arc<CheckedNodeId>)>() as u128),
            )?;
            cache.try_reserve(target.saturating_sub(cache.len()))?;
        }
        Ok(())
    }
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
        self.storage(UNIT)?;
        let mut segments = key.view().path();
        loop {
            self.work(1)?;
            let Some(segment) = segments.next() else {
                break;
            };
            self.storage(UNIT)?;
            if let filament_exact::PathSegmentView::Text(text) = segment {
                self.storage(2 + text.len() as u128)?;
                self.work(text.len() as u128)?;
            }
        }
        // The kernel copies exactly these direct text segments; nested keys
        // are shallow owner handles. All logical copies were paid above.
        Ok(filament_exact::RankedNode::segments(key)
            .map(|segment| match segment {
                filament_exact::RankedSegment::Leaf { text, .. } => {
                    PathSegment::Text(text.to_owned())
                }
                filament_exact::RankedSegment::Child(node) => PathSegment::Node(node.clone()),
            })
            .collect())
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
    ledger: NativeLedger<'a>,
    locus: NativeJoinLocus,
}

impl Materialization for Metered<'_> {
    type Error = StructuralIdMaterializationError;

    fn work(&mut self, _amount: u128) -> Result<(), Self::Error> {
        self.ledger
            .work()
            .map_err(|stop| StructuralIdMaterializationError::Stopped {
                stop,
                locus: self.locus,
            })
    }
    fn storage(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.ledger
            .charge_bytes(amount)
            .map_err(|stop| StructuralIdMaterializationError::Stopped {
                stop,
                locus: self.locus,
            })
    }
    fn room<T>(&mut self, list: &mut Vec<T>, additional: usize) -> Result<(), Self::Error> {
        let element = core::mem::size_of::<T>() as u128;
        let Some(needed) = list.len().checked_add(additional) else {
            self.storage((list.len() as u128 + additional as u128).saturating_mul(element))?;
            list.try_reserve_exact(additional)?;
            return Ok(());
        };
        if needed > list.capacity() {
            let target = needed.max(list.capacity().saturating_mul(2));
            self.storage((target as u128).saturating_mul(element))?;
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
        self.storage(UNIT)?;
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
    provision.storage(UNIT)?;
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
    provision.storage(UNIT)?;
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
        provision.storage(UNIT)?;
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
        provision.storage(UNIT)?;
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
    /// The caller's bounds, cancellation or live storage owner stopped a charge.
    #[error("native structural-key conversion stopped at {locus:?}: {stop:?}")]
    Stopped {
        /// The caller's original stop.
        stop: Stop,
        /// The caller's non-owning locus on the shared invocation.
        locus: NativeJoinLocus,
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
    fn work_units(&mut self, units: u128) -> Result<(), Self::Error> {
        for _ in 0..units {
            self.work()?;
        }
        Ok(())
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error>;
    fn text(&mut self, value: &str) -> Result<String, Self::Error>;
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error>;
    fn key(
        &mut self,
        package: String,
        path: Vec<PathSegment>,
        ordinal: u64,
    ) -> Result<NodeKey, Self::Error>;
    #[implements("FR-226-AC-13")]
    fn index_insert(
        &mut self,
        index: &mut GraphIndex,
        key: &NodeKey,
        position: u64,
    ) -> Result<(), Self::Error> {
        graph_index_insert_unmetered(index, key, position);
        Ok(())
    }
}

trait KeyWork: KeyProvision {
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error>;
}

struct BoundedKey<'a> {
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
}

impl KeyProvision for BoundedKey<'_> {
    type Error = WireIdError;
    fn work(&mut self) -> Result<(), Self::Error> {
        Ok(self.bounds.poll()?)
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
        Ok(NodeKey::construct(
            package,
            path,
            ordinal,
            self.bounds,
            self.storage,
        )?)
    }
}

impl KeyWork for BoundedKey<'_> {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        Ok(Arc::clone(value))
    }
}

struct MeteredKey<'a, 'b> {
    ledger: &'b mut NativeLedger<'a>,
    locus: NativeJoinLocus,
}

impl MeteredKey<'_, '_> {
    fn stopped(&self, stop: Stop) -> StructuralKeyMaterializationError {
        match stop {
            Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => {
                StructuralKeyMaterializationError::Wire(WireIdError::Key(error))
            }
            stop => StructuralKeyMaterializationError::Stopped {
                stop,
                locus: self.locus,
            },
        }
    }
    fn storage(&mut self, amount: u128) -> Result<(), StructuralKeyMaterializationError> {
        self.ledger
            .charge_bytes(amount)
            .map_err(|stop| self.stopped(stop))
    }
}

impl KeyProvision for MeteredKey<'_, '_> {
    type Error = StructuralKeyMaterializationError;
    fn retain(&mut self, amount: u128) -> Result<(), Self::Error> {
        self.storage(amount)
    }
    fn work(&mut self) -> Result<(), Self::Error> {
        self.ledger.work().map_err(|stop| self.stopped(stop))
    }
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        if list.len() == list.capacity() {
            let additional = list.len().max(1);
            let entries = 1 + list.len() as u128 + additional as u128;
            self.storage(entries.saturating_mul(core::mem::size_of::<T>() as u128))?;
            list.try_reserve_exact(additional)?;
        }
        Ok(())
    }
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        self.work()?;
        if !value.is_empty() {
            self.storage(1 + value.len() as u128)?;
        }
        let mut text = String::new();
        text.try_reserve_exact(value.len())?;
        text.push_str(value);
        Ok(text)
    }
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.storage(UNIT)?;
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
        NodeKey::construct(
            package,
            path,
            ordinal,
            self.ledger.bounds(),
            self.ledger.owner(),
        )
        .map_err(|stop| self.stopped(stop))
    }
}

impl KeyWork for MeteredKey<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn shared_text(&mut self, value: &Arc<str>) -> Result<Arc<str>, Self::Error> {
        self.storage(UNIT)?;
        Ok(Arc::clone(value))
    }
}

impl StructuralKeys {
    /// The key of `id`, which holds no index segment.
    ///
    /// # Errors
    ///
    /// [`WireIdError::NoGraph`] at an index segment, or [`WireIdError::Key`].
    pub fn key(
        &mut self,
        id: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, WireIdError> {
        self.key_with(id, &mut BoundedKey { bounds, storage })
    }

    /// Convert this identity and its shared descendants under caller bounds
    /// and storage. Cache hits observe cancellation and every new copy or
    /// temporary reservation is admitted before it allocates.
    pub fn try_key(
        &mut self,
        id: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
        locus: NativeJoinLocus,
    ) -> Result<NodeKey, StructuralKeyMaterializationError> {
        let mut ledger = NativeLedger::new(bounds, storage)
            .map_err(|stop| StructuralKeyMaterializationError::Stopped { stop, locus })?;
        self.key_with(
            id,
            &mut MeteredKey {
                ledger: &mut ledger,
                locus,
            },
        )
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
pub fn structural_key(
    id: &CheckedNodeId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<NodeKey, WireIdError> {
    StructuralKeys::default().key(id, bounds, storage)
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

/// Failure from a route-bounded projection, keeping interruption distinct
/// from a malformed graph or identity.
#[derive(Debug, thiserror::Error)]
pub enum BoundedWireGraphError {
    /// The caller's execution bounds or storage owner stopped the projection.
    #[error("bounded wire graph projection stopped: {0:?}")]
    Stop(Stop),
    /// The graph or input identity is malformed or cannot be resolved.
    #[error(transparent)]
    Graph(#[from] WireGraphError),
}

fn bounded_graph_error(error: WireGraphError) -> BoundedWireGraphError {
    match error {
        WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped { stop, .. })
        | WireGraphError::Materialization(StructuralKeyMaterializationError::Wire(
            WireIdError::Stopped(stop),
        ))
        | WireGraphError::Id(WireIdError::Stopped(stop)) => BoundedWireGraphError::Stop(stop),
        WireGraphError::Cancelled(cause) => BoundedWireGraphError::Stop(Stop::Cancelled { cause }),
        other => BoundedWireGraphError::Graph(other),
    }
}

fn grow_projection_stack<T>(
    stack: &mut Vec<T>,
    lease: &mut filament_exact::StorageLease,
    additional: usize,
    bounds: &filament_exact::Bounds,
) -> Result<(), BoundedWireGraphError> {
    let needed = stack.len().checked_add(additional).ok_or_else(|| {
        BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::Exact(u64::MAX),
            },
        ))
    })?;
    if needed <= stack.capacity() {
        return Ok(());
    }
    bounds.poll().map_err(BoundedWireGraphError::Stop)?;
    let capacity = needed.max(stack.capacity().saturating_mul(2)).max(1);
    let bytes = capacity
        .checked_mul(std::mem::size_of::<T>())
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| {
            BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Exact(u64::MAX),
                },
            ))
        })?;
    lease.resize(bytes).map_err(BoundedWireGraphError::Stop)?;
    stack.try_reserve_exact(capacity - stack.capacity()).map_err(|_| {
        BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
            filament_exact::PhysicalStop::Allocation {
                requested_bytes: capacity.saturating_mul(std::mem::size_of::<T>()),
            },
        ))
    })?;
    Ok(())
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
    let (bounds, storage) = test_limits::limits();
    preparation::index_segments_unmetered(id, &bounds, &storage)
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
pub fn resolve_operand_slots(
    wire: &mut serde_json::Value,
    native: &impl CheckedTraversalBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<(), WireGraphError> {
    let graph = WireGraph::of_package_value(wire, native.bounds(), native.storage())?;
    let semantic_graph = &mut wire["semantic_graph"];
    let nodes = semantic_graph["nodes"]
        .as_array_mut()
        .ok_or(WireGraphError::NoNodes)?;
    for (holder, node) in nodes.iter_mut().enumerate() {
        *node = graph.document_value_in_row(holder, node, native, identity, cancel)?;
    }
    semantic_graph
        .as_object_mut()
        .unwrap()
        .remove("operand_rows");
    Ok(())
}

/// Resolve local operand slots in a checked-package document under the
/// caller's bounds and storage owner.
///
/// The document's already admitted operand rows are applied directly; no
/// cumulative work or join ledger is created.
pub fn resolve_operand_slots_bounded(
    wire: &mut serde_json::Value,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), BoundedWireGraphError> {
    bounds.poll().map_err(BoundedWireGraphError::Stop)?;
    let graph = WireGraph::of_package_value(wire, bounds, storage)
        .map_err(BoundedWireGraphError::Graph)?;
    let semantic_graph = wire
        .get_mut("semantic_graph")
        .and_then(serde_json::Value::as_object_mut)
        .ok_or_else(|| BoundedWireGraphError::Graph(WireGraphError::NoNodes))?;
    let nodes = semantic_graph
        .get_mut("nodes")
        .and_then(serde_json::Value::as_array_mut)
        .ok_or_else(|| BoundedWireGraphError::Graph(WireGraphError::NoNodes))?;
    for (holder, node) in nodes.iter_mut().enumerate() {
        bounds.poll().map_err(BoundedWireGraphError::Stop)?;
        resolve_bounded_value(&graph, node, holder, bounds, storage)?;
    }
    semantic_graph.remove("operand_rows");
    Ok(())
}

fn resolve_bounded_value(
    graph: &WireGraph,
    value: &mut serde_json::Value,
    holder: usize,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<(), BoundedWireGraphError> {
    let mut pending = vec![value];
    while let Some(current) = pending.pop() {
        bounds.poll().map_err(BoundedWireGraphError::Stop)?;
        if current.as_object().is_some_and(|object| {
            foreign_id_container(object) || certificate_identity(object)
        }) {
            continue;
        }
        let is_id = current.as_object().is_some_and(|object| {
            object.len() == 3
                && object.contains_key("package")
                && object.contains_key("path")
                && object.contains_key("ordinal")
        });
        if is_id {
            let encoded = serde_json::to_vec(current)
                .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::IdWrite(error)))?;
            let id_storage = u64::try_from(encoded.len())
                .unwrap_or(u64::MAX)
                .checked_mul(2)
                .ok_or_else(|| {
                    BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                        filament_exact::PhysicalStop::Capacity {
                            requested: filament_exact::Needed::Exact(u64::MAX),
                        },
                    ))
                })?;
            let _id_lease = storage
                .reserve(id_storage)
                .map_err(BoundedWireGraphError::Stop)?;
            let mut id: CheckedNodeId = serde_json::from_slice(&encoded)
                .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::NodeIdRead(error)))?;
            id = graph
                .resolved_in_row(holder, &id)
                .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::Id(error)))?;
            if !id
                .path
                .iter()
                .any(|segment| matches!(segment, CheckedNodePathSegment::Dependency { .. }))
            {
                let key = graph
                    .key(&id, bounds, storage)
                    .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::Id(error)))?;
                id = graph
                    .wire_id(&key)
                    .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::Id(error)))?;
            }
            *current = serde_json::to_value(id)
                .map_err(|error| BoundedWireGraphError::Graph(WireGraphError::IdWrite(error)))?;
            continue;
        }
        match current {
            serde_json::Value::Object(object) => {
                pending.extend(object.values_mut());
            }
            serde_json::Value::Array(items) => pending.extend(items.iter_mut()),
            _ => {}
        }
    }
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
#[doc(hidden)]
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
#[doc(hidden)]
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
pub fn resolved_package_value(
    bytes: &[u8],
    native: &impl CheckedTraversalBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<serde_json::Value, WireGraphError> {
    let mut wire: serde_json::Value =
        serde_json::from_slice(bytes).map_err(WireGraphError::Document)?;
    resolve_operand_slots(&mut wire, native, identity, cancel)?;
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

/// FSpec FR-322 "Scope" (NI-28): the key of a `component-guarantee` slot
/// carries the subject identity of the package of the slot's component
/// (`package`, `None` when the guarantee names no `components` entry), or,
/// when its subject carries no identity, names that package in its
/// `component_package` member. A `component_package` present beside a
/// subject identity must name the same package.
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
    let component_package = key
        .get("component_package")
        .and_then(serde_json::Value::as_str);
    // FSpec FR-492 keeps the component package out of the closed FR-331
    // subject, so a key without a subject identity names it there alone.
    if key_subject_package(key).or(component_package) != Some(package)
        || component_package.is_some_and(|component_package| component_package != package)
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
    native: &impl CheckedTraversalBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<serde_json::Value, ComponentKeyRefusal> {
    check_component_key_package(package, key)?;
    check_component_assumptions(key, assumptions)
        .map_err(|refusal| ComponentKeyRefusal::Unresolved(refusal.into()))?;
    let mut provision =
        AccountedGraph::new(native, identity, cancel).map_err(ComponentKeyRefusal::Unresolved)?;
    // The key is admitted under the identity limits before the range check
    // walks it.
    provision
        .encode(key, u64::MAX)
        .map_err(ComponentKeyRefusal::Unresolved)?;
    let len = graph.keys().len();
    if let Some((pointer, index)) = out_of_range_segment(key, len) {
        return Err(ComponentKeyRefusal::IndexOutOfRange {
            pointer,
            index,
            len,
        });
    }
    graph
        .identity_value(key, None, IdentityView::Structural, &mut provision)
        .map_err(ComponentKeyRefusal::Unresolved)
}

/// Resolve a component key under its original accounting, identity and stop
/// authority. Package and source-assumption checks precede operand resolution.
///
/// # Errors
/// The original native or stop refusal, metadata mismatch or graph refusal.
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
fn component_key_structural_accounted(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
    native: &impl CheckedTraversalBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
) -> Result<serde_json::Value, WireGraphError> {
    let mut provision = AccountedGraph::new(native, identity, cancel)?;
    provision.encode(key, u64::MAX)?;
    check_component_key_package(package, key).map_err(|_| WireGraphError::ComponentPackage)?;
    check_component_assumptions(key, assumptions)?;
    // The shared resolver checks every held operand against this exact graph.
    graph.identity_value(key, None, IdentityView::Structural, &mut provision)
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
    native: &impl CheckedTraversalBudget,
    identity: IdentityLimits,
    cancel: &Cancel,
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
    graph.document_value_accounted(key, native, identity, cancel)
}

/// Resolve a component key under the route's configured identity byte limit,
/// bounds and live storage owner.
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
pub fn component_key_structural_with_identity_bounds(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
    identity: IdentityLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<serde_json::Value, BoundedWireGraphError> {
    let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
    component_key_structural_accounted(
        graph, package, key, assumptions, &traversal, identity, bounds.cancel(),
    )
    .map_err(bounded_graph_error)
}

/// Write a component key's document-held form under the route's configured
/// identity byte limit, bounds and live storage owner.
#[implements("FR-1044-AC-15", "FR-530-AC-10", "FSpec-FR-492-AC-18")]
pub fn component_key_held_with_identity_bounds(
    graph: &WireGraph,
    key: &serde_json::Value,
    assumptions: &[usize],
    identity: IdentityLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<serde_json::Value, BoundedWireGraphError> {
    let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
    component_key_held(graph, key, assumptions, &traversal, identity, bounds.cancel())
        .map_err(bounded_graph_error)
}

/// Resolve a structural component key against its package graph under the
/// route's bounded execution context.
pub fn component_key_structural_bounded(
    graph: &WireGraph,
    package: Option<&str>,
    key: &serde_json::Value,
    assumptions: &[usize],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedWireGraphError> {
    check_component_key_package(package, key)
        .map_err(|_| BoundedWireGraphError::Graph(WireGraphError::ComponentPackage))?;
    check_component_assumptions(key, assumptions)
        .map_err(|error| BoundedWireGraphError::Graph(error.into()))?;
    graph.structural_value_bounded(key, bounds, storage)
}

/// Write a structural component key in the component graph's held form under
/// the route's bounded execution context.
pub fn component_key_held_bounded(
    graph: &WireGraph,
    key: &serde_json::Value,
    assumptions: &[usize],
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<serde_json::Value, BoundedWireGraphError> {
    let package = key
        .get("component_package")
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| BoundedWireGraphError::Graph(WireGraphError::ComponentPackage))?;
    if key.pointer("/claim/node/package").and_then(serde_json::Value::as_str) != Some(package) {
        return Err(BoundedWireGraphError::Graph(WireGraphError::ComponentPackage));
    }
    check_component_assumptions(key, assumptions)
        .map_err(|error| BoundedWireGraphError::Graph(error.into()))?;
    graph.document_value_bounded(key, bounds, storage)
}

/// The pointer of the component key's declaration-owned peer assumptions.
const ASSUMPTIONS: &str = "/assumptions";

/// One checked-package document's `semantic_graph`: the rebuilt key of every
/// node, by graph index, and the index of every key.
#[derive(Clone, Default)]
pub struct WireGraph {
    admission: Option<filament_contract_model::AdmissionBinding>,
    keys: Vec<NodeKey>,
    /// Each node's id with its operands resolved, in graph order.
    resolved: Vec<Arc<CheckedNodeId>>,
    index: GraphIndex,
    // Native preparation uses funded canonical ordered insertion. Other routes
    // use hash buckets and preserve the last graph position for duplicate keys.
    ordered_index: Vec<(NodeKey, u64)>,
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
                    let compared = compare_node_ids_with(candidate, id, &mut provision.ledger);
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
    ledger: NativeLedger<'a>,
    cancel: &'a Cancel,
    identity: IdentityLimits,
}

impl<'a> AccountedGraph<'a> {
    fn new(
        native: &'a impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &'a Cancel,
    ) -> Result<Self, WireGraphError> {
        let ledger = NativeLedger::of(native).map_err(|stop| {
            StructuralKeyMaterializationError::Stopped {
                stop,
                locus: graph_locus(),
            }
        })?;
        Ok(Self {
            ledger,
            cancel,
            identity,
        })
    }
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
    fn charge(&mut self, kind: NativeChargeKind, amount: u128) -> Result<(), WireGraphError> {
        self.poll()?;
        let mut owner = MeteredKey {
            ledger: &mut self.ledger,
            locus: graph_locus(),
        };
        match kind {
            NativeChargeKind::Work => owner.work()?,
            NativeChargeKind::Storage => owner.storage(amount)?,
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn bytes(&mut self, bytes: &[u8]) -> Result<(), WireGraphError> {
        self.poll()?;
        for chunk in bytes.chunks(4096) {
            self.charge(NativeChargeKind::Work, chunk.len() as u128)?;
            self.charge(NativeChargeKind::Storage, chunk.len() as u128)?;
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
                        (NativeChargeKind::Work, units)
                    }
                    filament_canonical::ReservationRequest::Initialized { bytes, .. }
                    | filament_canonical::ReservationRequest::Capacity { bytes } => {
                        (NativeChargeKind::Storage, bytes)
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
        let key = fsl_foundation::node_wire::node_key_from_text(
            text,
            self.ledger.bounds(),
            self.ledger.owner(),
        );
        key.map_err(|stop| match stop {
            Stop::Semantic(filament_exact::SemanticStop::NodeWire(error)) => {
                WireGraphError::NodeWire(error)
            }
            Stop::Semantic(filament_exact::SemanticStop::NodeKey(error)) => {
                WireGraphError::Id(WireIdError::Key(error))
            }
            Stop::Cancelled { cause } => WireGraphError::Cancelled(cause),
            stop => WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
                stop,
                locus: graph_locus(),
            }),
        })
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
            self.owner.retain(UNIT)?;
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
        self.charge(NativeChargeKind::Storage, amount)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn work(&mut self) -> Result<(), Self::Error> {
        self.charge(NativeChargeKind::Work, 1)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn room<T>(&mut self, list: &mut Vec<T>) -> Result<(), Self::Error> {
        self.poll()?;
        if list.len() == list.capacity() {
            let additional = list.len().max(1);
            self.retain(
                (1 + list.len() as u128 + additional as u128)
                    .saturating_mul(size_of::<T>() as u128),
            )?;
            list.try_reserve_exact(additional)
                .map_err(StructuralKeyMaterializationError::Allocation)?;
        }
        Ok(())
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn text(&mut self, value: &str) -> Result<String, Self::Error> {
        self.poll()?;
        Ok(MeteredKey {
            ledger: &mut self.ledger,
            locus: graph_locus(),
        }
        .text(value)?)
    }
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn cache_room(&mut self, cache: &mut StructuralKeys) -> Result<(), Self::Error> {
        self.poll()?;
        Ok(MeteredKey {
            ledger: &mut self.ledger,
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
            ledger: &mut self.ledger,
            locus: graph_locus(),
        }
        .key(package, path, ordinal)?)
    }
    #[implements("FR-226-AC-13", "FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn index_insert(
        &mut self,
        index: &mut GraphIndex,
        key: &NodeKey,
        position: u64,
    ) -> Result<(), Self::Error> {
        self.work()?;
        let hash = graph_index_hash(key);
        if let Some(bucket) = index.get_mut(&hash) {
            for entry in bucket.iter_mut() {
                self.work()?;
                if entry.0 == *key {
                    self.work()?;
                    entry.1 = position;
                    return Ok(());
                }
            }
            self.room(bucket)?;
            bucket.push((key.clone(), position));
            return Ok(());
        }

        self.retain(UNIT)?;
        if index.len() == index.capacity() {
            let additional = index.len().max(1);
            self.retain((1 + index.len() as u128 + additional as u128).saturating_mul(UNIT))?;
            index
                .try_reserve(additional)
                .map_err(StructuralKeyMaterializationError::Allocation)?;
        }
        let mut bucket = Vec::new();
        self.room(&mut bucket)?;
        bucket.push((key.clone(), position));
        index.insert(hash, bucket);
        Ok(())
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
    pub fn new<'a>(
        ids: impl IntoIterator<Item = &'a CheckedNodeId>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WireIdError> {
        preparation::new_bounded(ids, bounds, storage)
    }

    #[implements("FR-226-AC-13", "FSpec-FR-492-AC-19", "FR-620-AC-21")]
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
        provision.retain(UNIT + len as u128 * size_of::<Option<NodeKey>>() as u128)?;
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
                provision.retain(UNIT)?;
                resolved[node] = Arc::new(held);
                keys[node] = Some(key);
                open[node] = false;
                stack.pop();
            }
        }
        provision.retain(UNIT + len as u128 * size_of::<(NodeKey, u64)>() as u128)?;
        let keys: Vec<NodeKey> = keys.into_iter().flatten().collect();
        let mut index = GraphIndex::new();
        for (at, key) in keys.iter().enumerate() {
            provision.index_insert(&mut index, key, at as u64)?;
        }
        Ok(Self {
            admission: None,
            keys,
            resolved,
            index,
            ordered_index: Vec::new(),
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
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WireIdError> {
        Self::with_operand_rows_with(ids, rows, &mut BoundedKey { bounds, storage })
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
    #[doc(hidden)]
    pub fn key_in_row(
        &self,
        holder: usize,
        id: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, WireIdError> {
        if self.rows.is_empty() {
            return self.key(id, bounds, storage);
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
        self.key_of_held(id, &held, Some(row), bounds, storage)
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

    /// Read the existing graph shape under the original cumulative native
    /// ledger and stop handle, admitting parse storage before parsing and each
    /// graph/key allocation before retaining it.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn read_package_bytes_accounted(
        bytes: &[u8],
        native: &impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<Self, WireGraphError> {
        let mut provision = AccountedGraph::new(native, identity, cancel)?;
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

    /// Reconstruct the package graph under the route's value bounds, storage
    /// owner, and structural identity byte limit.
    pub fn read_package_bytes_with_identity_bounds(
        bytes: &[u8],
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, BoundedWireGraphError> {
        let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
        Self::read_package_bytes_accounted(bytes, &traversal, identity, bounds.cancel())
            .map_err(bounded_graph_error)
    }

    /// Read a checked-package graph under the route's bounds and storage
    /// owner. Parsing and graph construction hold an admission lease for the
    /// input and parsed tree until the graph has been built.
    pub fn read_package_bytes_bounded(
        bytes: &[u8],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, BoundedWireGraphError> {
        bounds.poll().map_err(BoundedWireGraphError::Stop)?;
        let estimate = (bytes.len() as u64)
            .checked_mul(4)
            .ok_or_else(|| BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Capacity {
                    requested: filament_exact::Needed::Exact(u64::MAX),
                },
            )))?;
        let _lease = storage
            .reserve(estimate)
            .map_err(BoundedWireGraphError::Stop)?;
        let envelope: serde_json::Value =
            serde_json::from_slice(bytes).map_err(WireGraphError::Document).map_err(BoundedWireGraphError::Graph)?;
        Self::of_package_value(&envelope, bounds, storage).map_err(bounded_graph_error)
    }

    /// The graph of the checked-package document `envelope`, already parsed.
    ///
    /// # Errors
    ///
    /// As [`WireGraph::read_package_bytes`].
    pub fn of_package_value(
        envelope: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WireGraphError> {
        let nodes = envelope["semantic_graph"]["nodes"]
            .as_array()
            .ok_or(WireGraphError::NoNodes)?;
        let ids = nodes
            .iter()
            .map(|node| id_of_value(&node["node_id"]))
            .collect::<Result<Vec<_>, _>>()?;
        if envelope["semantic_graph"].get("operand_rows").is_none() {
            return Ok(Self::new(&ids, bounds, storage)?);
        }
        let rows: Vec<Vec<CheckedOperandEntry>> =
            Deserialize::deserialize(&envelope["semantic_graph"]["operand_rows"])
                .map_err(WireGraphError::OperandRows)?;
        Ok(Self::with_operand_rows(&ids, &rows, bounds, storage)?)
    }

    /// The graph whose nodes, in graph order, are the JSON `nodes`.
    ///
    /// # Errors
    ///
    /// As [`WireGraph::read_package_bytes`].
    pub fn of_node_values(
        nodes: &[serde_json::Value],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, WireGraphError> {
        let ids = nodes
            .iter()
            .map(|node| id_of_value(&node["node_id"]))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self::new(&ids, bounds, storage)?)
    }

    /// The key of the JSON node id `id` this document holds.
    ///
    /// # Errors
    ///
    /// The JSON reader's message, or the [`WireGraph::key`] refusal.
    pub fn key_of_value(
        &self,
        id: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, WireGraphError> {
        Ok(self.key(&id_of_value(id)?, bounds, storage)?)
    }

    /// Resolve document-held identities to structural form using the route's
    /// bounds and storage owner. Every visited value and node key is admitted
    /// through those same route resources.
    pub fn structural_value_bounded(
        &self,
        value: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        self.project_value_bounded(value, false, bounds, storage)
    }

    /// Write structural identities in this document's held form using the
    /// route's bounds and storage owner.
    pub fn document_value_bounded(
        &self,
        value: &serde_json::Value,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        self.project_value_bounded(value, true, bounds, storage)
    }

    /// Resolve document-held identities using the caller's structural identity
    /// byte limit, cancellation handle, and live storage owner.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn structural_value_with_identity_bounds(
        &self,
        value: &serde_json::Value,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
        self.structural_value_accounted(value, &traversal, identity, bounds.cancel())
            .map_err(bounded_graph_error)
    }

    /// Write structural identities in their document-held form using the
    /// caller's identity byte limit and live execution resources.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    pub fn document_value_with_identity_bounds(
        &self,
        value: &serde_json::Value,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        let traversal = filament_contract_model::CheckedNativeTraversalBudget::new(bounds, storage);
        self.document_value_accounted(value, &traversal, identity, bounds.cancel())
            .map_err(bounded_graph_error)
    }

    fn project_value_bounded(
        &self,
        value: &serde_json::Value,
        to_document: bool,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        let mut stack_lease = storage
            .reserve(0)
            .map_err(BoundedWireGraphError::Stop)?;
        let mut measure = Vec::new();
        grow_projection_stack(&mut measure, &mut stack_lease, 1, bounds)?;
        measure.push(value);
        let mut bytes = 0u64;
        while let Some(current) = measure.pop() {
            bounds.poll().map_err(BoundedWireGraphError::Stop)?;
            bytes = bytes.checked_add(std::mem::size_of::<serde_json::Value>() as u64).ok_or_else(|| {
                BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Exact(u64::MAX),
                    },
                ))
            })?;
            match current {
                serde_json::Value::Array(values) => {
                    grow_projection_stack(&mut measure, &mut stack_lease, values.len(), bounds)?;
                    measure.extend(values.iter());
                }
                serde_json::Value::Object(values) => {
                    grow_projection_stack(&mut measure, &mut stack_lease, values.len(), bounds)?;
                    for key in values.keys() {
                        let key_bytes = (key.len() as u64).checked_mul(4).ok_or_else(|| {
                            BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::Capacity {
                                    requested: filament_exact::Needed::Exact(u64::MAX),
                                },
                            ))
                        })?;
                        bytes = bytes.checked_add(key_bytes).ok_or_else(|| {
                            BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                                filament_exact::PhysicalStop::Capacity {
                                    requested: filament_exact::Needed::Exact(u64::MAX),
                                },
                            ))
                        })?;
                    }
                    measure.extend(values.values());
                }
                serde_json::Value::String(text) => {
                    let text_bytes = (text.len() as u64).checked_mul(4).ok_or_else(|| {
                        BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                            filament_exact::PhysicalStop::Capacity {
                                requested: filament_exact::Needed::Exact(u64::MAX),
                            },
                        ))
                    })?;
                    bytes = bytes.checked_add(text_bytes).ok_or_else(|| {
                        BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                            filament_exact::PhysicalStop::Capacity {
                                requested: filament_exact::Needed::Exact(u64::MAX),
                            },
                        ))
                    })?;
                }
                _ => {}
            }
        }
        drop(measure);
        drop(stack_lease);
        let output_lease = storage.reserve(bytes).map_err(BoundedWireGraphError::Stop)?;
        let mut output = value.clone();
        let mut pending = Vec::new();
        let mut pending_lease = storage
            .reserve(0)
            .map_err(BoundedWireGraphError::Stop)?;
        grow_projection_stack(&mut pending, &mut pending_lease, 1, bounds)?;
        pending.push(&mut output);
        while let Some(current) = pending.pop() {
            bounds.poll().map_err(BoundedWireGraphError::Stop)?;
            if current.as_object().is_some_and(|object| {
                foreign_id_container(object) || certificate_identity(object)
            }) {
                continue;
            }
            let is_id = current.as_object().is_some_and(|object| {
                object.len() == 3
                    && object.contains_key("package")
                    && object.contains_key("path")
                    && object.contains_key("ordinal")
            });
            if is_id {
                *current = if to_document {
                    let key = fsl_foundation::node_wire::node_key_from_json(
                        current, bounds, storage,
                    )
                    .map_err(BoundedWireGraphError::Stop)?;
                    self.wire_value_bounded(&key, storage)?
                } else {
                    let key = self
                        .key_of_value(current, bounds, storage)
                        .map_err(bounded_graph_error)?;
                    fsl_foundation::node_wire::node_key_to_json(&key, bounds, storage)
                        .map_err(BoundedWireGraphError::Stop)?
                };
                continue;
            }
            match current {
                serde_json::Value::Object(object) => {
                    grow_projection_stack(&mut pending, &mut pending_lease, object.len(), bounds)?;
                    pending.extend(object.values_mut());
                }
                serde_json::Value::Array(items) => {
                    grow_projection_stack(&mut pending, &mut pending_lease, items.len(), bounds)?;
                    pending.extend(items.iter_mut());
                }
                _ => {}
            }
        }
        drop(output_lease);
        Ok(output)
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

    fn wire_value_bounded(
        &self,
        key: &NodeKey,
        storage: &filament_exact::StorageBudget,
    ) -> Result<serde_json::Value, BoundedWireGraphError> {
        let path_len = key.view().path().count();
        let estimated = (key.package().len() as u64)
            .checked_add((path_len as u64).checked_mul(64).ok_or_else(|| {
                BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Exact(u64::MAX),
                    },
                ))
            })?)
            .and_then(|bytes| bytes.checked_add(128))
            .ok_or_else(|| {
                BoundedWireGraphError::Stop(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Capacity {
                        requested: filament_exact::Needed::Exact(u64::MAX),
                    },
                ))
            })?;
        let _lease = storage
            .reserve(estimated)
            .map_err(BoundedWireGraphError::Stop)?;
        let id = self
            .wire_id(key)
            .map_err(|error| bounded_graph_error(WireGraphError::from(error)))?;
        Ok(serde_json::to_value(&id).expect("an index-segment node id is plain JSON"))
    }

    /// Convert a node-held JSON value using its holder's operand row.
    ///
    /// # Errors
    ///
    /// Refuses invalid slots, graph indices or structural identities.
    #[cfg(any(test, feature = "test-support"))]
    #[doc(hidden)]
    pub fn structural_value_in_row(
        &self,
        holder: usize,
        value: &serde_json::Value,
        native: &impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            Some(holder),
            IdentityView::Structural,
            &mut AccountedGraph::new(native, identity, cancel)?,
        )
    }

    /// Inspect a node-held JSON value with its local operand slots written
    /// as document-held graph indices. Foreign package references retain
    /// their own graph's indices. This is an inspection value, not V2 wire.
    ///
    /// # Errors
    ///
    /// Refuses invalid local slots, indices or structural identities.
    #[doc(hidden)]
    pub fn document_value_in_row(
        &self,
        holder: usize,
        value: &serde_json::Value,
        native: &impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            Some(holder),
            IdentityView::Document,
            &mut AccountedGraph::new(native, identity, cancel)?,
        )
    }

    /// Resolve document-held identities with the original accounting and stop
    /// authority. Structural expansion observes the original identity byte limit.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn structural_value_accounted(
        &self,
        value: &serde_json::Value,
        native: &impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            None,
            IdentityView::Structural,
            &mut AccountedGraph::new(native, identity, cancel)?,
        )
    }

    /// Write identities in their document-held form using the same original
    /// authority as structural projection.
    ///
    /// # Errors
    /// The original native denial, cancellation, identity or graph refusal.
    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn document_value_accounted(
        &self,
        value: &serde_json::Value,
        native: &impl CheckedTraversalBudget,
        identity: IdentityLimits,
        cancel: &Cancel,
    ) -> Result<serde_json::Value, WireGraphError> {
        self.identity_value(
            value,
            None,
            IdentityView::Document,
            &mut AccountedGraph::new(native, identity, cancel)?,
        )
    }

    #[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
    fn identity_value(
        &self,
        value: &serde_json::Value,
        holder: Option<usize>,
        view: IdentityView,
        provision: &mut AccountedGraph<'_>,
    ) -> Result<serde_json::Value, WireGraphError> {
        // Admit the input copy through the existing canonical event walker;
        // identity limits apply to each expanded identity below.
        provision.encode(value, u64::MAX)?;
        let mut value = value.clone();
        let mut pending = vec![(&mut value, holder)];
        while let Some((current, mut holder)) = pending.pop() {
            provision.work()?;
            if current
                .as_object()
                .is_some_and(|object| foreign_id_container(object) || certificate_identity(object))
            {
                continue;
            }
            if holder.is_none() && !self.rows.is_empty() && current.get("node_tag").is_some() {
                let id = id_of_value(&current["node_id"])?;
                let key = self.key_accounted(&id, provision)?;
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
                provision.encode(current, provision.identity.input_bytes)?;
                if matches!(view, IdentityView::Document) && is_nested_structural(current) {
                    let key = provision.structural_key(current)?;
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
                let key = self.key_accounted(&id, provision)?;
                *current = match view {
                    IdentityView::Structural => provision.structural_json(&key)?,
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
    #[implements("FR-226-AC-13")]
    pub fn index_of(&self, key: &NodeKey) -> Option<u64> {
        if self.ordered_index.is_empty() {
            self.index
                .get(&graph_index_hash(key))
                .and_then(|bucket| bucket.iter().find(|(candidate, _)| candidate == key))
                .map(|(_, position)| *position)
        } else {
            self.ordered_index
                .binary_search_by(|(candidate, _)| candidate.cmp(key))
                .ok()
                .map(|at| self.ordered_index[at].1)
        }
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
    pub fn key(
        &self,
        id: &CheckedNodeId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, WireIdError> {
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
        self.key_of_held(id, &held, None, bounds, storage)
    }

    /// The key of `held`, `id` resolved. The operands the graph holds are
    /// keyed already; seed them so only this id's own path is converted. `row`
    /// is the holding node's operand row when `id` is node-held.
    fn key_of_held(
        &self,
        id: &CheckedNodeId,
        held: &CheckedNodeId,
        row: Option<&[CheckedOperandEntry]>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<NodeKey, WireIdError> {
        self.key_of_held_using(id, held, row, &mut BoundedKey { bounds, storage })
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
        let path = filament_exact::RankedNode::segments(key)
            .map(|segment| match segment {
                filament_exact::RankedSegment::Leaf { text, .. } => {
                    Ok(CheckedNodePathSegment::Name(text.into()))
                }
                filament_exact::RankedSegment::Child(operand) => self
                    .index_of(operand)
                    .map(CheckedNodePathSegment::Index)
                    .ok_or_else(|| WireIdError::OperandNotInGraph {
                        operand: operand.clone(),
                    }),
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
mod tests;

/// Generous and cancelled limits for the unit tests.
#[cfg(any(test, feature = "test-support"))]
pub(crate) mod test_limits {
    use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass, ValueLimits};

    fn values() -> ValueLimits {
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 16,
            text_scalars: 1 << 16,
            normalized_scalars: 1 << 16,
            unit_edges: 1 << 16,
            value_occurrences: 1 << 16,
        }
    }

    pub(crate) fn limits() -> (Bounds, StorageBudget) {
        (
            Bounds::new(values(), Cancel::new()),
            StorageBudget::new(StorageClass::Workspace, 1 << 34),
        )
    }

    #[allow(dead_code, reason = "used by the unit tests only")]
    pub(crate) fn limits_cancelled(cause: CancelCause) -> (Bounds, StorageBudget) {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        (
            Bounds::new(values(), cancel),
            StorageBudget::new(StorageClass::Workspace, 1 << 34),
        )
    }
}

#[cfg(test)]
mod accounted_graph_tests {
    use super::*;
    use filament_contract_model::CheckedNativeTraversalBudget;
    use filament_exact::StorageClass;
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
        let identity = IdentityLimits::default().with_input_bytes(256);
        let (bounds, storage) = test_limits::limits();
        let graph =
            WireGraph::read_package_bytes_with_identity_bounds(&bytes(28), identity, &bounds, &storage)
                .expect("shared graph is linear");
        let held = serde_json::json!({"package":"p", "path":["held", {"node":28}], "ordinal":0});
        let error = graph
            .structural_value_with_identity_bounds(&held, identity, &bounds, &storage)
            .expect_err("expanded identity exceeds 256 bytes");
        assert!(
            matches!(error, BoundedWireGraphError::Graph(WireGraphError::IdentityLimit(limit))
                if limit.bound == 256 && limit.required > 256)
        );
    }

    #[trace("FR-226-AC-13", "FSpec-FR-492-AC-19", "FR-620-AC-21")]
    #[test]
    fn accounted_graph_index_funds_map_and_bucket_reservations() {
        let identity = IdentityLimits::default();
        let (bounds, storage) = super::test_limits::limits();
        let key = NodeKey::construct(
            "p".to_owned(),
            vec![PathSegment::Text("leaf".to_owned())],
            0,
            &bounds,
            &storage,
        )
        .expect("valid index key");
        let hash = graph_index_hash(&key);
        let mut index = GraphIndex::new();
        let funded = CheckedNativeTraversalBudget::new(&bounds, &storage);
        {
            let mut provision = AccountedGraph::new(&funded, identity, bounds.cancel()).unwrap();
            provision
                .index_insert(&mut index, &key, 7)
                .expect("funded map and bucket reservations");
            provision
                .index_insert(&mut index, &key, 9)
                .expect("funded duplicate updates its position");
        }
        assert_eq!(index[&hash].len(), 1);
        assert_eq!(index[&hash][0].1, 9);

        let storage = StorageBudget::new(StorageClass::Workspace, 0);
        let empty = CheckedNativeTraversalBudget::new(&bounds, &storage);
        let mut rejected_index = GraphIndex::new();
        let error = AccountedGraph::new(&empty, identity, bounds.cancel())
            .and_then(|mut provision| provision.index_insert(&mut rejected_index, &key, 11));
        assert!(matches!(
            error.map_err(bounded_graph_error),
            Err(BoundedWireGraphError::Stop(Stop::Physical(
                filament_exact::PhysicalStop::WorkspaceLimit { bound: 0, .. }
            )))
        ));
        assert!(rejected_index.is_empty(), "denial precedes index insertion");
    }

    #[trace("FSpec-FR-492-AC-19", "FR-621-AC-35", "FR-620-AC-21")]
    #[test]
    fn accounted_graph_roundtrip_retains_original_cancel_cause() {
        let identity = IdentityLimits::default();
        let (bounds, storage) = test_limits::limits();
        let graph =
            WireGraph::read_package_bytes_with_identity_bounds(&bytes(2), identity, &bounds, &storage)
                .unwrap();
        let held = serde_json::json!({"package":"p", "path":["held", {"node":2}], "ordinal":0});
        let structural = graph
            .structural_value_with_identity_bounds(&held, identity, &bounds, &storage)
            .unwrap();
        assert_eq!(
            graph
                .document_value_with_identity_bounds(&structural, identity, &bounds, &storage)
                .unwrap(),
            held
        );
        bounds.cancel().cancel(CancelCause::Requested);
        assert!(matches!(
            graph.structural_value_with_identity_bounds(&held, identity, &bounds, &storage),
            Err(BoundedWireGraphError::Stop(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ));
    }
}

#[cfg(test)]
mod component_slot_tests {
    use super::*;
    use ix_trace_rs::trace;

    fn assumed_key() -> (WireGraph, serde_json::Value) {
        let (bounds, storage) = test_limits::limits();
        let own = WireGraph::of_package_value(
            &serde_json::json!({"semantic_graph": {"nodes": [
                {"node_id": {"package": "a", "path": ["g"], "ordinal": 0}}
            ]}}),
            &bounds,
            &storage,
        )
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
        let (bounds, storage) = test_limits::limits();
        let identity = IdentityLimits::default();
        let (graph, key) = assumed_key();
        assert!(key["temporal"]["subject"].get("assumptions").is_none());
        let mut foreign = key.clone();
        foreign["component_package"] = serde_json::json!("foreign");
        assert!(matches!(
            component_key_held_with_identity_bounds(&graph, &foreign, &[3, 7], identity, &bounds, &storage),
            Err(BoundedWireGraphError::Graph(WireGraphError::ComponentPackage))
        ));
        assert!(matches!(
            component_key_structural_with_identity_bounds(
                &graph,
                Some("a"),
                &foreign,
                &[3, 7],
                identity,
                &bounds,
                &storage
            ),
            Err(BoundedWireGraphError::Graph(WireGraphError::ComponentPackage))
        ));
        let mut missing = key;
        missing
            .as_object_mut()
            .expect("key")
            .remove("component_package");
        assert!(matches!(
            component_key_held_with_identity_bounds(&graph, &missing, &[3, 7], identity, &bounds, &storage),
            Err(BoundedWireGraphError::Graph(WireGraphError::ComponentPackage))
        ));
        // The structural form receives its owner separately; the top-level
        // component_package field is only corroborating metadata there.
        assert!(component_key_structural_with_identity_bounds(
            &graph,
            Some("a"),
            &missing,
            &[3, 7],
            identity,
            &bounds,
            &storage
        )
        .is_ok());
    }

    /// Slot indices survive either identity form and are checked against
    /// the declaration's vector, independently of semantic graph size.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn assumption_slot_indices_preserve_the_declaration_binding() {
        let (bounds, storage) = test_limits::limits();
        let identity = IdentityLimits::default();
        let (own, structural) = assumed_key();
        let held = component_key_held_with_identity_bounds(&own, &structural, &[3, 7], identity, &bounds, &storage)
            .expect("held");
        assert_eq!(held["assumptions"], serde_json::json!([3, 7]));
        assert_eq!(
            component_key_structural_with_identity_bounds(
                &own,
                Some("a"),
                &held,
                &[3, 7],
                identity,
                &bounds,
                &storage
            )
            .expect("resolves"),
            structural
        );
    }

    /// Both conversion directions refuse another declaration's vector and
    /// values outside the strictly ascending integer-slot representation.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn malformed_assumption_slot_indices_are_refused() {
        let (bounds, storage) = test_limits::limits();
        let identity = IdentityLimits::default();
        let (own, structural) = assumed_key();
        assert!(
            component_key_held_with_identity_bounds(&own, &structural, &[3, 8], identity, &bounds, &storage).is_err()
        );
        assert!(component_key_held_with_identity_bounds(&own, &structural, &[], identity, &bounds, &storage).is_err());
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
            assert!(component_key_held_with_identity_bounds(&own, &key, &[3, 7], identity, &bounds, &storage).is_err());
            assert!(component_key_structural_with_identity_bounds(
                &own,
                Some("a"),
                &key,
                &[3, 7],
                identity,
                &bounds,
                &storage
            )
            .is_err());
        }
    }

    /// The assumption check refuses with the typed reason.
    #[trace("FR-530-AC-10", "FR-1044-AC-15")]
    #[test]
    fn assumption_refusals_are_typed() {
        let (bounds, storage) = test_limits::limits();
        let identity = IdentityLimits::default();
        let (own, structural) = assumed_key();
        assert!(matches!(
            component_key_held_with_identity_bounds(&own, &structural, &[3, 8], identity, &bounds, &storage),
            Err(BoundedWireGraphError::Graph(WireGraphError::Assumptions(
                AssumptionsRefusal::Differ
            )))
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
        let (bounds, storage) = test_limits::limits();
        assert!(matches!(
            WireGraph::of_package_value(&serde_json::json!({}), &bounds, &storage),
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
            let (bounds, storage) = test_limits::limits();
            NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage)
                .expect("a valid structural key")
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
                    "{left:?} against {right:?}"
                );
            }
        }
    }
}
