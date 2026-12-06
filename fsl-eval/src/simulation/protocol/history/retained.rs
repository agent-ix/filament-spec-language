// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-owned logical retention of the original native value graph.
//!
//! FR-255 Behavior 14 counts lengths, never allocator capacities or RSS. Each
//! newly promoted root Value and newly encountered shared container/type/node
//! payload costs 256 bytes. Each retained reference costs 8 bytes. Owned
//! sequences cost length * element size; text costs its exact UTF-8 length;
//! integers cost 8 bytes per logical 64-bit magnitude limb. Both decimal
//! representations and all Text payload/retained/SourceLiteral text remain in
//! the original Value and are counted without rendering or normalization.
//! Private occurrence counters and lazy numeric images are implementation
//! metadata covered by the fixed overhead, rather than a second user payload.
//!
//! The arena pays producer/index metadata and its root/parent references
//! separately. It calls retain only for a genuinely new root promotion. The
//! request keeps this one ledger across all items and promotions. Shallow
//! strong handles pin every allocation whose address the ledger records; the
//! addresses have no semantic, occurrence, compatibility or wire authority.

use std::collections::BTreeSet;
use std::mem::size_of;
use std::sync::Arc;

use filament_exact::{
    BoundedQuantityType, CarriedQuantityType, Charge, ChargePoint, CollectionType, CollectionValue,
    CompositeValue, DecimalType, EffectiveId, FieldValue, Integer, IntegerInterval, MapType,
    MapValue, NodeKey, NodePathIter, ObjectReference, OptionValue, PathSegment, Quantity,
    QuantityCarrier, Rational, RationalDomain, TextProvenance, UnionValue, UnitId, Value, ValueArc,
    ValueType, VariantId,
};
use fsl_foundation::budget::DiagnosticBudget;
use fsl_foundation::node_wire::{project_node_key, NodeIdentitySink};
use ix_trace_rs::implements;

use super::admission::ProjectionStop;
use crate::simulation::model::ModelKeyError;
use crate::simulation::EncodingRefusal;

mod enum_storage;
mod state_storage;

#[cfg(test)]
mod text_tests;

const PAYLOAD: u64 = 256;
const REFERENCE: u64 = 8;

/// One explicit request's funded allocation ledger; it creates no allowance.
pub(super) struct LogicalValueRetention<'owner> {
    owner: &'owner DiagnosticBudget,
    seen: Vec<Seen>,
    mark: Option<StorageMark>,
}

// Every stored address is accompanied by a shallow strong handle, or belongs
// to a descendant pinned by an earlier NodeRoot. No pointed-to data is read
// through an address. GC removes entries only after a complete funded mark.
// NodeAnchor pins a live graph without claiming its root payload was retained.
enum Seen {
    EnumMembers(filament_semantic_value::enumeration::EnumMemberIndex),
    EnumMemberNames(ValueArc<Vec<String>>),
    Option(ValueArc<OptionValue>),
    Composite(ValueArc<CompositeValue>),
    Union(ValueArc<UnionValue>),
    Collection(ValueArc<CollectionValue>),
    Map(ValueArc<MapValue>),
    Type(Arc<ValueType>),
    CollectionType(Arc<CollectionType>),
    MapType(Arc<MapType>),
    CarriedQuantityType(Arc<CarriedQuantityType>),
    BoundedQuantityType(Arc<BoundedQuantityType>),
    StateFields(Arc<Vec<fsl_semantics::model::state::StateField>>),
    Contracts(Arc<BTreeSet<NodeKey>>),
    StatePopulation(Arc<fsl_semantics::model::state::StateObjects>),
    StateObject(Arc<fsl_semantics::model::state::StateObject>),
    StateObjectKey(Arc<str>),
    NodeRoot(NodeKey),
    NodeAnchor(NodeKey),
    NodeChild(usize),
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum StorageId {
    EnumMemberNames(usize),
    Option(usize),
    Composite(usize),
    Union(usize),
    Collection(usize),
    Map(usize),
    Type(usize),
    CollectionType(usize),
    MapType(usize),
    CarriedQuantityType(usize),
    BoundedQuantityType(usize),
    StateFields(usize),
    Contracts(usize),
    StatePopulation(usize),
    StateObject(usize),
    StateObjectKey(usize),
    Node(usize),
    Anchor(usize),
}

impl Seen {
    #[implements("FR-226-AC-13")]
    fn id(&self) -> Option<StorageId> {
        Some(match self {
            Self::EnumMembers(_) => return None,
            Self::EnumMemberNames(value) => {
                StorageId::EnumMemberNames(ValueArc::as_ptr(value) as usize)
            }
            Self::Option(value) => StorageId::Option(ValueArc::as_ptr(value) as usize),
            Self::Composite(value) => StorageId::Composite(ValueArc::as_ptr(value) as usize),
            Self::Union(value) => StorageId::Union(ValueArc::as_ptr(value) as usize),
            Self::Collection(value) => StorageId::Collection(ValueArc::as_ptr(value) as usize),
            Self::Map(value) => StorageId::Map(ValueArc::as_ptr(value) as usize),
            Self::Type(value) => StorageId::Type(Arc::as_ptr(value) as usize),
            Self::CollectionType(value) => StorageId::CollectionType(Arc::as_ptr(value) as usize),
            Self::MapType(value) => StorageId::MapType(Arc::as_ptr(value) as usize),
            Self::CarriedQuantityType(value) => {
                StorageId::CarriedQuantityType(Arc::as_ptr(value) as usize)
            }
            Self::BoundedQuantityType(value) => {
                StorageId::BoundedQuantityType(Arc::as_ptr(value) as usize)
            }
            Self::StateFields(value) => StorageId::StateFields(Arc::as_ptr(value) as usize),
            Self::Contracts(value) => StorageId::Contracts(Arc::as_ptr(value) as usize),
            Self::StatePopulation(value) => StorageId::StatePopulation(Arc::as_ptr(value) as usize),
            Self::StateObject(value) => StorageId::StateObject(Arc::as_ptr(value) as usize),
            Self::StateObjectKey(value) => {
                StorageId::StateObjectKey(Arc::as_ptr(value) as *const () as usize)
            }
            Self::NodeRoot(value) => StorageId::Node(value.package().as_ptr() as usize),
            Self::NodeChild(address) => StorageId::Node(*address),
            Self::NodeAnchor(value) => StorageId::Anchor(value.package().as_ptr() as usize),
        })
    }
}

/// No original strong handle is removed while this attempted mark can fail.
struct StorageMark {
    ids: Vec<StorageId>,
    // Positions of actual existing strong enum roots in THIS stable Seen
    // vector during the mark pass. Native shares_storage_with owns identity;
    // these positions are neither invented storage IDs nor emitted values.
    enum_roots: Vec<usize>,
    anchors: Vec<Seen>,
}

pub(super) struct StorageSweep {
    keep: Vec<bool>,
    anchors: Vec<Seen>,
}

enum Task<'value> {
    EnumMembers(&'value filament_semantic_value::enumeration::EnumMemberIndex),
    EnumMemberNames(&'value ValueArc<Vec<String>>),
    StateInputs(&'value fsl_semantics::model::state::ModelState),
    KnownStateInputs(&'value fsl_semantics::model::state::ModelState),
    ConstructedState(&'value fsl_semantics::model::state::ModelState),
    MarkState(&'value fsl_semantics::model::state::ModelState),
    StatePopulation(&'value Arc<fsl_semantics::model::state::StateObjects>),
    StateObject(&'value Arc<fsl_semantics::model::state::StateObject>),
    StateObjectKey(&'value Arc<str>),
    KnownStateValue(&'value Value),
    KnownNode(&'value NodeKey),
    ConstructedType(&'value ValueType),
    KnownType(&'value ValueType),
    StateFields(&'value Arc<Vec<fsl_semantics::model::state::StateField>>),
    Contracts(&'value Arc<BTreeSet<NodeKey>>),
    Value(&'value Value),
    CopyValue(&'value Value),
    CopyReference(&'value ObjectReference),
    Reference(&'value ObjectReference),
    Type(&'value ValueType),
    Node(&'value NodeKey),
    BorrowedValue(&'value Value),
    BorrowedType(&'value ValueType),
    BorrowedNode(&'value NodeKey),
    ConstructedValue(&'value Value),
    Unit(&'value UnitId),
    UnitInput(&'value UnitId),
    Variant(&'value VariantId),
    VariantInput(&'value VariantId),
    Effective(&'value EffectiveId),
    ConstructedOriginEffective(&'value EffectiveId),
    CopyEffective(&'value EffectiveId),
    Integer(&'value Integer),
    CopyInteger(&'value Integer),
    CopyUnit(&'value UnitId),
    CopyVariant(&'value VariantId),
    CopyNode(&'value NodeKey),
}

#[derive(Clone, Copy)]
enum InputStorage {
    Retain,
    Known,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum TypeStorage {
    Retain,
    Known,
    Constructed,
}
impl TypeStorage {
    fn child(self, value: &ValueType) -> Task<'_> {
        match self {
            Self::Retain => Task::Type(value),
            Self::Known | Self::Constructed => Task::KnownType(value),
        }
    }
}
impl InputStorage {
    fn node(self, node: &NodeKey) -> Task<'_> {
        match self {
            Self::Retain => Task::BorrowedNode(node),
            Self::Known => Task::KnownNode(node),
        }
    }
}

// Only the controlled native chooser construction callback may select
// Constructed. It has already admitted the original P-node's allocations;
// adoption still funds actual ledger pins and this inspection's temporaries.
#[derive(Clone, Copy, Eq, PartialEq)]
enum NodeStorage {
    Measure,
    Constructed,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum EffectiveStorage {
    Retain,
    ConstructedOrigin,
}

impl<'owner> LogicalValueRetention<'owner> {
    pub(super) fn adopt_constructed_origin_node(
        &mut self,
        node: &NodeKey,
    ) -> Result<(), ProjectionStop> {
        let checkpoint = self.seen.len();
        let result = work(self.owner, 1)
            .and_then(|()| self.node_with_storage(node, NodeStorage::Constructed));
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    /// Original budget identity, before a constructor inspects either ledger.
    #[implements("FR-226-AC-13")]
    pub(super) fn shares_owner_with(&self, owner: &DiagnosticBudget) -> bool {
        self.owner.shares_owner_with(owner)
    }

    /// Only the controlled origin-delta continuation calls this operation.
    /// The original node ledger must already pin this exact native backing;
    /// no outgoing reference, new node, payload adoption or key walk occurs.
    #[implements("FR-226-AC-13")]
    pub(super) fn require_origin_node(&self, node: &NodeKey) -> Result<(), ProjectionStop> {
        work(self.owner, 1)?;
        if self.contains(StorageId::Node(node.package().as_ptr() as usize))? {
            Ok(())
        } else {
            Err(ProjectionStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "diagnostic-origin-delta",
                    "native-node-input-was-registered-before-copy",
                ),
            ))
        }
    }

    /// Inspect the SAME effective-identity parts after their actual controlled
    /// constructor paid owned chain/text. No shared payload exists in those
    /// original fields; real worklist/inspection costs remain admitted.
    #[implements("FR-226-AC-13")]
    pub(super) fn inspect_constructed_origin_effective(
        &mut self,
        identity: &EffectiveId,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::ConstructedOriginEffective(identity))
    }

    /// Register an actual borrowed prepared descriptor before its diagnostic
    /// use. This is the normal logical owner walk; no COPY work or constructed
    /// backing adoption is performed. Its root remains the caller's borrow.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_type(&mut self, value: &ValueType) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::Type(value))
    }

    /// Register an original borrowed prepared reference through normal input
    /// retention. COPY work is charged only when a real later clone occurs.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_prepared_reference(
        &mut self,
        value: &ObjectReference,
    ) -> Result<(), ProjectionStop> {
        retain(self.owner, PAYLOAD)?;
        self.walk_atomic(Task::Reference(value))
    }

    /// Admit the actual shared selected-contract set, including its native
    /// entries and original NodeKey children. Equal independently allocated
    /// sets remain independent storage; only this original Arc pins its ID.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_contracts(
        &mut self,
        contracts: &Arc<BTreeSet<NodeKey>>,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::Contracts(contracts))
    }

    /// Liveness only; retain_contracts has already registered this backing.
    /// Traversal may preserve existing child pins but never adopts payloads.
    #[implements("FR-226-AC-13")]
    pub(super) fn mark_contracts(
        &mut self,
        contracts: &Arc<BTreeSet<NodeKey>>,
    ) -> Result<(), ProjectionStop> {
        self.walk(Task::Contracts(contracts))
    }

    /// Borrow the actual diagnostic owner; no clone or new counters are needed.
    #[implements("FR-226-AC-13")]
    pub(super) fn new(owner: &'owner DiagnosticBudget) -> Self {
        Self {
            owner,
            seen: Vec::new(),
            mark: None,
        }
    }

    /// Admit a genuinely new root and its original payload before promotion.
    /// Failed promotion discards its new ledger pins, while admitted charges
    /// remain consumed. A retry cannot mistake an unfinished payload for an
    /// already funded one; dropping inspection storage never refunds usage.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        retain(self.owner, PAYLOAD)?;
        self.walk_atomic(Task::Value(value))
    }

    /// Admit the SAME original logical input while funding the actual native
    /// COPY work. This is never used for promotion/adoption by move.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_copy(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        retain(self.owner, PAYLOAD)?;
        self.walk_atomic(Task::CopyValue(value))
    }

    /// Admit an original reference before its first diagnostic-owned clone.
    /// This is the same root and payload walk as Value::Reference, borrowed
    /// without constructing an unfunded temporary Value or native clone.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_reference(
        &mut self,
        reference: &ObjectReference,
    ) -> Result<(), ProjectionStop> {
        retain(self.owner, PAYLOAD)?;
        self.walk_atomic(Task::CopyReference(reference))
    }

    /// Start one transactional liveness pass. The same borrowed graph visitor
    /// visits every supplied root; only its temporary worklists are newly paid.
    pub(super) fn begin_mark(&mut self) {
        debug_assert!(self.mark.is_none());
        self.mark = Some(StorageMark {
            ids: Vec::new(),
            enum_roots: Vec::new(),
            anchors: Vec::new(),
        });
    }

    pub(super) fn mark_value(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.walk(Task::Value(value))
    }

    /// Register the actual original native field-vector backing. The caller
    /// borrows it; its future outgoing Arc clone has a separate admission.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_state_fields(
        &mut self,
        fields: &Arc<Vec<fsl_semantics::model::state::StateField>>,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::StateFields(fields))
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn mark_state_fields(
        &mut self,
        fields: &Arc<Vec<fsl_semantics::model::state::StateField>>,
    ) -> Result<(), ProjectionStop> {
        self.walk(Task::StateFields(fields))
    }

    /// Keep the already registered reference's actual native child roots alive.
    /// This is liveness traversal only: no root, payload or outgoing reference
    /// is charged again, and unknown baseline payload is never adopted.
    #[implements("FR-226-AC-13")]
    pub(super) fn mark_reference(&mut self, value: &ObjectReference) -> Result<(), ProjectionStop> {
        self.walk(Task::Reference(value))
    }

    pub(super) fn mark_type(&mut self, value: &ValueType) -> Result<(), ProjectionStop> {
        self.walk(Task::Type(value))
    }

    pub(super) fn mark_node(&mut self, value: &NodeKey) -> Result<(), ProjectionStop> {
        self.walk(Task::Node(value))
    }

    /// Discard only the attempted pass's temporary marks/new pins. Original
    /// ledger entries and their existing pins are unchanged on every refusal.
    pub(super) fn abort_mark(&mut self) {
        self.mark = None;
    }

    /// Prepare every fallible sweep decision and destination reservation before
    /// changing retained roots. Even a denied final reservation keeps all data.
    pub(super) fn finish_mark(&mut self) -> Result<StorageSweep, ProjectionStop> {
        let mut keep = Vec::new();
        for (position, entry) in self.seen.iter().enumerate() {
            let marked = self.mark.as_ref().expect("active storage mark");
            let mut live = false;
            if matches!(entry, Seen::EnumMembers(_)) {
                for held in &marked.enum_roots {
                    work(self.owner, 1)?;
                    if *held == position {
                        live = true;
                        break;
                    }
                }
            }
            for id in &marked.ids {
                work(self.owner, 1)?;
                if Some(*id) == entry.id() {
                    live = true;
                    break;
                }
            }
            push(self.owner, &mut keep, live)?;
        }
        let additional = self
            .mark
            .as_ref()
            .expect("active storage mark")
            .anchors
            .len();
        // Each staged pin already owns its paid strong handle. Moving it into
        // the ledger needs a distinct sequence slot, not a second Arc clone.
        let requested = self
            .seen
            .len()
            .checked_add(additional)
            .and_then(|n| n.checked_mul(size_of::<Seen>()))
            .ok_or_else(overflow)?;
        sequence::<Seen>(self.owner, additional)?;
        self.seen.try_reserve_exact(additional).map_err(|_| {
            ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
                requested,
            }))
        })?;
        // Commit only reads/moves these prepared slots. Admit that sweep work
        // now, while every original pin can still be preserved on refusal.
        let sweep_work = self
            .seen
            .len()
            .checked_add(additional)
            .ok_or_else(overflow)?;
        work(
            self.owner,
            u64::try_from(sweep_work).map_err(|_| overflow())?,
        )?;
        let marked = self.mark.take().expect("active storage mark");
        Ok(StorageSweep {
            keep,
            anchors: marked.anchors,
        })
    }

    /// Infallible commit after both ledgers and the arena prepared their plans.
    pub(super) fn sweep(&mut self, plan: StorageSweep) {
        let mut index = 0;
        // The plan owns all new child/ancestor pins throughout this removal.
        self.seen.retain(|_| {
            let keep = plan.keep[index];
            index += 1;
            keep
        });
        self.seen.extend(plan.anchors);
    }

    fn payload(&self, bytes: u64) -> Result<(), ProjectionStop> {
        if self.mark.is_some() {
            Ok(())
        } else {
            retain(self.owner, bytes)
        }
    }

    fn payload_text(&self, value: &str) -> Result<(), ProjectionStop> {
        if self.mark.is_some() {
            Ok(())
        } else {
            text(self.owner, value)
        }
    }

    fn payload_sequence<T>(&self, len: usize) -> Result<(), ProjectionStop> {
        if self.mark.is_some() {
            Ok(())
        } else {
            sequence::<T>(self.owner, len)
        }
    }

    #[implements("FR-226-AC-13")]
    fn input_text(&self, value: &str, copying: bool) -> Result<(), ProjectionStop> {
        if copying && !value.is_empty() {
            work(
                self.owner,
                u64::try_from(value.len()).map_err(|_| overflow())?,
            )?;
        }
        self.payload_text(value)
    }

    #[implements("FR-226-AC-13")]
    fn effective_parts(
        &mut self,
        identity: &EffectiveId,
        copying: bool,
    ) -> Result<(), ProjectionStop> {
        self.effective_parts_using(identity, copying, EffectiveStorage::Retain)
    }

    #[implements("FR-226-AC-13")]
    fn effective_parts_using(
        &mut self,
        identity: &EffectiveId,
        copying: bool,
        storage: EffectiveStorage,
    ) -> Result<(), ProjectionStop> {
        if copying {
            work(self.owner, 1)?;
        }
        let chain = identity.owner_chain();
        if storage == EffectiveStorage::Retain {
            self.payload_sequence::<filament_exact::OriginalDeclarationKey>(chain.len())?;
        }
        for original in chain {
            work(self.owner, 1)?;
            if copying {
                work(self.owner, 1)?;
            }
            if storage == EffectiveStorage::Retain {
                self.input_text(original.package(), copying)?;
                self.input_text(original.node(), copying)?;
            }
        }
        Ok(())
    }

    fn mark_id(&mut self, id: StorageId) -> Result<bool, ProjectionStop> {
        let marked = self.mark.as_mut().expect("active storage mark");
        for existing in &marked.ids {
            work(self.owner, 1)?;
            if *existing == id {
                return Ok(false);
            }
        }
        push(self.owner, &mut marked.ids, id)?;
        Ok(true)
    }

    fn mark_node_anchor(
        &mut self,
        node: &NodeKey,
        has_retained: bool,
    ) -> Result<(), ProjectionStop> {
        if !has_retained {
            return Ok(());
        }
        let address = node.package().as_ptr() as usize;
        for entry in &self.seen {
            work(self.owner, 1)?;
            if matches!(entry, Seen::NodeRoot(key) if key.package().as_ptr() as usize == address) {
                // Its normal Node mark keeps the existing strong root pin.
                return Ok(());
            }
        }
        let anchor = StorageId::Anchor(address);
        for entry in &self.seen {
            work(self.owner, 1)?;
            if entry.id() == Some(anchor) {
                self.mark_id(anchor)?;
                return Ok(());
            }
        }
        let marked = self.mark.as_mut().expect("active storage mark");
        for entry in &marked.anchors {
            work(self.owner, 1)?;
            if entry.id() == Some(anchor) {
                return Ok(());
            }
        }
        // A live actual child key can previously have been pinned only through
        // a dead ancestor. Pin THIS original root before releasing that parent.
        // An unseen baseline ancestor can similarly pin already-retained child
        // data; its own payload is never registered as paid by this anchor.
        retain(self.owner, REFERENCE)?;
        reserve_slot(self.owner, &mut marked.anchors)?;
        marked.anchors.push(Seen::NodeAnchor(node.clone()));
        Ok(())
    }

    /// Original chooser input, before its real shallow container copy. The
    /// chooser owns that copy's outer reference; this ledger owns the first
    /// retained shared payload and its own strong pins.
    pub(super) fn borrowed_value(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::BorrowedValue(value))
    }

    /// Admit the actual copied descriptor's logical fields and register shared
    /// metadata before cloning. The caller separately admits physical copy
    /// reservations and each outgoing reference before the native copy.
    pub(super) fn borrowed_type(&mut self, value: &ValueType) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::BorrowedType(value))
    }

    pub(super) fn borrowed_node(&mut self, node: &NodeKey) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::BorrowedNode(node))
    }

    /// Only the private whole-nth constructor calls this after every borrowed
    /// seed/type/key copy passed its input hook. Unknown Value container Arcs
    /// are then actual newly constructed backings, not a variant-based guess.
    /// No type or node allocation is adopted by this path.
    /// The actual owned unit copy borrows the original unit descriptor.
    /// Use the same input mode as a copied Quantity ValueType; outgoing
    /// native-node references belong to the caller's real copy operation.
    pub(super) fn admit_unit_copy(&mut self, unit: &UnitId) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::UnitInput(unit))
    }

    pub(super) fn adopt_constructed_value(&mut self, value: &Value) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::ConstructedValue(value))
    }

    /// The synchronous original node factory has admitted and constructed
    /// this actual root under this same owner before this adoption edge.
    pub(super) fn adopt_constructed_node(&mut self, node: &NodeKey) -> Result<(), ProjectionStop> {
        self.adopt_constructed_origin_node(node)
    }

    /// Share the arena's native-node ledger with retained origin metadata.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_origin_node(&mut self, node: &NodeKey) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::Node(node))
    }

    /// Retain the owned native identity buffers of an origin's field owner.
    #[implements("FR-226-AC-13")]
    pub(super) fn retain_origin_effective(
        &mut self,
        identity: &EffectiveId,
    ) -> Result<(), ProjectionStop> {
        self.walk_atomic(Task::Effective(identity))
    }

    #[implements("FR-226-AC-13")]
    fn walk_atomic(&mut self, root: Task<'_>) -> Result<(), ProjectionStop> {
        let checkpoint = self.seen.len();
        let result = self.walk(root);
        if result.is_err() {
            self.seen.truncate(checkpoint);
        }
        result
    }

    #[implements("FR-226-AC-13")]
    fn contains(&self, id: StorageId) -> Result<bool, ProjectionStop> {
        for entry in &self.seen {
            work(self.owner, 1)?;
            if entry.id() == Some(id) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[implements("FR-226-AC-13")]
    fn remember(
        &mut self,
        id: StorageId,
        pin: impl FnOnce() -> Seen,
    ) -> Result<bool, ProjectionStop> {
        if self.mark.is_some() {
            return self.mark_id(id);
        }
        if self.contains(id)? {
            return Ok(false);
        }
        // The ledger's strong reference is admitted before even its shallow
        // clone. reserve_slot also admits the ledger's logical sequence slot.
        retain(self.owner, REFERENCE)?;
        reserve_slot(self.owner, &mut self.seen)?;
        self.seen.push(pin());
        Ok(true)
    }

    #[implements("FR-226-AC-13")]
    fn walk(&mut self, root: Task<'_>) -> Result<(), ProjectionStop> {
        let mut pending = Vec::new();
        push(self.owner, &mut pending, root)?;
        while let Some(task) = pending.pop() {
            work(self.owner, 1)?;
            match task {
                Task::EnumMembers(index) => self.enum_members(index, &mut pending)?,
                Task::EnumMemberNames(names) => self.enum_member_names(names)?,
                Task::StateInputs(state) => {
                    self.state_storage(state, state_storage::Pass::Inputs)?
                }
                Task::KnownStateInputs(state) => {
                    self.state_storage(state, state_storage::Pass::Known)?
                }
                Task::ConstructedState(state) => {
                    self.state_storage(state, state_storage::Pass::Constructed)?
                }
                Task::MarkState(state) => self.state_storage(state, state_storage::Pass::Mark)?,
                Task::StatePopulation(objects) => self.state_population(objects)?,
                Task::StateObject(object) => self.state_object(object)?,
                Task::StateObjectKey(key) => self.state_object_key(key)?,
                Task::KnownStateValue(value) => {
                    self.borrowed_value_parts_using(value, &mut pending, InputStorage::Known)?
                }
                Task::KnownNode(node) => self.require_origin_node(node)?,
                Task::ConstructedType(value) => {
                    self.type_with_storage(value, &mut pending, false, TypeStorage::Constructed)?
                }
                Task::KnownType(value) => {
                    self.type_with_storage(value, &mut pending, false, TypeStorage::Known)?
                }

                Task::StateFields(fields) => self.state_fields(fields, &mut pending)?,
                Task::Contracts(contracts) => self.contracts(contracts, &mut pending)?,
                Task::Value(value) => self.value(value, &mut pending)?,
                Task::CopyValue(value) => {
                    self.value_with_reference(value, &mut pending, true, true)?
                }
                Task::CopyReference(value) => self.reference_parts(value, &mut pending, true)?,
                Task::Reference(value) => self.reference_parts(value, &mut pending, false)?,
                Task::Type(value) => self.value_type(value, &mut pending)?,
                Task::Node(node) => self.node(node)?,
                Task::BorrowedValue(value) => self.borrowed_value_parts(value, &mut pending)?,
                Task::BorrowedType(value) => self.borrowed_type_parts(value, &mut pending)?,
                Task::BorrowedNode(node) => self.node_with_reference(node, false)?,
                Task::ConstructedValue(value) => self.constructed_value(value, &mut pending)?,
                Task::Unit(unit) => self.unit_parts(unit, &mut pending, true, false)?,
                Task::UnitInput(unit) => self.unit_parts(unit, &mut pending, false, false)?,
                Task::CopyUnit(unit) => self.unit_parts(unit, &mut pending, true, true)?,
                Task::Variant(variant) => self.variant_parts(variant, &mut pending, true, false)?,
                Task::VariantInput(variant) => {
                    self.variant_parts(variant, &mut pending, false, false)?
                }
                Task::CopyVariant(variant) => {
                    self.variant_parts(variant, &mut pending, true, true)?
                }
                Task::Effective(identity) => self.effective_parts(identity, false)?,
                Task::ConstructedOriginEffective(identity) => self.effective_parts_using(
                    identity,
                    false,
                    EffectiveStorage::ConstructedOrigin,
                )?,
                Task::CopyEffective(identity) => self.effective_parts(identity, true)?,
                Task::CopyNode(node) => {
                    work(self.owner, 1)?;
                    self.node(node)?;
                }
                Task::CopyInteger(integer) => {
                    // Native small magnitudes use at most four u32 limbs;
                    // large copies use the public exact owned limb length.
                    let limbs = integer.copy_footprint().limbs;
                    let copied = if limbs == 0 { 4 } else { limbs };
                    work(self.owner, u64::try_from(copied).map_err(|_| overflow())?)?;
                    integer_bytes(self.owner, integer)?;
                }
                Task::Integer(integer) => {
                    if self.mark.is_none() {
                        integer_bytes(self.owner, integer)?;
                    }
                }
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn value<'value>(
        &mut self,
        value: &'value Value,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        self.value_with_reference(value, pending, true, false)
    }

    #[implements("FR-226-AC-13")]
    fn state_fields<'value>(
        &mut self,
        fields: &'value Arc<Vec<fsl_semantics::model::state::StateField>>,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        if self.remember(StorageId::StateFields(Arc::as_ptr(fields) as usize), || {
            Seen::StateFields(Arc::clone(fields))
        })? {
            self.payload(PAYLOAD)?;
            self.payload_sequence::<fsl_semantics::model::state::StateField>(fields.len())?;
            for field in fields.iter() {
                work(self.owner, 1)?;
                self.payload_text(&field.key.package)?;
                self.payload_text(&field.key.node)?;
                self.payload_text(&field.name)?;
                // The same original type walker owns inline descriptor data,
                // child references and shared-once payloads. No type clone.
                push(self.owner, pending, Task::Type(&field.value_type))?;
            }
        }
        Ok(())
    }

    /// Shared original contract-set owner, reached by input registration and
    /// by transactional marking through the SAME task/node walker.
    #[implements("FR-226-AC-13")]
    fn contracts<'value>(
        &mut self,
        contracts: &'value Arc<BTreeSet<NodeKey>>,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        if self.remember(
            StorageId::Contracts(Arc::as_ptr(contracts) as usize),
            || Seen::Contracts(Arc::clone(contracts)),
        )? {
            self.payload(PAYLOAD)?;
            for _ in 0..contracts.len() {
                work(self.owner, 1)?;
                self.payload(PAYLOAD)?;
            }
            work(self.owner, 1)?;
            let mut nodes = contracts.iter();
            loop {
                work(self.owner, 1)?;
                let Some(node) = nodes.next() else { break };
                push(self.owner, pending, Task::Node(node))?;
            }
        }
        Ok(())
    }

    /// The original native Reference branch, shared with direct borrowed
    /// reference admission. The same worklist owns key/type traversal.
    #[implements("FR-226-AC-13")]
    fn reference_parts<'value>(
        &mut self,
        value: &'value ObjectReference,
        pending: &mut Vec<Task<'value>>,
        copying: bool,
    ) -> Result<(), ProjectionStop> {
        if copying {
            work(self.owner, 1)?;
        }
        self.input_text(value.object().as_str(), copying)?;
        push(
            self.owner,
            pending,
            if copying {
                Task::CopyNode(value.universe().root_type())
            } else {
                Task::Node(value.universe().root_type())
            },
        )?;
        push(
            self.owner,
            pending,
            if copying {
                Task::CopyEffective(value.object_type())
            } else {
                Task::Effective(value.object_type())
            },
        )?;
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn value_with_reference<'value>(
        &mut self,
        value: &'value Value,
        pending: &mut Vec<Task<'value>>,
        copy_reference: bool,
        copying: bool,
    ) -> Result<(), ProjectionStop> {
        if copying {
            work(self.owner, 1)?;
        }
        match value {
            Value::Integer(value) => push(
                self.owner,
                pending,
                if copying {
                    Task::CopyInteger(value)
                } else {
                    Task::Integer(value)
                },
            )?,
            Value::Rational(value) => rational(self.owner, pending, value, copying)?,
            Value::Decimal(value) => {
                if copying {
                    work(self.owner, 1)?;
                }
                push(
                    self.owner,
                    pending,
                    if copying {
                        Task::CopyInteger(value.representation().coefficient())
                    } else {
                        Task::Integer(value.representation().coefficient())
                    },
                )?;
                push(
                    self.owner,
                    pending,
                    if copying {
                        Task::CopyInteger(value.normalized().coefficient())
                    } else {
                        Task::Integer(value.normalized().coefficient())
                    },
                )?;
            }
            Value::Quantity(value) => quantity(self.owner, pending, value, copying)?,
            Value::Text(value) => {
                if copying {
                    work(self.owner, 2)?;
                }
                self.input_text(value.payload().as_str(), copying)?;
                if let Some(retained) = value.retained_storage() {
                    self.input_text(retained, copying)?;
                }
                match value.payload().provenance() {
                    TextProvenance::SourceLiteral(spelling) => {
                        self.input_text(spelling, copying)?
                    }
                    TextProvenance::Runtime => {}
                }
            }
            Value::String(value) => self.input_text(value, copying)?,
            Value::Bytes(value) => {
                if copying {
                    work(
                        self.owner,
                        u64::try_from(value.len()).map_err(|_| overflow())?,
                    )?;
                }
                self.payload_sequence::<u8>(value.len())?;
            }
            Value::JsonObject(value) => self.input_text(value.canonical_text(), copying)?,
            Value::ClockReference(value) => {
                self.input_text(value.text(), copying)?;
                push(
                    self.owner,
                    pending,
                    if copying {
                        Task::CopyNode(value.universe().root_type())
                    } else {
                        Task::Node(value.universe().root_type())
                    },
                )?;
            }
            Value::Enum(value) => push(
                self.owner,
                pending,
                if copying {
                    Task::CopyVariant(value.variant())
                } else {
                    Task::Variant(value.variant())
                },
            )?,
            Value::Population(value) => push(
                self.owner,
                pending,
                if copying {
                    Task::CopyNode(value.node())
                } else {
                    Task::Node(value.node())
                },
            )?,
            Value::Reference(value) => self.reference_parts(value, pending, copying)?,
            Value::Option(value) => {
                if copy_reference {
                    self.payload(REFERENCE)?;
                }
                if self.remember(StorageId::Option(ValueArc::as_ptr(value) as usize), || {
                    Seen::Option(ValueArc::clone(value))
                })? {
                    self.payload(PAYLOAD)?;
                    push(self.owner, pending, Task::Type(value.payload_type()))?;
                    if let Some(value) = value.payload() {
                        push(self.owner, pending, Task::Value(value))?;
                    }
                }
            }
            Value::Composite(value) => {
                if copy_reference {
                    self.payload(REFERENCE)?;
                }
                if self.remember(
                    StorageId::Composite(ValueArc::as_ptr(value) as usize),
                    || Seen::Composite(ValueArc::clone(value)),
                )? {
                    self.payload(PAYLOAD)?;
                    self.payload_sequence::<FieldValue>(value.slots().len())?;
                    push(self.owner, pending, Task::Node(value.declaration()))?;
                    for field in value.slots() {
                        work(self.owner, 1)?;
                        match field {
                            FieldValue::Present(value) => {
                                push(self.owner, pending, Task::Value(value))?
                            }
                            FieldValue::Absent | FieldValue::Null => {}
                        }
                    }
                }
            }
            Value::Union(value) => {
                if copy_reference {
                    self.payload(REFERENCE)?;
                }
                if self.remember(StorageId::Union(ValueArc::as_ptr(value) as usize), || {
                    Seen::Union(ValueArc::clone(value))
                })? {
                    self.payload(PAYLOAD)?;
                    self.payload_text(value.member().identifier())?;
                    self.payload_sequence::<Value>(value.payload().len())?;
                    push(self.owner, pending, Task::Node(value.declaration()))?;
                    push(self.owner, pending, Task::Variant(value.member().variant()))?;
                    for value in value.payload() {
                        push(self.owner, pending, Task::Value(value))?;
                    }
                }
            }
            Value::Collection(value) => {
                if copy_reference {
                    self.payload(REFERENCE)?;
                }
                if self.remember(
                    StorageId::Collection(ValueArc::as_ptr(value) as usize),
                    || Seen::Collection(ValueArc::clone(value)),
                )? {
                    self.payload(PAYLOAD)?;
                    self.payload_sequence::<Value>(value.elements().len())?;
                    push(
                        self.owner,
                        pending,
                        Task::Type(value.collection_type().element()),
                    )?;
                    for value in value.elements() {
                        push(self.owner, pending, Task::Value(value))?;
                    }
                }
            }
            Value::Map(value) => {
                if copy_reference {
                    self.payload(REFERENCE)?;
                }
                if self.remember(StorageId::Map(ValueArc::as_ptr(value) as usize), || {
                    Seen::Map(ValueArc::clone(value))
                })? {
                    self.payload(PAYLOAD)?;
                    self.payload_sequence::<(Value, Value)>(value.entries().len())?;
                    push(self.owner, pending, Task::Type(value.map_type().key()))?;
                    push(self.owner, pending, Task::Type(value.map_type().values()))?;
                    for (key, value) in value.entries() {
                        push(self.owner, pending, Task::Value(key))?;
                        push(self.owner, pending, Task::Value(value))?;
                    }
                }
            }
            Value::UnavailableSequenceOccurrence
            | Value::Boolean(_)
            | Value::Float(_)
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
        Ok(())
    }

    fn borrowed_value_parts<'value>(
        &mut self,
        value: &'value Value,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        self.borrowed_value_parts_using(value, pending, InputStorage::Retain)
    }

    fn borrowed_value_parts_using<'value>(
        &mut self,
        value: &'value Value,
        pending: &mut Vec<Task<'value>>,
        storage: InputStorage,
    ) -> Result<(), ProjectionStop> {
        match value {
            Value::Option(_)
            | Value::Composite(_)
            | Value::Union(_)
            | Value::Collection(_)
            | Value::Map(_) => {
                // Its complete existing payload, including owned scalar
                // children, is newly retained. The actual outer clone comes
                // after this hook and is paid by the original chooser.
                match storage {
                    InputStorage::Retain => {
                        self.value_with_reference(value, pending, false, false)?
                    }
                    InputStorage::Known => {
                        let id = match value {
                            Value::Option(value) => {
                                StorageId::Option(ValueArc::as_ptr(value) as usize)
                            }
                            Value::Composite(value) => {
                                StorageId::Composite(ValueArc::as_ptr(value) as usize)
                            }
                            Value::Union(value) => {
                                StorageId::Union(ValueArc::as_ptr(value) as usize)
                            }
                            Value::Collection(value) => {
                                StorageId::Collection(ValueArc::as_ptr(value) as usize)
                            }
                            Value::Map(value) => StorageId::Map(ValueArc::as_ptr(value) as usize),
                            _ => unreachable!(
                                "the original shared input classifier selected a payload"
                            ),
                        };
                        self.require_state_id(id)?;
                    }
                }
            }
            Value::Quantity(value) => self.borrowed_unit_using(value.unit(), pending, storage)?,
            Value::ClockReference(value) => push(
                self.owner,
                pending,
                storage.node(value.universe().root_type()),
            )?,
            Value::Enum(value) => push(self.owner, pending, storage.node(value.variant().owner()))?,
            Value::Population(value) => push(self.owner, pending, storage.node(value.node()))?,
            Value::Reference(value) => push(
                self.owner,
                pending,
                storage.node(value.universe().root_type()),
            )?,
            Value::UnavailableSequenceOccurrence
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Boolean(_)
            | Value::Float(_)
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
        Ok(())
    }

    // The native copy owns its outgoing shallow handles and physical block
    // reservations. This original type walk separately admits the logical
    // owned descriptor fields; shared metadata remains payload-once. In
    // particular an inline Integer copy footprint is not its logical limbs.
    fn borrowed_type_parts<'value>(
        &mut self,
        value: &'value ValueType,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        self.type_with_reference(value, pending, false)
    }

    fn unit_parts<'value>(
        &mut self,
        unit: &'value UnitId,
        pending: &mut Vec<Task<'value>>,
        copy_reference: bool,
        copying: bool,
    ) -> Result<(), ProjectionStop> {
        if copying {
            work(self.owner, 1)?;
        }
        match unit {
            UnitId::Declared(node) => push(
                self.owner,
                pending,
                if copying {
                    Task::CopyNode(node)
                } else if copy_reference {
                    Task::Node(node)
                } else {
                    Task::BorrowedNode(node)
                },
            )?,
            UnitId::Compound(terms) => {
                self.payload_sequence::<(NodeKey, Integer)>(terms.len())?;
                for (node, exponent) in terms.iter() {
                    if copying {
                        work(self.owner, 1)?;
                    }
                    push(
                        self.owner,
                        pending,
                        if copying {
                            Task::CopyNode(node)
                        } else if copy_reference {
                            Task::Node(node)
                        } else {
                            Task::BorrowedNode(node)
                        },
                    )?;
                    push(
                        self.owner,
                        pending,
                        if copying {
                            Task::CopyInteger(exponent)
                        } else {
                            Task::Integer(exponent)
                        },
                    )?;
                }
            }
        }
        Ok(())
    }

    fn variant_parts<'value>(
        &mut self,
        variant: &'value VariantId,
        pending: &mut Vec<Task<'value>>,
        copy_reference: bool,
        copying: bool,
    ) -> Result<(), ProjectionStop> {
        if copying {
            work(self.owner, 1)?;
        }
        self.input_text(variant.case(), copying)?;
        push(
            self.owner,
            pending,
            if copying {
                Task::CopyNode(variant.owner())
            } else if copy_reference {
                Task::Node(variant.owner())
            } else {
                Task::BorrowedNode(variant.owner())
            },
        )
    }

    fn borrowed_unit<'value>(
        &mut self,
        value: &'value UnitId,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        self.borrowed_unit_using(value, pending, InputStorage::Retain)
    }

    fn borrowed_unit_using<'value>(
        &mut self,
        value: &'value UnitId,
        pending: &mut Vec<Task<'value>>,
        storage: InputStorage,
    ) -> Result<(), ProjectionStop> {
        match value {
            UnitId::Declared(node) => push(self.owner, pending, storage.node(node))?,
            UnitId::Compound(terms) => {
                for (node, _) in terms.iter() {
                    work(self.owner, 1)?;
                    push(self.owner, pending, storage.node(node))?;
                }
            }
        }
        Ok(())
    }

    fn constructed_value<'value>(
        &mut self,
        value: &'value Value,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        // This is a controlled production handoff, not recognition by value
        // kind alone: copied seed Arcs were registered by borrowed_value
        // BEFORE their real copy, including source Listed Option::none.
        // Unknown shared Value backings here therefore came from this nth's
        // actual native container factories. Borrowed type/key data is never
        // adopted here; its before-copy hooks already registered that data.
        match value {
            Value::Option(value) => {
                if self.remember(StorageId::Option(ValueArc::as_ptr(value) as usize), || {
                    Seen::Option(ValueArc::clone(value))
                })? {
                    if let Some(value) = value.payload() {
                        push(self.owner, pending, Task::ConstructedValue(value))?;
                    }
                }
            }
            Value::Composite(value) => {
                if self.remember(
                    StorageId::Composite(ValueArc::as_ptr(value) as usize),
                    || Seen::Composite(ValueArc::clone(value)),
                )? {
                    for field in value.slots() {
                        work(self.owner, 1)?;
                        match field {
                            FieldValue::Present(value) => {
                                push(self.owner, pending, Task::ConstructedValue(value))?
                            }
                            FieldValue::Absent | FieldValue::Null => {}
                        }
                    }
                }
            }
            Value::Union(value) => {
                if self.remember(StorageId::Union(ValueArc::as_ptr(value) as usize), || {
                    Seen::Union(ValueArc::clone(value))
                })? {
                    for value in value.payload() {
                        push(self.owner, pending, Task::ConstructedValue(value))?;
                    }
                }
            }
            Value::Collection(value) => {
                if self.remember(
                    StorageId::Collection(ValueArc::as_ptr(value) as usize),
                    || Seen::Collection(ValueArc::clone(value)),
                )? {
                    for value in value.elements() {
                        push(self.owner, pending, Task::ConstructedValue(value))?;
                    }
                }
            }
            Value::Map(value) => {
                if self.remember(StorageId::Map(ValueArc::as_ptr(value) as usize), || {
                    Seen::Map(ValueArc::clone(value))
                })? {
                    for (key, value) in value.entries() {
                        push(self.owner, pending, Task::ConstructedValue(key))?;
                        push(self.owner, pending, Task::ConstructedValue(value))?;
                    }
                }
            }
            Value::UnavailableSequenceOccurrence
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::ClockReference(_)
            | Value::Enum(_)
            | Value::Population(_)
            | Value::Reference(_)
            | Value::Boolean(_)
            | Value::Float(_)
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn value_type<'value>(
        &mut self,
        value: &'value ValueType,
        pending: &mut Vec<Task<'value>>,
    ) -> Result<(), ProjectionStop> {
        self.type_with_reference(value, pending, true)
    }

    fn type_with_reference<'value>(
        &mut self,
        value: &'value ValueType,
        pending: &mut Vec<Task<'value>>,
        copy_reference: bool,
    ) -> Result<(), ProjectionStop> {
        self.type_with_storage(value, pending, copy_reference, TypeStorage::Retain)
    }

    /// Same original descriptor walker; only the immediate native descriptor
    /// factory may skip already-initialized owned fields on its returned root.
    /// Descendants must already be actual retained inputs, never adopted here.
    fn type_with_storage<'value>(
        &mut self,
        value: &'value ValueType,
        pending: &mut Vec<Task<'value>>,
        copy_reference: bool,
        storage: TypeStorage,
    ) -> Result<(), ProjectionStop> {
        match value {
            ValueType::Int(value) if storage == TypeStorage::Retain => {
                interval(self.owner, pending, value)?
            }
            ValueType::Rational(value) if storage == TypeStorage::Retain => {
                rational_domain(self.owner, pending, value)?
            }
            ValueType::Decimal(value) if storage == TypeStorage::Retain => {
                decimal_type(self.owner, pending, value)?
            }
            ValueType::Quantity(value) if storage == TypeStorage::Retain => push(
                self.owner,
                pending,
                if copy_reference {
                    Task::Unit(value)
                } else {
                    Task::UnitInput(value)
                },
            )?,
            ValueType::Quantity(value) => {
                self.borrowed_unit_using(value, pending, InputStorage::Known)?
            }
            ValueType::CarriedQuantity(value) => {
                if self.type_root(
                    StorageId::CarriedQuantityType(Arc::as_ptr(value) as usize),
                    || Seen::CarriedQuantityType(Arc::clone(value)),
                    copy_reference,
                    storage,
                )? {
                    if storage != TypeStorage::Retain {
                        self.borrowed_unit_using(value.unit(), pending, InputStorage::Known)?;
                        return Ok(());
                    }
                    push(self.owner, pending, Task::Unit(value.unit()))?;
                    match value.carrier() {
                        QuantityCarrier::Decimal(value) => {
                            decimal_type(self.owner, pending, value)?
                        }
                        QuantityCarrier::Integer {
                            domain,
                            rounding: _,
                        } => interval(self.owner, pending, domain)?,
                        QuantityCarrier::Rational(value) => {
                            rational_domain(self.owner, pending, value)?
                        }
                    }
                }
            }
            ValueType::Enum(value) => {
                for variant in value.variants() {
                    if storage != TypeStorage::Retain {
                        push(self.owner, pending, Task::KnownNode(variant.owner()))?;
                        continue;
                    }
                    self.payload_sequence::<VariantId>(1)?;
                    push(
                        self.owner,
                        pending,
                        if copy_reference {
                            Task::Variant(variant)
                        } else {
                            Task::VariantInput(variant)
                        },
                    )?;
                }
            }
            ValueType::Option(value) => {
                if self.type_root(
                    StorageId::Type(Arc::as_ptr(value) as usize),
                    || Seen::Type(Arc::clone(value)),
                    copy_reference,
                    storage,
                )? {
                    push(self.owner, pending, storage.child(value))?;
                }
            }
            ValueType::Composite(value) => push(
                self.owner,
                pending,
                if storage != TypeStorage::Retain {
                    Task::KnownNode(value)
                } else if copy_reference {
                    Task::Node(value)
                } else {
                    Task::BorrowedNode(value)
                },
            )?,
            ValueType::Collection(value) => {
                if self.type_root(
                    StorageId::CollectionType(Arc::as_ptr(value) as usize),
                    || Seen::CollectionType(Arc::clone(value)),
                    copy_reference,
                    storage,
                )? {
                    push(self.owner, pending, storage.child(value.element()))?;
                }
            }
            ValueType::Map(value) => {
                if self.type_root(
                    StorageId::MapType(Arc::as_ptr(value) as usize),
                    || Seen::MapType(Arc::clone(value)),
                    copy_reference,
                    storage,
                )? {
                    push(self.owner, pending, storage.child(value.key()))?;
                    push(self.owner, pending, storage.child(value.values()))?;
                }
            }
            ValueType::BoundedQuantity(value) => {
                if self.type_root(
                    StorageId::BoundedQuantityType(Arc::as_ptr(value) as usize),
                    || Seen::BoundedQuantityType(Arc::clone(value)),
                    copy_reference,
                    storage,
                )? {
                    if storage != TypeStorage::Retain {
                        self.borrowed_unit_using(value.unit(), pending, InputStorage::Known)?;
                        for bound in [value.min(), value.max()].into_iter().flatten() {
                            self.borrowed_unit_using(bound.unit(), pending, InputStorage::Known)?;
                        }
                        return Ok(());
                    }
                    push(self.owner, pending, Task::Unit(value.unit()))?;
                    for bound in [value.min(), value.max()].into_iter().flatten() {
                        quantity(self.owner, pending, bound, false)?;
                    }
                }
            }
            ValueType::Reference(value) if storage == TypeStorage::Retain => {
                push(self.owner, pending, Task::Effective(value))?
            }
            ValueType::Reference(_)
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Boolean
            | ValueType::Integer
            | ValueType::Float(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::ClockReference
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Population(_) => {}
        }
        Ok(())
    }

    fn type_root(
        &mut self,
        id: StorageId,
        pin: impl FnOnce() -> Seen,
        copy_reference: bool,
        storage: TypeStorage,
    ) -> Result<bool, ProjectionStop> {
        if storage == TypeStorage::Known {
            return if self.contains(id)? {
                Ok(false)
            } else {
                Err(ProjectionStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "diagnostic-type-construction",
                        "original-descriptor-input-was-registered",
                    ),
                ))
            };
        }
        if storage == TypeStorage::Retain && copy_reference {
            self.payload(REFERENCE)?;
        }
        let fresh = self.remember(id, pin)?;
        if fresh && storage == TypeStorage::Retain {
            self.payload(PAYLOAD)?;
        }
        Ok(fresh)
    }

    #[implements("FR-226-AC-13")]
    fn node(&mut self, node: &NodeKey) -> Result<(), ProjectionStop> {
        self.node_with_reference(node, true)
    }

    fn node_with_reference(
        &mut self,
        node: &NodeKey,
        copy_reference: bool,
    ) -> Result<(), ProjectionStop> {
        self.node_using(node, copy_reference, NodeStorage::Measure)
    }

    fn node_with_storage(
        &mut self,
        node: &NodeKey,
        storage: NodeStorage,
    ) -> Result<(), ProjectionStop> {
        self.node_using(node, storage == NodeStorage::Measure, storage)
    }

    fn node_using(
        &mut self,
        node: &NodeKey,
        copy_reference: bool,
        storage: NodeStorage,
    ) -> Result<(), ProjectionStop> {
        if copy_reference {
            self.payload(REFERENCE)?;
        }
        let address = node.package().as_ptr() as usize;
        // Pinned Exact13159a2: NodeKey::try_new_with rejects an empty package
        // and moves its owned String into NodeData (node.rs1013..1088).
        // NodeKey::clone only clones its inner strong Arc (node.rs247..254).
        // A nonempty owned String's live allocation address is unique, and
        // this root's strong handle pins every descendant NodeData before
        // project_node_key can record any descendant package address.
        let fresh = self.remember(StorageId::Node(address), || Seen::NodeRoot(node.clone()))?;
        if !fresh && self.mark.is_none() {
            return Ok(());
        }
        let marking = self.mark.is_some();
        let mut sink = NodeSink {
            retention: self,
            levels: Vec::new(),
            root: true,
            retained: false,
            storage,
        };
        project_node_key(node, &mut sink)?;
        let has_retained = sink.retained;
        if marking {
            self.mark_node_anchor(node, has_retained)?;
        }
        Ok(())
    }
}

struct NodeLevel {
    active: bool,
    package: bool,
}

struct NodeSink<'visit, 'owner> {
    retention: &'visit mut LogicalValueRetention<'owner>,
    levels: Vec<NodeLevel>,
    root: bool,
    retained: bool,
    storage: NodeStorage,
}

impl NodeIdentitySink for NodeSink<'_, '_> {
    type Error = ProjectionStop;

    #[implements("FR-226-AC-13")]
    fn visit(&mut self) -> Result<(), Self::Error> {
        work(self.retention.owner, 1)
    }

    #[implements("FR-226-AC-13")]
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        let active = self.levels.last().is_none_or(|level| level.active);
        if active && !self.levels.is_empty() && self.storage == NodeStorage::Measure {
            self.retention.payload_sequence::<PathSegment>(1)?;
            self.retention.payload(REFERENCE)?;
        }
        push(
            self.retention.owner,
            &mut self.levels,
            NodeLevel {
                active,
                package: false,
            },
        )
    }

    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        if let Some(level) = self.levels.last_mut() {
            level.package = name == "package";
        }
        Ok(())
    }

    fn ordinal(&mut self, _: u64) -> Result<(), Self::Error> {
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn text(&mut self, value: &str) -> Result<(), Self::Error> {
        let Some(level) = self.levels.last() else {
            return Err(overflow());
        };
        if !level.active {
            return Ok(());
        }
        if level.package {
            if self.retention.mark.is_some() {
                self.retained |= self
                    .retention
                    .contains(StorageId::Node(value.as_ptr() as usize))?;
            }
            let fresh = if self.root {
                self.root = false;
                true
            } else {
                let address = value.as_ptr() as usize;
                self.retention
                    .remember(StorageId::Node(address), || Seen::NodeChild(address))?
            };
            if let Some(level) = self.levels.last_mut() {
                level.active = fresh;
                level.package = false;
            }
            if fresh && self.storage == NodeStorage::Measure {
                self.retention.payload(PAYLOAD)?;
                self.retention.payload_text(value)?;
            }
        } else if self.storage == NodeStorage::Measure {
            self.retention.payload_sequence::<PathSegment>(1)?;
            self.retention.payload_text(value)?;
        }
        Ok(())
    }

    fn begin_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }

    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.levels.pop();
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn push_path<'path>(
        &mut self,
        stack: &mut Vec<NodePathIter<'path>>,
        path: NodePathIter<'path>,
    ) -> Result<(), Self::Error> {
        push(self.retention.owner, stack, path)
    }
}

#[implements("FR-226-AC-13")]
fn retain(owner: &DiagnosticBudget, bytes: u64) -> Result<(), ProjectionStop> {
    owner.retain(bytes).map_err(ProjectionStop::Owned)
}

#[implements("FR-226-AC-13")]
fn work(owner: &DiagnosticBudget, units: u64) -> Result<(), ProjectionStop> {
    owner
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
        .map_err(ProjectionStop::Owned)
}

#[implements("FR-226-AC-13")]
fn text(owner: &DiagnosticBudget, value: &str) -> Result<(), ProjectionStop> {
    sequence::<u8>(owner, value.len())
}

#[implements("FR-226-AC-13")]
fn sequence<T>(owner: &DiagnosticBudget, len: usize) -> Result<(), ProjectionStop> {
    let bytes = len.checked_mul(size_of::<T>()).ok_or_else(overflow)?;
    retain(owner, u64::try_from(bytes).map_err(|_| overflow())?)
}

// Charge the planned logical sequence slot before asking the allocator. The
// charge is independent of any spare capacity the allocator actually supplied;
// each pushed inspection slot stays charged after it is popped. A failed native
// reservation stays distinct from the owner's denied logical-storage charge.
#[implements("FR-226-AC-13")]
fn reserve_slot<T>(owner: &DiagnosticBudget, values: &mut Vec<T>) -> Result<(), ProjectionStop> {
    work(owner, 1)?;
    let requested = values
        .len()
        .checked_add(1)
        .and_then(|len| len.checked_mul(size_of::<T>()))
        .ok_or_else(overflow)?;
    sequence::<T>(owner, 1)?;
    values.try_reserve_exact(1).map_err(|_| {
        ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested,
        }))
    })
}

#[implements("FR-226-AC-13")]
fn push<T>(owner: &DiagnosticBudget, values: &mut Vec<T>, value: T) -> Result<(), ProjectionStop> {
    retain(owner, REFERENCE)?;
    reserve_slot(owner, values)?;
    values.push(value);
    Ok(())
}

#[implements("FR-226-AC-13")]
fn integer_bytes(owner: &DiagnosticBudget, value: &Integer) -> Result<(), ProjectionStop> {
    let mut admission = super::admission::Admission::new(owner);
    let result = fsl_foundation::budget::admit_integer_logical_storage(
        value,
        &mut admission,
        &mut || ModelKeyError::Denied,
        &mut || ModelKeyError::SizeOverflow,
    );
    admission.finish(result)
}

#[implements("FR-226-AC-13")]
fn rational<'value>(
    owner: &DiagnosticBudget,
    pending: &mut Vec<Task<'value>>,
    value: &'value Rational,
    copying: bool,
) -> Result<(), ProjectionStop> {
    if copying {
        work(owner, 1)?;
    }
    push(
        owner,
        pending,
        if copying {
            Task::CopyInteger(value.numerator())
        } else {
            Task::Integer(value.numerator())
        },
    )?;
    push(
        owner,
        pending,
        if copying {
            Task::CopyInteger(value.denominator())
        } else {
            Task::Integer(value.denominator())
        },
    )
}

#[implements("FR-226-AC-13")]
fn quantity<'value>(
    owner: &DiagnosticBudget,
    pending: &mut Vec<Task<'value>>,
    value: &'value Quantity,
    copying: bool,
) -> Result<(), ProjectionStop> {
    if copying {
        work(owner, 1)?;
    }
    rational(owner, pending, value.magnitude(), copying)?;
    push(
        owner,
        pending,
        if copying {
            Task::CopyUnit(value.unit())
        } else {
            Task::Unit(value.unit())
        },
    )
}

#[implements("FR-226-AC-13")]
fn interval<'value>(
    owner: &DiagnosticBudget,
    pending: &mut Vec<Task<'value>>,
    value: &'value IntegerInterval,
) -> Result<(), ProjectionStop> {
    push(owner, pending, Task::Integer(value.lower()))?;
    push(owner, pending, Task::Integer(value.upper()))
}

#[implements("FR-226-AC-13")]
fn rational_domain<'value>(
    owner: &DiagnosticBudget,
    pending: &mut Vec<Task<'value>>,
    value: &'value RationalDomain,
) -> Result<(), ProjectionStop> {
    interval(owner, pending, value.numerator())?;
    interval(owner, pending, value.denominator())
}

#[implements("FR-226-AC-13")]
fn decimal_type<'value>(
    owner: &DiagnosticBudget,
    pending: &mut Vec<Task<'value>>,
    value: &'value DecimalType,
) -> Result<(), ProjectionStop> {
    push(owner, pending, Task::Integer(value.lower()))?;
    push(owner, pending, Task::Integer(value.upper()))
}

fn overflow() -> ProjectionStop {
    ProjectionStop::Native(ModelKeyError::SizeOverflow)
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        admit_text, Cancel, Decimal, Meter, Outcome, ScalarLimits, TextPayload, TextProfile,
        TextType,
    };
    use fsl_foundation::budget::BudgetStop;
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::*;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            projection_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units,
            result_units: 64,
        }
    }

    fn literal() -> Value {
        let payload = TextPayload::from_source_literal("a", r#""\u0061""#);
        let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("text bounds");
        let Outcome::Completed(value) = admit_text(&payload, &kind, &mut Meter::new(limits(64)))
        else {
            panic!("native fixture text admission");
        };
        Value::Text(value)
    }

    /// A low-level retention control over a genuinely admitted native Text.
    /// This is not source/package producer-history or independent H-cost evidence.
    #[trace("FR-226-AC-13")]
    #[test]
    fn original_source_literal_has_an_exact_logical_bound() {
        let value = literal();
        let Value::Text(original) = &value else {
            panic!("native Text")
        };
        // Retained fallback aliases the payload unless the native owner lends
        // an actual second owned buffer. The source spelling remains separate.
        let owned_retained = original.retained_storage().map_or(0, str::len);
        let exact = 256
            + 8
            + u64::try_from(size_of::<Task<'_>>()).expect("task size")
            + 1
            + u64::try_from(owned_retained).expect("owned bytes")
            + 8;
        for bound in [0, exact - 1, exact, exact + 1] {
            let request = Cancel::new();
            let _request_polls = request.count_charges();
            let owner = DiagnosticBudget::new(bound, limits(2), &request);
            let mut retention = LogicalValueRetention::new(&owner);
            match retention.retain(&value) {
                Ok(()) => {
                    assert!(bound >= exact);
                    assert_eq!(owner.usage().retained_bytes, exact);
                    assert_eq!(owner.usage().work_units, 2);
                }
                Err(ProjectionStop::Owned(BudgetStop::Limit(stop))) => {
                    assert!(bound < exact);
                    assert_eq!(
                        stop,
                        fsl_foundation::diagnostic::LimitExceeded::new(
                            Setting::AnalysisRetainedBytes,
                            bound,
                            if bound == 0 { 256 } else { u128::from(exact) },
                        )
                    );
                    assert!(owner.usage().retained_bytes <= bound);
                }
                Err(_) => panic!("original diagnostic owner must own the bound"),
            }
            assert_eq!(request.charges(), 0);
            let Value::Text(text) = &value else {
                panic!("original Text");
            };
            assert_eq!(text.payload().as_str(), "a");
            assert_eq!(text.retained(), "a");
            assert!(
                matches!(text.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
            );
        }
    }

    /// Copy work is additional to inspection and logical storage; native
    /// shared children keep their original ownership and are not deep-copied.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_copy_work_counts_owned_buffers_without_rebilling_logical_lengths() {
        use fsl_foundation::native_allocation::NoQuotaReservation;
        let native_reserved = |profile| {
            let mut allocation = NoQuotaReservation;
            let payload = TextPayload::from_str_reserved("e\u{301}", &mut allocation)
                .expect("actual typed native UTF8 input");
            let kind = TextType::new(0, 2, profile).expect("native bounds");
            let Outcome::Completed(text) = filament_exact::admit_text_reserved(
                payload,
                &kind,
                &mut Meter::new(limits(64)),
                &mut allocation,
            )
            .expect("native reserved buffers") else {
                panic!("actual native Text")
            };
            Value::Text(text)
        };
        let decimal = Value::Decimal(Decimal::new(Integer::from(1200_i64), 2));
        for value in [
            Value::String("é".into()),
            Value::Bytes(vec![0, 1, 2]),
            literal(),
            native_reserved(TextProfile::UnicodeScalars),
            native_reserved(TextProfile::Nfc),
            decimal,
            OptionValue::from_admitted(ValueType::String, Some(Value::String("child".repeat(16)))),
        ] {
            let request = Cancel::new();
            let retained = DiagnosticBudget::new(1_000_000, limits(4096), &request);
            LogicalValueRetention::new(&retained)
                .retain(&value)
                .expect("native retention");
            let copied = DiagnosticBudget::new(1_000_000, limits(4096), &request);
            LogicalValueRetention::new(&copied)
                .retain_copy(&value)
                .expect("native copy admission");
            assert_eq!(
                copied.usage().retained_bytes,
                retained.usage().retained_bytes
            );
            let extra = match &value {
                Value::String(text) => 1 + u64::try_from(text.len()).unwrap(),
                Value::Bytes(bytes) => 1 + u64::try_from(bytes.len()).unwrap(),
                Value::Text(text) => {
                    let spelling = match text.payload().provenance() {
                        TextProvenance::SourceLiteral(spelling) => spelling.len(),
                        TextProvenance::Runtime => 0,
                    };
                    3 + u64::try_from(
                        text.payload().as_str().len()
                            + text.retained_storage().map_or(0, str::len)
                            + spelling,
                    )
                    .unwrap()
                }
                // Original Value dispatch + Decimal copy + BOTH original
                // small coefficients' source-grounded four-limb bound.
                Value::Decimal(_) => 1 + 1 + 4 + 4,
                Value::Option(_) => 1,
                _ => panic!("closed fixture kinds"),
            };
            assert_eq!(
                copied.usage().work_units,
                retained.usage().work_units + extra
            );
            let actual = value.clone();
            match (&value, &actual) {
                (Value::String(left), Value::String(right)) => {
                    assert_eq!(left, right);
                    assert_ne!(left.as_ptr(), right.as_ptr());
                }
                (Value::Bytes(left), Value::Bytes(right)) => {
                    assert_eq!(left, right);
                    assert_ne!(left.as_ptr(), right.as_ptr());
                }
                (Value::Text(left), Value::Text(right)) => {
                    assert_eq!(left.payload().as_str(), right.payload().as_str());
                    assert_eq!(left.payload().provenance(), right.payload().provenance());
                    assert_eq!(left.retained_storage(), right.retained_storage());
                    assert_ne!(
                        left.payload().as_str().as_ptr(),
                        right.payload().as_str().as_ptr()
                    );
                }
                (Value::Decimal(left), Value::Decimal(right)) => {
                    assert_eq!(left.representation(), right.representation());
                    assert_eq!(left.normalized(), right.normalized());
                    assert_eq!(
                        left.representation().coefficient(),
                        &Integer::from(1200_i64)
                    );
                    assert_eq!(left.normalized().coefficient(), &Integer::from(12_i64));
                }
                (Value::Option(left), Value::Option(right)) => {
                    assert!(ValueArc::ptr_eq(left, right))
                }
                _ => panic!("native clone preserved its kind"),
            }
        }
    }

    /// The extra owned-byte copy work is funded before the actual native
    /// clone. No allocation failure is injected into an infallible Clone.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_copy_work_denial_keeps_original_prefix_and_input() {
        let value = Value::String("original".into());
        let request = Cancel::new();
        let probe = DiagnosticBudget::new(4096, limits(4096), &request);
        LogicalValueRetention::new(&probe)
            .retain_copy(&value)
            .unwrap();
        let required = probe.usage();
        for bound in [
            0,
            required.work_units - 1,
            required.work_units,
            required.work_units + 1,
        ] {
            let owner = DiagnosticBudget::new(4096, limits(bound), &request);
            let mut retention = LogicalValueRetention::new(&owner);
            match retention.retain_copy(&value) {
                Ok(()) => {
                    assert!(bound >= required.work_units);
                    assert_eq!(owner.usage(), required);
                    let Value::String(copied) = value.clone() else {
                        panic!("native String clone")
                    };
                    assert_eq!(copied, "original");
                }
                Err(ProjectionStop::Owned(BudgetStop::Accounting(original))) => {
                    assert!(bound < required.work_units);
                    assert_eq!(original.limit_kind, filament_exact::LimitKind::WorkUnits);
                    assert_eq!(original.limit, bound);
                    assert!(owner.usage().work_units <= bound);
                    assert!(retention.seen.is_empty());
                }
                Err(other) => panic!("original work stop: {other:?}"),
            }
        }
        let owner = DiagnosticBudget::new(4096, limits(4096), &request);
        owner.cancel(filament_exact::CancelCause::Requested);
        let mut retention = LogicalValueRetention::new(&owner);
        assert!(matches!(
            retention.retain_copy(&value),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                filament_exact::CancelCause::Requested
            )))
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        assert!(retention.seen.is_empty());
        assert!(matches!(&value, Value::String(original) if original == "original"));
    }

    /// Shared storage is distinguished from a mathematically equal new datum.
    #[trace("FR-226-AC-13")]
    #[test]
    fn shared_nested_payload_is_pinned_once_across_promotions() {
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(8192, limits(128), &request);
        let mut retention = LogicalValueRetention::new(&owner);
        let value = OptionValue::none(ValueType::Boolean);
        let Value::Option(payload) = &value else {
            panic!("native option");
        };
        assert_eq!(ValueArc::count(payload), 1);
        assert!(retention.retain(&value).is_ok());
        assert_eq!(
            ValueArc::count(payload),
            2,
            "the admitted ledger pins original storage"
        );
        let first = owner.usage().retained_bytes;
        assert!(retention.retain(&value).is_ok());
        let shared = owner.usage().retained_bytes - first;
        assert_eq!(
            shared,
            256 + 8 + u64::try_from(size_of::<Task<'_>>()).expect("task size") + 8
        );
        assert_eq!(ValueArc::count(payload), 2, "no second payload pin");
        let fresh = OptionValue::none(ValueType::Boolean);
        let before = owner.usage().retained_bytes;
        assert!(retention.retain(&fresh).is_ok());
        assert_eq!(
            owner.usage().retained_bytes - before,
            first,
            "equal native data in distinct storage owes its own payload"
        );
    }

    /// A node first reached through its parent is already funded when it is
    /// later retained as a root; dropping the original parent does not remove
    /// the ledger's strong parent pin or its descendant-storage authority.
    #[trace("FR-226-AC-13")]
    #[test]
    fn nested_node_storage_remains_pinned_across_root_promotions() {
        let child = NodeKey::new("p", vec![PathSegment::Text("leaf".into())], 0)
            .expect("native child identity");
        let parent = NodeKey::new("p", vec![PathSegment::Node(child.clone())], 0)
            .expect("native parent identity");
        let parent_value = Value::Population(filament_exact::PopulationId::new(parent));
        let child_value = Value::Population(filament_exact::PopulationId::new(child));
        let owner = DiagnosticBudget::new(16384, limits(256), &Cancel::new());
        let mut retention = LogicalValueRetention::new(&owner);
        assert!(retention.retain(&parent_value).is_ok());
        assert_eq!(retention.seen.len(), 2);
        assert!(matches!(&retention.seen[0], Seen::NodeRoot(_)));
        assert!(matches!(&retention.seen[1], Seen::NodeChild(_)));
        drop(parent_value);
        assert!(retention.retain(&child_value).is_ok());
        assert_eq!(
            retention.seen.len(),
            2,
            "the child already owns a pinned ledger entry"
        );
        let equal_distinct = Value::Population(filament_exact::PopulationId::new(
            NodeKey::new("p", vec![PathSegment::Text("leaf".into())], 0)
                .expect("equal but separately owned node"),
        ));
        assert!(retention.retain(&equal_distinct).is_ok());
        assert_eq!(
            retention.seen.len(),
            3,
            "semantic equality cannot stand in for storage sharing"
        );
    }

    /// An interrupted inspection cannot leave an unfinished payload marked as
    /// funded or keep its newly created strong pin after failed promotion.
    #[trace("FR-226-AC-13")]
    #[test]
    fn failed_promotion_discards_new_pins_without_refunding_the_owner() {
        let value = OptionValue::none(ValueType::Boolean);
        let Value::Option(payload) = &value else {
            panic!("native option");
        };
        let owner = DiagnosticBudget::new(512, limits(32), &Cancel::new());
        let mut retention = LogicalValueRetention::new(&owner);
        assert!(matches!(
            retention.retain(&value),
            Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
        ));
        assert!(retention.seen.is_empty());
        assert_eq!(ValueArc::count(payload), 1);
        let consumed = owner.usage();
        assert!(consumed.retained_bytes > 256);
        assert!(matches!(
            retention.retain(&value),
            Err(ProjectionStop::Owned(BudgetStop::Limit(_)))
        ));
        assert_eq!(
            owner.usage(),
            consumed,
            "the retry's denied root charge consumes nothing"
        );
        assert!(retention.seen.is_empty());
    }

    /// Logical lengths do not change when an input String has spare capacity;
    /// the borrowed inspector also preserves pre-normalized decimal provenance.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_storage_capacity_and_numeric_cache_do_not_change_logical_cost() {
        let mut spacious = String::with_capacity(4096);
        spacious.push_str("same");
        let compact = String::from("same");
        let mut usage = Vec::new();
        for value in [Value::String(spacious), Value::String(compact)] {
            let owner = DiagnosticBudget::new(4096, limits(32), &Cancel::new());
            assert!(LogicalValueRetention::new(&owner).retain(&value).is_ok());
            usage.push(owner.usage());
        }
        assert_eq!(usage[0], usage[1]);

        let decimal = Value::Decimal(Decimal::new(Integer::from(1200_i64), 2));
        let Value::Decimal(original) = &decimal else {
            panic!("native Decimal");
        };
        let owner = DiagnosticBudget::new(4096, limits(32), &Cancel::new());
        assert!(LogicalValueRetention::new(&owner).retain(&decimal).is_ok());
        let cold = owner.usage();
        // Warm the native implementation cache outside the diagnostic owner;
        // this does not change either original representation or logical limbs.
        let _ = original.representation().coefficient().as_big();
        let warmed = DiagnosticBudget::new(4096, limits(32), &Cancel::new());
        assert!(LogicalValueRetention::new(&warmed).retain(&decimal).is_ok());
        assert_eq!(cold, warmed.usage());
        assert_eq!(
            original.representation().coefficient(),
            &Integer::from(1200_i64)
        );
        assert_eq!(original.representation().scale(), 2);
        assert_eq!(original.normalized().coefficient(), &Integer::from(12_i64));
        assert_eq!(original.normalized().scale(), 0);
    }
    /// A child first retained through a dead ancestor needs an actual shallow
    /// child pin before that ancestor is released. Baseline is liveness only.
    #[trace("FR-226-AC-13")]
    #[test]
    fn storage_collection_pins_actual_child_and_keeps_unseen_baseline_unpaid() {
        let child = NodeKey::new("child", vec![PathSegment::Text("leaf".into())], 0)
            .expect("actual native child");
        let parent = NodeKey::new("parent", vec![PathSegment::Node(child.clone())], 0)
            .expect("actual native parent");
        let child_address = child.package().as_ptr() as usize;
        let parent_address = parent.package().as_ptr() as usize;
        let owner = DiagnosticBudget::new(1_000_000, limits(100_000), &Cancel::new());
        let mut retained = LogicalValueRetention::new(&owner);
        retained
            .retain(&Value::Population(filament_exact::PopulationId::new(
                parent,
            )))
            .expect("parent retains actual child graph");
        retained.begin_mark();
        retained.mark_node(&child).expect("actual child root");
        let plan = retained
            .finish_mark()
            .expect("all fallible marking before sweep");
        retained.sweep(plan);
        assert!(
            !retained
                .seen
                .iter()
                .any(|entry| entry.id() == Some(StorageId::Node(parent_address))),
            "dead parent payload entry is released"
        );
        assert!(retained.seen.iter().any(|entry| matches!(entry, Seen::NodeAnchor(key) if key.package().as_ptr() as usize == child_address)), "surviving descendant has its own paid original strong pin");
        let unseen = NodeKey::new("baseline", vec![PathSegment::Node(child.clone())], 0)
            .expect("actual fixed baseline ancestor");
        let unseen_address = unseen.package().as_ptr() as usize;
        retained.begin_mark();
        retained
            .mark_node(&unseen)
            .expect("explicit unseen baseline graph");
        let plan = retained.finish_mark().expect("baseline mark complete");
        retained.sweep(plan);
        assert!(
            !retained
                .contains(StorageId::Node(unseen_address))
                .expect("funded storage lookup"),
            "marking never registers previously unpaid baseline payload"
        );
        assert!(retained
            .contains(StorageId::Node(child_address))
            .expect("held descendant remains"));
        let before = owner.usage().retained_bytes;
        retained
            .retain_origin_node(&unseen)
            .expect("new diagnostic reference still owes baseline payload admission");
        assert!(
            owner.usage().retained_bytes
                >= before + 256 + u64::try_from("baseline".len()).expect("literal length")
        );
    }
    #[trace("FR-226-AC-13")]
    #[test]
    fn prepared_reference_mark_keeps_actual_native_universe_until_its_root_is_dead() {
        super::super::source_tests::with_fixture(|_, value, _| {
            let Value::Reference(reference) = value else {
                panic!("the fixture's original native reference")
            };
            let root = reference.universe().root_type();
            let id = StorageId::Node(root.package().as_ptr() as usize);
            let owner = DiagnosticBudget::new(10_000_000, limits(1_000_000), &Cancel::new());
            let mut retained = LogicalValueRetention::new(&owner);
            retained.retain_prepared_reference(&reference).unwrap();
            assert!(retained.contains(id).unwrap());
            retained.begin_mark();
            retained.mark_reference(&reference).unwrap();
            let plan = retained.finish_mark().unwrap();
            retained.sweep(plan);
            assert!(
                retained.contains(id).unwrap(),
                "actual reference baseline keeps its original native universe root"
            );
            let before = owner.usage().retained_bytes;
            retained.begin_mark();
            let plan = retained.finish_mark().unwrap();
            retained.sweep(plan);
            assert!(
                !retained.contains(id).unwrap(),
                "a dead prepared reference leaves no gratuitous universe pin"
            );
            assert!(
                owner.usage().retained_bytes >= before,
                "collection never refunds original input admission"
            );
        });
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn prepared_reference_mark_denial_keeps_original_pins_before_sweep() {
        super::super::source_tests::with_fixture(|_, value, _| {
            let Value::Reference(reference) = value else {
                panic!("the fixture's original native reference")
            };
            let owner = DiagnosticBudget::new(10_000_000, limits(1_000_000), &Cancel::new());
            let mut retained = LogicalValueRetention::new(&owner);
            retained.retain_prepared_reference(&reference).unwrap();
            let held = retained.seen.len();
            let before = owner.usage();
            owner.cancel(filament_exact::CancelCause::Requested);
            retained.begin_mark();
            assert!(matches!(
                retained.mark_reference(&reference),
                Err(ProjectionStop::Owned(
                    fsl_foundation::budget::BudgetStop::Cancelled(
                        filament_exact::CancelCause::Requested
                    )
                ))
            ));
            retained.abort_mark();
            assert_eq!(
                retained.seen.len(),
                held,
                "no original ledger pin was swept after denial"
            );
            assert_eq!(owner.usage(), before);
        });
    }

    /// A real native Arc/BTreeSet input over an original checked source key.
    /// This storage-owner control does not authenticate a selected clause or
    /// stand in for the actual Program/producer frontier acceptance tests.
    fn supplied_native_contracts() -> Arc<BTreeSet<NodeKey>> {
        let mut result = None;
        super::super::source_tests::with_fixture(|source, _, _| {
            let node = source
                .graph()
                .protocol_node_keys("Frames")
                .expect("original checked keys")
                .clause
                .as_ref()
                .expect("actual original clause");
            result = Some(Arc::new([node.clone()].into_iter().collect()));
        });
        result.expect("actual native contract-set-shaped input")
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_contract_root_sharing_uses_actual_arc_and_keeps_distinct_equal_storage() {
        let contracts = supplied_native_contracts();
        let alias = Arc::clone(&contracts);
        let separate = Arc::new(contracts.as_ref().clone());
        let owner = DiagnosticBudget::new(10_000_000, limits(1_000_000), &Cancel::new());
        let mut retained = LogicalValueRetention::new(&owner);
        let holds = Arc::strong_count(&contracts);
        retained.retain_contracts(&contracts).unwrap();
        let first = owner.usage();
        assert_eq!(Arc::strong_count(&contracts), holds + 1);
        retained.retain_contracts(&alias).unwrap();
        let repeated = owner.usage();
        assert_eq!(
            Arc::strong_count(&contracts),
            holds + 1,
            "same backing has one ledger pin"
        );
        assert_eq!(
            retained
                .seen
                .iter()
                .filter(|seen| matches!(seen, Seen::Contracts(_)))
                .count(),
            1
        );
        retained.retain_contracts(&separate).unwrap();
        let separate_usage = owner.usage();
        assert_eq!(Arc::strong_count(&separate), 2);
        assert_eq!(
            retained
                .seen
                .iter()
                .filter(|seen| matches!(seen, Seen::Contracts(_)))
                .count(),
            2
        );
        assert!(separate_usage.retained_bytes - repeated.retained_bytes >= PAYLOAD * 2, "new parent allocation and actual initialized set entry are paid independently of equal/shared child nodes");
        assert!(
            repeated.retained_bytes >= first.retained_bytes,
            "temporary inspection remains cumulative"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_contract_mark_preserves_only_live_original_parent_pin_without_refund() {
        let contracts = supplied_native_contracts();
        let owner = DiagnosticBudget::new(10_000_000, limits(1_000_000), &Cancel::new());
        let mut retained = LogicalValueRetention::new(&owner);
        retained.retain_contracts(&contracts).unwrap();
        assert_eq!(Arc::strong_count(&contracts), 2);
        retained.begin_mark();
        retained.mark_contracts(&contracts).unwrap();
        let plan = retained.finish_mark().unwrap();
        retained.sweep(plan);
        assert_eq!(
            Arc::strong_count(&contracts),
            2,
            "actual live parent backing remains pinned"
        );
        let before = owner.usage().retained_bytes;
        retained.begin_mark();
        let plan = retained.finish_mark().unwrap();
        retained.sweep(plan);
        assert_eq!(
            Arc::strong_count(&contracts),
            1,
            "dead original parent pin is released"
        );
        assert!(
            owner.usage().retained_bytes >= before,
            "GC never refunds an admitted payload"
        );
        let before = owner.usage().retained_bytes;
        retained.retain_contracts(&contracts).unwrap();
        assert!(
            owner.usage().retained_bytes > before + PAYLOAD,
            "later use cannot inherit free payload from a swept ledger entry"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_contract_registration_keeps_zero_exact_work_storage_and_cancel_prefixes() {
        let contracts = supplied_native_contracts();
        let measured = DiagnosticBudget::new(10_000_000, limits(1_000_000), &Cancel::new());
        {
            let mut retained = LogicalValueRetention::new(&measured);
            retained.retain_contracts(&contracts).unwrap();
        }
        let exact = measured.usage();
        assert!(exact.retained_bytes > 0 && exact.work_units > 0);
        assert_eq!(Arc::strong_count(&contracts), 1);
        for bytes in [
            0,
            exact.retained_bytes - 1,
            exact.retained_bytes,
            exact.retained_bytes + 1,
        ] {
            let owner = DiagnosticBudget::new(bytes, limits(exact.work_units + 1), &Cancel::new());
            let mut retained = LogicalValueRetention::new(&owner);
            let result = retained.retain_contracts(&contracts);
            assert_eq!(result.is_ok(), bytes >= exact.retained_bytes);
            if bytes < exact.retained_bytes {
                assert!(
                    matches!(result,Err(ProjectionStop::Owned(BudgetStop::Limit(original))) if original.setting()==Setting::AnalysisRetainedBytes && original.configured_bound()==bytes)
                );
                assert!(retained.seen.is_empty());
                assert_eq!(Arc::strong_count(&contracts), 1);
                assert!(owner.usage().retained_bytes <= bytes);
            }
        }
        for units in [
            0,
            exact.work_units - 1,
            exact.work_units,
            exact.work_units + 1,
        ] {
            let owner = DiagnosticBudget::new(exact.retained_bytes, limits(units), &Cancel::new());
            let mut retained = LogicalValueRetention::new(&owner);
            let result = retained.retain_contracts(&contracts);
            assert_eq!(result.is_ok(), units >= exact.work_units);
            if units < exact.work_units {
                assert!(matches!(
                    result,
                    Err(ProjectionStop::Owned(BudgetStop::Accounting(_)))
                ));
                assert!(retained.seen.is_empty());
                assert_eq!(Arc::strong_count(&contracts), 1);
                assert!(owner.usage().work_units <= units);
            }
        }
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(exact.retained_bytes, limits(exact.work_units), &request);
        owner.cancel(filament_exact::CancelCause::Requested);
        let mut retained = LogicalValueRetention::new(&owner);
        assert!(matches!(
            retained.retain_contracts(&contracts),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                filament_exact::CancelCause::Requested
            )))
        ));
        assert!(retained.seen.is_empty());
        assert_eq!(Arc::strong_count(&contracts), 1);
        assert_eq!(
            request.tripped(),
            None,
            "diagnostic cancellation cannot mutate verdict authority"
        );
    }
}
