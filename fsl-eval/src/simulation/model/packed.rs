// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 typed packed model-state representation.

pub(super) mod graph_component;
mod materialize;
mod row_projection;
pub(super) use row_projection::PreparedRowKey;

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap};
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    evaluate_integer_arithmetic, form_collection, from_admitted_map, Bounds, CollectionKind,
    CollectionType, EffectiveId, EnumMember, FieldValue, IeeeValue, IeeeWidth, Integer,
    IntegerArithmetic, MapType, ObjectReference, OptionValue, OriginalDeclarationKey, Outcome,
    PhysicalStop, Stop, StorageBox, StorageBudget, StorageLease, Value, ValueType,
};
use filament_semantic_value::declaration::CompositeShape as PackedCompositeShape;
use filament_semantic_value::relationship_extent::TypeEnvironmentOwner;
#[cfg(test)]
use fsl_eval_kernel::model_rows::ModelRowArena;
use fsl_eval_kernel::model_rows::{ModelRowError, RowTiles};
use fsl_eval_kernel::row_view::{
    FieldId, PayloadIssuer, RowBuffer, RowComponentId, RowRef, RowReference, RowReferenceUniverse,
    RowSchema,
};
use fsl_semantics::model::state::{
    ModelState, StateField, StateObject, StateObjects, StatePopulation,
};
use ix_trace_rs::implements;
use triomphe::Arc as SharedArc;

use super::super::runtime_contract::CheckedRowBuffer;
use super::sim_state::PackedStateMetadata;
use super::{ModelSimState, ModelStateProvenance, ModelSystem};

/// Typed refusal from encoding a checked state into its canonical row.
pub type PackedLayoutEncodeError = super::super::runtime_contract::RowLayoutError;
type AdmitRowPayload<'a> = dyn FnMut(usize, usize) -> Result<(), PackedLayoutEncodeError> + 'a;
pub(super) type AdmitPayloadScratch<'a> =
    dyn FnMut(usize) -> Result<(), PackedLayoutEncodeError> + 'a;

/// One immutable layout for the finite scalar state fields of a checked model.
///
/// Populations whose key universe is not finite, types with values this layout
/// cannot encode, and states containing relationship extents use canonical
/// key bytes as their fallback representation.
#[derive(Debug)]
pub struct PackedLayout {
    schema: SharedArc<PackedSchema>,
    pub(super) probe: Option<std::sync::Weak<dyn super::NativeExecutionProbe>>,
}

struct ClearRowBufferOnDrop<'a> {
    buffer: &'a mut RowBuffer,
    committed: bool,
}

impl Drop for ClearRowBufferOnDrop<'_> {
    fn drop(&mut self) {
        if !self.committed {
            self.buffer.clear();
        }
    }
}

#[derive(Debug)]
struct PackedSchema {
    populations: Vec<PackedPopulation>,
    population_references: BTreeMap<DeclarationKey, Vec<ObjectReference>>,
    object_slots: HashMap<PackedObjectIdentity, PackedObjectSlot>,
    object_descriptors: Vec<PackedObjectDescriptor>,
    field_descriptors: Vec<PackedFieldDescriptor>,
    field_lookup: HashMap<PackedFieldIdentity, u32>,
    composites: CompositeDescriptors,
    composite_node_bytes: Vec<(filament_exact::NodeKey, Vec<u8>)>,
    enum_family_bytes: Vec<(filament_exact::NodeKey, Vec<u8>)>,
    reference_universes: Vec<PreparedReferenceUniverse>,
    composite_record_bases: HashMap<filament_exact::NodeKey, u32>,
    row: RowSchema,
    payload_issuer: PayloadIssuer,
    graph_component: Option<GraphRowComponent>,
    bit_len: usize,
    has_reference_fields: bool,
    model_owner: Arc<()>,
}

/// Cold identities used by the general row's population/relationship component.
#[derive(Debug, Eq, PartialEq)]
struct GraphRowComponent {
    id: RowComponentId,
    relationships: Vec<DeclarationKey>,
    references: Vec<ObjectReference>,
}

struct GraphRowWrite<'a> {
    builder: &'a StorageBudget,
    lease: &'a mut Option<StorageLease>,
}

pub(super) struct RowGraph<'a> {
    pub(super) state: graph_component::GraphComponent<'a>,
    pub(super) relationships: &'a [DeclarationKey],
    pub(super) references: &'a [ObjectReference],
}

impl GraphRowComponent {
    fn reference_ordinal(&self, reference: &ObjectReference) -> Option<u32> {
        self.references
            .iter()
            .position(|candidate| candidate == reference)
            .and_then(|ordinal| u32::try_from(ordinal).ok())
    }
}

#[derive(Default)]
struct EncodedPayload {
    bytes: Vec<u8>,
    clocks: Vec<(usize, filament_exact::UniverseId)>,
}

pub(super) struct PayloadGrowth<'a, 'f> {
    base: usize,
    admit: &'a mut AdmitPayloadScratch<'f>,
}

fn capacity_bytes<T>(values: &Vec<T>) -> usize {
    values.capacity().saturating_mul(std::mem::size_of::<T>())
}

impl<'f> PayloadGrowth<'_, 'f> {
    pub(super) fn new<'a>(admit: &'a mut AdmitPayloadScratch<'f>) -> PayloadGrowth<'a, 'f> {
        PayloadGrowth { base: 0, admit }
    }
    fn nested(&mut self, bytes: usize) -> PayloadGrowth<'_, 'f> {
        PayloadGrowth {
            base: self.base.saturating_add(bytes),
            admit: &mut *self.admit,
        }
    }

    fn reserve<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
        other: usize,
    ) -> Result<(), PackedLayoutEncodeError> {
        let needed = values.len().saturating_add(additional);
        if needed <= values.capacity() {
            return Ok(());
        }
        let target = needed.max(values.capacity().saturating_mul(2)).max(4);
        self.charge(
            other
                .saturating_add(capacity_bytes(values))
                .saturating_add(target.saturating_mul(std::mem::size_of::<T>())),
        )?;
        values
            .try_reserve_exact(target - values.len())
            .map_err(|_| PackedLayout::row_identity_allocation(needed))
    }

    fn charge(&mut self, bytes: usize) -> Result<(), PackedLayoutEncodeError> {
        (self.admit)(self.base.saturating_add(bytes))
    }
}

struct IdentityScratch<'a, 'b, 'f> {
    growth: &'a mut PayloadGrowth<'b, 'f>,
    bytes: usize,
    refusal: Option<PackedLayoutEncodeError>,
}

#[derive(Default)]
struct RowPayloadSizes {
    contents: usize,
    directory: usize,
}

impl RowPayloadSizes {
    fn total(&self) -> usize {
        self.contents.saturating_add(self.directory)
    }

    fn reserve_slot(
        &mut self,
        row: &mut RowBuffer,
        bytes: usize,
        transferring: bool,
        admit: &mut AdmitRowPayload<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        let scratch = if transferring { bytes } else { 0 };
        row.reserve_payload_directory(|directory| {
            admit(self.contents.saturating_add(directory), scratch)?;
            self.directory = directory;
            Ok::<(), PackedLayoutEncodeError>(())
        })?;
        let contents = self.contents.saturating_add(bytes);
        admit(contents.saturating_add(self.directory), 0)?;
        self.contents = contents;
        Ok(())
    }
}

impl filament_canonical::Reservation for IdentityScratch<'_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.bytes = self.bytes.saturating_add(bytes);
        self.growth.charge(self.bytes).map_err(|failure| {
            self.refusal = Some(failure);
            filament_canonical::ReservationDenied
        })
    }
}

impl EncodedPayload {
    fn capacity_bytes(&self) -> usize {
        capacity_bytes(&self.bytes).saturating_add(capacity_bytes(&self.clocks))
    }

    fn append(
        &mut self,
        bytes: &[u8],
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        growth.reserve(&mut self.bytes, bytes.len(), capacity_bytes(&self.clocks))?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    fn sized(
        &mut self,
        bytes: &[u8],
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        let length = u64::try_from(bytes.len())
            .map_err(|_| PackedLayout::row_identity_allocation(bytes.len()))?;
        self.append(&length.to_le_bytes(), growth)?;
        self.append(bytes, growth)
    }

    fn byte(
        &mut self,
        byte: u8,
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        self.append(&[byte], growth)
    }

    #[implements("FR-1097-AC-7")]
    fn append_child(
        &mut self,
        child: Self,
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let length = u64::try_from(child.bytes.len())
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
        let mut growth = growth.nested(child.capacity_bytes());
        self.append(&length.to_le_bytes(), &mut growth)?;
        let start = self.bytes.len();
        self.append(&child.bytes, &mut growth)?;
        growth.reserve(
            &mut self.clocks,
            child.clocks.len(),
            capacity_bytes(&self.bytes),
        )?;
        self.clocks.extend(
            child
                .clocks
                .into_iter()
                .map(|(offset, id)| (start + offset, id)),
        );
        Ok(())
    }
}

#[derive(Clone, Copy, Default)]
struct ClockLoans<'a> {
    root: &'a [u8],
    clocks: &'a [(usize, filament_exact::UniverseId)],
}

impl<'a> ClockLoans<'a> {
    #[implements("FR-1097-AC-7")]
    fn resolve(self, payload: &[u8], identity: &[u8]) -> Option<&'a filament_exact::UniverseId> {
        let offset = payload
            .as_ptr()
            .addr()
            .checked_sub(self.root.as_ptr().addr())?;
        let index = self
            .clocks
            .binary_search_by_key(&offset, |(offset, _)| *offset)
            .ok()?;
        let universe = &self.clocks[index].1;
        let mut comparison = row_projection::CanonicalKeyMatch::new(std::iter::once(identity));
        let mut writer = filament_canonical::Writer::new(
            &mut comparison,
            filament_canonical::Limits::new(identity.len().try_into().ok()?),
        );
        fsl_foundation::node_wire::encode_node_key(universe.root_type(), &mut writer).ok()?;
        writer.finish().ok()?;
        comparison.finish().then_some(universe)
    }
}

#[derive(Debug, Eq, PartialEq)]
struct PreparedReferenceUniverse {
    declared: EffectiveId,
    target: EffectiveId,
    root: ReferenceUniverseRoot,
    bytes: Vec<u8>,
}

impl PreparedReferenceUniverse {
    fn from_admitted(
        reference: &ObjectReference,
        bounds: &Bounds,
    ) -> Result<Self, super::super::runtime_contract::RowLayoutError> {
        let root = reference.universe().root_type();
        Ok(Self {
            declared: reference.object_type().clone(),
            target: reference.object_type().clone(),
            root: ReferenceUniverseRoot::Admitted(root.clone()),
            bytes: PackedLayout::node_identity_bytes(root, bounds)?,
        })
    }
}

#[derive(Debug, Eq, PartialEq)]
enum ReferenceUniverseRoot {
    Admitted(filament_exact::NodeKey),
    Model(OriginalDeclarationKey),
}

impl ReferenceUniverseRoot {
    fn borrow(&self) -> Option<RowReferenceUniverse<'_>> {
        match self {
            Self::Admitted(node) => Some(RowReferenceUniverse::Node(node)),
            Self::Model(root) => fsl_foundation::node_wire::TextNodeIdentity::new(
                root.package(),
                ["model", "object_type", root.node()],
                0,
            )
            .ok()
            .map(RowReferenceUniverse::Model),
        }
    }
}

/// Keep the original checked declarations alive. No copies of member types,
/// union positions or nested descriptors are needed to borrow a child.
#[derive(Debug, Default)]
enum CompositeDescriptors {
    #[default]
    Empty,
    Shared(Arc<dyn TypeEnvironmentOwner>),
    Standalone(Arc<fsl_semantics::model::state::StateModel>),
}

impl CompositeDescriptors {
    fn for_system(system: &ModelSystem<'_>) -> Option<Self> {
        if let super::AdmittedModel::Standalone(model) = &system.model {
            return Some(Self::Standalone(Arc::clone(model)));
        }
        let owner = system.reference_model().retained_type_environment_owner()?;
        std::ptr::eq(owner.type_environment(), system.types)
            .then(|| Self::Shared(Arc::clone(owner)))
    }

    fn environment(&self) -> Option<&filament_semantic_value::declaration::TypeEnvironment> {
        match self {
            Self::Empty => None,
            Self::Shared(owner) => Some(owner.type_environment()),
            Self::Standalone(model) => Some(model.type_environment()),
        }
    }

    fn iter(&self) -> impl Iterator<Item = (filament_exact::NodeKey, &PackedCompositeShape)> {
        self.environment().into_iter().flat_map(|environment| {
            environment
                .composites()
                .map(|declaration| (declaration.key(), declaration.shape()))
        })
    }
}

#[derive(Default)]
struct CompositeMetadata {
    descriptors: CompositeDescriptors,
    node_bytes: Vec<(filament_exact::NodeKey, Vec<u8>)>,
    record_bases: HashMap<filament_exact::NodeKey, u32>,
}

impl CompositeMetadata {
    fn prepare(
        system: &ModelSystem<'_>,
        row_fields: usize,
        bounds: &Bounds,
    ) -> Result<Self, crate::simulation::runtime_contract::RowLayoutError> {
        use crate::simulation::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        let count = system.types.composites().count();
        if count == 0 {
            return Ok(Self::default());
        }
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        let allocation = || RowLayoutError::new(RowLayoutErrorCode::Allocation);
        let descriptors = CompositeDescriptors::for_system(system).ok_or_else(invalid)?;
        let mut metadata = Self {
            descriptors,
            ..Self::default()
        };
        metadata
            .record_bases
            .try_reserve(count)
            .map_err(|_| allocation())?;
        metadata
            .node_bytes
            .try_reserve_exact(count)
            .map_err(|_| allocation())?;
        let mut next_field = u32::try_from(row_fields).map_err(|_| invalid())?;
        for (declaration, shape) in metadata.descriptors.iter() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            if let PackedCompositeShape::Record(fields) = shape {
                metadata
                    .record_bases
                    .insert(declaration.clone(), next_field);
                next_field = next_field
                    .checked_add(u32::try_from(fields.len()).map_err(|_| invalid())?)
                    .ok_or_else(invalid)?;
            }
            let bytes = PackedLayout::node_identity_bytes(&declaration, bounds)?;
            metadata.node_bytes.push((declaration, bytes));
        }
        Ok(metadata)
    }
}

// Preserve the original layout comparison. Record names and the provenance
// of a union member binding do not change the shape of its encoded slots.
impl PartialEq for CompositeDescriptors {
    fn eq(&self, other: &Self) -> bool {
        use PackedCompositeShape::{Record, Tuple, Union};

        let mut right = other.iter();
        self.iter().all(|(key, shape)| {
            let Some((other_key, other_shape)) = right.next() else {
                return false;
            };
            key == other_key
                && match (shape, other_shape) {
                    (Record(left), Record(right)) => left
                        .iter()
                        .map(|field| (field.presence(), field.value_type()))
                        .eq(right
                            .iter()
                            .map(|field| (field.presence(), field.value_type()))),
                    (Tuple(left), Tuple(right)) => left == right,
                    (Union(left), Union(right)) => left
                        .iter()
                        .map(|member| (member.identifier(), member.positions()))
                        .eq(right
                            .iter()
                            .map(|member| (member.identifier(), member.positions()))),
                    _ => false,
                }
        }) && right.next().is_none()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PackedObjectSlot {
    population: usize,
    object: usize,
    ordinal: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PackedObjectDescriptor {
    population: usize,
    object: usize,
    bit_offset: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedObjectIdentity {
    population: DeclarationKey,
    object: String,
    object_type: EffectiveId,
    universe_package: String,
    universe_root: String,
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct PackedObjectKey<'a> {
    population: &'a DeclarationKey,
    object: &'a str,
    object_type: &'a EffectiveId,
    universe_package: &'a str,
    universe_root: &'a str,
}

impl<'a> PackedObjectKey<'a> {
    fn of(population: &'a DeclarationKey, reference: &'a ObjectReference) -> Option<Self> {
        let universe = reference.universe().root_type().view();
        let mut path = universe.path();
        let [filament_exact::PathSegmentView::Text(model), filament_exact::PathSegmentView::Text(object_type), filament_exact::PathSegmentView::Text(root)] =
            [path.next()?, path.next()?, path.next()?]
        else {
            return None;
        };
        if path.next().is_some()
            || universe.ordinal() != 0
            || model != "model"
            || object_type != "object_type"
        {
            return None;
        }
        Some(Self {
            population,
            object: reference.object().as_str(),
            object_type: reference.object_type(),
            universe_package: universe.package(),
            universe_root: root,
        })
    }
}

#[derive(Debug, Eq, PartialEq)]
struct PackedFieldIdentity(PackedObjectIdentity, DeclarationKey);

struct PackedFieldKey<'a>(PackedObjectKey<'a>, &'a DeclarationKey);

trait PackedIdentityQuery {
    fn object(&self) -> PackedObjectKey<'_>;
    fn field(&self) -> Option<&DeclarationKey> {
        None
    }
}

impl Hash for dyn PackedIdentityQuery + '_ {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.object().hash(state);
        self.field().hash(state);
    }
}

impl PartialEq for dyn PackedIdentityQuery + '_ {
    fn eq(&self, other: &Self) -> bool {
        self.object() == other.object() && self.field() == other.field()
    }
}

impl Eq for dyn PackedIdentityQuery + '_ {}

impl PackedIdentityQuery for PackedObjectKey<'_> {
    fn object(&self) -> PackedObjectKey<'_> {
        *self
    }
}

impl PackedIdentityQuery for PackedFieldKey<'_> {
    fn object(&self) -> PackedObjectKey<'_> {
        self.0
    }

    fn field(&self) -> Option<&DeclarationKey> {
        Some(self.1)
    }
}

impl PackedIdentityQuery for PackedObjectIdentity {
    fn object(&self) -> PackedObjectKey<'_> {
        PackedObjectKey {
            population: &self.population,
            object: &self.object,
            object_type: &self.object_type,
            universe_package: &self.universe_package,
            universe_root: &self.universe_root,
        }
    }
}

impl PackedIdentityQuery for PackedFieldIdentity {
    fn object(&self) -> PackedObjectKey<'_> {
        self.0.object()
    }

    fn field(&self) -> Option<&DeclarationKey> {
        Some(&self.1)
    }
}

impl<'a> Borrow<dyn PackedIdentityQuery + 'a> for PackedObjectIdentity {
    fn borrow(&self) -> &(dyn PackedIdentityQuery + 'a) {
        self
    }
}

impl<'a> Borrow<dyn PackedIdentityQuery + 'a> for PackedFieldIdentity {
    fn borrow(&self) -> &(dyn PackedIdentityQuery + 'a) {
        self
    }
}

impl Hash for PackedObjectIdentity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self as &dyn PackedIdentityQuery).hash(state)
    }
}

impl Hash for PackedFieldIdentity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        (self as &dyn PackedIdentityQuery).hash(state)
    }
}

impl PackedObjectIdentity {
    fn of(population: &DeclarationKey, reference: &ObjectReference) -> Option<Self> {
        let view = PackedObjectKey::of(population, reference)?;
        Some(Self::from_domain(
            view.population,
            view.object,
            view.object_type,
            view.universe_package,
            view.universe_root,
        ))
    }

    fn from_domain(
        population: &DeclarationKey,
        object: &str,
        object_type: &EffectiveId,
        root_package: &str,
        root_node: &str,
    ) -> Self {
        Self {
            population: population.clone(),
            object: object.to_owned(),
            object_type: object_type.clone(),
            universe_package: root_package.to_owned(),
            universe_root: root_node.to_owned(),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PackedFieldDescriptor {
    population: usize,
    object: usize,
    variant: usize,
    field: usize,
    object_bit_offset: usize,
    bit_offset: usize,
    bit_len: usize,
}

impl PartialEq for PackedSchema {
    fn eq(&self, other: &Self) -> bool {
        self.populations == other.populations
            && self.population_references == other.population_references
            && self.object_slots == other.object_slots
            && self.object_descriptors == other.object_descriptors
            && self.field_descriptors == other.field_descriptors
            && self.field_lookup == other.field_lookup
            && self.composites == other.composites
            && self.composite_node_bytes == other.composite_node_bytes
            && self.enum_family_bytes == other.enum_family_bytes
            && self.reference_universes == other.reference_universes
            && self.composite_record_bases == other.composite_record_bases
            && self.row.byte_len() == other.row.byte_len()
            && self.row.bit_len() == other.row.bit_len()
            && self
                .graph_component
                .as_ref()
                .map(|component| (&component.relationships, &component.references))
                == other
                    .graph_component
                    .as_ref()
                    .map(|component| (&component.relationships, &component.references))
            && self.bit_len == other.bit_len
            && self.has_reference_fields == other.has_reference_fields
    }
}

impl Eq for PackedSchema {}

impl PartialEq for PackedLayout {
    fn eq(&self, other: &Self) -> bool {
        self.schema == other.schema
            && Arc::ptr_eq(&self.schema.model_owner, &other.schema.model_owner)
    }
}

impl Eq for PackedLayout {}

/// A model state stored as a canonical little-endian packed row.
#[derive(Clone, Debug)]
pub struct PackedModelState {
    data: PackedStateData,
    schema: SharedArc<PackedSchema>,
}

#[derive(Clone, Debug)]
enum PackedStateData {
    Fixed(Vec<u8>),
    Complete(SharedArc<CheckedRowBuffer>),
}

impl PackedModelState {
    /// Borrow the fixed row bytes. Use `with_row_view` to borrow the resolved
    /// payloads along with them.
    #[implements("FR-101-AC-21")]
    pub fn with_row_bytes<R>(&self, use_row: impl FnOnce(&[u8]) -> R) -> Result<R, ModelRowError> {
        match &self.data {
            PackedStateData::Fixed(bytes) => Ok(use_row(bytes)),
            PackedStateData::Complete(_) => self.with_row_view(|row| use_row(row.bytes())),
        }
    }

    /// Borrow the validated row view owned by this packed state.
    pub(crate) fn row_view(&self) -> Result<RowRef<'_>, fsl_eval_kernel::row_view::RowReadError> {
        match &self.data {
            PackedStateData::Fixed(bytes) => self.schema.payload_issuer.checked_fixed(bytes),
            PackedStateData::Complete(row) => row.try_row(self.schema.row),
        }
    }

    /// Whether the retained row schema includes reference-bearing fields.
    pub(crate) fn has_reference_fields(&self) -> bool {
        self.schema.has_reference_fields
    }

    /// Borrow this state through its schema-checked row view for one call.
    pub fn with_row_view<R>(
        &self,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        let row = self.row_view().map_err(|error| match error {
            fsl_eval_kernel::row_view::RowReadError::InvalidSchema => ModelRowError::InvalidSchema,
            fsl_eval_kernel::row_view::RowReadError::InvalidLength
            | fsl_eval_kernel::row_view::RowReadError::OutOfBounds => ModelRowError::InvalidLength,
            fsl_eval_kernel::row_view::RowReadError::NonCanonicalPadding => {
                ModelRowError::NonCanonicalPadding
            }
            fsl_eval_kernel::row_view::RowReadError::WrongSchema => ModelRowError::WrongSchema,
        })?;
        Ok(visit(row))
    }

    /// Borrow the packed row as bounded, contiguous, no-copy tiles.
    #[implements("FR-101-AC-21")]
    pub fn with_row_tiles<R>(
        &self,
        tile_bytes: usize,
        use_tiles: impl FnOnce(RowTiles<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        self.with_row_bytes(|bytes| RowTiles::new(bytes, tile_bytes).map(use_tiles))?
    }
}

impl PartialEq for PackedModelState {
    fn eq(&self, other: &Self) -> bool {
        if self.schema != other.schema {
            return false;
        }
        match (&self.data, &other.data) {
            (PackedStateData::Fixed(left), PackedStateData::Fixed(right)) => left == right,
            _ => match (self.row_view(), other.row_view()) {
                (Ok(left), Ok(right)) => same_packed_row_contents(left, right).unwrap_or(false),
                _ => false,
            },
        }
    }
}

impl Eq for PackedModelState {}

fn same_packed_row_contents(
    left: RowRef<'_>,
    right: RowRef<'_>,
) -> Result<bool, super::super::runtime_contract::RowLayoutError> {
    if left.bytes() != right.bytes() || left.payload_count() != right.payload_count() {
        return Ok(false);
    }
    for ordinal in 0..left.payload_count() {
        if left.payload_at(ordinal).map_err(PackedLayout::row_error)?
            != right.payload_at(ordinal).map_err(PackedLayout::row_error)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Read-only layout metadata for consumers that need to interpret packed
/// states without rebuilding the checked model's packer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedLayoutView {
    /// Number of meaningful bits in each packed state.
    pub bit_len: usize,
    /// Number of bytes in each packed state, including final-byte padding.
    pub byte_len: usize,
    /// Packed words are 64 bits wide.
    pub word_width_bits: u8,
    /// Number of 64-bit words needed to hold the logical state.
    pub word_count: usize,
    /// Bytes are encoded least-significant byte first.
    pub byte_order: PackedByteOrder,
    /// Bits within each byte are encoded least-significant bit first.
    pub bit_order: PackedBitOrder,
    /// Bits are grouped into 64-bit words from least-significant to most.
    pub word_order: PackedWordOrder,
    /// The final word is zero-padded when `bit_len` is not a multiple of 64.
    pub partial_word_padding: PackedPadding,
    /// Objects in the exact order used by the packer.
    pub objects: Vec<PackedObjectView>,
}

/// Byte ordering of the canonical packed state byte stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedByteOrder {
    /// Byte zero carries the least-significant packed bits.
    LittleEndian,
}

/// Bit ordering within each packed state byte.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedBitOrder {
    /// The least-significant bit of each byte is the earlier packed bit.
    LeastSignificantBitFirst,
}

/// Ordering of fixed-width words in the packed state stream.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedWordOrder {
    /// Word zero contains packed bits zero through 63, then later ranges follow.
    LeastSignificantChunkFirst,
}

/// Policy for bits left unused in the final packed word.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PackedPadding {
    /// Unused bits are always zero.
    Zero,
}

/// One object row in a [`PackedLayoutView`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedObjectView {
    /// Population declaration owning this fixed object row.
    pub population: DeclarationKey,
    /// Canonical object key in the population.
    pub key: String,
    /// Offset of the object's runtime membership bit.
    pub presence_bit_offset: usize,
    /// Offset of the runtime variant tag.
    pub type_tag_bit_offset: usize,
    /// Width of the runtime variant tag in bits.
    pub type_tag_width: u8,
    /// Offset of the variant payload area.
    pub payload_bit_offset: usize,
    /// Width of the largest variant payload area.
    pub payload_bit_width: usize,
    /// Variants in the exact order used by the packer.
    pub variants: Vec<PackedVariantView>,
}

/// One variant row in a [`PackedLayoutView`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedVariantView {
    /// Checked variant declaration identity.
    pub identity: DeclarationKey,
    /// Fields in the exact order used by the packer.
    pub fields: Vec<PackedFieldView>,
}

/// One field's fixed packed range and finite value code.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PackedFieldView {
    /// Checked field declaration identity.
    pub identity: DeclarationKey,
    /// Offset of the field's optional-presence tag or value within the state.
    pub bit_offset: usize,
    /// Number of bits in the full field region, including optional presence.
    pub bit_width: usize,
    /// Whether the field has a separate presence bit before its value code.
    pub optional: bool,
    /// Injective finite code for the field payload.
    pub code: PackedValueCode,
}

/// Finite value-code family used by one packed field payload.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PackedValueCode {
    /// Boolean values are encoded as zero and one.
    Boolean,
    /// Binary64 values retain their exact 64-bit representation.
    Binary64,
    /// Bounded integers are encoded as an offset from the bound model's lower value.
    Integer {
        /// Number of bits used by the integer offset.
        width: u8,
    },
    /// Enumerations are encoded by checked declaration ordinal.
    Enum {
        /// Checked enumeration declaration.
        declaration: filament_exact::NodeKey,
        /// Enumerators in checked declaration order.
        variants: Vec<filament_exact::VariantId>,
        /// Whether declaration order defines ordering semantics.
        ordered: bool,
        /// Number of bits used by the enumeration ordinal.
        width: u8,
    },
    /// References are encoded by ordinal in a canonical identity list.
    Reference {
        /// Declared target identity.
        target: EffectiveId,
        /// Valid reference identities in canonical order.
        references: Vec<ObjectReference>,
        /// Number of bits used by the reference ordinal.
        width: u8,
    },
    /// Optional values reserve a tag followed by the full payload code.
    Option {
        /// Finite code for the optional payload.
        /// `triomphe::Arc` permits this projection to report allocation
        /// failure instead of aborting in an infallible `Box::new`.
        payload: SharedArc<PackedValueCode>,
    },
}

/// A packed model payload with the provenance needed to restore its simulator
/// state exactly.
#[derive(Clone, Debug)]
pub struct PackedModelSnapshot {
    layout: SharedArc<PackedLayout>,
    state: PackedModelState,
    provenance: ModelStateProvenance,
    metadata: PackedStateMetadata,
}

impl PartialEq for PackedModelSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.layout == other.layout
            && self.state == other.state
            && self.provenance == other.provenance
    }
}

impl Eq for PackedModelSnapshot {}

/// Canonical-byte fallback retained when the checked model has no finite
/// packed layout or a particular state falls outside that layout.
#[derive(Clone, Debug)]
pub(crate) struct CanonicalModelSnapshot {
    key: Vec<u8>,
    provenance: ModelStateProvenance,
    metadata: PackedStateMetadata,
}

impl PartialEq for CanonicalModelSnapshot {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key && self.provenance == other.provenance
    }
}

impl Eq for CanonicalModelSnapshot {}

impl CanonicalModelSnapshot {
    pub(crate) fn new(
        key: Vec<u8>,
        provenance: ModelStateProvenance,
        metadata: PackedStateMetadata,
    ) -> Self {
        Self {
            key,
            provenance,
            metadata,
        }
    }

    pub(crate) fn key(&self) -> &[u8] {
        &self.key
    }

    pub(crate) fn restore(&self, state: ModelSimState) -> ModelSimState {
        ModelSimState::from_packed_parts_with_metadata(
            state.into_state(),
            self.provenance.clone(),
            self.metadata.clone(),
        )
    }
}

impl PackedModelSnapshot {
    pub(crate) fn pack(
        layout: SharedArc<PackedLayout>,
        state: &ModelSimState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        Ok(layout
            .pack(state.state(), bounds, storage)?
            .map(|packed| Self {
                state: packed,
                layout,
                provenance: state.provenance().clone(),
                metadata: state.packed_metadata(),
            }))
    }

    pub(crate) fn unpack(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelSimState>, Stop> {
        Ok(self
            .layout
            .unpack(&self.state, bounds, storage)?
            .map(|state| {
                ModelSimState::from_packed_parts_with_metadata(
                    state,
                    self.provenance.clone(),
                    self.metadata.clone(),
                )
            }))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedPopulation {
    key: DeclarationKey,
    objects: Vec<PackedObject>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedObject {
    key: String,
    variants: Vec<PackedObjectType>,
    type_bits: u8,
    payload_bits: usize,
}

impl PackedObject {
    fn first_field_occurrence(&self, variant_index: usize, field_index: usize) -> bool {
        let Some(variant) = self.variants.get(variant_index) else {
            return false;
        };
        let Some(field) = variant.fields.get(field_index) else {
            return false;
        };
        !self.variants.iter().take(variant_index).any(|prior| {
            prior
                .fields
                .iter()
                .any(|candidate| candidate.key == field.key)
        }) && !variant
            .fields
            .iter()
            .take(field_index)
            .any(|candidate| candidate.key == field.key)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedObjectType {
    identity: DeclarationKey,
    fields: Vec<PackedField>,
    bit_len: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct PackedField {
    key: DeclarationKey,
    optional: bool,
    value: PackedValueType,
}

pub(crate) enum PackedLayoutBuildError<E> {
    Meter(E),
    Model(Stop),
}

pub(crate) enum PackedLayoutProjectionError<E> {
    Meter(E),
    Model(Stop),
    InvalidDimensions,
    Unsupported {
        field: DeclarationKey,
        kind: super::native_ir::NativeIrUnsupported,
    },
}

impl<E> From<Stop> for PackedLayoutBuildError<E> {
    fn from(stop: Stop) -> Self {
        Self::Model(stop)
    }
}

impl<E> From<Stop> for PackedLayoutProjectionError<E> {
    fn from(stop: Stop) -> Self {
        Self::Model(stop)
    }
}

impl PackedField {
    fn bit_len(&self) -> Option<usize> {
        self.value
            .bit_len()?
            .checked_add(usize::from(self.optional))
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum PackedValueType {
    Boolean,
    Binary64,
    /// A typed value retained in a RowBuffer payload when it has no finite
    /// native bit representation. The same row schema owns this payload slot.
    Dynamic(StorageBox<ValueType>),
    Integer {
        lower: StorageBox<Integer>,
        upper: StorageBox<Integer>,
        bits: u8,
        maximum_offset: u64,
    },
    Enum {
        declaration: filament_exact::NodeKey,
        variants: Vec<filament_exact::VariantId>,
        ordered: bool,
        bits: u8,
    },
    Reference {
        target: EffectiveId,
        references: Vec<ObjectReference>,
        identity_bytes: Vec<Vec<u8>>,
        bits: u8,
    },
    Option {
        payload: SharedArc<PackedValueType>,
        payload_type: StorageBox<ValueType>,
    },
    Collection {
        kind: CollectionKind,
        minimum: u64,
        maximum: u64,
        length_bits: u8,
        element: SharedArc<PackedValueType>,
        collection_type: StorageBox<CollectionType>,
    },
    Map {
        minimum: u64,
        maximum: u64,
        length_bits: u8,
        key: SharedArc<PackedValueType>,
        value: SharedArc<PackedValueType>,
        map_type: StorageBox<MapType>,
    },
}

impl PackedValueType {
    fn collect_enum_declarations(&self, out: &mut Vec<filament_exact::NodeKey>) {
        match self {
            Self::Enum { declaration, .. } => out.push(declaration.clone()),
            Self::Option { payload, .. }
            | Self::Collection {
                element: payload, ..
            } => {
                payload.collect_enum_declarations(out);
            }
            Self::Map { key, value, .. } => {
                key.collect_enum_declarations(out);
                value.collect_enum_declarations(out);
            }
            Self::Boolean
            | Self::Binary64
            | Self::Dynamic(_)
            | Self::Integer { .. }
            | Self::Reference { .. } => {}
        }
    }

    fn dynamic<E>(
        value_type: &StorageBox<ValueType>,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Self, PackedLayoutBuildError<E>> {
        meter().map_err(PackedLayoutBuildError::Meter)?;
        // A dynamic descriptor retains the admitted field type owner. Copying
        // it here duplicates a variable-size type tree and makes layout
        // construction depend on the caller's per-run storage budget.
        Ok(Self::Dynamic(value_type.clone()))
    }

    fn requires_payload(&self) -> bool {
        match self {
            Self::Dynamic(_) => true,
            Self::Option { payload, .. } => payload.requires_payload(),
            Self::Collection { element, .. } => element.requires_payload(),
            Self::Map { key, value, .. } => key.requires_payload() || value.requires_payload(),
            _ => false,
        }
    }

    fn has_reference_fields(&self) -> bool {
        match self {
            Self::Reference { .. } => true,
            // The dynamic codec can contain references at any nested depth;
            // conservatively advertise capability unless checked descriptors
            // prove otherwise.
            Self::Dynamic(_) => true,
            Self::Option { payload, .. } => payload.has_reference_fields(),
            Self::Collection { element, .. } => element.has_reference_fields(),
            Self::Map { key, value, .. } => {
                key.has_reference_fields() || value.has_reference_fields()
            }
            _ => false,
        }
    }

    fn pack_no_storage(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
        admit: &mut AdmitPayloadScratch<'_>,
    ) -> Result<Option<()>, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        let invalid = || RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain);
        bounds.poll().map_err(RowLayoutError::stopped)?;
        match (self, value) {
            (Self::Dynamic(_), _) => return Ok(None),
            (Self::Boolean, Value::Boolean(value)) => writer.write_bit(*value),
            (Self::Binary64, Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
                writer.write(value.bits(), 64);
            }
            (
                Self::Integer {
                    lower, upper, bits, ..
                },
                Value::Integer(value),
            ) => {
                if value < &**lower || value > &**upper {
                    return Ok(None);
                }
                if value
                    .to_i128()
                    .zip(lower.to_i128())
                    .and_then(|(value, lower)| value.checked_sub(lower))
                    .is_none()
                {
                    // Even a small offset can require a full temporary
                    // magnitude when the admitted operands are wide.
                    let bits = value.magnitude_bits().max(lower.magnitude_bits());
                    let limbs = usize::try_from(bits.div_ceil(32))
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    admit(
                        limbs
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<u32>()),
                    )?;
                }
                let offset = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(value, lower),
                    None,
                    bounds,
                ))
                .map_err(|stop| match stop {
                    Stop::Physical(PhysicalStop::Allocation { .. }) => {
                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                    }
                    stop => RowLayoutError::stopped(stop),
                })?;
                let Some(offset) = offset.to_u64() else {
                    return Ok(None);
                };
                writer.write(offset, *bits);
            }
            (Self::Enum { variants, bits, .. }, Value::Enum(value)) => {
                let Some(rank) = variants
                    .iter()
                    .position(|variant| *variant == *value.variant())
                    .filter(|rank| u32::try_from(*rank).ok() == Some(value.rank()))
                else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (
                Self::Reference {
                    references, bits, ..
                },
                Value::Reference(value),
            ) => {
                let Some(rank) = references.iter().position(|reference| reference == value) else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (
                Self::Option {
                    payload,
                    payload_type,
                },
                Value::Option(value),
            ) if value.payload_type() == &**payload_type => match value.payload() {
                Some(value) => {
                    writer.write(2, 2);
                    return payload.pack_no_storage(value, writer, bounds, admit);
                }
                None => {
                    writer.write(1, 2);
                    let Some(width) = payload.bit_len() else {
                        return Ok(None);
                    };
                    writer.write_zeroes(width);
                }
            },
            (
                Self::Collection {
                    kind,
                    minimum,
                    maximum,
                    length_bits,
                    element,
                    collection_type,
                },
                Value::Collection(value),
            ) if value.collection_type() == &**collection_type
                && value.collection_type().kind() == *kind =>
            {
                let count = u64::try_from(value.elements().len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                writer.write(count, *length_bits);
                for item in value.elements() {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    if element
                        .pack_no_storage(item, writer, bounds, admit)?
                        .is_none()
                    {
                        return Ok(None);
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(value.elements().len()))
                    .and_then(|unused| unused.checked_mul(element.bit_len()?))
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            (
                Self::Map {
                    minimum,
                    maximum,
                    length_bits,
                    key,
                    value: item_type,
                    map_type,
                },
                Value::Map(value),
            ) if value.map_type() == &**map_type => {
                let entries = value.entries();
                let count = u64::try_from(entries.len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let order_bytes = entries.len().saturating_mul(std::mem::size_of::<usize>());
                admit(order_bytes)?;
                let mut order = Vec::<usize>::new();
                order
                    .try_reserve_exact(entries.len())
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                for index in 0..entries.len() {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    let mut insert_at = order.len();
                    for (candidate_position, candidate) in order.iter().copied().enumerate() {
                        let ordering = filament_exact::compare_keys_bounded(
                            &entries[index].0,
                            &entries[candidate].0,
                            bounds,
                        )
                        .map_err(|stop| match stop {
                            Stop::Physical(PhysicalStop::Allocation { .. }) => {
                                RowLayoutError::new(RowLayoutErrorCode::Allocation)
                            }
                            stop => RowLayoutError::stopped(stop),
                        })?
                        .ok_or_else(invalid)?;
                        if ordering == Ordering::Equal {
                            return Ok(None);
                        }
                        if ordering == Ordering::Less {
                            insert_at = candidate_position;
                            break;
                        }
                    }
                    order.insert(insert_at, index);
                }
                writer.write(count, *length_bits);
                let order_bytes = capacity_bytes(&order);
                let mut admit_nested = |scratch: usize| admit(order_bytes.saturating_add(scratch));
                for &index in &order {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    if key
                        .pack_no_storage(&entries[index].0, writer, bounds, &mut admit_nested)?
                        .is_none()
                        || item_type
                            .pack_no_storage(&entries[index].1, writer, bounds, &mut admit_nested)?
                            .is_none()
                    {
                        return Ok(None);
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(entries.len()))
                    .and_then(|unused| {
                        key.bit_len()?
                            .checked_add(item_type.bit_len()?)?
                            .checked_mul(unused)
                    })
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            _ => return Ok(None),
        }
        Ok((!writer.failed).then_some(()))
    }
}

/// A candidate reference belongs to exactly one declared population slot.
pub(super) fn reference_population<'a>(
    populations: &'a [StatePopulation],
    universes: &BTreeMap<DeclarationKey, Vec<String>>,
    reference: &ObjectReference,
) -> Option<&'a DeclarationKey> {
    let original = reference.object_type().original();
    let object = reference.object().as_str();
    let mut matches = populations.iter().filter(|population| {
        population.member_types.iter().any(|member_type| {
            member_type.package == original.package() && member_type.node == original.node()
        }) && universes
            .get(&population.key)
            .is_some_and(|keys| keys.iter().any(|key| key == object))
    });
    let owner = &matches.next()?.key;
    matches.next().is_none().then_some(owner)
}

pub(super) fn checked_type_has_references(
    value_type: &ValueType,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    bounds: &Bounds,
) -> Result<bool, super::super::runtime_contract::RowLayoutError> {
    checked_type_any_reference(value_type, types, bounds, |_| Ok(true))
}

pub(super) fn checked_type_any_reference(
    value_type: &ValueType,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    bounds: &Bounds,
    mut matches: impl FnMut(
        &EffectiveId,
    ) -> Result<bool, super::super::runtime_contract::RowLayoutError>,
) -> Result<bool, super::super::runtime_contract::RowLayoutError> {
    use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
    use filament_semantic_value::declaration::CompositeShape;
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    pending
        .try_reserve(1)
        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
    pending.push(value_type);
    while let Some(current) = pending.pop() {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        match current {
            ValueType::Reference(target) => {
                if matches(target)? {
                    return Ok(true);
                }
            }
            ValueType::Option(inner) => {
                pending
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(inner.payload());
            }
            ValueType::Collection(collection) => {
                pending
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(collection.element());
            }
            ValueType::Map(map) => {
                pending
                    .try_reserve(2)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(map.key());
                pending.push(map.values());
            }
            ValueType::Composite(key) => {
                if visited.contains(key) {
                    continue;
                }
                let Some(declaration) = types
                    .composites()
                    .find(|declaration| declaration.key() == *key)
                else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let count = match declaration.shape() {
                    CompositeShape::Record(fields) => fields.len(),
                    CompositeShape::Tuple(fields) => fields.len(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .try_fold(0usize, |count, member| {
                            count.checked_add(member.positions().len())
                        })
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?,
                };
                pending
                    .try_reserve(count)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                visited
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                visited.push(key.clone());
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        pending.extend(fields.iter().map(|field| field.value_type()));
                    }
                    CompositeShape::Tuple(fields) => pending.extend(fields.iter()),
                    CompositeShape::Union(members) => {
                        for member in members {
                            pending.extend(member.positions());
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(false)
}

fn checked_type_owner_facts(
    value_type: &ValueType,
    system: &ModelSystem<'_>,
    bounds: &Bounds,
    declarations: &mut Vec<filament_exact::NodeKey>,
    references: &mut Vec<PreparedReferenceUniverse>,
) -> Result<(), super::super::runtime_contract::RowLayoutError> {
    use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
    use filament_semantic_value::declaration::CompositeShape;

    let mut pending = Vec::new();
    let mut visited = Vec::new();
    pending
        .try_reserve(1)
        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
    pending.push(value_type);
    while let Some(current) = pending.pop() {
        bounds.poll().map_err(RowLayoutError::stopped)?;
        match current {
            ValueType::Enum(shape) => {
                let mut variants = shape.variants();
                let Some(first) = variants.next() else {
                    continue;
                };
                let owner = first.owner();
                if variants.any(|variant| variant.owner() != owner) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !declarations.iter().any(|known| known == owner) {
                    declarations
                        .try_reserve(1)
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                    declarations.push(owner.clone());
                }
            }
            ValueType::Option(inner) => {
                pending
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(inner.payload());
            }
            ValueType::Collection(collection) => {
                pending
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(collection.element());
            }
            ValueType::Map(map) => {
                pending
                    .try_reserve(2)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                pending.push(map.key());
                pending.push(map.values());
            }
            ValueType::Reference(target) => {
                let key = system
                    .declaration_key_of_type(target)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let (effective, universe) = system
                    .model
                    .reference_components(&key)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if effective != target {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let root = universe
                    .root_types
                    .first()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if let Some(existing) = references.iter().find(|known| &known.declared == target) {
                    if !matches!(&existing.root, ReferenceUniverseRoot::Model(known) if known == root.original())
                    {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                } else {
                    let identity = universe
                        .identity_view()
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let bytes = PackedLayout::model_universe_identity_bytes(
                        identity,
                        root.original(),
                        bounds,
                    )?;
                    references
                        .try_reserve(1)
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                    references.push(PreparedReferenceUniverse {
                        declared: target.clone(),
                        target: target.clone(),
                        root: ReferenceUniverseRoot::Model(root.original().clone()),
                        bytes,
                    });
                    for candidate in system.types.object_types() {
                        let actual = candidate.key_ref();
                        if actual == target
                            || !system
                                .types
                                .conforms_bounded(actual, target, bounds)
                                .map_err(RowLayoutError::stopped)?
                        {
                            continue;
                        }
                        let Some(key) = system.declaration_key_of_type(actual) else {
                            continue;
                        };
                        let Some((effective, actual_universe)) =
                            system.model.reference_components(&key)
                        else {
                            continue;
                        };
                        if effective != actual || actual_universe != universe {
                            continue;
                        }
                        references
                            .try_reserve(1)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                        references.push(PreparedReferenceUniverse {
                            declared: target.clone(),
                            target: actual.clone(),
                            root: ReferenceUniverseRoot::Model(root.original().clone()),
                            bytes: PackedLayout::model_universe_identity_bytes(
                                universe.identity_view().map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?,
                                root.original(),
                                bounds,
                            )?,
                        });
                    }
                }
            }
            ValueType::Composite(key) if !visited.contains(key) => {
                let declaration = system
                    .types
                    .composites()
                    .find(|declaration| declaration.key() == *key)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let count = match declaration.shape() {
                    CompositeShape::Record(fields) => fields.len(),
                    CompositeShape::Tuple(fields) => fields.len(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .try_fold(0usize, |count, member| {
                            count.checked_add(member.positions().len())
                        })
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?,
                };
                pending
                    .try_reserve(count)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                visited
                    .try_reserve(1)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
                visited.push(key.clone());
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        pending.extend(fields.iter().map(|field| field.value_type()));
                    }
                    CompositeShape::Tuple(fields) => pending.extend(fields.iter()),
                    CompositeShape::Union(members) => {
                        for member in members {
                            pending.extend(member.positions());
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

impl PackedLayout {
    pub(super) fn has_graph_component(&self) -> bool {
        self.schema.graph_component.is_some()
    }

    /// Prepare the row-level state carried by the shared general producer.
    /// Fixed-field offsets remain identical to the base layout.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub(super) fn prepare_graph_component(
        &mut self,
        system: &ModelSystem<'_>,
        bounds: &Bounds,
    ) -> Result<(), PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        let allocation = |_| RowLayoutError::new(RowLayoutErrorCode::Allocation);
        let schema = SharedArc::get_mut(&mut self.schema).ok_or_else(invalid)?;
        let mut relationships = Vec::new();
        for declaration in system.model.relationship_declarations() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            relationships.try_reserve(1).map_err(allocation)?;
            relationships.push(declaration.key.clone());
        }
        relationships.sort_unstable();
        relationships.dedup();
        let mut references = Vec::new();
        for population in schema.population_references.values() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            references
                .try_reserve(population.len())
                .map_err(allocation)?;
            references.extend_from_slice(population);
        }
        let (row, issuer) =
            PayloadIssuer::try_with_components(schema.row.byte_len(), schema.row.bit_len(), 1)
                .map_err(|_| invalid())?;
        let id = issuer.component(0).map_err(Self::row_error)?;
        schema.graph_component = Some(GraphRowComponent {
            id,
            relationships,
            references,
        });
        schema.row = row;
        schema.payload_issuer = issuer;
        Ok(())
    }

    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub(super) fn row_graph<'a>(
        &'a self,
        row: RowRef<'a>,
        bounds: &Bounds,
    ) -> Result<Option<RowGraph<'a>>, PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let Some(component) = &self.schema.graph_component else {
            return Ok(None);
        };
        let count = |size| {
            u32::try_from(size).map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))
        };
        let bytes = row
            .component(component.id)
            .map_err(Self::row_error)?
            .bytes();
        let state = graph_component::GraphComponent::read(
            bytes,
            count(self.schema.populations.len())?,
            count(component.relationships.len())?,
            count(component.references.len())?,
            bounds,
        )?;
        Ok(Some(RowGraph {
            state,
            relationships: &component.relationships,
            references: &component.references,
        }))
    }

    pub(super) fn population_ordinal(&self, key: &DeclarationKey) -> Option<u32> {
        self.schema
            .populations
            .iter()
            .position(|population| &population.key == key)
            .and_then(|ordinal| u32::try_from(ordinal).ok())
    }

    pub(super) fn from_model_system(
        system: &ModelSystem<'_>,
        bounds: &Bounds,
    ) -> Result<Self, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        let allocation = || RowLayoutError::new(RowLayoutErrorCode::Allocation);
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);

        let mut populations = Vec::new();
        populations
            .try_reserve_exact(system.populations.len())
            .map_err(|_| allocation())?;
        let mut bit_len = 0usize;
        let mut has_reference_fields = false;
        for population in &system.populations {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let objects = system.universes.get(&population.key).ok_or_else(invalid)?;
            let mut packed_objects = Vec::new();
            packed_objects
                .try_reserve_exact(objects.len())
                .map_err(|_| allocation())?;
            for object_name in objects {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                let mut variants = Vec::new();
                variants
                    .try_reserve_exact(population.member_types.len())
                    .map_err(|_| allocation())?;
                for type_key in &population.member_types {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    let declared = system.fields.get(type_key).ok_or_else(invalid)?;
                    let mut fields = Vec::new();
                    fields
                        .try_reserve_exact(declared.len())
                        .map_err(|_| allocation())?;
                    let mut variant_bits = 0usize;
                    for field in declared.iter() {
                        bounds.poll().map_err(RowLayoutError::stopped)?;
                        has_reference_fields |=
                            checked_type_has_references(&field.value_type, system.types, bounds)?;
                        let value = match &*field.value_type {
                            ValueType::Boolean => PackedValueType::Boolean,
                            ValueType::Float(float) if float.width() == IeeeWidth::Binary64 => {
                                PackedValueType::Binary64
                            }
                            _ => PackedValueType::Dynamic(field.value_type.clone()),
                        };
                        let packed = PackedField {
                            key: field.key.clone(),
                            optional: field.optional,
                            value,
                        };
                        variant_bits = variant_bits
                            .checked_add(packed.bit_len().ok_or_else(invalid)?)
                            .ok_or_else(invalid)?;
                        fields.push(packed);
                    }
                    variants.push(PackedObjectType {
                        identity: type_key.clone(),
                        fields,
                        bit_len: variant_bits,
                    });
                }
                let type_bits = bits_for_count(variants.len()).unwrap_or(0);
                let payload_bits = variants
                    .iter()
                    .map(|variant| variant.bit_len)
                    .max()
                    .unwrap_or(0);
                bit_len = bit_len
                    .checked_add(1)
                    .and_then(|value| value.checked_add(usize::from(type_bits)))
                    .and_then(|value| value.checked_add(payload_bits))
                    .ok_or_else(invalid)?;
                packed_objects.push(PackedObject {
                    key: object_name.clone(),
                    variants,
                    type_bits,
                    payload_bits,
                });
            }
            populations.push(PackedPopulation {
                key: population.key.clone(),
                objects: packed_objects,
            });
        }

        let mut object_count = 0usize;
        let mut field_count = 0usize;
        for population in &populations {
            for object in &population.objects {
                for variant in &object.variants {
                    let domain = system
                        .model
                        .reference_components(&variant.identity)
                        .ok_or_else(invalid)?;
                    let Some(root) = domain.1.root_types.first() else {
                        return Err(invalid());
                    };
                    object_count = object_count.checked_add(1).ok_or_else(invalid)?;
                    field_count = field_count
                        .checked_add(variant.fields.len())
                        .ok_or_else(invalid)?;
                    let _ = root;
                }
            }
        }
        let mut object_slots = HashMap::new();
        object_slots
            .try_reserve(object_count)
            .map_err(|_| allocation())?;
        let mut field_descriptors = Vec::new();
        field_descriptors
            .try_reserve_exact(field_count)
            .map_err(|_| allocation())?;
        let mut field_lookup = HashMap::new();
        field_lookup
            .try_reserve(field_count)
            .map_err(|_| allocation())?;
        let object_descriptor_count = populations
            .iter()
            .try_fold(0usize, |count, population| {
                count.checked_add(population.objects.len())
            })
            .ok_or_else(invalid)?;
        let mut object_descriptors = Vec::new();
        object_descriptors
            .try_reserve_exact(object_descriptor_count)
            .map_err(|_| allocation())?;
        let mut object_bit_offset = 0usize;
        for (population_index, population) in populations.iter().enumerate() {
            for (object_index, object) in population.objects.iter().enumerate() {
                let object_ordinal =
                    u32::try_from(object_descriptors.len()).map_err(|_| invalid())?;
                object_descriptors.push(PackedObjectDescriptor {
                    population: population_index,
                    object: object_index,
                    bit_offset: object_bit_offset,
                });
                for (variant_index, variant) in object.variants.iter().enumerate() {
                    let (effective, universe) = system
                        .model
                        .reference_components(&variant.identity)
                        .ok_or_else(invalid)?;
                    let root = universe.root_types.first().ok_or_else(invalid)?;
                    let original = root.original();
                    let object_identity = PackedObjectIdentity::from_domain(
                        &population.key,
                        &object.key,
                        effective,
                        original.package(),
                        original.node(),
                    );
                    if object_slots
                        .insert(
                            object_identity.clone(),
                            PackedObjectSlot {
                                population: population_index,
                                object: object_index,
                                ordinal: object_ordinal,
                            },
                        )
                        .is_some()
                    {
                        return Err(invalid());
                    }
                    let mut field_bit_offset = object_bit_offset
                        .checked_add(1)
                        .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                        .ok_or_else(invalid)?;
                    for (field_index, field) in variant.fields.iter().enumerate() {
                        let ordinal =
                            u32::try_from(field_descriptors.len()).map_err(|_| invalid())?;
                        let bit_len = field.bit_len().ok_or_else(invalid)?;
                        if field_lookup
                            .insert(
                                PackedFieldIdentity(object_identity.clone(), field.key.clone()),
                                ordinal,
                            )
                            .is_some()
                        {
                            return Err(invalid());
                        }
                        field_descriptors.push(PackedFieldDescriptor {
                            population: population_index,
                            object: object_index,
                            variant: variant_index,
                            field: field_index,
                            object_bit_offset,
                            bit_offset: field_bit_offset,
                            bit_len,
                        });
                        field_bit_offset =
                            field_bit_offset.checked_add(bit_len).ok_or_else(invalid)?;
                    }
                }
                object_bit_offset = object_bit_offset
                    .checked_add(1)
                    .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                    .and_then(|offset| offset.checked_add(object.payload_bits))
                    .ok_or_else(invalid)?;
            }
        }
        let row_bytes = packed_word_count(bit_len)
            .and_then(|words| words.checked_mul(8))
            .ok_or_else(invalid)?;
        let (row, payload_issuer) = PayloadIssuer::try_packed(row_bytes, bit_len)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
        let composites = CompositeMetadata::prepare(system, field_descriptors.len(), bounds)?;
        let mut enum_declarations = Vec::new();
        let mut reference_universes = Vec::new();
        for declared_fields in system.fields.values() {
            for field in declared_fields.iter() {
                checked_type_owner_facts(
                    &field.value_type,
                    system,
                    bounds,
                    &mut enum_declarations,
                    &mut reference_universes,
                )?;
            }
        }
        let mut enum_family_bytes = Vec::new();
        enum_family_bytes
            .try_reserve_exact(enum_declarations.len())
            .map_err(|_| allocation())?;
        for declaration in enum_declarations {
            enum_family_bytes.push((
                declaration.clone(),
                Self::node_identity_bytes(&declaration, bounds)?,
            ));
        }
        let schema = SharedArc::try_new(PackedSchema {
            populations,
            population_references: BTreeMap::new(),
            object_slots,
            object_descriptors,
            field_descriptors,
            field_lookup,
            composites: composites.descriptors,
            composite_node_bytes: composites.node_bytes,
            enum_family_bytes,
            reference_universes,
            composite_record_bases: composites.record_bases,
            row,
            payload_issuer,
            graph_component: None,
            bit_len,
            has_reference_fields,
            model_owner: Arc::clone(&system.observation_owner),
        })
        .map_err(|_| allocation())?;
        Ok(Self {
            schema,
            probe: None,
        })
    }

    fn row_error(
        error: fsl_eval_kernel::row_view::RowReadError,
    ) -> super::super::runtime_contract::RowLayoutError {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::RowReadError;
        let code = match error {
            RowReadError::InvalidSchema => RowLayoutErrorCode::InvalidSchema,
            RowReadError::InvalidLength | RowReadError::OutOfBounds => {
                RowLayoutErrorCode::InvalidLength
            }
            RowReadError::NonCanonicalPadding => RowLayoutErrorCode::NonCanonicalPadding,
            RowReadError::WrongSchema => RowLayoutErrorCode::WrongSchema,
        };
        RowLayoutError::new(code)
    }

    pub(super) fn node_identity_bytes(
        key: &filament_exact::NodeKey,
        bounds: &Bounds,
    ) -> Result<Vec<u8>, super::super::runtime_contract::RowLayoutError> {
        Self::node_identity_bytes_inner(key, bounds, None)
    }

    pub(super) fn node_identity_bytes_admitted(
        key: &filament_exact::NodeKey,
        bounds: &Bounds,
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<Vec<u8>, PackedLayoutEncodeError> {
        Self::node_identity_bytes_inner(key, bounds, Some(growth))
    }

    fn node_identity_bytes_inner(
        key: &filament_exact::NodeKey,
        bounds: &Bounds,
        mut growth: Option<&mut PayloadGrowth<'_, '_>>,
    ) -> Result<Vec<u8>, PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let fail = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        let pending_allocation = |count: usize| {
            count
                .checked_mul(std::mem::size_of::<filament_exact::NodeKeyView<'_>>())
                .map_or_else(
                    || RowLayoutError::new(RowLayoutErrorCode::InvalidLength),
                    Self::row_identity_allocation,
                )
        };
        let mut pending = Vec::new();
        let mut push = |pending: &mut Vec<_>, view| {
            if let Some(growth) = growth.as_deref_mut() {
                growth.reserve(pending, 1, 0)?;
            } else {
                pending
                    .try_reserve(1)
                    .map_err(|_| pending_allocation(pending.len() + 1))?;
            }
            pending.push(view);
            Ok::<(), PackedLayoutEncodeError>(())
        };
        push(&mut pending, key.view())?;
        let mut max_bytes = 0_u64;
        while let Some(view) = pending.pop() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            max_bytes = max_bytes
                .checked_add(128)
                .and_then(|size| {
                    size.checked_add(u64::try_from(view.package().len()).ok()?.checked_mul(6)?)
                })
                .ok_or_else(fail)?;
            for segment in view.path() {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                max_bytes = max_bytes.checked_add(8).ok_or_else(fail)?;
                if let filament_exact::PathSegmentView::Text(text) = segment {
                    max_bytes = max_bytes
                        .checked_add(
                            u64::try_from(text.len())
                                .ok()
                                .and_then(|size| size.checked_mul(6))
                                .ok_or_else(fail)?,
                        )
                        .ok_or_else(fail)?;
                } else if let filament_exact::PathSegmentView::Node(child) = segment {
                    push(&mut pending, child)?;
                }
            }
        }
        drop(pending);
        let mut bytes = Vec::new();
        let limits = filament_canonical::Limits::new(max_bytes);
        if let Some(growth) = growth {
            let maximum = usize::try_from(max_bytes).map_err(|_| fail())?;
            growth.reserve(&mut bytes, maximum, 0)?;
            let mut scratch = IdentityScratch {
                growth,
                bytes: bytes.capacity(),
                refusal: None,
            };
            let mut writer =
                filament_canonical::Writer::with_reservation(&mut bytes, limits, &mut scratch);
            let written = fsl_foundation::node_wire::encode_node_key(key, &mut writer)
                .and_then(|()| writer.finish());
            if let Some(refusal) = scratch.refusal {
                return Err(refusal);
            }
            written.map_err(Self::row_identity_encoding_error)?;
        } else {
            let mut writer = filament_canonical::Writer::new(&mut bytes, limits);
            fsl_foundation::node_wire::encode_node_key(key, &mut writer)
                .map_err(Self::row_identity_encoding_error)?;
            writer.finish().map_err(Self::row_identity_encoding_error)?;
        }
        bounds.poll().map_err(RowLayoutError::stopped)?;
        Ok(bytes)
    }

    fn row_identity_allocation(
        requested_bytes: usize,
    ) -> super::super::runtime_contract::RowLayoutError {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        RowLayoutError {
            code: RowLayoutErrorCode::Allocation,
            stop: Some(Stop::Physical(PhysicalStop::Allocation { requested_bytes })),
        }
    }

    fn row_identity_encoding_error(
        error: filament_canonical::Error,
    ) -> super::super::runtime_contract::RowLayoutError {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        match error {
            filament_canonical::Error::Allocation { requested } => {
                Self::row_identity_allocation(requested)
            }
            filament_canonical::Error::Limit(_) => {
                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
            }
            _ => RowLayoutError::new(RowLayoutErrorCode::InvalidSchema),
        }
    }

    fn model_universe_identity_bytes(
        identity: fsl_semantics::model::key::ModelNodeIdentity<'_>,
        key: &OriginalDeclarationKey,
        bounds: &Bounds,
    ) -> Result<Vec<u8>, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let max_bytes = key
            .package()
            .len()
            .checked_add(key.node().len())
            .and_then(|length| length.checked_mul(6))
            .and_then(|length| length.checked_add(128))
            .and_then(|length| u64::try_from(length).ok())
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let bytes =
            filament_canonical::to_vec(&identity, filament_canonical::Limits::new(max_bytes))
                .map_err(Self::row_identity_encoding_error)?;
        bounds.poll().map_err(RowLayoutError::stopped)?;
        Ok(bytes)
    }

    pub(super) fn reference_identity_bytes(
        reference: &ObjectReference,
        bounds: &Bounds,
    ) -> Result<Vec<u8>, super::super::runtime_contract::RowLayoutError> {
        Self::reference_identity_bytes_admitted(
            reference,
            bounds,
            &mut PayloadGrowth {
                base: 0,
                admit: &mut |_| Ok(()),
            },
        )
    }

    pub(super) fn reference_identity_bytes_admitted(
        reference: &ObjectReference,
        bounds: &Bounds,
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<Vec<u8>, PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        fn append(
            bytes: &mut Vec<u8>,
            value: &[u8],
            growth: &mut PayloadGrowth<'_, '_>,
        ) -> Result<(), RowLayoutError> {
            growth.reserve(bytes, value.len(), 0)?;
            bytes.extend_from_slice(value);
            Ok(())
        }

        fn sized(
            bytes: &mut Vec<u8>,
            value: &[u8],
            growth: &mut PayloadGrowth<'_, '_>,
        ) -> Result<(), RowLayoutError> {
            let length = u64::try_from(value.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
            append(bytes, &length.to_le_bytes(), growth)?;
            append(bytes, value, growth)
        }

        let mut bytes = Vec::new();
        sized(&mut bytes, reference.object().as_str().as_bytes(), growth)?;
        let universe = Self::node_identity_bytes_admitted(
            reference.universe().root_type(),
            bounds,
            &mut growth.nested(bytes.capacity()),
        )?;
        sized(
            &mut bytes,
            &universe,
            &mut growth.nested(universe.capacity()),
        )?;
        drop(universe);
        let object_type = reference.object_type();
        let original = object_type.original();
        sized(&mut bytes, original.package().as_bytes(), growth)?;
        sized(&mut bytes, original.node().as_bytes(), growth)?;
        let owner_count = u64::try_from(object_type.owner_chain().len())
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
        append(&mut bytes, &owner_count.to_le_bytes(), growth)?;
        for owner in object_type.owner_chain() {
            sized(&mut bytes, owner.package().as_bytes(), growth)?;
            sized(&mut bytes, owner.node().as_bytes(), growth)?;
        }
        Ok(bytes)
    }

    fn enum_family_bytes(&self, key: &filament_exact::NodeKey) -> Option<&[u8]> {
        self.schema
            .enum_family_bytes
            .iter()
            .find(|(candidate, _)| candidate == key)
            .map(|(_, bytes)| bytes.as_slice())
    }

    fn composite_node_bytes(&self, key: &filament_exact::NodeKey) -> Option<&[u8]> {
        self.schema
            .composite_node_bytes
            .iter()
            .find(|(candidate, _)| candidate == key)
            .map(|(_, bytes)| bytes.as_slice())
    }

    fn checked_composite_prefix<'a>(
        &self,
        body: &'a [u8],
        key: &filament_exact::NodeKey,
    ) -> Result<(usize, &'a [u8]), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let mut cursor = 0usize;
        let identity = Self::read_sized(body, &mut cursor)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
        if self.composite_node_bytes(key) != Some(identity) {
            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
        }
        Ok((cursor, identity))
    }

    #[cfg(test)]
    fn payload_for_value(
        &self,
        value: &Value,
        field_ordinal: u32,
        bounds: &Bounds,
    ) -> Result<Vec<u8>, super::super::runtime_contract::RowLayoutError> {
        self.payload_for_value_in_context(
            value,
            field_ordinal,
            bounds,
            false,
            &mut PayloadGrowth {
                base: 0,
                admit: &mut |_| Ok(()),
            },
        )
        .map(|encoded| encoded.bytes)
    }

    #[implements("FR-1097-AC-6", "FR-1097-AC-7")]
    #[cfg(test)]
    fn payload_for_typed_value(
        &self,
        value: &Value,
        value_type: &ValueType,
        field_ordinal: u32,
        bounds: &Bounds,
    ) -> Result<EncodedPayload, super::super::runtime_contract::RowLayoutError> {
        self.payload_for_typed_value_admitted(value, value_type, field_ordinal, bounds, &mut |_| {
            Ok(())
        })
    }

    fn payload_for_typed_value_admitted(
        &self,
        value: &Value,
        value_type: &ValueType,
        field_ordinal: u32,
        bounds: &Bounds,
        admit: &mut AdmitPayloadScratch<'_>,
    ) -> Result<EncodedPayload, PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        if !self
            .admits_row_value(value_type, value, bounds)
            .map_err(RowLayoutError::stopped)?
        {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
        }
        self.payload_for_value_in_context(
            value,
            field_ordinal,
            bounds,
            false,
            &mut PayloadGrowth { base: 0, admit },
        )
    }

    #[implements("FR-1097-AC-6", "FR-1097-AC-7")]
    fn admits_row_value(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
    ) -> Result<bool, Stop> {
        if value_type.admits(value, bounds)? {
            return Ok(true);
        }
        // Exact checks limits even when the effective type differs. Only the
        // model's prepared conformance relation can authorize that difference.
        Ok(match (value_type, value) {
            (ValueType::Reference(target), Value::Reference(reference)) => {
                self.schema.reference_universes.iter().any(|known| {
                    &known.declared == target && &known.target == reference.object_type()
                })
            }
            // Unlike options and collections, Exact recursively tests map entries
            // for exact membership. Keep the declared shape and cardinality, then
            // allow model conformance at each reference leaf.
            (ValueType::Map(expected), Value::Map(map)) if &**expected == map.map_type() => {
                let Ok(count) = u64::try_from(map.entries().len()) else {
                    return Ok(false);
                };
                if expected
                    .bound()
                    .is_some_and(|bound| bound.violation(count).is_some())
                {
                    return Ok(false);
                }
                for (key, mapped) in map.entries() {
                    if !self.admits_row_value(expected.key(), key, bounds)?
                        || !self.admits_row_value(expected.values(), mapped, bounds)?
                    {
                        return Ok(false);
                    }
                }
                true
            }
            _ => false,
        })
    }

    fn payload_for_value_in_context(
        &self,
        value: &Value,
        field_ordinal: u32,
        bounds: &Bounds,
        normalize_decimal: bool,
        growth: &mut PayloadGrowth<'_, '_>,
    ) -> Result<EncodedPayload, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        bounds.poll().map_err(RowLayoutError::stopped)?;

        fn check_text_bounds(bounds: &Bounds, text: &str) -> Result<(), RowLayoutError> {
            let limits = bounds.limits();
            let bytes = u64::try_from(text.len()).map_err(|_| {
                RowLayoutError::stopped(Stop::ValueLimit {
                    limit: filament_exact::LimitKind::TextInputBytes,
                    bound: limits.text_input_bytes,
                    needed: filament_exact::Needed::Unrepresentable,
                })
            })?;
            if bytes > limits.text_input_bytes {
                return Err(RowLayoutError::stopped(Stop::ValueLimit {
                    limit: filament_exact::LimitKind::TextInputBytes,
                    bound: limits.text_input_bytes,
                    needed: filament_exact::Needed::Exact(bytes),
                }));
            }
            Ok(())
        }

        fn integer(
            encoded: &mut EncodedPayload,
            value: &Integer,
            bounds: &Bounds,
            growth: &mut PayloadGrowth<'_, '_>,
        ) -> Result<(), RowLayoutError> {
            // A decimal digit needs at least three magnitude bits except
            // the leading digit. Allow one leading digit and one sign.
            let digits = usize::try_from(value.magnitude_bits().div_ceil(3))
                .unwrap_or(usize::MAX)
                .saturating_add(2);
            // Decimal conversion keeps a geometrically grown u32 chunk Vec
            // beside the spelling and copies the spelling to the output Vec.
            let chunks = digits.div_ceil(9).saturating_mul(2).max(4);
            let scratch = digits
                .saturating_mul(2)
                .saturating_add(chunks.saturating_mul(4));
            growth.charge(encoded.capacity_bytes().saturating_add(scratch))?;
            let mut spelling = Vec::new();
            value
                .write_canonical_decimal(&mut spelling, bounds)
                .map_err(|stop| match stop {
                    Stop::Physical(PhysicalStop::Allocation { .. }) => {
                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                    }
                    _ => RowLayoutError::stopped(stop),
                })?;
            encoded.sized(&spelling, &mut growth.nested(spelling.capacity()))
        }

        fn node(
            encoded: &mut EncodedPayload,
            key: &filament_exact::NodeKey,
            bounds: &Bounds,
            growth: &mut PayloadGrowth<'_, '_>,
        ) -> Result<(), RowLayoutError> {
            let identity = PackedLayout::node_identity_bytes_admitted(
                key,
                bounds,
                &mut growth.nested(encoded.capacity_bytes()),
            )?;
            encoded.sized(&identity, &mut growth.nested(identity.capacity()))
        }

        let mut encoded = EncodedPayload::default();
        encoded.append(&field_ordinal.to_le_bytes(), growth)?;
        match value {
            Value::Boolean(value) => {
                encoded.byte(1, growth)?;
                encoded.byte(u8::from(*value), growth)?;
            }
            Value::Float(value) => {
                encoded.byte(2, growth)?;
                match value.width() {
                    IeeeWidth::Binary32 => {
                        encoded.byte(4, growth)?;
                        let bits = u32::try_from(value.bits())
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                        encoded.append(&bits.to_le_bytes(), growth)?;
                    }
                    IeeeWidth::Binary64 => {
                        encoded.byte(8, growth)?;
                        encoded.append(&value.bits().to_le_bytes(), growth)?;
                    }
                }
            }
            Value::Integer(value) => {
                encoded.byte(3, growth)?;
                integer(&mut encoded, value, bounds, growth)?;
            }
            Value::Rational(value) => {
                encoded.byte(4, growth)?;
                integer(&mut encoded, value.numerator(), bounds, growth)?;
                integer(&mut encoded, value.denominator(), bounds, growth)?;
            }
            Value::Decimal(value) => {
                let representation = if normalize_decimal {
                    value.normalized()
                } else {
                    value.representation()
                };
                encoded.byte(5, growth)?;
                integer(&mut encoded, representation.coefficient(), bounds, growth)?;
                encoded.append(&representation.scale().to_le_bytes(), growth)?;
            }
            Value::Quantity(value) => {
                encoded.byte(6, growth)?;
                integer(&mut encoded, value.magnitude().numerator(), bounds, growth)?;
                integer(
                    &mut encoded,
                    value.magnitude().denominator(),
                    bounds,
                    growth,
                )?;
                // The checked dynamic descriptor owns the exact UnitId. The
                // type admission above has already matched the value's unit;
                // retaining it again in payload bytes would erase the typed
                // loan at read time and duplicate the same identity.
            }
            Value::Text(value) => {
                // Exact admission measures the source and normalized text separately.
                encoded.byte(7, growth)?;
                encoded.sized(value.retained().as_bytes(), growth)?;
            }
            Value::String(value) => {
                check_text_bounds(bounds, value.as_str())?;
                encoded.byte(8, growth)?;
                encoded.sized(value.as_str().as_bytes(), growth)?;
            }
            Value::Bytes(value) => {
                encoded.byte(18, growth)?;
                encoded.sized(value.as_slice(), growth)?;
            }
            Value::JsonObject(value) => {
                check_text_bounds(bounds, value.canonical_text())?;
                encoded.byte(19, growth)?;
                encoded.sized(value.canonical_text().as_bytes(), growth)?;
            }
            Value::ClockReference(value) => {
                growth.reserve(&mut encoded.clocks, 1, capacity_bytes(&encoded.bytes))?;
                encoded.clocks.push((0, value.universe().clone()));
                check_text_bounds(bounds, value.text())?;
                encoded.byte(20, growth)?;
                node(&mut encoded, value.universe().root_type(), bounds, growth)?;
                encoded.sized(value.text().as_bytes(), growth)?;
            }
            Value::Uuid(value) => {
                encoded.byte(9, growth)?;
                encoded.append(&value.octets(), growth)?;
            }
            Value::Timestamp(value) => {
                encoded.byte(10, growth)?;
                encoded.append(&value.nanoseconds().to_le_bytes(), growth)?;
            }
            Value::Enum(value) => {
                encoded.byte(11, growth)?;
                encoded.append(&value.rank().to_le_bytes(), growth)?;
                let family = self
                    .enum_family_bytes(value.variant().owner())
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                encoded.sized(&family, growth)?;
                encoded.sized(value.variant().case().as_bytes(), growth)?;
            }
            Value::Reference(value) => {
                encoded.byte(12, growth)?;
                let identity = Self::reference_identity_bytes_admitted(
                    value,
                    bounds,
                    &mut growth.nested(encoded.capacity_bytes()),
                )?;
                encoded.append(&identity, &mut growth.nested(identity.capacity()))?;
            }
            Value::Option(value) => {
                encoded.byte(13, growth)?;
                match value.payload() {
                    Some(payload) => {
                        encoded.byte(1, growth)?;
                        let nested = self.payload_for_value_in_context(
                            payload,
                            field_ordinal,
                            bounds,
                            normalize_decimal,
                            &mut growth.nested(encoded.capacity_bytes()),
                        )?;
                        encoded.append_child(nested, growth)?;
                    }
                    None => encoded.byte(0, growth)?,
                }
            }
            Value::Composite(value) => {
                let shape = self
                    .composite_shape(value.declaration())
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                match shape {
                    PackedCompositeShape::Record(fields) => {
                        if fields.len() != value.slots().len() {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                        }
                        for (field, slot) in fields.iter().zip(value.slots()) {
                            if field.presence() == filament_exact::Presence::Required
                                && !matches!(slot, FieldValue::Present(_))
                            {
                                return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                            }
                        }
                        encoded.byte(14, growth)?;
                        node(&mut encoded, value.declaration(), bounds, growth)?;
                        let count = u64::try_from(value.slots().len())
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                        encoded.append(&count.to_le_bytes(), growth)?;
                        for slot in value.slots() {
                            match slot {
                                FieldValue::Absent => encoded.byte(0, growth)?,
                                FieldValue::Null => encoded.byte(1, growth)?,
                                FieldValue::Present(payload) => {
                                    encoded.byte(2, growth)?;
                                    let nested = self.payload_for_value_in_context(
                                        payload,
                                        field_ordinal,
                                        bounds,
                                        normalize_decimal,
                                        &mut growth.nested(encoded.capacity_bytes()),
                                    )?;
                                    encoded.append_child(nested, growth)?;
                                }
                            }
                        }
                    }
                    PackedCompositeShape::Tuple(fields) => {
                        if fields.len() != value.slots().len()
                            || value
                                .slots()
                                .iter()
                                .any(|slot| !matches!(slot, FieldValue::Present(_)))
                        {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                        }
                        encoded.byte(17, growth)?;
                        node(&mut encoded, value.declaration(), bounds, growth)?;
                        let count = u64::try_from(value.slots().len())
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                        encoded.append(&count.to_le_bytes(), growth)?;
                        for slot in value.slots() {
                            match slot {
                                FieldValue::Present(payload) => {
                                    encoded.byte(2, growth)?;
                                    let nested = self.payload_for_value_in_context(
                                        payload,
                                        field_ordinal,
                                        bounds,
                                        normalize_decimal,
                                        &mut growth.nested(encoded.capacity_bytes()),
                                    )?;
                                    encoded.append_child(nested, growth)?;
                                }
                                FieldValue::Absent | FieldValue::Null => {
                                    return Err(RowLayoutError::new(
                                        RowLayoutErrorCode::InvalidSchema,
                                    ));
                                }
                            }
                        }
                    }
                    PackedCompositeShape::Union(_) => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                }
            }
            Value::Union(value) => {
                encoded.byte(15, growth)?;
                node(&mut encoded, value.declaration(), bounds, growth)?;
                let shape = self
                    .composite_shape(value.declaration())
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let PackedCompositeShape::Union(members) = shape else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let member_ordinal = members
                    .iter()
                    .position(|member| member.identifier() == value.member().identifier())
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if members[member_ordinal].positions().len() != value.payload().len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let member_ordinal = u64::try_from(member_ordinal)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                encoded.append(&member_ordinal.to_le_bytes(), growth)?;
                let count = u64::try_from(value.payload().len())
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                encoded.append(&count.to_le_bytes(), growth)?;
                for payload in value.payload() {
                    let nested = self.payload_for_value_in_context(
                        payload,
                        field_ordinal,
                        bounds,
                        normalize_decimal,
                        &mut growth.nested(encoded.capacity_bytes()),
                    )?;
                    encoded.append_child(nested, growth)?;
                }
            }
            Value::Collection(value) => {
                encoded.byte(16, growth)?;
                let kind = value.collection_type().kind();
                encoded.byte(
                    match kind {
                        CollectionKind::Sequence => 0,
                        CollectionKind::Set => 1,
                        CollectionKind::OrderedSet => 2,
                        CollectionKind::Bag => 3,
                    },
                    growth,
                )?;
                let count = u64::try_from(value.elements().len())
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                if let Some(bound) = value.collection_type().bound() {
                    if count < bound.minimum() || count > bound.maximum() {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                }
                encoded.append(&count.to_le_bytes(), growth)?;
                // The ordinary canonical key normalizes unordered element values.
                let normalize_elements = normalize_decimal || !kind.is_ordered();
                for element in value.elements() {
                    let nested = self.payload_for_value_in_context(
                        element,
                        field_ordinal,
                        bounds,
                        normalize_elements,
                        &mut growth.nested(encoded.capacity_bytes()),
                    )?;
                    encoded.append_child(nested, growth)?;
                }
            }
            Value::Map(value) => {
                encoded.byte(21, growth)?;
                let entries = value.entries();
                if let Some(bound) = value.map_type().bound() {
                    let count = u64::try_from(entries.len())
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    if count < bound.minimum() || count > bound.maximum() {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                }
                let mut order: Vec<usize> = Vec::new();
                growth.reserve(&mut order, entries.len(), encoded.capacity_bytes())?;
                for index in 0..entries.len() {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    let key = &entries[index].0;
                    let mut position = order.len();
                    for (candidate_position, candidate) in order.iter().copied().enumerate() {
                        let ordering =
                            Self::compare_map_keys_exact(key, &entries[candidate].0, bounds)?;
                        if ordering == Ordering::Equal {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                        }
                        if ordering == Ordering::Less {
                            position = candidate_position;
                            break;
                        }
                    }
                    order.insert(position, index);
                }
                let mut ordered_growth = growth.nested(capacity_bytes(&order));
                let growth = &mut ordered_growth;
                let count = u64::try_from(order.len())
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                encoded.append(&count.to_le_bytes(), growth)?;
                for index in order {
                    let (key, value) = &entries[index];
                    let key = self.payload_for_value_in_context(
                        key,
                        field_ordinal,
                        bounds,
                        true,
                        &mut growth.nested(encoded.capacity_bytes()),
                    )?;
                    encoded.append_child(key, growth)?;
                    let value = self.payload_for_value_in_context(
                        value,
                        field_ordinal,
                        bounds,
                        normalize_decimal,
                        &mut growth.nested(encoded.capacity_bytes()),
                    )?;
                    encoded.append_child(value, growth)?;
                }
            }
            Value::UnavailableSequenceOccurrence => {
                return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
            }
            Value::Population(_) => {
                return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
            }
        }
        Ok(encoded)
    }

    fn read_u64(bytes: &[u8], cursor: &mut usize) -> Option<u64> {
        let end = cursor.checked_add(8)?;
        let value = u64::from_le_bytes(bytes.get(*cursor..end)?.try_into().ok()?);
        *cursor = end;
        Some(value)
    }

    fn read_sized<'a>(bytes: &'a [u8], cursor: &mut usize) -> Option<&'a [u8]> {
        let length = usize::try_from(Self::read_u64(bytes, cursor)?).ok()?;
        let end = cursor.checked_add(length)?;
        let value = bytes.get(*cursor..end)?;
        *cursor = end;
        Some(value)
    }

    fn node_end(bytes: &[u8], start: usize) -> Option<usize> {
        let mut cursor = start;
        let identity = Self::read_sized(bytes, &mut cursor)?;
        if identity.is_empty() {
            return None;
        }
        Some(cursor)
    }

    #[implements("FR-1097-AC-7")]
    fn read_reference_payload<'a>(
        &'a self,
        body: &'a [u8],
        target: &EffectiveId,
    ) -> Option<RowReference<'a>> {
        let mut cursor = 0usize;
        let object = std::str::from_utf8(Self::read_sized(body, &mut cursor)?).ok()?;
        if object.is_empty() {
            return None;
        }
        let universe = Self::read_sized(body, &mut cursor)?;
        let known = self
            .schema
            .reference_universes
            .iter()
            .filter(|known| &known.declared == target && known.bytes.as_slice() == universe)
            .find_map(|known| {
                let mut cursor = cursor;
                let package = Self::read_sized(body, &mut cursor)?;
                let node = Self::read_sized(body, &mut cursor)?;
                let original = known.target.original();
                if package != original.package().as_bytes() || node != original.node().as_bytes() {
                    return None;
                }
                let owner_count = usize::try_from(Self::read_u64(body, &mut cursor)?).ok()?;
                if owner_count != known.target.owner_chain().len() {
                    return None;
                }
                for owner in known.target.owner_chain() {
                    let package = Self::read_sized(body, &mut cursor)?;
                    let node = Self::read_sized(body, &mut cursor)?;
                    if package != owner.package().as_bytes() || node != owner.node().as_bytes() {
                        return None;
                    }
                }
                if cursor != body.len() {
                    return None;
                }
                Some(known)
            })?;
        let universe = known.root.borrow()?;
        Some(
            self.schema
                .payload_issuer
                .reference(object, &known.target, universe, body),
        )
    }

    fn composite_shape(&self, key: &filament_exact::NodeKey) -> Option<&PackedCompositeShape> {
        // Keys were prepared in the immutable environment's declaration order.
        // Use the borrowed keys here so a read never clones a declaration key.
        let environment = self.schema.composites.environment()?;
        self.schema
            .composite_node_bytes
            .iter()
            .zip(environment.composites())
            .find(|((candidate, _), _)| candidate == key)
            .map(|(_, declaration)| declaration.shape())
    }

    fn compare_map_keys_exact(
        left: &Value,
        right: &Value,
        bounds: &Bounds,
    ) -> Result<Ordering, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        filament_exact::compare_keys_bounded(left, right, bounds)
            .map_err(|stop| match stop {
                Stop::Physical(PhysicalStop::Allocation { .. }) => {
                    RowLayoutError::new(RowLayoutErrorCode::Allocation)
                }
                other => RowLayoutError::stopped(other),
            })?
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))
    }

    fn payload_value<'a>(
        &'a self,
        loans: ClockLoans<'a>,
        payload: &'a [u8],
        expected: &'a ValueType,
    ) -> Result<
        fsl_eval_kernel::row_view::ValueRef<'a>,
        super::super::runtime_contract::RowLayoutError,
    > {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::ValueRef;
        let fail = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        let body = payload.get(4..).ok_or_else(fail)?;
        let (tag, body) = body.split_first().ok_or_else(fail)?;
        match (*tag, expected) {
            (22, ValueType::Option(_)) if body.is_empty() => Ok(ValueRef::Null),
            (1, ValueType::Boolean) => match body.first() {
                Some(0) if body.len() == 1 => Ok(ValueRef::Bool(false)),
                Some(1) if body.len() == 1 => Ok(ValueRef::Bool(true)),
                _ => Err(fail()),
            },
            (2, ValueType::Float(float)) if float.width() == IeeeWidth::Binary32 => {
                let width = *body.first().ok_or_else(fail)?;
                if width != 4 {
                    return Err(fail());
                }
                let bits: [u8; 4] = body
                    .get(1..5)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                if body.len() != 5 {
                    return Err(fail());
                }
                Ok(ValueRef::Binary32Bits(u32::from_le_bytes(bits)))
            }
            (2, ValueType::Float(float)) if float.width() == IeeeWidth::Binary64 => {
                let width = *body.first().ok_or_else(fail)?;
                if width != 8 {
                    return Err(fail());
                }
                let bits: [u8; 8] = body
                    .get(1..9)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                if body.len() != 9 {
                    return Err(fail());
                }
                Ok(ValueRef::Binary64Bits(u64::from_le_bytes(bits)))
            }
            (3, ValueType::Integer | ValueType::Int(_)) => {
                let mut cursor = 0usize;
                let integer = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let spelling = std::str::from_utf8(integer).map_err(|_| fail())?;
                if !canonical_integer_spelling(spelling) {
                    return Err(fail());
                }
                // Exact checked the interval under the writer’s bounds before publication.
                // Reconstructing an arbitrary-precision integer here would allocate on read.
                Ok(ValueRef::Integer(integer))
            }
            (4, ValueType::Rational(_)) => {
                let mut cursor = 0usize;
                let numerator = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                let denominator = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                Ok(ValueRef::Rational {
                    numerator,
                    denominator,
                })
            }
            (5, ValueType::Decimal(_)) => {
                let mut cursor = 0usize;
                let coefficient = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                let scale: [u8; 4] = body
                    .get(cursor..cursor.checked_add(4).ok_or_else(fail)?)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                cursor = cursor.checked_add(4).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let scale = u32::from_le_bytes(scale);
                Ok(ValueRef::Decimal { coefficient, scale })
            }
            (
                6,
                ValueType::Quantity(_)
                | ValueType::BoundedQuantity(_)
                | ValueType::CarriedQuantity(_),
            ) => {
                let mut cursor = 0usize;
                let numerator = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                let denominator = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let unit_identity = match expected {
                    ValueType::Quantity(unit) => unit,
                    ValueType::BoundedQuantity(quantity) => quantity.unit(),
                    ValueType::CarriedQuantity(quantity) => quantity.unit(),
                    _ => return Err(fail()),
                };
                Ok(ValueRef::Quantity {
                    numerator,
                    denominator,
                    unit_identity,
                })
            }
            (7, ValueType::Text(_)) | (8, ValueType::String) => {
                let mut cursor = 0usize;
                let text = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let text = std::str::from_utf8(text).map_err(|_| fail())?;
                if *tag == 7 {
                    Ok(ValueRef::Text(text))
                } else {
                    Ok(ValueRef::String(text))
                }
            }
            (9, ValueType::Uuid) => {
                if body.len() != 16 {
                    return Err(fail());
                }
                let uuid = body
                    .get(..16)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                Ok(ValueRef::Uuid(uuid))
            }
            (10, ValueType::Timestamp) => {
                if body.len() != 16 {
                    return Err(fail());
                }
                let timestamp = body
                    .get(..16)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                Ok(ValueRef::Timestamp(i128::from_le_bytes(timestamp)))
            }
            (11, ValueType::Enum(shape)) => {
                let ordinal: [u8; 4] = body
                    .get(..4)
                    .ok_or_else(fail)?
                    .try_into()
                    .map_err(|_| fail())?;
                let mut cursor = 4usize;
                let family = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                let case = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let mut variants = shape.variants();
                let Some(first) = variants.next() else {
                    return Err(fail());
                };
                let owner = first.owner();
                let count = u32::try_from(shape.variants().count()).map_err(|_| fail())?;
                let ordinal_value = u32::from_le_bytes(ordinal);
                if variants.any(|variant| variant.owner() != owner)
                    || self.enum_family_bytes(owner) != Some(family)
                    || ordinal_value >= count
                    || shape
                        .variants()
                        .nth(ordinal_value as usize)
                        .is_none_or(|variant| variant.case().as_bytes() != case)
                {
                    return Err(fail());
                }
                Ok(ValueRef::Enumeration {
                    family,
                    ordinal: u128::from(ordinal_value),
                })
            }
            (12, ValueType::Reference(target)) => self
                .read_reference_payload(body, target)
                .map(ValueRef::Reference)
                .ok_or_else(fail),
            (13, ValueType::Option(_)) => match body.first() {
                Some(0) if body.len() == 1 => Ok(ValueRef::Optional { has_value: false }),
                Some(1) => {
                    let length: [u8; 8] = body
                        .get(1..9)
                        .ok_or_else(fail)?
                        .try_into()
                        .map_err(|_| fail())?;
                    let length = usize::try_from(u64::from_le_bytes(length)).map_err(|_| fail())?;
                    body.get(9..9usize.checked_add(length).ok_or_else(fail)?)
                        .ok_or_else(fail)?;
                    if 9usize.checked_add(length).ok_or_else(fail)? != body.len() {
                        return Err(fail());
                    }
                    Ok(ValueRef::Optional { has_value: true })
                }
                _ => Err(fail()),
            },
            (14, ValueType::Composite(key)) => {
                let PackedCompositeShape::Record(_) = self.composite_shape(key).ok_or_else(fail)?
                else {
                    return Err(fail());
                };
                let (_, declaration) = self.checked_composite_prefix(body, key)?;
                Ok(ValueRef::Record { declaration })
            }
            (15, ValueType::Composite(key)) => {
                let PackedCompositeShape::Union(_) = self.composite_shape(key).ok_or_else(fail)?
                else {
                    return Err(fail());
                };
                let (declaration_end, declaration) = self.checked_composite_prefix(body, key)?;
                let mut cursor = declaration_end;
                let member = u128::from(Self::read_u64(body, &mut cursor).ok_or_else(fail)?);
                body.get(cursor..).ok_or_else(fail)?;
                Ok(ValueRef::Union {
                    declaration,
                    member,
                })
            }
            (17, ValueType::Composite(key)) => {
                let PackedCompositeShape::Tuple(_) = self.composite_shape(key).ok_or_else(fail)?
                else {
                    return Err(fail());
                };
                let (_, declaration) = self.checked_composite_prefix(body, key)?;
                Ok(ValueRef::Tuple { declaration })
            }
            (16, ValueType::Collection(collection)) => {
                let kind = *body.first().ok_or_else(fail)?;
                let nested = body.get(1..).ok_or_else(fail)?;
                let expected_kind = match (kind, collection.kind()) {
                    (0, CollectionKind::Sequence) => CollectionKind::Sequence,
                    (1, CollectionKind::Set) => CollectionKind::Set,
                    (2, CollectionKind::OrderedSet) => CollectionKind::OrderedSet,
                    (3, CollectionKind::Bag) => CollectionKind::Bag,
                    _ => return Err(fail()),
                };
                let mut cursor = 0usize;
                let count = Self::read_u64(nested, &mut cursor).ok_or_else(fail)?;
                Ok(ValueRef::Collection {
                    kind: expected_kind,
                    length: count,
                })
            }
            (18, ValueType::Bytes) => {
                let mut cursor = 0usize;
                let bytes = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                Ok(ValueRef::Bytes(bytes))
            }
            (19, ValueType::JsonObject) => {
                let mut cursor = 0usize;
                let json = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                Ok(ValueRef::JsonObject(json))
            }
            (20, ValueType::ClockReference) => {
                let end = Self::node_end(body, 0).ok_or_else(fail)?;
                let mut cursor = end;
                let text = Self::read_sized(body, &mut cursor).ok_or_else(fail)?;
                if cursor != body.len() {
                    return Err(fail());
                }
                let text = std::str::from_utf8(text).map_err(|_| fail())?;
                Ok(ValueRef::ClockReference {
                    universe: loans
                        .resolve(payload, Self::read_sized(body, &mut 0).ok_or_else(fail)?)
                        .ok_or_else(fail)?,
                    text,
                })
            }
            (21, ValueType::Map(_)) => {
                let count = Self::read_u64(body, &mut 0usize).ok_or_else(fail)?;
                Ok(ValueRef::Map { length: count })
            }
            _ => Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain)),
        }
    }

    fn visit_payload_children<'a>(
        &'a self,
        loans: ClockLoans<'a>,
        value: fsl_eval_kernel::row_view::ValueRef<'a>,
        encoded: &'a [u8],
        expected: &'a ValueType,
        path: &[fsl_eval_kernel::row_view::ValueSelector],
        visit: &mut impl FnMut(
            fsl_eval_kernel::row_view::ValueChild<'a>,
        ) -> Result<(), super::super::runtime_contract::RowLayoutError>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::{ValueChild, ValueRef, ValueSelector};
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidPath);
        if matches!(value, ValueRef::Absent | ValueRef::Null) {
            return if path.is_empty() {
                Ok(())
            } else {
                Err(invalid())
            };
        }
        let body = encoded
            .get(4..)
            .and_then(|tagged| tagged.get(1..))
            .ok_or_else(invalid)?;
        match (value, expected) {
            (ValueRef::Absent, ValueType::Option(_)) if path.is_empty() => Ok(()),
            (ValueRef::Absent, ValueType::Option(_)) => Err(invalid()),
            (ValueRef::Null, _) if path.is_empty() => Ok(()),
            (ValueRef::Null, _) => Err(invalid()),
            (ValueRef::Optional { has_value: false }, ValueType::Option(_)) if path.is_empty() => {
                Ok(())
            }
            (ValueRef::Optional { has_value: false }, ValueType::Option(_)) => Err(invalid()),
            (ValueRef::Optional { has_value: true }, ValueType::Option(inner)) => {
                let mut cursor = 1usize;
                let payload = Self::read_sized(body, &mut cursor).ok_or_else(invalid)?;
                if cursor != body.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let child = self.payload_value(loans, payload, inner.payload())?;
                let selector = ValueSelector::Payload;
                if path.is_empty() {
                    self.validate_payload_tree(loans, payload, inner.payload())?;
                    visit(ValueChild {
                        selector,
                        value: child,
                        member: None,
                        multiplicity: None,
                    })
                } else if path.first() == Some(&selector) {
                    self.visit_payload_children(
                        loans,
                        child,
                        payload,
                        inner.payload(),
                        &path[1..],
                        visit,
                    )
                } else {
                    Err(invalid())
                }
            }
            (ValueRef::Record { declaration }, ValueType::Composite(key)) => {
                let (declaration_end, actual_declaration) =
                    self.checked_composite_prefix(body, key)?;
                if actual_declaration != declaration {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let bytes = body.get(declaration_end..).ok_or_else(invalid)?;
                if self.composite_node_bytes(key) != Some(declaration) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let Some(PackedCompositeShape::Record(fields)) = self.composite_shape(key) else {
                    return Err(invalid());
                };
                let mut cursor = 0usize;
                let count =
                    usize::try_from(Self::read_u64(bytes, &mut cursor).ok_or_else(invalid)?)
                        .map_err(|_| invalid())?;
                if count != fields.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let base = *self
                    .schema
                    .composite_record_bases
                    .get(key)
                    .ok_or_else(invalid)?;
                for (index, field) in fields.iter().enumerate() {
                    let state = *bytes.get(cursor).ok_or_else(invalid)?;
                    cursor = cursor.checked_add(1).ok_or_else(invalid)?;
                    let (child, child_encoded) = match state {
                        0 if field.presence() == filament_exact::Presence::Optional => {
                            (ValueRef::Absent, &[][..])
                        }
                        1 => (ValueRef::Null, &[][..]),
                        2 => {
                            let nested =
                                Self::read_sized(bytes, &mut cursor).ok_or_else(invalid)?;
                            self.validate_payload_tree(loans, nested, field.value_type())?;
                            (
                                self.payload_value(loans, nested, field.value_type())?,
                                nested,
                            )
                        }
                        _ => return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)),
                    };
                    let ordinal = base
                        .checked_add(u32::try_from(index).map_err(|_| invalid())?)
                        .ok_or_else(invalid)?;
                    let selector = ValueSelector::Field(self.schema.row.field_id(ordinal));
                    if path.is_empty() {
                        visit(ValueChild {
                            selector,
                            value: child,
                            member: Some(field),
                            multiplicity: None,
                        })?;
                    } else if path.first() == Some(&selector) {
                        self.visit_payload_children(
                            loans,
                            child,
                            child_encoded,
                            field.value_type(),
                            &path[1..],
                            visit,
                        )?;
                    }
                }
                if cursor != bytes.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !path.is_empty() {
                    let Some(ValueSelector::Field(field)) = path.first() else {
                        return Err(invalid());
                    };
                    if usize::try_from(field.ordinal().checked_sub(base).ok_or_else(invalid)?)
                        .ok()
                        .map_or(true, |index| index >= fields.len())
                    {
                        return Err(invalid());
                    }
                }
                Ok(())
            }
            (ValueRef::Tuple { declaration }, ValueType::Composite(key)) => {
                let (declaration_end, actual_declaration) =
                    self.checked_composite_prefix(body, key)?;
                if actual_declaration != declaration {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let bytes = body.get(declaration_end..).ok_or_else(invalid)?;
                if self.composite_node_bytes(key) != Some(declaration) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let Some(PackedCompositeShape::Tuple(fields)) = self.composite_shape(key) else {
                    return Err(invalid());
                };
                let mut cursor = 0usize;
                let count =
                    usize::try_from(Self::read_u64(bytes, &mut cursor).ok_or_else(invalid)?)
                        .map_err(|_| invalid())?;
                if count != fields.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                for (index, expected) in fields.iter().enumerate() {
                    if bytes.get(cursor) != Some(&2) {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                    cursor = cursor.checked_add(1).ok_or_else(invalid)?;
                    let nested = Self::read_sized(bytes, &mut cursor).ok_or_else(invalid)?;
                    self.validate_payload_tree(loans, nested, expected)?;
                    let child = self.payload_value(loans, nested, expected)?;
                    let selector =
                        ValueSelector::Element(u64::try_from(index).map_err(|_| invalid())?);
                    if path.is_empty() {
                        visit(ValueChild {
                            selector,
                            value: child,
                            member: None,
                            multiplicity: None,
                        })?;
                    } else if path.first() == Some(&selector) {
                        self.visit_payload_children(
                            loans,
                            child,
                            nested,
                            expected,
                            &path[1..],
                            visit,
                        )?;
                    }
                }
                if cursor != bytes.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !path.is_empty()
                    && !matches!(path.first(), Some(ValueSelector::Element(index)) if usize::try_from(*index).ok().is_some_and(|index| index < count))
                {
                    return Err(invalid());
                }
                Ok(())
            }
            (
                ValueRef::Union {
                    declaration,
                    member,
                },
                ValueType::Composite(key),
            ) => {
                let (declaration_end, actual_declaration) =
                    self.checked_composite_prefix(body, key)?;
                if actual_declaration != declaration {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let mut member_cursor = declaration_end;
                let stored_member =
                    u128::from(Self::read_u64(body, &mut member_cursor).ok_or_else(invalid)?);
                if stored_member != member {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let payload = body.get(member_cursor..).ok_or_else(invalid)?;
                if self.composite_node_bytes(key) != Some(declaration) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let Some(PackedCompositeShape::Union(members)) = self.composite_shape(key) else {
                    return Err(invalid());
                };
                let member = usize::try_from(member).map_err(|_| invalid())?;
                let declaration = members.get(member).ok_or_else(invalid)?;
                let positions = declaration.positions();
                let mut cursor = 0usize;
                let count =
                    usize::try_from(Self::read_u64(payload, &mut cursor).ok_or_else(invalid)?)
                        .map_err(|_| invalid())?;
                if count != positions.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                for (index, expected) in positions.iter().enumerate() {
                    let nested = Self::read_sized(payload, &mut cursor).ok_or_else(invalid)?;
                    self.validate_payload_tree(loans, nested, expected)?;
                    let child = self.payload_value(loans, nested, expected)?;
                    let selector =
                        ValueSelector::Element(u64::try_from(index).map_err(|_| invalid())?);
                    if path.is_empty() {
                        visit(ValueChild {
                            selector,
                            value: child,
                            member: None,
                            multiplicity: None,
                        })?;
                    } else if path.first() == Some(&selector) {
                        self.visit_payload_children(
                            loans,
                            child,
                            nested,
                            expected,
                            &path[1..],
                            visit,
                        )?;
                    }
                }
                if cursor != payload.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !path.is_empty()
                    && !matches!(path.first(), Some(ValueSelector::Element(index)) if usize::try_from(*index).ok().is_some_and(|index| index < count))
                {
                    return Err(invalid());
                }
                Ok(())
            }
            (ValueRef::Map { length }, ValueType::Map(map)) => {
                let bytes = body;
                let mut cursor = 0usize;
                let count =
                    usize::try_from(Self::read_u64(bytes, &mut cursor).ok_or_else(invalid)?)
                        .map_err(|_| invalid())?;
                if u64::try_from(count).map_err(|_| invalid())? != length {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if let Some(bound) = map.bound() {
                    let count = u64::try_from(count).map_err(|_| invalid())?;
                    if count < bound.minimum() || count > bound.maximum() {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                }
                for ordinal in 0..count {
                    let key_bytes = Self::read_sized(bytes, &mut cursor).ok_or_else(invalid)?;
                    let value_bytes = Self::read_sized(bytes, &mut cursor).ok_or_else(invalid)?;
                    let key = self.payload_value(loans, key_bytes, map.key())?;
                    let value = self.payload_value(loans, value_bytes, map.values())?;
                    self.validate_payload_tree(loans, key_bytes, map.key())?;
                    self.validate_payload_tree(loans, value_bytes, map.values())?;
                    let index = u64::try_from(ordinal).map_err(|_| invalid())?;
                    let key_selector = ValueSelector::Key(index);
                    let value_selector = ValueSelector::Mapped(index);
                    if path.is_empty() {
                        visit(ValueChild {
                            selector: key_selector,
                            value: key,
                            member: None,
                            multiplicity: None,
                        })?;
                        visit(ValueChild {
                            selector: value_selector,
                            value,
                            member: None,
                            multiplicity: None,
                        })?;
                    } else if path.first() == Some(&key_selector) {
                        self.visit_payload_children(
                            loans,
                            key,
                            key_bytes,
                            map.key(),
                            &path[1..],
                            visit,
                        )?;
                    } else if path.first() == Some(&value_selector) {
                        self.visit_payload_children(
                            loans,
                            value,
                            value_bytes,
                            map.values(),
                            &path[1..],
                            visit,
                        )?;
                    }
                }
                if cursor != bytes.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !path.is_empty()
                    && !matches!(path.first(), Some(ValueSelector::Key(index) | ValueSelector::Mapped(index)) if usize::try_from(*index).ok().is_some_and(|index| index < count))
                {
                    return Err(invalid());
                }
                Ok(())
            }
            (ValueRef::Collection { kind, length }, ValueType::Collection(collection)) => {
                let (kind_code, bytes) = body.split_first().ok_or_else(invalid)?;
                let stored_kind = match kind_code {
                    0 => CollectionKind::Sequence,
                    1 => CollectionKind::Set,
                    2 => CollectionKind::OrderedSet,
                    3 => CollectionKind::Bag,
                    _ => return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)),
                };
                if kind != collection.kind() || kind != stored_kind {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                let count_bytes: [u8; 8] = bytes
                    .get(..8)
                    .ok_or_else(invalid)?
                    .try_into()
                    .map_err(|_| invalid())?;
                let count =
                    usize::try_from(u64::from_le_bytes(count_bytes)).map_err(|_| invalid())?;
                if u64::try_from(count).map_err(|_| invalid())? != length {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if let Some(bound) = collection.bound() {
                    let count = u64::try_from(count).map_err(|_| invalid())?;
                    if count < bound.minimum() || count > bound.maximum() {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                    }
                }
                let mut cursor = 8usize;
                let mut ordinal = 0usize;
                let mut selected = path.is_empty();
                while ordinal < count {
                    let length_bytes: [u8; 8] = bytes
                        .get(cursor..cursor.checked_add(8).ok_or_else(invalid)?)
                        .ok_or_else(invalid)?
                        .try_into()
                        .map_err(|_| invalid())?;
                    cursor = cursor.checked_add(8).ok_or_else(invalid)?;
                    let length =
                        usize::try_from(u64::from_le_bytes(length_bytes)).map_err(|_| invalid())?;
                    let end = cursor.checked_add(length).ok_or_else(invalid)?;
                    let nested = bytes.get(cursor..end).ok_or_else(invalid)?;
                    let child = self.payload_value(loans, nested, collection.element())?;
                    self.validate_payload_tree(loans, nested, collection.element())?;
                    let selector =
                        ValueSelector::Element(u64::try_from(ordinal).map_err(|_| invalid())?);
                    let mut multiplicity = 1u64;
                    let mut next = end;
                    let mut next_ordinal = ordinal + 1;
                    if collection.kind() == CollectionKind::Bag {
                        while next_ordinal < count {
                            let length_bytes: [u8; 8] = bytes
                                .get(next..next.checked_add(8).ok_or_else(invalid)?)
                                .ok_or_else(invalid)?
                                .try_into()
                                .map_err(|_| invalid())?;
                            let next_length = usize::try_from(u64::from_le_bytes(length_bytes))
                                .map_err(|_| invalid())?;
                            let next_start = next.checked_add(8).ok_or_else(invalid)?;
                            let next_end =
                                next_start.checked_add(next_length).ok_or_else(invalid)?;
                            if bytes.get(next_start..next_end).ok_or_else(invalid)? != nested {
                                break;
                            }
                            multiplicity = multiplicity.checked_add(1).ok_or_else(invalid)?;
                            next = next_end;
                            next_ordinal += 1;
                        }
                    }
                    let child_multiplicity = if collection.kind() == CollectionKind::Bag {
                        Some(std::num::NonZeroU64::new(multiplicity).ok_or_else(invalid)?)
                    } else {
                        None
                    };
                    if path.is_empty() {
                        visit(ValueChild {
                            selector,
                            value: child,
                            member: None,
                            multiplicity: child_multiplicity,
                        })?;
                    } else if path.first() == Some(&selector) {
                        selected = true;
                        self.visit_payload_children(
                            loans,
                            child,
                            nested,
                            collection.element(),
                            &path[1..],
                            visit,
                        )?;
                    }
                    cursor = next;
                    ordinal = next_ordinal;
                }
                if cursor != bytes.len() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                }
                if !selected {
                    return Err(invalid());
                }
                Ok(())
            }
            (_, _) if path.is_empty() => Ok(()),
            _ => Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath)),
        }
    }

    fn validate_payload_tree(
        &self,
        loans: ClockLoans<'_>,
        encoded: &[u8],
        expected: &ValueType,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        let value = self.payload_value(loans, encoded, expected)?;
        self.visit_payload_children(loans, value, encoded, expected, &[], &mut |_| Ok(()))
    }

    /// Return this layout's fixed canonical row schema.
    #[must_use]
    pub fn row_schema(&self) -> RowSchema {
        self.schema.row
    }

    /// Whether this immutable checked layout contains reference-bearing
    /// fields, including references nested under optional values.
    #[must_use]
    pub fn has_reference_fields(&self) -> bool {
        self.schema.has_reference_fields
    }

    /// Return the one-word write mask for a prepared field descriptor.
    /// Fields spanning word boundaries are declined; a zero-width field has
    /// an empty mask.
    pub(super) fn field_word_mask(
        &self,
        field: &fsl_eval_kernel::row_view::RowField,
    ) -> Option<u64> {
        let (descriptor, _) = self.field_slot(field.id())?;
        if field.schema_id() != self.schema.row.id() {
            return None;
        }
        if descriptor.bit_len == 0 {
            return Some(0);
        }
        let bit_in_word = descriptor.bit_offset % u64::BITS as usize;
        let end = bit_in_word.checked_add(descriptor.bit_len)?;
        if end > u64::BITS as usize {
            return None;
        }
        let unshifted = if descriptor.bit_len == u64::BITS as usize {
            u64::MAX
        } else {
            (1_u64.checked_shl(u32::try_from(descriptor.bit_len).ok()?)?).checked_sub(1)?
        };
        unshifted.checked_shl(u32::try_from(bit_in_word).ok()?)
    }

    fn field_slot<'a>(
        &'a self,
        field: FieldId,
    ) -> Option<(PackedFieldDescriptor, &'a PackedField)> {
        if field.schema_id() != self.schema.row.id() {
            return None;
        }
        let descriptor = self
            .schema
            .field_descriptors
            .get(usize::try_from(field.ordinal()).ok()?)?;
        let packed_field = self
            .schema
            .populations
            .get(descriptor.population)?
            .objects
            .get(descriptor.object)?
            .variants
            .get(descriptor.variant)?
            .fields
            .get(descriptor.field)?;
        Some((*descriptor, packed_field))
    }

    fn object_descriptor(
        &self,
        object: fsl_eval_kernel::row_view::RowObjectId,
    ) -> Option<PackedObjectDescriptor> {
        if object.schema_id() != self.schema.row.id() {
            return None;
        }
        self.schema
            .object_descriptors
            .get(usize::try_from(object.ordinal()).ok()?)
            .copied()
    }

    fn canonicalize_pending_payloads(
        &self,
        parent: RowRef<'_>,
        pending: RowRef<'_>,
        changed_payloads: &[(usize, u64)],
        bounds: &Bounds,
        admit_payload: &mut AdmitRowPayload<'_>,
    ) -> Result<(RowBuffer, RowPayloadSizes), PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};

        let mut fixed = Vec::new();
        fixed
            .try_reserve_exact(pending.bytes().len())
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
        fixed.extend_from_slice(pending.bytes());
        let mut canonical = RowBuffer::new();
        let mut size = RowPayloadSizes::default();
        let mut object_offset = 0usize;
        for population in &self.schema.populations {
            for object in &population.objects {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                if read_row_bit(&fixed, object_offset)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?
                {
                    let variant_offset = object_offset
                        .checked_add(1)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let variant_index = usize::try_from(
                        read_row_bits(&fixed, variant_offset, object.type_bits).ok_or_else(
                            || RowLayoutError::new(RowLayoutErrorCode::InvalidLength),
                        )?,
                    )
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let variant = object
                        .variants
                        .get(variant_index)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let mut field_offset = variant_offset
                        .checked_add(usize::from(object.type_bits))
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    for field in &variant.fields {
                        let mut value_offset = field_offset;
                        let present = if field.optional {
                            let present = read_row_bit(&fixed, field_offset).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                            value_offset = value_offset.checked_add(1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                            present
                        } else {
                            true
                        };
                        if present {
                            if let PackedValueType::Dynamic(value_type) = &field.value {
                                let old_ordinal = usize::try_from(
                                    read_row_bits(&fixed, value_offset, 64).ok_or_else(|| {
                                        RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                    })?,
                                )
                                .map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                let payload_ordinal = u64::try_from(old_ordinal).map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                let source = if let Some((_, pending_ordinal)) = changed_payloads
                                    .iter()
                                    .find(|(changed_offset, _)| *changed_offset == value_offset)
                                {
                                    if *pending_ordinal != payload_ordinal {
                                        return Err(RowLayoutError::new(
                                            RowLayoutErrorCode::InvalidSchema,
                                        ));
                                    }
                                    pending
                                } else {
                                    parent
                                };
                                let payload =
                                    source.payload_at(old_ordinal).map_err(Self::row_error)?;
                                let clocks = source
                                    .payload_clocks(old_ordinal)
                                    .map_err(Self::row_error)?;
                                self.validate_payload_tree(
                                    ClockLoans {
                                        root: payload,
                                        clocks,
                                    },
                                    payload,
                                    value_type,
                                )?;
                                size.reserve_slot(
                                    &mut canonical,
                                    payload.len().saturating_add(std::mem::size_of_val(clocks)),
                                    false,
                                    admit_payload,
                                )?;
                                let location = self
                                    .schema
                                    .payload_issuer
                                    .push_checked_payload(&mut canonical, payload, clocks)
                                    .map_err(|_| {
                                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                                    })?;
                                set_row_bits(
                                    &mut fixed,
                                    value_offset,
                                    64,
                                    location.segment().index(),
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                            }
                        }
                        field_offset = field_offset
                            .checked_add(field.bit_len().ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                            })?)
                            .ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                    }
                }
                object_offset = object_offset
                    .checked_add(1)
                    .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                    .and_then(|offset| offset.checked_add(object.payload_bits))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
            }
        }
        canonical.replace_header(fixed);
        canonical
            .try_row(self.schema.row)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
        Ok((canonical, size))
    }

    fn object_slot(
        &self,
        population: &DeclarationKey,
        object: &ObjectReference,
    ) -> Option<PackedObjectSlot> {
        let identity = PackedObjectKey::of(population, object)?;
        self.schema
            .object_slots
            .get(&identity as &dyn PackedIdentityQuery)
            .copied()
    }

    /// Resolve a checked model identity to a layout-issued row object handle.
    pub(super) fn object_id(
        &self,
        population: &DeclarationKey,
        object: &ObjectReference,
    ) -> Result<
        fsl_eval_kernel::row_view::RowObjectId,
        super::super::runtime_contract::RowLayoutError,
    > {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let slot = self
            .object_slot(population, object)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
        Ok(self.schema.row.object_id(slot.ordinal))
    }

    pub(super) fn population_references(&self) -> &BTreeMap<DeclarationKey, Vec<ObjectReference>> {
        &self.schema.population_references
    }

    pub(super) fn reference_view<'a>(
        &self,
        reference: &'a ObjectReference,
        identity: &'a [u8],
    ) -> RowReference<'a> {
        self.schema.payload_issuer.reference(
            reference.object().as_str(),
            reference.object_type(),
            RowReferenceUniverse::Node(reference.universe().root_type()),
            identity,
        )
    }

    /// Materialize one observed field for an evaluator that consumes Exact values.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub(super) fn materialize_field(
        &self,
        row: RowRef<'_>,
        field: &fsl_eval_kernel::row_view::RowField,
        ctx: &crate::context::EvalContext<'_>,
    ) -> Result<FieldValue, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayout, RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::ValueRef;

        let view = self.read(row, field)?;
        let slot = match view {
            ValueRef::Absent => return Ok(FieldValue::Absent),
            ValueRef::Null => return Ok(FieldValue::Null),
            _ => self
                .field_slot(field.id())
                .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?,
        };
        let (descriptor, packed) = slot;
        let value = match &packed.value {
            PackedValueType::Dynamic(ty) => self.materialize_payload(row, field, ty, view, ctx)?,
            fixed => {
                let bad_length = || RowLayoutError::new(RowLayoutErrorCode::InvalidLength);
                let mut reader =
                    BitReader::new(row.bytes(), self.schema.bit_len).ok_or_else(bad_length)?;
                reader
                    .skip(descriptor.bit_offset + usize::from(packed.optional))
                    .ok_or_else(bad_length)?;
                fixed
                    .unpack(&mut reader, ctx.bounds(), ctx.builder())
                    .map_err(RowLayoutError::stopped)?
                    .ok_or_else(bad_length)?
            }
        };
        Ok(FieldValue::Present(value))
    }

    /// Decode a sealed current C1 row for a materialized observation read.
    /// Field readers keep indirect payloads under their issuing row owner.
    #[implements("FR-1097-AC-7", "FR-1097-AC-10")]
    pub(super) fn materialize_observation_row(
        &self,
        row: RowRef<'_>,
        ctx: &crate::context::EvalContext<'_>,
    ) -> Result<(ModelState, filament_exact::StorageLease), PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayout, RowLayoutError, RowLayoutErrorCode};
        use super::retained::{arc_allocation, declaration, map};
        use filament_exact::length_amount;
        use std::mem::size_of;

        let bad_schema = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        if !row.issued_by_layout() {
            return Err(bad_schema());
        }
        let row = self.canonical_row_view(row)?;
        let bounds = ctx.bounds();
        bounds.poll().map_err(RowLayoutError::stopped)?;
        let graph = self.row_graph(row, bounds)?;
        if let Some(probe) = self.probe.as_ref().and_then(std::sync::Weak::upgrade) {
            probe.row_unpacked();
        }
        let mut lease = ctx
            .builder()
            .reserve(length_amount(size_of::<ModelState>()))
            .map_err(RowLayoutError::stopped)?;
        let mut fund = |bytes| {
            lease
                .resize(lease.bytes().saturating_add(length_amount(bytes)))
                .map_err(RowLayoutError::stopped)
        };
        let mut populations = BTreeMap::new();
        let entries = map::<DeclarationKey, Arc<StateObjects>>(1);
        let object_entry = map::<Arc<str>, Arc<StateObject>>(1);
        let field_entry = map::<DeclarationKey, StorageBox<Value>>(1);
        let mut objects = self.schema.object_descriptors.iter().enumerate();
        let mut declarations = self.schema.field_descriptors.iter().enumerate().peekable();
        for (population_index, population) in self.schema.populations.iter().enumerate() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let mut members = BTreeMap::new();
            for (object_index, packed) in population.objects.iter().enumerate() {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                let (ordinal, descriptor) = objects.next().ok_or_else(bad_schema)?;
                if descriptor.population != population_index || descriptor.object != object_index {
                    return Err(bad_schema());
                }
                let id = self
                    .schema
                    .row
                    .object_id(u32::try_from(ordinal).map_err(|_| bad_schema())?);
                let active = self
                    .variant(row, &self.object(id)?)?
                    .map(|variant| variant.ordinal() as usize);
                let mut fields = BTreeMap::new();
                while let Some((ordinal, descriptor)) = declarations.next_if(|(_, descriptor)| {
                    descriptor.population == population_index && descriptor.object == object_index
                }) {
                    if active != Some(descriptor.variant) {
                        continue;
                    }
                    let field = packed
                        .variants
                        .get(descriptor.variant)
                        .and_then(|variant| variant.fields.get(descriptor.field))
                        .ok_or_else(bad_schema)?;
                    let id = self
                        .schema
                        .row
                        .field_id(u32::try_from(ordinal).map_err(|_| bad_schema())?);
                    let handle = self.field(id)?;
                    let value = match self.materialize_field(row, &handle, ctx)? {
                        FieldValue::Present(value) => value,
                        FieldValue::Absent => continue,
                        FieldValue::Null => {
                            // C1's explicit null is a distinct representation,
                            // outside the typed values this ModelState holds.
                            return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
                        }
                    };
                    fund(field_entry.saturating_add(declaration(&field.key)))?;
                    let value = StorageBox::admitted(value, bounds, ctx.builder())
                        .map_err(RowLayoutError::stopped)?;
                    fields.insert(field.key.clone(), value);
                }
                let Some(active) = active else { continue };
                let variant = packed.variants.get(active).ok_or_else(bad_schema)?;
                let name = packed.key.as_str();
                let object = StateObject {
                    type_identity: variant.identity.clone(),
                    fields,
                };
                fund(
                    object_entry
                        .saturating_add(arc_allocation(name))
                        .saturating_add(arc_allocation(&object))
                        .saturating_add(declaration(&object.type_identity)),
                )?;
                members.insert(Arc::<str>::from(name), Arc::new(object));
            }
            if let Some(graph) = &graph {
                let ordinal = u32::try_from(population_index).map_err(|_| bad_schema())?;
                if !graph.state.is_listed(ordinal)? {
                    if !members.is_empty() {
                        return Err(bad_schema());
                    }
                    continue;
                }
            }
            fund(
                entries
                    .saturating_add(declaration(&population.key))
                    .saturating_add(arc_allocation(&members)),
            )?;
            populations.insert(population.key.clone(), Arc::new(members));
        }
        let extents = if let Some(graph) = graph {
            let extra = graph.state.decoded_bytes(graph.relationships)?;
            lease
                .resize(lease.bytes().saturating_add(extra))
                .map_err(RowLayoutError::stopped)?;
            graph
                .state
                .decode_extents(graph.relationships, graph.references, bounds)?
        } else {
            Vec::new()
        };
        Ok((
            ModelState {
                populations,
                extents,
            },
            lease,
        ))
    }

    /// Resolve one checked population/object/field identity to its concrete
    /// field slot in this layout.
    #[implements("FR-1097-AC-7")]
    pub fn field_id(
        &self,
        population: &DeclarationKey,
        object: &ObjectReference,
        field: &DeclarationKey,
    ) -> Result<FieldId, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let Some(identity) = PackedObjectKey::of(population, object) else {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
        };
        if !self
            .schema
            .object_slots
            .contains_key(&identity as &dyn PackedIdentityQuery)
        {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
        }
        self.schema
            .field_lookup
            .get(&PackedFieldKey(identity, field) as &dyn PackedIdentityQuery)
            .copied()
            .map(|ordinal| self.schema.row.field_id(ordinal))
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))
    }

    /// Check that the field can be read into an inline exact value during replay.
    pub(super) fn field_replays_inline(&self, id: FieldId) -> bool {
        self.field_slot(id)
            .is_some_and(|(_, field)| match &field.value {
                PackedValueType::Boolean | PackedValueType::Binary64 => true,
                PackedValueType::Integer { lower, upper, .. } => {
                    lower.to_i128().is_some() && upper.to_i128().is_some()
                }
                _ => false,
            })
    }

    /// Apply one complete ordered set of updates to a borrowed parent row.
    /// All targets are validated against the original parent and the output
    /// is published only after the complete updated state has encoded.
    #[implements("FR-1097-AC-7")]
    pub fn apply_updates(
        &self,
        parent: RowRef<'_>,
        updates: &[super::super::runtime_contract::RowUpdate<'_>],
        out: &mut RowBuffer,
        bounds: &Bounds,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        self.apply_update_sequence_fields(
            parent,
            updates.iter().copied(),
            updates.len(),
            out,
            bounds,
            None,
            &mut |_, _| Ok(()),
        )
    }

    pub(super) fn apply_update_sequence<'a>(
        &self,
        parent: RowRef<'_>,
        updates: impl Iterator<Item = super::super::runtime_contract::RowUpdate<'a>> + Clone,
        update_count: usize,
        out: &mut CheckedRowBuffer,
        eval: &crate::context::EvalContext<'_>,
        admit_payload: &mut AdmitRowPayload<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        out.write(|buffer, graph_lease| {
            self.apply_update_sequence_fields(
                parent,
                updates,
                update_count,
                buffer,
                eval.bounds(),
                Some(GraphRowWrite {
                    builder: eval.builder(),
                    lease: graph_lease,
                }),
                admit_payload,
            )
        })
    }

    fn apply_update_sequence_fields<'a>(
        &self,
        parent: RowRef<'_>,
        updates: impl Iterator<Item = super::super::runtime_contract::RowUpdate<'a>> + Clone,
        update_count: usize,
        out: &mut RowBuffer,
        bounds: &Bounds,
        graph_write: Option<GraphRowWrite<'_>>,
        admit_payload: &mut AdmitRowPayload<'_>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode, RowUpdate};

        #[derive(Clone, Eq, PartialEq)]
        enum Target<'a> {
            Field(usize, usize, &'a DeclarationKey, &'a OriginalDeclarationKey),
            Membership(usize, usize),
        }

        fn variant_matches(left: &DeclarationKey, right: &OriginalDeclarationKey) -> bool {
            left.package == right.package() && left.node == right.node()
        }

        out.clear();
        let result = (|| {
            if parent.schema() != self.schema.row {
                return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
            }
            let graph = match &self.schema.graph_component {
                Some(component) => Some((
                    component,
                    graph_write.ok_or_else(|| {
                        RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain)
                    })?,
                )),
                None => None,
            };
            // Raw fixed parents are checked in full by the update walk below.
            if parent.payload_count() != 0 {
                parent.check_publication().map_err(Self::row_error)?;
            }
            let preparation_bytes = update_count.saturating_mul(
                std::mem::size_of::<Target<'_>>()
                    + std::mem::size_of::<Option<usize>>()
                    + std::mem::size_of::<(usize, u64)>(),
            );
            admit_payload(0, preparation_bytes)?;
            let mut targets = Vec::new();
            targets
                .try_reserve_exact(update_count)
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            for update in updates.clone() {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                let target = match update {
                    RowUpdate::Field {
                        population,
                        object,
                        field,
                        ..
                    } => {
                        let field_id = self
                            .field_id(population, object, field)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                        let (descriptor, field_slot) = self
                            .field_slot(field_id)
                            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                        Target::Field(
                            descriptor.population,
                            descriptor.object,
                            &field_slot.key,
                            object.object_type().original(),
                        )
                    }
                    RowUpdate::Create { population, object }
                    | RowUpdate::Remove { population, object } => {
                        let slot = self.object_slot(population, object).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::UnknownTarget)
                        })?;
                        Target::Membership(slot.population, slot.object)
                    }
                };
                if targets.contains(&target) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::DuplicateTarget));
                }
                targets.push(target);
            }

            for (update, target) in updates.clone().zip(&targets) {
                let RowUpdate::Remove { .. } = update else {
                    continue;
                };
                if let Target::Membership(population, object) = target {
                    if targets.iter().any(|candidate| {
                        matches!(candidate, Target::Field(field_population, field_object, _, _)
                        if *field_population == *population && *field_object == *object)
                    }) {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                }
            }

            let parent_bytes = parent.bytes();
            let mut parent_reader = BitReader::new(parent_bytes, self.schema.bit_len)
                .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
            for population in &self.schema.populations {
                for object in &population.objects {
                    let present = parent_reader
                        .read_bit()
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    if !present {
                        read_zero_bits(
                            &mut parent_reader,
                            usize::from(object.type_bits) + object.payload_bits,
                        )
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                        continue;
                    }
                    let variant_index = parent_reader
                        .read(object.type_bits)
                        .and_then(|index| usize::try_from(index).ok())
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let variant = object
                        .variants
                        .get(variant_index)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let payload_start = parent_reader.bit_index;
                    for field in &variant.fields {
                        if field.optional {
                            let present = parent_reader.read_bit().ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                            if !present {
                                read_zero_bits(
                                    &mut parent_reader,
                                    field.value.bit_len().ok_or_else(|| {
                                        RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                    })?,
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                continue;
                            }
                        }
                        let valid = match &field.value {
                            PackedValueType::Dynamic(value_type) => {
                                let ordinal = parent_reader.read(64).ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                                let ordinal = usize::try_from(ordinal).map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                let payload =
                                    parent.payload_at(ordinal).map_err(Self::row_error)?;
                                let loans = ClockLoans {
                                    root: payload,
                                    clocks: parent
                                        .payload_clocks(ordinal)
                                        .map_err(Self::row_error)?,
                                };
                                match self.payload_value(loans, payload, value_type) {
                                    Ok(_) => self
                                        .validate_payload_tree(loans, payload, value_type)
                                        .is_ok(),
                                    Err(_) => false,
                                }
                            }
                            _ => field
                                .value
                                .validate_bits(&mut parent_reader, bounds)
                                .map_err(RowLayoutError::stopped)?
                                .is_some(),
                        };
                        if !valid {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                        }
                    }
                    let used = parent_reader
                        .bit_index
                        .checked_sub(payload_start)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let padding = object
                        .payload_bits
                        .checked_sub(used)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    read_zero_bits(&mut parent_reader, padding)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                }
            }
            // This header replaces the worker's previous fixed buffer.
            out.replace_header(Vec::new());
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(parent_bytes.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            bytes.extend_from_slice(parent_bytes);
            let mut changed_payloads = Vec::new();
            changed_payloads
                .try_reserve_exact(update_count)
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;

            let object_start = |wanted_population: usize, wanted_object: usize| {
                let mut offset = 0usize;
                for (population_index, population) in self.schema.populations.iter().enumerate() {
                    for (object_index, object) in population.objects.iter().enumerate() {
                        if population_index == wanted_population && object_index == wanted_object {
                            return Some((offset, object));
                        }
                        offset = offset
                            .checked_add(1)?
                            .checked_add(usize::from(object.type_bits))?
                            .checked_add(object.payload_bits)?;
                    }
                }
                None
            };
            let parent_variant = |population_index: usize,
                                  object_index: usize|
             -> Result<Option<usize>, RowLayoutError> {
                let (start, object) = object_start(population_index, object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if !read_row_bit(parent_bytes, start)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?
                {
                    return Ok(None);
                }
                let tag = read_row_bits(parent_bytes, start + 1, object.type_bits)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let index = usize::try_from(tag)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                object
                    .variants
                    .get(index)
                    .map(|_| Some(index))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))
            };
            let variant_for_reference = |object: &PackedObject,
                                         reference: &ObjectReference|
             -> Result<usize, RowLayoutError> {
                let original = reference.object_type().original();
                object
                    .variants
                    .iter()
                    .position(|variant| variant_matches(&variant.identity, original))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))
            };

            for (update, target) in updates.clone().zip(&targets) {
                let Target::Membership(population_index, object_index) = target else {
                    continue;
                };
                let existing = parent_variant(*population_index, *object_index)?;
                let (is_create, reference) = match update {
                    RowUpdate::Create { object, .. } => (true, object),
                    RowUpdate::Remove { object, .. } => (false, object),
                    RowUpdate::Field { .. } => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))
                    }
                };
                if is_create && existing.is_some() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::DuplicateTarget));
                }
                if !is_create && existing.is_none() {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                }
                if !is_create {
                    let object = object_start(*population_index, *object_index)
                        .map(|(_, object)| object)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    if existing != Some(variant_for_reference(object, reference)?) {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                    }
                }
                if is_create {
                    let object = object_start(*population_index, *object_index)
                        .map(|(_, object)| object)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    let variant_index = variant_for_reference(object, reference)?;
                    let variant = object
                        .variants
                        .get(variant_index)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    for field in variant.fields.iter().filter(|field| !field.optional) {
                        let initialized =
                            updates.clone().zip(&targets).any(|(candidate, target)| {
                                matches!(
                                    candidate,
                                    RowUpdate::Field {
                                        object: reference,
                                        value: FieldValue::Present(_),
                                        ..
                                    }
                                ) && matches!(target, Target::Field(population, object, key, variant)
                                    if *population == *population_index
                                        && *object == *object_index
                                        && *key == &field.key
                                        && *variant == reference.object_type().original())
                                    || (matches!(candidate, RowUpdate::Field {
                                        object: reference,
                                        value: FieldValue::Null,
                                        ..
                                    })
                                        && (matches!(&field.value, PackedValueType::Option { .. })
                                            || matches!(&field.value, PackedValueType::Dynamic(value_type)
                                                if matches!(&**value_type, ValueType::Option(_))))
                                        && matches!(target, Target::Field(population, object, key, variant)
                                            if *population == *population_index
                                                && *object == *object_index
                                                && *key == &field.key
                                                && *variant == reference.object_type().original()))
                            });
                        if !initialized {
                            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                        }
                    }
                }
            }

            let mut active_variants = Vec::new();
            active_variants
                .try_reserve_exact(targets.len())
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
            for target in &targets {
                let Target::Field(population_index, object_index, field_key, expected_variant) =
                    target
                else {
                    active_variants.push(None);
                    continue;
                };
                let selected: Option<Option<&ObjectReference>> = updates
                    .clone()
                    .zip(&targets)
                    .find_map(|(candidate, candidate_target)| {
                        match (candidate, candidate_target) {
                            (
                                RowUpdate::Create { object, .. },
                                Target::Membership(candidate_population, candidate_object),
                            ) if *candidate_population == *population_index
                                && *candidate_object == *object_index =>
                            {
                                Some(Some(object))
                            }
                            (
                                RowUpdate::Remove { .. },
                                Target::Membership(candidate_population, candidate_object),
                            ) if *candidate_population == *population_index
                                && *candidate_object == *object_index =>
                            {
                                Some(None)
                            }
                            _ => None,
                        }
                    });
                let variant_index = match selected {
                    Some(Some(reference)) => {
                        let object = object_start(*population_index, *object_index)
                            .map(|(_, object)| object)
                            .ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                            })?;
                        Some(variant_for_reference(object, reference)?)
                    }
                    Some(None) => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                    None => parent_variant(*population_index, *object_index)?,
                };
                let variant_index = variant_index
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
                let object = object_start(*population_index, *object_index)
                    .map(|(_, object)| object)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if !object.variants.get(variant_index).is_some_and(|variant| {
                    variant_matches(&variant.identity, expected_variant)
                        && variant.fields.iter().any(|field| &field.key == *field_key)
                }) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
                }
                active_variants.push(Some(variant_index));
            }

            for (update, target) in updates.clone().zip(&targets) {
                if !matches!(update, RowUpdate::Create { .. } | RowUpdate::Remove { .. }) {
                    continue;
                }
                let Target::Membership(population_index, object_index) = target else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let (start, object) = object_start(*population_index, *object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                zero_row_bits(
                    &mut bytes,
                    start,
                    1 + usize::from(object.type_bits) + object.payload_bits,
                )
                .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                if let RowUpdate::Create {
                    object: reference, ..
                } = update
                {
                    let index = variant_for_reference(object, reference)?;
                    set_row_bits(&mut bytes, start, 1, 1)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    set_row_bits(&mut bytes, start + 1, object.type_bits, index as u64)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                }
            }

            let mut pending_size = RowPayloadSizes::default();
            let mut admit_assembly = |payload, scratch: usize| {
                admit_payload(payload, preparation_bytes.saturating_add(scratch))
            };
            for (index, (update, target)) in updates.clone().zip(&targets).enumerate() {
                let RowUpdate::Field { value, .. } = update else {
                    continue;
                };
                let Target::Field(population_index, object_index, field_key, expected_variant) =
                    target
                else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
                };
                let (object_start, object) = object_start(*population_index, *object_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let variant_index = active_variants[index]
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let variant = object
                    .variants
                    .get(variant_index)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                if !variant_matches(&variant.identity, expected_variant) {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownTarget));
                }
                let mut field_offset = object_start
                    .checked_add(1)
                    .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let mut selected = None;
                for (field_index, field) in variant.fields.iter().enumerate() {
                    let width = field
                        .bit_len()
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                    if &field.key == *field_key {
                        selected = Some((field_index, field, field_offset));
                        break;
                    }
                    field_offset = field_offset
                        .checked_add(width)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                }
                let (field_index, field, field_offset) = selected
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownField))?;
                let field_bits = field
                    .value
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let payload_offset = field_offset + usize::from(field.optional);
                match value {
                    FieldValue::Present(value) => {
                        if field.optional {
                            set_row_bits(&mut bytes, field_offset, 1, 1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                        }
                        match &field.value {
                            PackedValueType::Dynamic(value_type) => {
                                let ordinal = u32::try_from(field_index).map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                let encoded = self.payload_for_typed_value_admitted(
                                    value,
                                    value_type,
                                    ordinal,
                                    bounds,
                                    &mut |scratch| admit_assembly(pending_size.total(), scratch),
                                )?;
                                pending_size.reserve_slot(
                                    out,
                                    encoded.capacity_bytes(),
                                    true,
                                    &mut admit_assembly,
                                )?;
                                let location = self
                                    .schema
                                    .payload_issuer
                                    .push_owned_checked_payload(out, encoded.bytes, encoded.clocks)
                                    .map_err(|_| {
                                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                                    })?;
                                changed_payloads.push((payload_offset, location.segment().index()));
                                set_row_bits(
                                    &mut bytes,
                                    payload_offset,
                                    64,
                                    location.segment().index(),
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                            }
                            _ => {
                                let writer_bytes = BitWriter::byte_capacity(field_bits)
                                    .ok_or_else(|| {
                                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                                    })?;
                                admit_assembly(pending_size.total(), writer_bytes)?;
                                let mut encoded =
                                    BitWriter::with_capacity(field_bits).map_err(|_| {
                                        RowLayoutError::new(RowLayoutErrorCode::Allocation)
                                    })?;
                                if field
                                    .value
                                    .pack_no_storage(value, &mut encoded, bounds, &mut |scratch| {
                                        admit_assembly(
                                            pending_size.total(),
                                            writer_bytes.saturating_add(scratch),
                                        )
                                    })?
                                    .is_none()
                                    || encoded.failed
                                {
                                    return Err(RowLayoutError::new(
                                        RowLayoutErrorCode::UnsupportedDomain,
                                    ));
                                }
                                set_row_bit_slice(
                                    &mut bytes,
                                    payload_offset,
                                    &encoded.bytes,
                                    field_bits,
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                                drop(encoded);
                                admit_assembly(pending_size.total(), 0)?;
                            }
                        }
                    }
                    FieldValue::Absent if field.optional => {
                        zero_row_bits(
                            &mut bytes,
                            field_offset,
                            usize::from(field.optional) + field_bits,
                        )
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    }
                    FieldValue::Absent => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath));
                    }
                    FieldValue::Null => {
                        if field.optional {
                            set_row_bits(&mut bytes, field_offset, 1, 1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                        }
                        match &field.value {
                            PackedValueType::Option { payload, .. } => {
                                set_row_bits(&mut bytes, payload_offset, 2, 0).ok_or_else(
                                    || RowLayoutError::new(RowLayoutErrorCode::InvalidLength),
                                )?;
                                zero_row_bits(
                                    &mut bytes,
                                    payload_offset + 2,
                                    payload.bit_len().ok_or_else(|| {
                                        RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                    })?,
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                            }
                            PackedValueType::Dynamic(value_type)
                                if matches!(&**value_type, ValueType::Option(_)) =>
                            {
                                let ordinal = u32::try_from(field_index).map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                                })?;
                                let mut payload = [0; 5];
                                payload[..4].copy_from_slice(&ordinal.to_le_bytes());
                                payload[4] = 22;
                                pending_size.reserve_slot(
                                    out,
                                    payload.len(),
                                    false,
                                    &mut admit_assembly,
                                )?;
                                let location = out.try_push_payload(&payload).map_err(|_| {
                                    RowLayoutError::new(RowLayoutErrorCode::Allocation)
                                })?;
                                changed_payloads.push((payload_offset, location.segment().index()));
                                set_row_bits(
                                    &mut bytes,
                                    payload_offset,
                                    64,
                                    location.segment().index(),
                                )
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                            }
                            _ => {
                                return Err(RowLayoutError::new(
                                    RowLayoutErrorCode::UnsupportedDomain,
                                ));
                            }
                        }
                    }
                }
            }

            drop((targets, active_variants));
            out.replace_header(bytes);
            let mut size = if parent.payload_count() == 0 && changed_payloads.is_empty() {
                pending_size
            } else {
                let source = out
                    .try_row(self.schema.row)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let overlap = source
                    .bytes()
                    .len()
                    .saturating_add(capacity_bytes(&changed_payloads));
                admit_payload(pending_size.total(), overlap)?;
                let (canonical, size) = self.canonicalize_pending_payloads(
                    parent,
                    source,
                    &changed_payloads,
                    bounds,
                    &mut |payload, scratch| {
                        admit_payload(
                            pending_size.total().saturating_add(payload),
                            overlap.saturating_add(scratch),
                        )
                    },
                )?;
                *out = canonical;
                size
            };
            drop(changed_payloads);
            admit_payload(size.total(), 0)?;
            if let Some((component, write)) = graph {
                self.update_graph_component(
                    component,
                    parent,
                    updates,
                    out,
                    bounds,
                    write,
                    &mut size,
                    admit_payload,
                )?;
            }
            self.schema
                .payload_issuer
                .finish(out)
                .map_err(Self::row_error)?;
            Ok(())
        })();
        if result.is_err() {
            out.clear();
        }
        result
    }

    #[implements("FR-1097-AC-4", "FR-1097-AC-7", "FR-1097-AC-9")]
    fn update_graph_component<'a>(
        &self,
        component: &GraphRowComponent,
        parent: RowRef<'_>,
        updates: impl Iterator<Item = super::super::runtime_contract::RowUpdate<'a>> + Clone,
        out: &mut RowBuffer,
        bounds: &Bounds,
        write: GraphRowWrite<'_>,
        size: &mut RowPayloadSizes,
        admit_payload: &mut AdmitRowPayload<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode, RowUpdate};

        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidSchema);
        let mut creates = 0_usize;
        let mut removes = 0_usize;
        for update in updates.clone() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let count = match update {
                RowUpdate::Create { .. } => &mut creates,
                RowUpdate::Remove { .. } => &mut removes,
                RowUpdate::Field { .. } => continue,
            };
            *count = count.checked_add(1).ok_or_else(invalid)?;
        }
        if creates == 0 && removes == 0 {
            let bytes = parent
                .component(component.id)
                .map_err(Self::row_error)?
                .bytes();
            size.reserve_slot(out, bytes.len(), false, admit_payload)?;
            return self.append_graph_component(component, out, bytes, write);
        }

        let builder = write.builder;
        let index_bytes = creates
            .checked_add(removes)
            .and_then(|count| count.checked_mul(std::mem::size_of::<u32>()))
            .ok_or_else(invalid)?;
        let source = parent
            .component(component.id)
            .map_err(Self::row_error)?
            .bytes();
        admit_payload(size.total(), index_bytes.saturating_add(source.len()))?;
        let indices_lease = graph_component::reserve_bytes(builder, index_bytes)?;
        let mut created = Vec::new();
        let mut removed = Vec::new();
        created
            .try_reserve_exact(creates)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
        removed
            .try_reserve_exact(removes)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
        for update in updates {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            match update {
                RowUpdate::Create { population, .. } => {
                    created.push(self.population_ordinal(population).ok_or_else(invalid)?);
                }
                RowUpdate::Remove { object, .. } => {
                    removed.push(component.reference_ordinal(object).ok_or_else(invalid)?);
                }
                RowUpdate::Field { .. } => {}
            }
        }
        let (bytes, payload) = self
            .row_graph(parent, bounds)?
            .ok_or_else(invalid)?
            .state
            .update(&created, &removed, bounds, builder, |capacity| {
                admit_payload(
                    size.total().saturating_add(capacity),
                    index_bytes.saturating_add(source.len()),
                )
            })?;
        drop((created, removed, indices_lease));
        size.reserve_slot(out, bytes.capacity(), true, admit_payload)?;
        self.schema
            .payload_issuer
            .push_owned_component(out, component.id, bytes)
            .map_err(PackedLayoutEncodeError::from)?;
        *write.lease = Some(payload);
        Ok(())
    }

    #[implements("FR-1097-AC-7")]
    fn append_graph_component(
        &self,
        component: &GraphRowComponent,
        out: &mut RowBuffer,
        bytes: &[u8],
        write: GraphRowWrite<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        let lease = graph_component::reserve_bytes(write.builder, bytes.len())?;
        self.schema
            .payload_issuer
            .push_component(out, component.id, bytes)
            .map_err(PackedLayoutEncodeError::from)?;
        *write.lease = Some(lease);
        Ok(())
    }

    /// Logical byte length of a packed state, excluding row-arena alignment.
    #[must_use]
    pub fn logical_byte_len(&self) -> usize {
        self.schema.bit_len.div_ceil(8)
    }

    /// Compare two rows from independently prepared compatible layouts by
    /// their complete fixed and resolved payload contents.
    pub fn equivalent_rows(
        &self,
        left: RowRef<'_>,
        other: &Self,
        right: RowRef<'_>,
    ) -> Result<bool, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::WrongSchema);
        if left.schema() != self.schema.row || right.schema() != other.schema.row {
            return Err(invalid());
        }
        if self.schema != other.schema {
            return Ok(false);
        }
        same_packed_row_contents(left, right)
    }

    /// Estimate retained schema descriptor bytes from actual vector
    /// capacities. Shared `StorageBox` payloads are counted as handles; their
    /// backing values belong to the checked model and are not double charged.
    #[must_use]
    #[implements("FR-101-AC-22")]
    pub fn estimated_descriptor_bytes(&self) -> usize {
        self.schema.estimated_resident_bytes()
    }

    /// Estimate one snapshot's shell and the backing retained by its handles.
    #[must_use]
    #[implements("FR-101-AC-22", "FR-277-AC-1")]
    pub fn estimated_snapshot_retained_bytes(
        &self,
        state: &ModelSimState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<usize>, Stop> {
        let Some(metadata_bytes) = state.packed_metadata_retained_bytes(bounds, storage)? else {
            return Ok(None);
        };
        Ok(std::mem::size_of::<PackedModelSnapshot>()
            .checked_add(metadata_bytes)
            .filter(|bytes| *bytes != usize::MAX))
    }

    /// Fixed packed-row buffer size in bytes, including word padding.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn packed_row_bytes(&self) -> usize {
        packed_word_count(self.schema.bit_len)
            .and_then(|words| words.checked_mul(8))
            .unwrap_or(usize::MAX)
    }

    /// Return the authoritative field offsets and finite codes for this
    /// layout, preserving the packer's object, variant, and field order.
    #[implements("FR-101-AC-21")]
    pub fn view(&self) -> Result<PackedLayoutView, super::native_ir::NativePackedLayoutViewError> {
        match self.view_metered(&mut || Ok::<(), std::convert::Infallible>(())) {
            Ok(view) => Ok(view),
            Err(PackedLayoutProjectionError::Meter(never)) => match never {},
            Err(PackedLayoutProjectionError::Model(_)) => {
                Err(super::native_ir::NativePackedLayoutViewError::OwnerAllocation)
            }
            Err(PackedLayoutProjectionError::InvalidDimensions) => {
                Err(super::native_ir::NativePackedLayoutViewError::InvalidDimensions)
            }
            Err(PackedLayoutProjectionError::Unsupported { .. }) => {
                Err(super::native_ir::NativePackedLayoutViewError::UnsupportedOwnerField)
            }
        }
    }

    #[implements("FR-101-AC-21")]
    pub(crate) fn view_metered<E>(
        &self,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedLayoutView, PackedLayoutProjectionError<E>> {
        self.view_selected_fields(false, meter)
    }

    pub(super) fn view_selected_fields<E>(
        &self,
        omit_unsupported: bool,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedLayoutView, PackedLayoutProjectionError<E>> {
        let word_count = packed_word_count(self.schema.bit_len)
            .ok_or(PackedLayoutProjectionError::InvalidDimensions)?;
        let mut objects = Vec::new();
        let mut object_offset = 0usize;
        for population in &self.schema.populations {
            meter().map_err(PackedLayoutProjectionError::Meter)?;
            for object in &population.objects {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let presence_bit_offset = object_offset;
                let type_tag_bit_offset = presence_bit_offset + 1;
                let payload_bit_offset = type_tag_bit_offset + usize::from(object.type_bits);
                let mut variants = fallible_vec(object.variants.len())?;
                for variant in &object.variants {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    let mut field_offset = payload_bit_offset;
                    let mut fields = fallible_vec(variant.fields.len())?;
                    for field in &variant.fields {
                        meter().map_err(PackedLayoutProjectionError::Meter)?;
                        let bit_width = field.bit_len().expect("validated packed field");
                        let bit_offset = field_offset;
                        field_offset += bit_width;
                        let code = match field.value.view_code_metered(&field.key, meter) {
                            Err(PackedLayoutProjectionError::Unsupported { .. })
                                if omit_unsupported =>
                            {
                                continue;
                            }
                            value => value?,
                        };
                        fields.push(PackedFieldView {
                            identity: fallible_declaration_key(&field.key)?,
                            bit_offset,
                            bit_width,
                            optional: field.optional,
                            code,
                        });
                    }
                    variants.push(PackedVariantView {
                        identity: fallible_declaration_key(&variant.identity)?,
                        fields,
                    });
                }
                objects.try_reserve(1).map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: objects
                            .len()
                            .saturating_add(1)
                            .saturating_mul(std::mem::size_of::<PackedObjectView>()),
                    })
                })?;
                objects.push(PackedObjectView {
                    population: fallible_declaration_key(&population.key)?,
                    key: fallible_string(&object.key)?,
                    presence_bit_offset,
                    type_tag_bit_offset,
                    type_tag_width: object.type_bits,
                    payload_bit_offset,
                    payload_bit_width: object.payload_bits,
                    variants,
                });
                object_offset = payload_bit_offset + object.payload_bits;
            }
        }
        Ok(PackedLayoutView {
            bit_len: self.schema.bit_len,
            byte_len: self.schema.bit_len.div_ceil(8),
            word_width_bits: 64,
            word_count,
            byte_order: PackedByteOrder::LittleEndian,
            bit_order: PackedBitOrder::LeastSignificantBitFirst,
            word_order: PackedWordOrder::LeastSignificantChunkFirst,
            partial_word_padding: PackedPadding::Zero,
            objects,
        })
    }

    /// Project the exact packer layout into the shared native v1 descriptor.
    /// The projection reads this layout's metadata and does not re-pack state.
    #[implements("FR-101-AC-21")]
    pub fn native_view(
        &self,
        checked_layout: &super::native_ir::NativeStateLayout,
    ) -> Result<
        super::native_ir::NativePackedLayoutView,
        super::native_ir::NativePackedLayoutViewError,
    > {
        super::native_ir::NativePackedLayoutView::from_packed_owner(&self.view()?, checked_layout)
    }

    /// Return the exact finite domains retained by this packer, once per
    /// checked field declaration. Integer text and copies use the caller's
    /// owner budgets; enum/reference list items are charged before cloning.
    pub(super) fn native_selected_domains<E>(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
        omit_unsupported: bool,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<
        BTreeMap<DeclarationKey, super::native_ir::NativeValueDomain>,
        PackedLayoutProjectionError<E>,
    > {
        let mut domains = BTreeMap::new();
        for population in &self.schema.populations {
            for object in &population.objects {
                for variant in &object.variants {
                    for field in &variant.fields {
                        if domains.contains_key(&field.key) {
                            continue;
                        }
                        meter().map_err(PackedLayoutProjectionError::Meter)?;
                        let domain = match field
                            .value
                            .native_domain(&field.key, bounds, storage, 0, meter)
                        {
                            Err(PackedLayoutProjectionError::Unsupported { .. })
                                if omit_unsupported =>
                            {
                                continue;
                            }
                            Err(PackedLayoutProjectionError::Model(Stop::ValueLimit {
                                ..
                            })) if omit_unsupported => {
                                continue;
                            }
                            domain => domain?,
                        };
                        domains.insert(field.key.clone(), domain);
                    }
                }
            }
        }
        Ok(domains)
    }

    /// Derive the fixed layout from checked population and field declarations;
    /// `None` when they have no finite packed form.
    ///
    /// # Errors
    ///
    /// The kernel stop of copying a declared bound or payload type.
    #[implements("FR-101-AC-21")]
    pub(crate) fn new(
        system: Option<&ModelSystem<'_>>,
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        match Self::build(
            system,
            populations,
            universes,
            fields,
            references,
            binary64,
            bounds,
            storage,
            &mut || Ok::<(), std::convert::Infallible>(()),
        ) {
            Ok(layout) => Ok(layout),
            Err(PackedLayoutBuildError::Model(stop)) => Err(stop),
            Err(PackedLayoutBuildError::Meter(never)) => match never {},
        }
    }

    fn build<E>(
        system: Option<&ModelSystem<'_>>,
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        for values in references.values() {
            for _ in values {
                meter().map_err(PackedLayoutBuildError::Meter)?;
            }
        }
        let mut reference_universes = Vec::<PreparedReferenceUniverse>::new();
        let mut enum_declarations = Vec::new();
        if let Some(system) = system {
            for field in fields.values().flat_map(|values| values.iter()) {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                if let Err(error) = checked_type_owner_facts(
                    &field.value_type,
                    system,
                    bounds,
                    &mut enum_declarations,
                    &mut reference_universes,
                ) {
                    if let Some(stop) = error.stop {
                        return Err(stop.into());
                    }
                    return Ok(None);
                }
            }
        }
        let mut packed_populations = fallible_vec(populations.len())?;
        let mut bit_len = 0usize;
        for population in populations {
            meter().map_err(PackedLayoutBuildError::Meter)?;
            let Some(object_keys) = universes.get(&population.key) else {
                return Ok(None);
            };
            let mut objects = fallible_vec(object_keys.len())?;
            for object_key in object_keys {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let mut variants = fallible_vec(population.member_types.len())?;
                for type_identity in &population.member_types {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    let Some(declared) = fields.get(type_identity) else {
                        return Ok(None);
                    };
                    let mut packed_fields = fallible_vec(declared.len())?;
                    let mut variant_bits = 0usize;
                    for field in declared.iter() {
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        let Some(value) = PackedValueType::new_metered(
                            references,
                            &reference_universes,
                            &field.value_type,
                            &field.value_type,
                            binary64,
                            0,
                            bounds,
                            storage,
                            meter,
                        )?
                        else {
                            return Ok(None);
                        };
                        let packed = PackedField {
                            key: field.key.clone(),
                            optional: field.optional,
                            value,
                        };
                        let Some(bits) = packed
                            .bit_len()
                            .and_then(|bits| variant_bits.checked_add(bits))
                        else {
                            return Ok(None);
                        };
                        variant_bits = bits;
                        packed_fields.push(packed);
                    }
                    variants.push(PackedObjectType {
                        identity: type_identity.clone(),
                        fields: packed_fields,
                        bit_len: variant_bits,
                    });
                }
                let (Some(type_bits), Some(payload_bits)) = (
                    bits_for_count(variants.len()),
                    variants.iter().map(|variant| variant.bit_len).max(),
                ) else {
                    return Ok(None);
                };
                let Some(next) = 1usize
                    .checked_add(usize::from(type_bits))
                    .and_then(|bits| bits.checked_add(payload_bits))
                    .and_then(|bits| bit_len.checked_add(bits))
                else {
                    return Ok(None);
                };
                bit_len = next;
                objects.push(PackedObject {
                    key: object_key.clone(),
                    variants,
                    type_bits,
                    payload_bits,
                });
            }
            packed_populations.push(PackedPopulation {
                key: population.key.clone(),
                objects,
            });
        }
        let row_bytes = packed_word_count(bit_len)
            .and_then(|words| words.checked_mul(8))
            .ok_or_else(|| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                })
            })?;
        let mut population_references = BTreeMap::new();
        for reference in references.values().flatten() {
            let root = reference.universe().root_type();
            if system.is_none() && !reference_universes.iter().any(|known| {
                &known.target == reference.object_type()
                    && matches!(&known.root, ReferenceUniverseRoot::Admitted(node) if node == root)
            }) {
                reference_universes.try_reserve(1).map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: std::mem::size_of::<PreparedReferenceUniverse>(),
                    })
                })?;
                let universe = match PreparedReferenceUniverse::from_admitted(reference, bounds) {
                    Ok(universe) => universe,
                    Err(error) => match error.stop {
                        Some(stop) => return Err(stop.into()),
                        None => return Ok(None),
                    },
                };
                reference_universes.push(universe);
            }
            if let Some(owner) = reference_population(populations, universes, reference) {
                population_references
                    .entry(owner.clone())
                    .or_insert_with(Vec::new)
                    .push(reference.clone());
            }
        }
        let reference_count = population_references
            .values()
            .try_fold(0usize, |total, references| {
                total.checked_add(references.len())
            });
        let Some(reference_count) = reference_count else {
            return Err(PackedLayoutBuildError::Model(Stop::Physical(
                PhysicalStop::Allocation {
                    requested_bytes: usize::MAX,
                },
            )));
        };
        let mut field_count = 0usize;
        let mut field_lookup_count = 0usize;
        for population in &packed_populations {
            for object in &population.objects {
                for variant in &object.variants {
                    field_count =
                        field_count
                            .checked_add(variant.fields.len())
                            .ok_or_else(|| {
                                Stop::Physical(PhysicalStop::Allocation {
                                    requested_bytes: usize::MAX,
                                })
                            })?;
                }
            }
            if let Some(references) = population_references.get(&population.key) {
                for reference in references {
                    let Some(object) = population
                        .objects
                        .iter()
                        .find(|object| object.key == reference.object().as_str())
                    else {
                        return Ok(None);
                    };
                    let original = reference.object_type().original();
                    let Some(variant) = object.variants.iter().find(|variant| {
                        variant.identity.package == original.package()
                            && variant.identity.node == original.node()
                    }) else {
                        return Ok(None);
                    };
                    field_lookup_count = field_lookup_count
                        .checked_add(variant.fields.len())
                        .ok_or_else(|| {
                            Stop::Physical(PhysicalStop::Allocation {
                                requested_bytes: usize::MAX,
                            })
                        })?;
                }
            }
        }
        let mut object_slots = HashMap::new();
        object_slots.try_reserve(reference_count).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: reference_count
                    .saturating_mul(std::mem::size_of::<(DeclarationKey, ObjectReference)>()),
            })
        })?;
        let mut field_descriptors = Vec::new();
        field_descriptors
            .try_reserve_exact(field_count)
            .map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: field_count
                        .saturating_mul(std::mem::size_of::<PackedFieldDescriptor>()),
                })
            })?;
        let mut field_lookup = HashMap::new();
        field_lookup.try_reserve(field_lookup_count).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: field_lookup_count.saturating_mul(std::mem::size_of::<u32>()),
            })
        })?;
        let mut object_bit_offset = 0usize;
        let object_descriptor_count = packed_populations
            .iter()
            .try_fold(0usize, |count, population| {
                count.checked_add(population.objects.len())
            })
            .ok_or(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: usize::MAX,
            }))?;
        let mut object_descriptors = Vec::new();
        object_descriptors
            .try_reserve_exact(object_descriptor_count)
            .map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: object_descriptor_count
                        .saturating_mul(std::mem::size_of::<PackedObjectDescriptor>()),
                })
            })?;
        for (population_index, population) in packed_populations.iter().enumerate() {
            let references = population_references.get(&population.key);
            for (object_index, object) in population.objects.iter().enumerate() {
                let object_ordinal = u32::try_from(object_descriptors.len()).map_err(|_| {
                    Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: usize::MAX,
                    })
                })?;
                object_descriptors.push(PackedObjectDescriptor {
                    population: population_index,
                    object: object_index,
                    bit_offset: object_bit_offset,
                });
                if let Some(references) = references {
                    for reference in references
                        .iter()
                        .filter(|reference| reference.object().as_str() == object.key)
                    {
                        let original = reference.object_type().original();
                        if !object.variants.iter().any(|variant| {
                            variant.identity.package == original.package()
                                && variant.identity.node == original.node()
                        }) {
                            return Ok(None);
                        }
                        let object_slot = PackedObjectSlot {
                            population: population_index,
                            object: object_index,
                            ordinal: object_ordinal,
                        };
                        let Some(object_identity) =
                            PackedObjectIdentity::of(&population.key, reference)
                        else {
                            return Ok(None);
                        };
                        if object_slots.insert(object_identity, object_slot).is_some() {
                            return Ok(None);
                        }
                    }
                }
                for (variant_index, variant) in object.variants.iter().enumerate() {
                    let mut field_bit_offset = object_bit_offset
                        .checked_add(1)
                        .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                        .ok_or_else(|| {
                            Stop::Physical(PhysicalStop::Allocation {
                                requested_bytes: usize::MAX,
                            })
                        })?;
                    for (field_index, field) in variant.fields.iter().enumerate() {
                        let ordinal = u32::try_from(field_descriptors.len()).map_err(|_| {
                            Stop::Physical(PhysicalStop::Allocation {
                                requested_bytes: field_descriptors
                                    .len()
                                    .saturating_mul(std::mem::size_of::<PackedFieldDescriptor>()),
                            })
                        })?;
                        let bit_len = field.bit_len().ok_or_else(|| {
                            Stop::Physical(PhysicalStop::Allocation {
                                requested_bytes: usize::MAX,
                            })
                        })?;
                        field_descriptors.push(PackedFieldDescriptor {
                            population: population_index,
                            object: object_index,
                            variant: variant_index,
                            field: field_index,
                            object_bit_offset,
                            bit_offset: field_bit_offset,
                            bit_len,
                        });
                        if let Some(references) = references {
                            for reference in references.iter().filter(|reference| {
                                if reference.object().as_str() != object.key {
                                    return false;
                                }
                                let original = reference.object_type().original();
                                variant.identity.package == original.package()
                                    && variant.identity.node == original.node()
                            }) {
                                let Some(object_identity) =
                                    PackedObjectIdentity::of(&population.key, reference)
                                else {
                                    return Ok(None);
                                };
                                if field_lookup
                                    .insert(
                                        PackedFieldIdentity(object_identity, field.key.clone()),
                                        ordinal,
                                    )
                                    .is_some()
                                {
                                    return Ok(None);
                                }
                            }
                        }
                        field_bit_offset =
                            field_bit_offset.checked_add(bit_len).ok_or_else(|| {
                                Stop::Physical(PhysicalStop::Allocation {
                                    requested_bytes: usize::MAX,
                                })
                            })?;
                    }
                }
                object_bit_offset = object_bit_offset
                    .checked_add(1)
                    .and_then(|offset| offset.checked_add(usize::from(object.type_bits)))
                    .and_then(|offset| offset.checked_add(object.payload_bits))
                    .ok_or_else(|| {
                        Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        })
                    })?;
            }
        }
        let has_reference_fields = packed_populations
            .iter()
            .flat_map(|population| &population.objects)
            .flat_map(|object| &object.variants)
            .flat_map(|variant| &variant.fields)
            .any(|field| field.value.has_reference_fields());
        if system.is_none() {
            for field in packed_populations
                .iter()
                .flat_map(|population| &population.objects)
                .flat_map(|object| &object.variants)
                .flat_map(|variant| &variant.fields)
            {
                field
                    .value
                    .collect_enum_declarations(&mut enum_declarations);
            }
        }
        enum_declarations.sort();
        enum_declarations.dedup();
        let mut enum_family_bytes = Vec::new();
        enum_family_bytes
            .try_reserve_exact(enum_declarations.len())
            .map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: enum_declarations.len().saturating_mul(std::mem::size_of::<(
                        filament_exact::NodeKey,
                        Vec<u8>,
                    )>(
                    )),
                })
            })?;
        for declaration in enum_declarations {
            enum_family_bytes.push((
                declaration.clone(),
                Self::node_identity_bytes(&declaration, bounds).map_err(|error| {
                    error
                        .stop
                        .unwrap_or(Stop::Physical(PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        }))
                })?,
            ));
        }
        let (row, payload_issuer) =
            PayloadIssuer::try_packed(row_bytes, bit_len).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: std::mem::size_of::<RowSchema>(),
                })
            })?;
        let composites = match system {
            Some(system) => match CompositeMetadata::prepare(
                system,
                field_descriptors.len(),
                bounds,
            ) {
                Ok(composites) => composites,
                Err(error) if error.stop.is_some() => {
                    return Err(error.stop.expect("checked above").into())
                }
                Err(error)
                    if error.code
                        == crate::simulation::runtime_contract::RowLayoutErrorCode::Allocation =>
                {
                    return Err(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: std::mem::size_of::<CompositeMetadata>(),
                    })
                    .into());
                }
                Err(_) => return Ok(None),
            },
            None => CompositeMetadata::default(),
        };
        let schema = SharedArc::try_new(PackedSchema {
            populations: packed_populations,
            population_references,
            object_slots,
            object_descriptors,
            field_descriptors,
            field_lookup,
            composites: composites.descriptors,
            composite_node_bytes: composites.node_bytes,
            enum_family_bytes,
            reference_universes,
            composite_record_bases: composites.record_bases,
            row,
            payload_issuer,
            graph_component: None,
            bit_len,
            has_reference_fields,
            model_owner: system
                .map_or_else(|| Arc::new(()), |model| model.observation_owner.clone()),
        })
        .map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: std::mem::size_of::<PackedSchema>(),
            })
        })?;
        Ok(Some(Self {
            schema,
            probe: None,
        }))
    }

    /// Derive the same authoritative layout while charging each checked
    /// population, object, variant, field, and reference occurrence before it
    /// is visited. The bounded layout constructor remains the sole packer.
    pub(crate) fn new_metered<E>(
        system: &ModelSystem<'_>,
        populations: &[StatePopulation],
        universes: &BTreeMap<DeclarationKey, Vec<String>>,
        fields: &BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        binary64: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        Self::build(
            Some(system),
            populations,
            universes,
            fields,
            references,
            binary64,
            bounds,
            storage,
            meter,
        )
    }

    /// Pack a state in this layout, or return `None` when it lies outside it.
    ///
    /// # Errors
    ///
    /// The kernel stop of reserving the packed row or its value representation.
    #[implements("FR-101-AC-21")]
    pub fn pack(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        self.pack_with_policy(state, bounds, storage, false)
    }

    /// Pack a state for an installed native provider, preserving resource
    /// stops instead of treating them as a reference packing fallback.
    pub fn pack_strict(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<PackedModelState>, Stop> {
        self.pack_with_policy(state, bounds, storage, true)
    }

    /// Own the original admitted root's complete C1 row, including its payload directory.
    #[implements("FR-1097-AC-7", "FR-1097-AC-9")]
    pub(super) fn pack_borrowed_root(
        &self,
        state: &ModelSimState,
        eval: &crate::context::EvalContext<'_>,
    ) -> Result<PackedModelState, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        eval.bounds().poll().map_err(RowLayoutError::stopped)?;
        let mut buffer = CheckedRowBuffer::new();
        self.encode_borrowed(state, &mut buffer, eval)?;
        let owner = SharedArc::try_new(buffer)
            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::Allocation))?;
        Ok(PackedModelState {
            data: PackedStateData::Complete(owner),
            schema: SharedArc::clone(&self.schema),
        })
    }

    fn pack_with_policy(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
        strict: bool,
    ) -> Result<Option<PackedModelState>, Stop> {
        if !state.extents.is_empty() || state.populations.len() != self.schema.populations.len() {
            return Ok(None);
        }
        bounds.poll()?;
        let Some(writer) = self.encode_row(state, bounds, storage, strict)? else {
            return Ok(None);
        };
        Ok(Some(PackedModelState {
            data: PackedStateData::Fixed(writer.bytes),
            schema: SharedArc::clone(&self.schema),
        }))
    }

    #[implements("FR-101-AC-21", "FR-1070-AC-1")]
    fn encode_row(
        &self,
        state: &ModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
        strict: bool,
    ) -> Result<Option<BitWriter>, Stop> {
        let Ok(mut writer) = BitWriter::with_capacity(self.schema.bit_len) else {
            if strict {
                return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                    requested_bytes: self.packed_row_bytes(),
                }));
            }
            return Ok(None);
        };
        for population in &self.schema.populations {
            bounds.poll()?;
            let Some(members) = state.populations.get(&population.key) else {
                return Ok(None);
            };
            for object in &population.objects {
                let Some(value) = members.get(object.key.as_str()) else {
                    writer.write_bit(false);
                    writer.write_zeroes(usize::from(object.type_bits) + object.payload_bits);
                    continue;
                };
                writer.write_bit(true);
                let Some((index, variant)) = object
                    .variants
                    .iter()
                    .enumerate()
                    .find(|(_, variant)| variant.identity == value.type_identity)
                else {
                    return Ok(None);
                };
                writer.write(index as u64, object.type_bits);
                if value.fields.len() > variant.fields.len() {
                    return Ok(None);
                }
                if value
                    .fields
                    .keys()
                    .any(|key| !variant.fields.iter().any(|field| field.key == *key))
                {
                    return Ok(None);
                }
                let start = writer.bit_len;
                for (field_index, field) in variant.fields.iter().enumerate() {
                    match value.fields.get(&field.key) {
                        Some(value) => {
                            if field.optional {
                                writer.write_bit(true);
                            }
                            match field.value.pack(value, &mut writer, bounds, storage) {
                                Ok(Some(())) => {}
                                Ok(None) => return Ok(None),
                                Err(Stop::Cancelled { cause }) => {
                                    return Err(Stop::Cancelled { cause });
                                }
                                Err(stop) if strict => return Err(stop),
                                Err(_) => return Ok(None),
                            }
                        }
                        None if field.optional => {
                            writer.write_bit(false);
                            writer.write_zeroes(field.value.bit_len().expect("validated field"));
                        }
                        None => return Ok(None),
                    }
                }
                let Some(padding) = object.payload_bits.checked_sub(writer.bit_len - start) else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            if members.keys().any(|key| {
                !population
                    .objects
                    .iter()
                    .any(|object| object.key.as_str() == key.as_ref())
            }) {
                return Ok(None);
            }
        }
        if state.populations.keys().any(|key| {
            !self
                .schema
                .populations
                .iter()
                .any(|population| population.key == *key)
        }) || writer.bit_len != self.schema.bit_len
        {
            return Ok(None);
        }
        if writer.failed {
            return Ok(None);
        }
        Ok(Some(writer))
    }

    /// Reconstruct the typed state represented by `packed`; `None` when the
    /// bytes are not a state of this layout.
    ///
    /// # Errors
    ///
    /// The kernel stop of rebuilding a field value.
    #[implements("FR-101-AC-21")]
    pub fn unpack(
        &self,
        packed: &PackedModelState,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelState>, Stop> {
        if self.schema != packed.schema {
            return Ok(None);
        }
        match &packed.data {
            PackedStateData::Fixed(bytes) => self.unpack_bytes(bytes, bounds, storage),
            PackedStateData::Complete(_) => match packed.row_view() {
                Ok(row) if row.payload_count() == 0 => {
                    self.unpack_bytes(row.bytes(), bounds, storage)
                }
                _ => Ok(None),
            },
        }
    }

    pub(super) fn unpack_bytes(
        &self,
        bytes: &[u8],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<ModelState>, Stop> {
        if let Some(probe) = self.probe.as_ref().and_then(std::sync::Weak::upgrade) {
            probe.row_unpacked();
        }
        let Some(mut reader) = BitReader::new(bytes, self.schema.bit_len) else {
            return Ok(None);
        };
        let mut populations = BTreeMap::new();
        for population in &self.schema.populations {
            bounds.poll()?;
            let mut members = BTreeMap::new();
            for object in &population.objects {
                let Some(present) = reader.read_bit() else {
                    return Ok(None);
                };
                if !present {
                    if reader
                        .skip(usize::from(object.type_bits) + object.payload_bits)
                        .is_none()
                    {
                        return Ok(None);
                    }
                    continue;
                }
                let Some(variant) = reader
                    .read(object.type_bits)
                    .and_then(|index| usize::try_from(index).ok())
                    .and_then(|index| object.variants.get(index))
                else {
                    return Ok(None);
                };
                let start = reader.bit_index;
                let mut fields = BTreeMap::new();
                for field in &variant.fields {
                    let present = if field.optional {
                        match reader.read_bit() {
                            Some(present) => present,
                            None => return Ok(None),
                        }
                    } else {
                        true
                    };
                    if present {
                        let Some(value) = field.value.unpack(&mut reader, bounds, storage)? else {
                            return Ok(None);
                        };
                        fields.insert(
                            field.key.clone(),
                            StorageBox::admitted(value, bounds, storage)?,
                        );
                    } else if reader
                        .skip(field.value.bit_len().expect("validated field"))
                        .is_none()
                    {
                        return Ok(None);
                    }
                }
                if object
                    .payload_bits
                    .checked_sub(reader.bit_index - start)
                    .and_then(|padding| reader.skip(padding))
                    .is_none()
                {
                    return Ok(None);
                }
                members.insert(
                    Arc::<str>::from(object.key.as_str()),
                    Arc::new(StateObject {
                        type_identity: variant.identity.clone(),
                        fields,
                    }),
                );
            }
            populations.insert(population.key.clone(), Arc::new(members));
        }
        Ok(
            (reader.bit_index == self.schema.bit_len).then_some(ModelState {
                populations,
                extents: Vec::new(),
            }),
        )
    }
}

impl PackedLayout {
    #[implements("FR-1097-AC-7")]
    pub(super) fn checked_fixed_row<'a>(
        &self,
        bytes: &'a [u8],
    ) -> Result<RowRef<'a>, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        if self.schema.graph_component.is_some() {
            return Err(RowLayoutError::new(RowLayoutErrorCode::InvalidSchema));
        }
        let row = RowRef::try_from_bytes(bytes, self.schema.row).map_err(Self::row_error)?;
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding);
        let mut reader = BitReader::new(bytes, self.schema.bit_len).ok_or_else(invalid)?;
        for object in self.schema.populations.iter().flat_map(|p| &p.objects) {
            if !reader.read_bit().ok_or_else(invalid)? {
                read_zero_bits(
                    &mut reader,
                    usize::from(object.type_bits) + object.payload_bits,
                )
                .ok_or_else(invalid)?;
                continue;
            }
            let variant = reader
                .read(object.type_bits)
                .and_then(|index| usize::try_from(index).ok())
                .and_then(|index| object.variants.get(index))
                .ok_or_else(invalid)?;
            for field in &variant.fields {
                let width = field.value.bit_len().ok_or_else(invalid)?;
                if field.optional && !reader.read_bit().ok_or_else(invalid)? {
                    read_zero_bits(&mut reader, width).ok_or_else(invalid)?;
                } else {
                    self.validate_fixed_value(row, &field.value, reader.bit_index)?;
                    reader.skip(width).ok_or_else(invalid)?;
                }
            }
            read_zero_bits(
                &mut reader,
                object
                    .payload_bits
                    .checked_sub(variant.bit_len)
                    .ok_or_else(invalid)?,
            )
            .ok_or_else(invalid)?;
        }
        if reader.bit_index != self.schema.bit_len {
            return Err(invalid());
        }
        self.schema
            .payload_issuer
            .checked_fixed(bytes)
            .map_err(Self::row_error)
    }

    #[implements("FR-1097-AC-7")]
    fn checked_loan<'a>(
        &self,
        row: RowRef<'a>,
    ) -> Result<RowRef<'a>, super::super::runtime_contract::RowLayoutError> {
        if row.issued_by_layout() || row.payload_count() != 0 {
            row.check_publication().map_err(Self::row_error)?;
            Ok(row)
        } else {
            self.checked_fixed_row(row.bytes())
        }
    }

    fn read_fixed_value<'a>(
        &'a self,
        row: RowRef<'a>,
        value_type: &'a PackedValueType,
        offset: usize,
    ) -> Result<
        fsl_eval_kernel::row_view::ValueRef<'a>,
        super::super::runtime_contract::RowLayoutError,
    > {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::ValueRef;

        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidLength);
        let value = match value_type {
            PackedValueType::Boolean => {
                ValueRef::Bool(read_row_bit(row.bytes(), offset).ok_or_else(invalid)?)
            }
            PackedValueType::Binary64 => {
                ValueRef::Binary64Bits(read_row_bits(row.bytes(), offset, 64).ok_or_else(invalid)?)
            }
            PackedValueType::Integer {
                lower,
                bits,
                maximum_offset,
                ..
            } => {
                let encoded = read_row_bits(row.bytes(), offset, *bits).ok_or_else(invalid)?;
                if encoded > *maximum_offset {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                ValueRef::BoundedInteger {
                    lower: &**lower,
                    offset: encoded,
                }
            }
            PackedValueType::Enum {
                declaration,
                variants,
                bits,
                ..
            } => {
                let ordinal = read_row_bits(row.bytes(), offset, *bits).ok_or_else(invalid)?;
                if usize::try_from(ordinal)
                    .ok()
                    .is_none_or(|index| index >= variants.len())
                {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                let family = self
                    .enum_family_bytes(declaration)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                ValueRef::Enumeration {
                    family,
                    ordinal: u128::from(ordinal),
                }
            }
            PackedValueType::Reference {
                references,
                identity_bytes,
                bits,
                ..
            } => {
                let ordinal =
                    usize::try_from(read_row_bits(row.bytes(), offset, *bits).ok_or_else(invalid)?)
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let reference = references
                    .get(ordinal)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding))?;
                let identity = identity_bytes
                    .get(ordinal)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                ValueRef::Reference(self.schema.payload_issuer.reference(
                    reference.object().as_str(),
                    reference.object_type(),
                    RowReferenceUniverse::Node(reference.universe().root_type()),
                    identity,
                ))
            }
            PackedValueType::Option { .. } => {
                match read_row_bits(row.bytes(), offset, 2).ok_or_else(invalid)? {
                    0 => ValueRef::Null,
                    1 => ValueRef::FixedOptional { has_value: false },
                    2 => ValueRef::FixedOptional { has_value: true },
                    _ => {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                    }
                }
            }
            PackedValueType::Collection {
                kind,
                minimum,
                maximum,
                length_bits,
                ..
            } => {
                let length =
                    read_row_bits(row.bytes(), offset, *length_bits).ok_or_else(invalid)?;
                if length < *minimum || length > *maximum {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                ValueRef::FixedCollection {
                    kind: *kind,
                    length,
                }
            }
            PackedValueType::Map {
                minimum,
                maximum,
                length_bits,
                ..
            } => {
                let length =
                    read_row_bits(row.bytes(), offset, *length_bits).ok_or_else(invalid)?;
                if length < *minimum || length > *maximum {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                ValueRef::FixedMap { length }
            }
            PackedValueType::Dynamic(_) => {
                return Err(RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain));
            }
        };
        Ok(value)
    }

    fn validate_fixed_value(
        &self,
        row: RowRef<'_>,
        value_type: &PackedValueType,
        offset: usize,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidLength);
        let _ = self.read_fixed_value(row, value_type, offset)?;
        match value_type {
            PackedValueType::Option { payload, .. } => {
                let state = read_row_bits(row.bytes(), offset, 2).ok_or_else(invalid)?;
                if state == 2 {
                    self.validate_fixed_value(
                        row,
                        payload,
                        offset.checked_add(2).ok_or_else(invalid)?,
                    )?;
                } else if state <= 1 {
                    let width = payload.bit_len().ok_or_else(|| {
                        RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain)
                    })?;
                    if !row_bits_are_zero(
                        row.bytes(),
                        offset.checked_add(2).ok_or_else(invalid)?,
                        width,
                    )
                    .ok_or_else(invalid)?
                    {
                        return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                    }
                } else {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
            }
            PackedValueType::Collection {
                kind,
                minimum,
                maximum,
                length_bits,
                element,
                ..
            } => {
                let count = read_row_bits(row.bytes(), offset, *length_bits).ok_or_else(invalid)?;
                if count < *minimum || count > *maximum {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                let element_bits = element
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let base = offset
                    .checked_add(usize::from(*length_bits))
                    .ok_or_else(invalid)?;
                let count = usize::try_from(count).map_err(|_| invalid())?;
                let maximum = usize::try_from(*maximum).map_err(|_| invalid())?;
                for index in 0..count {
                    let element_offset = base
                        .checked_add(index.checked_mul(element_bits).ok_or_else(invalid)?)
                        .ok_or_else(invalid)?;
                    self.validate_fixed_value(row, element, element_offset)?;
                    if index > 0 && matches!(kind, CollectionKind::Set | CollectionKind::Bag) {
                        let previous_offset = element_offset
                            .checked_sub(element_bits)
                            .ok_or_else(invalid)?;
                        let order = element
                            .compare_canonical_bits(
                                row.bytes(),
                                previous_offset,
                                row.bytes(),
                                element_offset,
                                None,
                            )
                            .map_err(RowLayoutError::stopped)?
                            .ok_or_else(invalid)?;
                        if order.is_gt() || (*kind == CollectionKind::Set && order.is_eq()) {
                            return Err(RowLayoutError::new(
                                RowLayoutErrorCode::NonCanonicalPadding,
                            ));
                        }
                    }
                    if index > 0 && *kind == CollectionKind::OrderedSet {
                        let mut previous = base;
                        for _ in 0..index {
                            if equal_bit_ranges(row.bytes(), previous, element_offset, element_bits)
                                .ok_or_else(invalid)?
                            {
                                return Err(RowLayoutError::new(
                                    RowLayoutErrorCode::NonCanonicalPadding,
                                ));
                            }
                            previous = previous.checked_add(element_bits).ok_or_else(invalid)?;
                        }
                    }
                }
                let unused_start = base
                    .checked_add(count.checked_mul(element_bits).ok_or_else(invalid)?)
                    .ok_or_else(invalid)?;
                let unused = maximum
                    .checked_sub(count)
                    .and_then(|n| n.checked_mul(element_bits))
                    .ok_or_else(invalid)?;
                if !row_bits_are_zero(row.bytes(), unused_start, unused).ok_or_else(invalid)? {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
            }
            PackedValueType::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                ..
            } => {
                let count = read_row_bits(row.bytes(), offset, *length_bits).ok_or_else(invalid)?;
                if count < *minimum || count > *maximum {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
                let key_bits = key
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let value_bits = value
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let slot_bits = key_bits.checked_add(value_bits).ok_or_else(invalid)?;
                let base = offset
                    .checked_add(usize::from(*length_bits))
                    .ok_or_else(invalid)?;
                let count = usize::try_from(count).map_err(|_| invalid())?;
                let maximum = usize::try_from(*maximum).map_err(|_| invalid())?;
                for index in 0..count {
                    let slot = base
                        .checked_add(index.checked_mul(slot_bits).ok_or_else(invalid)?)
                        .ok_or_else(invalid)?;
                    self.validate_fixed_value(row, key, slot)?;
                    self.validate_fixed_value(
                        row,
                        value,
                        slot.checked_add(key_bits).ok_or_else(invalid)?,
                    )?;
                    if index > 0 {
                        let previous = base
                            .checked_add((index - 1).checked_mul(slot_bits).ok_or_else(invalid)?)
                            .ok_or_else(invalid)?;
                        let order = key
                            .compare_canonical_bits(row.bytes(), previous, row.bytes(), slot, None)
                            .map_err(RowLayoutError::stopped)?
                            .ok_or_else(invalid)?;
                        if order != Ordering::Less {
                            return Err(RowLayoutError::new(
                                RowLayoutErrorCode::NonCanonicalPadding,
                            ));
                        }
                    }
                }
                let unused_start = base
                    .checked_add(count.checked_mul(slot_bits).ok_or_else(invalid)?)
                    .ok_or_else(invalid)?;
                let unused = maximum
                    .checked_sub(count)
                    .and_then(|n| n.checked_mul(slot_bits))
                    .ok_or_else(invalid)?;
                if !row_bits_are_zero(row.bytes(), unused_start, unused).ok_or_else(invalid)? {
                    return Err(RowLayoutError::new(RowLayoutErrorCode::NonCanonicalPadding));
                }
            }
            _ => {}
        }
        Ok(())
    }

    fn visit_fixed_children<'a>(
        &'a self,
        row: RowRef<'a>,
        value_type: &'a PackedValueType,
        offset: usize,
        path: &[fsl_eval_kernel::row_view::ValueSelector],
        visit: &mut impl FnMut(
            fsl_eval_kernel::row_view::ValueChild<'a>,
        ) -> Result<(), super::super::runtime_contract::RowLayoutError>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::{ValueChild, ValueSelector};
        let invalid = || RowLayoutError::new(RowLayoutErrorCode::InvalidPath);

        // Validate the complete subtree before lending its first child.
        self.validate_fixed_value(row, value_type, offset)?;
        match value_type {
            PackedValueType::Option { payload, .. } => {
                let state = read_row_bits(row.bytes(), offset, 2)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                if state != 2 {
                    return if path.is_empty() {
                        Ok(())
                    } else {
                        Err(invalid())
                    };
                }
                let child_offset = offset
                    .checked_add(2)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let child = self.read_fixed_value(row, payload, child_offset)?;
                if path.is_empty() {
                    visit(ValueChild {
                        selector: ValueSelector::Payload,
                        value: child,
                        member: None,
                        multiplicity: None,
                    })
                } else if path.first() == Some(&ValueSelector::Payload) {
                    self.visit_fixed_children(row, payload, child_offset, &path[1..], visit)
                } else {
                    Err(invalid())
                }
            }
            PackedValueType::Collection {
                kind,
                length_bits,
                element,
                ..
            } => {
                let length = read_row_bits(row.bytes(), offset, *length_bits)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let element_bits = element
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let base = offset
                    .checked_add(usize::from(*length_bits))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let length = usize::try_from(length)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let mut index = 0;
                let mut selected = path.is_empty();
                while index < length {
                    let child_offset = base
                        .checked_add(index.checked_mul(element_bits).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                        })?)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let selector = ValueSelector::Element(
                        u64::try_from(index)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?,
                    );
                    let child = self.read_fixed_value(row, element, child_offset)?;
                    let mut next_index = index
                        .checked_add(1)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    if *kind == CollectionKind::Bag {
                        while next_index < length {
                            let next_offset = base
                                .checked_add(next_index.checked_mul(element_bits).ok_or_else(
                                    || RowLayoutError::new(RowLayoutErrorCode::InvalidLength),
                                )?)
                                .ok_or_else(|| {
                                    RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                                })?;
                            if !equal_bit_ranges(
                                row.bytes(),
                                child_offset,
                                next_offset,
                                element_bits,
                            )
                            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?
                            {
                                break;
                            }
                            next_index = next_index.checked_add(1).ok_or_else(|| {
                                RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                            })?;
                        }
                    }
                    let multiplicity = if *kind == CollectionKind::Bag {
                        let count = u64::try_from(next_index - index)
                            .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                        Some(std::num::NonZeroU64::new(count).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::InvalidSchema)
                        })?)
                    } else {
                        None
                    };
                    if path.is_empty() {
                        visit(ValueChild {
                            selector,
                            value: child,
                            member: None,
                            multiplicity,
                        })?;
                    } else if path.first() == Some(&selector) {
                        selected = true;
                        self.visit_fixed_children(row, element, child_offset, &path[1..], visit)?;
                    }
                    index = next_index;
                }
                if !selected {
                    return Err(invalid());
                }
                Ok(())
            }
            PackedValueType::Map {
                length_bits,
                key,
                value,
                ..
            } => {
                let length = read_row_bits(row.bytes(), offset, *length_bits)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let key_bits = key
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let value_bits = value
                    .bit_len()
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnsupportedDomain))?;
                let slot_bits = key_bits
                    .checked_add(value_bits)
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let base = offset
                    .checked_add(usize::from(*length_bits))
                    .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                let length = usize::try_from(length)
                    .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                for index in 0..length {
                    let index_u64 = u64::try_from(index)
                        .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let slot = base
                        .checked_add(index.checked_mul(slot_bits).ok_or_else(|| {
                            RowLayoutError::new(RowLayoutErrorCode::InvalidLength)
                        })?)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let key_offset = slot;
                    let value_offset = slot
                        .checked_add(key_bits)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
                    let key_selector = ValueSelector::Key(index_u64);
                    let value_selector = ValueSelector::Mapped(index_u64);
                    if path.is_empty() {
                        visit(ValueChild {
                            selector: key_selector,
                            value: self.read_fixed_value(row, key, key_offset)?,
                            member: None,
                            multiplicity: None,
                        })?;
                        visit(ValueChild {
                            selector: value_selector,
                            value: self.read_fixed_value(row, value, value_offset)?,
                            member: None,
                            multiplicity: None,
                        })?;
                    } else if path.first() == Some(&key_selector) {
                        self.visit_fixed_children(row, key, key_offset, &path[1..], visit)?;
                    } else if path.first() == Some(&value_selector) {
                        self.visit_fixed_children(row, value, value_offset, &path[1..], visit)?;
                    }
                }
                if !path.is_empty()
                    && !matches!(path.first(), Some(ValueSelector::Key(index) | ValueSelector::Mapped(index))
                        if usize::try_from(*index).ok().is_some_and(|index| index < length))
                {
                    return Err(invalid());
                }
                Ok(())
            }
            _ if path.is_empty() => Ok(()),
            _ => Err(invalid()),
        }
    }
}

impl PackedLayout {
    #[implements("FR-1097-AC-7")]
    pub(super) fn encode_borrowed(
        &self,
        state: &ModelSimState,
        out: &mut CheckedRowBuffer,
        eval: &crate::context::EvalContext<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        self.encode_borrowed_admitted(state, out, eval, &mut |_, _| Ok(()))
    }

    pub(super) fn encode_borrowed_admitted(
        &self,
        state: &ModelSimState,
        out: &mut CheckedRowBuffer,
        eval: &crate::context::EvalContext<'_>,
        admit: &mut AdmitRowPayload<'_>,
    ) -> Result<(), PackedLayoutEncodeError> {
        use super::super::runtime_contract::RowLayout;
        out.write(|buffer, graph_lease| {
            self.encode_packed_fields(
                state,
                buffer,
                eval.bounds(),
                self.schema.graph_component.as_ref().map(|_| GraphRowWrite {
                    builder: eval.builder(),
                    lease: graph_lease,
                }),
                admit,
            )?;
            match buffer.try_row(self.schema.row) {
                Ok(_) => Ok(()),
                Err(error) => {
                    buffer.clear();
                    Err(error.into())
                }
            }
        })
    }

    fn encode_packed_fields(
        &self,
        state: &ModelSimState,
        out: &mut RowBuffer,
        bounds: &Bounds,
        graph_write: Option<GraphRowWrite<'_>>,
        admit: &mut AdmitRowPayload<'_>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let fail = |code| RowLayoutError::new(code);
        out.clear();
        if state.admitted_elsewhere(&self.schema.model_owner) {
            return Err(fail(RowLayoutErrorCode::WrongSchema));
        }
        let graph = match &self.schema.graph_component {
            Some(component) => Some((
                component,
                graph_write.ok_or_else(|| fail(RowLayoutErrorCode::UnsupportedDomain))?,
            )),
            None => None,
        };
        let mut pending_output = ClearRowBufferOnDrop {
            buffer: out,
            committed: false,
        };
        let out = &mut *pending_output.buffer;
        if self.schema.graph_component.is_none() && !state.state().extents.is_empty() {
            // Relationship extents remain on the canonical key fallback until
            // their complete encode-and-restore shape is part of this layout.
            return Err(fail(RowLayoutErrorCode::UnsupportedDomain));
        }
        let writer_bytes = BitWriter::byte_capacity(self.schema.bit_len)
            .ok_or_else(|| fail(RowLayoutErrorCode::Allocation))?;
        let mut size = RowPayloadSizes::default();
        admit(0, writer_bytes)?;
        let mut writer = BitWriter::with_capacity(self.schema.bit_len)
            .map_err(|_| fail(RowLayoutErrorCode::Allocation))?;
        let mut admit_with_writer =
            |payload, scratch: usize| admit(payload, writer_bytes.saturating_add(scratch));
        for key in state.state().populations.keys() {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            if !self
                .schema
                .populations
                .iter()
                .any(|population| population.key == *key)
            {
                return Err(fail(RowLayoutErrorCode::UnknownTarget));
            }
        }
        for population in &self.schema.populations {
            bounds.poll().map_err(RowLayoutError::stopped)?;
            let objects = state.state().populations.get(&population.key);
            if objects.is_none() && self.schema.graph_component.is_none() {
                // This schema has no presence bit for the population itself.
                // Publishing an omitted population as an empty present one
                // would collapse two distinct semantic keys.
                return Err(fail(RowLayoutErrorCode::UnsupportedDomain));
            }
            for key in objects.into_iter().flat_map(|members| members.keys()) {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                if !population
                    .objects
                    .iter()
                    .any(|object| object.key == key.as_ref())
                {
                    return Err(fail(RowLayoutErrorCode::UnknownTarget));
                }
            }
            for object in &population.objects {
                bounds.poll().map_err(RowLayoutError::stopped)?;
                let Some(value) = objects.and_then(|objects| objects.get(object.key.as_str()))
                else {
                    writer.write_bit(false);
                    writer.write(0, object.type_bits);
                    writer.write_zeroes(object.payload_bits);
                    if writer.failed {
                        return Err(fail(RowLayoutErrorCode::InvalidLength));
                    }
                    continue;
                };
                let variant_index = object
                    .variants
                    .iter()
                    .position(|variant| variant.identity == value.type_identity)
                    .ok_or_else(|| fail(RowLayoutErrorCode::UnknownTarget))?;
                writer.write_bit(true);
                writer.write(
                    u64::try_from(variant_index)
                        .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?,
                    object.type_bits,
                );
                let variant = object
                    .variants
                    .get(variant_index)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                for key in value.fields.keys() {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    if !variant.fields.iter().any(|field| field.key == *key) {
                        return Err(fail(RowLayoutErrorCode::UnknownField));
                    }
                }
                for (field_index, field) in variant.fields.iter().enumerate() {
                    bounds.poll().map_err(RowLayoutError::stopped)?;
                    let field_value = value.fields.get(&field.key);
                    if field.optional {
                        writer.write_bit(field_value.is_some());
                    } else if field_value.is_none() {
                        return Err(fail(RowLayoutErrorCode::InvalidPath));
                    }
                    let Some(field_value) = field_value else {
                        writer.write_zeroes(
                            field
                                .value
                                .bit_len()
                                .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?,
                        );
                        continue;
                    };
                    let field_value = &**field_value;
                    match (&field.value, field_value) {
                        (PackedValueType::Dynamic(value_type), value) => {
                            let ordinal = u32::try_from(field_index)
                                .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?;
                            let payload = self.payload_for_typed_value_admitted(
                                value,
                                value_type,
                                ordinal,
                                bounds,
                                &mut |scratch| admit_with_writer(size.total(), scratch),
                            )?;
                            let loans = ClockLoans {
                                root: &payload.bytes,
                                clocks: &payload.clocks,
                            };
                            self.validate_payload_tree(loans, &payload.bytes, value_type)?;
                            size.reserve_slot(
                                out,
                                payload.capacity_bytes(),
                                true,
                                &mut admit_with_writer,
                            )?;
                            let location = self
                                .schema
                                .payload_issuer
                                .push_owned_checked_payload(out, payload.bytes, payload.clocks)
                                .map_err(|_| fail(RowLayoutErrorCode::Allocation))?;
                            writer.write(location.segment().index(), 64);
                        }
                        (value_type, value) => {
                            if value_type
                                .pack_no_storage(value, &mut writer, bounds, &mut |scratch| {
                                    admit_with_writer(size.total(), scratch)
                                })?
                                .is_none()
                            {
                                return Err(fail(RowLayoutErrorCode::UnsupportedDomain));
                            }
                        }
                    }
                }
                let used = variant.bit_len;
                let padding = object
                    .payload_bits
                    .checked_sub(used)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                writer.write_zeroes(padding);
            }
        }
        if writer.failed || writer.bit_len != self.schema.bit_len {
            return Err(fail(RowLayoutErrorCode::InvalidLength));
        }
        out.try_extend_from_slice(&writer.bytes)
            .map_err(|_| fail(RowLayoutErrorCode::Allocation))?;
        drop(writer);
        admit(size.total(), 0)?;
        if let Some((component, write)) = graph {
            let present = self
                .schema
                .populations
                .iter()
                .map(|population| state.state().populations.contains_key(&population.key));
            let (bytes, payload) = graph_component::encode(
                present,
                &state.state().extents,
                |key| {
                    component
                        .relationships
                        .binary_search(key)
                        .ok()
                        .and_then(|index| u32::try_from(index).ok())
                },
                |reference| component.reference_ordinal(reference),
                bounds,
                write.builder,
                &mut |capacity, scratch| admit(size.total().saturating_add(capacity), scratch),
            )?;
            size.reserve_slot(out, bytes.capacity(), true, admit)?;
            self.schema
                .payload_issuer
                .push_owned_component(out, component.id, bytes)
                .map_err(super::super::runtime_contract::RowLayoutError::from)?;
            *write.lease = Some(payload);
        }
        self.schema
            .payload_issuer
            .finish(out)
            .map_err(Self::row_error)?;
        pending_output.committed = true;
        Ok(())
    }
}

impl super::super::runtime_contract::RowLayout for PackedLayout {
    type Input<'a> = ModelSystem<'a>;
    type State<'a> = ModelSimState;

    fn try_new(
        input: &Self::Input<'_>,
        bounds: &Bounds,
    ) -> Result<Self, super::super::runtime_contract::RowLayoutError> {
        Self::from_model_system(input, bounds)
    }

    fn schema(&self) -> RowSchema {
        self.schema.row
    }

    fn validate<'a>(
        &self,
        bytes: &'a [u8],
    ) -> Result<RowRef<'a>, super::super::runtime_contract::RowLayoutError> {
        self.checked_fixed_row(bytes)
    }

    fn encode_fields(
        &self,
        state: &Self::State<'_>,
        out: &mut RowBuffer,
        bounds: &Bounds,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        self.encode_packed_fields(state, out, bounds, None, &mut |_, _| Ok(()))
    }

    #[implements("FR-1097-AC-7")]
    fn field(
        &self,
        field: FieldId,
    ) -> Result<fsl_eval_kernel::row_view::RowField, super::super::runtime_contract::RowLayoutError>
    {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        if field.schema_id() != self.schema.row.id() {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        }
        let Some((descriptor, _)) = self.field_slot(field) else {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
        };
        let end = descriptor
            .bit_offset
            .checked_add(descriptor.bit_len)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
        let start = descriptor.bit_offset / 8;
        let end = end.div_ceil(8);
        self.schema
            .payload_issuer
            .field(field, start, end)
            .map_err(Self::row_error)
    }

    fn object(
        &self,
        object: fsl_eval_kernel::row_view::RowObjectId,
    ) -> Result<fsl_eval_kernel::row_view::RowObject, super::super::runtime_contract::RowLayoutError>
    {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        if self.object_descriptor(object).is_none() {
            return Err(RowLayoutError::new(
                if object.schema_id() != self.schema.row.id() {
                    RowLayoutErrorCode::WrongSchema
                } else {
                    RowLayoutErrorCode::UnknownTarget
                },
            ));
        }
        self.schema
            .payload_issuer
            .object(object)
            .map_err(Self::row_error)
    }

    #[implements("FR-1097-AC-7")]
    fn contains(
        &self,
        row: RowRef<'_>,
        object: &fsl_eval_kernel::row_view::RowObject,
    ) -> Result<bool, super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        if row.schema() != self.schema.row || object.schema_id() != self.schema.row.id() {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        }
        let row = self.checked_loan(row)?;
        let descriptor = self
            .object_descriptor(object.id())
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::UnknownTarget))?;
        let present = read_row_bit(row.bytes(), descriptor.bit_offset)
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
        Ok(present)
    }

    #[implements("FR-1097-AC-7")]
    fn variant<'a>(
        &'a self,
        row: RowRef<'_>,
        object: &fsl_eval_kernel::row_view::RowObject,
    ) -> Result<
        Option<fsl_eval_kernel::row_view::RowVariant<'a>>,
        super::super::runtime_contract::RowLayoutError,
    > {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let fail = |code| RowLayoutError::new(code);
        if row.schema() != self.schema.row || object.schema_id() != self.schema.row.id() {
            return Err(fail(RowLayoutErrorCode::WrongSchema));
        }
        let descriptor = self
            .object_descriptor(object.id())
            .ok_or_else(|| fail(RowLayoutErrorCode::UnknownTarget))?;
        if !self.contains(row, object)? {
            return Ok(None);
        }
        let packed_object = self
            .schema
            .populations
            .get(descriptor.population)
            .and_then(|population| population.objects.get(descriptor.object))
            .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
        let variant_offset = descriptor
            .bit_offset
            .checked_add(1)
            .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
        let ordinal = u32::try_from(
            read_row_bits(row.bytes(), variant_offset, packed_object.type_bits)
                .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
        )
        .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?;
        let variant = packed_object
            .variants
            .get(usize::try_from(ordinal).map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?)
            .ok_or_else(|| fail(RowLayoutErrorCode::NonCanonicalPadding))?;
        self.schema
            .payload_issuer
            .variant(object.id(), &variant.identity, ordinal)
            .map(Some)
            .map_err(Self::row_error)
    }

    #[implements("FR-1097-AC-7")]
    fn read<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &fsl_eval_kernel::row_view::RowField,
    ) -> Result<
        fsl_eval_kernel::row_view::ValueRef<'a>,
        super::super::runtime_contract::RowLayoutError,
    > {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        use fsl_eval_kernel::row_view::ValueRef;
        let fail = |code| RowLayoutError::new(code);
        if row.schema() != self.schema.row {
            return Err(fail(RowLayoutErrorCode::WrongSchema));
        }
        let row = self.checked_loan(row)?;
        if field.schema_id() != self.schema.row.id() {
            return Err(fail(RowLayoutErrorCode::WrongSchema));
        }
        let Some((descriptor, packed_field)) = self.field_slot(field.id()) else {
            return Err(fail(RowLayoutErrorCode::UnknownField));
        };
        let object = self
            .schema
            .populations
            .get(descriptor.population)
            .and_then(|population| population.objects.get(descriptor.object))
            .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
        if !read_row_bit(row.bytes(), descriptor.object_bit_offset)
            .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?
        {
            return Err(fail(RowLayoutErrorCode::UnknownTarget));
        }
        let variant_offset = descriptor
            .object_bit_offset
            .checked_add(1)
            .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
        let selected_variant = usize::try_from(
            read_row_bits(row.bytes(), variant_offset, object.type_bits)
                .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
        )
        .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?;
        object
            .variants
            .get(selected_variant)
            .ok_or_else(|| fail(RowLayoutErrorCode::NonCanonicalPadding))?;
        if selected_variant != descriptor.variant {
            return Err(fail(RowLayoutErrorCode::UnknownTarget));
        }
        // A prepared scalar read validates the selected object and target
        // field only. Whole-row and sibling-field validation happens before
        // publication, not on every field lookup.
        let mut offset = descriptor.bit_offset;
        if packed_field.optional {
            let present = read_row_bit(row.bytes(), offset)
                .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
            offset = offset
                .checked_add(1)
                .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
            if !present {
                let width = packed_field
                    .value
                    .bit_len()
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                if !row_bits_are_zero(row.bytes(), offset, width)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?
                {
                    return Err(fail(RowLayoutErrorCode::NonCanonicalPadding));
                }
                return Ok(ValueRef::Absent);
            }
        }
        match &packed_field.value {
            PackedValueType::Boolean => Ok(ValueRef::Bool(
                read_row_bit(row.bytes(), offset)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
            )),
            PackedValueType::Binary64 => Ok(ValueRef::Binary64Bits(
                read_row_bits(row.bytes(), offset, 64)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
            )),
            PackedValueType::Integer {
                lower,
                bits,
                maximum_offset,
                ..
            } => {
                let offset = read_row_bits(row.bytes(), offset, *bits)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
                if offset > *maximum_offset {
                    return Err(fail(RowLayoutErrorCode::NonCanonicalPadding));
                }
                Ok(ValueRef::BoundedInteger {
                    lower: &**lower,
                    offset,
                })
            }
            PackedValueType::Enum {
                declaration,
                variants,
                bits,
                ..
            } => {
                let ordinal = read_row_bits(row.bytes(), offset, *bits)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?;
                if usize::try_from(ordinal)
                    .ok()
                    .is_none_or(|index| index >= variants.len())
                {
                    return Err(fail(RowLayoutErrorCode::NonCanonicalPadding));
                }
                let family = self
                    .enum_family_bytes(declaration)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                Ok(ValueRef::Enumeration {
                    family,
                    ordinal: u128::from(ordinal),
                })
            }
            PackedValueType::Reference {
                references,
                identity_bytes,
                bits,
                ..
            } => {
                let ordinal = usize::try_from(
                    read_row_bits(row.bytes(), offset, *bits)
                        .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
                )
                .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?;
                let reference = references
                    .get(ordinal)
                    .ok_or_else(|| fail(RowLayoutErrorCode::NonCanonicalPadding))?;
                let identity = identity_bytes
                    .get(ordinal)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                Ok(ValueRef::Reference(self.schema.payload_issuer.reference(
                    reference.object().as_str(),
                    reference.object_type(),
                    RowReferenceUniverse::Node(reference.universe().root_type()),
                    identity,
                )))
            }
            PackedValueType::Dynamic(value_type) => {
                let ordinal = usize::try_from(
                    read_row_bits(row.bytes(), offset, 64)
                        .ok_or_else(|| fail(RowLayoutErrorCode::InvalidLength))?,
                )
                .map_err(|_| fail(RowLayoutErrorCode::InvalidLength))?;
                let payload = row.payload_at(ordinal).map_err(Self::row_error)?;
                let type_identity = payload
                    .get(..4)
                    .ok_or_else(|| fail(RowLayoutErrorCode::InvalidSchema))?;
                let encoded_field = u32::from_le_bytes(
                    type_identity
                        .try_into()
                        .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?,
                );
                if encoded_field
                    != u32::try_from(descriptor.field)
                        .map_err(|_| fail(RowLayoutErrorCode::InvalidSchema))?
                {
                    return Err(fail(RowLayoutErrorCode::InvalidSchema));
                }
                let loans = ClockLoans {
                    root: payload,
                    clocks: row.payload_clocks(ordinal).map_err(Self::row_error)?,
                };
                let value = self.payload_value(loans, payload, value_type)?;
                self.validate_payload_tree(loans, payload, value_type)?;
                Ok(value)
            }
            PackedValueType::Option { .. }
            | PackedValueType::Collection { .. }
            | PackedValueType::Map { .. } => {
                self.validate_fixed_value(row, &packed_field.value, offset)?;
                self.read_fixed_value(row, &packed_field.value, offset)
            }
        }
    }

    #[implements("FR-1097-AC-7")]
    fn visit_children<'a>(
        &'a self,
        row: RowRef<'a>,
        field: &fsl_eval_kernel::row_view::RowField,
        path: &[fsl_eval_kernel::row_view::ValueSelector],
        mut visit: impl FnMut(
            fsl_eval_kernel::row_view::ValueChild<'a>,
        ) -> Result<(), super::super::runtime_contract::RowLayoutError>,
    ) -> Result<(), super::super::runtime_contract::RowLayoutError> {
        use super::super::runtime_contract::{RowLayoutError, RowLayoutErrorCode};
        let value = self.read(row, field)?;
        if path.iter().any(|selector| matches!(selector,
            fsl_eval_kernel::row_view::ValueSelector::Field(id) if id.schema_id() != self.schema.row.id()
        )) {
            return Err(RowLayoutError::new(RowLayoutErrorCode::WrongSchema));
        }
        if matches!(
            value,
            fsl_eval_kernel::row_view::ValueRef::Absent | fsl_eval_kernel::row_view::ValueRef::Null
        ) {
            return if path.is_empty() {
                Ok(())
            } else {
                Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath))
            };
        }
        let Some((descriptor, packed_field)) = self.field_slot(field.id()) else {
            return Err(RowLayoutError::new(RowLayoutErrorCode::UnknownField));
        };
        let root_offset = descriptor
            .bit_offset
            .checked_add(usize::from(packed_field.optional))
            .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?;
        match &packed_field.value {
            PackedValueType::Dynamic(value_type) => {
                let ordinal = usize::try_from(
                    read_row_bits(row.bytes(), root_offset, 64)
                        .ok_or_else(|| RowLayoutError::new(RowLayoutErrorCode::InvalidLength))?,
                )
                .map_err(|_| RowLayoutError::new(RowLayoutErrorCode::InvalidSchema))?;
                let payload = row.payload_at(ordinal).map_err(Self::row_error)?;
                self.visit_payload_children(
                    ClockLoans {
                        root: payload,
                        clocks: row.payload_clocks(ordinal).map_err(Self::row_error)?,
                    },
                    value,
                    payload,
                    value_type,
                    path,
                    &mut visit,
                )
            }
            PackedValueType::Option { .. }
            | PackedValueType::Collection { .. }
            | PackedValueType::Map { .. } => {
                self.visit_fixed_children(row, &packed_field.value, root_offset, path, &mut visit)
            }
            _ if path.is_empty() => Ok(()),
            _ => Err(RowLayoutError::new(RowLayoutErrorCode::InvalidPath)),
        }
    }
}

impl PackedSchema {
    #[implements("FR-101-AC-22")]
    fn estimated_resident_bytes(&self) -> usize {
        let mut bytes = std::mem::size_of::<Self>().saturating_add(
            self.populations
                .capacity()
                .saturating_mul(std::mem::size_of::<PackedPopulation>()),
        );
        for population in &self.populations {
            bytes = bytes
                .saturating_add(declaration_text_bytes(&population.key))
                .saturating_add(
                    population
                        .objects
                        .capacity()
                        .saturating_mul(std::mem::size_of::<PackedObject>()),
                );
            for object in &population.objects {
                bytes = bytes.saturating_add(object.key.capacity()).saturating_add(
                    object
                        .variants
                        .capacity()
                        .saturating_mul(std::mem::size_of::<PackedObjectType>()),
                );
                for variant in &object.variants {
                    bytes = bytes
                        .saturating_add(declaration_text_bytes(&variant.identity))
                        .saturating_add(
                            variant
                                .fields
                                .capacity()
                                .saturating_mul(std::mem::size_of::<PackedField>()),
                        );
                    for field in &variant.fields {
                        bytes = bytes
                            .saturating_add(declaration_text_bytes(&field.key))
                            .saturating_add(field.value.estimated_extra_resident_bytes());
                    }
                }
            }
        }
        bytes
            .saturating_add(
                self.reference_universes
                    .capacity()
                    .saturating_mul(size_of::<PreparedReferenceUniverse>()),
            )
            .saturating_add(
                self.reference_universes
                    .iter()
                    .fold(0usize, |total, entry| {
                        total.saturating_add(entry.bytes.capacity())
                    }),
            )
    }
}

fn declaration_text_bytes(key: &DeclarationKey) -> usize {
    key.package.capacity().saturating_add(key.node.capacity())
}

pub(super) fn canonical_integer_spelling(spelling: &str) -> bool {
    let digits = spelling.strip_prefix('-').unwrap_or(spelling);
    !digits.is_empty()
        && (digits == "0"
            || (digits.as_bytes()[0].is_ascii_digit()
                && digits.as_bytes()[0] != b'0'
                && digits.as_bytes().iter().all(u8::is_ascii_digit)))
        && !(spelling.starts_with('-') && digits == "0")
}

#[implements("FR-101-AC-21")]
fn fallible_vec<T>(capacity: usize) -> Result<Vec<T>, Stop> {
    let mut values = Vec::new();
    values.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: capacity.saturating_mul(std::mem::size_of::<T>()),
        })
    })?;
    Ok(values)
}

fn fallible_string(value: &str) -> Result<String, Stop> {
    let mut copied = String::new();
    copied.try_reserve_exact(value.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: value.len(),
        })
    })?;
    copied.push_str(value);
    Ok(copied)
}

fn fallible_declaration_key(key: &DeclarationKey) -> Result<DeclarationKey, Stop> {
    Ok(DeclarationKey {
        package: fallible_string(&key.package)?,
        node: fallible_string(&key.node)?,
    })
}

/// The result of one kernel operation, with its stop as the error.
fn completed<T>(outcome: Outcome<T>) -> Result<T, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

fn unsupported_native_field<E>(
    value: &PackedValueType,
    field: &DeclarationKey,
) -> Result<PackedLayoutProjectionError<E>, Stop> {
    use super::native_ir::NativeIrUnsupported;
    let kind = match value {
        PackedValueType::Collection {
            kind: CollectionKind::Sequence,
            ..
        } => NativeIrUnsupported::Sequence,
        PackedValueType::Collection { .. } => NativeIrUnsupported::Set,
        PackedValueType::Map { .. } => NativeIrUnsupported::Map,
        _ => NativeIrUnsupported::ValueShape,
    };
    Ok(PackedLayoutProjectionError::Unsupported {
        field: fallible_declaration_key(field)?,
        kind,
    })
}

impl PackedValueType {
    fn supports_exact_key(&self) -> bool {
        match self {
            Self::Boolean | Self::Integer { .. } | Self::Enum { .. } | Self::Reference { .. } => {
                true
            }
            Self::Option { payload, .. } => payload.supports_exact_key(),
            Self::Collection { element, .. } => element.supports_exact_key(),
            Self::Binary64 => true,
            Self::Map { key, value, .. } => key.supports_exact_key() && value.supports_exact_key(),
            Self::Dynamic(_) => false,
        }
    }

    /// Compare two already well-formed fixed values using the descriptor's
    /// Exact key order. This read-side form needs no run budget: every walk
    /// is bounded by the prepared finite bit layout.
    fn compare_canonical_bits(
        &self,
        left: &[u8],
        left_offset: usize,
        right: &[u8],
        right_offset: usize,
        bounds: Option<&Bounds>,
    ) -> Result<Option<Ordering>, Stop> {
        let ordering = match self {
            Self::Boolean => read_row_bit(left, left_offset)
                .zip(read_row_bit(right, right_offset))
                .map(|(left, right)| left.cmp(&right)),
            Self::Binary64 => read_row_bits(left, left_offset, 64)
                .zip(read_row_bits(right, right_offset, 64))
                .map(|(left, right)| {
                    IeeeValue::binary64(left)
                        .total_order_key()
                        .cmp(&IeeeValue::binary64(right).total_order_key())
                }),
            Self::Integer { bits, .. } => read_row_bits(left, left_offset, *bits)
                .zip(read_row_bits(right, right_offset, *bits))
                .map(|(left, right)| left.cmp(&right)),
            Self::Enum { variants, bits, .. } => {
                let left = read_row_bits(left, left_offset, *bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                let right = read_row_bits(right, right_offset, *bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                left.zip(right).and_then(|(left, right)| {
                    variants.get(left)?;
                    variants.get(right)?;
                    Some(left.cmp(&right))
                })
            }
            Self::Reference {
                references, bits, ..
            } => {
                let left = read_row_bits(left, left_offset, *bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                let right = read_row_bits(right, right_offset, *bits)
                    .and_then(|rank| usize::try_from(rank).ok());
                left.zip(right).and_then(|(left, right)| {
                    Some(references.get(left)?.cmp(references.get(right)?))
                })
            }
            Self::Option { payload, .. } => {
                let Some(left_state) = read_row_bits(left, left_offset, 2) else {
                    return Ok(None);
                };
                let Some(right_state) = read_row_bits(right, right_offset, 2) else {
                    return Ok(None);
                };
                match (left_state, right_state) {
                    (left, right) if left <= 1 && right <= 1 => Some(left.cmp(&right)),
                    (left, right) if left <= 1 && right == 2 => Some(Ordering::Less),
                    (2, right) if right <= 1 => Some(Ordering::Greater),
                    (2, 2) => {
                        let Some(left_payload) = left_offset.checked_add(2) else {
                            return Ok(None);
                        };
                        let Some(right_payload) = right_offset.checked_add(2) else {
                            return Ok(None);
                        };
                        return payload.compare_canonical_bits(
                            left,
                            left_payload,
                            right,
                            right_payload,
                            bounds,
                        );
                    }
                    _ => None,
                }
            }
            Self::Collection {
                minimum,
                maximum,
                length_bits,
                element,
                ..
            } => {
                let Some(left_count) = read_row_bits(left, left_offset, *length_bits) else {
                    return Ok(None);
                };
                let Some(right_count) = read_row_bits(right, right_offset, *length_bits) else {
                    return Ok(None);
                };
                if left_count < *minimum
                    || right_count < *minimum
                    || left_count > *maximum
                    || right_count > *maximum
                {
                    return Ok(None);
                }
                let Some(left_base) = left_offset.checked_add(usize::from(*length_bits)) else {
                    return Ok(None);
                };
                let Some(right_base) = right_offset.checked_add(usize::from(*length_bits)) else {
                    return Ok(None);
                };
                let Some(width) = element.bit_len() else {
                    return Ok(None);
                };
                let common = left_count.min(right_count);
                let Ok(common) = usize::try_from(common) else {
                    return Ok(None);
                };
                for index in 0..common {
                    if let Some(bounds) = bounds {
                        bounds.poll()?;
                    }
                    let Some(offset) = index.checked_mul(width) else {
                        return Ok(None);
                    };
                    let Some(left_offset) = left_base.checked_add(offset) else {
                        return Ok(None);
                    };
                    let Some(right_offset) = right_base.checked_add(offset) else {
                        return Ok(None);
                    };
                    match element.compare_canonical_bits(
                        left,
                        left_offset,
                        right,
                        right_offset,
                        bounds,
                    )? {
                        Some(Ordering::Equal) => {}
                        Some(ordering) => return Ok(Some(ordering)),
                        None => return Ok(None),
                    }
                }
                Some(left_count.cmp(&right_count))
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                ..
            } => {
                let Some(left_count) = read_row_bits(left, left_offset, *length_bits) else {
                    return Ok(None);
                };
                let Some(right_count) = read_row_bits(right, right_offset, *length_bits) else {
                    return Ok(None);
                };
                if left_count < *minimum
                    || right_count < *minimum
                    || left_count > *maximum
                    || right_count > *maximum
                {
                    return Ok(None);
                }
                let Some(left_base) = left_offset.checked_add(usize::from(*length_bits)) else {
                    return Ok(None);
                };
                let Some(right_base) = right_offset.checked_add(usize::from(*length_bits)) else {
                    return Ok(None);
                };
                let Some(key_width) = key.bit_len() else {
                    return Ok(None);
                };
                let Some(value_width) = value.bit_len() else {
                    return Ok(None);
                };
                let Some(slot_width) = key_width.checked_add(value_width) else {
                    return Ok(None);
                };
                let common = left_count.min(right_count);
                let Ok(common) = usize::try_from(common) else {
                    return Ok(None);
                };
                for index in 0..common {
                    if let Some(bounds) = bounds {
                        bounds.poll()?;
                    }
                    let Some(slot) = index.checked_mul(slot_width) else {
                        return Ok(None);
                    };
                    let Some(left_key) = left_base.checked_add(slot) else {
                        return Ok(None);
                    };
                    let Some(right_key) = right_base.checked_add(slot) else {
                        return Ok(None);
                    };
                    let Some(left_value) = left_key.checked_add(key_width) else {
                        return Ok(None);
                    };
                    let Some(right_value) = right_key.checked_add(key_width) else {
                        return Ok(None);
                    };
                    match key.compare_canonical_bits(left, left_key, right, right_key, bounds)? {
                        Some(Ordering::Equal) => {}
                        Some(ordering) => return Ok(Some(ordering)),
                        None => return Ok(None),
                    }
                    match value.compare_canonical_bits(
                        left,
                        left_value,
                        right,
                        right_value,
                        bounds,
                    )? {
                        Some(Ordering::Equal) => {}
                        Some(ordering) => return Ok(Some(ordering)),
                        None => return Ok(None),
                    }
                }
                Some(left_count.cmp(&right_count))
            }
            Self::Dynamic(_) => None,
        };
        Ok(ordering)
    }

    #[implements("FR-101-AC-21")]
    fn try_shared(value: Self) -> Result<SharedArc<Self>, Stop> {
        SharedArc::try_new(value).map_err(|_| {
            Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: std::mem::size_of::<Self>(),
            })
        })
    }

    #[implements("FR-101-AC-22")]
    fn estimated_resident_bytes(&self) -> usize {
        let inline = std::mem::size_of::<Self>();
        match self {
            Self::Boolean | Self::Binary64 | Self::Dynamic(_) => inline,
            Self::Integer { .. } => {
                inline.saturating_add(storage_box_allocation_bytes::<Integer>().saturating_mul(2))
            }
            Self::Enum { variants, .. } => inline.saturating_add(
                variants
                    .capacity()
                    .saturating_mul(std::mem::size_of::<filament_exact::VariantId>()),
            ),
            Self::Reference {
                references,
                identity_bytes,
                ..
            } => inline
                .saturating_add(
                    references
                        .capacity()
                        .saturating_mul(std::mem::size_of::<ObjectReference>()),
                )
                .saturating_add(identity_bytes.iter().map(Vec::capacity).sum::<usize>()),
            Self::Option {
                payload,
                payload_type,
            } => inline
                .saturating_add(payload.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**payload_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
            Self::Collection {
                element,
                collection_type,
                ..
            } => inline
                .saturating_add(element.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**collection_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
            Self::Map {
                key,
                value,
                map_type,
                ..
            } => inline
                .saturating_add(key.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(value.estimated_resident_bytes())
                .saturating_add(2 * std::mem::size_of::<usize>())
                .saturating_add(std::mem::size_of_val(&**map_type))
                .saturating_add(2 * std::mem::size_of::<usize>()),
        }
    }

    fn estimated_extra_resident_bytes(&self) -> usize {
        self.estimated_resident_bytes()
            .saturating_sub(std::mem::size_of::<Self>())
    }

    fn view_code_metered<E>(
        &self,
        field: &DeclarationKey,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<PackedValueCode, PackedLayoutProjectionError<E>> {
        match self {
            Self::Boolean => Ok(PackedValueCode::Boolean),
            Self::Binary64 => Ok(PackedValueCode::Binary64),
            Self::Integer { bits, .. } => Ok(PackedValueCode::Integer { width: *bits }),
            Self::Enum {
                variants,
                bits,
                declaration,
                ordered,
            } => {
                let mut copied = fallible_vec(variants.len())?;
                for variant in variants {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    copied.push(variant.clone());
                }
                Ok(PackedValueCode::Enum {
                    declaration: declaration.clone(),
                    variants: copied,
                    width: *bits,
                    ordered: *ordered,
                })
            }
            Self::Reference {
                target,
                references,
                bits,
                ..
            } => {
                let mut copied = fallible_vec(references.len())?;
                for reference in references {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    copied.push(reference.clone());
                }
                Ok(PackedValueCode::Reference {
                    target: target.clone(),
                    references: copied,
                    width: *bits,
                })
            }
            Self::Option { payload, .. } => {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let payload = payload.view_code_metered(field, meter)?;
                let payload = SharedArc::try_new(payload).map_err(|_| {
                    PackedLayoutProjectionError::Model(Stop::Physical(PhysicalStop::Allocation {
                        requested_bytes: std::mem::size_of::<PackedValueCode>(),
                    }))
                })?;
                Ok(PackedValueCode::Option { payload })
            }
            Self::Collection { .. } | Self::Map { .. } => {
                Err(unsupported_native_field(self, field)?)
            }
            Self::Dynamic(_) => Err(unsupported_native_field(self, field)?),
        }
    }

    fn native_domain<E>(
        &self,
        field: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
        depth: u8,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<super::native_ir::NativeValueDomain, PackedLayoutProjectionError<E>> {
        use super::native_ir::{NativeReferenceIdentity as Ref, NativeValueDomain as Domain};
        Ok(match self {
            Self::Boolean => Domain::Boolean,
            Self::Binary64 => Domain::Binary64,
            Self::Integer { lower, upper, .. } => {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let lower_text = lower
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let lower_value = lower
                    .checked_copy(bounds)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let upper_text = upper
                    .to_decimal_text(bounds, storage)
                    .map_err(PackedLayoutProjectionError::Model)?;
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                let upper_value = upper
                    .checked_copy(bounds)
                    .map_err(PackedLayoutProjectionError::Model)?;
                Domain::Integer {
                    lower: lower_text.as_str().to_owned(),
                    upper: upper_text.as_str().to_owned(),
                    lower_value: Arc::new(lower_value),
                    upper_value: Arc::new(upper_value),
                }
            }
            Self::Enum {
                declaration,
                variants,
                ordered,
                ..
            } => {
                let mut copied = Vec::with_capacity(variants.len());
                for variant in variants {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    copied.push(variant.clone());
                }
                Domain::Enumeration {
                    declaration: declaration.clone(),
                    variants: copied,
                    ordered: *ordered,
                }
            }
            Self::Reference {
                target, references, ..
            } => {
                let mut copied = Vec::with_capacity(references.len());
                for reference in references {
                    meter().map_err(PackedLayoutProjectionError::Meter)?;
                    copied.push(Ref {
                        reference: reference.clone(),
                    });
                }
                Domain::Reference {
                    target: target.clone(),
                    identities: copied,
                }
            }
            Self::Option { payload, .. } => {
                meter().map_err(PackedLayoutProjectionError::Meter)?;
                Domain::Optional {
                    inner: Box::new(payload.native_domain(
                        field,
                        bounds,
                        storage,
                        depth.saturating_add(1),
                        meter,
                    )?),
                    depth: depth.saturating_add(1),
                }
            }
            Self::Collection { .. } | Self::Map { .. } => {
                return Err(unsupported_native_field(self, field)?);
            }
            Self::Dynamic(_) => return Err(unsupported_native_field(self, field)?),
        })
    }

    #[cfg(test)]
    fn new(
        value_type: &StorageBox<ValueType>,
        binary64: bool,
        depth: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        match Self::new_metered(
            &BTreeMap::new(),
            &[],
            value_type,
            value_type,
            binary64,
            depth,
            bounds,
            storage,
            &mut || Ok::<(), std::convert::Infallible>(()),
        ) {
            Ok(value) => Ok(value),
            Err(PackedLayoutBuildError::Model(stop)) => Err(stop),
            Err(PackedLayoutBuildError::Meter(never)) => match never {},
        }
    }

    fn new_metered<E>(
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
        universes: &[PreparedReferenceUniverse],
        value_type: &ValueType,
        dynamic_type: &StorageBox<ValueType>,
        binary64: bool,
        depth: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
        meter: &mut impl FnMut() -> Result<(), E>,
    ) -> Result<Option<Self>, PackedLayoutBuildError<E>> {
        meter().map_err(PackedLayoutBuildError::Meter)?;
        if depth > 16 {
            return Ok(Some(Self::dynamic(dynamic_type, meter)?));
        }
        Ok(match value_type {
            ValueType::Boolean => Some(Self::Boolean),
            ValueType::Float(ty) if binary64 && ty.width() == IeeeWidth::Binary64 => {
                Some(Self::Binary64)
            }
            ValueType::Int(interval) => {
                meter().map_err(PackedLayoutBuildError::Meter)?;
                let distance = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(interval.upper(), interval.lower()),
                    None,
                    bounds,
                ))
                .map_err(PackedLayoutBuildError::Model)?;
                let Some(maximum_offset) = distance.to_u64() else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let Some(bits) = maximum_offset.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Some(Self::Integer {
                    lower: StorageBox::admitted(
                        interval
                            .lower()
                            .checked_copy(bounds)
                            .map_err(PackedLayoutBuildError::Model)?,
                        bounds,
                        storage,
                    )
                    .map_err(PackedLayoutBuildError::Model)?,
                    // The upper endpoint is a separate retained domain value.
                    // Charge it before the owner-bounded copy.
                    upper: {
                        meter().map_err(PackedLayoutBuildError::Meter)?;
                        StorageBox::admitted(
                            interval
                                .upper()
                                .checked_copy(bounds)
                                .map_err(PackedLayoutBuildError::Model)?,
                            bounds,
                            storage,
                        )
                        .map_err(PackedLayoutBuildError::Model)?
                    },
                    bits,
                    maximum_offset,
                })
            }
            ValueType::Enum(shape) => {
                let mut variants = fallible_vec(shape.variants().count())?;
                for variant in shape.variants() {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    variants.push(variant.clone());
                }
                let ordered = shape.is_ordered();
                let declaration = variants.first().map(|variant| variant.owner().clone());
                if let (Some(bits), Some(declaration)) =
                    (bits_for_count(variants.len()), declaration)
                {
                    Some(Self::Enum {
                        bits,
                        variants,
                        ordered,
                        declaration,
                    })
                } else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
            }
            ValueType::Reference(target) => {
                // A finite table indexed by the declared type cannot encode
                // conforming objects from a different effective type.
                if universes
                    .iter()
                    .any(|known| &known.declared == target && &known.target != target)
                {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
                // Native finite rows need the checked rank table in population
                // order. Keep each complete identity beside its rank.
                let Some(source) = references.get(target).filter(|source| !source.is_empty())
                else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let mut identities = fallible_vec(source.len())?;
                let mut identity_bytes = fallible_vec(source.len())?;
                for reference in source {
                    meter().map_err(PackedLayoutBuildError::Meter)?;
                    if reference.object_type() != target {
                        return Ok(None);
                    }
                    let bytes = match PackedLayout::reference_identity_bytes(reference, bounds) {
                        Ok(bytes) => bytes,
                        Err(error) => {
                            return Err(error
                                .stop
                                .unwrap_or(Stop::Physical(PhysicalStop::Allocation {
                                    requested_bytes: usize::MAX,
                                }))
                                .into())
                        }
                    };
                    identities.push(reference.clone());
                    identity_bytes.push(bytes);
                }
                bits_for_count(identities.len()).map(|bits| Self::Reference {
                    bits,
                    target: target.clone(),
                    references: identities,
                    identity_bytes,
                })
            }
            ValueType::Option(payload) => {
                let Some(inner) = Self::new_metered(
                    references,
                    universes,
                    payload,
                    dynamic_type,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                if inner.requires_payload() {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
                meter().map_err(PackedLayoutBuildError::Meter)?;
                Some(Self::Option {
                    payload: Self::try_shared(inner)?,
                    payload_type: StorageBox::admitted(
                        payload
                            .checked_copy(bounds, storage)
                            .map_err(PackedLayoutBuildError::Model)?,
                        bounds,
                        storage,
                    )
                    .map_err(PackedLayoutBuildError::Model)?,
                })
            }
            ValueType::Collection(collection) => {
                let Some(bound) = collection.bound() else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let (minimum, maximum) = (bound.minimum(), bound.maximum());
                let Some(length_bits) = maximum.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let Some(element) = Self::new_metered(
                    references,
                    universes,
                    collection.element(),
                    dynamic_type,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                if element.requires_payload() {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
                Some(Self::Collection {
                    kind: collection.kind(),
                    minimum,
                    maximum,
                    length_bits,
                    element: Self::try_shared(element)?,
                    collection_type: StorageBox::admitted(
                        collection.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                })
            }
            ValueType::Map(map) => {
                let Some(bound) = map.bound() else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let (minimum, maximum) = (bound.minimum(), bound.maximum());
                let Some(length_bits) = maximum.checked_add(1).and_then(bits_for_u64) else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                let Some(key) = Self::new_metered(
                    references,
                    universes,
                    map.key(),
                    dynamic_type,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                if key.requires_payload() {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
                let Some(value) = Self::new_metered(
                    references,
                    universes,
                    map.values(),
                    dynamic_type,
                    binary64,
                    depth + 1,
                    bounds,
                    storage,
                    meter,
                )?
                else {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                };
                if value.requires_payload() {
                    return Ok(Some(Self::dynamic(dynamic_type, meter)?));
                }
                Some(Self::Map {
                    minimum,
                    maximum,
                    length_bits,
                    key: Self::try_shared(key)?,
                    value: Self::try_shared(value)?,
                    map_type: StorageBox::admitted(
                        map.checked_copy(bounds, storage)?,
                        bounds,
                        storage,
                    )?,
                })
            }
            _ => Some(Self::dynamic(dynamic_type, meter)?),
        })
    }

    fn bit_len(&self) -> Option<usize> {
        Some(match self {
            Self::Boolean => 1,
            Self::Binary64 => 64,
            Self::Dynamic(_) => 64,
            Self::Integer { bits, .. } | Self::Enum { bits, .. } | Self::Reference { bits, .. } => {
                usize::from(*bits)
            }
            Self::Option { payload, .. } => 2usize.checked_add(payload.bit_len()?)?,
            Self::Collection {
                maximum,
                length_bits,
                element,
                ..
            } => usize::try_from(*maximum)
                .ok()?
                .checked_mul(element.bit_len()?)?
                .checked_add(usize::from(*length_bits))?,
            Self::Map {
                maximum,
                length_bits,
                key,
                value,
                ..
            } => usize::try_from(*maximum)
                .ok()?
                .checked_mul(key.bit_len()?.checked_add(value.bit_len()?)?)?
                .checked_add(usize::from(*length_bits))?,
        })
    }

    fn validate_bits(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
    ) -> Result<Option<()>, Stop> {
        Ok(match self {
            Self::Dynamic(_) => return Ok(None),
            Self::Boolean => reader.read_bit().map(|_| ()),
            Self::Binary64 => reader.read(64).map(|_| ()),
            Self::Integer {
                lower, upper, bits, ..
            } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                let maximum = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(upper, lower),
                    None,
                    bounds,
                ))?
                .to_u64();
                maximum.filter(|maximum| offset <= *maximum).map(|_| ())
            }
            Self::Enum { variants, bits, .. } => reader
                .read(*bits)
                .and_then(|ordinal| usize::try_from(ordinal).ok())
                .filter(|ordinal| *ordinal < variants.len())
                .map(|_| ()),
            Self::Reference {
                references, bits, ..
            } => reader
                .read(*bits)
                .and_then(|ordinal| usize::try_from(ordinal).ok())
                .filter(|ordinal| *ordinal < references.len())
                .map(|_| ()),
            Self::Option { payload, .. } => {
                if let Some(state) = reader.read(2) {
                    match state {
                        0 | 1 => {
                            let Some(payload_bits) = payload.bit_len() else {
                                return Ok(None);
                            };
                            read_zero_bits(reader, payload_bits)
                        }
                        2 => payload.validate_bits(reader, bounds)?,
                        _ => None,
                    }
                } else {
                    None
                }
            }
            Self::Collection {
                kind,
                minimum,
                maximum,
                length_bits,
                element,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                let Some(count_usize) = usize::try_from(count).ok() else {
                    return Ok(None);
                };
                let Some(maximum_usize) = usize::try_from(*maximum).ok() else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Some(element_bits) = element.bit_len() else {
                    return Ok(None);
                };
                let elements_start = reader.bit_index;
                for index in 0..count_usize {
                    bounds.poll()?;
                    if matches!(kind, CollectionKind::Set | CollectionKind::Bag) && index > 0 {
                        if !element.supports_exact_key() {
                            return Ok(None);
                        }
                        let Some(previous_offset) = (index - 1).checked_mul(element_bits) else {
                            return Ok(None);
                        };
                        let Some(previous_start) = elements_start.checked_add(previous_offset)
                        else {
                            return Ok(None);
                        };
                        let mut previous = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: previous_start,
                        };
                        let mut current = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: reader.bit_index,
                        };
                        let Some(ordering) =
                            element.compare_bits(&mut previous, &mut current, bounds)?
                        else {
                            return Ok(None);
                        };
                        if ordering.is_gt() || (kind == &CollectionKind::Set && ordering.is_eq()) {
                            return Ok(None);
                        }
                    } else if *kind == CollectionKind::OrderedSet {
                        for previous_index in 0..index {
                            let Some(previous_offset) = previous_index.checked_mul(element_bits)
                            else {
                                return Ok(None);
                            };
                            let Some(previous_start) = elements_start.checked_add(previous_offset)
                            else {
                                return Ok(None);
                            };
                            let Some(equal) = equal_bit_ranges(
                                reader.bytes,
                                previous_start,
                                reader.bit_index,
                                element_bits,
                            ) else {
                                return Ok(None);
                            };
                            if !equal {
                                continue;
                            }
                            return Ok(None);
                        }
                    }
                    if element.validate_bits(reader, bounds)?.is_none() {
                        return Ok(None);
                    }
                }
                let unused_bits = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(element_bits));
                let Some(unused_bits) = unused_bits else {
                    return Ok(None);
                };
                read_zero_bits(reader, unused_bits)
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                let Some(count_usize) = usize::try_from(count).ok() else {
                    return Ok(None);
                };
                let Some(maximum_usize) = usize::try_from(*maximum).ok() else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let (Some(key_bits), Some(value_bits)) = (key.bit_len(), value.bit_len()) else {
                    return Ok(None);
                };
                let Some(slot_bits) = key_bits.checked_add(value_bits) else {
                    return Ok(None);
                };
                let entries_start = reader.bit_index;
                for index in 0..count_usize {
                    bounds.poll()?;
                    if index > 0 {
                        if !matches!(key.as_ref(), PackedValueType::Binary64)
                            && !key.supports_exact_key()
                        {
                            return Ok(None);
                        }
                        let Some(previous_offset) = (index - 1).checked_mul(slot_bits) else {
                            return Ok(None);
                        };
                        let Some(previous_start) = entries_start.checked_add(previous_offset)
                        else {
                            return Ok(None);
                        };
                        let mut previous = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: previous_start,
                        };
                        let mut current = BitReader {
                            bytes: reader.bytes,
                            bit_len: reader.bit_len,
                            bit_index: reader.bit_index,
                        };
                        if key.compare_bits(&mut previous, &mut current, bounds)?
                            != Some(Ordering::Less)
                        {
                            return Ok(None);
                        }
                    }
                    if key.validate_bits(reader, bounds)?.is_none()
                        || value.validate_bits(reader, bounds)?.is_none()
                    {
                        return Ok(None);
                    }
                }
                let unused_bits = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(slot_bits));
                let Some(unused_bits) = unused_bits else {
                    return Ok(None);
                };
                read_zero_bits(reader, unused_bits)
            }
        })
    }

    fn compare_bits(
        &self,
        left: &mut BitReader<'_>,
        right: &mut BitReader<'_>,
        bounds: &Bounds,
    ) -> Result<Option<Ordering>, Stop> {
        let left_start = left.bit_index;
        let right_start = right.bit_index;
        let Some(ordering) = self.compare_canonical_bits(
            left.bytes,
            left_start,
            right.bytes,
            right_start,
            Some(bounds),
        )?
        else {
            return Ok(None);
        };
        let Some(width) = self.bit_len() else {
            return Ok(None);
        };
        let Some(left_end) = left_start.checked_add(width) else {
            return Ok(None);
        };
        let Some(right_end) = right_start.checked_add(width) else {
            return Ok(None);
        };
        if left_end > left.bit_len || right_end > right.bit_len {
            return Ok(None);
        }
        left.bit_index = left_end;
        right.bit_index = right_end;
        Ok(Some(ordering))
    }

    /// Write `value`; `None` when it lies outside this type.
    fn pack(
        &self,
        value: &Value,
        writer: &mut BitWriter,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<()>, Stop> {
        match (self, value) {
            (Self::Dynamic(_), _) => return Ok(None),
            (Self::Boolean, Value::Boolean(value)) => writer.write_bit(*value),
            (Self::Binary64, Value::Float(value)) if value.width() == IeeeWidth::Binary64 => {
                writer.write(value.bits(), 64);
            }
            (
                Self::Integer {
                    lower, upper, bits, ..
                },
                Value::Integer(value),
            ) => {
                if value < &**lower || value > &**upper {
                    return Ok(None);
                }
                let offset = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Subtract(value, lower),
                    None,
                    bounds,
                ))?;
                let Some(offset) = offset.to_u64() else {
                    return Ok(None);
                };
                writer.write(offset, *bits);
            }
            (Self::Enum { variants, bits, .. }, Value::Enum(value)) => {
                let Some(rank) = variants
                    .iter()
                    .position(|variant| *variant == *value.variant())
                    .filter(|rank| u32::try_from(*rank).ok() == Some(value.rank()))
                else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (
                Self::Reference {
                    references, bits, ..
                },
                Value::Reference(value),
            ) => {
                let Some(rank) = references.iter().position(|reference| reference == value) else {
                    return Ok(None);
                };
                writer.write(rank as u64, *bits);
            }
            (
                Self::Option {
                    payload,
                    payload_type,
                },
                Value::Option(value),
            ) if value.payload_type() == &**payload_type => match value.payload() {
                Some(value) => {
                    writer.write(2, 2);
                    return payload.pack(value, writer, bounds, storage);
                }
                None => {
                    writer.write(1, 2);
                    writer.write_zeroes(payload.bit_len().expect("validated option payload"));
                }
            },
            (
                Self::Collection {
                    kind,
                    minimum,
                    maximum,
                    length_bits,
                    element,
                    collection_type,
                },
                Value::Collection(value),
            ) if value.collection_type() == &**collection_type
                && value.collection_type().kind() == *kind =>
            {
                let count = u64::try_from(value.elements().len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                writer.write(count, *length_bits);
                for item in value.elements() {
                    bounds.poll()?;
                    if element.pack(item, writer, bounds, storage)?.is_none() {
                        return Ok(None);
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(value.elements().len()))
                    .and_then(|unused| unused.checked_mul(element.bit_len()?))
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            (
                Self::Map {
                    minimum,
                    maximum,
                    length_bits,
                    key,
                    value: item_type,
                    map_type,
                },
                Value::Map(value),
            ) if value.map_type() == &**map_type => {
                let count = u64::try_from(value.entries().len()).unwrap_or(u64::MAX);
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let mut ordered = Vec::<usize>::new();
                let Some(order_bytes) = value
                    .entries()
                    .len()
                    .checked_mul(std::mem::size_of::<usize>())
                else {
                    return Ok(None);
                };
                let Ok(_order_lease) = storage.reserve(filament_exact::length_amount(order_bytes))
                else {
                    return Ok(None);
                };
                if ordered.try_reserve_exact(value.entries().len()).is_err() {
                    return Ok(None);
                }
                for index in 0..value.entries().len() {
                    bounds.poll()?;
                    let mut insert_at = ordered.len();
                    for (position, prior) in ordered.iter().copied().enumerate() {
                        let Some(order) = compare_packed_map_keys(
                            &value.entries()[index].0,
                            &value.entries()[prior].0,
                            bounds,
                        )?
                        else {
                            return Ok(None);
                        };
                        if order == Ordering::Equal {
                            return Ok(None);
                        }
                        if order == Ordering::Less {
                            insert_at = position;
                            break;
                        }
                    }
                    ordered.insert(insert_at, index);
                }
                writer.write(count, *length_bits);
                for index in ordered {
                    bounds.poll()?;
                    let (entry_key, entry_value) = &value.entries()[index];
                    match key.pack(entry_key, writer, bounds, storage) {
                        Ok(Some(())) => {}
                        Ok(None) => return Ok(None),
                        Err(Stop::Cancelled { cause }) => {
                            return Err(Stop::Cancelled { cause });
                        }
                        Err(_) => return Ok(None),
                    }
                    match item_type.pack(entry_value, writer, bounds, storage) {
                        Ok(Some(())) => {}
                        Ok(None) => return Ok(None),
                        Err(Stop::Cancelled { cause }) => {
                            return Err(Stop::Cancelled { cause });
                        }
                        Err(_) => return Ok(None),
                    }
                }
                let Some(padding) = usize::try_from(*maximum)
                    .ok()
                    .and_then(|maximum| maximum.checked_sub(value.entries().len()))
                    .and_then(|unused| {
                        key.bit_len()?
                            .checked_add(item_type.bit_len()?)?
                            .checked_mul(unused)
                    })
                else {
                    return Ok(None);
                };
                writer.write_zeroes(padding);
            }
            _ => return Ok(None),
        }
        Ok(Some(()))
    }

    /// Read one value; `None` when the bits are not a value of this type.
    fn unpack(
        &self,
        reader: &mut BitReader<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Value>, Stop> {
        Ok(match self {
            Self::Dynamic(_) => return Ok(None),
            Self::Boolean => reader.read_bit().map(Value::Boolean),
            Self::Binary64 => reader
                .read(64)
                .map(|bits| Value::Float(IeeeValue::binary64(bits))),
            Self::Integer {
                lower, upper, bits, ..
            } => {
                let Some(offset) = reader.read(*bits) else {
                    return Ok(None);
                };
                let value = completed(evaluate_integer_arithmetic(
                    IntegerArithmetic::Add(lower, &Integer::from(offset)),
                    None,
                    bounds,
                ))?;
                if value > **upper {
                    return Ok(None);
                }
                Some(Value::Integer(value))
            }
            Self::Enum { variants, bits, .. } => {
                let Some(rank) = reader.read(*bits).and_then(|rank| u32::try_from(rank).ok())
                else {
                    return Ok(None);
                };
                let Some(variant) = usize::try_from(rank)
                    .ok()
                    .and_then(|rank| variants.get(rank))
                else {
                    return Ok(None);
                };
                Some(Value::Enum(EnumMember::construct(variant.clone(), rank)))
            }
            Self::Reference {
                references, bits, ..
            } => reader
                .read(*bits)
                .and_then(|rank| usize::try_from(rank).ok())
                .and_then(|rank| references.get(rank))
                .map(|reference| Value::Reference(reference.clone())),
            Self::Option {
                payload,
                payload_type,
            } => {
                let Some(state) = reader.read(2) else {
                    return Ok(None);
                };
                let payload = if state == 2 {
                    let Some(value) = payload.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    Some(value)
                } else if state == 1 {
                    if reader
                        .skip(payload.bit_len().expect("validated option payload"))
                        .is_none()
                    {
                        return Ok(None);
                    }
                    None
                } else {
                    return Ok(None);
                };
                Some(completed(OptionValue::construct(
                    payload_type.checked_copy(bounds, storage)?,
                    payload,
                    bounds,
                    storage,
                ))?)
            }
            Self::Collection {
                minimum,
                maximum,
                length_bits,
                element,
                collection_type,
                ..
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Ok(count_usize) = usize::try_from(count) else {
                    return Ok(None);
                };
                let Ok(maximum_usize) = usize::try_from(*maximum) else {
                    return Ok(None);
                };
                let scratch_bytes = count_usize
                    .checked_mul(std::mem::size_of::<Value>())
                    .ok_or_else(|| {
                        Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        })
                    })?;
                let _scratch_lease =
                    storage.reserve(filament_exact::length_amount(scratch_bytes))?;
                let mut elements = Vec::new();
                if elements.try_reserve_exact(count_usize).is_err() {
                    return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: count_usize.saturating_mul(std::mem::size_of::<Value>()),
                    }));
                }
                for _ in 0..count_usize {
                    bounds.poll()?;
                    let Some(value) = element.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    elements.push(value);
                }
                let Some(padding) = maximum_usize
                    .checked_sub(count_usize)
                    .and_then(|unused| unused.checked_mul(element.bit_len()?))
                else {
                    return Ok(None);
                };
                if reader.skip(padding).is_none() {
                    return Ok(None);
                }
                // The constructor funds and retains this same Vec capacity.
                // Release its temporary decode lease before that admission.
                drop(_scratch_lease);
                Some(completed(form_collection(
                    collection_type,
                    elements,
                    bounds,
                    storage,
                ))?)
            }
            Self::Map {
                minimum,
                maximum,
                length_bits,
                key,
                value,
                map_type,
            } => {
                let Some(count) = reader.read(*length_bits) else {
                    return Ok(None);
                };
                if count < *minimum || count > *maximum {
                    return Ok(None);
                }
                let Ok(count_usize) = usize::try_from(count) else {
                    return Ok(None);
                };
                let Ok(maximum_usize) = usize::try_from(*maximum) else {
                    return Ok(None);
                };
                let scratch_bytes = count_usize
                    .checked_mul(std::mem::size_of::<(Value, Value)>())
                    .ok_or_else(|| {
                        Stop::Physical(filament_exact::PhysicalStop::Allocation {
                            requested_bytes: usize::MAX,
                        })
                    })?;
                let _scratch_lease =
                    storage.reserve(filament_exact::length_amount(scratch_bytes))?;
                let mut entries = Vec::new();
                if entries.try_reserve_exact(count_usize).is_err() {
                    return Err(Stop::Physical(filament_exact::PhysicalStop::Allocation {
                        requested_bytes: count_usize
                            .saturating_mul(std::mem::size_of::<(Value, Value)>()),
                    }));
                }
                for _ in 0..count_usize {
                    bounds.poll()?;
                    let Some(entry_key) = key.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    let Some(entry_value) = value.unpack(reader, bounds, storage)? else {
                        return Ok(None);
                    };
                    entries.push((entry_key, entry_value));
                }
                let Some(padding) = maximum_usize.checked_sub(count_usize).and_then(|unused| {
                    key.bit_len()?
                        .checked_add(value.bit_len()?)?
                        .checked_mul(unused)
                }) else {
                    return Ok(None);
                };
                if reader.skip(padding).is_none() {
                    return Ok(None);
                }
                // The constructor funds and retains this same Vec capacity.
                // Release its temporary decode lease before that admission.
                let map_type = map_type.checked_copy(bounds, storage)?;
                drop(_scratch_lease);
                Some(from_admitted_map(map_type, entries, bounds, storage)?)
            }
        })
    }
}

fn storage_box_allocation_bytes<T>() -> usize {
    let Ok((inner, _)) = std::alloc::Layout::new::<T>().extend(std::alloc::Layout::new::<
        Option<filament_exact::StorageLease>,
    >()) else {
        return usize::MAX;
    };
    let Ok((allocation, _)) =
        std::alloc::Layout::new::<std::sync::atomic::AtomicUsize>().extend(inner.pad_to_align())
    else {
        return usize::MAX;
    };
    allocation.pad_to_align().size()
}

#[implements("FR-101-AC-21")]
fn compare_packed_map_keys(
    left: &Value,
    right: &Value,
    bounds: &Bounds,
) -> Result<Option<Ordering>, Stop> {
    if let (Value::Float(left), Value::Float(right)) = (left, right) {
        return Ok(Some(left.total_order_key().cmp(&right.total_order_key())));
    }
    filament_exact::compare_keys_bounded(left, right, bounds)
}

/// Count full words needed by a row whose padded bit length fits the owner.
#[implements("FR-101-AC-21")]
pub(super) fn packed_word_count(bit_len: usize) -> Option<usize> {
    bit_len.checked_add(63).map(|rounded| rounded / 64)
}

fn bits_for_count(count: usize) -> Option<u8> {
    if count == 0 {
        return None;
    }
    Some(if count <= 1 {
        0
    } else {
        (usize::BITS - (count - 1).leading_zeros()) as u8
    })
}

fn bits_for_u64(count: u64) -> Option<u8> {
    if count == 0 {
        return None;
    }
    Some(if count <= 1 {
        0
    } else {
        (u64::BITS - (count - 1).leading_zeros()) as u8
    })
}

#[derive(Default)]
struct BitWriter {
    bytes: Vec<u8>,
    bit_len: usize,
    bit_capacity: usize,
    failed: bool,
}

fn read_row_bit(bytes: &[u8], bit: usize) -> Option<bool> {
    let byte = *bytes.get(bit / 8)?;
    Some(byte & (1 << (bit % 8)) != 0)
}

fn equal_bit_ranges(bytes: &[u8], left: usize, right: usize, len: usize) -> Option<bool> {
    for offset in 0..len {
        let left_bit = left.checked_add(offset)?;
        let right_bit = right.checked_add(offset)?;
        if read_row_bit(bytes, left_bit)? != read_row_bit(bytes, right_bit)? {
            return Some(false);
        }
    }
    Some(true)
}

fn read_row_bits(bytes: &[u8], start: usize, width: u8) -> Option<u64> {
    let mut value = 0_u64;
    for offset in 0..usize::from(width) {
        if read_row_bit(bytes, start.checked_add(offset)?)? {
            value |= 1_u64.checked_shl(u32::try_from(offset).ok()?)?;
        }
    }
    Some(value)
}

fn row_bits_are_zero(bytes: &[u8], start: usize, width: usize) -> Option<bool> {
    for offset in 0..width {
        if read_row_bit(bytes, start.checked_add(offset)?)? {
            return Some(false);
        }
    }
    Some(true)
}

fn set_row_bit(bytes: &mut [u8], bit: usize, value: bool) -> Option<()> {
    let byte = bytes.get_mut(bit / 8)?;
    let mask = 1_u8.checked_shl(u32::try_from(bit % 8).ok()?)?;
    if value {
        *byte |= mask;
    } else {
        *byte &= !mask;
    }
    Some(())
}

fn set_row_bits(bytes: &mut [u8], start: usize, width: u8, value: u64) -> Option<()> {
    for offset in 0..usize::from(width) {
        let bit = value & (1_u64.checked_shl(u32::try_from(offset).ok()?)?) != 0;
        set_row_bit(bytes, start.checked_add(offset)?, bit)?;
    }
    Some(())
}

fn zero_row_bits(bytes: &mut [u8], start: usize, width: usize) -> Option<()> {
    for offset in 0..width {
        set_row_bit(bytes, start.checked_add(offset)?, false)?;
    }
    Some(())
}

fn set_row_bit_slice(bytes: &mut [u8], start: usize, source: &[u8], width: usize) -> Option<()> {
    for offset in 0..width {
        let source_bit = read_row_bit(source, offset)?;
        set_row_bit(bytes, start.checked_add(offset)?, source_bit)?;
    }
    Some(())
}

impl BitWriter {
    fn byte_capacity(bit_capacity: usize) -> Option<usize> {
        packed_word_count(bit_capacity)?.checked_mul(std::mem::size_of::<u64>())
    }

    #[implements("FR-101-AC-21")]
    fn with_capacity(bit_capacity: usize) -> Result<Self, ()> {
        let byte_len = Self::byte_capacity(bit_capacity).ok_or(())?;
        let mut bytes = Vec::new();
        bytes.try_reserve_exact(byte_len).map_err(|_| ())?;
        bytes.resize(byte_len, 0);
        Ok(Self {
            bytes,
            bit_len: 0,
            bit_capacity,
            failed: false,
        })
    }

    #[implements("FR-101-AC-21")]
    fn write_bit(&mut self, value: bool) {
        self.write(u64::from(value), 1);
    }

    #[implements("FR-101-AC-21")]
    fn write(&mut self, mut value: u64, bits: u8) {
        let mut remaining = usize::from(bits);
        while remaining > 0 {
            let word_index = self.bit_len / 64;
            let bit_offset = self.bit_len % 64;
            let count = remaining.min(64 - bit_offset);
            let Some(next_bit_len) = self.bit_len.checked_add(count) else {
                self.failed = true;
                return;
            };
            if next_bit_len > self.bit_capacity {
                self.failed = true;
                return;
            }
            let Some(byte_offset) = word_index.checked_mul(8) else {
                self.failed = true;
                return;
            };
            let Some(word_bytes) = byte_offset
                .checked_add(8)
                .and_then(|end| self.bytes.get_mut(byte_offset..end))
            else {
                self.failed = true;
                return;
            };
            let Ok(old_word) = <[u8; 8]>::try_from(&*word_bytes) else {
                self.failed = true;
                return;
            };
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1_u64 << count) - 1
            };
            let inserted = (value & mask) << bit_offset;
            word_bytes.copy_from_slice(&(u64::from_le_bytes(old_word) | inserted).to_le_bytes());
            let Some(next) = self.bit_len.checked_add(count) else {
                self.failed = true;
                return;
            };
            self.bit_len = next;
            remaining -= count;
            if count < 64 {
                value >>= count;
            }
        }
    }

    #[implements("FR-101-AC-21")]
    fn write_zeroes(&mut self, bits: usize) {
        let Some(next) = self.bit_len.checked_add(bits) else {
            self.failed = true;
            return;
        };
        if next > self.bit_capacity {
            self.failed = true;
            return;
        }
        self.bit_len = next;
    }
}

struct BitReader<'a> {
    bytes: &'a [u8],
    bit_len: usize,
    bit_index: usize,
}

fn read_zero_bits(reader: &mut BitReader<'_>, mut count: usize) -> Option<()> {
    while count > 0 {
        let width = u8::try_from(count.min(64)).ok()?;
        if reader.read(width)? != 0 {
            return None;
        }
        count -= usize::from(width);
    }
    Some(())
}

impl<'a> BitReader<'a> {
    #[implements("FR-101-AC-21")]
    fn new(bytes: &'a [u8], bit_len: usize) -> Option<Self> {
        let byte_len = packed_word_count(bit_len)?.checked_mul(8)?;
        (bytes.len() == byte_len).then_some(Self {
            bytes,
            bit_len,
            bit_index: 0,
        })
    }

    #[implements("FR-101-AC-21")]
    fn read_bit(&mut self) -> Option<bool> {
        self.read(1).map(|bit| bit != 0)
    }

    #[implements("FR-101-AC-21")]
    fn read(&mut self, bits: u8) -> Option<u64> {
        let end = self.bit_index.checked_add(usize::from(bits))?;
        if end > self.bit_len {
            return None;
        }
        let mut result = 0_u64;
        let mut result_offset = 0_usize;
        let mut remaining = usize::from(bits);
        while remaining > 0 {
            let word_index = self.bit_index / 64;
            let bit_offset = self.bit_index % 64;
            let count = remaining.min(64 - bit_offset);
            let byte_offset = word_index.checked_mul(8)?;
            let word_bytes = self.bytes.get(byte_offset..byte_offset.checked_add(8)?)?;
            let word = u64::from_le_bytes(word_bytes.try_into().ok()?);
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1_u64 << count) - 1
            };
            let fragment = (word >> bit_offset) & mask;
            result |= fragment.checked_shl(u32::try_from(result_offset).ok()?)?;
            self.bit_index = self.bit_index.checked_add(count)?;
            result_offset = result_offset.checked_add(count)?;
            remaining -= count;
        }
        Some(result)
    }

    #[implements("FR-101-AC-21")]
    fn skip(&mut self, bits: usize) -> Option<()> {
        let next = self.bit_index.checked_add(bits)?;
        (next <= self.bit_len).then(|| self.bit_index = next)
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::runtime_contract::RowLayout;
    use super::super::super::runtime_contract::RowLayoutErrorCode;
    use super::super::native_ir::NativeFiniteCode;
    use super::super::RowUpdate;
    use super::*;
    use filament_exact::FloatType;
    use fsl_eval_kernel::row_view::ValueRef;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-4", "FR-1097-AC-7", "FR-1097-AC-9")]
    fn graph_payload_stays_charged_through_row_custody() {
        use crate::simulation::sampled::world::{initial, Model, World, BOOLEAN};
        use serde_json::json;

        let world = World::new(&Model {
            package: "test/graph-row-charge",
            object: "Cell",
            population: "cells",
            key: "a",
            integers: Vec::new(),
            fields: vec![("ready", BOOLEAN.into())],
            operations: Vec::new(),
            body: String::new(),
            initial: json!({"ready": {"boolean": true}}),
        });
        let system = world.system();
        let initial = initial(&system);
        crate::simulation::test_route::with_ctx(|eval| {
            let layout = system.graph_packed_layout(eval).unwrap().unwrap();
            let component = layout.schema.graph_component.as_ref().unwrap().id;
            let baseline = eval.builder().live();
            let root = layout.pack_borrowed_root(&initial, eval).unwrap();
            let shared = root.clone();
            let row = shared.row_view().unwrap();
            let graph_bytes = row.component(component).unwrap().bytes();
            let charge = u64::try_from(graph_bytes.len()).unwrap();
            assert!(charge > 0);
            assert_eq!(eval.builder().live(), baseline + charge);
            drop(root);
            assert_eq!(eval.builder().live(), baseline + charge);

            let mut successor = CheckedRowBuffer::new();
            for _ in 0..2 {
                layout
                    .apply_update_sequence(
                        row,
                        std::iter::empty(),
                        0,
                        &mut successor,
                        eval,
                        &mut |_, _| Ok(()),
                    )
                    .unwrap();
                let view = successor.try_row(layout.schema.row).unwrap();
                assert_eq!(view.component(component).unwrap().bytes(), graph_bytes);
                assert_eq!(eval.builder().live(), baseline + 2 * charge);
            }
            successor.clear_graph_component();
            assert!(successor.as_slice().is_empty());
            assert_eq!(eval.builder().live(), baseline + charge);
            drop(shared);
            assert_eq!(eval.builder().live(), baseline);
        });
    }

    /// Runs `run` under the fixture bounds and storage.
    fn roomy<R>(run: impl FnOnce(&Bounds, &StorageBudget) -> R) -> R {
        let (bounds, storage) = crate::test_support::context();
        run(&bounds, &storage)
    }

    fn checked_native_layout(layout: &PackedLayout) -> super::super::native_ir::NativeStateLayout {
        use super::super::native_ir::{
            NativeFieldLayout, NativeObjectIdentity, NativeObjectLayout, NativeReferenceIdentity,
            NativeStateLayout, NativeValueDomain, NativeVariantLayout,
        };

        fn domain(code: &PackedValueCode) -> NativeValueDomain {
            match code {
                PackedValueCode::Boolean => NativeValueDomain::Boolean,
                PackedValueCode::Binary64 => NativeValueDomain::Binary64,
                PackedValueCode::Integer { .. } => NativeValueDomain::Integer {
                    lower: "0".into(),
                    upper: "0".into(),
                    lower_value: Arc::new(Integer::zero()),
                    upper_value: Arc::new(Integer::zero()),
                },
                PackedValueCode::Enum {
                    declaration,
                    variants,
                    ordered,
                    ..
                } => NativeValueDomain::Enumeration {
                    declaration: declaration.clone(),
                    variants: variants.clone(),
                    ordered: *ordered,
                },
                PackedValueCode::Reference {
                    target, references, ..
                } => NativeValueDomain::Reference {
                    target: target.clone(),
                    identities: references
                        .iter()
                        .cloned()
                        .map(|reference| NativeReferenceIdentity { reference })
                        .collect(),
                },
                PackedValueCode::Option { payload } => NativeValueDomain::Optional {
                    inner: Box::new(domain(payload)),
                    depth: 1,
                },
            }
        }

        let owner = layout.view().expect("native layout projects");
        let references = owner
            .objects
            .iter()
            .flat_map(|object| object.variants.iter())
            .flat_map(|variant| variant.fields.iter())
            .flat_map(|field| {
                fn refs(code: &PackedValueCode) -> Vec<filament_exact::ObjectReference> {
                    match code {
                        PackedValueCode::Reference { references, .. } => references.clone(),
                        PackedValueCode::Option { payload } => refs(payload),
                        _ => Vec::new(),
                    }
                }
                refs(&field.code)
            })
            .collect::<std::collections::BTreeSet<_>>()
            .into_iter()
            .map(|reference| NativeReferenceIdentity { reference })
            .collect::<Vec<_>>();
        let mut slots = std::collections::BTreeMap::new();
        let objects = owner
            .objects
            .iter()
            .map(|object| {
                let variants = object
                    .variants
                    .iter()
                    .map(|variant| {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|field| {
                                let next = u32::try_from(slots.len())
                                    .expect("fixture field count fits u32");
                                let index = *slots.entry(field.identity.clone()).or_insert(next);
                                NativeFieldLayout {
                                    index,
                                    owner: None,
                                    declaration: field.identity.clone(),
                                    name: "field".into(),
                                    domain: domain(&field.code),
                                    optional: field.optional,
                                    bit_offset: field.bit_offset,
                                    bit_width: u8::try_from(field.bit_width)
                                        .expect("fixture field width fits"),
                                }
                            })
                            .collect();
                        NativeVariantLayout {
                            declaration: variant.identity.clone(),
                            effective: None,
                            conforms_to: Vec::new(),
                            fields,
                        }
                    })
                    .collect();
                NativeObjectLayout {
                    identity: NativeObjectIdentity {
                        population: object.population.clone(),
                        key: object.key.as_bytes().to_vec(),
                        universe: references
                            .iter()
                            .find(|reference| {
                                reference.reference.object().as_str().as_bytes()
                                    == object.key.as_bytes()
                            })
                            .map(|reference| reference.reference.universe().clone()),
                    },
                    variants,
                    presence_bit: object.presence_bit_offset,
                    variant_bit: object.type_tag_bit_offset,
                    variant_width: object.type_tag_width,
                }
            })
            .collect();
        NativeStateLayout {
            objects,
            references,
            bit_len: owner.bit_len,
        }
    }

    fn integer_type(lower: i64, upper: i64) -> ValueType {
        roomy(|bounds, storage| {
            ValueType::Int(
                filament_exact::IntegerInterval::construct(
                    Integer::from(lower),
                    Integer::from(upper),
                    bounds,
                )
                .expect("nonempty integer range"),
            )
        })
    }

    fn option_value(payload_type: &ValueType, payload: Option<Value>) -> Value {
        roomy(|bounds, storage| {
            completed(OptionValue::construct(
                payload_type
                    .checked_copy(bounds, storage)
                    .expect("roomy bounds"),
                payload,
                bounds,
                storage,
            ))
            .expect("roomy bounds")
        })
    }

    fn enum_value(variant: filament_exact::VariantId, rank: u32) -> Value {
        Value::Enum(EnumMember::construct(variant, rank))
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn enum_payload_family_is_the_owner_identity_only() {
        roomy(|bounds, storage| {
            let family = crate::test_ids::node_key(b"enum-family");
            let first = filament_exact::VariantId::construct(
                family.clone(),
                "first".to_owned(),
                bounds,
                storage,
            )
            .expect("first checked member");
            let second =
                filament_exact::VariantId::construct(family, "second".to_owned(), bounds, storage)
                    .expect("second checked member");
            let other = crate::test_ids::variant_id(b"other-enum");
            let family = first.owner().clone();
            let other_family = other.owner().clone();
            let first_variant = first.clone();
            let second_variant = second.clone();
            let layout = semantic_dynamic_layout_with_composites(
                Vec::new(),
                vec![family, other_family],
                bounds,
            );
            let first_value = enum_value(first, 0);
            let second_value = enum_value(second, 1);
            let other_type = ValueType::Enum(
                filament_exact::EnumShape::construct(true, vec![other.clone()], bounds, storage)
                    .unwrap(),
            );
            let other_value = enum_value(other, 0);
            let enum_type = ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![first_variant, second_variant],
                    bounds,
                    storage,
                )
                .expect("checked enum domain"),
            );
            let first_bytes = layout
                .payload_for_value(&first_value, 0, bounds)
                .expect("first enum payload");
            let second_bytes = layout
                .payload_for_value(&second_value, 0, bounds)
                .expect("second enum payload");
            let other_bytes = layout
                .payload_for_value(&other_value, 0, bounds)
                .expect("other enum payload");
            let first = layout
                .payload_value(ClockLoans::default(), &first_bytes, &enum_type)
                .expect("first typed enum view");
            let second = layout
                .payload_value(ClockLoans::default(), &second_bytes, &enum_type)
                .expect("second typed enum view");
            assert!(layout
                .payload_value(ClockLoans::default(), &other_bytes, &enum_type)
                .is_err());
            let other = layout
                .payload_value(ClockLoans::default(), &other_bytes, &other_type)
                .expect("other typed enum view");
            let (
                fsl_eval_kernel::row_view::ValueRef::Enumeration {
                    family: first_family,
                    ordinal: first_ordinal,
                },
                fsl_eval_kernel::row_view::ValueRef::Enumeration {
                    family: second_family,
                    ordinal: second_ordinal,
                },
                fsl_eval_kernel::row_view::ValueRef::Enumeration {
                    family: other_family,
                    ..
                },
            ) = (first, second, other)
            else {
                panic!("enum payloads retain typed enumeration references");
            };
            assert_eq!(first_family, second_family);
            assert_ne!(first_ordinal, second_ordinal);
            assert_ne!(first_family, other_family);

            let mut mismatched_case = first_bytes;
            // Skip the field ordinal and the enum tag to corrupt the variant rank.
            mismatched_case[5..9].copy_from_slice(&1u32.to_le_bytes());
            assert!(layout
                .payload_value(ClockLoans::default(), &mismatched_case, &enum_type)
                .is_err());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn dynamic_reference_payload_rejects_wrong_type_and_truncation() {
        super::super::origin_custody_tests::fixture(|system, _| {
            roomy(|bounds, _storage| {
                let (_, _, reference) = checked_parent_reference(&system);
                let layout = <PackedLayout as RowLayout>::try_new(&system, bounds)
                    .expect("the model's reference universe prepares");
                let payload = layout
                    .payload_for_value(&Value::Reference(reference.clone()), 0, bounds)
                    .expect("the admitted reference payload encodes");
                let expected_type = ValueType::Reference(reference.object_type().clone());
                let wrong_type = object_reference_to("other-reference-type")
                    .object_type()
                    .clone();
                assert!(matches!(
                    layout.payload_value(ClockLoans::default(), &payload, &expected_type),
                    Ok(ValueRef::Reference(_))
                ));
                assert!(layout
                    .payload_value(
                        ClockLoans::default(),
                        &payload,
                        &ValueType::Reference(wrong_type)
                    )
                    .is_err());

                let truncated = &payload[..payload.len() - 1];
                assert!(layout
                    .payload_value(ClockLoans::default(), truncated, &expected_type)
                    .is_err());
            });
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn dynamic_reference_preserves_admitted_subtype_and_rejects_foreign_universe() {
        roomy(|bounds, storage| {
            let declared = object_reference();
            let actual = object_reference_to("derived");
            let ty = ValueType::Reference(declared.object_type().clone());
            let mut layout = layout(ty);
            let mut subtype = PreparedReferenceUniverse::from_admitted(&actual, bounds).unwrap();
            subtype.declared = declared.object_type().clone();
            SharedArc::get_mut(&mut layout.schema)
                .unwrap()
                .reference_universes
                .push(subtype);
            let domains = BTreeMap::from([
                (declared.object_type().clone(), vec![declared.clone()]),
                (actual.object_type().clone(), vec![actual.clone()]),
            ]);
            let field_type = admitted(ValueType::Reference(declared.object_type().clone()));
            let Ok(Some(descriptor)) = PackedValueType::new_metered(
                &domains,
                &layout.schema.reference_universes,
                &field_type,
                &field_type,
                true,
                0,
                bounds,
                storage,
                &mut || Ok::<(), ()>(()),
            ) else {
                panic!("mixed reference descriptor must prepare")
            };
            assert!(matches!(descriptor, PackedValueType::Dynamic(_)));
            SharedArc::get_mut(&mut layout.schema).unwrap().populations[0].objects[0].variants[0]
                .fields[0]
                .value = descriptor;
            let mut buffer = RowBuffer::new();
            let state = |reference| {
                ModelSimState::new(
                    state_with_value(Value::Reference(reference)),
                    ModelStateProvenance::RestoredFromKey { effect: None },
                )
            };
            layout
                .encode(&state(actual.clone()), &mut buffer, bounds)
                .unwrap();
            let field = layout.field(layout.schema().field_id(0)).unwrap();
            let mut arena = ModelRowArena::new();
            let id = arena
                .intern(buffer.try_row(layout.schema()).unwrap())
                .unwrap();
            let row = arena.row(id).unwrap();
            let ValueRef::Reference(loan) = layout.read(row, &field).unwrap() else {
                panic!("reference expected")
            };
            assert_eq!(loan.object_type(), actual.object_type());
            let map_type = MapType::new(
                ValueType::Boolean,
                ValueType::Reference(declared.object_type().clone()),
                None,
            )
            .unwrap();
            let (_, storage) = crate::test_support::context();
            let map = from_admitted_map(
                map_type.checked_copy(bounds, &storage).unwrap(),
                vec![(Value::Boolean(true), Value::Reference(actual.clone()))],
                bounds,
                &storage,
            )
            .unwrap();
            let expected = ValueType::Map(admitted(map_type));
            let encoded = layout
                .payload_for_typed_value(&map, &expected, 0, bounds)
                .unwrap();
            layout
                .validate_payload_tree(ClockLoans::default(), &encoded.bytes, &expected)
                .unwrap();
            let foreign = ObjectReference::construct(
                row_test_reference().universe().clone(),
                actual.object_type().clone(),
                actual.object().clone(),
            );
            assert!(layout.encode(&state(foreign), &mut buffer, bounds).is_err());
            assert!(layout
                .encode(
                    &state(object_reference_to("unrelated")),
                    &mut buffer,
                    bounds
                )
                .is_err());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn reference_universe_preparation_preserves_the_callers_stop() {
        let reference = object_reference();
        let references = BTreeMap::from([(reference.object_type().clone(), vec![reference])]);
        let cancel = filament_exact::Cancel::new();
        let cause = filament_exact::CancelCause::Deadline;
        let bounds = Bounds::new(crate::test_support::value_limits(), cancel.clone());
        cancel.cancel(cause);
        let (_, storage) = crate::test_support::context();

        let stop = PackedLayout::new(
            None,
            &[],
            &BTreeMap::new(),
            &BTreeMap::new(),
            &references,
            true,
            &bounds,
            &storage,
        )
        .expect_err("reference universe preparation observes the cancellation");

        assert_eq!(stop, Stop::Cancelled { cause });
    }

    fn pack(layout: &PackedLayout, state: &ModelState) -> Option<PackedModelState> {
        roomy(|bounds, storage| layout.pack(state, bounds, storage).expect("roomy bounds"))
    }

    fn unpack(layout: &PackedLayout, packed: &PackedModelState) -> Option<ModelState> {
        roomy(|bounds, storage| {
            layout
                .unpack(packed, bounds, storage)
                .expect("roomy bounds")
        })
    }

    fn admitted<T>(value: T) -> StorageBox<T> {
        roomy(|bounds, storage| StorageBox::admitted(value, bounds, storage).expect("roomy bounds"))
    }

    fn declaration(name: &str) -> DeclarationKey {
        DeclarationKey {
            package: "packed-test".to_owned(),
            node: name.to_owned(),
        }
    }

    fn object_reference() -> ObjectReference {
        object_reference_to("object-type")
    }

    fn row_test_reference() -> ObjectReference {
        let (bounds, storage) = crate::test_support::context();
        let universe = filament_exact::UniverseId::construct(
            filament_exact::NodeKey::construct(
                "row-test-package".to_owned(),
                vec![
                    filament_exact::PathSegment::Text("model".to_owned()),
                    filament_exact::PathSegment::Text("object_type".to_owned()),
                    filament_exact::PathSegment::Text("row-test-root".to_owned()),
                ],
                0,
                &bounds,
                &storage,
            )
            .expect("test universe node is checked"),
            &bounds,
            &storage,
        )
        .expect("test universe identity is checked");
        let original = filament_exact::OriginalDeclarationKey::construct(
            "packed-test".to_owned(),
            "object-type".to_owned(),
            &bounds,
            &storage,
        )
        .expect("test object type declaration is checked");
        let object_type = EffectiveId::construct(None, original, &bounds, &storage)
            .expect("test object type is effective");
        let object = filament_exact::ObjectId::construct("member".to_owned(), &bounds, &storage)
            .expect("test object id is checked");
        ObjectReference::construct(universe, object_type, object)
    }

    fn object_reference_to(type_name: &str) -> ObjectReference {
        object_reference_named(type_name, "member")
    }

    fn packed_test_universe(
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> filament_exact::UniverseId {
        let root = filament_exact::NodeKey::construct(
            "packed-test".to_owned(),
            ["model", "object_type", "object-type"]
                .map(|part| filament_exact::PathSegment::Text(part.to_owned()))
                .into(),
            0,
            bounds,
            storage,
        )
        .unwrap();
        filament_exact::UniverseId::construct(root, bounds, storage).unwrap()
    }

    fn object_reference_named(type_name: &str, object_name: &str) -> ObjectReference {
        roomy(|bounds, storage| {
            let target = EffectiveId::construct(
                None,
                filament_exact::OriginalDeclarationKey::construct(
                    "packed-test".to_owned(),
                    type_name.to_owned(),
                    bounds,
                    storage,
                )
                .expect("checked declaration identity"),
                bounds,
                storage,
            )
            .expect("checked effective identity");
            ObjectReference::construct(
                packed_test_universe(bounds, storage),
                target,
                filament_exact::ObjectId::construct(object_name.to_owned(), bounds, storage)
                    .expect("valid object id"),
            )
        })
    }

    fn state_with_value(value: Value) -> ModelState {
        ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(declaration("field"), admitted(value))]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        }
    }

    fn state(value: i64) -> ModelState {
        state_with_value(Value::Integer(Integer::from(value)))
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_field_lookup_and_updates_preserve_omitted_parent_fields() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent_state = state_with_value(Value::Boolean(false));
        let parent = pack(&layout, &parent_state).expect("parent packs");
        let parent_bytes = parent
            .with_row_bytes(<[u8]>::to_vec)
            .expect("parent row remains retained");
        let expected =
            pack(&layout, &state_with_value(Value::Boolean(true))).expect("updated state packs");
        let mut output = RowBuffer::new();
        let updated = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Present(Value::Boolean(true)),
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained");
        updated.expect("one field update applies");
        let expected_bytes = expected
            .with_row_bytes(<[u8]>::to_vec)
            .expect("expected row remains retained");
        assert_eq!(output.as_slice(), expected_bytes);
        assert_eq!(
            parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("parent row remains retained"),
            parent_bytes,
            "the borrowed parent remains unchanged"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_duplicate_update_refuses_and_clears_output() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent = pack(&layout, &state_with_value(Value::Boolean(false))).expect("parent packs");
        let mut output = RowBuffer::new();
        output
            .try_extend_from_slice(&[0xff])
            .expect("initial output grows");
        let error = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(false)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("duplicate target is rejected");
        assert_eq!(error.code, RowLayoutErrorCode::DuplicateTarget);
        assert!(
            output.as_slice().is_empty(),
            "refusal clears pending output"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_lookup_rejects_reference_with_ambiguous_population_owner() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let population = |name: &str| StatePopulation {
            key: declaration(name),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            Arc::new(vec![StateField {
                key: declaration("field"),
                name: "value".to_owned(),
                value_type: admitted(ValueType::Boolean),
                optional: false,
            }]),
        )]);
        let populations = [
            population("first-population"),
            population("second-population"),
        ];
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &populations,
                &BTreeMap::from([
                    (declaration("first-population"), vec!["member".to_owned()]),
                    (declaration("second-population"), vec!["member".to_owned()]),
                ]),
                &fields,
                &BTreeMap::from([(target, vec![reference.clone()])]),
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("bounded scalar type has a packed layout");

        let error = layout
            .field_id(
                &declaration("first-population"),
                &reference,
                &declaration("field"),
            )
            .expect_err("ambiguous reference owner is not admitted to either population");
        assert_eq!(error.code, RowLayoutErrorCode::UnknownTarget);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_field_and_remove_updates_bind_reference_to_active_variant() {
        let reference_a = object_reference_to("type-a");
        let reference_b = object_reference_to("type-b");
        let target_a = reference_a.object_type().clone();
        let target_b = reference_b.object_type().clone();
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("type-a"), declaration("type-b")],
            symmetric: false,
        };
        let fields = BTreeMap::from([
            (
                declaration("type-a"),
                Arc::new(vec![StateField {
                    key: declaration("field-a"),
                    name: "a".to_owned(),
                    value_type: admitted(ValueType::Boolean),
                    optional: false,
                }]),
            ),
            (
                declaration("type-b"),
                Arc::new(vec![
                    StateField {
                        key: declaration("field-a"),
                        name: "a".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                    StateField {
                        key: declaration("field-b"),
                        name: "b".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                ]),
            ),
        ]);
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                &BTreeMap::from([
                    (target_a, vec![reference_a.clone()]),
                    (target_b, vec![reference_b.clone()]),
                ]),
                true,
                bounds,
                storage,
            )
            .expect("two-variant layout is admitted")
        })
        .expect("two-variant layout is admitted");
        assert_eq!(
            layout
                .field_id(
                    &declaration("population"),
                    &reference_a,
                    &declaration("field-b"),
                )
                .expect_err("A reference cannot select B's field")
                .code,
            RowLayoutErrorCode::UnknownField
        );
        layout
            .field_id(
                &declaration("population"),
                &reference_b,
                &declaration("field-a"),
            )
            .expect("shared field identity resolves through either declared variant");
        let parent_state = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("type-a"),
                        fields: BTreeMap::from([(
                            declaration("field-a"),
                            admitted(Value::Boolean(false)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &parent_state).expect("A parent packs");
        let mut output = RowBuffer::new();
        let remove_error = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Remove {
                            population: &declaration("population"),
                            object: &reference_b,
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("B cannot remove active A");
        assert_eq!(remove_error.code, RowLayoutErrorCode::UnknownTarget);

        let field_error = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference_b,
                            field: &declaration("field-b"),
                            value: &FieldValue::Present(Value::Boolean(true)),
                        }],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("B field cannot update active A");
        assert_eq!(field_error.code, RowLayoutErrorCode::UnknownField);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_membership_update_requires_and_applies_active_fields() {
        let reference = object_reference();
        let target = reference.object_type().clone();
        let layout = layout_with_references(
            ValueType::Boolean,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        layout
            .field_id(
                &declaration("population"),
                &reference,
                &declaration("field"),
            )
            .expect("checked field resolves");
        let parent_state = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &parent_state).expect("empty population packs");
        let mut output = RowBuffer::new();
        let updated = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained");
        updated.expect("membership plus complete field update applies");
        let expected = pack(&layout, &state_with_value(Value::Boolean(true)))
            .expect("expected populated state packs");
        let expected_bytes = expected
            .with_row_bytes(<[u8]>::to_vec)
            .expect("expected row remains retained");
        assert_eq!(output.as_slice(), expected_bytes);

        let mut reverse_output = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                        ],
                        &mut reverse_output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("field may precede its simultaneous creation");
        assert_eq!(reverse_output.as_slice(), expected_bytes);

        let created_row = RowRef::try_from_bytes(reverse_output.as_slice(), layout.row_schema())
            .expect("created row validates");
        let mut removed_output = RowBuffer::new();
        roomy(|bounds, _storage| {
            layout.apply_updates(
                created_row,
                &[RowUpdate::Remove {
                    population: &declaration("population"),
                    object: &reference,
                }],
                &mut removed_output,
                bounds,
            )
        })
        .expect("existing object removes");
        let empty = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let expected_empty = pack(&layout, &empty).expect("empty state packs");
        assert_eq!(
            removed_output.as_slice(),
            expected_empty
                .with_row_bytes(<[u8]>::to_vec)
                .expect("empty expected row remains retained")
        );

        let mut refused = RowBuffer::new();
        let error = parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[RowUpdate::Create {
                            population: &declaration("population"),
                            object: &reference,
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("active nonoptional field cannot be left uninitialized");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidPath);
        assert!(
            refused.as_slice().is_empty(),
            "refusal clears pending output"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn dynamic_payloads_reject_wrong_nested_and_bounded_element_domains() {
        roomy(|bounds, storage| {
            let expected_option = ValueType::option(ValueType::String, bounds, storage)
                .expect("Option<Text> target is checked");
            let wrong_option_type = ValueType::option(integer_type(0, 2), bounds, storage)
                .expect("Option<Int> source is checked");
            let wrong_none = option_value(&wrong_option_type, None);
            let reference = object_reference();
            let references =
                BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
            let option_layout = layout_with_references(expected_option, &references);
            let PackedValueType::Dynamic(_) =
                &option_layout.schema.populations[0].objects[0].variants[0].fields[0].value
            else {
                panic!("Option<Text> has a dynamic payload descriptor");
            };
            let valid_none = option_value(&ValueType::String, None);
            let parent_payload = option_layout
                .payload_for_value(&valid_none, 0, bounds)
                .expect("valid Option<Text>::None payload");
            let mut parent_buffer = RowBuffer::new();
            let mut parent_bytes = vec![0; option_layout.row_schema().byte_len()];
            set_row_bit(
                &mut parent_bytes,
                option_layout.schema.field_descriptors[0].object_bit_offset,
                true,
            )
            .unwrap();
            set_row_bits(
                &mut parent_bytes,
                option_layout.schema.field_descriptors[0].bit_offset,
                64,
                0,
            )
            .unwrap();
            parent_buffer.try_extend_from_slice(&parent_bytes).unwrap();
            parent_buffer.try_push_payload(&parent_payload).unwrap();
            option_layout
                .schema
                .payload_issuer
                .finish(&mut parent_buffer)
                .unwrap();
            let parent = parent_buffer
                .try_row(option_layout.row_schema())
                .expect("parent row has a valid payload owner");
            let mut refused = RowBuffer::new();
            let error = option_layout
                .apply_updates(
                    parent,
                    &[RowUpdate::Field {
                        population: &declaration("population"),
                        object: &reference,
                        field: &declaration("field"),
                        value: &FieldValue::Present(wrong_none),
                    }],
                    &mut refused,
                    bounds,
                )
                .expect_err("Option<Int>::None cannot erase into Option<Text>");
            assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);
            assert!(
                refused.as_slice().is_empty(),
                "refusal precedes publication"
            );

            let target_collection =
                CollectionType::new(CollectionKind::Sequence, integer_type(0, 2), None);
            let target_type = ValueType::Collection(admitted(target_collection));
            let source_collection =
                CollectionType::new(CollectionKind::Sequence, integer_type(0, 9), None);
            let out_of_range = completed(form_collection(
                &source_collection,
                vec![Value::Integer(Integer::from(5_i64))],
                bounds,
                storage,
            ))
            .expect("source collection is admitted in its wider domain");
            let target_collection = match &target_type {
                ValueType::Collection(collection) => collection,
                _ => unreachable!("constructed collection type"),
            };
            let valid_empty = completed(form_collection(
                target_collection,
                Vec::new(),
                bounds,
                storage,
            ))
            .expect("empty target collection is admitted");
            let collection_layout = layout_with_references(target_type, &references);
            let PackedValueType::Dynamic(_) =
                &collection_layout.schema.populations[0].objects[0].variants[0].fields[0].value
            else {
                panic!("unbounded collection has a dynamic payload descriptor");
            };
            let parent_payload = collection_layout
                .payload_for_value(&valid_empty, 0, bounds)
                .expect("valid empty target collection payload");
            let mut parent_buffer = RowBuffer::new();
            let mut parent_bytes = vec![0; collection_layout.row_schema().byte_len()];
            set_row_bit(
                &mut parent_bytes,
                collection_layout.schema.field_descriptors[0].object_bit_offset,
                true,
            )
            .unwrap();
            set_row_bits(
                &mut parent_bytes,
                collection_layout.schema.field_descriptors[0].bit_offset,
                64,
                0,
            )
            .unwrap();
            parent_buffer.try_extend_from_slice(&parent_bytes).unwrap();
            parent_buffer.try_push_payload(&parent_payload).unwrap();
            collection_layout
                .schema
                .payload_issuer
                .finish(&mut parent_buffer)
                .unwrap();
            let parent = parent_buffer
                .try_row(collection_layout.row_schema())
                .expect("parent row has a valid payload owner");
            let mut refused = RowBuffer::new();
            let error = collection_layout
                .apply_updates(
                    parent,
                    &[RowUpdate::Field {
                        population: &declaration("population"),
                        object: &reference,
                        field: &declaration("field"),
                        value: &FieldValue::Present(out_of_range),
                    }],
                    &mut refused,
                    bounds,
                )
                .expect_err("out-of-range element is rejected before dynamic erasure");
            assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);
            assert!(
                refused.as_slice().is_empty(),
                "refusal precedes publication"
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_option_null_differs_from_absent_and_wrong_domain_empty_option_refuses() {
        let payload_type = ValueType::Boolean;
        let option_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("option type admits")
        });
        let reference = row_test_reference();
        let references =
            BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
        let option_layout = two_field_layout_with_references(option_type, true, &references);
        let parent_state = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(
                            declaration("second"),
                            admitted(Value::Boolean(true)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let parent = pack(&option_layout, &parent_state).expect("omitted option packs");
        let mut updated_bytes = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("first"),
                            value: &FieldValue::Null,
                        }],
                        &mut updated_bytes,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("null Option update applies");
        let present_null = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([
                            (
                                declaration("first"),
                                admitted(option_value(&payload_type, None)),
                            ),
                            (declaration("second"), admitted(Value::Boolean(true))),
                        ]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let expected = pack(&option_layout, &present_null).expect("present Option(None) packs");
        assert_ne!(
            updated_bytes.as_slice(),
            expected
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected row remains retained"),
            "explicit Null has a distinct tag from a present Option(None)",
        );
        let null_row = RowRef::try_from_bytes(updated_bytes.as_slice(), option_layout.row_schema())
            .expect("Null row has a valid fixed shape");
        let null_field = RowLayout::field(&option_layout, option_layout.schema().field_id(0))
            .expect("null field handle");
        assert_eq!(
            RowLayout::read(&option_layout, null_row, &null_field),
            Ok(fsl_eval_kernel::row_view::ValueRef::Null),
        );
        assert_ne!(
            updated_bytes.as_slice(),
            parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("parent row remains retained"),
            "explicit null differs from absent"
        );

        let option_state = state_with_value(option_value(&payload_type, None));
        let wrong_option_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("option type admits")
        });
        let wrong_option_layout = layout_with_references(wrong_option_type, &references);
        let option_parent = pack(&wrong_option_layout, &option_state).expect("Option packs");
        let empty_option_parent = pack(
            &wrong_option_layout,
            &ModelState {
                populations: BTreeMap::from([(
                    declaration("population"),
                    Arc::new(BTreeMap::new()),
                )]),
                extents: Vec::new(),
            },
        )
        .expect("empty Option state packs");
        let mut created_null = RowBuffer::new();
        empty_option_parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    wrong_option_layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("field"),
                                value: &FieldValue::Null,
                            },
                        ],
                        &mut created_null,
                        bounds,
                    )
                })
            })
            .expect("empty parent row remains retained")
            .expect("Null initializes required Option field");
        assert_ne!(
            created_null.as_slice(),
            option_parent
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected Option row remains retained"),
            "new-object Null is distinct from Option(None)",
        );
        let created_null_row =
            RowRef::try_from_bytes(created_null.as_slice(), wrong_option_layout.row_schema())
                .expect("created Null row has a valid fixed shape");
        let field = RowLayout::field(
            &wrong_option_layout,
            wrong_option_layout.schema().field_id(0),
        )
        .expect("created Null field handle");
        assert_eq!(
            RowLayout::read(&wrong_option_layout, created_null_row, &field),
            Ok(fsl_eval_kernel::row_view::ValueRef::Null),
        );
        let wrong_option_payload = integer_type(0, 3);
        let wrong_option = roomy(|bounds, storage| {
            let wrong_type = ValueType::option(wrong_option_payload, bounds, storage)
                .expect("wrong option type admits");
            option_value(&wrong_type, None)
        });
        let mut refused = RowBuffer::new();
        let error = option_parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    wrong_option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Present(wrong_option),
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("wrong empty Option payload domain refuses");
        assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);

        let non_option_layout = layout_with_references(ValueType::Boolean, &references);
        let non_option_parent = pack(&non_option_layout, &state_with_value(Value::Boolean(false)))
            .expect("boolean parent packs");
        let error = non_option_parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    non_option_layout.apply_updates(
                        row,
                        &[RowUpdate::Field {
                            population: &declaration("population"),
                            object: &reference,
                            field: &declaration("field"),
                            value: &FieldValue::Null,
                        }],
                        &mut refused,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect_err("non-Option null refuses");
        assert_eq!(error.code, RowLayoutErrorCode::UnsupportedDomain);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_update_rejects_invalid_untouched_parent_bits() {
        let layout = layout(ValueType::Boolean);
        let mut invalid_bytes = vec![0; layout.row_schema().byte_len()];
        invalid_bytes[0] = 0b10;
        let parent = RowRef::try_from_bytes(&invalid_bytes, layout.row_schema())
            .expect("outer padding remains canonical");
        let mut output = RowBuffer::new();
        let error =
            roomy(|bounds, _storage| layout.apply_updates(parent, &[], &mut output, bounds))
                .expect_err("invalid untouched payload is rejected");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidSchema);
        assert!(output.as_slice().is_empty(), "refusal clears output");

        let payload_type = integer_type(0, 3);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("option type admits")
        });
        let reference = object_reference();
        let references = BTreeMap::from([(reference.object_type().clone(), vec![reference])]);
        let option_layout = layout_with_references(option_type, &references);
        let option_state = state_with_value(option_value(&payload_type, None));
        let option_parent = pack(&option_layout, &option_state).expect("Option packs");
        let mut invalid_nested = option_parent
            .with_row_bytes(<[u8]>::to_vec)
            .expect("Option row remains retained");
        invalid_nested[0] |= 1 << 3;
        let parent = RowRef::try_from_bytes(&invalid_nested, option_layout.row_schema())
            .expect("outer padding remains canonical");
        let error =
            roomy(|bounds, _storage| option_layout.apply_updates(parent, &[], &mut output, bounds))
                .expect_err("unused nested Option payload bits are rejected");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidSchema);
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_create_leaves_omitted_optional_fields_absent() {
        let reference = object_reference();
        let references =
            BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]);
        let layout = two_field_layout_with_references(ValueType::Boolean, true, &references);
        let empty = ModelState {
            populations: BTreeMap::from([(declaration("population"), Arc::new(BTreeMap::new()))]),
            extents: Vec::new(),
        };
        let parent = pack(&layout, &empty).expect("empty state packs");
        let mut output = RowBuffer::new();
        parent
            .with_row_view(|row| {
                roomy(|bounds, _storage| {
                    layout.apply_updates(
                        row,
                        &[
                            RowUpdate::Create {
                                population: &declaration("population"),
                                object: &reference,
                            },
                            RowUpdate::Field {
                                population: &declaration("population"),
                                object: &reference,
                                field: &declaration("second"),
                                value: &FieldValue::Present(Value::Boolean(true)),
                            },
                        ],
                        &mut output,
                        bounds,
                    )
                })
            })
            .expect("parent row remains retained")
            .expect("mandatory field initializes and optional stays absent");
        let expected = ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields: BTreeMap::from([(
                            declaration("second"),
                            admitted(Value::Boolean(true)),
                        )]),
                    }),
                )])),
            )]),
            extents: Vec::new(),
        };
        let expected = pack(&layout, &expected).expect("expected created row packs");
        assert_eq!(
            output.as_slice(),
            expected
                .with_row_bytes(<[u8]>::to_vec)
                .expect("expected row remains retained")
        );
    }

    fn field_value(state: &ModelState) -> &Value {
        &state.populations[&declaration("population")]["member"].fields[&declaration("field")]
    }

    fn assert_typed_round_trip(value_type: ValueType, value: Value) {
        let layout = layout(value_type);
        let original = state_with_value(value);
        let packed = pack(&layout, &original).expect("bounded value packs");
        let row = packed
            .with_row_bytes(<[u8]>::to_vec)
            .expect("packed row stays live");
        let tiles = packed
            .with_row_tiles(3, |tiles| tiles.map(<[u8]>::to_vec).collect::<Vec<_>>())
            .expect("packed row tiles stay live");
        assert_eq!(tiles.concat(), row, "tiles cover the row exactly");
        let restored = unpack(&layout, &packed).expect("bounded value restores");
        assert_eq!(
            pack(&layout, &restored),
            Some(packed),
            "restored value preserves its exact packed identity"
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn packed_word_codec_is_little_endian_and_checks_fragments() {
        assert!(matches!(
            fallible_vec::<u64>(usize::MAX),
            Err(Stop::Physical(PhysicalStop::Allocation { .. }))
        ));
        let mut writer = BitWriter::with_capacity(69).expect("two-word row allocation");
        writer.write(0x0123_4567_89ab_cdef, 64);
        writer.write(0b1_0101, 5);
        assert!(!writer.failed);
        assert_eq!(writer.bit_len, 69);
        assert_eq!(
            writer.bytes.get(0..8),
            Some(&0x0123_4567_89ab_cdef_u64.to_le_bytes()[..])
        );
        assert_eq!(writer.bytes.get(8..16), Some(&0x15_u64.to_le_bytes()[..]));

        let mut reader = BitReader::new(&writer.bytes, 69).expect("word-sized row");
        assert_eq!(reader.read(64), Some(0x0123_4567_89ab_cdef));
        assert_eq!(reader.read(5), Some(0b1_0101));
        assert_eq!(reader.read(1), None);
        assert_eq!(reader.skip(usize::MAX), None);
        assert!(BitReader::new(&writer.bytes[..8], 69).is_none());

        let mut short_writer = BitWriter::with_capacity(3).expect("one-word row allocation");
        short_writer.write(0b1111, 4);
        assert!(short_writer.failed);
        assert_eq!(short_writer.bit_len, 0);
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn row_layout_bounded_sequence_set_bag_and_map_round_trip() {
        use fsl_eval_kernel::row_view::ValueSelector;

        roomy(|bounds, storage| {
            let range = || {
                ValueType::Int(
                    filament_exact::IntegerInterval::construct(
                        Integer::from(0_i64),
                        Integer::from(7_i64),
                        bounds,
                    )
                    .expect("nonempty integer range"),
                )
            };
            let bound = Some(filament_exact::CardinalityBound::new(0, 3).expect("valid bound"));
            for kind in [
                CollectionKind::Sequence,
                CollectionKind::Set,
                CollectionKind::Bag,
                CollectionKind::OrderedSet,
            ] {
                let collection_type = CollectionType::new(kind, range(), bound);
                let value = completed(form_collection(
                    &collection_type,
                    vec![
                        Value::Integer(Integer::from(3_i64)),
                        Value::Integer(Integer::from(1_i64)),
                    ],
                    bounds,
                    storage,
                ))
                .expect("valid bounded collection");
                let value_type = ValueType::Collection(admitted(
                    collection_type
                        .checked_copy(bounds, storage)
                        .expect("type descriptor copy"),
                ));
                assert_typed_round_trip(value_type, value);
            }

            let nested_collection = CollectionType::new(
                CollectionKind::Sequence,
                range(),
                Some(filament_exact::CardinalityBound::new(0, 2).expect("valid bound")),
            );
            let nested_payload_type = ValueType::Collection(admitted(
                nested_collection
                    .checked_copy(bounds, storage)
                    .expect("nested collection type copies"),
            ));
            let nested_collection_value = completed(form_collection(
                &nested_collection,
                vec![Value::Integer(Integer::from(2_i64))],
                bounds,
                storage,
            ))
            .expect("nested collection value is admitted");
            let nested_option = option_value(&nested_payload_type, Some(nested_collection_value));
            let nested_option_type = roomy(|bounds, storage| {
                ValueType::option(
                    nested_payload_type
                        .checked_copy(bounds, storage)
                        .expect("nested option payload copies"),
                    bounds,
                    storage,
                )
                .expect("nested option type is admitted")
            });
            assert_typed_round_trip(nested_option_type, nested_option);

            let map_type = MapType::new(range(), range(), bound).expect("leaf map key type");
            let map_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(5_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("valid bounded map");
            let reversed_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(5_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("same bounded map in reverse insertion order");
            let value_type = ValueType::Map(admitted(map_type));
            let map_layout = layout(value_type);
            let retained_map = map_layout
                .payload_for_value(&map_value, 0, bounds)
                .expect("map payload encodes");
            let Value::Map(retained_map_value) = &map_value else {
                panic!("map constructor returns a Map value");
            };
            let retained_map_type = ValueType::Map(admitted(
                retained_map_value
                    .map_type()
                    .checked_copy(bounds, storage)
                    .expect("retained map type copies"),
            ));
            let map_view = map_layout
                .payload_value(ClockLoans::default(), &retained_map, &retained_map_type)
                .expect("map payload lends a typed view");
            assert_eq!(map_view, ValueRef::Map { length: 2 });
            let mut map_children = Vec::new();
            map_layout
                .visit_payload_children(
                    ClockLoans::default(),
                    map_view,
                    &retained_map,
                    &retained_map_type,
                    &[],
                    &mut |child| {
                        map_children.push(child.selector);
                        Ok(())
                    },
                )
                .expect("map children visit without exposing encoded pairs");
            assert_eq!(
                map_children,
                vec![
                    ValueSelector::Key(0),
                    ValueSelector::Mapped(0),
                    ValueSelector::Key(1),
                    ValueSelector::Mapped(1),
                ]
            );
            let packed = pack(&map_layout, &state_with_value(map_value)).expect("map packs");
            let reversed_state = state_with_value(reversed_value);
            let reversed = pack(&map_layout, &reversed_state).expect("reversed map packs");
            assert_eq!(packed, reversed, "map rows use canonical key order");
            let restored = unpack(&map_layout, &packed).expect("map restores");
            assert_eq!(pack(&map_layout, &restored), Some(packed));

            let float_map_type = MapType::new(
                ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
                range(),
                bound,
            )
            .expect("bounded float-key map type");
            let float_map_entries = || {
                vec![
                    (
                        Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                    (
                        Value::Float(IeeeValue::binary64(0)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                ]
            };
            let float_map = from_admitted_map(
                float_map_type
                    .checked_copy(bounds, storage)
                    .expect("float map type copy"),
                float_map_entries(),
                bounds,
                storage,
            )
            .expect("valid bounded float-key map");
            let reversed_float_map = from_admitted_map(
                float_map_type
                    .checked_copy(bounds, storage)
                    .expect("float map type copy"),
                vec![
                    (
                        Value::Float(IeeeValue::binary64(0)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("same bounded float-key map in reverse insertion order");
            let float_layout = layout(ValueType::Map(admitted(float_map_type)));
            let float_packed = pack(&float_layout, &state_with_value(float_map))
                .expect("float map keys pack in canonical total order");
            let reversed_float_packed = pack(&float_layout, &state_with_value(reversed_float_map))
                .expect("reversed float map keys pack");
            assert_eq!(float_packed, reversed_float_packed);
            let float_restored = unpack(&float_layout, &float_packed).expect("float map restores");
            assert_eq!(pack(&float_layout, &float_restored), Some(float_packed));

            let row_bytes = map_layout
                .schema
                .bit_len
                .saturating_add(63)
                .checked_div(64)
                .unwrap_or(usize::MAX)
                .saturating_mul(8);
            let order_lease = 2 * std::mem::size_of::<usize>();
            let bounded = StorageBudget::new(
                filament_exact::StorageClass::Workspace,
                u64::try_from(order_lease - 1).expect("fixture size fits"),
            );
            assert!(map_layout
                .pack(&reversed_state, bounds, &bounded)
                .expect("optional map sort refusal does not stop execution")
                .is_none());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_updates_reject_noncanonical_set_and_map_order() {
        roomy(|bounds, storage| {
            let range = || {
                ValueType::Int(
                    filament_exact::IntegerInterval::construct(
                        Integer::from(0_i64),
                        Integer::from(7_i64),
                        bounds,
                    )
                    .expect("nonempty integer range"),
                )
            };
            let maximum = Some(filament_exact::CardinalityBound::new(0, 3).expect("bound"));
            let set_type = CollectionType::new(CollectionKind::Set, range(), maximum);
            let set_value = completed(form_collection(
                &set_type,
                vec![
                    Value::Integer(Integer::from(2_i64)),
                    Value::Integer(Integer::from(1_i64)),
                ],
                bounds,
                storage,
            ))
            .expect("set is admitted");
            let set_layout = layout(ValueType::Collection(admitted(set_type)));
            let set_state = state_with_value(set_value);
            let set_row = pack(&set_layout, &set_state).expect("set row packs");
            let set_object = &set_layout.schema.populations[0].objects[0];
            let set_field_offset = 1 + usize::from(set_object.type_bits);
            let mut reversed_set = set_row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row retained");
            let elements = set_field_offset + 2;
            set_row_bits(&mut reversed_set, elements, 3, 2).expect("first key fits");
            set_row_bits(&mut reversed_set, elements + 3, 3, 1).expect("second key fits");
            let invalid_set = RowRef::try_from_bytes(&reversed_set, set_layout.row_schema())
                .expect("outer row shape is valid");
            let set_field = RowLayout::field(&set_layout, set_layout.row_schema().field_id(0))
                .expect("set field handle");
            assert_eq!(
                RowLayout::read(&set_layout, invalid_set, &set_field)
                    .expect_err("raw reordered Set is rejected before reading")
                    .code,
                RowLayoutErrorCode::NonCanonicalPadding,
            );
            let mut output = RowBuffer::new();
            assert_eq!(
                set_layout
                    .apply_updates(invalid_set, &[], &mut output, bounds)
                    .expect_err("reordered set entries are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
            let mut duplicate_set = reversed_set.clone();
            set_row_bits(&mut duplicate_set, elements, 3, 1).expect("first key fits");
            set_row_bits(&mut duplicate_set, elements + 3, 3, 1).expect("second key fits");
            let invalid_set = RowRef::try_from_bytes(&duplicate_set, set_layout.row_schema())
                .expect("outer row shape is valid");
            assert_eq!(
                RowLayout::read(&set_layout, invalid_set, &set_field)
                    .expect_err("raw duplicate Set is rejected before reading")
                    .code,
                RowLayoutErrorCode::NonCanonicalPadding,
            );
            assert_eq!(
                set_layout
                    .apply_updates(invalid_set, &[], &mut output, bounds)
                    .expect_err("duplicate set members are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );

            let map_type = MapType::new(range(), range(), maximum).expect("map key type");
            let map_value = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("map type copy"),
                vec![
                    (
                        Value::Integer(Integer::from(2_i64)),
                        Value::Integer(Integer::from(4_i64)),
                    ),
                    (
                        Value::Integer(Integer::from(1_i64)),
                        Value::Integer(Integer::from(3_i64)),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("map is admitted");
            let map_layout = layout(ValueType::Map(admitted(map_type)));
            let map_row = pack(&map_layout, &state_with_value(map_value)).expect("map packs");
            let map_object = &map_layout.schema.populations[0].objects[0];
            let map_field_offset = 1 + usize::from(map_object.type_bits);
            let mut reversed_map = map_row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row retained");
            let entries = map_field_offset + 2;
            set_row_bits(&mut reversed_map, entries, 3, 2).expect("first key fits");
            set_row_bits(&mut reversed_map, entries + 6, 3, 1).expect("second key fits");
            let invalid_map = RowRef::try_from_bytes(&reversed_map, map_layout.row_schema())
                .expect("outer row shape is valid");
            let map_field = RowLayout::field(&map_layout, map_layout.row_schema().field_id(0))
                .expect("map field handle");
            assert_eq!(
                RowLayout::read(&map_layout, invalid_map, &map_field)
                    .expect_err("raw reordered Map is rejected before reading")
                    .code,
                RowLayoutErrorCode::NonCanonicalPadding,
            );
            assert_eq!(
                map_layout
                    .apply_updates(invalid_map, &[], &mut output, bounds)
                    .expect_err("reordered map keys are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
            let mut duplicate_map = reversed_map.clone();
            set_row_bits(&mut duplicate_map, entries, 3, 1).expect("first key fits");
            set_row_bits(&mut duplicate_map, entries + 6, 3, 1).expect("second key fits");
            let invalid_map = RowRef::try_from_bytes(&duplicate_map, map_layout.row_schema())
                .expect("outer row shape is valid");
            assert_eq!(
                RowLayout::read(&map_layout, invalid_map, &map_field)
                    .expect_err("raw duplicate Map keys are rejected before reading")
                    .code,
                RowLayoutErrorCode::NonCanonicalPadding,
            );
            assert_eq!(
                map_layout
                    .apply_updates(invalid_map, &[], &mut output, bounds)
                    .expect_err("duplicate map keys are noncanonical")
                    .code,
                RowLayoutErrorCode::InvalidSchema
            );
            assert!(output.as_slice().is_empty());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_key_validation_uses_exact_float_and_reference_order() {
        let negative_zero = 0x8000_0000_0000_0000_u64.to_le_bytes();
        let positive_zero = 0_u64.to_le_bytes();
        let mut negative = BitReader {
            bytes: &negative_zero,
            bit_len: 64,
            bit_index: 0,
        };
        let mut positive = BitReader {
            bytes: &positive_zero,
            bit_len: 64,
            bit_index: 0,
        };

        let low = object_reference_named("object-type", "a");
        let high = object_reference_named("object-type", "z");
        let references = vec![high, low];
        let identity_bytes = roomy(|bounds, _storage| {
            references
                .iter()
                .map(|reference| PackedLayout::reference_identity_bytes(reference, bounds))
                .collect::<Result<Vec<_>, _>>()
                .expect("prepared reference identities encode")
        });
        let reference_code = PackedValueType::Reference {
            target: references[1].object_type().clone(),
            references,
            identity_bytes,
            bits: 1,
        };
        let high_rank = 0_u64.to_le_bytes();
        let low_rank = 1_u64.to_le_bytes();
        let mut high_reader = BitReader {
            bytes: &high_rank,
            bit_len: 1,
            bit_index: 0,
        };
        let mut low_reader = BitReader {
            bytes: &low_rank,
            bit_len: 1,
            bit_index: 0,
        };
        roomy(|bounds, _storage| {
            assert_eq!(
                PackedValueType::Binary64
                    .compare_bits(&mut negative, &mut positive, bounds)
                    .expect("float comparison is bounded"),
                Some(Ordering::Less)
            );
            assert_eq!(
                reference_code
                    .compare_bits(&mut high_reader, &mut low_reader, bounds)
                    .expect("reference comparison is bounded"),
                Some(Ordering::Greater)
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_set_of_maps_survives_empty_update_validation() {
        roomy(|bounds, storage| {
            let map_bound = Some(filament_exact::CardinalityBound::new(0, 2).expect("map bound"));
            let optional_boolean = ValueType::option(ValueType::Boolean, bounds, storage)
                .expect("optional Boolean type is admitted");
            let map_type = MapType::new(
                ValueType::Boolean,
                optional_boolean
                    .checked_copy(bounds, storage)
                    .expect("map value type copy"),
                map_bound,
            )
            .expect("Boolean map type is admitted");
            let first_map = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("first map type copy"),
                vec![
                    (
                        Value::Boolean(false),
                        option_value(&ValueType::Boolean, None),
                    ),
                    (
                        Value::Boolean(true),
                        option_value(&ValueType::Boolean, Some(Value::Boolean(false))),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("first map is admitted");
            let second_map = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("second map type copy"),
                vec![
                    (
                        Value::Boolean(false),
                        option_value(&ValueType::Boolean, None),
                    ),
                    (
                        Value::Boolean(true),
                        option_value(&ValueType::Boolean, Some(Value::Boolean(true))),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("second map is admitted");
            let reversed_map = from_admitted_map(
                map_type
                    .checked_copy(bounds, storage)
                    .expect("reverse map type copy"),
                vec![
                    (
                        Value::Boolean(true),
                        option_value(&ValueType::Boolean, Some(Value::Boolean(false))),
                    ),
                    (
                        Value::Boolean(false),
                        option_value(&ValueType::Boolean, None),
                    ),
                ],
                bounds,
                storage,
            )
            .expect("reverse-insertion map is admitted");
            let layout = layout(ValueType::Boolean);
            let ordered = layout
                .payload_for_value(&first_map, 0, bounds)
                .expect("canonical map value encodes");
            let reversed = layout
                .payload_for_value(&reversed_map, 0, bounds)
                .expect("reverse-insertion map encodes canonically");
            assert_eq!(ordered, reversed);
            let set_type = CollectionType::new(
                CollectionKind::Set,
                ValueType::Map(admitted(
                    map_type
                        .checked_copy(bounds, storage)
                        .expect("nested map type copy"),
                )),
                Some(filament_exact::CardinalityBound::new(0, 2).expect("set bound")),
            );
            let set = completed(form_collection(
                &set_type,
                vec![first_map, second_map],
                bounds,
                storage,
            ))
            .expect("set of maps is admitted");
            let layout = self::layout(ValueType::Collection(admitted(
                set_type
                    .checked_copy(bounds, storage)
                    .expect("set type copy"),
            )));
            let row = pack(&layout, &state_with_value(set)).expect("set-of-maps row packs");
            let expected = row
                .with_row_bytes(<[u8]>::to_vec)
                .expect("row remains retained");
            let mut output = RowBuffer::new();
            row.with_row_view(|parent| {
                layout
                    .apply_updates(parent, &[], &mut output, bounds)
                    .expect("nested map keys validate under Exact ordering")
            })
            .expect("row remains retained");
            assert_eq!(output.as_slice(), expected);
        });
    }

    fn layout(value_type: ValueType) -> PackedLayout {
        layout_with_references(value_type, &BTreeMap::new())
    }

    fn semantic_dynamic_layout(bounds: &Bounds) -> PackedLayout {
        semantic_dynamic_layout_with_composites(Vec::new(), Vec::new(), bounds)
    }

    fn semantic_dynamic_two_field_layout(bounds: &Bounds) -> PackedLayout {
        use fsl_eval_kernel::row_view::PayloadIssuer;

        let storage = StorageBudget::new(filament_exact::StorageClass::Workspace, 1024);
        let field = |name: &str| PackedField {
            key: declaration(name),
            optional: false,
            value: PackedValueType::Dynamic(
                StorageBox::admitted(ValueType::Boolean, bounds, &storage)
                    .expect("test Boolean type is retained"),
            ),
        };
        let reference = row_test_reference();
        let identity = PackedObjectIdentity::of(&declaration("population"), &reference)
            .expect("dynamic test fixture uses the actual checked reference identity");
        let (row, payload_issuer) =
            PayloadIssuer::try_packed(24, 129).expect("two-field dynamic schema");
        let schema = PackedSchema {
            populations: vec![PackedPopulation {
                key: declaration("population"),
                objects: vec![PackedObject {
                    key: "member".to_owned(),
                    variants: vec![PackedObjectType {
                        identity: declaration("object-type"),
                        fields: vec![field("first"), field("second")],
                        bit_len: 128,
                    }],
                    type_bits: 0,
                    payload_bits: 128,
                }],
            }],
            population_references: BTreeMap::new(),
            object_slots: HashMap::from([(
                identity.clone(),
                PackedObjectSlot {
                    population: 0,
                    object: 0,
                    ordinal: 0,
                },
            )]),
            object_descriptors: vec![PackedObjectDescriptor {
                population: 0,
                object: 0,
                bit_offset: 0,
            }],
            field_descriptors: vec![
                PackedFieldDescriptor {
                    population: 0,
                    object: 0,
                    variant: 0,
                    field: 0,
                    object_bit_offset: 0,
                    bit_offset: 1,
                    bit_len: 64,
                },
                PackedFieldDescriptor {
                    population: 0,
                    object: 0,
                    variant: 0,
                    field: 1,
                    object_bit_offset: 0,
                    bit_offset: 65,
                    bit_len: 64,
                },
            ],
            field_lookup: HashMap::from([
                (
                    PackedFieldIdentity(identity.clone(), declaration("first")),
                    0,
                ),
                (PackedFieldIdentity(identity, declaration("second")), 1),
            ]),
            composites: CompositeDescriptors::Empty,
            composite_node_bytes: Vec::new(),
            enum_family_bytes: Vec::new(),
            reference_universes: Vec::new(),
            composite_record_bases: HashMap::new(),
            row,
            payload_issuer,
            graph_component: None,
            bit_len: 129,
            has_reference_fields: false,
            model_owner: Arc::new(()),
        };
        PackedLayout {
            schema: SharedArc::new(schema),
            probe: None,
        }
    }

    fn semantic_dynamic_layout_with_composites(
        composites: Vec<(
            filament_exact::NodeKey,
            filament_semantic_value::declaration::CompositeShape,
        )>,
        enum_families: Vec<filament_exact::NodeKey>,
        bounds: &Bounds,
    ) -> PackedLayout {
        let composite_storage =
            StorageBudget::new(filament_exact::StorageClass::Workspace, 1024 * 1024);
        use filament_semantic_value::declaration::{CompositeDeclaration, TypeEnvironment};
        let environment = TypeEnvironment::bounded(
            composites
                .into_iter()
                .enumerate()
                .map(|(index, (key, shape))| {
                    CompositeDeclaration::new(key, format!("Shape{index}"), shape)
                }),
            [],
            Default::default(),
            bounds,
            &composite_storage,
        )
        .expect("fixture declarations are admitted");
        let composites = CompositeDescriptors::Shared(Arc::new(environment));
        let (row, payload_issuer) = PayloadIssuer::try_packed(16, 65).expect("dynamic test schema");
        let field = PackedField {
            key: declaration("field"),
            optional: false,
            value: PackedValueType::Dynamic(
                StorageBox::admitted(
                    ValueType::Boolean,
                    bounds,
                    &StorageBudget::new(filament_exact::StorageClass::Workspace, 1024),
                )
                .expect("test dynamic type is retained"),
            ),
        };
        let object = PackedObject {
            key: "member".to_owned(),
            variants: vec![PackedObjectType {
                identity: declaration("object-type"),
                fields: vec![field],
                bit_len: 64,
            }],
            type_bits: 0,
            payload_bits: 64,
        };
        let mut composite_record_bases = HashMap::new();
        let mut next_composite_field = 1u32;
        for (key, shape) in composites.iter() {
            if let PackedCompositeShape::Record(fields) = shape {
                composite_record_bases.insert(key.clone(), next_composite_field);
                next_composite_field +=
                    u32::try_from(fields.len()).expect("test composite field count fits");
            }
        }
        let composite_node_bytes = composites
            .iter()
            .map(|(key, _)| {
                (
                    key.clone(),
                    PackedLayout::node_identity_bytes(&key, bounds)
                        .expect("test composite identity encodes"),
                )
            })
            .collect();
        let enum_family_bytes = enum_families
            .iter()
            .map(|key| {
                (
                    key.clone(),
                    PackedLayout::node_identity_bytes(key, bounds)
                        .expect("test enum identity encodes"),
                )
            })
            .collect();
        let mut object_slots = HashMap::new();
        let reference = row_test_reference();
        let identity = PackedObjectIdentity::of(&declaration("population"), &reference)
            .expect("fixture identity matches the actual admitted reference");
        object_slots.insert(
            identity.clone(),
            PackedObjectSlot {
                population: 0,
                object: 0,
                ordinal: 0,
            },
        );
        let field_lookup =
            HashMap::from([(PackedFieldIdentity(identity, declaration("field")), 0)]);
        let schema = PackedSchema {
            populations: vec![PackedPopulation {
                key: declaration("population"),
                objects: vec![object],
            }],
            population_references: BTreeMap::new(),
            object_slots,
            object_descriptors: vec![PackedObjectDescriptor {
                population: 0,
                object: 0,
                bit_offset: 0,
            }],
            field_descriptors: vec![PackedFieldDescriptor {
                population: 0,
                object: 0,
                variant: 0,
                field: 0,
                object_bit_offset: 0,
                bit_offset: 1,
                bit_len: 64,
            }],
            field_lookup,
            composites,
            composite_node_bytes,
            enum_family_bytes,
            reference_universes: Vec::new(),
            composite_record_bases,
            row,
            payload_issuer,
            graph_component: None,
            bit_len: 65,
            has_reference_fields: false,
            model_owner: Arc::new(()),
        };
        PackedLayout {
            schema: SharedArc::new(schema),
            probe: None,
        }
    }

    fn layout_with_references(
        value_type: ValueType,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> PackedLayout {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            std::sync::Arc::new(vec![StateField {
                key: declaration("field"),
                name: "value".to_owned(),
                value_type: admitted(value_type),
                optional: false,
            }]),
        )]);
        roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                references,
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("bounded scalar types have a packed layout")
    }

    fn two_field_layout(first_type: ValueType, first_optional: bool) -> PackedLayout {
        two_field_layout_with_references(first_type, first_optional, &BTreeMap::new())
    }

    fn two_field_layout_with_references(
        first_type: ValueType,
        first_optional: bool,
        references: &BTreeMap<EffectiveId, Vec<ObjectReference>>,
    ) -> PackedLayout {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            Arc::new(vec![
                StateField {
                    key: declaration("first"),
                    name: "first".to_owned(),
                    value_type: admitted(first_type),
                    optional: first_optional,
                },
                StateField {
                    key: declaration("second"),
                    name: "second".to_owned(),
                    value_type: admitted(ValueType::Boolean),
                    optional: false,
                },
            ]),
        )]);
        roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                references,
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("finite fields have a packed layout")
    }

    fn two_field_state(first: Option<Value>, second: bool) -> ModelState {
        let mut fields = BTreeMap::new();
        if let Some(first) = first {
            fields.insert(declaration("first"), admitted(first));
        }
        fields.insert(declaration("second"), admitted(Value::Boolean(second)));
        ModelState {
            populations: BTreeMap::from([(
                declaration("population"),
                Arc::new(BTreeMap::from([(
                    Arc::<str>::from("member"),
                    Arc::new(StateObject {
                        type_identity: declaration("object-type"),
                        fields,
                    }),
                )])),
            )]),
            extents: Vec::new(),
        }
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn bounded_integer_layout_round_trips_and_is_injective() {
        let layout = layout(integer_type(-100, 100));
        assert!(layout.estimated_descriptor_bytes() >= std::mem::size_of::<PackedSchema>());
        assert_eq!(layout.packed_row_bytes(), 8, "rows pad to one u64 word");
        let states: Vec<_> = (-100..=100).map(state).collect();
        let packed: Vec<_> = states
            .iter()
            .map(|state| pack(&layout, state).expect("inside declared range"))
            .collect();
        for (expected, packed_state) in states.iter().zip(&packed) {
            let unpacked = unpack(&layout, packed_state).expect("unpack");
            assert_eq!(pack(&layout, &unpacked), Some(packed_state.clone()));
            let Value::Integer(unpacked_value) = &*unpacked.populations[&declaration("population")]
                ["member"]
                .fields[&declaration("field")]
            else {
                panic!("unpacked value keeps its integer type");
            };
            let Value::Integer(expected_value) = &*expected.populations[&declaration("population")]
                ["member"]
                .fields[&declaration("field")]
            else {
                panic!("expected value has integer type");
            };
            assert_eq!(unpacked_value, expected_value);
        }
        for left in 0..packed.len() {
            for right in 0..packed.len() {
                assert_eq!(packed[left] == packed[right], left == right);
            }
        }
        assert!(pack(&layout, &state(101)).is_none());

        let bounded = self::layout(integer_type(0, 2));
        roomy(|bounds, storage| {
            let mut writer = BitWriter::with_capacity(bounded.schema.bit_len)
                .expect("malformed rank row has the right word capacity");
            writer.write_bit(true);
            writer.write(3, 2);
            writer.write_zeroes(bounded.schema.bit_len - writer.bit_len);
            let malformed = PackedModelState {
                data: PackedStateData::Fixed(writer.bytes),
                schema: SharedArc::clone(&bounded.schema),
            };
            assert!(bounded
                .unpack(&malformed, bounds, storage)
                .expect("malformed rank declines packed restoration")
                .is_none());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_reads_fixed_integer_and_schema_bound_object_presence() {
        let layout = layout(integer_type(-3, -1));
        let object_id = layout.schema().object_id(0);
        let object = RowLayout::object(&layout, object_id).expect("layout issues object handle");
        let row_bytes = [0b0000_0101, 0, 0, 0, 0, 0, 0, 0];
        let row = RowLayout::validate(&layout, &row_bytes).expect("fixed row validates");
        assert!(RowLayout::contains(&layout, row, &object).expect("presence read"));

        let field = RowLayout::field(&layout, layout.schema().field_id(0))
            .expect("layout issues field handle");
        assert!(matches!(
            RowLayout::read(&layout, row, &field),
            Ok(fsl_eval_kernel::row_view::ValueRef::BoundedInteger {
                lower,
                offset: 2
            }) if lower == &Integer::from(-3_i64)
        ));

        let absent_bytes = [0; 8];
        let absent = RowLayout::validate(&layout, &absent_bytes).expect("absent row validates");
        assert!(!RowLayout::contains(&layout, absent, &object).expect("absence read"));

        let noncanonical_vacancy = [0b0000_0010, 0, 0, 0, 0, 0, 0, 0];
        let vacant = RowRef::try_from_bytes(&noncanonical_vacancy, layout.row_schema())
            .expect("row schema remains structurally valid");
        assert_eq!(
            RowLayout::contains(&layout, vacant, &object)
                .expect_err("vacant object must not retain payload bits")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding
        );

        let wrong_rank = [0b0000_0111, 0, 0, 0, 0, 0, 0, 0];
        let malformed = RowRef::try_from_bytes(&wrong_rank, layout.row_schema()).unwrap();
        assert_eq!(
            RowLayout::read(&layout, malformed, &field)
                .expect_err("rank above checked interval is rejected")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding
        );

        let sibling = self::layout(integer_type(-3, -1));
        assert_eq!(
            RowLayout::object(&sibling, object_id)
                .expect_err("foreign object handle is rejected")
                .code,
            RowLayoutErrorCode::WrongSchema
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn raw_rows_reject_absent_field_payload_and_short_variant_tail() {
        let option = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).unwrap()
        });
        let layout = two_field_layout(option, false);
        let sibling = layout.field(layout.schema().field_id(1)).unwrap();
        let mut bytes = [0; 8];
        let descriptor = layout.schema.field_descriptors[0];
        set_row_bit(&mut bytes, descriptor.object_bit_offset, true).unwrap();
        set_row_bits(&mut bytes, descriptor.bit_offset, 2, 3).unwrap();
        let raw = RowRef::try_from_bytes(&bytes, layout.schema()).unwrap();
        assert!(layout.read(raw, &sibling).is_err());
        assert!(layout.validate(&bytes).is_err());
        assert!(ModelRowArena::new().intern(raw).is_err());

        let optional_layout = two_field_layout(integer_type(0, 7), true);
        let parent = pack(&optional_layout, &two_field_state(None, true))
            .expect("optional sibling row packs");
        let mut absent_payload = parent
            .with_row_bytes(<[u8]>::to_vec)
            .expect("parent row remains retained");
        let absent = optional_layout.schema.field_descriptors[0];
        set_row_bit(&mut absent_payload, absent.bit_offset + 1, true)
            .expect("reserved payload bit fits");
        let malformed = RowRef::try_from_bytes(&absent_payload, optional_layout.row_schema())
            .expect("raw shape retains valid length");
        assert!(RowLayout::validate(&optional_layout, &absent_payload).is_err());
        assert!(fsl_eval_kernel::model_rows::ModelRowArena::new()
            .intern(malformed)
            .is_err());
        let present_sibling =
            RowLayout::field(&optional_layout, optional_layout.row_schema().field_id(1))
                .expect("present sibling handle");
        assert_eq!(
            RowLayout::read(&optional_layout, malformed, &present_sibling)
                .expect_err("reading any field validates the full active variant")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding,
        );

        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("short-type"), declaration("long-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([
            (
                declaration("short-type"),
                Arc::new(vec![StateField {
                    key: declaration("short-field"),
                    name: "short-field".to_owned(),
                    value_type: admitted(ValueType::Boolean),
                    optional: false,
                }]),
            ),
            (
                declaration("long-type"),
                Arc::new(vec![
                    StateField {
                        key: declaration("long-first"),
                        name: "long-first".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                    StateField {
                        key: declaration("long-second"),
                        name: "long-second".to_owned(),
                        value_type: admitted(ValueType::Boolean),
                        optional: false,
                    },
                ]),
            ),
        ]);
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("two-variant layout is admitted")
        })
        .expect("two-variant layout is retained");
        let mut row_bytes = vec![0; layout.row_schema().byte_len()];
        set_row_bit(&mut row_bytes, 0, true).unwrap();
        set_row_bits(&mut row_bytes, 1, 1, 0).unwrap();
        set_row_bit(&mut row_bytes, 2, true).unwrap();
        set_row_bit(&mut row_bytes, 3, true).unwrap();
        let malformed = RowRef::try_from_bytes(&row_bytes, layout.row_schema())
            .expect("raw shape is long enough");
        let short_field = RowLayout::field(&layout, layout.row_schema().field_id(0))
            .expect("short variant field handle");
        assert_eq!(
            RowLayout::read(&layout, malformed, &short_field)
                .expect_err("unused tail of short active variant is zero")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding,
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_reads_and_visits_fixed_option_collection_and_map_children() {
        use fsl_eval_kernel::row_view::{ValueRef, ValueSelector};

        let option_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("option type")
        });
        let option_layout = layout(option_type);
        let option_descriptor = option_layout.schema.field_descriptors[0];
        let mut option_bytes = [0_u8; 8];
        set_row_bit(&mut option_bytes, option_descriptor.object_bit_offset, true).unwrap();
        set_row_bits(&mut option_bytes, option_descriptor.bit_offset, 2, 2).unwrap();
        set_row_bit(&mut option_bytes, option_descriptor.bit_offset + 2, true).unwrap();
        let option_row = RowLayout::validate(&option_layout, &option_bytes).unwrap();
        let option_field =
            RowLayout::field(&option_layout, option_layout.schema().field_id(0)).unwrap();
        assert_eq!(
            RowLayout::read(&option_layout, option_row, &option_field),
            Ok(ValueRef::FixedOptional { has_value: true })
        );
        let mut option_children = Vec::new();
        RowLayout::visit_children(&option_layout, option_row, &option_field, &[], |child| {
            option_children.push((child.selector, child.value));
            Ok(())
        })
        .unwrap();
        assert_eq!(
            option_children,
            vec![(ValueSelector::Payload, ValueRef::Bool(true))]
        );

        let sequence_type = CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Boolean,
            Some(filament_exact::CardinalityBound::new(0, 2).unwrap()),
        );
        let sequence_layout = layout(ValueType::Collection(admitted(sequence_type)));
        let sequence_descriptor = sequence_layout.schema.field_descriptors[0];
        let mut sequence_bytes = [0_u8; 8];
        set_row_bit(
            &mut sequence_bytes,
            sequence_descriptor.object_bit_offset,
            true,
        )
        .unwrap();
        let PackedValueType::Collection { length_bits, .. } =
            &sequence_layout.schema.populations[0].objects[0].variants[0].fields[0].value
        else {
            panic!("sequence uses fixed collection descriptor");
        };
        set_row_bits(
            &mut sequence_bytes,
            sequence_descriptor.bit_offset,
            *length_bits,
            2,
        )
        .unwrap();
        let sequence_values = sequence_descriptor.bit_offset + usize::from(*length_bits);
        set_row_bit(&mut sequence_bytes, sequence_values + 1, true).unwrap();
        let sequence_row = RowLayout::validate(&sequence_layout, &sequence_bytes).unwrap();
        let sequence_field =
            RowLayout::field(&sequence_layout, sequence_layout.schema().field_id(0)).unwrap();
        assert_eq!(
            RowLayout::read(&sequence_layout, sequence_row, &sequence_field),
            Ok(ValueRef::FixedCollection {
                kind: CollectionKind::Sequence,
                length: 2,
            })
        );
        let mut sequence_children = Vec::new();
        RowLayout::visit_children(
            &sequence_layout,
            sequence_row,
            &sequence_field,
            &[],
            |child| {
                sequence_children.push((child.selector, child.value));
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(
            sequence_children,
            vec![
                (ValueSelector::Element(0), ValueRef::Bool(false)),
                (ValueSelector::Element(1), ValueRef::Bool(true)),
            ]
        );
        let mut malformed_sequence = sequence_bytes;
        set_row_bits(
            &mut malformed_sequence,
            sequence_descriptor.bit_offset,
            *length_bits,
            3,
        )
        .unwrap();
        let malformed_sequence =
            RowRef::try_from_bytes(&malformed_sequence, sequence_layout.row_schema()).unwrap();
        let mut callbacks = 0;
        assert!(RowLayout::visit_children(
            &sequence_layout,
            malformed_sequence,
            &sequence_field,
            &[],
            |_| {
                callbacks += 1;
                Ok(())
            },
        )
        .is_err());
        assert_eq!(callbacks, 0, "bad cardinality refuses before callbacks");

        let bag_type = CollectionType::new(
            CollectionKind::Bag,
            ValueType::Boolean,
            Some(filament_exact::CardinalityBound::new(0, 3).unwrap()),
        );
        let bag_layout = layout(ValueType::Collection(admitted(bag_type)));
        let bag_descriptor = bag_layout.schema.field_descriptors[0];
        let PackedValueType::Collection { length_bits, .. } =
            &bag_layout.schema.populations[0].objects[0].variants[0].fields[0].value
        else {
            panic!("bag uses fixed collection descriptor");
        };
        let mut bag_bytes = [0_u8; 8];
        set_row_bit(&mut bag_bytes, bag_descriptor.object_bit_offset, true).unwrap();
        set_row_bits(&mut bag_bytes, bag_descriptor.bit_offset, *length_bits, 3).unwrap();
        let bag_values = bag_descriptor.bit_offset + usize::from(*length_bits);
        set_row_bit(&mut bag_bytes, bag_values + 2, true).unwrap();
        let bag_row = RowLayout::validate(&bag_layout, &bag_bytes).unwrap();
        let bag_field = RowLayout::field(&bag_layout, bag_layout.schema().field_id(0)).unwrap();
        let mut bag_children = Vec::new();
        RowLayout::visit_children(&bag_layout, bag_row, &bag_field, &[], |child| {
            bag_children.push((child.selector, child.value, child.multiplicity));
            Ok(())
        })
        .unwrap();
        assert_eq!(
            bag_children,
            vec![
                (
                    ValueSelector::Element(0),
                    ValueRef::Bool(false),
                    std::num::NonZeroU64::new(2),
                ),
                (
                    ValueSelector::Element(2),
                    ValueRef::Bool(true),
                    std::num::NonZeroU64::new(1),
                ),
            ]
        );

        let map_type = MapType::new(
            ValueType::Boolean,
            ValueType::Boolean,
            Some(filament_exact::CardinalityBound::new(0, 2).unwrap()),
        )
        .unwrap();
        let map_layout = layout(ValueType::Map(admitted(map_type)));
        let map_descriptor = map_layout.schema.field_descriptors[0];
        let mut map_bytes = [0_u8; 8];
        set_row_bit(&mut map_bytes, map_descriptor.object_bit_offset, true).unwrap();
        let PackedValueType::Map { length_bits, .. } =
            &map_layout.schema.populations[0].objects[0].variants[0].fields[0].value
        else {
            panic!("map uses fixed map descriptor");
        };
        set_row_bits(&mut map_bytes, map_descriptor.bit_offset, *length_bits, 2).unwrap();
        let map_values = map_descriptor.bit_offset + usize::from(*length_bits);
        set_row_bit(&mut map_bytes, map_values + 1, true).unwrap();
        set_row_bit(&mut map_bytes, map_values + 2, true).unwrap();
        let map_row = RowLayout::validate(&map_layout, &map_bytes).unwrap();
        let map_field = RowLayout::field(&map_layout, map_layout.schema().field_id(0)).unwrap();
        assert_eq!(
            RowLayout::read(&map_layout, map_row, &map_field),
            Ok(ValueRef::FixedMap { length: 2 })
        );
        let mut map_children = Vec::new();
        RowLayout::visit_children(&map_layout, map_row, &map_field, &[], |child| {
            map_children.push((child.selector, child.value));
            Ok(())
        })
        .unwrap();
        assert_eq!(
            map_children,
            vec![
                (ValueSelector::Key(0), ValueRef::Bool(false)),
                (ValueSelector::Mapped(0), ValueRef::Bool(true)),
                (ValueSelector::Key(1), ValueRef::Bool(true)),
                (ValueSelector::Mapped(1), ValueRef::Bool(false)),
            ]
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_reads_fixed_enum_owner_and_ordinal() {
        let red = crate::test_ids::variant_id("row-red");
        let blue = crate::test_ids::variant_id("row-blue");
        let enum_type = roomy(|bounds, storage| {
            ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![red.clone(), blue.clone()],
                    bounds,
                    storage,
                )
                .expect("checked enum shape"),
            )
        });
        let layout = layout(enum_type);
        let row_bytes = [0b0000_0011, 0, 0, 0, 0, 0, 0, 0];
        let row = RowLayout::validate(&layout, &row_bytes).expect("enum row validates");
        let field = RowLayout::field(&layout, layout.schema().field_id(0))
            .expect("layout issues field handle");
        let family = layout
            .enum_family_bytes(red.owner())
            .expect("enum owner identity is prepared");
        assert_eq!(
            RowLayout::read(&layout, row, &field).expect("enum field reads"),
            fsl_eval_kernel::row_view::ValueRef::Enumeration { family, ordinal: 1 }
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_reports_presence_for_zero_field_object() {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = BTreeMap::from([(
            declaration("object-type"),
            Arc::new(Vec::<StateField>::new()),
        )]);
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &fields,
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("empty fixed object layout checks")
        })
        .expect("zero-field objects keep an owner-issued layout");
        let object_id = layout.schema().object_id(0);
        let object = RowLayout::object(&layout, object_id).expect("object handle resolves");
        let present_bytes = [1, 0, 0, 0, 0, 0, 0, 0];
        let present = RowLayout::validate(&layout, &present_bytes).expect("present row validates");
        assert!(RowLayout::contains(&layout, present, &object).expect("present object reads"));
        let active = RowLayout::variant(&layout, present, &object)
            .expect("present object's active variant reads")
            .expect("present object has an active variant");
        assert_eq!(active.object(), object_id);
        assert_eq!(active.schema_id(), layout.schema().id());
        assert_eq!(
            active.declaration(),
            &layout.schema.populations[0].objects[0].variants[0].identity
        );
        assert_eq!(active.ordinal(), 0, "zero-field variants remain observable");
        let absent_bytes = [0; 8];
        let absent = RowLayout::validate(&layout, &absent_bytes).expect("absent row validates");
        assert!(!RowLayout::contains(&layout, absent, &object).expect("absent object reads"));
        assert_eq!(
            RowLayout::variant(&layout, absent, &object).expect("absent variant reads"),
            None
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn equivalent_layout_owners_compare_rows_by_exact_schema_and_bytes() {
        let left = layout(integer_type(0, 7));
        let right = layout(integer_type(0, 7));
        let left_row = pack(&left, &state(3)).expect("left layout packs");
        let right_row = pack(&right, &state(3)).expect("right layout packs");
        assert_eq!(
            left_row, right_row,
            "equivalent layouts compare across owners"
        );

        let same_left = RowLayout::validate(&left, &[0b0000_0111, 0, 0, 0, 0, 0, 0, 0])
            .expect("fixed left row validates");
        let same_right = RowLayout::validate(&right, &[0b0000_0111, 0, 0, 0, 0, 0, 0, 0])
            .expect("fixed right row validates");
        assert!(left
            .equivalent_rows(same_left, &right, same_right)
            .expect("fixed rows project by exact schema and bytes"));
        let different_right = RowLayout::validate(&right, &[0b0000_0101, 0, 0, 0, 0, 0, 0, 0])
            .expect("different fixed right row validates");
        assert!(!left
            .equivalent_rows(same_left, &right, different_right)
            .expect("unequal fixed rows compare without restoration"));

        let unequal = layout(integer_type(10, 17));
        let unequal_row = pack(&unequal, &state(13)).expect("same rank packs");
        assert_ne!(
            left_row, unequal_row,
            "schema identity distinguishes equal bits"
        );
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn fixed_row_encoding_uses_fallible_buffers_not_logical_storage_charges() {
        let layout = layout(ValueType::Boolean);
        let (bounds, _) = crate::test_support::context();
        let storage = StorageBudget::new(filament_exact::StorageClass::Workspace, 0);
        // Fixed row bytes are grown through fallible buffers; they are not
        // logical retained-value charges against the caller's value budget.
        assert!(layout
            .pack(&state_with_value(Value::Boolean(true)), &bounds, &storage)
            .expect("fixed packing has no retained-value charge")
            .is_some());
        assert!(layout
            .pack_strict(&state_with_value(Value::Boolean(true)), &bounds, &storage)
            .expect("strict fixed packing uses the same fallible row buffer")
            .is_some());
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn snapshot_restore_preserves_origin_and_key_memo_custody() {
        let layout = SharedArc::new(layout(ValueType::Boolean));
        let anchor = fsl_semantics::model::observation::SelectedAnchor {
            kind: fsl_semantics::model::observation::AnchorKind::Initialization,
            name: "packed-snapshot".to_owned(),
        };
        let mut original = ModelSimState::anchored_admitted(
            state_with_value(Value::Boolean(false)),
            anchor,
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        );
        original
            .write_field(
                &declaration("population"),
                "member",
                &declaration("field"),
                Some(admitted(Value::Boolean(true))),
            )
            .expect("native write records origin shadowing");
        let (original_indices, Some(original_writes)) = original
            .origin_custody()
            .expect("admitted origin indices stay attached")
        else {
            panic!("native write mask is recorded");
        };

        let (bounds, storage) = crate::test_support::context();
        let snapshot =
            PackedModelSnapshot::pack(SharedArc::clone(&layout), &original, &bounds, &storage)
                .expect("snapshot pack succeeds")
                .expect("state fits the checked layout");
        let restored = snapshot
            .unpack(&bounds, &storage)
            .expect("snapshot restore succeeds")
            .expect("packed state is valid");
        let (restored_indices, Some(restored_writes)) = restored
            .origin_custody()
            .expect("restored origin indices stay attached")
        else {
            panic!("restored write mask is retained");
        };
        assert!(original_indices.shares_storage_with(restored_indices));
        assert!(std::sync::Arc::ptr_eq(original_writes, restored_writes));
        assert!(original.shares_key_memo(&restored));
    }

    #[trace("FR-101-AC-21")]
    #[test]
    fn canonical_fallback_restore_preserves_origin_and_key_memo_custody() {
        let anchor = fsl_semantics::model::observation::SelectedAnchor {
            kind: fsl_semantics::model::observation::AnchorKind::Initialization,
            name: "canonical-snapshot".to_owned(),
        };
        let mut original = ModelSimState::anchored_admitted(
            state_with_value(Value::Boolean(false)),
            anchor,
            fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        );
        original
            .write_field(
                &declaration("population"),
                "member",
                &declaration("field"),
                Some(admitted(Value::Boolean(true))),
            )
            .expect("native write records origin shadowing");
        let (indices, Some(writes)) = original.origin_custody().expect("origin indices") else {
            panic!("write mask");
        };
        let snapshot = CanonicalModelSnapshot::new(
            vec![1, 2, 3],
            original.provenance().clone(),
            original.packed_metadata(),
        );
        let decoded = ModelSimState::new(
            original.state().clone(),
            ModelStateProvenance::RestoredFromKey { effect: None },
        );
        let restored = snapshot.restore(decoded);
        let (restored_indices, Some(restored_writes)) =
            restored.origin_custody().expect("restored origin indices")
        else {
            panic!("restored write mask");
        };
        assert!(indices.shares_storage_with(restored_indices));
        assert!(std::sync::Arc::ptr_eq(writes, restored_writes));
        assert!(original.shares_key_memo(&restored));
        assert_eq!(restored.provenance(), original.provenance());
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn packed_rows_compare_across_equivalent_owners_but_not_unequal_layouts() {
        let first_layout = layout(ValueType::Boolean);
        let equivalent_layout = layout(ValueType::Boolean);
        let first =
            pack(&first_layout, &state_with_value(Value::Boolean(true))).expect("boolean packs");
        let equivalent = pack(&equivalent_layout, &state_with_value(Value::Boolean(true)))
            .expect("same checked state packs under another owner");
        assert_eq!(
            first, equivalent,
            "layout identity is structural across owners"
        );

        let integer_layout = layout(integer_type(0, 1));
        let same_bits = pack(&integer_layout, &state(1)).expect("integer packs");
        assert_ne!(
            first, same_bits,
            "equal bits under unequal schemas are not equal states"
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_codec_round_trips_typed_scalar_and_rejects_trailing_bytes() {
        use fsl_eval_kernel::row_view::ValueRef;

        let layout = layout(ValueType::Boolean);
        roomy(|bounds, _storage| {
            let encoded = layout
                .payload_for_value(&Value::Boolean(true), 3, bounds)
                .expect("checked Boolean payload encodes");
            assert!(matches!(
                layout
                    .payload_value(ClockLoans::default(), &encoded, &ValueType::Boolean)
                    .expect("Boolean payload decodes"),
                ValueRef::Bool(true)
            ));

            let mut malformed = encoded;
            malformed.push(0);
            assert_eq!(
                layout.payload_value(ClockLoans::default(), &malformed, &ValueType::Boolean),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::InvalidSchema
                ))
            );
        });
    }

    fn decimal_type(max_scale: u32, bounds: &Bounds) -> ValueType {
        ValueType::Decimal(
            filament_exact::DecimalType::from_bounds(
                Integer::from(0_i64),
                Integer::from(1000_i64),
                0,
                u64::from(max_scale),
                filament_exact::RoundingMode::Exact,
                bounds,
            )
            .expect("Decimal type construction completes")
            .expect("Decimal type is valid"),
        )
    }

    fn decimal_value(coefficient: i64, scale: u32, bounds: &Bounds) -> Value {
        Value::Decimal(
            filament_exact::Decimal::from_coefficient(Integer::from(coefficient), scale, bounds)
                .expect("the exact Decimal representation is admitted"),
        )
    }

    fn decimal_value_key(value: &Value) -> Vec<u8> {
        use super::super::encode::{bounded, Typing};
        super::super::key_purpose_tests::with_context(|ctx| {
            bounded::value_bytes(value, Typing::none(), super::super::identity_limits(), ctx)
                .expect("the ordinary value key encodes")
        })
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-120-AC-16")]
    fn decimal_rows_retain_ordinary_scale_and_use_it_for_exact_identity() {
        super::super::origin_custody_tests::fixture(|mut system, _| {
            let mut limits = crate::test_support::value_limits();
            limits.scale_expansion = u64::from(u32::MAX);
            let bounds = &Bounds::new(limits, filament_exact::Cancel::new());
            let (_, storage) = crate::test_support::context();
            let population = system.populations[0].key.clone();
            let object_type = system.populations[0].member_types[0].clone();
            let fields = system
                .fields
                .get_mut(&object_type)
                .expect("the fixture type has fields");
            let mut decimal_field = fields
                .iter()
                .find(|field| field.name == "versionNumber")
                .expect("the fixture supplies the version field")
                .clone();
            let declared_type = decimal_type(u32::MAX, bounds);
            decimal_field.value_type = StorageBox::admitted(
                declared_type
                    .checked_copy(bounds, &storage)
                    .expect("admitted Decimal type copies"),
                bounds,
                &storage,
            )
            .expect("Decimal field type is retained");
            let field_key = decimal_field.key.clone();
            *fields = Arc::new(vec![decimal_field]);

            let reference = system
                .reference_model()
                .object_reference(&object_type, "c1", bounds, &storage)
                .expect("the fixture's checked reference resolves");
            let layout = <PackedLayout as RowLayout>::try_new(&system, bounds)
                .expect("the generic layout prepares the declared Decimal field");
            let field = layout
                .field_id(&population, &reference, &field_key)
                .and_then(|id| RowLayout::field(&layout, id))
                .expect("the Decimal field resolves");
            let state_for = |value| {
                assert!(declared_type
                    .admits(&value, bounds)
                    .expect("Decimal membership completes"));
                ModelSimState::new(
                    ModelState {
                        populations: BTreeMap::from([(
                            population.clone(),
                            Arc::new(BTreeMap::from([(
                                Arc::<str>::from("c1"),
                                Arc::new(StateObject {
                                    type_identity: object_type.clone(),
                                    fields: BTreeMap::from([(
                                        field_key.clone(),
                                        StorageBox::admitted(value, bounds, &storage)
                                            .expect("the admitted Decimal value is retained"),
                                    )]),
                                }),
                            )])),
                        )]),
                        extents: Vec::new(),
                    },
                    ModelStateProvenance::RestoredFromKey { effect: None },
                )
            };
            let encode = |state: &ModelSimState| {
                let mut row = RowBuffer::new();
                layout
                    .encode(state, &mut row, bounds)
                    .expect("encode Decimal row");
                row
            };
            let one = state_for(decimal_value(10, 1, bounds));
            let two = state_for(decimal_value(100, 2, bounds));
            super::super::key_purpose_tests::with_context(|ctx| {
                let key = |state: &ModelSimState| {
                    system
                        .state_key(state, system.identity_limits(), ctx)
                        .expect("the ordinary state key encodes")
                        .1
                };
                assert_ne!(key(&one), key(&two));
            });

            let schema = layout.row_schema();
            let mut arena = ModelRowArena::new();
            let first = arena.intern(encode(&one).try_row(schema).unwrap()).unwrap();
            let second = arena.intern(encode(&two).try_row(schema).unwrap()).unwrap();
            assert_ne!(
                first, second,
                "differently scaled values retain distinct rows"
            );
            let left = arena.row(first).unwrap();
            let right = arena.row(second).unwrap();
            assert!(!layout.equivalent_rows(left, &layout, right).unwrap());
            assert_eq!(
                layout.read(left, &field).unwrap(),
                ValueRef::Decimal {
                    coefficient: b"10",
                    scale: 1
                }
            );
            assert_eq!(
                layout.read(right, &field).unwrap(),
                ValueRef::Decimal {
                    coefficient: b"100",
                    scale: 2
                }
            );

            let mut updated = RowBuffer::new();
            layout
                .apply_updates(
                    left,
                    &[RowUpdate::Field {
                        population: &population,
                        object: &reference,
                        field: &field_key,
                        value: &FieldValue::Present(decimal_value(100, 2, bounds)),
                    }],
                    &mut updated,
                    bounds,
                )
                .expect("updating the scale encodes the same representation as a fresh row");
            assert_eq!(
                arena.intern(updated.try_row(schema).unwrap()).unwrap(),
                second
            );

            let high_scale = encode(&state_for(decimal_value(1, u32::MAX, bounds)));
            assert_eq!(
                layout
                    .read(high_scale.try_row(schema).unwrap(), &field)
                    .unwrap(),
                ValueRef::Decimal {
                    coefficient: b"1",
                    scale: u32::MAX
                },
            );
        });
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-120-AC-17")]
    fn decimal_rows_normalize_only_collection_keys_and_unordered_descendants() {
        roomy(|bounds, storage| {
            let layout = layout(ValueType::Boolean);
            let make_type = || decimal_type(2, bounds);
            let decimal = |scale| decimal_value(if scale == 1 { 10 } else { 100 }, scale, bounds);
            let packed = |value: &Value| layout.payload_for_value(value, 0, bounds).unwrap();
            for (kind, equivalent) in [
                (CollectionKind::Sequence, false),
                (CollectionKind::OrderedSet, false),
                (CollectionKind::Set, true),
                (CollectionKind::Bag, true),
            ] {
                let element = ValueType::option(make_type(), bounds, storage).unwrap();
                let collection_type = CollectionType::new(kind, element, None);
                let collection = |scale| {
                    completed(form_collection(
                        &collection_type,
                        vec![option_value(&make_type(), Some(decimal(scale)))],
                        bounds,
                        storage,
                    ))
                    .expect("the nested Decimal collection is admitted")
                };
                let first = collection(1);
                let second = collection(2);
                assert_eq!(
                    decimal_value_key(&first) == decimal_value_key(&second),
                    equivalent
                );
                assert_eq!(packed(&first) == packed(&second), equivalent);
            }

            let map = |key_scale, value_scale| {
                from_admitted_map(
                    MapType::new(make_type(), make_type(), None).unwrap(),
                    vec![(decimal(key_scale), decimal(value_scale))],
                    bounds,
                    storage,
                )
                .expect("the Decimal map is admitted")
            };
            let first = map(1, 1);
            let key_scale_changed = map(2, 1);
            let value_scale_changed = map(1, 2);
            assert_eq!(
                decimal_value_key(&first),
                decimal_value_key(&key_scale_changed)
            );
            assert_ne!(
                decimal_value_key(&first),
                decimal_value_key(&value_scale_changed)
            );
            assert_eq!(packed(&first), packed(&key_scale_changed));
            assert_ne!(packed(&first), packed(&value_scale_changed));
        });
    }

    fn checked_parent_reference<'a>(
        system: &'a ModelSystem<'_>,
    ) -> (super::super::Cell, &'a ModelSimState, &'a ObjectReference) {
        let parent = super::super::origin_custody_tests::cell(system, "parent");
        let state = &system.initial_base[0];
        let Some(Value::Reference(reference)) = state.cell(&parent) else {
            panic!("the initial parent is an admitted reference");
        };
        (parent, state, reference)
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_reads_the_complete_reference_identity() {
        super::super::origin_custody_tests::fixture(|system, _| {
            roomy(|bounds, storage| {
                let (parent, state, reference) = checked_parent_reference(&system);
                let object = &state.state().populations[&parent.population][parent.key.as_str()];
                let receiver = system
                    .reference_model()
                    .object_reference(&object.type_identity, &parent.key, bounds, storage)
                    .expect("the referencing object is admitted");
                let layout = <PackedLayout as RowLayout>::try_new(&system, bounds)
                    .expect("the semantic row layout prepares");
                let mut buffer = RowBuffer::new();
                layout
                    .encode(state, &mut buffer, bounds)
                    .expect("reference row encodes");
                let row = buffer
                    .try_row(layout.row_schema())
                    .expect("borrow reference row");
                let field = layout
                    .field_id(&parent.population, &receiver, &parent.field)
                    .and_then(|id| RowLayout::field(&layout, id))
                    .expect("the admitted parent field resolves");
                let ValueRef::Reference(identity) =
                    RowLayout::read(&layout, row, &field).expect("reference reads")
                else {
                    panic!("reference reads retain the canonical identity");
                };
                let expected = PackedLayout::reference_identity_bytes(reference, bounds)
                    .expect("reference identity encodes");
                assert_eq!(identity.identity_bytes(), expected);
                assert_eq!(identity.schema_id(), row.schema_id());
                assert_eq!(identity.object(), reference.object().as_str());
                assert_eq!(identity.object_type(), reference.object_type());
            });
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_layout_lends_a_typed_reference_from_an_optional_child() {
        use fsl_eval_kernel::row_view::ValueSelector;

        let reference = object_reference_named("object-type", "another member");
        let target = reference.object_type().clone();
        let reference_type = ValueType::Reference(target.clone());
        let option_type = roomy(|bounds, storage| {
            ValueType::option(
                reference_type
                    .checked_copy(bounds, storage)
                    .expect("the admitted reference type copies within the test bounds"),
                bounds,
                storage,
            )
            .expect("the optional reference type is admitted")
        });
        let layout = layout_with_references(
            option_type,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        roomy(|bounds, _storage| {
            let state = ModelSimState::new(
                state_with_value(option_value(
                    &reference_type,
                    Some(Value::Reference(reference.clone())),
                )),
                ModelStateProvenance::RestoredFromKey { effect: None },
            );
            let mut buffer = RowBuffer::new();
            layout
                .encode(&state, &mut buffer, bounds)
                .expect("optional reference encodes");
            let row = buffer
                .try_row(layout.row_schema())
                .expect("borrow reference row");
            let field = RowLayout::field(&layout, layout.schema().field_id(0))
                .expect("the prepared field resolves");
            let mut selected = None;
            RowLayout::visit_children(&layout, row, &field, &[], |child| {
                assert_eq!(child.selector, ValueSelector::Payload);
                let ValueRef::Reference(view) = child.value else {
                    panic!("the payload is a checked reference")
                };
                selected = Some(view);
                Ok(())
            })
            .expect("the optional child is lent");
            let view = selected.expect("the present option has a child");
            assert_eq!(view.schema_id(), row.schema_id());
            assert_eq!(view.object(), reference.object().as_str());
            assert_eq!(view.object_type(), reference.object_type());
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_scalar_and_reference_share_the_checked_row() {
        super::super::origin_custody_tests::fixture(|system, _| {
            super::super::key_purpose_tests::with_context(|ctx| {
                let (parent, state, reference) = checked_parent_reference(&system);
                let version = super::super::origin_custody_tests::cell(&system, "versionNumber");
                let object = &state.state().populations[&parent.population][parent.key.as_str()];
                let receiver = system
                    .reference_model()
                    .object_reference(
                        &object.type_identity,
                        &parent.key,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .expect("the referencing object is admitted");
                let layout = system
                    .native_packed_layout(ctx)
                    .expect("packed layout preparation completes")
                    .expect("the admitted fields have a packed layout");
                let mut buffer = RowBuffer::new();
                layout
                    .encode(state, &mut buffer, ctx.bounds())
                    .expect("the mixed row encodes");
                let row = buffer
                    .try_row(layout.row_schema())
                    .expect("borrow the mixed row");
                let field = |cell: &super::super::Cell| {
                    layout
                        .field_id(&cell.population, &receiver, &cell.field)
                        .and_then(|id| RowLayout::field(&*layout, id))
                        .expect("the checked field resolves")
                };
                let ValueRef::BoundedInteger { lower, offset } =
                    RowLayout::read(&*layout, row, &field(&version)).expect("the scalar reads")
                else {
                    panic!("the bounded version is stored inline");
                };
                assert_eq!(lower, &Integer::from(0_i64));
                assert_eq!(offset, 1);
                let ValueRef::Reference(identity) =
                    RowLayout::read(&*layout, row, &field(&parent)).expect("the reference reads")
                else {
                    panic!("the mixed row lends the reference identity");
                };
                let expected = PackedLayout::reference_identity_bytes(reference, ctx.bounds())
                    .expect("canonical reference identity encodes");
                assert_eq!(identity.identity_bytes(), expected);
                assert_eq!(identity.schema_id(), row.schema_id());
                assert_eq!(identity.object(), reference.object().as_str());
                assert_eq!(identity.object_type(), reference.object_type());
                let unset = layout
                    .field_id(&parent.population, reference, &parent.field)
                    .and_then(|id| RowLayout::field(&*layout, id))
                    .expect("the referenced object's parent field resolves");
                assert_eq!(RowLayout::read(&*layout, row, &unset), Ok(ValueRef::Absent));
            });
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_codec_preserves_option_none_and_some_distinction() {
        use fsl_eval_kernel::row_view::ValueRef;

        let layout = layout(ValueType::Boolean);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage)
                .expect("optional Boolean type is admitted")
        });
        roomy(|bounds, _storage| {
            let absent = layout
                .payload_for_value(&option_value(&ValueType::Boolean, None), 1, bounds)
                .expect("none payload encodes");
            let present = layout
                .payload_for_value(
                    &option_value(&ValueType::Boolean, Some(Value::Boolean(false))),
                    1,
                    bounds,
                )
                .expect("some payload encodes");
            assert_ne!(absent, present);
            assert!(matches!(
                layout
                    .payload_value(ClockLoans::default(), &absent, &option_type)
                    .expect("none decodes"),
                ValueRef::Optional { has_value: false }
            ));
            let ValueRef::Optional { has_value } = layout
                .payload_value(ClockLoans::default(), &present, &option_type)
                .expect("some decodes")
            else {
                panic!("present option has a typed optional view");
            };
            assert!(has_value);
            let mut children = Vec::new();
            layout
                .visit_payload_children(
                    ClockLoans::default(),
                    ValueRef::Optional { has_value },
                    &present,
                    &option_type,
                    &[],
                    &mut |child| {
                        children.push(child.value);
                        Ok(())
                    },
                )
                .expect("owner lends the optional child");
            assert!(matches!(children.as_slice(), [ValueRef::Bool(false)]));
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_codec_keeps_binary32_width_exact() {
        use fsl_eval_kernel::row_view::ValueRef;

        let layout = layout(ValueType::Boolean);
        roomy(|bounds, _storage| {
            let encoded = layout
                .payload_for_value(&Value::Float(IeeeValue::binary32(0x7fc0_0001)), 2, bounds)
                .expect("binary32 payload encodes");
            assert_eq!(encoded.len(), 10, "header, tag, width, and four bits bytes");
            assert!(matches!(
                layout
                    .payload_value(
                        ClockLoans::default(),
                        &encoded,
                        &ValueType::Float(FloatType::exact(IeeeWidth::Binary32)),
                    )
                    .expect("binary32 payload decodes"),
                ValueRef::Binary32Bits(0x7fc0_0001)
            ));
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_codec_round_trips_native_text_bytes_json_uuid_and_timestamp() {
        use fsl_eval_kernel::row_view::ValueRef;

        let layout = layout(ValueType::Boolean);
        let (bounds, storage) = crate::test_support::context();
        let values = [
            (
                Value::string("a string", &bounds, &storage).unwrap(),
                ValueType::String,
                8u8,
            ),
            (
                Value::bytes(&[0, 1, 255], &bounds, &storage).unwrap(),
                ValueType::Bytes,
                18,
            ),
            (
                Value::JsonObject(
                    filament_exact::JsonObject::from_json_text("{\"a\":1}", &bounds, &storage)
                        .expect("canonical JSON value"),
                ),
                ValueType::JsonObject,
                19,
            ),
            (
                Value::Uuid(
                    filament_exact::Uuid::from_canonical_text(
                        "123e4567-e89b-12d3-a456-426614174000",
                    )
                    .expect("canonical UUID"),
                ),
                ValueType::Uuid,
                9,
            ),
            (
                Value::Timestamp(
                    roomy(|bounds, _| {
                        filament_exact::Timestamp::from_canonical_text("-17", bounds)
                    })
                    .expect("canonical timestamp"),
                ),
                ValueType::Timestamp,
                10,
            ),
        ];
        roomy(|bounds, _storage| {
            for (value, expected, tag) in values {
                let encoded = layout
                    .payload_for_value(&value, 0, bounds)
                    .expect("native value payload encodes");
                assert_eq!(encoded.get(4), Some(&tag));
                let decoded = layout
                    .payload_value(ClockLoans::default(), &encoded, &expected)
                    .expect("native value payload decodes");
                match decoded {
                    ValueRef::String(text) => assert_eq!(text, "a string"),
                    ValueRef::Bytes(bytes) => assert_eq!(bytes, [0, 1, 255]),
                    ValueRef::JsonObject(json) => assert_eq!(json, b"{\"a\":1}"),
                    ValueRef::Uuid(uuid) => assert_eq!(
                        uuid,
                        &[
                            0x12, 0x3e, 0x45, 0x67, 0xe8, 0x9b, 0x12, 0xd3, 0xa4, 0x56, 0x42, 0x66,
                            0x14, 0x17, 0x40, 0x00
                        ]
                    ),
                    ValueRef::Timestamp(value) => assert_eq!(value, -17),
                    _ => panic!("the encoded Exact value retains its typed view"),
                }
            }

            super::super::origin_custody_tests::fixture(|system, _| {
                let (_, _, reference) = checked_parent_reference(&system);
                let reference_layout = <PackedLayout as RowLayout>::try_new(&system, bounds)
                    .expect("the admitted reference model prepares");
                let reference_bytes = reference_layout
                    .payload_for_value(&Value::Reference(reference.clone()), 0, bounds)
                    .expect("reference payload encodes its checked identity");
                let reference_type = ValueType::Reference(reference.object_type().clone());
                let ValueRef::Reference(reference_bytes_view) = reference_layout
                    .payload_value(ClockLoans::default(), &reference_bytes, &reference_type)
                    .expect("reference payload decodes")
                else {
                    panic!("reference retains its typed view");
                };
                assert_eq!(reference_bytes_view.object(), reference.object().as_str());
                assert_eq!(reference_bytes_view.object_type(), reference.object_type());
            });

            let clock = crate::test_clock_reference::clock_reference();
            let Value::ClockReference(clock_value) = &clock else {
                panic!("clock fixture is a clock reference");
            };
            let clock_bytes = layout
                .payload_for_typed_value(&clock, &ValueType::ClockReference, 0, bounds)
                .expect("clock reference payload encodes");
            assert!(matches!(
                layout
                    .payload_value(ClockLoans {root:&clock_bytes.bytes,clocks:&clock_bytes.clocks}, &clock_bytes.bytes, &ValueType::ClockReference)
                    .expect("clock reference payload decodes"),
                ValueRef::ClockReference { text, .. } if text == clock_value.text()
            ));
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn semantic_row_read_rejects_foreign_schema_bad_tag_and_bad_payload_index_before_visit() {
        use fsl_eval_kernel::row_view::RowBuffer;

        roomy(|bounds, _storage| {
            let layout = semantic_dynamic_layout(bounds);
            let sibling = semantic_dynamic_layout(bounds);
            let field = layout
                .field(layout.schema().field_id(0))
                .expect("prepared field descriptor");
            let mut absent = RowBuffer::new();
            absent
                .try_extend_from_slice(&[0; 16])
                .expect("fixed header reserve");
            let absent = absent
                .try_row(layout.schema())
                .expect("absent row validates");
            assert_eq!(
                layout.read(absent, &field),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::UnknownTarget,
                )),
                "a field read cannot project an absent object",
            );
            let mut valid = RowBuffer::new();
            let mut header = [0; 16];
            header[0] = 1; // object present; payload locator is row-local index zero
            valid
                .try_extend_from_slice(&header)
                .expect("fixed header reserve");
            valid
                .try_push_payload(&[0, 0, 0, 0, 1, 1])
                .expect("Boolean payload reserve");
            assert!(layout
                .read(valid.try_row(layout.schema()).unwrap(), &field)
                .is_err());
            layout.schema.payload_issuer.finish(&mut valid).unwrap();
            let valid_row = valid.try_row(layout.schema()).expect("valid test row");
            assert!(matches!(
                layout.read(valid_row, &field).expect("valid payload reads"),
                fsl_eval_kernel::row_view::ValueRef::Bool(true)
            ));
            let sibling_field = sibling
                .field(sibling.schema().field_id(0))
                .expect("sibling field descriptor");
            assert_eq!(
                sibling.read(valid_row, &sibling_field),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::WrongSchema
                ))
            );
            assert_eq!(
                layout.read(valid_row, &sibling_field),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::WrongSchema
                )),
                "a field handle cannot cross its layout owner",
            );
            assert_eq!(
                layout.field(sibling.schema().field_id(0)),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::WrongSchema
                )),
                "field metadata resolves only owner-issued handles",
            );
            let mut malformed_tag = RowBuffer::new();
            malformed_tag
                .try_extend_from_slice(&header)
                .expect("fixed header reserve");
            malformed_tag
                .try_push_payload(&[0, 0, 0, 0, 0xff])
                .expect("malformed payload reserve");
            let malformed_tag = malformed_tag
                .try_row(layout.schema())
                .expect("tag is a typed-layout concern");
            assert!(malformed_tag.payload_value(0).is_err());
            assert_eq!(
                ModelRowArena::new().intern(malformed_tag),
                Err(ModelRowError::InvalidSchema)
            );
            let mut visits = 0;
            assert!(layout
                .visit_children(malformed_tag, &field, &[], |_| {
                    visits += 1;
                    Ok(())
                })
                .is_err());
            assert_eq!(visits, 0, "malformed values stop before callbacks");

            let mut bad_index = RowBuffer::new();
            let mut header = [0; 16];
            header[0] = 3; // present plus the dynamic locator value one
            bad_index
                .try_extend_from_slice(&header)
                .expect("fixed header reserve");
            bad_index
                .try_push_payload(&[0, 0, 0, 0, 1, 0])
                .expect("one retained payload");
            let bad_index = bad_index
                .try_row(layout.schema())
                .expect("valid owner locator table");
            let mut visits = 0;
            assert!(layout
                .visit_children(bad_index, &field, &[], |_| {
                    visits += 1;
                    Ok(())
                })
                .is_err());
            assert_eq!(visits, 0, "foreign row-local indices stop before callbacks");
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn prepared_scalar_read_validates_target_without_scanning_dynamic_siblings() {
        use fsl_eval_kernel::row_view::{RowBuffer, ValueRef};

        roomy(|bounds, _storage| {
            let layout = semantic_dynamic_two_field_layout(bounds);
            let first_payload = layout
                .payload_for_value(&Value::Boolean(true), 0, bounds)
                .expect("first field payload encodes");
            let mut bytes = vec![0; layout.row_schema().byte_len()];
            set_row_bit(&mut bytes, 0, true).expect("object presence bit fits");
            set_row_bits(&mut bytes, 1, 64, 0).expect("first payload index fits");
            set_row_bits(&mut bytes, 65, 64, 99).expect("bad sibling payload index fits");
            let mut buffer = RowBuffer::new();
            buffer
                .try_extend_from_slice(&bytes)
                .expect("fixed row bytes reserve");
            buffer
                .try_push_payload(&first_payload)
                .expect("first field payload reserves");
            layout.schema.payload_issuer.finish(&mut buffer).unwrap();
            let row = buffer
                .try_row(layout.row_schema())
                .expect("row shape is admitted; payload references are checked on use");
            let first = layout
                .field(layout.row_schema().field_id(0))
                .expect("first field handle");
            let second = layout
                .field(layout.row_schema().field_id(1))
                .expect("second field handle");
            assert_eq!(
                layout.read(row, &first),
                Ok(ValueRef::Bool(true)),
                "a scalar lookup validates only its selected payload"
            );
            assert_eq!(
                layout.read(row, &second).unwrap_err().code,
                RowLayoutErrorCode::InvalidSchema,
                "the malformed selected payload is still refused"
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn retained_quantity_lends_its_checked_unit_and_rational_parts() {
        use filament_exact::{Quantity, Rational, UnitId};
        roomy(|bounds, _| {
            let unit = UnitId::Declared(crate::test_ids::node_key("metre"));
            let magnitude =
                Rational::from_parts(&Integer::one(), &Integer::from(3_i64), bounds).unwrap();
            let layout = layout(ValueType::Quantity(unit.clone()));
            let state = ModelSimState::new(
                state_with_value(Value::Quantity(Quantity::new(magnitude, unit.clone()))),
                ModelStateProvenance::RestoredFromKey { effect: None },
            );
            let mut buffer = RowBuffer::new();
            layout.encode(&state, &mut buffer, bounds).unwrap();
            let mut arena = ModelRowArena::new();
            let id = arena
                .intern(buffer.try_row(layout.schema()).unwrap())
                .unwrap();
            let field = layout.field(layout.schema().field_id(0)).unwrap();
            assert_eq!(
                layout.read(arena.row(id).unwrap(), &field).unwrap(),
                ValueRef::Quantity {
                    numerator: b"1",
                    denominator: b"3",
                    unit_identity: &unit
                }
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn nested_clock_loans_follow_the_occurrence_across_owners_and_updates() {
        use filament_exact::{ClockPlaceReference, NodeKey, PathSegment, UniverseId};
        use fsl_eval_kernel::row_view::ValueRef;
        roomy(|bounds, storage| {
            let Value::ClockReference(first) = crate::test_clock_reference::clock_reference()
            else {
                unreachable!()
            };
            let key = NodeKey::construct(
                "fixture".into(),
                vec![PathSegment::Text("other".into())],
                1,
                bounds,
                storage,
            )
            .unwrap();
            let other = UniverseId::construct(key, bounds, storage).unwrap();
            let text = first.text().to_owned();
            let expected = [first.universe().clone(), other.clone()];
            let second = ClockPlaceReference::new(other, &text, bounds, storage).unwrap();
            let ty = CollectionType::new(CollectionKind::Sequence, ValueType::ClockReference, None);
            let sequence = completed(form_collection(
                &ty,
                vec![Value::ClockReference(first), Value::ClockReference(second)],
                bounds,
                storage,
            ))
            .unwrap();
            let layout = layout(ValueType::Collection(admitted(ty)));
            let schema = layout.row_schema();
            let field = layout.field(schema.field_id(0)).unwrap();
            let state = ModelSimState::new(
                state_with_value(sequence),
                ModelStateProvenance::RestoredFromKey { effect: None },
            );
            let mut buffer = RowBuffer::new();
            layout.encode(&state, &mut buffer, bounds).unwrap();
            let mut left = ModelRowArena::new();
            let id = left.intern(buffer.try_row(schema).unwrap()).unwrap();
            buffer.clear();
            let row = left.row(id).unwrap();
            layout.apply_updates(row, &[], &mut buffer, bounds).unwrap();
            let mut right = ModelRowArena::new();
            let copy = right.intern(buffer.try_row(schema).unwrap()).unwrap();
            assert!(left.structurally_eq(&id, &right, &copy).unwrap());
            for row in [row, right.row(copy).unwrap()] {
                let mut seen = Vec::new();
                layout
                    .visit_children(row, &field, &[], |child| {
                        let ValueRef::ClockReference {
                            universe,
                            text: place,
                        } = child.value
                        else {
                            panic!("expected clock")
                        };
                        assert_eq!(place, text);
                        seen.push(universe.clone());
                        Ok(())
                    })
                    .unwrap();
                assert_eq!(seen, expected);
                let bytes = row.payload_at(0).unwrap();
                let mut clocks = row.payload_clocks(0).unwrap().to_vec();
                clocks[0].1 = expected[1].clone();
                for bad in [&[][..], &clocks[..]] {
                    let mut corrupt = RowBuffer::new();
                    corrupt.try_extend_from_slice(row.bytes()).unwrap();
                    layout
                        .schema
                        .payload_issuer
                        .push_checked_payload(&mut corrupt, bytes, bad)
                        .unwrap();
                    layout.schema.payload_issuer.finish(&mut corrupt).unwrap();
                    assert!(layout
                        .read(corrupt.try_row(schema).unwrap(), &field)
                        .is_err());
                }
            }
        });
    }

    #[trace("FR-1097-AC-7", "FR-1097-AC-6")]
    #[test]
    fn normalized_text_observes_input_and_normalized_limits_separately() {
        use filament_exact::{admit_text, TextPayload, TextProfile, TextType};
        roomy(|bounds, storage| {
            let ty = TextType::new(0, 10, TextProfile::Nfc).unwrap();
            let layout = semantic_dynamic_layout(bounds);
            let mut limits = crate::test_support::value_limits();
            limits.text_scalars = 1;
            limits.normalized_scalars = 2;
            let narrow = Bounds::new(limits, filament_exact::Cancel::new());
            for (source, accepted) in [("\u{344}", true), ("e\u{301}", false)] {
                let input = TextPayload::construct(source, None, bounds, storage).unwrap();
                let value =
                    Value::Text(completed(admit_text(&input, &ty, bounds, storage)).unwrap());
                let result = layout.payload_for_typed_value(
                    &value,
                    &ValueType::Text(ty.clone()),
                    0,
                    &narrow,
                );
                assert_eq!(result.is_ok(), accepted);
                if let Err(error) = result {
                    assert!(matches!(
                        error.stop,
                        Some(Stop::ValueLimit {
                            limit: filament_exact::LimitKind::TextScalars,
                            ..
                        })
                    ));
                }
            }
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn semantic_row_arena_retains_payloads_and_compares_contents_across_owners() {
        use fsl_eval_kernel::row_view::RowBuffer;

        roomy(|bounds, _storage| {
            let layout = semantic_dynamic_layout(bounds);
            let schema = layout.schema();
            let mut left = ModelRowArena::new();
            let state = ModelSimState::new(
                state_with_value(Value::Boolean(true)),
                ModelStateProvenance::RestoredFromKey { effect: None },
            );
            let left_id = {
                let mut pending = RowBuffer::new();
                layout
                    .encode(&state, &mut pending, bounds)
                    .expect("encode parent");
                left.intern(pending.try_row(schema).unwrap())
                    .expect("retain parent")
            };
            let mut right = ModelRowArena::new();
            let right_id = {
                let parent = left.row(left_id).expect("borrow retained parent");
                let mut output = RowBuffer::new();
                layout
                    .apply_updates(parent, &[], &mut output, bounds)
                    .expect("preserve untouched payloads");
                right
                    .intern(output.try_row(schema).unwrap())
                    .expect("retain updated row")
            };
            assert_ne!(left_id, right_id, "row IDs are owner scoped");
            assert!(left
                .structurally_eq(&left_id, &right, &right_id)
                .expect("cross-owner comparison resolves both segments"));
            let row = left
                .row(left_id)
                .expect("payload survives pending buffer drop");
            assert_eq!(
                row.payload_at(0).expect("retained payload resolves"),
                [0, 0, 0, 0, 1, 1]
            );
            assert!(matches!(
                layout
                    .read(
                        row,
                        &layout
                            .field(schema.field_id(0))
                            .expect("prepared field descriptor"),
                    )
                    .expect("retained payload reads"),
                fsl_eval_kernel::row_view::ValueRef::Bool(true)
            ));
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn packed_integer_same_value_update_interns_as_fresh_encoding() {
        use fsl_eval_kernel::row_view::{RowBuffer, RowRef};

        roomy(|bounds, _storage| {
            let reference = object_reference();
            let layout = layout_with_references(
                integer_type(-8, 8),
                &BTreeMap::from([(reference.object_type().clone(), vec![reference.clone()])]),
            );
            let parent = pack(&layout, &state(3)).expect("parent integer is in range");
            let fresh = pack(&layout, &state(3)).expect("fresh integer is in range");
            let schema = layout.row_schema();
            let parent_row = parent.row_view().expect("parent row");
            let mut arena = ModelRowArena::new();
            let parent_id = arena.intern(parent_row).expect("retain parent row");
            let mut output = RowBuffer::new();
            let parent_row = arena.row(parent_id).expect("borrow parent row");
            layout
                .apply_updates(
                    parent_row,
                    &[RowUpdate::Field {
                        population: &declaration("population"),
                        object: &reference,
                        field: &declaration("field"),
                        value: &FieldValue::Present(Value::Integer(Integer::from(3_i64))),
                    }],
                    &mut output,
                    bounds,
                )
                .expect("same-value write succeeds");
            let updated_id = arena
                .intern(output.try_row(schema).expect("updated row is canonical"))
                .expect("retain updated row");
            let fresh_id = arena
                .intern(fresh.row_view().expect("fresh row"))
                .expect("retain fresh row");
            assert_eq!(updated_id, parent_id);
            assert_eq!(updated_id, fresh_id);
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn payload_updates_rebuild_only_live_values_in_canonical_order() {
        use fsl_eval_kernel::row_view::{RowBuffer, RowRef};

        roomy(|bounds, _storage| {
            let layout = semantic_dynamic_layout(bounds);
            let reference = row_test_reference();
            let schema = layout.row_schema();
            let encode = |value| {
                let state = ModelSimState::new(
                    state_with_value(Value::Boolean(value)),
                    ModelStateProvenance::RestoredFromKey { effect: None },
                );
                let mut row = RowBuffer::new();
                layout
                    .encode(&state, &mut row, bounds)
                    .expect("fresh semantic row encodes");
                row
            };
            let mut arena = ModelRowArena::new();
            let initial_id = arena
                .intern(encode(true).try_row(schema).expect("initial row"))
                .expect("retain initial row");

            let apply = |parent: RowRef<'_>, updates: &[RowUpdate<'_>]| {
                let mut output = RowBuffer::new();
                layout
                    .apply_updates(parent, updates, &mut output, bounds)
                    .expect("payload row update");
                output
            };
            let changed = apply(
                arena.row(initial_id).expect("borrow initial row"),
                &[RowUpdate::Field {
                    population: &declaration("population"),
                    object: &reference,
                    field: &declaration("field"),
                    value: &FieldValue::Present(Value::Boolean(false)),
                }],
            );
            let changed_row = changed.try_row(schema).expect("changed row");
            assert_eq!(changed_row.payload_count(), 1);
            let changed_id = arena.intern(changed_row).expect("retain changed row");
            let fresh_changed = arena
                .intern(encode(false).try_row(schema).expect("fresh changed row"))
                .expect("retain fresh changed row");
            assert_eq!(changed_id, fresh_changed);

            let reverted = apply(
                arena.row(changed_id).expect("borrow changed row"),
                &[RowUpdate::Field {
                    population: &declaration("population"),
                    object: &reference,
                    field: &declaration("field"),
                    value: &FieldValue::Present(Value::Boolean(true)),
                }],
            );
            let reverted_row = reverted.try_row(schema).expect("reverted row");
            assert_eq!(reverted_row.payload_count(), 1);
            let reverted_id = arena.intern(reverted_row).expect("retain reverted row");
            assert_eq!(reverted_id, initial_id);

            let removed = apply(
                arena.row(reverted_id).expect("borrow reverted row"),
                &[RowUpdate::Remove {
                    population: &declaration("population"),
                    object: &reference,
                }],
            );
            let removed_row = removed.try_row(schema).expect("removed row");
            assert_eq!(removed_row.payload_count(), 0);
            let removed_id = arena.intern(removed_row).expect("retain removed row");

            let recreated = apply(
                arena.row(removed_id).expect("borrow removed row"),
                &[
                    RowUpdate::Create {
                        population: &declaration("population"),
                        object: &reference,
                    },
                    RowUpdate::Field {
                        population: &declaration("population"),
                        object: &reference,
                        field: &declaration("field"),
                        value: &FieldValue::Present(Value::Boolean(false)),
                    },
                ],
            );
            let recreated_row = recreated.try_row(schema).expect("recreated row");
            assert_eq!(recreated_row.payload_count(), 1);
            let recreated_id = arena.intern(recreated_row).expect("retain recreated row");
            assert_eq!(recreated_id, changed_id);
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn payload_update_order_matches_fresh_encode_and_row_interning() {
        use fsl_eval_kernel::row_view::RowBuffer;

        roomy(|bounds, _storage| {
            let layout = semantic_dynamic_two_field_layout(bounds);
            let reference = row_test_reference();
            let schema = layout.row_schema();
            let encode = |first, second| {
                let state = ModelSimState::new(
                    two_field_state(Some(Value::Boolean(first)), second),
                    ModelStateProvenance::RestoredFromKey { effect: None },
                );
                let mut row = RowBuffer::new();
                layout
                    .encode(&state, &mut row, bounds)
                    .expect("fresh semantic row encodes");
                row
            };
            let mut arena = ModelRowArena::new();
            let parent_id = arena
                .intern(encode(false, false).try_row(schema).expect("parent row"))
                .expect("retain parent row");
            let mut updated = RowBuffer::new();
            layout
                .apply_updates(
                    arena.row(parent_id).expect("borrow parent row"),
                    &[RowUpdate::Field {
                        population: &declaration("population"),
                        object: &reference,
                        field: &declaration("second"),
                        value: &FieldValue::Present(Value::Boolean(true)),
                    }],
                    &mut updated,
                    bounds,
                )
                .expect("reverse-ordered updates apply");
            let updated_row = updated.try_row(schema).expect("updated row");
            assert_eq!(updated_row.payload_count(), 2);
            let fresh_buffer = encode(false, true);
            let fresh_row = fresh_buffer.try_row(schema).expect("fresh row");
            assert_eq!(updated_row.payload_count(), fresh_row.payload_count());
            for index in 0..updated_row.payload_count() {
                assert_eq!(
                    updated_row.payload_at(index),
                    fresh_row.payload_at(index),
                    "payload {index} matches fresh canonical encoding"
                );
            }
            let updated_id = arena.intern(updated_row).expect("retain updated row");
            let fresh_id = arena.intern(fresh_row).expect("retain fresh row");
            assert_eq!(updated_id, fresh_id);
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn compatible_packed_layouts_compare_rows_by_semantic_contents() {
        use fsl_eval_kernel::row_view::RowBuffer;

        roomy(|bounds, _storage| {
            let left = semantic_dynamic_layout(bounds);
            let right = semantic_dynamic_layout(bounds);
            let make_row = |payload_value| {
                let mut pending = RowBuffer::new();
                let mut header = [0; 16];
                header[0] = 1;
                pending
                    .try_extend_from_slice(&header)
                    .expect("fixed row reserve");
                pending
                    .try_push_payload(&[0, 0, 0, 0, 1, payload_value])
                    .expect("payload reserve");
                pending
            };
            let left_pending = make_row(1);
            let right_pending = make_row(1);
            let left_row = left_pending
                .try_row(left.schema())
                .expect("left row validates");
            let right_row = right_pending
                .try_row(right.schema())
                .expect("right row validates");
            assert!(left
                .equivalent_rows(left_row, &right, right_row)
                .expect("compatible rows compare"));

            let different_pending = make_row(0);
            let different_row = different_pending
                .try_row(right.schema())
                .expect("different row validates");
            assert!(!left
                .equivalent_rows(left_row, &right, different_row)
                .expect("unequal rows compare"));
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_collection_cardinality_refuses_before_child_callbacks() {
        let layout = layout(ValueType::Boolean);
        roomy(|bounds, storage| {
            let collection_type = CollectionType::new(
                CollectionKind::Sequence,
                ValueType::Boolean,
                Some(filament_exact::CardinalityBound::new(0, 1).expect("sequence bound")),
            );
            let value = completed(form_collection(
                &collection_type,
                vec![Value::Boolean(true)],
                bounds,
                storage,
            ))
            .expect("bounded sequence is admitted");
            let expected = ValueType::Collection(admitted(
                collection_type
                    .checked_copy(bounds, storage)
                    .expect("sequence type copy"),
            ));
            let mut malformed = layout
                .payload_for_value(&value, 0, bounds)
                .expect("sequence payload encodes");
            // The count starts after its four-byte field binding, tag, and
            // collection-kind tag. Keep the retained child bytes unchanged.
            malformed[6..14].copy_from_slice(&2u64.to_le_bytes());
            let mut visits = 0;
            let decoded = layout
                .payload_value(ClockLoans::default(), &malformed, &expected)
                .expect("typed view");
            let mut visitor = |_| {
                visits += 1;
                Ok(())
            };
            assert!(layout
                .visit_payload_children(
                    ClockLoans::default(),
                    decoded,
                    &malformed,
                    &expected,
                    &[],
                    &mut visitor
                )
                .is_err());
            assert_eq!(
                visits, 0,
                "invalid count is rejected before a child is lent"
            );
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_round_trips_sequence_set_and_bag_children() {
        use fsl_eval_kernel::row_view::{ValueRef, ValueSelector};

        let layout = layout(ValueType::Boolean);
        roomy(|bounds, storage| {
            for (kind, input) in [
                (
                    CollectionKind::Sequence,
                    vec![Value::Boolean(true), Value::Boolean(false)],
                ),
                (
                    CollectionKind::Set,
                    vec![Value::Boolean(true), Value::Boolean(false)],
                ),
                (
                    CollectionKind::Bag,
                    vec![Value::Boolean(true), Value::Boolean(true)],
                ),
            ] {
                let collection_type = CollectionType::new(
                    kind,
                    ValueType::Boolean,
                    Some(filament_exact::CardinalityBound::new(0, 3).expect("collection bound")),
                );
                let value = completed(form_collection(&collection_type, input, bounds, storage))
                    .expect("collection is admitted");
                let expected = ValueType::Collection(admitted(
                    collection_type
                        .checked_copy(bounds, storage)
                        .expect("collection type copy"),
                ));
                let encoded = layout
                    .payload_for_value(&value, 0, bounds)
                    .expect("collection payload encodes");
                let decoded = layout
                    .payload_value(ClockLoans::default(), &encoded, &expected)
                    .expect("collection payload has the declared kind");
                assert!(matches!(
                    decoded,
                    ValueRef::Collection { kind: actual, length: 2 } if actual == kind
                ));
                let mut children = Vec::new();
                layout
                    .visit_payload_children(
                        ClockLoans::default(),
                        decoded,
                        &encoded,
                        &expected,
                        &[],
                        &mut |child| {
                            children.push((child.selector, child.value, child.multiplicity));
                            Ok(())
                        },
                    )
                    .expect("all checked collection children visit");
                if kind == CollectionKind::Bag {
                    assert_eq!(children.len(), 1);
                    assert_eq!(children[0].0, ValueSelector::Element(0));
                    assert_eq!(children[0].2.map(std::num::NonZeroU64::get), Some(2));
                    assert_eq!(
                        layout
                            .visit_payload_children(
                                ClockLoans::default(),
                                decoded,
                                &encoded,
                                &expected,
                                &[ValueSelector::Element(1)],
                                &mut |_| Ok(()),
                            )
                            .expect_err("a compressed Bag run has no Element(1) selector")
                            .code,
                        RowLayoutErrorCode::InvalidPath,
                    );
                } else {
                    assert_eq!(children.len(), 2);
                    assert!(children.iter().all(|(_, value, multiplicity)| {
                        matches!(value, ValueRef::Bool(_)) && multiplicity.is_none()
                    }));
                }
            }
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn fixed_bag_selector_must_match_a_multiplicity_run() {
        use fsl_eval_kernel::row_view::ValueSelector;

        let collection_type = CollectionType::new(
            CollectionKind::Bag,
            ValueType::Boolean,
            Some(filament_exact::CardinalityBound::new(0, 3).expect("Bag bound")),
        );
        let value = roomy(|bounds, storage| {
            completed(form_collection(
                &collection_type,
                vec![Value::Boolean(true), Value::Boolean(true)],
                bounds,
                storage,
            ))
            .expect("Bag values are admitted")
        });
        let layout = layout(ValueType::Collection(admitted(collection_type)));
        let row = pack(&layout, &state_with_value(value)).expect("fixed Bag row packs");
        let field =
            RowLayout::field(&layout, layout.row_schema().field_id(0)).expect("Bag field handle");
        let error = row
            .with_row_view(|view| {
                RowLayout::visit_children(
                    &layout,
                    view,
                    &field,
                    &[ValueSelector::Element(1)],
                    |_| Ok(()),
                )
            })
            .expect("packed Bag row remains retained")
            .expect_err("fixed Bag selector must name a run representative");
        assert_eq!(error.code, RowLayoutErrorCode::InvalidPath);

        let mut noncanonical = row
            .with_row_bytes(<[u8]>::to_vec)
            .expect("Bag row remains retained");
        let descriptor = layout.schema.field_descriptors[0];
        let PackedValueType::Collection { length_bits, .. } =
            &layout.schema.populations[0].objects[0].variants[0].fields[0].value
        else {
            panic!("Bag uses the fixed collection descriptor");
        };
        let first_element = descriptor.bit_offset + usize::from(*length_bits);
        set_row_bit(&mut noncanonical, first_element, true).unwrap();
        set_row_bit(&mut noncanonical, first_element + 1, false).unwrap();
        let noncanonical = RowRef::try_from_bytes(&noncanonical, layout.row_schema())
            .expect("raw row shape remains valid");
        assert_eq!(
            RowLayout::read(&layout, noncanonical, &field)
                .expect_err("raw Bag order follows Exact key order")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding,
        );

        let three_type = CollectionType::new(
            CollectionKind::Bag,
            ValueType::Boolean,
            Some(filament_exact::CardinalityBound::new(0, 3).expect("Bag bound")),
        );
        let three_values = roomy(|bounds, storage| {
            completed(form_collection(
                &three_type,
                vec![
                    Value::Boolean(false),
                    Value::Boolean(true),
                    Value::Boolean(true),
                ],
                bounds,
                storage,
            ))
            .expect("three Bag entries are admitted")
        });
        let canonical = pack(&layout, &state_with_value(three_values)).expect("Bag packs");
        let mut bag_true_false_true = canonical
            .with_row_bytes(<[u8]>::to_vec)
            .expect("Bag bytes are retained");
        let base = descriptor.bit_offset + usize::from(*length_bits);
        set_row_bit(&mut bag_true_false_true, base, true).unwrap();
        set_row_bit(&mut bag_true_false_true, base + 1, false).unwrap();
        set_row_bit(&mut bag_true_false_true, base + 2, true).unwrap();
        let malformed = RowRef::try_from_bytes(&bag_true_false_true, layout.row_schema())
            .expect("raw Bag row shape remains valid");
        assert_eq!(
            RowLayout::read(&layout, malformed, &field)
                .expect_err("raw Bag [true, false, true] is not in Exact order")
                .code,
            RowLayoutErrorCode::NonCanonicalPadding,
        );
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn standalone_descriptor_uses_the_admitted_copy_without_claiming_graph_authority() {
        super::super::origin_custody_tests::fixture(|source, bare| {
            let mut request = source.worker_request.clone();
            request.input.types = bare.input().types;
            let mixed =
                super::super::key_purpose_tests::with_context(|ctx| ModelSystem::new(request, ctx))
                    .unwrap();
            let descriptors = CompositeDescriptors::for_system(&mixed).unwrap();
            assert!(mixed
                .reference_model()
                .retained_type_environment_owner()
                .is_none());
            assert!(std::ptr::eq(
                descriptors.environment().unwrap(),
                mixed.reference_model().type_environment()
            ));
            drop(mixed);
            assert_eq!(descriptors.environment().unwrap(), bare.input().types);
        });
    }

    #[trace("FR-1097-AC-7")]
    #[test]
    fn row_payload_round_trips_record_tuple_and_union_identity_and_children() {
        use filament_exact::Presence;
        use filament_semantic_value::declaration::{
            CompositeShape, FieldDeclaration, UnionMemberDeclaration,
        };
        use fsl_eval_kernel::row_view::{ValueRef, ValueSelector};

        roomy(|bounds, _storage| {
            let record_key = crate::test_ids::node_key("row-record");
            let record_shape = CompositeShape::Record(vec![FieldDeclaration::new(
                "enabled",
                ValueType::Boolean,
                Presence::Required,
            )]);
            let record_value = crate::test_support::composite(
                record_key.clone(),
                vec![FieldValue::Present(Value::Boolean(true))].into_boxed_slice(),
            );
            let tuple_key = crate::test_ids::node_key("row-tuple");
            let tuple_shape = CompositeShape::Tuple(vec![ValueType::Boolean]);
            let tuple_value = crate::test_support::composite(
                tuple_key.clone(),
                vec![FieldValue::Present(Value::Boolean(false))].into_boxed_slice(),
            );
            let union_key = crate::test_ids::node_key("row-union");
            let union_member = crate::test_support::union_member(union_key.clone(), "enabled");
            let union_shape = CompositeShape::Union(vec![UnionMemberDeclaration::from_verified(
                union_member.clone(),
                vec![ValueType::Boolean],
            )]);
            let union_value = crate::test_support::union(union_member, vec![Value::Boolean(true)]);

            for (key, shape, value, shape_kind, expected_bool) in [
                (record_key, record_shape, record_value, 0, true),
                (tuple_key, tuple_shape, tuple_value, 1, false),
                (union_key, union_shape, union_value, 2, true),
            ] {
                let expected = ValueType::Composite(key.clone());
                let layout = semantic_dynamic_layout_with_composites(
                    vec![(key.clone(), shape)],
                    Vec::new(),
                    bounds,
                );
                let environment = layout.schema.composites.environment().unwrap();
                let original = environment.composites().next().unwrap();
                assert!(std::ptr::eq(
                    layout.composite_shape(&key).unwrap(),
                    original.shape()
                ));
                let selector = match shape_kind {
                    0 => ValueSelector::Field(layout.schema().field_id(1)),
                    _ => ValueSelector::Element(0),
                };
                let encoded = layout
                    .payload_for_value(&value, 0, bounds)
                    .expect("composite payload encodes");
                let decoded = layout
                    .payload_value(ClockLoans::default(), &encoded, &expected)
                    .expect("composite payload keeps declaration identity");
                match shape_kind {
                    0 => assert!(matches!(
                        decoded,
                        ValueRef::Record { declaration, .. }
                            if Some(declaration) == layout.composite_node_bytes(&key)
                    )),
                    1 => assert!(matches!(
                        decoded,
                        ValueRef::Tuple { declaration, .. }
                            if Some(declaration) == layout.composite_node_bytes(&key)
                    )),
                    _ => assert!(matches!(
                        decoded,
                        ValueRef::Union { declaration, .. }
                            if declaration == layout.composite_node_bytes(&key).expect("union identity")
                    )),
                }
                let mut children = Vec::new();
                layout
                    .visit_payload_children(
                        ClockLoans::default(),
                        decoded,
                        &encoded,
                        &expected,
                        &[],
                        &mut |child| {
                            children.push((child.selector, child.value));
                            Ok(())
                        },
                    )
                    .expect("composite children visit");
                assert_eq!(children.len(), 1);
                assert_eq!(children[0].0, selector);
                assert!(matches!(children[0].1, ValueRef::Bool(value) if value == expected_bool));
            }

            let encoded_key = crate::test_ids::node_key("record-first");
            let expected_key = crate::test_ids::node_key("record-other");
            let shape = || {
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "enabled",
                    ValueType::Boolean,
                    Presence::Required,
                )])
            };
            let layout = semantic_dynamic_layout_with_composites(
                vec![
                    (encoded_key.clone(), shape()),
                    (expected_key.clone(), shape()),
                ],
                Vec::new(),
                bounds,
            );
            let value = crate::test_support::composite(
                encoded_key,
                vec![FieldValue::Present(Value::Boolean(true))].into_boxed_slice(),
            );
            let encoded = layout
                .payload_for_value(&value, 0, bounds)
                .expect("source record payload encodes");
            assert_eq!(
                layout.payload_value(
                    ClockLoans::default(),
                    &encoded,
                    &ValueType::Composite(expected_key)
                ),
                Err(crate::simulation::runtime_contract::RowLayoutError::new(
                    RowLayoutErrorCode::InvalidSchema
                )),
                "a structurally similar but different checked declaration cannot read the row"
            );
        });
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn unbounded_integer_uses_the_dynamic_row_payload_layout() {
        assert!(roomy(|bounds, storage| {
            let value = PackedValueType::new(
                &StorageBox::admitted(ValueType::Integer, bounds, storage)
                    .expect("roomy test owner"),
                true,
                0,
                bounds,
                storage,
            )
            .expect("roomy bounds")
            .expect("unbounded integers use typed payload storage");
            matches!(value, PackedValueType::Dynamic(_))
        }));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn dynamic_layout_descriptor_reuses_the_admitted_type_owner() {
        roomy(|bounds, storage| {
            let value_type =
                StorageBox::admitted(ValueType::String, bounds, storage).expect("roomy test owner");
            let retained_before = storage.live();
            let descriptor = PackedValueType::new(&value_type, true, 0, bounds, storage)
                .expect("roomy bounds")
                .expect("string uses the dynamic payload codec");
            assert!(matches!(descriptor, PackedValueType::Dynamic(_)));
            assert_eq!(storage.live(), retained_before);
        });
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn boolean_enum_option_and_bounded_reference_values_round_trip() {
        let boolean_layout = layout(ValueType::Boolean);
        let boolean_state = state_with_value(Value::Boolean(true));
        let boolean = pack(&boolean_layout, &boolean_state).expect("boolean packs");
        let boolean_unpacked = unpack(&boolean_layout, &boolean).expect("boolean unpacks");
        assert!(matches!(
            field_value(&boolean_unpacked),
            Value::Boolean(true)
        ));

        let red = crate::test_ids::variant_id("packed-red");
        let blue = crate::test_ids::variant_id("packed-blue");
        let enum_type = roomy(|bounds, storage| {
            ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![red.clone(), blue.clone()],
                    bounds,
                    storage,
                )
                .expect("roomy bounds"),
            )
        });
        let enum_layout = layout(enum_type);
        for (variant, rank) in [(red, 0), (blue, 1)] {
            let enum_state = state_with_value(enum_value(variant, rank));
            let packed = pack(&enum_layout, &enum_state).expect("enum packs");
            let enum_unpacked = unpack(&enum_layout, &packed).expect("enum unpacks");
            let Value::Enum(actual) = field_value(&enum_unpacked) else {
                panic!("unpacked enum keeps its type");
            };
            let Value::Enum(expected) = field_value(&enum_state) else {
                panic!("source enum keeps its type");
            };
            assert_eq!(actual.variant(), expected.variant());
            assert_eq!(actual.rank(), expected.rank());
        }

        let bounded_integer = integer_type(0, 3);
        let option_type = roomy(|bounds, storage| {
            ValueType::option(integer_type(0, 3), bounds, storage).expect("roomy bounds")
        });
        let option_layout = layout(option_type);
        for payload in [None, Some(Value::Integer(Integer::from(2_i64)))] {
            let option_state = state_with_value(option_value(&bounded_integer, payload));
            let packed = pack(&option_layout, &option_state).expect("option packs");
            let option_unpacked = unpack(&option_layout, &packed).expect("option unpacks");
            let Value::Option(actual) = field_value(&option_unpacked) else {
                panic!("unpacked option keeps its type");
            };
            match (actual.payload(), field_value(&option_state)) {
                (None, Value::Option(expected)) => assert!(expected.payload().is_none()),
                (Some(Value::Integer(actual)), Value::Option(expected)) => {
                    let Some(Value::Integer(expected)) = expected.payload() else {
                        panic!("source option keeps its integer payload");
                    };
                    assert_eq!(actual, expected);
                }
                _ => panic!("packed option preserves its presence and value"),
            }
        }

        let target = crate::test_ids::effective_id("packed-target");
        let reference = roomy(|bounds, storage| {
            ObjectReference::construct(
                crate::test_ids::universe_id("packed-universe"),
                target.clone(),
                filament_exact::ObjectId::construct("member".to_owned(), bounds, storage)
                    .expect("valid object id"),
            )
        });
        let reference_type = ValueType::Reference(target.clone());
        let reference_layout = layout_with_references(
            reference_type,
            &BTreeMap::from([(target, vec![reference.clone()])]),
        );
        let reference_state = state_with_value(Value::Reference(reference.clone()));
        let packed = pack(&reference_layout, &reference_state).expect("bounded reference packs");
        let reference_unpacked = unpack(&reference_layout, &packed).expect("reference unpacks");
        let Value::Reference(actual) = field_value(&reference_unpacked) else {
            panic!("unpacked reference keeps its type");
        };
        assert_eq!(actual, &reference);
    }

    fn assert_optional_row(packed: &PackedModelState, first: u8) {
        packed
            .with_row_bytes(|row| assert_eq!(row, &[first, 0, 0, 0, 0, 0, 0, 0]))
            .expect("packed row is live");
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn absent_optional_field_reserves_its_payload_before_following_fields() {
        let layout = two_field_layout(ValueType::Boolean, true);
        let packed = pack(&layout, &two_field_state(None, true)).expect("state packs");

        // Object-present bit, absent tag, zeroed Boolean payload, then true.
        assert_optional_row(&packed, 0x09);
        assert_eq!(layout.view().expect("native layout projects").bit_len, 4);
        assert_eq!(layout.view().expect("native layout projects").byte_len, 1);
        let unpacked = unpack(&layout, &packed).expect("state unpacks");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(!object.fields.contains_key(&declaration("first")));
        assert!(matches!(
            &*object.fields[&declaration("second")],
            Value::Boolean(true)
        ));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn nested_none_reserves_its_payload_before_following_fields() {
        let inner_type = ValueType::Boolean;
        let nested_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("roomy bounds")
        });
        let layout = two_field_layout(nested_type, false);
        let nested_none = option_value(&inner_type, None);
        let packed = pack(&layout, &two_field_state(Some(nested_none), true)).expect("state packs");

        // Object-present bit, nested None tag, zeroed Boolean payload, true.
        assert_optional_row(&packed, 0x13);
        assert_eq!(
            layout.view().expect("native layout projects").objects[0].variants[0].fields[0]
                .bit_offset,
            1
        );
        let unpacked = unpack(&layout, &packed).expect("state unpacks");
        let object = &unpacked.populations[&declaration("population")]["member"];
        assert!(matches!(
            &*object.fields[&declaration("first")],
            Value::Option(value) if value.payload().is_none()
        ));
        assert!(matches!(
            &*object.fields[&declaration("second")],
            Value::Boolean(true)
        ));
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_tracks_optional_none_bytes_and_padded_row() {
        let layout = two_field_layout(ValueType::Boolean, true);
        let packed = pack(&layout, &two_field_state(None, true)).expect("state packs");
        let owner = layout.view().expect("native layout projects");
        let native = layout
            .native_view(&checked_native_layout(&layout))
            .expect("format-v1 view fits");
        let field = &native.objects[0].variants[0].fields[0];

        assert_eq!(native.bit_len, owner.bit_len);
        assert_eq!(native.logical_byte_len, owner.byte_len);
        assert_eq!(
            field.bit_offset,
            owner.objects[0].variants[0].fields[0].bit_offset
        );
        assert_eq!(field.bit_width, 2);
        assert_eq!(field.value_bit_offset, field.bit_offset + 1);
        assert!(field.optional);
        assert_optional_row(&packed, 0x09);
        packed
            .with_row_bytes(|row| native.validate_padded_row(row))
            .expect("packed row is live")
            .expect("owner row obeys the padded view");

        let inner_type = ValueType::Boolean;
        let nested_type = roomy(|bounds, storage| {
            ValueType::option(ValueType::Boolean, bounds, storage).expect("roomy bounds")
        });
        let nested_layout = two_field_layout(nested_type, false);
        let nested_none = option_value(&inner_type, None);
        let nested_packed = pack(&nested_layout, &two_field_state(Some(nested_none), true))
            .expect("nested-none state packs");
        let nested_native = nested_layout
            .native_view(&checked_native_layout(&nested_layout))
            .expect("format-v1 view fits");
        let nested_field = &nested_native.objects[0].variants[0].fields[0];
        assert_eq!(
            nested_field.bit_offset,
            nested_layout
                .view()
                .expect("native layout projects")
                .objects[0]
                .variants[0]
                .fields[0]
                .bit_offset
        );
        assert_eq!(nested_field.bit_width, 3);
        assert!(!nested_field.optional);
        assert!(matches!(
            &nested_field.finite_code,
            NativeFiniteCode::OptionalNullNoneSome { .. }
        ));
        assert_optional_row(&nested_packed, 0x13);
        nested_packed
            .with_row_bytes(|row| nested_native.validate_padded_row(row))
            .expect("packed row is live")
            .expect("nested owner row obeys the padded view");
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_keeps_owner_object_order_and_offsets() {
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let fields = vec![StateField {
            key: declaration("flag"),
            name: "flag".into(),
            value_type: admitted(ValueType::Boolean),
            optional: false,
        }];
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(
                    declaration("population"),
                    vec!["zeta".into(), "alpha".into()],
                )]),
                &BTreeMap::from([(declaration("object-type"), Arc::new(fields))]),
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("two bounded identities have a packed layout")
        })
        .expect("finite fields have a packed layout");
        let owner = layout.view().expect("native layout projects");
        let checked = checked_native_layout(&layout);
        let native = layout
            .native_view(&checked)
            .expect("owner matches checked rows");

        // The layout uses the admitted universe order, even for unsorted keys.
        assert_eq!(
            owner
                .objects
                .iter()
                .map(|row| row.key.as_str())
                .collect::<Vec<_>>(),
            ["zeta", "alpha"]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.identity.key.as_slice())
                .collect::<Vec<_>>(),
            [b"zeta".as_slice(), b"alpha".as_slice()]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.variants[0].fields[0].bit_offset)
                .collect::<Vec<_>>(),
            [1, 3]
        );
        assert_eq!(
            native
                .objects
                .iter()
                .map(|row| row.variants[0].fields[0].finite_code.clone())
                .collect::<Vec<_>>(),
            [
                NativeFiniteCode::BooleanZeroOne,
                NativeFiniteCode::BooleanZeroOne
            ]
        );
        let mut mismatched_owner = owner;
        mismatched_owner.objects[0].variants[0].fields[0].bit_offset += 1;
        assert_eq!(
            super::super::native_ir::NativePackedLayoutView::from_packed_owner(
                &mismatched_owner,
                &checked,
            )
            .err(),
            Some(super::super::native_ir::NativePackedLayoutViewError::OwnerMismatch)
        );
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_preserves_a_field_crossing_a_word_boundary() {
        let mut state_fields = Vec::new();
        for index in 0..62 {
            state_fields.push(StateField {
                key: declaration(&format!("boolean-{index}")),
                name: format!("boolean-{index}"),
                value_type: admitted(ValueType::Boolean),
                optional: false,
            });
        }
        state_fields.push(StateField {
            key: declaration("crossing-integer"),
            name: "crossing-integer".to_owned(),
            value_type: admitted(integer_type(0, 7)),
            optional: false,
        });
        let population = StatePopulation {
            key: declaration("population"),
            member_types: vec![declaration("object-type")],
            symmetric: false,
        };
        let layout = roomy(|bounds, storage| {
            PackedLayout::new(
                None,
                &[population],
                &BTreeMap::from([(declaration("population"), vec!["member".to_owned()])]),
                &BTreeMap::from([(declaration("object-type"), Arc::new(state_fields))]),
                &BTreeMap::new(),
                true,
                bounds,
                storage,
            )
            .expect("roomy bounds")
        })
        .expect("finite fields have a packed layout");

        let owner = layout.view().expect("native layout projects");
        let native = layout
            .native_view(&checked_native_layout(&layout))
            .expect("format-v1 view fits");
        let owner_field = owner.objects[0].variants[0]
            .fields
            .last()
            .expect("crossing field exists");
        let native_field = native.objects[0].variants[0]
            .fields
            .last()
            .expect("crossing field exists");
        assert_eq!(native_field.bit_offset, owner_field.bit_offset);
        assert_eq!(native_field.bit_width, owner_field.bit_width as u8);
        assert_eq!(native_field.bit_offset % 64, 63);
        assert_eq!(native_field.bit_width, 3);
        assert_eq!(
            native.bit_len,
            native_field.bit_offset + usize::from(native_field.bit_width)
        );
    }

    #[trace("TC-1417", "FR-101-AC-21")]
    #[test]
    fn native_view_preserves_enum_and_reference_identity_codes() {
        let red = crate::test_ids::variant_id("native-view-red");
        let blue = crate::test_ids::variant_id("native-view-blue");
        let enum_type = roomy(|bounds, storage| {
            ValueType::Enum(
                filament_exact::EnumShape::construct(
                    true,
                    vec![red.clone(), blue.clone()],
                    bounds,
                    storage,
                )
                .expect("roomy bounds"),
            )
        });
        let enum_layout = layout(enum_type);
        let enum_view = enum_layout
            .native_view(&checked_native_layout(&enum_layout))
            .expect("enum view fits");
        let NativeFiniteCode::EnumerationOrdinal {
            declaration: enum_declaration,
            variants,
        } = &enum_view.objects[0].variants[0].fields[0].finite_code
        else {
            panic!("enum field retains its checked declaration-order code");
        };
        assert_eq!(variants, &[red.clone(), blue.clone()]);
        assert_eq!(enum_declaration, red.owner());

        let target = crate::test_ids::effective_id("native-view-target");
        let reference = roomy(|bounds, storage| {
            ObjectReference::construct(
                crate::test_ids::universe_id("native-view-universe"),
                target.clone(),
                filament_exact::ObjectId::construct("member".to_owned(), bounds, storage)
                    .expect("valid object id"),
            )
        });
        let reference_layout = layout_with_references(
            ValueType::Reference(target.clone()),
            &BTreeMap::from([(target.clone(), vec![reference.clone()])]),
        );
        let checked_reference_layout = checked_native_layout(&reference_layout);
        assert_eq!(
            checked_reference_layout.objects[0]
                .identity
                .universe
                .as_ref(),
            Some(reference.universe())
        );
        let reference_view = reference_layout
            .native_view(&checked_reference_layout)
            .expect("reference view fits");
        let NativeFiniteCode::ReferenceOrdinal {
            target: actual_target,
            identities,
        } = &reference_view.objects[0].variants[0].fields[0].finite_code
        else {
            panic!("reference field retains its exact identity code");
        };
        assert_eq!(actual_target, &target);
        assert_eq!(identities.len(), 1);
        assert_eq!(identities[0].reference, reference);
        assert_eq!(
            reference_view.objects[0].identity.universe.as_ref(),
            Some(reference_view.references[0].reference.universe())
        );
    }
}
