// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 / FSpec FR-181's borrowed typed-value projection, independent of
//! retained-tree storage.

use std::collections::BTreeMap;

use filament_canonical::{Error, Limits, Sink, Writer};
use filament_checked::key::DeclarationKey;
use filament_checked::model::timed::ClockPlaceStep;
use filament_exact::{
    Bounds, CollectionKind, EffectiveId, FieldValue, IeeeWidth, Integer, NodeKey, ObjectReference,
    StorageBudget, Timestamp, UnitId, Uuid, Value, VariantId,
};
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use filament_semantic_value::enumeration::{EnumMemberIndex, EnumValue};
use fsl_semantics::model::state::{ModelState, StateField, StateModel, StateObject};
use ix_trace_rs::implements;

use super::super::key_budget::{KeyBounds, OrdinaryBounds};
use super::super::packed::PackedLayout;
use super::{DeclarationRecord, Enc, Funded, KeyNames, Placeholder, Typing};
use crate::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;

mod clock_size;
use clock_size::{has_sized_records, project_clock_map, project_sized_records};

/// Source scalars have not been copied or formatted when the sink receives them.
pub(super) enum Scalar<'a> {
    Null,
    Boolean(bool),
    Text(&'a str),
    Bytes(&'a [u8]),
    Integer(&'a Integer),
    Hex {
        bits: u64,
        digits: usize,
    },
    Scale(u32),
    Uuid(&'a Uuid),
    Timestamp(&'a Timestamp),
    Node(&'a NodeKey),
    Effective(&'a EffectiveId),
    Declaration(DeclarationRecord<'a>),
    DeclarationKey(&'a DeclarationKey),
    DeclarationNode(&'a NodeKey),
    ModelReference {
        model: &'a StateModel,
        object_type: &'a DeclarationKey,
        object: &'a str,
        names: &'a KeyNames,
    },
    PopulationName {
        population: &'a DeclarationKey,
        names: &'a KeyNames,
    },
    UnitText(&'a UnitId),
    Replacement(Enc),
    Unencodable(&'static str),
}

/// The canonical lowercase hexadecimal payload of FR-106's Bytes form.
fn write_hex(output: &mut impl std::fmt::Write, bytes: &[u8]) -> std::fmt::Result {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for byte in bytes {
        output.write_char(char::from(HEX[usize::from(*byte >> 4)]))?;
        output.write_char(char::from(HEX[usize::from(*byte & 0x0f)]))?;
    }
    Ok(())
}
struct HexBytes<'a>(&'a [u8]);
impl std::fmt::Display for HexBytes<'_> {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write_hex(output, self.0)
    }
}
struct HexBits(u64, usize);
impl std::fmt::Display for HexBits {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{:0width$x}", self.0, width = self.1)
    }
}

#[derive(Clone, Copy)]
pub(super) enum ArrayOrder {
    Retained,
    CanonicalBytes,
    MapKeys,
}

fn collection_order(kind: CollectionKind) -> (&'static str, ArrayOrder) {
    let order = if kind.is_ordered() {
        ArrayOrder::Retained
    } else {
        ArrayOrder::CanonicalBytes
    };
    (super::super::clock_size::collection_tag(kind), order)
}

/// Structural reference events are also consumed directly by the borrowed
/// canonical writer, without exposing the legacy value renderer to that path.
pub(super) trait StructuralSink {
    type Error;

    fn begin_object(&mut self) -> Result<(), Self::Error>;
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error>;
    fn end_object(&mut self) -> Result<(), Self::Error>;
    fn text(&mut self, source: &str) -> Result<(), Self::Error>;
    fn node(&mut self, source: &NodeKey) -> Result<(), Self::Error>;
    fn effective(&mut self, source: &EffectiveId) -> Result<(), Self::Error>;
    fn null(&mut self) -> Result<(), Self::Error>;
}

/// Each sink owns its storage, scalar rendering, metadata lookup and ordering.
/// The projection owns the complete field schema and traversal.
pub(super) trait ValueSink: StructuralSink {
    fn empty_map(&mut self) -> Result<(), Self::Error>;
    fn pending<T>(&mut self, stack: &mut Vec<T>, task: T) -> Result<(), Self::Error>;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn reference(&mut self, value: &ObjectReference) -> Result<(), Self::Error>;
    fn wants_sort_keys(&self) -> bool {
        false
    }
    fn sort_key(&mut self, _source: &Value, _normalize_decimal: bool) -> Result<(), Self::Error> {
        Ok(())
    }
    fn scalar(&mut self, source: Scalar<'_>) -> Result<(), Self::Error>;
    fn begin_array(&mut self, order: ArrayOrder) -> Result<(), Self::Error>;
    fn end_array(&mut self) -> Result<(), Self::Error>;
    fn composite<'t>(
        &mut self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error>;
    /// The enumeration member `value` names among `members`, resolved under
    /// this sink's bounds.
    fn enum_member<'t>(
        &mut self,
        members: &'t EnumMemberIndex,
        value: &VariantId,
    ) -> Result<Option<&'t EnumValue>, Self::Error>;
    /// Whether `value` is the member `case` of the enumeration declared by
    /// `owner`.
    fn variant(
        &mut self,
        owner: &NodeKey,
        case: &str,
        value: &VariantId,
    ) -> Result<bool, Self::Error>;
    fn fields(
        &mut self,
        model: &StateModel,
        object_type: &DeclarationKey,
    ) -> Result<Option<Vec<StateField>>, Self::Error>;
    fn cached_fields<'t>(
        &mut self,
        fields: &'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        object_type: &DeclarationKey,
    ) -> Result<Option<&'t [StateField]>, Self::Error>;
    fn select_object(&mut self, _population: &DeclarationKey, _key: &str) {}
    fn field<'v>(
        &mut self,
        object: &'v StateObject,
        key: &DeclarationKey,
    ) -> Result<Option<Field<'v>>, Self::Error>;
    fn declaration_equal(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error>;
    fn clock_count(&mut self, value: &Integer) -> Result<Option<u64>, Self::Error>;
}

/// Values layered over admitted model objects by a lazy initial-state recipe.
pub(super) type InitialOverrides =
    BTreeMap<DeclarationKey, BTreeMap<String, BTreeMap<DeclarationKey, Value>>>;

/// Object-key renames a canonical symmetry permutation applies to identities
/// and nested references during virtual key projection.
pub(super) type InitialRenaming = Vec<(Vec<filament_exact::UniverseId>, BTreeMap<String, String>)>;

enum Frame {
    Object {
        members: Vec<(&'static str, Enc)>,
        name: Option<&'static str>,
        key_bytes: Option<Vec<u8>>,
    },
    Array {
        items: Vec<Enc>,
        order: ArrayOrder,
        keyed: Vec<(Vec<u8>, Enc)>,
        next_key: Option<Vec<u8>>,
    },
}

/// A field read from a model object: borrowed from the object, or a copy a
/// layered recipe made of its own override.
pub(super) enum Field<'v> {
    Borrowed(&'v Value),
    Copied(filament_exact::StorageBox<Value>),
}

impl std::ops::Deref for Field<'_> {
    type Target = Value;
    fn deref(&self) -> &Value {
        match self {
            Self::Borrowed(value) => value,
            Self::Copied(value) => value,
        }
    }
}

/// The original retained-tree sink. Under a route it reserves each buffer
/// from the builder budget before growth. Cleanup slots are reserved when
/// their corresponding node is created, so even a refused construction can
/// dismantle its partial tree.
#[derive(Default)]
struct Retained<'w, 'a> {
    stack: Vec<Frame>,
    root: Option<Enc>,
    funded: Option<&'w Funded<'a>>,
    ordinary: std::cell::OnceCell<OrdinaryBounds>,
    cleanup: Vec<Enc>,
    cleanup_slots: usize,
}

impl<'w, 'a> Retained<'w, 'a> {
    fn funded(funded: &'w Funded<'a>) -> Self {
        Self {
            stack: Vec::new(),
            root: None,
            funded: Some(funded),
            ordinary: std::cell::OnceCell::new(),
            cleanup: Vec::new(),
            cleanup_slots: 0,
        }
    }

    /// The bounds and storage kernel operations of this projection use.
    fn kernel(&self) -> (&Bounds, &StorageBudget) {
        match self.funded {
            Some(funded) => (funded.admission().bounds(), funded.admission().storage()),
            None => {
                let ordinary = self.ordinary.get_or_init(OrdinaryBounds::new);
                (ordinary.bounds(), ordinary.storage())
            }
        }
    }

    fn reserve_node(&mut self) -> Result<(), ModelKeyError> {
        let Some(funded) = self.funded else {
            return Ok(());
        };
        let slots = self
            .cleanup_slots
            .checked_add(1)
            .ok_or(ModelKeyError::SizeOverflow)?;
        // Cleanup visits this known node and its original Drop checks its
        // now-shallow children, without another buffer.
        funded.admission().poll()?;
        funded.admission().grow(&mut self.cleanup, slots)?;
        self.cleanup_slots = slots;
        Ok(())
    }

    fn ready_push(&mut self, parent: Option<usize>) -> Result<(), ModelKeyError> {
        let Some(parent) = parent else { return Ok(()) };
        let funded = self.funded;
        match self
            .stack
            .get_mut(parent)
            .expect("the original parent frame exists")
        {
            Frame::Object { members, .. } => super::equality_pairs_room(funded, members, 1),
            Frame::Array {
                items,
                order,
                keyed,
                next_key,
            } => {
                if matches!(order, ArrayOrder::MapKeys) || next_key.is_some() {
                    super::equality_pairs_room(funded, keyed, 1)
                } else {
                    super::equality_pairs_room(funded, items, 1)
                }
            }
        }
    }

    /// Every fallible growth was reserved while the value remained owned by
    /// this sink. Moving a completed container into its parent cannot fail.
    fn push_ready(&mut self, value: Enc) {
        match self.stack.last_mut() {
            Some(Frame::Object { members, name, .. }) => {
                let name = name
                    .take()
                    .expect("the private projection names every object value");
                members.push((name, value));
            }
            Some(Frame::Array {
                items,
                order,
                keyed,
                next_key,
            }) => {
                if let Some(bytes) = next_key.take() {
                    keyed.push((bytes, value));
                } else if matches!(order, ArrayOrder::MapKeys) {
                    keyed.push((map_key_bytes(&value), value));
                } else {
                    items.push(value);
                }
            }
            None => {
                assert!(self.root.is_none(), "the private projection emits one root");
                self.root = Some(value);
            }
        }
    }

    fn push(&mut self, value: Enc) -> Result<(), ModelKeyError> {
        self.ready_push(self.stack.len().checked_sub(1))?;
        self.push_ready(value);
        Ok(())
    }

    fn push_named(&mut self, (bytes, value): (Vec<u8>, Enc)) -> Result<(), ModelKeyError> {
        let Some(Frame::Object {
            name: Some("key"),
            key_bytes,
            ..
        }) = self.stack.last_mut()
        else {
            panic!("the private projection emits cached names only as map keys");
        };
        *key_bytes = Some(bytes);
        self.push(value)
    }

    fn finish(mut self) -> Enc {
        assert!(
            self.funded.is_none(),
            "the funded output remains borrowed until cleanup"
        );
        assert!(
            self.stack.is_empty(),
            "the private projection closes every container"
        );
        self.root
            .take()
            .expect("the private projection emits a root")
    }

    fn text_copy(&self, value: &str) -> Result<String, ModelKeyError> {
        if let Some(funded) = self.funded {
            funded.admission().reserve(value.len())?;
        }
        let mut text = String::new();
        text.try_reserve_exact(value.len())
            .map_err(|_| EncodingRefusal::Allocation {
                requested: value.len(),
            })?;
        text.push_str(value);
        Ok(text)
    }

    fn display(&self, value: impl std::fmt::Display) -> Result<String, ModelKeyError> {
        match self.funded {
            Some(funded) => funded.admission().display(value),
            None => Ok(value.to_string()),
        }
    }

    fn integer_text(&self, value: &Integer) -> Result<String, ModelKeyError> {
        let (bounds, storage) = self.kernel();
        let text = value.to_decimal_text(bounds, storage)?;
        self.text_copy(&text)
    }

    fn identity_text(
        &self,
        what: &'static str,
        project: impl FnOnce(
            filament_semantic_value::identity_limits::IdentityLimits,
            &KeyBounds<'_>,
        ) -> Result<String, ModelKeyError>,
    ) -> Result<Enc, ModelKeyError> {
        let funded = self
            .funded
            .expect("only the funded scalar requests this projection");
        match project(funded.identity()?, funded.route()) {
            Ok(text) => Ok(Enc::Str(text)),
            Err(
                ModelKeyError::Unsupported(_)
                | ModelKeyError::Encoding(EncodingRefusal::Limit(_) | EncodingRefusal::NoEncoding(_)),
            ) => Ok(Enc::Unencodable(what)),
            Err(error) => Err(error),
        }
    }
}

impl Drop for Retained<'_, '_> {
    fn drop(&mut self) {
        if self.funded.is_none() {
            return;
        }
        // Every slot was reserved before its actual node existed. The empty
        // worklist retains that exact allocated cleanup capacity.
        if let Some(root) = self.root.take() {
            self.cleanup.push(root)
        }
        for frame in self.stack.drain(..) {
            match frame {
                Frame::Object { members, .. } => {
                    for (_, value) in members {
                        self.cleanup.push(value)
                    }
                }
                Frame::Array { items, keyed, .. } => {
                    self.cleanup.extend(items);
                    for (_, value) in keyed {
                        self.cleanup.push(value)
                    }
                }
            }
        }
        while let Some(mut value) = self.cleanup.pop() {
            fsl_eval_kernel::take_children(&mut value, &mut self.cleanup);
        }
    }
}

#[ix_trace_rs::string_edge]
fn map_key_bytes(value: &Enc) -> Vec<u8> {
    let Enc::Object(members) = value else {
        panic!("the private projection emits map-entry objects");
    };
    let (_, key) = members
        .iter()
        .find(|(name, _)| *name == "key")
        .expect("the private projection supplies each map entry's key");
    super::Canonicalizer::default()
        .to_vec(key, Limits::new(u64::MAX))
        .unwrap_or_default()
}

impl ValueSink for Retained<'_, '_> {
    #[implements("FR-120-AC-4")]
    fn empty_map(&mut self) -> Result<(), Self::Error> {
        project_empty_map(self)
    }
    fn reference(&mut self, value: &ObjectReference) -> Result<(), Self::Error> {
        project_reference(self, value)
    }
    fn pending<T>(&mut self, stack: &mut Vec<T>, task: T) -> Result<(), Self::Error> {
        super::equality_pairs_room(self.funded, stack, 1)?;
        stack.push(task);
        Ok(())
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        super::equality_poll(self.funded)
    }
    fn wants_sort_keys(&self) -> bool {
        self.funded.is_some()
    }
    fn sort_key(&mut self, source: &Value, normalize_decimal: bool) -> Result<(), Self::Error> {
        let funded = self
            .funded
            .expect("only funded retained projection requests sort keys");
        let bytes = match super::bounded::value_bytes_normalized(
            source,
            Typing::none(),
            funded.identity()?,
            funded.route(),
            normalize_decimal,
        ) {
            Ok(bytes) => bytes,
            // The original key writer's unencodable result sorts first.
            Err(
                ModelKeyError::Unsupported(_)
                | ModelKeyError::Encoding(EncodingRefusal::NoEncoding(_)),
            ) => Vec::new(),
            Err(error) => return Err(error),
        };
        match self
            .stack
            .last_mut()
            .expect("the original sorted container exists")
        {
            Frame::Object { key_bytes, .. } => *key_bytes = Some(bytes),
            Frame::Array { next_key, .. } => *next_key = Some(bytes),
        }
        Ok(())
    }

    fn scalar(&mut self, source: Scalar<'_>) -> Result<(), Self::Error> {
        self.reserve_node()?;
        let value = match source {
            Scalar::Null => Enc::Null,
            Scalar::Boolean(value) => Enc::Bool(value),
            Scalar::Text(value) => Enc::Str(self.text_copy(value)?),
            Scalar::Bytes(value) => Enc::Str(self.display(HexBytes(value))?),
            Scalar::Integer(value) => Enc::Str(self.integer_text(value)?),
            Scalar::Hex { bits, digits } => Enc::Str(self.display(HexBits(bits, digits))?),
            Scalar::Scale(value) => Enc::Str(self.display(value)?),
            Scalar::Uuid(value) => Enc::Str(self.display(value)?),
            Scalar::Timestamp(value) => Enc::Str(self.display(value)?),
            // A node or an effective identity shares its immutable tree.
            Scalar::Node(value) => Enc::Node(value.clone()),
            Scalar::Effective(value) => Enc::Effective(value.clone()),
            Scalar::Declaration(value) => {
                if self.funded.is_some() {
                    self.identity_text("a declaration identity", |identity, ctx| {
                        super::bounded::declaration_text(value, identity, ctx)
                    })?
                } else {
                    value
                        .text(Limits::new(super::super::identity_limits().input_bytes))
                        .map_or(Enc::Unencodable("a declaration identity"), Enc::Str)
                }
            }
            Scalar::DeclarationKey(value) => Enc::Declaration(DeclarationKey {
                package: self.text_copy(&value.package)?,
                node: self.text_copy(&value.node)?,
            }),
            Scalar::DeclarationNode(value) => {
                let record = match self.funded {
                    Some(funded) => DeclarationRecord::of_node_with_work(value, &mut || {
                        funded.admission().poll()
                    })?,
                    None => DeclarationRecord::of_node(value),
                };
                match record {
                    Some(record) if self.funded.is_some() => self
                        .identity_text("a declaration identity", |identity, ctx| {
                            super::bounded::declaration_text(record, identity, ctx)
                        })?,
                    Some(record) => record
                        .text(Limits::new(super::super::identity_limits().input_bytes))
                        .map_or(Enc::Unencodable("a declaration identity"), Enc::Str),
                    None => Enc::Unencodable("a declaration identity"),
                }
            }
            Scalar::ModelReference {
                model,
                object_type,
                object,
                names,
            } => {
                let (bounds, storage) = self.kernel();
                match names
                    .reference(model, object_type, object, bounds, storage)
                    .map_err(ModelKeyError::Stopped)?
                {
                    Some(named) => return self.push_named(named),
                    None => Enc::Unencodable("an object whose reference does not resolve"),
                }
            }
            Scalar::PopulationName { population, names } => {
                return self.push_named(names.population(population))
            }
            Scalar::UnitText(value) => {
                if self.funded.is_some() {
                    self.identity_text("a unit identity", |identity, ctx| {
                        super::bounded::unit_text(value, identity, ctx)
                    })?
                } else {
                    super::unit_enc(value)
                }
            }
            Scalar::Replacement(value) => value,
            Scalar::Unencodable(what) => Enc::Unencodable(what),
        };
        self.push(value)
    }

    fn begin_array(&mut self, order: ArrayOrder) -> Result<(), Self::Error> {
        self.reserve_node()?;
        super::equality_pairs_room(self.funded, &mut self.stack, 1)?;
        self.stack.push(Frame::Array {
            items: Vec::new(),
            order,
            keyed: Vec::new(),
            next_key: None,
        });
        Ok(())
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        // Sort while the sink still owns every nested Enc, so any refused
        // comparison or growth uses the already reserved cleanup capacity.
        let funded = self.funded;
        let Some(Frame::Array {
            items,
            order,
            keyed,
            ..
        }) = self.stack.last_mut()
        else {
            panic!("the private projection closes an array");
        };
        if let Some(funded) = funded {
            // A selected clock collection orders completed records with
            // their shapes. The source Value alone has no such sort key.
            if matches!(order, ArrayOrder::CanonicalBytes) && !items.is_empty() {
                let identity = funded.identity()?;
                let mut keys = Vec::new();
                super::equality_pairs_room(Some(funded), &mut keys, items.len())?;
                for value in items.iter() {
                    keys.push(super::bounded::projected_order_bytes(
                        value,
                        identity,
                        funded.route(),
                    )?);
                }
                super::equality_pairs_room(Some(funded), keyed, items.len())?;
                keyed.extend(keys.into_iter().zip(items.drain(..)));
            }
            if matches!(order, ArrayOrder::CanonicalBytes | ArrayOrder::MapKeys) {
                for index in 1..keyed.len() {
                    let mut position = index;
                    while position > 0 {
                        let order = super::compare_bytes(
                            Some(funded),
                            &keyed[position - 1].0,
                            &keyed[position].0,
                        )?;
                        if !order.is_gt() {
                            break;
                        }
                        keyed.swap(position - 1, position);
                        position -= 1;
                    }
                }
                super::equality_pairs_room(Some(funded), items, keyed.len())?;
                for (_, value) in keyed.drain(..) {
                    items.push(value)
                }
            }
        } else if matches!(order, ArrayOrder::CanonicalBytes) {
            items.sort_by_cached_key(|value| {
                filament_canonical::to_vec(value, Limits::new(u64::MAX)).unwrap_or_default()
            });
        } else if matches!(order, ArrayOrder::MapKeys) {
            keyed.sort_by(|left, right| left.0.cmp(&right.0));
            *items = std::mem::take(keyed)
                .into_iter()
                .map(|(_, value)| value)
                .collect();
        }
        self.ready_push(self.stack.len().checked_sub(2))?;
        let Some(Frame::Array { items, .. }) = self.stack.pop() else {
            unreachable!("the original array frame was checked")
        };
        self.push_ready(Enc::Array(items));
        Ok(())
    }

    fn composite<'t>(
        &mut self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error> {
        let (bounds, storage) = self.kernel();
        Ok(types.composite(key, bounds, storage)?)
    }

    fn enum_member<'t>(
        &mut self,
        members: &'t EnumMemberIndex,
        value: &VariantId,
    ) -> Result<Option<&'t EnumValue>, Self::Error> {
        let (bounds, storage) = self.kernel();
        Ok(members.resolve(value, bounds, storage)?)
    }

    fn variant(
        &mut self,
        owner: &NodeKey,
        case: &str,
        value: &VariantId,
    ) -> Result<bool, Self::Error> {
        Ok(value.case() == case && value.owner() == owner)
    }

    fn fields(
        &mut self,
        model: &StateModel,
        object_type: &DeclarationKey,
    ) -> Result<Option<Vec<StateField>>, Self::Error> {
        let (bounds, storage) = self.kernel();
        match model.fields(object_type, bounds, storage) {
            Ok(fields) => Ok(fields),
            Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                Err(ModelKeyError::from(stop))
            }
            // A field owner with no declaration key is a model fault: the
            // key has no encoding rather than a silently omitted field.
            Err(_) => Err(ModelKeyError::Unsupported(
                "an object type whose field owner has no declaration",
            )),
        }
    }

    fn cached_fields<'t>(
        &mut self,
        fields: &'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        object_type: &DeclarationKey,
    ) -> Result<Option<&'t [StateField]>, Self::Error> {
        Ok(fields.get(object_type).map(|fields| fields.as_slice()))
    }

    fn field<'v>(
        &mut self,
        object: &'v StateObject,
        key: &DeclarationKey,
    ) -> Result<Option<Field<'v>>, Self::Error> {
        Ok(object.fields.get(key).map(|value| Field::Borrowed(value)))
    }

    fn declaration_equal(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        Ok(left == right)
    }

    fn clock_count(&mut self, value: &Integer) -> Result<Option<u64>, Self::Error> {
        Ok(value.to_u64())
    }
}

impl StructuralSink for Retained<'_, '_> {
    type Error = ModelKeyError;
    fn null(&mut self) -> Result<(), Self::Error> {
        self.scalar(Scalar::Null)
    }

    fn begin_object(&mut self) -> Result<(), Self::Error> {
        self.reserve_node()?;
        super::equality_pairs_room(self.funded, &mut self.stack, 1)?;
        self.stack.push(Frame::Object {
            members: Vec::new(),
            name: None,
            key_bytes: None,
        });
        Ok(())
    }

    fn name(&mut self, next: &'static str) -> Result<(), Self::Error> {
        let Some(Frame::Object { name, .. }) = self.stack.last_mut() else {
            panic!("the private projection names members only inside an object");
        };
        assert!(
            name.is_none(),
            "the private projection supplies every named value"
        );
        *name = Some(next);
        Ok(())
    }

    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.ready_push(self.stack.len().checked_sub(2))?;
        let Some(Frame::Object {
            members,
            name: None,
            key_bytes,
        }) = self.stack.pop()
        else {
            panic!("the private projection closes a complete object");
        };
        let value = Enc::Object(members);
        match (key_bytes, self.stack.last_mut()) {
            (
                Some(bytes),
                Some(Frame::Array {
                    order: ArrayOrder::MapKeys,
                    keyed,
                    ..
                }),
            ) => keyed.push((bytes, value)),
            (None, _) => self.push_ready(value),
            (Some(_), _) => panic!("the private projection caches only map-entry keys"),
        }
        Ok(())
    }

    fn text(&mut self, source: &str) -> Result<(), Self::Error> {
        self.scalar(Scalar::Text(source))
    }

    fn node(&mut self, source: &NodeKey) -> Result<(), Self::Error> {
        self.scalar(Scalar::Node(source))
    }

    fn effective(&mut self, source: &EffectiveId) -> Result<(), Self::Error> {
        self.scalar(Scalar::Effective(source))
    }
}

struct InitialProjectionSink<'a, 'w, 'f> {
    retained: Retained<'w, 'f>,
    overrides: &'a InitialOverrides,
    selected: Option<&'a BTreeMap<DeclarationKey, Value>>,
    renaming: &'a InitialRenaming,
}

impl InitialProjectionSink<'_, '_, '_> {
    /// The reference this projection's renaming gives `reference`, built
    /// under the retained bounds; `None` when no renaming applies.
    fn renamed(
        &self,
        reference: &ObjectReference,
    ) -> Result<Option<ObjectReference>, ModelKeyError> {
        let key = reference.object().as_str();
        let Some(identity) = self.renaming.iter().find_map(|(universes, mapping)| {
            if !universes.contains(reference.universe()) {
                return None;
            }
            mapping.get(key)
        }) else {
            return Ok(None);
        };
        let (bounds, storage) = self.retained.kernel();
        let object = filament_exact::ObjectId::construct(identity.clone(), bounds, storage)?;
        Ok(Some(ObjectReference::construct(
            reference.universe().clone(),
            reference.object_type().clone(),
            object,
            bounds,
            storage,
        )?))
    }

    /// Read the projected root while the funded tree stays owned by its
    /// cleanup scope.
    fn inspect<T>(
        &self,
        inspect: impl FnOnce(&Enc) -> Result<T, ModelKeyError>,
    ) -> Result<T, ModelKeyError> {
        assert!(
            self.retained.stack.is_empty(),
            "the private projection closes every container"
        );
        inspect(
            self.retained
                .root
                .as_ref()
                .expect("the private projection emits one root"),
        )
    }
}

impl StructuralSink for InitialProjectionSink<'_, '_, '_> {
    type Error = ModelKeyError;

    fn begin_object(&mut self) -> Result<(), Self::Error> {
        self.retained.begin_object()
    }
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        self.retained.name(name)
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.retained.end_object()
    }
    fn text(&mut self, source: &str) -> Result<(), Self::Error> {
        self.retained.text(source)
    }
    fn node(&mut self, source: &NodeKey) -> Result<(), Self::Error> {
        self.retained.node(source)
    }
    fn effective(&mut self, source: &EffectiveId) -> Result<(), Self::Error> {
        self.retained.effective(source)
    }
    fn null(&mut self) -> Result<(), Self::Error> {
        self.retained.null()
    }
}

impl ValueSink for InitialProjectionSink<'_, '_, '_> {
    #[implements("FR-120-AC-4")]
    fn empty_map(&mut self) -> Result<(), Self::Error> {
        project_empty_map(self)
    }
    fn pending<T>(&mut self, stack: &mut Vec<T>, task: T) -> Result<(), Self::Error> {
        self.retained.pending(stack, task)
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.retained.visit()
    }
    fn reference(&mut self, value: &ObjectReference) -> Result<(), Self::Error> {
        self.retained
            .reference(&self.renamed(value)?.unwrap_or_else(|| value.clone()))
    }
    fn scalar(&mut self, source: Scalar<'_>) -> Result<(), Self::Error> {
        match source {
            Scalar::ModelReference {
                model,
                object_type,
                object,
                names,
            } => {
                let (bounds, storage) = self.retained.kernel();
                let resolved = match model.object_reference(object_type, object, bounds, storage) {
                    Ok(reference) => Some(reference),
                    Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stop)) => {
                        return Err(ModelKeyError::from(stop))
                    }
                    // An unresolved reference writes as the retained sink
                    // writes it: unencodable.
                    Err(_) => None,
                };
                if let Some(reference) = resolved {
                    if let Some(renamed) = self.renamed(&reference)? {
                        return self.retained.scalar(Scalar::ModelReference {
                            model,
                            object_type,
                            object: renamed.object().as_str(),
                            names,
                        });
                    }
                }
                self.retained.scalar(Scalar::ModelReference {
                    model,
                    object_type,
                    object,
                    names,
                })
            }
            source => self.retained.scalar(source),
        }
    }
    fn begin_array(&mut self, order: ArrayOrder) -> Result<(), Self::Error> {
        self.retained.begin_array(order)
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        self.retained.end_array()
    }
    fn composite<'t>(
        &mut self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error> {
        self.retained.composite(types, key)
    }
    fn enum_member<'t>(
        &mut self,
        members: &'t EnumMemberIndex,
        value: &VariantId,
    ) -> Result<Option<&'t EnumValue>, Self::Error> {
        self.retained.enum_member(members, value)
    }
    fn variant(
        &mut self,
        owner: &NodeKey,
        case: &str,
        value: &VariantId,
    ) -> Result<bool, Self::Error> {
        self.retained.variant(owner, case, value)
    }
    fn fields(
        &mut self,
        model: &StateModel,
        object_type: &DeclarationKey,
    ) -> Result<Option<Vec<StateField>>, Self::Error> {
        self.retained.fields(model, object_type)
    }
    fn cached_fields<'t>(
        &mut self,
        fields: &'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        object_type: &DeclarationKey,
    ) -> Result<Option<&'t [StateField]>, Self::Error> {
        self.retained.cached_fields(fields, object_type)
    }
    #[implements("FR-120-AC-37", "FR-126-AC-26")]
    fn select_object(&mut self, population: &DeclarationKey, key: &str) {
        self.selected = self
            .overrides
            .get(population)
            .and_then(|objects| objects.get(key));
    }
    #[implements("FR-120-AC-37", "FR-126-AC-26")]
    fn field<'v>(
        &mut self,
        object: &'v StateObject,
        key: &DeclarationKey,
    ) -> Result<Option<Field<'v>>, Self::Error> {
        if let Some(value) = self.selected.and_then(|fields| fields.get(key)) {
            let (bounds, storage) = self.retained.kernel();
            let copied = value.checked_copy(bounds, storage)?;
            return Ok(Some(Field::Copied(filament_exact::StorageBox::admitted(
                copied, bounds, storage,
            )?)));
        }
        self.retained.field(object, key)
    }
    fn declaration_equal(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        self.retained.declaration_equal(left, right)
    }
    fn clock_count(&mut self, value: &Integer) -> Result<Option<u64>, Self::Error> {
        self.retained.clock_count(value)
    }
}

struct ReferenceWriter<'w, 's, S: Sink + ?Sized> {
    writer: &'w mut Writer<'s, S>,
}

impl<S: Sink + ?Sized> StructuralSink for ReferenceWriter<'_, '_, S> {
    type Error = Error;
    fn null(&mut self) -> Result<(), Self::Error> {
        self.writer.null()
    }

    fn begin_object(&mut self) -> Result<(), Self::Error> {
        self.writer.begin_object()
    }

    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        self.writer.name(name)
    }

    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.writer.end_object()
    }

    fn text(&mut self, source: &str) -> Result<(), Self::Error> {
        self.writer.string(source)
    }

    fn node(&mut self, source: &NodeKey) -> Result<(), Self::Error> {
        fsl_eval_kernel::encode_node_identity(source, self.writer)
    }

    fn effective(&mut self, source: &EffectiveId) -> Result<(), Self::Error> {
        super::write_effective(self.writer, source)
    }
}

fn retained(project: impl FnOnce(&mut Retained<'_, '_>) -> Result<(), ModelKeyError>) -> Enc {
    let mut sink = Retained::default();
    project(&mut sink).expect("ordinary retained projection has no diagnostic admission");
    sink.finish()
}

/// Execute the same original untyped projection while its temporary tree
/// stays owned by its pre-funded cleanup scope.
pub(super) fn with_untyped_value<T>(
    source: &Value,
    funded: &Funded<'_>,
    inspect: impl FnOnce(&Enc) -> Result<T, ModelKeyError>,
) -> Result<T, ModelKeyError> {
    let mut sink = Retained::funded(funded);
    project_value(&mut sink, source, Typing::none(), None, false)?;
    assert!(
        sink.stack.is_empty(),
        "the private projection closes every container"
    );
    inspect(
        sink.root
            .as_ref()
            .expect("the private projection emits one root"),
    )
}

pub(super) fn value(
    source: &Value,
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
    normalize_decimal: bool,
) -> Enc {
    retained(|sink| project_value(sink, source, typing, Some(placeholder), normalize_decimal))
}

pub(super) fn reference(source: &ObjectReference) -> Enc {
    retained(|sink| project_reference(sink, source))
}

pub(super) fn clock_place(
    object: &ObjectReference,
    field: &DeclarationKey,
    path: &[ClockPlaceStep],
    slots: &[usize],
) -> Enc {
    retained(|sink| project_clock_place(sink, object, field, path, slots))
}

pub(super) fn clock_place_step(step: &ClockPlaceStep, slot: Option<usize>) -> Enc {
    retained(|sink| project_clock_place_step(sink, step, slot))
}

/// The original clock selector's one field/path projection, consumed by the
/// retained legacy sink and the caller-admitted canonical sink alike.
#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(super) fn project_clock_place<S: ValueSink>(
    sink: &mut S,
    object: &ObjectReference,
    field: &DeclarationKey,
    path: &[ClockPlaceStep],
    slots: &[usize],
) -> Result<(), S::Error> {
    sink.visit()?;
    tagged(sink, "clock_place", |sink| {
        sink.name("object")?;
        sink.reference(object)?;
        sink.name("field")?;
        project_declaration(sink, DeclarationRecord::of_key(field))?;
        sink.name("path")?;
        sink.begin_array(ArrayOrder::Retained)?;
        let mut slots = slots.iter();
        for step in path {
            let slot = if matches!(step, ClockPlaceStep::Slot(_)) {
                slots.next().copied()
            } else {
                None
            };
            project_clock_place_step(sink, step, slot)?;
        }
        sink.end_array()
    })
}

#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
fn project_clock_place_step<S: ValueSink>(
    sink: &mut S,
    step: &ClockPlaceStep,
    slot: Option<usize>,
) -> Result<(), S::Error> {
    sink.visit()?;
    match step {
        ClockPlaceStep::Field(name) => tagged(sink, "field", |sink| {
            sink.name("name")?;
            sink.text(name.as_str())
        }),
        ClockPlaceStep::Union(case) => tagged(sink, "union", |sink| {
            sink.name("case")?;
            sink.text(case.as_str())
        }),
        ClockPlaceStep::Slot(_) => tagged(sink, "slot", |sink| {
            sink.name("index")?;
            match slot {
                Some(index) => match u64::try_from(index) {
                    Ok(index) => sink.scalar(Scalar::Integer(&Integer::from(index))),
                    Err(_) => sink.scalar(Scalar::Unencodable("clock selector index")),
                },
                // The legacy retained owner writes an empty index when its
                // internal selector list lacks the required slot.
                None => sink.text(""),
            }
        }),
    }
}

pub(super) fn write_reference<S: Sink + ?Sized>(
    source: &ObjectReference,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    project_reference(&mut ReferenceWriter { writer }, source)
}

pub(super) fn unit_identity(source: &UnitId) -> Enc {
    retained(|sink| project_unit(sink, source))
}

pub(super) fn population_name(source: &DeclarationKey) -> Enc {
    retained(|sink| project_population(sink, source))
}

pub(super) fn sorted_map(keyed: Vec<(Vec<u8>, Enc, Enc)>) -> Enc {
    retained(|sink| {
        map(sink, ArrayOrder::Retained, |sink| {
            for (_, key, value) in keyed {
                entry(
                    sink,
                    |sink| sink.scalar(Scalar::Replacement(key)),
                    |sink| sink.scalar(Scalar::Replacement(value)),
                )?;
            }
            Ok(())
        })
    })
}

pub(super) fn semantic(model: &StateModel, state: &ModelState, typing: Typing<'_>) -> Enc {
    retained(|sink| project_semantic(sink, model, state, typing))
}

pub(super) fn object(
    model: &StateModel,
    source: &StateObject,
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
) -> Enc {
    retained(|sink| project_object(sink, model, source, typing, Some(placeholder)))
}

/// Project the initial record of one object under the route `funded` and
/// read it with `inspect` while its tree stays owned by the cleanup scope.
#[implements("FR-120-AC-37", "FR-126-AC-26")]
pub(super) fn with_initial_object<T>(
    source: (&StateModel, &StateObject),
    identity: (&DeclarationKey, &str),
    typing: Typing<'_>,
    placeholder: &Placeholder<'_>,
    (overrides, renaming): (&InitialOverrides, &InitialRenaming),
    funded: &Funded<'_>,
    inspect: impl FnOnce(&Enc) -> Result<T, ModelKeyError>,
) -> Result<T, ModelKeyError> {
    let (model, source) = source;
    let mut sink = InitialProjectionSink {
        retained: Retained::funded(funded),
        overrides,
        selected: None,
        renaming,
    };
    sink.select_object(identity.0, identity.1);
    project_object(&mut sink, model, source, typing, Some(placeholder))?;
    sink.inspect(inspect)
}

pub(super) fn model_state(model: &StateModel, state: &ModelState, typing: Typing<'_>) -> Enc {
    retained(|sink| project_model_state(sink, model, state, typing))
}

/// Project the initial model state under the route `funded` and read it with
/// `inspect` while its tree stays owned by the cleanup scope.
#[implements("FR-120-AC-37", "FR-126-AC-26")]
pub(super) fn with_initial_model_state<T>(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    (overrides, renaming): (&InitialOverrides, &InitialRenaming),
    funded: &Funded<'_>,
    inspect: impl FnOnce(&Enc) -> Result<T, ModelKeyError>,
) -> Result<T, ModelKeyError> {
    let mut sink = InitialProjectionSink {
        retained: Retained::funded(funded),
        overrides,
        selected: None,
        renaming,
    };
    project_model_state(&mut sink, model, state, typing)?;
    sink.inspect(inspect)
}

fn tagged<S: StructuralSink>(
    sink: &mut S,
    tag: &str,
    fields: impl FnOnce(&mut S) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    sink.begin_object()?;
    fields(sink)?;
    sink.name("type")?;
    sink.text(tag)?;
    sink.end_object()
}

fn map<S: ValueSink>(
    sink: &mut S,
    order: ArrayOrder,
    entries: impl FnOnce(&mut S) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    tagged(sink, "map", |sink| {
        sink.name("entries")?;
        sink.begin_array(order)?;
        entries(sink)?;
        sink.end_array()
    })
}

/// The schema's fixed empty map; independent of all model state and custody.
#[implements("FR-120-AC-4")]
pub(super) fn project_empty_map<S: ValueSink>(sink: &mut S) -> Result<(), S::Error> {
    map(sink, ArrayOrder::Retained, |_| Ok(()))
}

fn entry<S: ValueSink>(
    sink: &mut S,
    key: impl FnOnce(&mut S) -> Result<(), S::Error>,
    value: impl FnOnce(&mut S) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    sink.begin_object()?;
    sink.name("key")?;
    key(sink)?;
    sink.name("value")?;
    value(sink)?;
    sink.end_object()
}

pub(super) fn project_population<S: ValueSink>(
    sink: &mut S,
    source: &DeclarationKey,
) -> Result<(), S::Error> {
    tagged(sink, "text", |sink| {
        sink.name("value")?;
        sink.scalar(Scalar::DeclarationKey(source))
    })
}

#[implements("FR-120-AC-4")]
pub(super) fn project_semantic<S: ValueSink>(
    sink: &mut S,
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
) -> Result<(), S::Error> {
    let fresh = KeyNames::default();
    let names = typing.names.unwrap_or(&fresh);
    map(sink, ArrayOrder::MapKeys, |sink| {
        for (population, objects) in &state.populations {
            sink.visit()?;
            entry(
                sink,
                |sink| sink.scalar(Scalar::PopulationName { population, names }),
                |sink| {
                    map(sink, ArrayOrder::MapKeys, |sink| {
                        for (key, object) in objects.iter() {
                            sink.visit()?;
                            entry(
                                sink,
                                |sink| {
                                    sink.scalar(Scalar::ModelReference {
                                        model,
                                        object_type: &object.type_identity,
                                        object: key,
                                        names,
                                    })
                                },
                                |sink| {
                                    sink.select_object(population, key);
                                    project_object(sink, model, object, typing, None)
                                },
                            )?;
                        }
                        Ok(())
                    })
                },
            )?;
        }
        if !state.extents.is_empty() {
            entry(
                sink,
                |sink| {
                    tagged(sink, "text", |sink| {
                        sink.name("value")?;
                        sink.text("relationships")
                    })
                },
                |sink| project_extents(sink, state),
            )?;
        }
        Ok(())
    })
}

fn project_extents<S: ValueSink>(sink: &mut S, state: &ModelState) -> Result<(), S::Error> {
    map(sink, ArrayOrder::MapKeys, |sink| {
        for extent in &state.extents {
            sink.visit()?;
            entry(
                sink,
                |sink| project_population(sink, &extent.relationship),
                |sink| {
                    sink.begin_object()?;
                    sink.name("complete")?;
                    sink.scalar(Scalar::Boolean(extent.complete))?;
                    sink.name("instances")?;
                    sink.begin_array(ArrayOrder::CanonicalBytes)?;
                    for instance in &extent.instances {
                        sink.visit()?;
                        sink.begin_object()?;
                        sink.name("source")?;
                        sink.reference(&instance.source)?;
                        sink.name("target")?;
                        sink.reference(&instance.target)?;
                        if instance.positions.source.is_some()
                            || instance.positions.target.is_some()
                        {
                            sink.name("positions")?;
                            sink.begin_object()?;
                            if let Some(position) = instance.positions.source {
                                sink.name("source")?;
                                let position = position.to_string();
                                sink.scalar(Scalar::Text(&position))?;
                            }
                            if let Some(position) = instance.positions.target {
                                sink.name("target")?;
                                let position = position.to_string();
                                sink.scalar(Scalar::Text(&position))?;
                            }
                            sink.end_object()?;
                        }
                        sink.end_object()?;
                    }
                    sink.end_array()?;
                    sink.end_object()
                },
            )?;
        }
        Ok(())
    })
}

fn synthetic_field<S: ValueSink>(
    sink: &mut S,
    object_type: &DeclarationKey,
    field: &StateField,
    typing: Typing<'_>,
) -> Result<bool, S::Error> {
    for (owner, synthetic, _, _) in typing.clock_counts {
        sink.visit()?;
        if sink.declaration_equal(owner, object_type)?
            && sink.declaration_equal(&synthetic.key, &field.key)?
        {
            return Ok(true);
        }
    }
    for (owner, synthetic) in typing.clock_bits {
        sink.visit()?;
        if sink.declaration_equal(owner, object_type)?
            && sink.declaration_equal(&synthetic.key, &field.key)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

#[implements("FR-230-AC-78")]
pub(super) fn project_object<S: ValueSink>(
    sink: &mut S,
    model: &StateModel,
    object: &StateObject,
    typing: Typing<'_>,
    placeholder: Option<&Placeholder<'_>>,
) -> Result<(), S::Error> {
    sink.visit()?;
    let owned = if typing.state_fields.is_none() {
        sink.fields(model, &object.type_identity)?
    } else {
        None
    };
    let fields = match typing.state_fields {
        Some(fields) => sink.cached_fields(fields, &object.type_identity)?,
        None => owned.as_deref(),
    };
    let Some(fields) = fields else {
        return sink.scalar(Scalar::Unencodable("an object of an undeclared type"));
    };
    tagged(sink, "record", |sink| {
        sink.name("name")?;
        sink.scalar(Scalar::DeclarationKey(&object.type_identity))?;
        sink.name("fields")?;
        sink.begin_array(ArrayOrder::Retained)?;
        for field in fields {
            sink.visit()?;
            if typing.state_fields.is_some()
                && synthetic_field(sink, &object.type_identity, field, typing)?
            {
                continue;
            }
            sink.begin_object()?;
            sink.name("name")?;
            sink.text(&field.name)?;
            sink.name("value")?;
            match sink.field(object, &field.key)? {
                Some(value) if has_sized_records(sink, typing, object, field)? => {
                    project_sized_records(sink, &value, typing, object, field, placeholder)?;
                }
                Some(value) => project_value(sink, &value, typing, placeholder, false)?,
                None => sink.scalar(Scalar::Null)?,
            }
            sink.end_object()?;
        }
        for (owner, field, _, _) in typing.clock_counts {
            sink.visit()?;
            if !sink.declaration_equal(owner, &object.type_identity)? {
                continue;
            }
            let Some(value) = sink.field(object, &field.key)? else {
                continue;
            };
            if let Value::Map(map) = &*value {
                sink.begin_object()?;
                sink.name("name")?;
                sink.text(&field.name)?;
                sink.name("value")?;
                project_clock_map(sink, map, typing, placeholder)?;
                sink.end_object()?;
                continue;
            }
            if !matches!(&*value, Value::Integer(_) | Value::Collection(_)) {
                continue;
            }
            sink.begin_object()?;
            sink.name("name")?;
            sink.text(&field.name)?;
            sink.name("value")?;
            tagged(sink, "sequence", |sink| {
                sink.name("elements")?;
                sink.begin_array(ArrayOrder::Retained)?;
                match &*value {
                    Value::Integer(count) => {
                        let count = sink.clock_count(count)?.unwrap_or(0);
                        for _ in 0..count {
                            sink.visit()?;
                            project_clock_shell(sink)?;
                        }
                    }
                    Value::Collection(bits) => {
                        for bit in bits.elements() {
                            sink.visit()?;
                            if let Value::Integer(length) = bit {
                                project_clock_row(sink, length)?;
                                continue;
                            }
                            tagged(sink, "option", |sink| {
                                sink.name("value")?;
                                if matches!(bit, Value::Boolean(true)) {
                                    project_clock_shell(sink)
                                } else {
                                    sink.scalar(Scalar::Null)
                                }
                            })?;
                        }
                    }
                    _ => {}
                }
                sink.end_array()
            })?;
            sink.end_object()?;
        }
        for (owner, field) in typing.clock_bits {
            sink.visit()?;
            if !sink.declaration_equal(owner, &object.type_identity)? {
                continue;
            }
            let present = sink
                .field(object, &field.key)?
                .is_some_and(|value| matches!(&*value, Value::Boolean(true)));
            sink.begin_object()?;
            sink.name("name")?;
            sink.text(&field.name)?;
            sink.name("value")?;
            tagged(sink, "option", |sink| {
                sink.name("value")?;
                if present {
                    project_clock_shell(sink)
                } else {
                    sink.scalar(Scalar::Null)
                }
            })?;
            sink.end_object()?;
        }
        sink.end_array()
    })
}

#[implements("FR-230-AC-78")]
fn project_clock_row<S: ValueSink>(sink: &mut S, length: &Integer) -> Result<(), S::Error> {
    let count = sink.clock_count(length)?.unwrap_or(0);
    tagged(sink, "sequence", |sink| {
        sink.name("elements")?;
        sink.begin_array(ArrayOrder::Retained)?;
        for _ in 0..count {
            sink.visit()?;
            project_clock_shell(sink)?;
        }
        sink.end_array()
    })
}

/// FR-230's present clock shell: a Clock tuple with no data components.
fn project_clock_shell<S: ValueSink>(sink: &mut S) -> Result<(), S::Error> {
    tagged(sink, "tuple", |sink| {
        sink.name("name")?;
        sink.text("Clock")?;
        sink.name("components")?;
        sink.begin_array(ArrayOrder::Retained)?;
        sink.end_array()
    })
}

#[implements("FR-120-AC-4")]
pub(super) fn project_model_state<S: ValueSink>(
    sink: &mut S,
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
) -> Result<(), S::Error> {
    model_state_members(sink, |sink| project_semantic(sink, model, state, typing))
}

fn model_state_members<S: ValueSink>(
    sink: &mut S,
    semantic: impl FnOnce(&mut S) -> Result<(), S::Error>,
) -> Result<(), S::Error> {
    tagged(sink, "simulation-state", |sink| {
        sink.name("semantic")?;
        semantic(sink)?;
        for name in [
            "control",
            "queues",
            "roles",
            "observations",
            "bounds",
            "memory",
        ] {
            sink.name(name)?;
            sink.empty_map()?;
        }
        Ok(())
    })
}

/// Project the same semantic map directly from a finite row. Each field
/// value lives only long enough for the identity sink to consume it.
#[implements("FR-101-AC-2", "FR-1070-AC-1")]
pub(super) fn project_native_packed_state<S: ValueSink<Error = ModelKeyError>>(
    sink: &mut S,
    model: &StateModel,
    typing: Typing<'_>,
    layout: &PackedLayout,
    bytes: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), ModelKeyError> {
    if !(typing.clock_counts.is_empty()
        && typing.clock_bits.is_empty()
        && typing.clock_sizes.is_empty())
    {
        return Err(ModelKeyError::Unsupported("native packed clock state"));
    }
    let invalid = || ModelKeyError::Unsupported("native packed state row");
    let (populations, mut reader) = layout.project(bytes).ok_or_else(invalid)?;
    let fresh = KeyNames::default();
    let names = typing.names.unwrap_or(&fresh);
    model_state_members(sink, |sink| {
        map(sink, ArrayOrder::MapKeys, |sink| {
            for population in populations {
                sink.visit()?;
                entry(
                    sink,
                    |sink| {
                        sink.scalar(Scalar::PopulationName {
                            population: &population.key,
                            names,
                        })
                    },
                    |sink| {
                        map(sink, ArrayOrder::MapKeys, |sink| {
                            for object in &population.objects {
                                let Some((variant, mut payload)) =
                                    object.project(&mut reader).ok_or_else(invalid)?
                                else {
                                    continue;
                                };
                                sink.visit()?;
                                entry(
                                    sink,
                                    |sink| {
                                        sink.scalar(Scalar::ModelReference {
                                            model,
                                            object_type: &variant.identity,
                                            object: &object.key,
                                            names,
                                        })
                                    },
                                    |sink| {
                                        sink.visit()?;
                                        tagged(sink, "record", |sink| {
                                            sink.name("name")?;
                                            sink.scalar(Scalar::DeclarationKey(&variant.identity))?;
                                            sink.name("fields")?;
                                            sink.begin_array(ArrayOrder::Retained)?;
                                            for field in &variant.fields {
                                                sink.visit()?;
                                                sink.begin_object()?;
                                                sink.name("name")?;
                                                sink.text(&field.name)?;
                                                sink.name("value")?;
                                                match field
                                                    .read_projected(&mut payload, bounds, storage)?
                                                    .ok_or_else(invalid)?
                                                {
                                                    Some(value) => project_value(
                                                        sink, &value, typing, None, false,
                                                    )?,
                                                    None => sink.scalar(Scalar::Null)?,
                                                }
                                                sink.end_object()?;
                                            }
                                            if !payload.exhausted() {
                                                return Err(invalid());
                                            }
                                            sink.end_array()
                                        })
                                    },
                                )?;
                            }
                            Ok(())
                        })
                    },
                )?;
            }
            if !reader.exhausted() {
                return Err(invalid());
            }
            Ok(())
        })
    })
}

/// The declaration node and case of the enumeration member `value` among
/// `typing`'s model variant types and source `enum` declarations; `None`
/// when neither declares it.
fn enum_member<'t, S: ValueSink>(
    sink: &mut S,
    typing: Typing<'t>,
    value: &VariantId,
) -> Result<Option<(NodeKey, &'t str)>, S::Error> {
    for declared in typing.variants {
        sink.visit()?;
        for case in declared.cases() {
            if sink.variant(declared.node(), case.name(), value)? {
                return Ok(Some((declared.node().clone(), case.name())));
            }
        }
    }
    for binding in typing.enums {
        sink.visit()?;
        let owner = binding.declaration();
        for member in binding.members() {
            let case = member.case();
            if sink.variant(owner, case, value)? {
                return Ok(Some((owner.clone(), case)));
            }
        }
    }
    if let Some(members) = typing.enum_members {
        if let Some(member) = sink.enum_member(members, value)? {
            sink.visit()?;
            return Ok(Some((member.declaration(), member.case())));
        }
    }
    Ok(None)
}

fn declaration<S: ValueSink>(sink: &mut S, key: &NodeKey) -> Result<(), S::Error> {
    sink.scalar(Scalar::DeclarationNode(key))
}

pub(super) fn project_effective<S: StructuralSink>(
    sink: &mut S,
    id: &EffectiveId,
) -> Result<(), S::Error> {
    let chain = id.owner_chain();
    for original in chain.iter().rev() {
        sink.begin_object()?;
        sink.name("original")?;
        sink.begin_object()?;
        sink.name("node")?;
        sink.text(original.node())?;
        sink.name("package")?;
        sink.text(original.package())?;
        sink.end_object()?;
        sink.name("owner_effective_type")?;
    }
    // Structural encoders need a null event for the root owner.
    sink.null()?;
    for _ in chain {
        sink.end_object()?;
    }
    Ok(())
}

pub(super) fn write_effective<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    id: &EffectiveId,
) -> Result<(), Error> {
    project_effective(&mut ReferenceWriter { writer }, id)
}

pub(super) fn project_declaration<S: StructuralSink>(
    sink: &mut S,
    key: DeclarationRecord<'_>,
) -> Result<(), S::Error> {
    sink.begin_object()?;
    for (name, value) in super::declaration_members(key) {
        sink.name(name)?;
        sink.text(value)?;
    }
    sink.end_object()
}
pub(super) fn write_declaration<S: Sink + ?Sized>(
    writer: &mut Writer<'_, S>,
    key: DeclarationRecord<'_>,
) -> Result<(), Error> {
    project_declaration(&mut ReferenceWriter { writer }, key)
}

pub(super) fn project_reference<S: StructuralSink>(
    sink: &mut S,
    source: &ObjectReference,
) -> Result<(), S::Error> {
    project_reference_parts(
        sink,
        |sink| sink.node(source.universe().root_type()),
        source.object_type(),
        source.object().as_str(),
    )
}

/// Both an admitted reference and a borrowed model-universe view use these
/// fields; the sink owns admission and emission of the universe itself.
#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(super) fn project_reference_parts<S: StructuralSink>(
    sink: &mut S,
    universe: impl FnOnce(&mut S) -> Result<(), S::Error>,
    object_type: &EffectiveId,
    identity: &str,
) -> Result<(), S::Error> {
    // RFC 8785 member order (`identity`, `object_type`, `type`, `universe`): the
    // streaming certificate writer is in-order, so the tag cannot trail.
    sink.begin_object()?;
    sink.name("identity")?;
    sink.text(identity)?;
    sink.name("object_type")?;
    sink.effective(object_type)?;
    sink.name("type")?;
    sink.text("reference")?;
    sink.name("universe")?;
    universe(sink)?;
    sink.end_object()
}

#[implements("FR-120-AC-16")]
pub(super) fn project_unit<S: ValueSink>(sink: &mut S, source: &UnitId) -> Result<(), S::Error> {
    sink.begin_object()?;
    if let Some(node) = source.declared_key() {
        sink.name("declared")?;
        sink.scalar(Scalar::Node(node))?;
    } else {
        sink.name("terms")?;
        sink.begin_array(ArrayOrder::Retained)?;
        for (node, exponent) in source.compound_terms().unwrap_or_default() {
            sink.visit()?;
            sink.begin_object()?;
            sink.name("unit")?;
            sink.scalar(Scalar::Node(node))?;
            sink.name("exponent")?;
            sink.scalar(Scalar::Integer(exponent))?;
            sink.end_object()?;
        }
        sink.end_array()?;
    }
    sink.end_object()
}

enum ValueTask<'a> {
    Value(&'a Value, bool),
    SortKey(&'a Value, bool),
    Scalar(Scalar<'a>),
    Name(&'static str),
    BeginObject,
    EndObject,
    BeginArray(ArrayOrder),
    EndArray,
}
fn pending_slot<'a>(value: &'a FieldValue, normalize: bool) -> ValueTask<'a> {
    match value {
        FieldValue::Present(value) => ValueTask::Value(value, normalize),
        FieldValue::Absent | FieldValue::Null => ValueTask::Scalar(Scalar::Null),
    }
}

#[implements("FR-120-AC-16")]
pub(super) fn project_value<'a, S: ValueSink>(
    sink: &mut S,
    value: &'a Value,
    typing: Typing<'a>,
    placeholder: Option<&Placeholder<'_>>,
    normalize_decimal: bool,
) -> Result<(), S::Error> {
    let mut pending = Vec::new();
    sink.pending(&mut pending, ValueTask::Value(value, normalize_decimal))?;
    while let Some(task) = pending.pop() {
        if let ValueTask::Value(Value::Reference(reference), _) = &task {
            match placeholder.and_then(|replace| replace(reference)) {
                Some(value) => {
                    sink.visit()?;
                    sink.scalar(Scalar::Replacement(value))?;
                }
                None => sink.reference(reference)?,
            }
            continue;
        }
        sink.visit()?;
        let (value, normalize_decimal) = match task {
            ValueTask::Value(value, normalize) => (value, normalize),
            ValueTask::SortKey(value, normalize) => {
                sink.sort_key(value, normalize)?;
                continue;
            }
            ValueTask::Scalar(value) => {
                sink.scalar(value)?;
                continue;
            }
            ValueTask::Name(name) => {
                sink.name(name)?;
                continue;
            }
            ValueTask::BeginObject => {
                sink.begin_object()?;
                continue;
            }
            ValueTask::EndObject => {
                sink.end_object()?;
                continue;
            }
            ValueTask::BeginArray(order) => {
                sink.begin_array(order)?;
                continue;
            }
            ValueTask::EndArray => {
                sink.end_array()?;
                continue;
            }
        };
        match value {
            Value::Boolean(value) => tagged(sink, "boolean", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Boolean(*value))
            }),
            Value::Integer(value) => tagged(sink, "integer", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Integer(value))
            }),
            Value::Rational(value) => tagged(sink, "rational", |sink| {
                sink.name("numerator")?;
                sink.scalar(Scalar::Integer(value.numerator()))?;
                sink.name("denominator")?;
                sink.scalar(Scalar::Integer(value.denominator()))
            }),
            Value::Quantity(value) => tagged(sink, "rational", |sink| {
                sink.name("numerator")?;
                sink.scalar(Scalar::Integer(value.magnitude().numerator()))?;
                sink.name("denominator")?;
                sink.scalar(Scalar::Integer(value.magnitude().denominator()))?;
                sink.name("unit")?;
                sink.scalar(Scalar::UnitText(value.unit()))
            }),
            Value::Float(value) => {
                let (tag, digits) = match value.width() {
                    IeeeWidth::Binary32 => ("float32", 8),
                    IeeeWidth::Binary64 => ("float64", 16),
                };
                tagged(sink, tag, |sink| {
                    sink.name("bits")?;
                    sink.scalar(Scalar::Hex {
                        bits: value.bits(),
                        digits,
                    })
                })
            }
            Value::Text(value) => tagged(sink, "text", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Text(value.retained()))
            }),
            Value::Bytes(value) => tagged(sink, "bytes", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Bytes(value))
            }),
            Value::JsonObject(value) => tagged(sink, "json_object", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Text(value.canonical_text()))
            }),
            Value::String(value) => tagged(sink, "string", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Text(value.as_str()))
            }),
            Value::Option(value) => {
                sink.pending(&mut pending, ValueTask::EndObject)?;
                sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text("option")))?;
                sink.pending(&mut pending, ValueTask::Name("type"))?;
                sink.pending(
                    &mut pending,
                    value
                        .payload()
                        .map_or(ValueTask::Scalar(Scalar::Null), |value| {
                            ValueTask::Value(value, normalize_decimal)
                        }),
                )?;
                sink.pending(&mut pending, ValueTask::Name("value"))?;
                sink.pending(&mut pending, ValueTask::BeginObject)?;
                Ok(())
            }
            Value::Map(value) => {
                sink.pending(&mut pending, ValueTask::EndObject)?;
                sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text("map")))?;
                sink.pending(&mut pending, ValueTask::Name("type"))?;
                sink.pending(&mut pending, ValueTask::EndArray)?;
                for (key, value) in value.entries().iter().rev() {
                    sink.pending(&mut pending, ValueTask::EndObject)?;
                    sink.pending(&mut pending, ValueTask::Value(value, normalize_decimal))?;
                    sink.pending(&mut pending, ValueTask::Name("value"))?;
                    // FSpec FR-650 retains a normalized Decimal key and sorts
                    // entries by the RFC 8785 bytes of the key's run form.
                    sink.pending(&mut pending, ValueTask::Value(key, true))?;
                    sink.pending(&mut pending, ValueTask::Name("key"))?;
                    if sink.wants_sort_keys() {
                        sink.pending(&mut pending, ValueTask::SortKey(key, true))?;
                    }
                    sink.pending(&mut pending, ValueTask::BeginObject)?;
                }
                sink.pending(&mut pending, ValueTask::BeginArray(ArrayOrder::MapKeys))?;
                sink.pending(&mut pending, ValueTask::Name("entries"))?;
                sink.pending(&mut pending, ValueTask::BeginObject)?;
                Ok(())
            }
            Value::Collection(value) => {
                let (tag, order) = collection_order(value.collection_type().kind());
                let normalize_elements =
                    normalize_decimal || matches!(order, ArrayOrder::CanonicalBytes);
                sink.pending(&mut pending, ValueTask::EndObject)?;
                sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text(tag)))?;
                sink.pending(&mut pending, ValueTask::Name("type"))?;
                sink.pending(&mut pending, ValueTask::EndArray)?;
                for value in value.elements().iter().rev() {
                    sink.pending(&mut pending, ValueTask::Value(value, normalize_elements))?;
                    if sink.wants_sort_keys() && matches!(order, ArrayOrder::CanonicalBytes) {
                        sink.pending(&mut pending, ValueTask::SortKey(value, normalize_elements))?;
                    }
                }
                sink.pending(&mut pending, ValueTask::BeginArray(order))?;
                sink.pending(&mut pending, ValueTask::Name("elements"))?;
                sink.pending(&mut pending, ValueTask::BeginObject)?;
                Ok(())
            }

            Value::Reference(value) => match placeholder.and_then(|replace| replace(value)) {
                Some(value) => sink.scalar(Scalar::Replacement(value)),
                None => project_reference(sink, value),
            },
            Value::Decimal(value) => {
                let value = if normalize_decimal {
                    value.normalized()
                } else {
                    value.representation()
                };
                tagged(sink, "decimal", |sink| {
                    sink.name("coefficient")?;
                    sink.scalar(Scalar::Integer(value.coefficient()))?;
                    sink.name("scale")?;
                    sink.scalar(Scalar::Scale(value.scale()))
                })
            }
            Value::ClockReference(value) => tagged(sink, "clock_reference", |sink| {
                sink.name("place_id")?;
                sink.scalar(Scalar::Text(value.text()))
            }),
            Value::Uuid(value) => tagged(sink, "uuid", |sink| {
                sink.name("value")?;
                sink.scalar(Scalar::Uuid(value))
            }),
            Value::Timestamp(value) => tagged(sink, "timestamp", |sink| {
                sink.name("nanoseconds")?;
                sink.scalar(Scalar::Timestamp(value))
            }),
            Value::Enum(value) => match enum_member(sink, typing, value.variant())? {
                Some((declared, case)) => tagged(sink, "enum", |sink| {
                    sink.name("name")?;
                    declaration(sink, &declared)?;
                    sink.name("member")?;
                    sink.scalar(Scalar::Text(case))
                }),
                None => sink.scalar(Scalar::Unencodable("an undeclared enum value")),
            },
            Value::Population(_) => sink.scalar(Scalar::Unencodable("a population value")),
            Value::UnavailableSequenceOccurrence => {
                sink.scalar(Scalar::Unencodable("an unavailable sequence occurrence"))
            }
            Value::Composite(value) => {
                match match typing.types {
                    Some(types) => sink.composite(types, value.declaration())?,
                    None => None,
                }
                .map(CompositeDeclaration::shape)
                {
                    Some(CompositeShape::Record(fields)) if fields.len() == value.slots().len() => {
                        sink.pending(&mut pending, ValueTask::EndObject)?;
                        sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text("record")))?;
                        sink.pending(&mut pending, ValueTask::Name("type"))?;
                        sink.pending(&mut pending, ValueTask::EndArray)?;
                        for (field, value) in fields.iter().zip(value.slots()).rev() {
                            sink.pending(&mut pending, ValueTask::EndObject)?;
                            sink.pending(&mut pending, pending_slot(value, normalize_decimal))?;
                            sink.pending(&mut pending, ValueTask::Name("value"))?;
                            sink.pending(
                                &mut pending,
                                ValueTask::Scalar(Scalar::Text(field.name())),
                            )?;
                            sink.pending(&mut pending, ValueTask::Name("name"))?;
                            sink.pending(&mut pending, ValueTask::BeginObject)?;
                        }
                        sink.pending(&mut pending, ValueTask::BeginArray(ArrayOrder::Retained))?;
                        sink.pending(&mut pending, ValueTask::Name("fields"))?;
                        sink.pending(
                            &mut pending,
                            ValueTask::Scalar(Scalar::DeclarationNode(value.declaration())),
                        )?;
                        sink.pending(&mut pending, ValueTask::Name("name"))?;
                        sink.pending(&mut pending, ValueTask::BeginObject)?;
                        Ok(())
                    }
                    Some(CompositeShape::Tuple(_)) => {
                        sink.pending(&mut pending, ValueTask::EndObject)?;
                        sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text("tuple")))?;
                        sink.pending(&mut pending, ValueTask::Name("type"))?;
                        sink.pending(&mut pending, ValueTask::EndArray)?;
                        for value in value.slots().iter().rev() {
                            sink.pending(&mut pending, pending_slot(value, normalize_decimal))?;
                        }
                        sink.pending(&mut pending, ValueTask::BeginArray(ArrayOrder::Retained))?;
                        sink.pending(&mut pending, ValueTask::Name("components"))?;
                        sink.pending(
                            &mut pending,
                            ValueTask::Scalar(Scalar::DeclarationNode(value.declaration())),
                        )?;
                        sink.pending(&mut pending, ValueTask::Name("name"))?;
                        sink.pending(&mut pending, ValueTask::BeginObject)?;
                        Ok(())
                    }
                    Some(CompositeShape::Record(_)) => sink.scalar(Scalar::Unencodable(
                        "a record whose slots are not its declared fields",
                    )),
                    Some(CompositeShape::Union(_)) | None => {
                        sink.scalar(Scalar::Unencodable(if typing.types.is_some() {
                            "an undeclared record"
                        } else {
                            "a record or tuple value"
                        }))
                    }
                }
            }
            Value::Union(value) => {
                sink.pending(&mut pending, ValueTask::EndObject)?;
                sink.pending(&mut pending, ValueTask::Scalar(Scalar::Text("union")))?;
                sink.pending(&mut pending, ValueTask::Name("type"))?;
                sink.pending(&mut pending, ValueTask::EndArray)?;
                for value in value.payload().iter().rev() {
                    sink.pending(&mut pending, ValueTask::Value(value, normalize_decimal))?;
                }
                sink.pending(&mut pending, ValueTask::BeginArray(ArrayOrder::Retained))?;
                sink.pending(&mut pending, ValueTask::Name("components"))?;
                sink.pending(
                    &mut pending,
                    ValueTask::Scalar(Scalar::Text(value.member().identifier())),
                )?;
                sink.pending(&mut pending, ValueTask::Name("member"))?;
                sink.pending(
                    &mut pending,
                    ValueTask::Scalar(Scalar::DeclarationNode(value.declaration())),
                )?;
                sink.pending(&mut pending, ValueTask::Name("name"))?;
                sink.pending(&mut pending, ValueTask::BeginObject)?;
                Ok(())
            }
        }?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, JsonObject, MapType, ValueType};
    use ix_trace_rs::trace;

    use super::*;

    fn key(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/clock-owner".to_owned(),
            node: node.to_owned(),
        }
    }

    fn field(node: &str) -> StateField {
        StateField {
            key: key(node),
            name: "same visible name".to_owned(),
            value_type: {
                let (bounds, storage) = crate::test_support::context();
                crate::test_support::built(filament_exact::StorageBox::admitted(
                    ValueType::Boolean,
                    &bounds,
                    &storage,
                ))
            },
            optional: false,
        }
    }

    #[trace("FR-106-AC-61", "FSpec-FR-181-AC-22", "FSpec-FR-181-AC-26")]
    #[test]
    fn native_bytes_and_json_use_their_admitted_run_forms() {
        let (bounds, storage) = crate::test_support::context();
        let string = crate::test_support::built(Value::string("ready", &bounds, &storage));
        let string = retained(|sink| project_value(sink, &string, Typing::none(), None, false));
        assert_eq!(
            string,
            Enc::tagged("string", vec![("value", Enc::text("ready"))])
        );

        let bytes = crate::test_support::built(Value::bytes(&[0, 255], &bounds, &storage));
        let bytes = retained(|sink| project_value(sink, &bytes, Typing::none(), None, false));
        assert_eq!(
            bytes,
            Enc::tagged("bytes", vec![("value", Enc::text("00ff"))])
        );

        let json = Value::JsonObject(
            JsonObject::from_json_text("{\"b\":2,\"a\":1}", &bounds, &storage)
                .expect("valid JSON object"),
        );
        let json = retained(|sink| project_value(sink, &json, Typing::none(), None, false));
        assert_eq!(
            json,
            Enc::tagged(
                "json_object",
                vec![("value", Enc::text("{\"a\":1,\"b\":2}"))]
            )
        );
    }

    /// FR-106-AC-61 / FR-650-AC-1: a Map projection orders entries by the
    /// RFC 8785 bytes of each normalized key run form, so integer 10 precedes
    /// integer 9 lexicographically.
    #[trace("FR-106-AC-61")]
    #[test]
    fn map_projection_uses_canonical_run_key_order() {
        let map_type = MapType::new(ValueType::Integer, ValueType::Boolean, None)
            .expect("integer keys are scalar");
        let value = crate::test_support::map(
            map_type,
            vec![
                (Value::Integer(Integer::from(9_i64)), Value::Boolean(false)),
                (Value::Integer(Integer::from(10_i64)), Value::Boolean(true)),
            ],
        )
        .expect("distinct integer keys form a map");

        let projected = retained(|sink| project_value(sink, &value, Typing::none(), None, false));
        assert_eq!(
            projected,
            Enc::tagged(
                "map",
                vec![(
                    "entries",
                    Enc::Array(vec![
                        Enc::Object(vec![
                            (
                                "key",
                                Enc::tagged("integer", vec![("value", Enc::text("10"))]),
                            ),
                            (
                                "value",
                                Enc::tagged("boolean", vec![("value", Enc::Bool(true))]),
                            ),
                        ]),
                        Enc::Object(vec![
                            (
                                "key",
                                Enc::tagged("integer", vec![("value", Enc::text("9"))]),
                            ),
                            (
                                "value",
                                Enc::tagged("boolean", vec![("value", Enc::Bool(false))]),
                            ),
                        ]),
                    ]),
                )],
            )
        );
    }

    #[ix_trace_rs::trace("TC-471", "TC-685", "FR-120-AC-4")]
    #[test]
    fn clock_shell_fields_match_exact_owner_and_declaration_keys() {
        let owner = key("Owner");
        let other = key("Other");
        let count = field("Owner/count");
        let bit = field("Owner/bit");
        let ordinary = field("Owner/ordinary");
        let counts = [(owner.clone(), count.clone(), 0, Some(2))];
        let bits = [(owner.clone(), bit.clone())];
        let typing = Typing::none().with_clock_members(&counts, &bits);
        let mut sink = Retained::default();
        assert!(synthetic_field(&mut sink, &owner, &count, typing).unwrap());
        assert!(synthetic_field(&mut sink, &owner, &bit, typing).unwrap());
        assert!(!synthetic_field(&mut sink, &other, &count, typing).unwrap());
        assert!(!synthetic_field(&mut sink, &other, &bit, typing).unwrap());
        assert!(!synthetic_field(&mut sink, &owner, &ordinary, typing).unwrap());
        assert_eq!(ordinary.name, count.name);
        assert_eq!(ordinary.name, bit.name);
    }

    /// FSpec FR-181-AC-35: two clock references of one object encode as
    /// `{"type":"clock_reference","place_id":<text>}` with their own place
    /// texts and so two distinct canonical keys, ordered by the place text's
    /// UTF-8 bytes, and never as the reference triple.
    #[trace(
        "FSpec-TC-2084",
        "FSpec-FR-181-AC-35",
        "FR-1040-AC-11",
        "FR-1040-AC-12"
    )]
    #[test]
    fn clock_references_encode_as_their_place_id_text() {
        let encode = |value: &Value| {
            retained(|sink| project_value(sink, value, Typing::none(), None, false))
        };
        let x = crate::test_clock_reference::clock_reference_of("x");
        let y = crate::test_clock_reference::clock_reference_of("y");
        let (Value::ClockReference(x_ref), Value::ClockReference(y_ref)) = (&x, &y) else {
            panic!("clock references");
        };
        assert_ne!(x_ref.text(), y_ref.text());
        let (x_enc, y_enc) = (encode(&x), encode(&y));
        assert_eq!(
            x_enc,
            Enc::tagged(
                "clock_reference",
                vec![("place_id", Enc::text(x_ref.text()))]
            )
        );
        let limits = Limits::new(u64::MAX);
        let x_bytes = filament_canonical::to_vec(&x_enc, limits).expect("canonical");
        let y_bytes = filament_canonical::to_vec(&y_enc, limits).expect("canonical");
        assert_ne!(x_bytes, y_bytes);
        assert_eq!(
            x_bytes.cmp(&y_bytes),
            x_ref.text().as_bytes().cmp(y_ref.text().as_bytes())
        );
        let text = String::from_utf8(x_bytes).expect("UTF-8");
        assert!(text.contains("\"place_id\""), "{text}");
        assert!(!text.contains("\"package\""), "{text}");

        // A set holding both orders its elements by the place text's bytes,
        // whichever order they were supplied in.
        assert!(x_ref.text().as_bytes() < y_ref.text().as_bytes());
        let set_of = |elements: Vec<Value>| {
            let set_type = filament_exact::CollectionType::new(
                CollectionKind::Set,
                ValueType::ClockReference,
                None,
            );
            encode(&crate::test_support::collection(set_type, elements))
        };
        let expected = Enc::tagged(
            "set",
            vec![("elements", Enc::Array(vec![x_enc.clone(), y_enc.clone()]))],
        );
        assert_eq!(
            set_of(vec![
                crate::test_support::copy(&y),
                crate::test_support::copy(&x)
            ]),
            expected
        );
        assert_eq!(set_of(vec![x, y]), expected);

        let (Value::ClockReference(x), Value::ClockReference(y)) = (
            crate::test_clock_reference::clock_reference_of("x"),
            crate::test_clock_reference::clock_reference_of("y"),
        ) else {
            panic!("clock references");
        };
        let clock = crate::test_clock_reference::clock_reference_of;
        let map_of = |entries| {
            let map_type = MapType::new(ValueType::ClockReference, ValueType::Boolean, None)
                .expect("clock references are leaf map keys");
            let value = crate::test_support::map(map_type, entries)
                .expect("distinct clock-reference keys form a map");
            encode(&value)
        };
        let xy = map_of(vec![
            (clock("x"), Value::Boolean(false)),
            (clock("y"), Value::Boolean(true)),
        ]);
        let yx = map_of(vec![
            (clock("y"), Value::Boolean(true)),
            (clock("x"), Value::Boolean(false)),
        ]);
        assert_eq!(
            xy, yx,
            "map key order is independent of supplied entry order"
        );

        let state_key = |value: &Enc| {
            crate::simulation::key::canonical_state_key(
                value,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .expect("a typed clock reference has a state key")
        };
        assert_eq!(state_key(&xy), state_key(&yx));
        let set_xy = set_of(vec![clock("x"), clock("y")]);
        let set_yx = set_of(vec![clock("y"), clock("x")]);
        assert_eq!(state_key(&set_xy), state_key(&set_yx));
        let set_x = set_of(vec![clock("x")]);
        assert_ne!(
            state_key(&set_x),
            state_key(&set_xy),
            "adding a distinct place changes the Set state key"
        );
        assert_ne!(
            state_key(&encode(&Value::ClockReference(x))),
            state_key(&encode(&Value::ClockReference(y))),
            "two places have different state keys"
        );
    }
}
