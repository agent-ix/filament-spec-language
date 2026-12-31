// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded construction used by the native domain chooser.
//!
//! Every growth and every kernel operation runs under the route's value limits
//! and builder storage bound. A refusal keeps the kernel's own stop, and the
//! first stop is the one that is reported.

use filament_exact::{
    Bounds, DivisionMember, DivisionProfile, Integer, IntegerArithmetic, IntegerDomain,
    OrderedOperands, OrderingOperator, Outcome, SemanticStop, Stop, StorageBudget, StorageLease,
};
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_foundation::diagnostic::EncodingRefusal;

#[cfg(test)]
pub(in crate::simulation::model) mod tests;

/// Constructs values and identities under the route's bounds and builder
/// storage. It holds the builder bytes of what it constructed until it drops,
/// so the storage bound limits what one construction keeps live.
pub(in crate::simulation::model) struct Values<'a> {
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
    leases: Vec<StorageLease>,
    pub(in crate::simulation::model) stopped: Option<ModelKeyExpansionError>,
}

impl<'a> Values<'a> {
    pub(in crate::simulation::model) fn new(ctx: &'a EvalContext<'_>) -> Self {
        Self {
            bounds: ctx.bounds(),
            storage: ctx.builder(),
            leases: Vec::new(),
            stopped: None,
        }
    }

    /// Construct under `bounds`, reserving from `storage`: a cache owner's
    /// storage when what is built outlives the route.
    pub(in crate::simulation::model) const fn over(
        bounds: &'a Bounds,
        storage: &'a StorageBudget,
    ) -> Self {
        Self {
            bounds,
            storage,
            leases: Vec::new(),
            stopped: None,
        }
    }

    /// The route's value limits and cancellation handle.
    pub(in crate::simulation::model) const fn bounds(&self) -> &'a Bounds {
        self.bounds
    }

    /// The route's builder storage bound.
    pub(in crate::simulation::model) const fn budget(&self) -> &'a StorageBudget {
        self.storage
    }
}

impl Values<'_> {
    /// Keep the first failure and report that the operation did not complete.
    fn fail<T>(&mut self, error: impl Into<ModelKeyExpansionError>) -> Option<T> {
        if self.stopped.is_none() {
            self.stopped = Some(error.into());
        }
        None
    }

    /// Keep the kernel's stop as it arose.
    fn stop<T>(&mut self, stop: Stop) -> Option<T> {
        self.fail(ModelKeyError::from(stop))
    }

    /// The value of a kernel result, or its stop recorded.
    pub(in crate::simulation::model) fn bounded<T>(
        &mut self,
        result: Result<T, Stop>,
    ) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(stop) => self.stop(stop),
        }
    }

    /// The value of a kernel outcome, or its stop recorded.
    pub(in crate::simulation::model) fn completed<T>(&mut self, outcome: Outcome<T>) -> Option<T> {
        match outcome {
            Outcome::Completed(value) => Some(value),
            Outcome::Stopped(stop) => self.stop(stop),
        }
    }

    /// Observe cancellation and the deadline before more work.
    pub(in crate::simulation::model) fn poll(&mut self) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        match self.bounds.poll() {
            Ok(()) => Some(()),
            Err(stop) => self.stop(stop),
        }
    }

    pub(in crate::simulation::model) fn required<T>(
        &mut self,
        value: Option<T>,
    ) -> Result<T, ModelKeyExpansionError> {
        if let Some(error) = self.stopped.take() {
            return Err(error);
        }
        value.ok_or_else(|| {
            ModelKeyExpansionError::Expansion(super::super::walk::stop(super::super::BROKEN))
        })
    }

    /// Reserve `bytes` of builder storage for as long as this construction
    /// lives. The reservations merge into one lease.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn storage(&mut self, bytes: usize) -> Option<()> {
        self.poll()?;
        let Ok(bytes) = u64::try_from(bytes) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        match self.storage.reserve(bytes) {
            Ok(lease) => {
                match self.leases.first_mut() {
                    Some(held) => {
                        if let Err(lease) = held.merge(lease) {
                            self.leases.push(lease);
                        }
                    }
                    None => self.leases.push(lease),
                }
                Some(())
            }
            Err(stop) => self.stop(stop),
        }
    }

    /// Check that a physical request of `requested` bytes fits the builder
    /// bound without keeping it reserved.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn allocation(&mut self, requested: usize) -> Option<()> {
        self.poll()?;
        let Ok(requested) = u64::try_from(requested) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        match self.storage.reserve(requested) {
            Ok(lease) => {
                drop(lease);
                Some(())
            }
            Err(stop) => self.stop(stop),
        }
    }

    /// Admit ready initialized cells immediately before their growth/fill.
    /// A caller with fallible child construction uses push AFTER that child.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn room<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Option<()> {
        self.poll()?;
        let Some(_) = values
            .len()
            .checked_add(additional)
            .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
        else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        if additional == 0 {
            return Some(());
        }
        let Some(initialized) = additional.checked_mul(std::mem::size_of::<T>()) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        self.storage(initialized)?;
        self.capacity_room(values, additional)
    }

    /// Physical capacity only: no future/unwritten output slot is admitted.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn capacity_room<T>(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Option<()> {
        self.poll()?;
        let Some(required) = values.len().checked_add(additional) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        if required <= values.capacity() {
            return Some(());
        }
        let Some(requested) = required.checked_mul(std::mem::size_of::<T>()) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        self.allocation(requested)?;
        if values.try_reserve_exact(additional).is_err() {
            return self.fail(EncodingRefusal::Allocation { requested });
        }
        Some(())
    }

    /// Move an actual ready child into `values` after its slot is admitted.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn push<T>(
        &mut self,
        values: &mut Vec<T>,
        ready: T,
    ) -> Option<()> {
        self.room(values, 1)?;
        values.push(ready);
        Some(())
    }

    /// Reserve only native capacity; the returned Vec has initialized LEN0.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn capacity<T>(&mut self, len: usize) -> Option<Vec<T>> {
        let mut values = Vec::new();
        self.capacity_room(&mut values, len)?;
        Some(values)
    }

    pub(in crate::simulation::model) fn nodes_equal(
        &mut self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Option<bool> {
        self.poll()?;
        Some(left == right)
    }

    pub(in crate::simulation::model) fn node_order(
        &mut self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Option<std::cmp::Ordering> {
        self.poll()?;
        Some(left.cmp(right))
    }

    /// Admit the handle a copied identity keeps to the shared node.
    pub(in crate::simulation::model) fn node_copy_room(
        &mut self,
        _node: &filament_exact::NodeKey,
    ) -> Option<()> {
        self.storage(std::mem::size_of::<filament_exact::NodeKey>())
    }

    /// A clock-place decimal spelling of `value`.
    pub(in crate::simulation::model) fn clock_decimal(
        &mut self,
        value: u64,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Decimal> {
        let text = self.display(value)?;
        self.clock_decimal_text(&text)
    }

    pub(in crate::simulation::model) fn clock_decimal_copy(
        &mut self,
        value: &fsl_semantics::model::clock_reference::identity::Decimal,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Decimal> {
        let text = self.text(value.as_str())?;
        self.clock_decimal_text(&text)
    }

    fn clock_decimal_text(
        &mut self,
        text: &str,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Decimal> {
        match fsl_semantics::model::clock_reference::identity::Decimal::new(text) {
            Ok(decimal) => Some(decimal),
            Err(_) => self.fail(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            ))),
        }
    }

    pub(in crate::simulation::model) fn clock_scope_copy(
        &mut self,
        scope: &fsl_semantics::model::clock_reference::identity::DeclarationScope,
    ) -> Option<fsl_semantics::model::clock_reference::identity::DeclarationScope> {
        use fsl_semantics::model::clock_reference::identity::DeclarationScope;
        self.poll()?;
        Some(match scope {
            DeclarationScope::Source {
                authority,
                identity,
                declaration,
            } => DeclarationScope::Source {
                authority: self.text(authority)?,
                identity: self.text(identity)?,
                declaration: self.text(declaration)?,
            },
            DeclarationScope::Model {
                identity,
                declaration,
            } => DeclarationScope::Model {
                identity: self.text(identity)?,
                declaration: self.text(declaration)?,
            },
        })
    }

    fn clock_shape_copy(
        &mut self,
        shape: &fsl_semantics::model::clock_reference::identity::CollectionShape,
    ) -> Option<fsl_semantics::model::clock_reference::identity::CollectionShape> {
        use fsl_semantics::model::clock_reference::identity::CollectionShape;
        self.poll()?;
        let minimum = self.clock_decimal_copy(&shape.minimum)?;
        let maximum = match &shape.maximum {
            Some(maximum) => Some(self.clock_decimal_copy(maximum)?),
            None => None,
        };
        Some(CollectionShape {
            kind: shape.kind,
            minimum,
            maximum,
        })
    }

    #[implements("FR-226-AC-13")]
    fn clock_carrier_copy(
        &mut self,
        carrier: &fsl_semantics::model::clock_reference::identity::Carrier,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Carrier> {
        use fsl_semantics::model::clock_reference::identity::{Carrier, CarrierLayer, CarrierLeaf};
        self.poll()?;
        let mut layers = self.capacity(carrier.layers.len())?;
        for layer in &carrier.layers {
            self.poll()?;
            let ready = match layer {
                CarrierLayer::Option => CarrierLayer::Option,
                CarrierLayer::Collection(shape) => {
                    CarrierLayer::Collection(self.clock_shape_copy(shape)?)
                }
            };
            self.push(&mut layers, ready)?;
        }
        let leaf = match &carrier.leaf {
            CarrierLeaf::Clock => CarrierLeaf::Clock,
            CarrierLeaf::Declared(scope) => CarrierLeaf::Declared(self.clock_scope_copy(scope)?),
            CarrierLeaf::Tuple => CarrierLeaf::Tuple,
            CarrierLeaf::Union => CarrierLeaf::Union,
            CarrierLeaf::Record => CarrierLeaf::Record,
        };
        Some(Carrier { layers, leaf })
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn clock_template_copy(
        &mut self,
        template: &fsl_semantics::model::clock_reference::identity::PlaceTemplate,
    ) -> Option<fsl_semantics::model::clock_reference::identity::PlaceTemplate> {
        use fsl_semantics::model::clock_reference::identity::{PathEntry, PlaceTemplate};
        let scope = self.clock_scope_copy(&template.scope)?;
        let mut path = self.capacity(template.path.len())?;
        for entry in &template.path {
            self.poll()?;
            let ready = match entry {
                PathEntry::Field {
                    declaring,
                    member,
                    carrier,
                } => PathEntry::Field {
                    declaring: self.clock_scope_copy(declaring)?,
                    member: self.text(member)?,
                    carrier: self.clock_carrier_copy(carrier)?,
                },
                PathEntry::Tuple { position, carrier } => PathEntry::Tuple {
                    position: self.clock_decimal_copy(position)?,
                    carrier: self.clock_carrier_copy(carrier)?,
                },
                PathEntry::Case { name, carrier } => PathEntry::Case {
                    name: self.text(name)?,
                    carrier: self.clock_carrier_copy(carrier)?,
                },
                PathEntry::Collection { shape, carrier } => PathEntry::Collection {
                    shape: self.clock_shape_copy(shape)?,
                    carrier: self.clock_carrier_copy(carrier)?,
                },
                PathEntry::Option => PathEntry::Option,
            };
            self.push(&mut path, ready)?;
        }
        Some(PlaceTemplate { scope, path })
    }

    /// Construct the model reference from its borrowed normalized components,
    /// using the same selected view and universe recipe as
    /// `StateModel::object_reference`.
    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn object_reference(
        &mut self,
        model: &fsl_semantics::model::state::StateModel,
        type_key: &filament_checked::key::DeclarationKey,
        object: &str,
    ) -> Option<filament_exact::ObjectReference> {
        self.poll()?;
        let (effective, universe) = model.reference_components(type_key)?;
        let effective = self.effective_copy(effective)?;
        let Ok(identity) = universe.identity_view() else {
            return self.fail(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                super::super::BROKEN,
            )));
        };
        let node = identity.to_node_key(self.bounds, self.storage);
        let node = self.bounded(node)?;
        let universe = filament_exact::UniverseId::construct(node, self.bounds, self.storage);
        let universe = self.bounded(universe)?;
        let object = self.text(object)?;
        let object = filament_exact::ObjectId::construct(object, self.bounds, self.storage);
        let object = self.bounded(object)?;
        let reference = filament_exact::ObjectReference::construct(universe, effective, object);
        Some(reference)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn reference_copy(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Option<filament_exact::ObjectReference> {
        let copied = self.effective_copy(value.object_type())?;
        let text = self.text(value.object().as_str())?;
        let object = filament_exact::ObjectId::construct(text, self.bounds, self.storage);
        let object = self.bounded(object)?;
        self.node_copy_room(value.universe().root_type())?;
        let reference =
            filament_exact::ObjectReference::construct(value.universe().clone(), copied, object);
        Some(reference)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn effective_copy(
        &mut self,
        effective: &filament_exact::EffectiveId,
    ) -> Option<filament_exact::EffectiveId> {
        self.poll()?;
        self.storage(std::mem::size_of::<filament_exact::EffectiveId>())?;
        Some(effective.clone())
    }

    /// Keep an environment query's stop separate from semantic absence.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn environment_result<T>(&mut self, result: Result<T, Stop>) -> Option<T> {
        self.bounded(result)
    }

    /// Borrow the query key's declaration; the environment admits its own
    /// traversal under the same bounds.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn composite<'t>(
        &mut self,
        types: &'t filament_semantic_value::declaration::TypeEnvironment,
        key: &filament_exact::NodeKey,
    ) -> Option<Option<&'t filament_semantic_value::declaration::CompositeDeclaration>> {
        self.poll()?;
        let result = types.composite(key, self.bounds, self.storage);
        self.environment_result(result)
    }

    /// Semantic false is distinct from a stop. Both query identities stay
    /// borrowed.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn conforms(
        &mut self,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        self.poll()?;
        let result = types.conforms(sub, sup, self.bounds, self.storage);
        self.environment_result(result)
    }

    pub(in crate::simulation::model) fn is_clock_type(
        &mut self,
        target: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        self.poll()?;
        Some(fsl_semantics::model::clock_reference::is_clock_type(target))
    }

    pub(in crate::simulation::model) fn clock_as_object(
        &mut self,
        reference: &filament_exact::ClockPlaceReference,
        target: &filament_exact::EffectiveId,
    ) -> Option<filament_exact::ObjectReference> {
        let target = self.effective_copy(target)?;
        let text = self.text(reference.text())?;
        let object = filament_exact::ObjectId::construct(text, self.bounds, self.storage);
        let object = self.bounded(object)?;
        self.node_copy_room(reference.universe().root_type())?;
        let converted = filament_exact::ObjectReference::construct(
            reference.universe().clone(),
            target,
            object,
        );
        Some(converted)
    }

    pub(in crate::simulation::model) fn clock_copy(
        &mut self,
        value: &filament_exact::ClockPlaceReference,
    ) -> Option<filament_exact::ClockPlaceReference> {
        let copied = value.checked_copy(self.bounds, self.storage);
        self.bounded(copied)
    }

    /// A clock place for `value`'s object. Semantic absence, an object whose
    /// spelling is not a canonical place, is distinct from a stop.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn clock_from_object(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Option<Option<filament_exact::ClockPlaceReference>> {
        self.clock_place(value.universe(), value.object().as_str())
    }

    /// The clock place `text` names in `universe`; `None` when the text is
    /// not a canonical place id.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn clock_place(
        &mut self,
        universe: &filament_exact::UniverseId,
        text: &str,
    ) -> Option<Option<filament_exact::ClockPlaceReference>> {
        self.node_copy_room(universe.root_type())?;
        let result = filament_exact::ClockPlaceReference::new(
            universe.clone(),
            text,
            self.bounds,
            self.storage,
        );
        match result {
            Ok(reference) => Some(Some(reference)),
            Err(Stop::Semantic(SemanticStop::Construction(_))) => Some(None),
            Err(stop) => self.stop(stop),
        }
    }

    /// The enum value of `variant` at `rank`.
    pub(super) fn enum_value(
        &mut self,
        variant: &filament_exact::VariantId,
        rank: u32,
    ) -> Option<filament_exact::Value> {
        self.poll()?;
        let member = filament_exact::EnumMember::construct(variant.clone(), rank);
        Some(filament_exact::Value::Enum(member))
    }

    /// A union member handle that shares the declaration's identities.
    pub(super) fn union_member_copy(
        &mut self,
        member: &filament_exact::UnionMember,
    ) -> Option<filament_exact::UnionMember> {
        self.storage(std::mem::size_of::<filament_exact::UnionMember>())?;
        Some(member.clone())
    }

    /// A present or absent option of `payload_type`; the payload already
    /// conforms.
    pub(super) fn option_value(
        &mut self,
        payload_type: &filament_exact::ValueType,
        payload: Option<filament_exact::Value>,
    ) -> Option<filament_exact::Value> {
        let payload_type = self.copied_type(payload_type)?;
        let outcome = filament_exact::OptionValue::construct_admitted(
            payload_type,
            payload,
            self.bounds,
            self.storage,
        );
        self.completed(outcome)
    }

    /// A collection of `collection` holding `elements` in canonical order.
    pub(super) fn collection_value(
        &mut self,
        collection: &filament_exact::CollectionType,
        elements: Vec<filament_exact::Value>,
    ) -> Option<filament_exact::Value> {
        self.poll()?;
        let outcome =
            filament_exact::form_collection(collection, elements, self.bounds, self.storage);
        self.completed(outcome)
    }

    /// A union value of `member` whose payload already conforms.
    pub(super) fn union_value(
        &mut self,
        member: &filament_exact::UnionMember,
        payload: Vec<filament_exact::Value>,
    ) -> Option<filament_exact::Value> {
        self.poll()?;
        let outcome = filament_exact::UnionValue::construct_admitted(
            member.clone(),
            payload,
            self.bounds,
            self.storage,
        );
        self.completed(outcome)
    }

    /// A record or tuple of `declaration` whose slots already conform.
    pub(super) fn composite_value(
        &mut self,
        declaration: &filament_exact::NodeKey,
        slots: Vec<filament_exact::FieldValue>,
    ) -> Option<filament_exact::Value> {
        self.poll()?;
        let outcome = filament_exact::from_admitted_slots(
            declaration.clone(),
            slots.into_boxed_slice(),
            self.bounds,
            self.storage,
        );
        self.completed(outcome)
    }

    pub(super) fn copied_collection(
        &mut self,
        value: &filament_exact::CollectionType,
    ) -> Option<filament_exact::CollectionType> {
        self.poll()?;
        let copied = value.checked_copy(self.bounds, self.storage);
        self.bounded(copied)
    }

    pub(super) fn copied_map(
        &mut self,
        map: &filament_exact::MapType,
    ) -> Option<filament_exact::MapType> {
        self.poll()?;
        self.bounded(map.checked_copy(self.bounds, self.storage))
    }

    pub(super) fn map_value(
        &mut self,
        map: &filament_exact::MapType,
        entries: Vec<(filament_exact::Value, filament_exact::Value)>,
    ) -> Option<filament_exact::Value> {
        let map = self.copied_map(map)?;
        self.bounded(filament_exact::from_admitted_map(
            map,
            entries,
            self.bounds,
            self.storage,
        ))
    }

    pub(super) fn copied_type(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Option<filament_exact::ValueType> {
        self.poll()?;
        let copied = value.checked_copy(self.bounds, self.storage);
        self.bounded(copied)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copied_quantity(
        &mut self,
        original: &filament_exact::Quantity,
    ) -> Option<filament_exact::Quantity> {
        self.poll()?;
        let copied = original.checked_copy(self.bounds, self.storage);
        self.bounded(copied)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copied_unit(
        &mut self,
        unit: &filament_exact::UnitId,
    ) -> Option<filament_exact::UnitId> {
        self.poll()?;
        Some(unit.clone())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn integral_rational(
        &mut self,
        integer: &Integer,
    ) -> Option<filament_exact::Rational> {
        self.poll()?;
        let one = Integer::one();
        let rational = filament_exact::Rational::from_parts(integer, &one, self.bounds);
        self.bounded(rational)
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn copied_value(
        &mut self,
        original: &filament_exact::Value,
    ) -> Option<filament_exact::Value> {
        self.poll()?;
        let copied = original.checked_copy(self.bounds);
        self.bounded(copied)
    }

    pub(in crate::simulation::model) fn formatted(
        &mut self,
        arguments: std::fmt::Arguments<'_>,
    ) -> Option<String> {
        use std::fmt::Write;
        let mut output = Output {
            values: self,
            text: String::new(),
        };
        if output.write_fmt(arguments).is_err() {
            if output.values.stopped.is_none() {
                output.values.stopped = Some(ModelKeyExpansionError::Expansion(
                    super::super::walk::stop(super::super::BROKEN),
                ));
            }
            return None;
        }
        Some(output.text)
    }

    pub(in crate::simulation::model) fn text_room(&mut self, value: &str) -> Option<()> {
        self.storage(value.len())
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn text(&mut self, original: &str) -> Option<String> {
        self.storage(original.len())?;
        let mut text = String::new();
        if !original.is_empty() {
            self.allocation(original.len())?;
        }
        if text.try_reserve_exact(original.len()).is_err() {
            return self.fail(EncodingRefusal::Allocation {
                requested: original.len(),
            });
        }
        text.push_str(original);
        Some(text)
    }

    #[implements("FR-226-AC-13")]
    fn string_room(&mut self, text: &mut String, additional: usize) -> Option<()> {
        self.poll()?;
        let Some(required) = text.len().checked_add(additional) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        if additional != 0 {
            self.storage(additional)?;
        }
        if required <= text.capacity() {
            return Some(());
        }
        self.allocation(required)?;
        if text.try_reserve_exact(additional).is_err() {
            return self.fail(EncodingRefusal::Allocation {
                requested: required,
            });
        }
        Some(())
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn push_char(
        &mut self,
        text: &mut String,
        character: char,
    ) -> Option<()> {
        self.string_room(text, character.len_utf8())?;
        text.push(character);
        Some(())
    }

    /// Read the cardinality through its bounded decimal text, saturating at
    /// the machine range.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn count_u128(&mut self, count: &Integer) -> Option<u128> {
        self.poll()?;
        let text = count.to_decimal_text(self.bounds, self.storage);
        let text = self.bounded(text)?;
        Some(text.as_str().parse().unwrap_or(u128::MAX))
    }

    /// The integer with the decimal spelling of `index`.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn index_integer(&mut self, index: u128) -> Option<Integer> {
        self.poll()?;
        if let Ok(small) = u64::try_from(index) {
            return Some(Integer::from(small));
        }
        // A `u128` spelling is at most 39 digits.
        let mut digits = [0_u8; 40];
        let mut start = digits.len();
        let mut rest = index;
        while rest != 0 {
            start -= 1;
            digits[start] = b'0' + u8::try_from(rest % 10).ok()?;
            rest /= 10;
        }
        let spelling = std::str::from_utf8(&digits[start..]).ok()?;
        let parsed = Integer::parse_canonical(spelling, self.bounds);
        self.bounded(parsed)
    }

    /// The integer as a `u64`, or `None` when it is negative or too large.
    pub(in crate::simulation::model) fn integer_u64(
        &mut self,
        value: &Integer,
    ) -> Option<Option<u64>> {
        self.poll()?;
        Some(value.to_u64())
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_text(
        &mut self,
        original: &Integer,
    ) -> Option<String> {
        self.poll()?;
        let text = original.to_decimal_text(self.bounds, self.storage);
        let text = self.bounded(text)?;
        self.text(text.as_str())
    }

    /// Format through the value's `Display`, admitting each output fragment
    /// before the owned text grows.
    pub(in crate::simulation::model) fn display(
        &mut self,
        value: impl std::fmt::Display,
    ) -> Option<String> {
        self.formatted(format_args!("{value}"))
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_copy(
        &mut self,
        original: &Integer,
    ) -> Option<Integer> {
        self.poll()?;
        let copied = original.checked_copy(self.bounds);
        self.bounded(copied)
    }

    fn arithmetic(&mut self, operation: IntegerArithmetic<'_>) -> Option<Integer> {
        self.poll()?;
        let outcome = filament_exact::evaluate_integer_arithmetic(operation, None, self.bounds);
        self.completed(outcome)
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_add(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        self.arithmetic(IntegerArithmetic::Add(left, right))
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_sub(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        self.arithmetic(IntegerArithmetic::Subtract(left, right))
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_mul(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        self.arithmetic(IntegerArithmetic::Multiply(left, right))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_abs(&mut self, value: &Integer) -> Option<Integer> {
        if value.is_negative() {
            self.arithmetic(IntegerArithmetic::Negate(value))
        } else {
            self.integer_copy(value)
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_pow(
        &mut self,
        value: &Integer,
        exponent: &Integer,
    ) -> Option<Integer> {
        self.poll()?;
        let power = value.pow(exponent, self.bounds);
        self.bounded(power)
    }

    /// The floor quotient and remainder of `value` by `divisor`.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_div_mod_floor(
        &mut self,
        value: &Integer,
        divisor: filament_exact::NonZeroInteger<'_>,
    ) -> Option<(Integer, Integer)> {
        self.poll()?;
        let mut parts = [DivisionMember::Quotient, DivisionMember::Remainder].map(|member| {
            filament_exact::divide(
                DivisionProfile::Floor,
                member,
                value,
                divisor.get(),
                &IntegerDomain::Mathematical,
                self.bounds,
            )
        });
        let remainder = self.completed(std::mem::replace(
            &mut parts[1],
            Outcome::Completed(Integer::zero()),
        ))?;
        let quotient = self.completed(std::mem::replace(
            &mut parts[0],
            Outcome::Completed(Integer::zero()),
        ))?;
        Some((quotient, remainder))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_order(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<std::cmp::Ordering> {
        self.poll()?;
        let less = filament_exact::order_numbers(
            OrderingOperator::Less,
            OrderedOperands::Integers(left, right),
            self.bounds,
        );
        if self.completed(less)? {
            return Some(std::cmp::Ordering::Less);
        }
        let greater = filament_exact::order_numbers(
            OrderingOperator::Greater,
            OrderedOperands::Integers(left, right),
            self.bounds,
        );
        Some(if self.completed(greater)? {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        })
    }

    /// The text `text` as a value of `text_type`. `Some(None)` is a text outside
    /// the type, which is semantic absence and distinct from a stop.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn admitted_text(
        &mut self,
        text_type: &filament_exact::TextType,
        text: &str,
    ) -> Option<Option<filament_exact::Value>> {
        self.poll()?;
        match admit_text_value(text_type, text, self.bounds, self.storage) {
            Ok(value) => Some(value),
            Err(stop) => self.stop(stop),
        }
    }
}

/// `text` as a value of `text_type` under `bounds` and `storage`.
///
/// # Errors
///
/// The kernel's stop when the construction is interrupted or exceeds a bound.
/// `Ok(None)` is semantic absence: the text is not in the type's domain.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(in crate::simulation::model) fn admit_text_value(
    text_type: &filament_exact::TextType,
    text: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<filament_exact::Value>, Stop> {
    match filament_exact::text_from_str(text, text_type, bounds, storage) {
        Outcome::Completed(value) => Ok(Some(filament_exact::Value::Text(value))),
        Outcome::Stopped(Stop::Semantic(_)) => Ok(None),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Text that grows only after each fragment is admitted.
struct Output<'a, 'budget> {
    values: &'a mut Values<'budget>,
    text: String,
}

impl std::fmt::Write for Output<'_, '_> {
    fn write_str(&mut self, text: &str) -> std::fmt::Result {
        self.values
            .string_room(&mut self.text, text.len())
            .ok_or(std::fmt::Error)?;
        self.text.push_str(text);
        Ok(())
    }
}
