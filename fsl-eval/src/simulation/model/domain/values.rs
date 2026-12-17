// SPDX-License-Identifier: AGPL-3.0-or-later
//! Before-growth admission used by the original native domain chooser.

use filament_exact::{Integer, IntegerCopyError, IntegerDecimalBudget, IntegerReserveError, Meter};
use fsl_foundation::budget::DiagnosticStop;
use ix_trace_rs::implements;

use crate::simulation::expansion::ExpansionStop;
use crate::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_foundation::diagnostic::EncodingRefusal;

pub(crate) mod metadata;

#[cfg(test)]
mod arithmetic_tests;
#[cfg(test)]
mod buffer_tests;
#[cfg(test)]
mod completion_tests;
#[cfg(test)]
mod copy_tests;
#[cfg(test)]
mod query_tests;
#[cfg(test)]
mod ready_tests;
#[cfg(test)]
mod reference_tests;
#[cfg(test)]
mod text_tests;

/// Borrows the actual invocation meter and the same owner used by its
/// controlled native constructor. This object owns no allowance or counters.
pub(in crate::simulation::model) struct Values<'a> {
    pub(in crate::simulation::model) meter: &'a mut Meter,
    pub(in crate::simulation::model) budget:
        &'a mut dyn super::super::walk::DiagnosticValueAdmission,
    pub(in crate::simulation::model) record: &'a dyn Fn(DiagnosticStop),
    pub(in crate::simulation::model) stopped: Option<ModelKeyExpansionError>,
}

impl Values<'_> {
    fn fail(&mut self, error: ModelKeyError) -> Option<()> {
        if self.stopped.is_none() {
            self.stopped = Some(error.into());
        }
        None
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

    pub(in crate::simulation::model) fn work(&mut self, units: u64) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        match self.budget.work(units) {
            Ok(()) => Some(()),
            Err(_) => self.fail(ModelKeyError::Denied),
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
        if self.stopped.is_some() {
            return None;
        }
        // Overflow is checked before any initializer or physical operation.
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
        if self.stopped.is_some() {
            return None;
        }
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
            return self.fail(EncodingRefusal::Allocation { requested }.into());
        }
        Some(())
    }

    /// Move an actual ready child after its one mechanical step, initialized
    /// slot grant and any original physical growth permission.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn push<T>(
        &mut self,
        values: &mut Vec<T>,
        ready: T,
    ) -> Option<()> {
        metadata::NativeMetadataAdmission::push(self, values, ready)
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn allocation(&mut self, requested: usize) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        match self.budget.permit_allocation(requested) {
            Ok(()) => Some(()),
            Err(_) => self.fail(ModelKeyError::Denied),
        }
    }

    /// Reserve only native capacity; the returned Vec has initialized LEN0.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn capacity<T>(&mut self, len: usize) -> Option<Vec<T>> {
        let mut values = Vec::new();
        self.capacity_room(&mut values, len)?;
        Some(values)
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn storage(&mut self, bytes: usize) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        match self.budget.reserve(bytes) {
            Ok(()) => Some(()),
            Err(_) => self.fail(ModelKeyError::Denied),
        }
    }

    /// The shared logical native payload overhead and its first Arc handle;
    /// the root Value's later arena header belongs to its actual promotion.
    pub(in crate::simulation::model) fn payload(&mut self) -> Option<()> {
        self.storage(256)?;
        self.storage(8)
    }

    fn borrowed(&mut self, result: Result<(), ModelKeyExpansionError>) -> Option<()> {
        match result {
            Ok(()) => Some(()),
            Err(error) => {
                if self.stopped.is_none() {
                    self.stopped = Some(error);
                }
                None
            }
        }
    }

    pub(in crate::simulation::model) fn nodes_equal(
        &mut self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Option<bool> {
        if self.stopped.is_some() {
            return None;
        }
        match self.budget.nodes_equal(left, right) {
            Ok(equal) => Some(equal),
            Err(error) => {
                if self.stopped.is_none() {
                    self.stopped = Some(error);
                }
                None
            }
        }
    }

    pub(in crate::simulation::model) fn node_copy_room(
        &mut self,
        node: &filament_exact::NodeKey,
    ) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        let result = self.budget.borrowed_node(node);
        self.borrowed(result)?;
        self.storage(8)
    }

    fn borrowed_value_copy_room(&mut self, value: &filament_exact::Value) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        let result = self.budget.borrowed_value(value);
        self.borrowed(result)?;
        self.storage(8)
    }

    fn clock_copy_error(
        &mut self,
        error: fsl_semantics::model::clock_reference::identity::IdentityError,
    ) -> Option<()> {
        use fsl_semantics::model::clock_reference::identity::IdentityError;
        match error {
            IdentityError::Preparation(never) => match never {},
            IdentityError::Canonical(filament_canonical::Error::ReservationDenied { .. }) => {
                self.fail(ModelKeyError::Denied)
            }
            IdentityError::Canonical(filament_canonical::Error::Allocation { requested }) => {
                self.fail(EncodingRefusal::Allocation { requested }.into())
            }
            IdentityError::Malformed | IdentityError::Canonical(_) | IdentityError::Read(_) => {
                if self.stopped.is_none() {
                    self.stopped = Some(ModelKeyExpansionError::Expansion(
                        super::super::walk::stop(super::super::BROKEN),
                    ));
                }
                None
            }
        }
    }

    pub(in crate::simulation::model) fn clock_decimal(
        &mut self,
        value: u64,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Decimal> {
        if self.stopped.is_some() {
            return None;
        }
        match fsl_semantics::model::clock_reference::identity::Decimal::from_u64_with_budget(
            value,
            self.budget,
        ) {
            Ok(decimal) => Some(decimal),
            Err(error) => {
                self.clock_copy_error(error);
                None
            }
        }
    }

    pub(in crate::simulation::model) fn clock_decimal_copy(
        &mut self,
        value: &fsl_semantics::model::clock_reference::identity::Decimal,
    ) -> Option<fsl_semantics::model::clock_reference::identity::Decimal> {
        if self.stopped.is_some() {
            return None;
        }
        match value.try_clone_with_budget(self.budget) {
            Ok(decimal) => Some(decimal),
            Err(error) => {
                self.clock_copy_error(error);
                None
            }
        }
    }

    pub(in crate::simulation::model) fn clock_scope_copy(
        &mut self,
        scope: &fsl_semantics::model::clock_reference::identity::DeclarationScope,
    ) -> Option<fsl_semantics::model::clock_reference::identity::DeclarationScope> {
        use fsl_semantics::model::clock_reference::identity::DeclarationScope;
        self.work(1)?;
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
        self.work(1)?;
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
        self.work(1)?;
        let mut layers = self.capacity(carrier.layers.len())?;
        let mut source = carrier.layers.iter();
        loop {
            self.work(1)?;
            let Some(layer) = source.next() else { break };
            {
                let ready = match layer {
                    CarrierLayer::Option => CarrierLayer::Option,
                    CarrierLayer::Collection(shape) => {
                        CarrierLayer::Collection(self.clock_shape_copy(shape)?)
                    }
                };
                self.push(&mut layers, ready)?;
            };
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
        let mut source = template.path.iter();
        loop {
            self.work(1)?;
            let Some(entry) = source.next() else { break };
            {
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
            };
        }
        Some(PlaceTemplate { scope, path })
    }

    /// Construct the original model reference from its borrowed normalized
    /// components. This uses the same selected view and universe recipe as
    /// StateModel::object_reference, without an uncharged intermediate.
    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn object_reference(
        &mut self,
        model: &fsl_semantics::model::state::StateModel,
        type_key: &filament_checked::key::DeclarationKey,
        object: &str,
    ) -> Option<filament_exact::ObjectReference> {
        let components = match model.reference_components_with_work(type_key, &mut |units| {
            self.work(units).ok_or(filament_exact::ReservationDenied)
        }) {
            Ok(components) => components?,
            Err(_) => return None,
        };
        let effective = self.effective_copy(components.0)?;
        let identity = match components.1.identity_view() {
            Ok(identity) => identity,
            Err(original) => {
                let unwind = self.budget.preserve_universe_identity_failure(original);
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                return None;
            }
        };
        let mut malformed = None;
        let node = identity.try_to_node_key_prepared_with(
            self.budget,
            &mut |error| match error {
                filament_exact::NodeKeyConstructionError::Policy(_) => ModelKeyError::Denied.into(),
                filament_exact::NodeKeyConstructionError::Construction(
                    filament_exact::InvalidNodeKey::Allocation { requested },
                ) => ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }).into(),
                filament_exact::NodeKeyConstructionError::Construction(
                    original @ (filament_exact::InvalidNodeKey::EmptyPackage
                    | filament_exact::InvalidNodeKey::EmptyPath
                    | filament_exact::InvalidNodeKey::OrdinalOutOfRange),
                ) => {
                    malformed = Some(original);
                    ModelKeyError::Denied.into()
                }
            },
            &mut || ModelKeyError::SizeOverflow.into(),
        );
        let node = match node {
            Ok(node) => node,
            Err(error) => {
                // End the prepared helper's actual budget loan, then retain
                // its original error before any further owner call or poll.
                let error = match malformed {
                    Some(original) => self.budget.preserve_universe_identity_failure(
                        fsl_semantics::model::normalize::UniverseIdentityError::Key(original),
                    ),
                    None => error,
                };
                if self.stopped.is_none() {
                    self.stopped = Some(error);
                }
                return None;
            }
        };
        self.storage(std::mem::size_of::<filament_exact::NodeKey>())?;
        let universe = filament_exact::UniverseId::new(node);
        let object = match filament_exact::ObjectId::new(self.text(object)?) {
            Ok(object) => object,
            Err(original) => {
                let unwind = self.budget.preserve_empty_object_identity(original);
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                return None;
            }
        };
        Some(filament_exact::ObjectReference::new(
            universe, effective, object,
        ))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn reference_copy(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Option<filament_exact::ObjectReference> {
        let copied = self.effective_copy(value.object_type())?;
        let text = self.text(value.object().as_str())?;
        let object = match filament_exact::ObjectId::new(text) {
            Ok(object) => object,
            Err(original) => {
                let unwind = self.budget.preserve_empty_object_identity(original);
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                return None;
            }
        };
        // UniverseId owns one boxed NodeKey handle. This single copied
        // slot accounts for the Box payload and its outgoing reference.
        self.node_copy_room(value.universe().root_type())?;
        Some(filament_exact::ObjectReference::new(
            value.universe().clone(),
            copied,
            object,
        ))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn effective_copy(
        &mut self,
        effective: &filament_exact::EffectiveId,
    ) -> Option<filament_exact::EffectiveId> {
        if self.stopped.is_some() {
            return None;
        }
        let copied = effective.try_clone_with_funding(&mut |request| {
            IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            }
            .request(request)
        });
        match copied {
            Ok(copied) => Some(copied),
            Err(filament_exact::IdentityCopyError::Policy(_)) => {
                self.fail(ModelKeyError::Denied);
                None
            }
            Err(filament_exact::IdentityCopyError::Capacity { requested }) => {
                let unwind = self.budget.preserve_identity_copy_failure(
                    filament_exact::IdentityCopyError::Capacity { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                None
            }
            Err(filament_exact::IdentityCopyError::Allocation { requested }) => {
                let unwind = self.budget.preserve_identity_copy_failure(
                    filament_exact::IdentityCopyError::Allocation { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                None
            }
        }
    }

    /// Keep original native query failure separate from semantic absence.
    /// The same admission already retains any first caller failure.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn environment_result<T>(
        &mut self,
        result: Result<
            T,
            filament_semantic_value::declaration::AdmissionWorkError<
                filament_exact::ReservationDenied,
            >,
        >,
    ) -> Option<T> {
        use filament_semantic_value::declaration::AdmissionWorkError;
        match result {
            Ok(output) => Some(output),
            Err(AdmissionWorkError::Caller(_)) => {
                self.fail(ModelKeyError::Denied);
                None
            }
            Err(AdmissionWorkError::Environment(original)) => {
                if self.stopped.is_none() {
                    self.stopped = Some(self.budget.preserve_environment_failure(original));
                }
                None
            }
        }
    }

    /// Borrow the original query key; the native owner admits its actual
    /// comparison, traversal and temporary storage before each action.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn composite<'t>(
        &mut self,
        types: &'t filament_semantic_value::declaration::TypeEnvironment,
        key: &filament_exact::NodeKey,
    ) -> Option<Option<&'t filament_semantic_value::declaration::CompositeDeclaration>> {
        if self.stopped.is_some() {
            return None;
        }
        let result = types.composite_with_funding(key, &mut |request| {
            IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            }
            .request(request)
        });
        self.environment_result(result)
    }

    /// Native semantic false is distinct from the original caller or native
    /// environment error. Both query identities remain borrowed.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn conforms(
        &mut self,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        if self.stopped.is_some() {
            return None;
        }
        let result = types.conforms_with_funding_ref(sub, sup, &mut |request| {
            IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            }
            .request(request)
        });
        self.environment_result(result)
    }

    pub(in crate::simulation::model) fn is_clock_type(
        &mut self,
        target: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        match fsl_semantics::model::clock_reference::is_clock_type_with(target, self.budget) {
            Ok(is_clock) => Some(is_clock),
            Err(_) => {
                self.fail(ModelKeyError::Denied);
                None
            }
        }
    }

    pub(in crate::simulation::model) fn clock_as_object(
        &mut self,
        reference: &filament_exact::ClockPlaceReference,
        target: &filament_exact::EffectiveId,
    ) -> Option<filament_exact::ObjectReference> {
        let target = self.effective_copy(target)?;
        let text = self.text(reference.text())?;
        let object = match filament_exact::ObjectId::new(text) {
            Ok(object) => object,
            Err(_) => {
                self.stopped = Some(crate::simulation::model::ModelKeyExpansionError::Expansion(
                    super::super::walk::stop(super::super::BROKEN),
                ));
                return None;
            }
        };
        self.node_copy_room(reference.universe().root_type())?;
        Some(filament_exact::ObjectReference::new(
            reference.universe().clone(),
            target,
            object,
        ))
    }

    pub(in crate::simulation::model) fn clock_copy(
        &mut self,
        value: &filament_exact::ClockPlaceReference,
    ) -> Option<filament_exact::ClockPlaceReference> {
        let Ok(work) = u64::try_from(value.text().len()) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(work)?;
        self.storage(value.text().len())?;
        self.node_copy_room(value.universe().root_type())?;
        Some(value.clone())
    }

    /// Preserve the native constructor's semantic absence separately from
    /// its original funding, physical allocation and capacity failures.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn clock_from_object(
        &mut self,
        value: &filament_exact::ObjectReference,
    ) -> Option<Option<filament_exact::ClockPlaceReference>> {
        self.node_copy_room(value.universe().root_type())?;
        let result = filament_exact::ClockPlaceReference::new_with_funding(
            value.universe().clone(),
            value.object().as_str(),
            &mut |request| {
                IntegerFunding {
                    budget: self.budget,
                    stopped: &mut self.stopped,
                }
                .request(request)
            },
        );
        match result {
            Ok(Ok(reference)) => Some(Some(reference)),
            Ok(Err(_construction)) => Some(None),
            Err(filament_exact::IdentityCopyError::Policy(_)) => {
                self.fail(ModelKeyError::Denied);
                None
            }
            Err(filament_exact::IdentityCopyError::Allocation { requested }) => {
                let original = self.budget.preserve_clock_copy_failure(
                    filament_exact::IdentityCopyError::Allocation { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                None
            }
            Err(filament_exact::IdentityCopyError::Capacity { requested }) => {
                let original = self.budget.preserve_clock_copy_failure(
                    filament_exact::IdentityCopyError::Capacity { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(original);
                }
                None
            }
        }
    }

    pub(in crate::simulation::model) fn variant_copy(
        &mut self,
        value: &filament_exact::VariantId,
    ) -> Option<()> {
        let Ok(work) = u64::try_from(value.case().len()) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        self.work(work)?;
        self.node_copy_room(value.owner())?;
        self.storage(value.case().len())
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn type_copy(
        &mut self,
        value: &filament_exact::ValueType,
    ) -> Option<()> {
        use filament_exact::{UnitId, ValueType};
        self.work(1)?;
        // The original logical walker owns the SAME copied descriptor's
        // storage permission. Physical copy_footprint remains actual work and
        // allocator-request data; it is not a second retained debit. Outgoing
        // shallow references below are distinct from retained shared payload.
        // Inline type markers have no borrowed backing to retain. Keep the
        // callback for descriptors that carry shared/native backing only.
        if !matches!(
            value,
            ValueType::Boolean
                | ValueType::Integer
                | ValueType::Float(_)
                | ValueType::Text(_)
                | ValueType::Population(_)
                | ValueType::Uuid
                | ValueType::Timestamp
                | ValueType::String
                | ValueType::Bytes
                | ValueType::JsonObject
                | ValueType::ClockReference
        ) {
            let result = self.budget.borrowed_type(value);
            self.borrowed(result)?;
        }
        match value {
            ValueType::Int(value) => {
                self.integer_type_copy_work(value.lower())?;
                self.integer_type_copy_work(value.upper())
            }
            ValueType::Rational(value) => {
                for interval in [value.numerator(), value.denominator()] {
                    self.integer_type_copy_work(interval.lower())?;
                    self.integer_type_copy_work(interval.upper())?;
                }
                Some(())
            }
            ValueType::Decimal(value) => {
                self.integer_type_copy_work(value.lower())?;
                self.integer_type_copy_work(value.upper())
            }
            ValueType::Quantity(UnitId::Compound(terms)) => {
                let Some(bytes) = terms
                    .len()
                    .checked_mul(std::mem::size_of::<(filament_exact::NodeKey, Integer)>())
                else {
                    return self.fail(ModelKeyError::SizeOverflow);
                };
                let _ = bytes; // original checked physical vector request
                for (node, exponent) in terms.iter() {
                    self.node_copy_room(node)?;
                    self.integer_type_copy_work(exponent)?;
                }
                Some(())
            }
            ValueType::Enum(shape) => {
                self.work(1)?;
                let mut count = 0usize;
                let mut variants = shape.variants();
                loop {
                    self.work(1)?;
                    if variants.next().is_none() {
                        break;
                    }
                    let Some(next) = count.checked_add(1) else {
                        return self.fail(ModelKeyError::SizeOverflow);
                    };
                    count = next;
                }
                let Some(bytes) =
                    count.checked_mul(std::mem::size_of::<filament_exact::VariantId>())
                else {
                    return self.fail(ModelKeyError::SizeOverflow);
                };
                let _ = bytes; // original checked physical vector request
                let mut variants = shape.variants();
                loop {
                    self.work(1)?;
                    let Some(variant) = variants.next() else {
                        break;
                    };
                    let Ok(units) = u64::try_from(variant.case().len()) else {
                        return self.fail(ModelKeyError::SizeOverflow);
                    };
                    self.work(units)?;
                    self.node_copy_room(variant.owner())?;
                }
                Some(())
            }
            ValueType::Reference(effective) => {
                for original in effective.owner_chain() {
                    let Some(bytes) = original.package().len().checked_add(original.node().len())
                    else {
                        return self.fail(ModelKeyError::SizeOverflow);
                    };
                    let Ok(units) = u64::try_from(bytes) else {
                        return self.fail(ModelKeyError::SizeOverflow);
                    };
                    self.work(units)?;
                }
                Some(())
            }
            ValueType::Composite(node) | ValueType::Quantity(UnitId::Declared(node)) => {
                self.node_copy_room(node)
            }
            ValueType::Option(_)
            | ValueType::Collection(_)
            | ValueType::Map(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::BoundedQuantity(_) => self.storage(8),
            ValueType::Boolean
            | ValueType::Integer
            | ValueType::Float(_)
            | ValueType::Text(_)
            | ValueType::Population(_)
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::ClockReference => Some(()),
        }
    }

    /// The same descriptor allocation was admitted by type_copy's original
    /// logical walker. Preserve native copy work and requested-size metadata
    /// without debiting that retained payload a second time.
    fn integer_type_copy_work(&mut self, original: &Integer) -> Option<()> {
        self.work(1)?;
        let footprint = original.copy_footprint();
        let Ok(work) = u64::try_from(footprint.limbs) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        self.work(work)
    }

    #[implements("FR-226-AC-13")]
    fn integer_copy_room(&mut self, original: &Integer) -> Option<usize> {
        self.work(1)?;
        let footprint = original.copy_footprint();
        // The original native copy visits at most four u32 limbs for an
        // inline integer; a heap copy visits its exact public owned length.
        let copied = if footprint.limbs == 0 {
            4
        } else {
            footprint.limbs
        };
        let Ok(work) = u64::try_from(copied) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(work)?;
        // The original shared64-bit logical magnitude recipe is separate
        // from the native copied u32 buffer's physical request below.
        let admitted = fsl_foundation::budget::admit_integer_logical_storage(
            original,
            self.budget,
            &mut || ModelKeyError::Denied,
            &mut || ModelKeyError::SizeOverflow,
        );
        match admitted {
            Ok(()) => Some(footprint.bytes),
            Err(original) => {
                self.fail(original);
                None
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn rational_copy_room(&mut self, original: &filament_exact::Rational) -> Option<()> {
        self.work(1)?;
        self.integer_copy_room(original.numerator())?;
        self.integer_copy_room(original.denominator()).map(|_| ())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copied_quantity(
        &mut self,
        original: &filament_exact::Quantity,
    ) -> Option<filament_exact::Quantity> {
        self.work(1)?;
        self.quantity_copy_room(original)?;
        Some(original.clone())
    }

    fn quantity_copy_room(&mut self, value: &filament_exact::Quantity) -> Option<()> {
        self.work(1)?;
        self.rational_copy_room(value.magnitude())?;
        self.unit_copy_room(value.unit())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn copied_unit(
        &mut self,
        unit: &filament_exact::UnitId,
    ) -> Option<filament_exact::UnitId> {
        self.unit_copy_room(unit)?;
        Some(unit.clone())
    }

    fn unit_copy_room(&mut self, unit: &filament_exact::UnitId) -> Option<()> {
        use filament_exact::UnitId;
        self.work(1)?;
        if let UnitId::Compound(terms) = unit {
            let Some(bytes) = terms
                .len()
                .checked_mul(std::mem::size_of::<(filament_exact::NodeKey, Integer)>())
            else {
                self.fail(ModelKeyError::SizeOverflow);
                return None;
            };
            self.storage(bytes)?;
            for (node, exponent) in terms.iter() {
                self.work(1)?;
                self.node_copy_room(node)?;
                self.integer_copy_room(exponent)?;
            }
        } else if let UnitId::Declared(node) = unit {
            self.node_copy_room(node)?;
        }
        Some(())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn integral_rational(
        &mut self,
        integer: &Integer,
    ) -> Option<filament_exact::Rational> {
        use filament_exact::{Rational, RationalReserveError};
        if self.stopped.is_some() {
            return None;
        }
        let result = Rational::new_reserved(
            integer,
            &Integer::one(),
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(RationalReserveError::Reserve(error)) => self.integer_failure(error),
            Err(RationalReserveError::ZeroDenominator(_)) => {
                self.stopped = Some(ModelKeyExpansionError::Expansion(super::super::walk::stop(
                    super::super::BROKEN,
                )));
                None
            }
        }
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn copied_value(
        &mut self,
        original: &filament_exact::Value,
    ) -> Option<filament_exact::Value> {
        use filament_exact::{TextProvenance, Value};
        self.work(1)?;
        match original {
            Value::Integer(value) => return self.integer_copy(value).map(Value::Integer),
            Value::Reference(value) => return self.reference_copy(value).map(Value::Reference),
            Value::ClockReference(value) => {
                return self.clock_copy(value).map(Value::ClockReference)
            }
            Value::Rational(value) => self.rational_copy_room(value)?,
            Value::Decimal(value) => {
                self.work(1)?;
                self.integer_copy_room(value.representation().coefficient())?;
                self.integer_copy_room(value.normalized().coefficient())?;
            }
            Value::Quantity(value) => self.quantity_copy_room(value)?,
            Value::Text(value) => {
                self.work(1)?;
                self.text_room(value.payload().as_str())?;
                if let Some(retained) = value.retained_storage() {
                    self.text_room(retained)?;
                }
                self.work(1)?;
                if let TextProvenance::SourceLiteral(spelling) = value.payload().provenance() {
                    self.text_room(spelling)?;
                }
            }
            Value::String(value) => return self.text(value).map(Value::String),
            Value::Bytes(value) => {
                let mut copied = self.capacity(value.len())?;
                let Ok(work) = u64::try_from(value.len()) else {
                    self.fail(ModelKeyError::SizeOverflow);
                    return None;
                };
                self.work(work)?;
                self.room(&mut copied, value.len())?;
                copied.extend_from_slice(value);
                return Some(Value::Bytes(copied));
            }
            Value::JsonObject(value) => self.text_room(value.canonical_text())?,
            Value::Enum(value) => {
                self.node_copy_room(value.variant().owner())?;
                let case = self.text(value.variant().case())?;
                let variant =
                    match filament_exact::VariantId::new(value.variant().owner().clone(), case) {
                        Ok(variant) => variant,
                        Err(_) => {
                            self.stopped = Some(ModelKeyExpansionError::Expansion(
                                super::super::walk::stop(super::super::BROKEN),
                            ));
                            return None;
                        }
                    };
                return Some(Value::Enum(filament_exact::EnumMember::new(
                    variant,
                    value.rank(),
                )));
            }
            Value::Population(value) => {
                self.node_copy_room(value.node())?;
                return Some(Value::Population(filament_exact::PopulationId::new(
                    value.node().clone(),
                )));
            }
            Value::Option(_)
            | Value::Union(_)
            | Value::Composite(_)
            | Value::Collection(_)
            | Value::Map(_) => self.borrowed_value_copy_room(original)?,
            Value::UnavailableSequenceOccurrence
            | Value::Boolean(_)
            | Value::Float(_)
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
        Some(original.clone())
    }

    pub(in crate::simulation::model) fn formatted(
        &mut self,
        arguments: std::fmt::Arguments<'_>,
    ) -> Option<String> {
        struct Output<'a, 'budget> {
            values: &'a mut Values<'budget>,
            text: String,
        }
        impl std::fmt::Write for Output<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                let Ok(units) = u64::try_from(text.len()) else {
                    self.values.fail(ModelKeyError::SizeOverflow);
                    return Err(std::fmt::Error);
                };
                self.values.work(units).ok_or(std::fmt::Error)?;
                self.values
                    .string_room(&mut self.text, text.len())
                    .ok_or(std::fmt::Error)?;
                self.text.push_str(text);
                Ok(())
            }
        }
        let mut output = Output {
            values: self,
            text: String::new(),
        };
        if std::fmt::write(&mut output, arguments).is_err() {
            if output.values.stopped.is_none() {
                (output.values.record)(DiagnosticStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-120",
                        "native-identity-formatting-without-writer-stop",
                    ),
                ));
                output.values.stopped = Some(ModelKeyExpansionError::Expansion(
                    super::super::walk::stop(super::super::BROKEN),
                ));
            }
            return None;
        }
        Some(output.text)
    }

    pub(in crate::simulation::model) fn text_room(&mut self, value: &str) -> Option<()> {
        let Ok(work) = u64::try_from(value.len()) else {
            return self.fail(ModelKeyError::SizeOverflow);
        };
        self.work(work)?;
        self.storage(value.len())
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn text(&mut self, original: &str) -> Option<String> {
        let Ok(work) = u64::try_from(original.len()) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(work)?;
        self.storage(original.len())?;
        let mut text = String::new();
        if !original.is_empty() {
            self.allocation(original.len())?;
        }
        if text.try_reserve_exact(original.len()).is_err() {
            self.fail(
                EncodingRefusal::Allocation {
                    requested: original.len(),
                }
                .into(),
            );
            return None;
        }
        text.push_str(original);
        Some(text)
    }

    #[implements("FR-226-AC-13")]
    fn string_room(&mut self, text: &mut String, additional: usize) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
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
            return self.fail(
                EncodingRefusal::Allocation {
                    requested: required,
                }
                .into(),
            );
        }
        Some(())
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn push_char(
        &mut self,
        text: &mut String,
        character: char,
    ) -> Option<()> {
        self.work(1)?;
        let bytes = character.len_utf8();
        self.string_room(text, bytes)?;
        text.push(character);
        Some(())
    }

    /// Read the original cardinality through the native admitted decimal
    /// writer, preserving the machine-range saturation sentinel.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn count_u128(&mut self, count: &Integer) -> Option<u128> {
        let text = match count.try_to_decimal_string_with_budget(
            usize::MAX,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        ) {
            Ok(text) => text,
            Err(error) => {
                return self.integer_decimal_failure(error);
            }
        };
        let Ok(work) = u64::try_from(text.len()) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(work)?;
        Some(text.parse().unwrap_or(u128::MAX))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn index_integer(&mut self, index: u128) -> Option<Integer> {
        use std::fmt::Write;
        let digits = usize::try_from(index.checked_ilog10().map_or(1, |n| n + 1)).ok()?;
        self.work(u64::try_from(digits).ok()?)?;
        self.storage(digits)?;
        let mut text = String::new();
        self.allocation(digits)?;
        if text.try_reserve_exact(digits).is_err() {
            self.fail(EncodingRefusal::Allocation { requested: digits }.into());
            return None;
        }
        if write!(&mut text, "{index}").is_err() {
            self.stopped = Some(crate::simulation::model::ModelKeyExpansionError::Expansion(
                super::super::walk::stop(super::super::BROKEN),
            ));
            return None;
        }
        match Integer::parse_reserved(
            &text,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        ) {
            Ok(value) => Some(value),
            Err(filament_exact::IntegerParseError::Reserve(error)) => self.integer_failure(error),
            Err(filament_exact::IntegerParseError::NonCanonical(original)) => {
                let unwind = self.budget.preserve_noncanonical_integer(original);
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                None
            }
        }
    }

    /// Preserve the native primitive conversion through the existing funded
    /// decimal writer; no cold lazy BigInt image is constructed by to_u64.
    pub(in crate::simulation::model) fn integer_u64(
        &mut self,
        value: &Integer,
    ) -> Option<Option<u64>> {
        self.work(1)?;
        if value.is_negative() || value.magnitude_bits() > u64::from(u64::BITS) {
            return Some(None);
        }
        let text = self.integer_text(value)?;
        let Ok(work) = u64::try_from(text.len()) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(work)?;
        Some(text.parse().ok())
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_text(
        &mut self,
        original: &Integer,
    ) -> Option<String> {
        if self.stopped.is_some() {
            return None;
        }
        if crate::simulation::model::ModelKeyBudget::integer(self, original).is_err() {
            return None;
        }
        match original.try_to_decimal_string_with_budget(
            usize::MAX,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        ) {
            Ok(text) => Some(text),
            Err(error) => self.integer_decimal_failure(error),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn integer_decimal_failure<T>(
        &mut self,
        error: filament_exact::IntegerDecimalBudgetError,
    ) -> Option<T> {
        use filament_exact::{IntegerDecimalBudgetError, IntegerDecimalError};
        match error {
            IntegerDecimalBudgetError::Denied => {
                self.fail(ModelKeyError::Denied);
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { requested }) => {
                self.fail(EncodingRefusal::Allocation { requested }.into());
            }
            IntegerDecimalBudgetError::Decimal(
                original @ (IntegerDecimalError::ByteLimit { .. }
                | IntegerDecimalError::OutputSizeOverflow),
            ) => {
                let unwind = self.budget.preserve_integer_decimal_failure(original);
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
            }
        }
        None
    }

    /// Format through the original scalar's Display implementation, admitting
    /// each actual output fragment before the owned text buffer grows.
    pub(in crate::simulation::model) fn display(
        &mut self,
        value: impl std::fmt::Display,
    ) -> Option<String> {
        use std::fmt::Write;
        struct Output<'a, 'owner> {
            admission: &'a mut Values<'owner>,
            text: String,
        }
        impl std::fmt::Write for Output<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                let admission = &mut self.admission;
                let work = u64::try_from(text.len()).map_err(|_| {
                    admission.fail(ModelKeyError::SizeOverflow);
                    std::fmt::Error
                })?;
                admission.work(work).ok_or(std::fmt::Error)?;
                admission
                    .string_room(&mut self.text, text.len())
                    .ok_or(std::fmt::Error)?;
                self.text.push_str(text);
                Ok(())
            }
        }
        let mut output = Output {
            admission: self,
            text: String::new(),
        };
        if write!(&mut output, "{value}").is_err() {
            if output.admission.stopped.is_none() {
                output.admission.stopped = Some(ModelKeyExpansionError::Expansion(
                    super::super::walk::stop(super::super::BROKEN),
                ));
            }
            return None;
        }
        Some(output.text)
    }

    /// Logical magnitude ownership and copy work are admitted separately.
    /// The final physical permission is the public native request immediately
    /// before the SAME original fallible copy; it is not another LEN debit.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_copy(
        &mut self,
        original: &Integer,
    ) -> Option<Integer> {
        let requested = self.integer_copy_room(original)?;
        if requested != 0 && self.budget.permit_allocation(requested).is_err() {
            self.fail(ModelKeyError::Denied);
            return None;
        }
        match original.try_clone() {
            Ok(value) => Some(value),
            Err(IntegerCopyError::Allocation { requested }) => {
                self.fail(EncodingRefusal::Allocation { requested }.into());
                None
            }
        }
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_add(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        if self.stopped.is_some() {
            return None;
        }
        let result = left.add_reserved(
            right,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(error) => self.integer_failure(error),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_sub(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        if self.stopped.is_some() {
            return None;
        }
        let result = left.sub_reserved(
            right,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(error) => self.integer_failure(error),
        }
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::simulation::model) fn integer_mul(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<Integer> {
        if self.stopped.is_some() {
            return None;
        }
        let result = left.mul_reserved(
            right,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(error) => self.integer_failure(error),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_abs(&mut self, value: &Integer) -> Option<Integer> {
        if self.stopped.is_some() {
            return None;
        }
        let result = value.abs_reserved(&mut IntegerFunding {
            budget: self.budget,
            stopped: &mut self.stopped,
        });
        match result {
            Ok(value) => Some(value),
            Err(original) => self.integer_failure(original),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_pow(
        &mut self,
        value: &Integer,
        exponent: &Integer,
    ) -> Option<Integer> {
        if self.stopped.is_some() {
            return None;
        }
        let result = value.pow_reserved(
            exponent,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(original) => self.integer_failure(original),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_div_mod_floor(
        &mut self,
        value: &Integer,
        divisor: filament_exact::NonZeroInteger<'_>,
    ) -> Option<(Integer, Integer)> {
        if self.stopped.is_some() {
            return None;
        }
        let result = value.div_mod_floor_reserved(
            divisor,
            &mut IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            },
        );
        match result {
            Ok(value) => Some(value),
            Err(original) => self.integer_failure(original),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn integer_order(
        &mut self,
        left: &Integer,
        right: &Integer,
    ) -> Option<std::cmp::Ordering> {
        if self.stopped.is_some() {
            return None;
        }
        let result = left.compare_with_funding(right, &mut |request| {
            IntegerFunding {
                budget: self.budget,
                stopped: &mut self.stopped,
            }
            .request(request)
        });
        match result {
            Ok(order) => Some(order),
            Err(filament_exact::IdentityCopyError::Policy(_)) => {
                self.fail(ModelKeyError::Denied);
                None
            }
            Err(filament_exact::IdentityCopyError::Capacity { requested }) => {
                let unwind = self.budget.preserve_identity_copy_failure(
                    filament_exact::IdentityCopyError::Capacity { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                None
            }
            Err(filament_exact::IdentityCopyError::Allocation { requested }) => {
                let unwind = self.budget.preserve_identity_copy_failure(
                    filament_exact::IdentityCopyError::Allocation { requested },
                );
                if self.stopped.is_none() {
                    self.stopped = Some(unwind);
                }
                None
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn integer_failure<T>(&mut self, error: IntegerReserveError) -> Option<T> {
        self.fail(match error {
            IntegerReserveError::Denied => ModelKeyError::Denied,
            IntegerReserveError::Allocation { requested } => {
                EncodingRefusal::Allocation { requested }.into()
            }
        });
        None
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(in crate::simulation::model) fn admitted_text(
        &mut self,
        text_type: &filament_exact::TextType,
        text: &str,
    ) -> Option<filament_exact::Value> {
        use filament_exact::{
            admit_text_reserved, Cancel, Outcome, TextPayload, TextPayloadError, Value,
        };
        // Admit the actual UTF-8 reader's input scan before entering it.
        // Copy/append work belongs to each native initialization below.
        let Ok(scan) = u64::try_from(text.len()) else {
            self.fail(ModelKeyError::SizeOverflow);
            return None;
        };
        self.work(scan)?;
        let constructed = {
            let mut allocation = TextAllocation {
                budget: &mut *self.budget,
                stopped: &mut self.stopped,
            };
            match TextPayload::from_utf8_reserved(text.as_bytes(), &mut allocation) {
                // Both original native factories use the same allocation owner.
                // The payload moves; it is not copied or initialized again.
                Ok(payload) => admit_text_reserved(payload, text_type, self.meter, &mut allocation)
                    .map_err(TextPayloadError::Reservation),
                Err(error) => Err(error),
            }
        };
        let outcome = match constructed {
            Ok(outcome) => outcome,
            Err(TextPayloadError::Reservation(error)) => return self.text_storage_failure(error),
            Err(TextPayloadError::InvalidUtf8(_)) => {
                self.scalar_stop(DiagnosticStop::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "native-text-choice",
                        "a-native-str-is-valid-utf8",
                    ),
                ));
                return None;
            }
        };
        match outcome {
            Outcome::Completed(value) => Some(Value::Text(value)),
            Outcome::Undefined(cause) => {
                self.scalar_stop(DiagnosticStop::KernelUndefined(cause));
                None
            }
            Outcome::Refused(cause) => {
                self.scalar_stop(DiagnosticStop::KernelRefused(cause));
                None
            }
            Outcome::Incomplete(record) => {
                let cause = match self.meter.cancel().and_then(Cancel::tripped) {
                    Some(cause) => {
                        DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(cause))
                    }
                    None => DiagnosticStop::KernelAccounting {
                        configured_limit: fsl_foundation::budget::diagnostic_configured_limit(
                            self.meter, &record,
                        ),
                        record: Box::new(record),
                    },
                };
                self.scalar_stop(cause);
                None
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn text_storage_failure(
        &mut self,
        error: filament_exact::TextReservationError,
    ) -> Option<filament_exact::Value> {
        self.fail(match error {
            filament_exact::TextReservationError::Denied => ModelKeyError::Denied,
            filament_exact::TextReservationError::Allocation { requested } => {
                EncodingRefusal::Allocation { requested }.into()
            }
        });
        None
    }

    pub(in crate::simulation::model) fn scalar_stop(
        &mut self,
        cause: DiagnosticStop,
    ) -> Option<()> {
        (self.record)(cause);
        if self.stopped.is_none() {
            self.stopped = Some(ModelKeyExpansionError::Expansion(ExpansionStop {
                cause: super::super::EXHAUSTED,
                limit: None,
                allocation_requested: None,
            }));
        }
        None
    }
}

/// The original reserved Integer engines emit their qualified mechanical
/// and initialized-length events. Physical capacity is permission only;
/// no magnitude-derived tariff or legacy arithmetic prepayment is replayed.
struct IntegerFunding<'borrow, 'owner> {
    budget: &'borrow mut dyn super::super::walk::DiagnosticValueAdmission,
    stopped: &'owner mut Option<ModelKeyExpansionError>,
}
impl IntegerFunding<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn request(
        &mut self,
        request: filament_exact::ValueFundingRequest,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        fsl_foundation::budget::admit_value_funding_request(
            request,
            self.budget,
            &mut || ModelKeyError::Denied,
            &mut || ModelKeyError::SizeOverflow,
        )
        .map_err(|original| {
            if self.stopped.is_none() {
                *self.stopped = Some(original.into());
            }
            filament_exact::ReservationDenied
        })
    }
}
impl filament_exact::Reservation for IntegerFunding<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::Reserve { bytes })
    }
    #[implements("FR-226-AC-13")]
    fn mechanical_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::Work { units })
    }
    #[implements("FR-226-AC-13")]
    fn initialize_integer(
        &mut self,
        previous_limbs32: usize,
        initialized_limbs32: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        })
    }
    #[implements("FR-226-AC-13")]
    fn initialize_payload(
        &mut self,
        retention: filament_exact::ValueRetention,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::InitializePayload {
            retention,
            initialized_bytes,
        })
    }
}

impl filament_exact::IntegerDecimalBudget for IntegerFunding<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.request(filament_exact::ValueFundingRequest::Work { units })
    }
}

/// The original Text factories distinguish permission for physical capacity
/// from the actual newly initialized bytes. The adapter borrows only disjoint
/// fields so the SAME native invocation Meter remains available to admission.
struct TextAllocation<'borrow, 'owner> {
    budget: &'borrow mut dyn super::super::walk::DiagnosticValueAdmission,
    stopped: &'owner mut Option<ModelKeyExpansionError>,
}

impl TextAllocation<'_, '_> {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn finish(
        &mut self,
        result: Result<(), filament_exact::ReservationDenied>,
    ) -> Result<(), filament_exact::ReservationDenied> {
        result.inspect_err(|_original| {
            if self.stopped.is_none() {
                *self.stopped = Some(ModelKeyError::Denied.into());
            }
        })
    }
}

impl filament_exact::Reservation for TextAllocation<'_, '_> {
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = self.budget.permit_allocation(bytes);
        self.finish(result)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn initialize_payload(
        &mut self,
        retention: filament_exact::ValueRetention,
        bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let units = u64::try_from(bytes).map_err(|_| {
            *self.stopped = Some(ModelKeyError::SizeOverflow.into());
            filament_exact::ReservationDenied
        })?;
        let work = self.budget.work(units);
        self.finish(work)?;
        if retention == filament_exact::ValueRetention::Kept {
            let result = self.budget.reserve(bytes);
            self.finish(result)?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn mechanical_work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = self.budget.work(units);
        self.finish(result)
    }
}

impl filament_exact::Reservation for Values<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.storage(bytes).ok_or(filament_exact::ReservationDenied)
    }
}

impl IntegerDecimalBudget for Values<'_> {
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        Values::work(self, units).ok_or(filament_exact::ReservationDenied)
    }
}

impl crate::simulation::model::ModelKeyBudget for Values<'_> {
    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&mut self, original: ModelKeyError) -> ModelKeyError {
        if self.stopped.is_none() {
            self.stopped = Some(original.into());
        }
        ModelKeyError::Denied
    }

    #[implements("FR-226-AC-13")]
    fn permit_key_allocation(
        &mut self,
        requested: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        if self.stopped.is_some() {
            return Err(filament_exact::ReservationDenied);
        }
        let result = self.budget.permit_allocation(requested);
        if result.is_err() {
            self.fail(ModelKeyError::Denied);
        }
        result
    }

    #[implements("FR-226-AC-13")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), filament_exact::ReservationDenied> {
        self.storage(initialized_bytes)
            .ok_or(filament_exact::ReservationDenied)
    }

    fn integer(&mut self, value: &Integer) -> Result<(), filament_exact::ReservationDenied> {
        use filament_exact::{Cancel, Charge, ChargePoint, LimitKind};
        match self.meter.charge(
            Charge::new(ChargePoint::GraphResultRetain)
                .size(LimitKind::IntegerBits, value.magnitude_bits()),
        ) {
            Ok(()) => Ok(()),
            Err(record) => {
                let cause = match self.meter.cancel().and_then(Cancel::tripped) {
                    Some(cause) => {
                        DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(cause))
                    }
                    None => DiagnosticStop::KernelAccounting {
                        configured_limit: fsl_foundation::budget::diagnostic_configured_limit(
                            self.meter, &record,
                        ),
                        record: Box::new(record),
                    },
                };
                self.scalar_stop(cause);
                Err(filament_exact::ReservationDenied)
            }
        }
    }
}
