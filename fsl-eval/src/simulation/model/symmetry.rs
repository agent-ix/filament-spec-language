// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-021 SYM-1 and SYM-7 (FR-151, FR-152): how a permutation of object
//! keys acts on a model state and a transition identity, and the sort
//! canonicaliser.
//!
//! A permutation renames every reference whose universe and key it moves,
//! in every field, collection and record, and moves each object of a
//! permuted population to its key's image; a set or bag is re-sorted into
//! its canonical-key order after the renaming. A transition identity is
//! renamed in its receiver and its reference arguments.

use std::collections::BTreeMap;
use std::marker::PhantomData;

use filament_canonical::Limits;
use filament_checked::key::DeclarationKey;
use filament_exact::{
    compare_keys_bounded, form_collection, from_admitted_map, from_admitted_slots, Bounds,
    CollectionKind, FieldValue, ObjectId, ObjectReference, OptionValue, Outcome, Stop,
    StorageBudget, UnionValue, UniverseId, Value,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::model_transition::{ModelTransition, TransitionCause};
use fsl_foundation::diagnostic::LimitExceeded;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_foundation::Setting;
use fsl_semantics::model::state::{ModelState, StateObject};
use ix_trace_rs::implements;

use super::encode::{self, declaration_text, Enc};
use super::walk::stop;
use super::{
    identity_limits, ModelKeyError, ModelKeyExpansionError, ModelSimState, ModelSystem, BROKEN,
};
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::reduction::{Permutation, SymmetryGroup};
use fsl_foundation::diagnostic::EncodingRefusal;

#[derive(Default)]
pub(super) struct PreparedPopulations(
    std::sync::Mutex<BTreeMap<DeclarationKey, std::sync::Arc<PreparedPopulation>>>,
);

struct PreparedPopulation {
    universes: Vec<UniverseId>,
    placeholder: Enc,
    declaration_bytes: u64,
}

impl ModelSystem<'_> {
    #[cfg(test)]
    #[implements("FR-152-AC-2")]
    fn prepared_population(
        &self,
        population: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<std::sync::Arc<PreparedPopulation>, ExpansionFailure> {
        self.prepared_population_with_identity(population, identity_limits(), bounds, storage)
            .map_err(default_symmetry_stop)
    }

    #[implements("FR-152-AC-2", "FR-259-AC-6", "FR-259-AC-7")]
    fn prepared_population_with_identity(
        &self,
        population: &DeclarationKey,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<std::sync::Arc<PreparedPopulation>, ModelKeyExpansionError> {
        let mut populations = self
            .symmetry_populations
            .0
            .lock()
            .expect("symmetry populations lock");
        if let Some(prepared) = populations.get(population) {
            if prepared.declaration_bytes > identity.input_bytes {
                declaration_text(population, Limits::new(identity.input_bytes)).map_err(
                    |error| ModelKeyError::Encoding(EncodingRefusal::of(&error, identity)),
                )?;
            }
            return Ok(prepared.clone());
        }
        let limits = Limits::new(identity.input_bytes);
        let text = declaration_text(population, limits)
            .map_err(|error| ModelKeyError::Encoding(EncodingRefusal::of(&error, identity)))?;
        let prepared = std::sync::Arc::new(PreparedPopulation {
            declaration_bytes: u64::try_from(text.len()).unwrap_or(u64::MAX),
            universes: self
                .universes_of(population, bounds, storage)
                .map_err(ModelKeyExpansionError::Expansion)?,
            placeholder: Enc::Object(vec![
                ("type", Enc::text("symmetric")),
                ("population", Enc::text(text)),
            ]),
        });
        // Only declarations held by the system can grow this table; class
        // key lists remain borrowed from the current group.
        if self
            .populations
            .iter()
            .any(|declared| declared.key == *population)
        {
            populations.insert(population.clone(), prepared.clone());
        }
        Ok(prepared)
    }
}

/// Legacy expansion APIs retain their default-budget stop representation.
fn default_symmetry_stop(error: ModelKeyExpansionError) -> ExpansionFailure {
    match error {
        ModelKeyExpansionError::Expansion(stop) => stop,
        ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => {
            ExpansionFailure::Stopped(stop)
        }
        ModelKeyExpansionError::Key(_) => stop(BROKEN),
    }
}

/// Where a permutation's keys live: each moved population's universes and
/// its key map, with the bounds and storage owner the renamed identities and
/// values are admitted under.
struct Renaming<'p, 'c> {
    moved: Vec<(
        Vec<UniverseId>,
        &'p DeclarationKey,
        &'p BTreeMap<String, String>,
    )>,
    bounds: &'c Bounds,
    storage: &'c StorageBudget,
}

impl Renaming<'_, '_> {
    /// The reference `reference` is renamed to, when the permutation moves
    /// its key.
    ///
    /// # Errors
    ///
    /// The kernel stop that ended admitting the renamed identity.
    fn reference(&self, reference: &ObjectReference) -> Result<Option<ObjectReference>, Stop> {
        let Some(image) = self.moved.iter().find_map(|(universes, _, map)| {
            if !universes.contains(reference.universe()) {
                return None;
            }
            map.get(reference.object().as_str())
        }) else {
            return Ok(None);
        };
        let object = ObjectId::construct(image.clone(), self.bounds, self.storage)?;
        ObjectReference::construct(
            reference.universe().clone(),
            reference.object_type().clone(),
            object,
            self.bounds,
            self.storage,
        )
        .map(Some)
    }

    /// `value` with every reference renamed; a set or bag is re-sorted into
    /// its canonical-key order.
    ///
    /// The value is rebuilt bottom-up on an explicit heap stack
    /// ([`Renamed`]), so a value of any nesting depth uses a fixed native
    /// stack.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when two elements
    /// of a renamed set or bag have no canonical-key order; the kernel stop,
    /// as its expansion stop, that ended admitting a rebuilt value.
    fn value(&self, value: &Value) -> Result<Value, ExpansionFailure> {
        fold(
            &mut Renamed {
                renaming: self,
                values: PhantomData,
            },
            value,
        )
    }

    fn object(&self, object: &StateObject) -> Result<StateObject, ExpansionFailure> {
        Ok(StateObject {
            type_identity: object.type_identity.clone(),
            fields: object
                .fields
                .iter()
                .map(|(field, value)| {
                    let renamed = self.value(value)?;
                    Ok((
                        field.clone(),
                        filament_exact::StorageBox::admitted(renamed, self.bounds, self.storage)?,
                    ))
                })
                .collect::<Result<_, ExpansionFailure>>()?,
        })
    }

    fn key<'k>(&'k self, population: &DeclarationKey, key: &'k str) -> &'k str {
        self.moved
            .iter()
            .find(|(_, moved, _)| *moved == population)
            .and_then(|(_, _, map)| map.get(key))
            .map_or(key, String::as_str)
    }
}

/// [`Renaming::value`] as a bottom-up fold: a container is rebuilt in its
/// `exit` from its renamed children, in the order the recursive rebuild
/// visited them, so the first unordered set or bag stops the walk at the
/// same point.
struct Renamed<'r, 'p, 'c, 'v> {
    renaming: &'r Renaming<'p, 'c>,
    values: PhantomData<&'v Value>,
}

/// Moves a finished child value out of the fold's result stack.
fn take(kid: &mut Value) -> Value {
    std::mem::replace(kid, Value::Boolean(false))
}

/// A kernel construction's value, its stop kept as the expansion stop.
fn completed(outcome: Outcome<Value>) -> Result<Value, ExpansionFailure> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(ExpansionFailure::from_stop(stop)),
    }
}

/// A native buffer for `count` values, refused as an allocation stop.
fn buffer<T>(count: usize) -> Result<Vec<T>, ExpansionFailure> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(count).map_err(|_| {
        ExpansionFailure::allocation(count.saturating_mul(std::mem::size_of::<T>()))
    })?;
    Ok(buffer)
}

impl Renamed<'_, '_, '_, '_> {
    /// `value` copied under the renaming's bounds and storage owner.
    fn copy(&self, value: &Value) -> Result<Value, ExpansionFailure> {
        value
            .checked_copy(self.renaming.bounds, self.renaming.storage)
            .map_err(ExpansionFailure::from_stop)
    }
}

impl<'v> Fold for Renamed<'_, '_, '_, 'v> {
    type Node = &'v Value;
    type Frame = &'v Value;
    type Out = Value;
    type Err = ExpansionFailure;

    fn enter(
        &mut self,
        value: &'v Value,
        kids: &mut Kids<'_, '_, &'v Value>,
    ) -> Result<Entered<&'v Value, Value>, ExpansionFailure> {
        let (bounds, storage) = (self.renaming.bounds, self.renaming.storage);
        match value {
            Value::Reference(reference) => Ok(Entered::Done(
                match self
                    .renaming
                    .reference(reference)
                    .map_err(ExpansionFailure::from_stop)?
                {
                    Some(renamed) => Value::Reference(renamed),
                    None => self.copy(value)?,
                },
            )),
            Value::Option(option) => match option.payload() {
                Some(payload) => {
                    kids.push(payload);
                    Ok(Entered::Open(value))
                }
                None => Ok(Entered::Done(completed(OptionValue::construct_admitted(
                    option.payload_type().checked_copy(bounds, storage)?,
                    None,
                    bounds,
                    storage,
                ))?)),
            },
            Value::Collection(collection) => {
                kids.extend(collection.elements());
                Ok(Entered::Open(value))
            }
            Value::Composite(composite) => {
                kids.extend(composite.slots().iter().filter_map(|slot| match slot {
                    FieldValue::Present(value) => Some(value),
                    FieldValue::Absent | FieldValue::Null => None,
                }));
                Ok(Entered::Open(value))
            }
            Value::Union(union) => {
                kids.extend(union.payload());
                Ok(Entered::Open(value))
            }
            Value::Map(map) => {
                kids.extend(map.entries().iter().map(|(_, value)| value));
                Ok(Entered::Open(value))
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence => Ok(Entered::Done(self.copy(value)?)),
        }
    }

    fn exit(&mut self, value: &'v Value, kids: &mut [Value]) -> Result<Value, ExpansionFailure> {
        let (bounds, storage) = (self.renaming.bounds, self.renaming.storage);
        let count = kids.len();
        let mut kids = kids.iter_mut().map(take);
        match value {
            Value::Option(option) => completed(OptionValue::construct_admitted(
                option.payload_type().checked_copy(bounds, storage)?,
                kids.next(),
                bounds,
                storage,
            )),
            Value::Collection(collection) => {
                let mut elements = buffer(count)?;
                elements.extend(kids);
                if matches!(
                    collection.collection_type().kind(),
                    CollectionKind::Set | CollectionKind::Bag
                ) {
                    let mut failed: Option<ExpansionFailure> = None;
                    elements.sort_by(|left, right| {
                        if failed.is_some() {
                            return std::cmp::Ordering::Equal;
                        }
                        match compare_keys_bounded(left, right, bounds) {
                            Ok(Some(order)) => order,
                            Ok(None) => {
                                failed = Some(stop(BROKEN));
                                std::cmp::Ordering::Equal
                            }
                            Err(stopped) => {
                                failed = Some(ExpansionFailure::from(stopped));
                                std::cmp::Ordering::Equal
                            }
                        }
                    });
                    if let Some(failed) = failed {
                        return Err(failed);
                    }
                }
                completed(form_collection(
                    collection.collection_type(),
                    elements,
                    bounds,
                    storage,
                ))
            }
            Value::Composite(composite) => {
                let mut slots = buffer(composite.slots().len())?;
                for slot in composite.slots() {
                    slots.push(match slot {
                        FieldValue::Present(_) => FieldValue::Present(
                            kids.next().expect("each present slot has a renamed value"),
                        ),
                        FieldValue::Absent => FieldValue::Absent,
                        FieldValue::Null => FieldValue::Null,
                    });
                }
                completed(from_admitted_slots(
                    composite.declaration().clone(),
                    slots.into_boxed_slice(),
                    bounds,
                    storage,
                ))
            }
            Value::Union(union) => {
                let mut payload = buffer(count)?;
                payload.extend(kids);
                completed(UnionValue::construct_admitted(
                    union.member().clone(),
                    payload,
                    bounds,
                    storage,
                ))
            }
            Value::Map(map) => {
                let mut entries = buffer(map.entries().len())?;
                for ((key, _), value) in map.entries().iter().zip(kids) {
                    entries.push((self.copy(key)?, value));
                }
                let map_type = map
                    .map_type()
                    .checked_copy(bounds, storage)
                    .map_err(ExpansionFailure::from_stop)?;
                from_admitted_map(map_type, entries, bounds, storage)
                    .map_err(ExpansionFailure::from_stop)
            }
            _ => unreachable!("only a container value is entered as open"),
        }
    }
}

impl ModelSystem<'_> {
    /// Whether the population `population` is declared `symmetric`
    /// (FR-150); `None` when no selected model declares it.
    pub fn is_symmetric(&self, population: &DeclarationKey) -> Option<bool> {
        self.populations
            .iter()
            .find(|declared| declared.key == *population)
            .map(|declared| declared.symmetric)
    }

    /// The keys of `population`'s universe, in the order the subject lists
    /// them; `None` when the subject has no universe for it.
    pub fn universe(&self, population: &DeclarationKey) -> Option<&[String]> {
        self.universes.get(population).map(Vec::as_slice)
    }

    /// The universes the objects of `population` are referenced in: one per
    /// declared member type.
    ///
    /// # Errors
    ///
    /// The kernel stop of resolving a member type's reference under `bounds`.
    pub(super) fn universes_of(
        &self,
        population: &DeclarationKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<UniverseId>, super::ExpansionFailure> {
        let mut universes = Vec::new();
        let Some(declared) = self
            .populations
            .iter()
            .find(|declared| declared.key == *population)
        else {
            return Ok(universes);
        };
        for member in &declared.member_types {
            // A reference's universe is its type's; any key names it. A
            // member type with no reference has no universe to add.
            let reference = match self.model.object_reference(member, "k", bounds, storage) {
                Ok(reference) => reference,
                Err(fsl_semantics::model::observation::AdmissionFailure::Stopped(stopped)) => {
                    return Err(super::ExpansionFailure::from_stop(stopped))
                }
                Err(fsl_semantics::model::observation::AdmissionFailure::Recorded(record)) => {
                    return Err(super::ExpansionFailure::Stopped(record))
                }
                Err(_) => continue,
            };
            if !universes.contains(reference.universe()) {
                universes.try_reserve(1).map_err(|_| {
                    super::ExpansionFailure::allocation(std::mem::size_of::<UniverseId>())
                })?;
                universes.push(reference.universe().clone());
            }
        }
        Ok(universes)
    }

    fn renaming<'p, 'c>(
        &self,
        permutation: &'p Permutation,
        bounds: &'c Bounds,
        storage: &'c StorageBudget,
    ) -> Result<Renaming<'p, 'c>, super::ExpansionFailure> {
        Ok(Renaming {
            moved: permutation
                .maps()
                .iter()
                .map(|(population, map)| {
                    Ok((
                        self.universes_of(population, bounds, storage)?,
                        population,
                        map,
                    ))
                })
                .collect::<Result<_, super::ExpansionFailure>>()?,
            bounds,
            storage,
        })
    }

    /// ADR-021 SYM-1: `permutation` applied to `state`: every object of a
    /// moved population moves to its key's image, and every reference whose
    /// key it moves is renamed, in every field, collection, record and
    /// relationship extent. The result has no reaching step.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when a renamed set
    /// or bag has no canonical-key order; the kernel stop, as its expansion
    /// stop, that ended admitting a renamed identity or value under `bounds`
    /// and `storage`.
    pub fn permute(
        &self,
        state: &ModelSimState,
        permutation: &Permutation,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ModelSimState, ExpansionFailure> {
        Ok(
            state.without_effect(self.permute_state(
                state.state(),
                permutation,
                bounds,
                storage,
            )?),
        )
    }

    /// The state-only projection of [`Self::permute`], for initial recipes
    /// whose key is decided before a `ModelSimState` is materialized.
    #[implements("FR-152-AC-2")]
    pub(super) fn permute_state(
        &self,
        state: &ModelState,
        permutation: &Permutation,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ModelState, ExpansionFailure> {
        if permutation.is_identity() {
            return Ok(state.clone());
        }
        let renaming = self.renaming(permutation, bounds, storage)?;
        let populations = state
            .populations
            .iter()
            .map(|(population, objects)| {
                let objects = objects
                    .iter()
                    .map(|(key, object)| {
                        Ok((
                            std::sync::Arc::<str>::from(renaming.key(population, key)),
                            std::sync::Arc::new(renaming.object(object)?),
                        ))
                    })
                    .collect::<Result<_, ExpansionFailure>>()?;
                Ok((population.clone(), std::sync::Arc::new(objects)))
            })
            .collect::<Result<_, ExpansionFailure>>()?;
        let extents = state
            .extents
            .iter()
            .map(|extent| {
                let mut extent = extent.clone();
                for instance in &mut extent.instances {
                    if let Some(renamed) = renaming
                        .reference(&instance.source)
                        .map_err(ExpansionFailure::from_stop)?
                    {
                        instance.source = renamed;
                    }
                    if let Some(renamed) = renaming
                        .reference(&instance.target)
                        .map_err(ExpansionFailure::from_stop)?
                    {
                        instance.target = renamed;
                    }
                }
                Ok(extent)
            })
            .collect::<Result<_, ExpansionFailure>>()?;
        Ok(ModelState {
            populations,
            extents,
        })
    }

    /// ADR-021 SYM-1: `permutation` applied to `transition`: its receiver
    /// and each argument that is a reference, or an option of one, renamed.
    /// An argument that holds a reference inside another value is left as it
    /// is; a caller that needs the image to be a transition of the subject
    /// checks it against an expansion.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when a renamed
    /// identity does not encode; the kernel stop, as its expansion stop,
    /// that ended admitting a renamed identity under `bounds` and `storage`.
    #[implements("FR-152-AC-2")]
    pub fn permute_transition(
        &self,
        transition: &ModelTransition,
        permutation: &Permutation,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ModelTransition, ExpansionFailure> {
        self.permute_transition_with_identity(
            transition,
            permutation,
            identity_limits(),
            bounds,
            storage,
        )
        .map_err(default_symmetry_stop)
    }

    /// Apply a transition permutation under the operation's identity
    /// allowance, its identities admitted under `bounds` and `storage`.
    ///
    /// # Errors
    /// Preserves canonical byte-limit and allocation refusals, kernel stops
    /// and semantic expansion stops.
    #[implements("FR-152-AC-2", "FR-259-AC-6", "FR-259-AC-7")]
    pub fn permute_transition_with_identity(
        &self,
        transition: &ModelTransition,
        permutation: &Permutation,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ModelTransition, ModelKeyExpansionError> {
        if permutation.is_identity() {
            return Ok(transition.clone());
        }
        let renaming = self
            .renaming(permutation, bounds, storage)
            .map_err(ModelKeyExpansionError::Expansion)?;
        let limits = Limits::new(identity.input_bytes);
        let text = |enc: Enc| -> Result<String, ModelKeyExpansionError> {
            enc.canonical_text(limits).map_err(|error| {
                ModelKeyError::Encoding(EncodingRefusal::of(&error, identity)).into()
            })
        };
        let stopped = |stop: Stop| ModelKeyExpansionError::from(ModelKeyError::from(stop));
        let rename = |argument: &str| -> Result<String, ModelKeyExpansionError> {
            // A `Clock` parameter's place (FR-230 "Operation parameters"):
            // the place of the same clock at the same slots on the image
            // of its object.
            if let Some((before, reference, after)) =
                encode::split_clock_place(argument, bounds, storage).map_err(stopped)?
            {
                return match renaming.reference(&reference).map_err(stopped)? {
                    Some(renamed) => Ok(format!(
                        "{before}{}{after}",
                        text(encode::reference_enc(&renamed))?
                    )),
                    None => Ok(argument.to_owned()),
                };
            }
            if let Some(reference) =
                encode::parse_reference(argument, bounds, storage).map_err(stopped)?
            {
                return match renaming.reference(&reference).map_err(stopped)? {
                    Some(renamed) => text(encode::reference_enc(&renamed)),
                    None => Ok(argument.to_owned()),
                };
            }
            match encode::parse_optional_reference(argument, bounds, storage).map_err(stopped)? {
                Some(Some(reference)) => match renaming.reference(&reference).map_err(stopped)? {
                    Some(renamed) => text(Enc::tagged(
                        "option",
                        vec![("value", encode::reference_enc(&renamed))],
                    )),
                    None => Ok(argument.to_owned()),
                },
                Some(None) | None => Ok(argument.to_owned()),
            }
        };
        let receiver = transition.receiver().map(rename).transpose()?;
        let arguments = transition
            .arguments()
            .iter()
            .map(|argument| rename(argument))
            .collect::<Result<Vec<_>, _>>()?;
        ModelTransition::new(
            transition.operation().to_owned(),
            receiver,
            arguments,
            limits,
        )
        .map_err(|error| match error.cause() {
            TransitionCause::InputBytes { bound, required } => {
                ModelKeyError::Encoding(EncodingRefusal::Limit(LimitExceeded::new(
                    Setting::IdentityInputBytes,
                    *bound,
                    u128::from(*required),
                )))
                .into()
            }
            TransitionCause::Allocation { requested } => {
                ModelKeyError::Encoding(EncodingRefusal::Allocation {
                    requested: *requested,
                })
                .into()
            }
            TransitionCause::NotCanonicalJson | TransitionCause::NullReceiver => {
                ModelKeyExpansionError::Expansion(stop(BROKEN))
            }
        })
    }

    /// ADR-021 SYM-7 (FR-152): the sort canonicaliser. For each class of
    /// `group`, each key's sort key is the JCS bytes of the key-free
    /// encoding of the object it names (empty when the state holds none);
    /// the keys sorted ascending by sort key, ties in key order, are mapped
    /// in turn to the class's keys in key order. The canonical form is that
    /// permutation applied to `state`.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when an object's
    /// encoding has no canonical bytes; the kernel stop, as its
    /// expansion stop, that ended admitting the permuted state under `bounds`
    /// and `storage`.
    #[implements("FR-152-AC-2")]
    pub fn canonicalise(
        &self,
        state: &ModelSimState,
        group: &SymmetryGroup,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(ModelSimState, Permutation), ExpansionFailure> {
        self.canonicalise_with_identity(state, group, identity_limits(), bounds, storage)
            .map_err(default_symmetry_stop)
    }

    /// Canonicalise a state under the operation's identity allowance.
    ///
    /// # Errors
    /// Preserves canonical byte-limit and allocation refusals and semantic expansion stops.
    #[implements("FR-152-AC-2", "FR-259-AC-6", "FR-259-AC-7")]
    pub fn canonicalise_with_identity(
        &self,
        state: &ModelSimState,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(ModelSimState, Permutation), ModelKeyExpansionError> {
        let mut permutation = Permutation::identity();
        if !group.is_trivial() {
            let limits = Limits::new(identity.input_bytes);
            let prepared = group
                .classes
                .iter()
                .map(|class| {
                    self.prepared_population_with_identity(
                        &class.population,
                        identity,
                        bounds,
                        storage,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            let placeholder = |reference: &ObjectReference| {
                prepared
                    .iter()
                    .zip(&group.classes)
                    .find(|(prepared, class)| {
                        prepared.universes.contains(reference.universe())
                            && class
                                .keys
                                .iter()
                                .any(|key| key == reference.object().as_str())
                    })
                    .map(|(prepared, _)| prepared.placeholder.clone())
            };
            for class in &group.classes {
                let objects = state.state().populations.get(&class.population);
                let mut sorted = Vec::with_capacity(class.keys.len());
                for key in &class.keys {
                    let bytes = match objects.and_then(|objects| objects.get(key.as_str())) {
                        Some(object) => {
                            #[cfg(feature = "engine-probe")]
                            self.record_work(super::probe::ModelWorkEvent::SymmetryObjectEncode, 1);
                            filament_canonical::to_vec(
                                &encode::object_enc(
                                    &self.model,
                                    object,
                                    self.typing(),
                                    &placeholder,
                                ),
                                limits,
                            )
                            .map_err(|error| {
                                ModelKeyError::Encoding(EncodingRefusal::of(&error, identity))
                            })?
                        }
                        None => Vec::new(),
                    };
                    sorted.push((bytes, key));
                }
                // A stable sort keeps equal sort keys in key order.
                sorted.sort_by(|left, right| left.0.cmp(&right.0));
                permutation.insert(
                    &class.population,
                    sorted
                        .into_iter()
                        .zip(&class.keys)
                        .map(|((_, from), to)| (from.clone(), to.clone())),
                );
            }
        }
        Ok((
            self.permute(state, &permutation, bounds, storage)
                .map_err(ModelKeyExpansionError::Expansion)?,
            permutation,
        ))
    }
}

#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Integer, StorageBox, Value};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use filament_semantic_value::relationship_extent::{RelationshipExtent, RelationshipInstance};
    use ix_trace_rs::trace;
    use serde_json::json;

    use crate::context::EvalContext;
    use crate::simulation::model::{ModelSimState, ModelSystem};
    use crate::simulation::sampled::world::{Model, World};
    use crate::simulation::test_route;
    use crate::simulation::{Permutation, SymmetryClass, SymmetryGroup, TransitionSystem};

    fn fixture() -> (World, SymmetryGroup) {
        let package = "test/symmetry";
        let model = Model {
            package,
            object: "Counter",
            population: "counters",
            key: "a",
            integers: vec![("Level", 0, 2)],
            fields: vec![("value", format!("ix://{package}/Level"))],
            operations: Vec::new(),
            body: String::new(),
            initial: json!({"value": {"integer": "0"}}),
        };
        let population = DeclarationKey {
            package: package.to_owned(),
            node: format!("ix://{package}/counters"),
        };
        let world = World::new(&model).with_universe_keys(&["a", "b", "c"]);
        let group = SymmetryGroup {
            classes: vec![SymmetryClass {
                population,
                keys: vec!["a".to_owned(), "b".to_owned(), "c".to_owned()],
            }],
        };
        (world, group)
    }

    fn initial(system: &ModelSystem<'_>, ctx: &mut EvalContext<'_>) -> ModelSimState {
        system
            .try_initial(ctx)
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .next()
            .expect("initial state")
    }

    fn distinct_state(
        system: &ModelSystem<'_>,
        group: &SymmetryGroup,
        ctx: &mut EvalContext<'_>,
    ) -> ModelSimState {
        let class = &group.classes[0];
        let mut state = initial(system, ctx);
        let objects = state
            .state_mut()
            .populations
            .get_mut(&class.population)
            .expect("class population exists");
        let template = objects
            .get(class.keys[0].as_str())
            .expect("initial class object exists")
            .clone();
        let value_key = template
            .fields
            .keys()
            .find(|field| field.node.ends_with("/value"))
            .expect("value field exists")
            .clone();
        for (identity, value) in class.keys.iter().zip([0_i64, 1, 2]) {
            let mut object = template.clone();
            let value = StorageBox::admitted(
                Value::Integer(Integer::from(value)),
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("a fixture field value fits");
            std::sync::Arc::make_mut(&mut object)
                .fields
                .insert(value_key.clone(), value);
            std::sync::Arc::make_mut(objects)
                .insert(std::sync::Arc::<str>::from(identity.as_str()), object);
        }
        state
    }

    fn permutations() -> [[usize; 3]; 6] {
        [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ]
    }

    fn permute(
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        group: &SymmetryGroup,
        images: [usize; 3],
        ctx: &EvalContext<'_>,
    ) -> ModelSimState {
        system
            .permute(
                state,
                &Permutation::of(
                    &group.classes[0].population,
                    group.classes[0]
                        .keys
                        .iter()
                        .zip(images)
                        .map(|(from, to)| (from.clone(), group.classes[0].keys[to].clone())),
                ),
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("permutation applies")
    }

    fn canonical(
        system: &ModelSystem<'_>,
        state: &ModelSimState,
        group: &SymmetryGroup,
        ctx: &EvalContext<'_>,
    ) -> (ModelSimState, Permutation) {
        system
            .canonicalise(state, group, ctx.bounds(), ctx.builder())
            .expect("canonicalises")
    }

    fn key(system: &ModelSystem<'_>, state: &ModelSimState, ctx: &EvalContext<'_>) -> Vec<u8> {
        system
            .state_key(state, IdentityLimits::default(), ctx)
            .expect("canonical key")
            .0
    }

    /// FR-152-AC-2: the evaluator canonicaliser maps permuted states to one
    /// representative of the same symmetry orbit.
    #[trace("TC-569", "FR-152-AC-2")]
    #[test]
    fn canonicalise_is_permutation_invariant() {
        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let mut ctx = test_route::root(&bounds);
        let state = distinct_state(&system, &group, &mut ctx);
        let canonical_key = key(&system, &canonical(&system, &state, &group, &ctx).0, &ctx);
        for images in permutations() {
            let permuted = permute(&system, &state, &group, images, &ctx);
            let canonical_permuted = canonical(&system, &permuted, &group, &ctx).0;
            assert!(
                key(&system, &canonical_permuted, &ctx) == canonical_key,
                "permutation {images:?} of distinct values must share one representative",
            );
        }
    }

    #[trace("FR-152-AC-2")]
    #[test]
    fn prepared_symmetry_metadata_is_shared_without_conflating_stabilisers() {
        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let mut ctx = test_route::root(&bounds);
        let state = distinct_state(&system, &group, &mut ctx);
        let subgroup = group.stabiliser(&group.classes[0].population, "a");
        let prepared = |population| {
            system
                .prepared_population(population, ctx.bounds(), ctx.builder())
                .expect("prepares")
        };
        let first = prepared(&group.classes[0].population);
        assert!(std::sync::Arc::ptr_eq(
            &first,
            &prepared(&group.classes[0].population)
        ));
        assert!(
            std::sync::Arc::ptr_eq(&first, &prepared(&subgroup.classes[0].population)),
            "another group shares population metadata"
        );
        for selected in [&group, &subgroup, &group] {
            let (actual, permutation) = canonical(&system, &state, selected, &ctx);
            let fresh = world.system();
            let (expected, expected_permutation) = canonical(&fresh, &state, selected, &ctx);
            assert_eq!(permutation, expected_permutation);
            assert_eq!(key(&system, &actual, &ctx), key(&fresh, &expected, &ctx));
        }
        assert_eq!(
            system
                .symmetry_populations
                .0
                .lock()
                .expect("cache lock")
                .len(),
            1
        );
        let absent = DeclarationKey {
            package: group.classes[0].population.package.clone(),
            node: "ix://test/symmetry/not-declared".to_owned(),
        };
        let unretained = prepared(&absent);
        let repeated = prepared(&absent);
        assert!(!std::sync::Arc::ptr_eq(&unretained, &repeated));
        assert_eq!(
            system
                .symmetry_populations
                .0
                .lock()
                .expect("cache lock")
                .len(),
            1,
            "caller-supplied unknown populations never grow retained metadata"
        );
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-152-AC-2")]
    #[test]
    fn prepared_symmetry_metadata_readmits_the_callers_byte_allowance() {
        use super::{ModelKeyError, ModelKeyExpansionError};
        use fsl_foundation::diagnostic::EncodingRefusal;

        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let ctx = test_route::root(&bounds);
        let population = &group.classes[0].population;
        let with_identity = |identity| {
            system.prepared_population_with_identity(
                population,
                identity,
                ctx.bounds(),
                ctx.builder(),
            )
        };
        let prepared = with_identity(IdentityLimits {
            input_bytes: u64::MAX,
        })
        .expect("metadata admits without an implementation ceiling");
        let exact = IdentityLimits {
            input_bytes: prepared.declaration_bytes,
        };
        let same = with_identity(exact).expect("exact declaration bytes admit cached metadata");
        assert!(std::sync::Arc::ptr_eq(&prepared, &same));
        for bound in [0, exact.input_bytes - 1] {
            let result = with_identity(IdentityLimits { input_bytes: bound });
            let Err(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Limit(
                limit,
            )))) = result
            else {
                panic!("cached metadata must refuse the current smaller allowance");
            };
            let uncached_error = super::declaration_text(population, Limits::new(bound))
                .expect_err("the canonical declaration exceeds the allowance");
            assert_eq!(
                limit,
                match EncodingRefusal::of(&uncached_error, IdentityLimits { input_bytes: bound }) {
                    EncodingRefusal::Limit(limit) => limit,
                    other => panic!("expected identity byte refusal: {other:?}"),
                }
            );
        }
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-152-AC-2")]
    #[test]
    fn symmetry_canonicalisation_preserves_keys_and_typed_byte_refusals() {
        use super::{ModelKeyError, ModelKeyExpansionError};
        use fsl_foundation::diagnostic::EncodingRefusal;

        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let mut ctx = test_route::root(&bounds);
        let state = distinct_state(&system, &group, &mut ctx);
        let default = canonical(&system, &state, &group, &ctx);
        let raised = system
            .canonicalise_with_identity(
                &state,
                &group,
                IdentityLimits {
                    input_bytes: u64::MAX,
                },
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("raised canonicalisation");
        assert_eq!(default.1, raised.1);
        assert_eq!(
            system
                .encoded_state_key(&default.0, IdentityLimits::default(), &ctx)
                .expect("default key"),
            system
                .encoded_state_key(&raised.0, IdentityLimits::default(), &ctx)
                .expect("raised key"),
        );
        let result = system.canonicalise_with_identity(
            &state,
            &group,
            IdentityLimits { input_bytes: 0 },
            ctx.bounds(),
            ctx.builder(),
        );
        let Err(ModelKeyExpansionError::Key(ModelKeyError::Encoding(EncodingRefusal::Limit(
            limit,
        )))) = result
        else {
            panic!("canonicalisation preserves the identity byte refusal");
        };
        assert_eq!(limit.configured_bound(), 0);
    }

    /// FR-152-AC-4: canonicalising an evaluator state twice preserves its
    /// canonical key.
    #[trace("TC-569", "FR-152-AC-4")]
    #[test]
    fn canonicalise_is_idempotent() {
        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let mut ctx = test_route::root(&bounds);
        let state = distinct_state(&system, &group, &mut ctx);
        for images in permutations() {
            let permuted = permute(&system, &state, &group, images, &ctx);
            let once = canonical(&system, &permuted, &group, &ctx).0;
            let twice = canonical(&system, &once, &group, &ctx).0;
            assert!(
                key(&system, &once, &ctx) == key(&system, &twice, &ctx),
                "canonicalising permutation {images:?} twice preserves its key",
            );
        }
    }

    /// Initial recipe projection applies symmetry renames to relationship
    /// extent endpoints just as it does to object and field references.
    #[trace("TC-569", "FR-152-AC-2")]
    #[test]
    fn initial_projection_renames_relationship_extent_endpoints() {
        let (world, group) = fixture();
        let system = world.system();
        let bounds = test_route::bounds();
        let mut ctx = test_route::root(&bounds);
        let mut state = initial(&system, &mut ctx);
        let class = &group.classes[0];
        let object_type = state
            .state()
            .populations
            .get(&class.population)
            .and_then(|objects| objects.get("a"))
            .expect("initial class object exists")
            .type_identity
            .clone();
        let relationship = DeclarationKey {
            package: "test/symmetry".to_owned(),
            node: "ix://test/symmetry/links".to_owned(),
        };
        state.state_mut().extents.push(RelationshipExtent {
            relationship,
            complete: true,
            instances: vec![RelationshipInstance {
                source: system
                    .model
                    .object_reference(&object_type, "a", ctx.bounds(), ctx.builder())
                    .expect("source reference resolves"),
                target: system
                    .model
                    .object_reference(&object_type, "b", ctx.bounds(), ctx.builder())
                    .expect("target reference resolves"),
                positions: Default::default(),
            }],
        });

        let permutation = Permutation::of(
            &class.population,
            [
                ("a".to_owned(), "b".to_owned()),
                ("b".to_owned(), "a".to_owned()),
            ],
        );
        let limits = Limits::new(u64::MAX);
        let universes = system
            .universes_of(&class.population, ctx.bounds(), ctx.builder())
            .expect("the fixture universes fit");
        let renaming = permutation
            .maps()
            .values()
            .map(|mapping| (universes.clone(), mapping.clone()))
            .collect();
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let funded = super::super::encode::Funded::new(&ctx, Some(identity));
        let projected = super::super::encode::with_initial_model_key(
            &system.model,
            state.state(),
            system.typing(),
            (&Default::default(), &renaming),
            &funded,
            |tree| Ok(filament_canonical::to_vec(tree, limits).expect("projected key encodes")),
        )
        .expect("the initial key projects");
        let permuted = system
            .permute_state(state.state(), &permutation, ctx.bounds(), ctx.builder())
            .expect("permutation applies");
        let expected = super::super::encode::model_key(&system.model, &permuted, system.typing());

        assert_eq!(
            projected,
            filament_canonical::to_vec(&expected.0, limits).expect("permuted key encodes"),
        );
    }
}

#[cfg(test)]
mod renaming_walk_tests {
    use std::collections::BTreeMap;

    use filament_checked::key::DeclarationKey;
    use filament_exact::{
        compare_keys_bounded, Bounds, CollectionKind, FieldValue, StorageBudget, StorageClass,
        Value,
    };
    use ix_trace_rs::trace;

    use super::super::frames::shapes::{self, on_small_stack, Rng};
    use super::{stop, ExpansionFailure, Renaming, BROKEN};
    use crate::test_support::{copy, copy_type};

    /// A generous owner for a renaming walk over deep fixture values.
    fn owner() -> (Bounds, StorageBudget) {
        (
            crate::simulation::test_route::bounds(),
            StorageBudget::new(StorageClass::Builder, 1 << 30),
        )
    }

    /// The recursive body [`Renaming::value`] replaced.
    fn recursive(renaming: &Renaming<'_, '_>, value: &Value) -> Result<Value, ExpansionFailure> {
        let (bounds, storage) = (renaming.bounds, renaming.storage);
        Ok(match value {
            Value::Reference(reference) => renaming
                .reference(reference)
                .map_err(ExpansionFailure::from_stop)?
                .map_or_else(|| copy(value), Value::Reference),
            Value::Option(option) => crate::test_support::option(
                copy_type(option.payload_type()),
                option
                    .payload()
                    .map(|payload| recursive(renaming, payload))
                    .transpose()?,
            ),
            Value::Collection(collection) => {
                let mut elements = collection
                    .elements()
                    .iter()
                    .map(|element| recursive(renaming, element))
                    .collect::<Result<Vec<Value>, _>>()?;
                if matches!(
                    collection.collection_type().kind(),
                    CollectionKind::Set | CollectionKind::Bag
                ) {
                    let mut failed = None;
                    elements.sort_by(|left, right| {
                        if failed.is_some() {
                            return std::cmp::Ordering::Equal;
                        }
                        match compare_keys_bounded(left, right, bounds) {
                            Ok(Some(order)) => order,
                            Ok(None) => {
                                failed = Some(stop(BROKEN));
                                std::cmp::Ordering::Equal
                            }
                            Err(stopped) => {
                                failed = Some(ExpansionFailure::from_stop(stopped));
                                std::cmp::Ordering::Equal
                            }
                        }
                    });
                    if let Some(failed) = failed {
                        return Err(failed);
                    }
                }
                let collection_type = collection
                    .collection_type()
                    .checked_copy(bounds, storage)
                    .map_err(ExpansionFailure::from_stop)?;
                crate::test_support::collection(collection_type, elements)
            }
            Value::Composite(composite) => {
                let slots = composite
                    .slots()
                    .iter()
                    .map(|slot| {
                        Ok(match slot {
                            FieldValue::Present(value) => {
                                FieldValue::Present(recursive(renaming, value)?)
                            }
                            FieldValue::Absent => FieldValue::Absent,
                            FieldValue::Null => FieldValue::Null,
                        })
                    })
                    .collect::<Result<Vec<FieldValue>, ExpansionFailure>>()?;
                crate::test_support::composite(
                    composite.declaration().clone(),
                    slots.into_boxed_slice(),
                )
            }
            Value::Union(union) => crate::test_support::union(
                union.member().clone(),
                union
                    .payload()
                    .iter()
                    .map(|value| recursive(renaming, value))
                    .collect::<Result<Vec<Value>, _>>()?,
            ),
            Value::Map(map) => {
                let entries = map
                    .entries()
                    .iter()
                    .map(|(key, value)| Ok((copy(key), recursive(renaming, value)?)))
                    .collect::<Result<Vec<_>, ExpansionFailure>>()?;
                let map_type = map
                    .map_type()
                    .checked_copy(bounds, storage)
                    .map_err(ExpansionFailure::from_stop)?;
                crate::test_support::map(map_type, entries).map_err(|_| stop(BROKEN))?
            }
            _ => copy(value),
        })
    }

    fn population() -> DeclarationKey {
        DeclarationKey {
            package: "fixture".to_owned(),
            node: "things".to_owned(),
        }
    }

    /// A key map that swaps `k0` with `k1` and moves `k2` to `k3`, in the
    /// universe `u`; `v` is not moved.
    fn swaps() -> BTreeMap<String, String> {
        [("k0", "k1"), ("k1", "k0"), ("k2", "k3")]
            .into_iter()
            .map(|(from, to)| (from.to_owned(), to.to_owned()))
            .collect()
    }

    fn leaf(rng: &mut Rng) -> Value {
        match rng.below(4) {
            0 => Value::Boolean(rng.below(2) == 0),
            1 => Value::Reference(shapes::reference(b"v", "k0")),
            _ => Value::Reference(shapes::reference(b"u", &format!("k{}", rng.below(4)))),
        }
    }

    /// Whether two generated values have the same content, position by
    /// position. A value's `Debug` names only its kind.
    fn same(left: &Value, right: &Value) -> bool {
        let all = |left: &[Value], right: &[Value]| {
            left.len() == right.len() && left.iter().zip(right).all(|(l, r)| same(l, r))
        };
        match (left, right) {
            (Value::Boolean(left), Value::Boolean(right)) => left == right,
            (Value::Integer(left), Value::Integer(right)) => left == right,
            (Value::Reference(left), Value::Reference(right)) => left == right,
            (Value::Option(left), Value::Option(right)) => {
                match (left.payload(), right.payload()) {
                    (Some(left), Some(right)) => same(left, right),
                    (None, None) => true,
                    _ => false,
                }
            }
            (Value::Collection(left), Value::Collection(right)) => {
                left.collection_type().kind() == right.collection_type().kind()
                    && all(left.elements(), right.elements())
            }
            (Value::Composite(left), Value::Composite(right)) => {
                left.declaration() == right.declaration()
                    && left.slots().len() == right.slots().len()
                    && left
                        .slots()
                        .iter()
                        .zip(right.slots())
                        .all(|pair| match pair {
                            (FieldValue::Present(left), FieldValue::Present(right)) => {
                                same(left, right)
                            }
                            (FieldValue::Absent, FieldValue::Absent)
                            | (FieldValue::Null, FieldValue::Null) => true,
                            _ => false,
                        })
            }
            (Value::Map(left), Value::Map(right)) => {
                left.entries().len() == right.entries().len()
                    && left
                        .entries()
                        .iter()
                        .zip(right.entries())
                        .all(|(left, right)| same(&left.0, &right.0) && same(&left.1, &right.1))
            }
            _ => false,
        }
    }

    /// The renamed value equals the recursive body's on random nested values.
    /// Construction admits no set or bag of a type with no key order, so the
    /// generator makes none to refuse.
    #[trace("FR-152-AC-2", "TC-902")]
    #[test]
    fn renaming_matches_the_recursive_body() {
        let (population, map) = (population(), swaps());
        let (bounds, storage) = owner();
        let renaming = Renaming {
            moved: vec![(vec![crate::test_ids::universe_id(b"u")], &population, &map)],
            bounds: &bounds,
            storage: &storage,
        };
        let mut rng = Rng(0x0123_4567_89AB_CDEF);
        let mut renamed = 0;
        for _ in 0..2000 {
            let depth = 1 + rng.below(7);
            let value = shapes::value(&mut rng, depth, &mut leaf);
            let expected = recursive(&renaming, &value);
            let actual = renaming.value(&value);
            match (&actual, &expected) {
                (Ok(actual), Ok(expected)) => {
                    assert!(same(actual, expected), "the walk and the recursion differ");
                    renamed += usize::from(!same(actual, &value));
                }
                _ => assert_eq!(actual.as_ref().err(), expected.as_ref().err()),
            }
        }
        assert!(renamed > 500, "the generator renames references: {renamed}");
    }

    /// A reference under 100,000 options and one under 100,000 sequences
    /// are renamed on a 512 KiB stack, and the result has the same depth.
    #[trace("FR-152-AC-2", "TC-902")]
    #[test]
    fn renaming_takes_a_100000_deep_value_on_a_small_stack() {
        on_small_stack(|| {
            let (population, map) = (population(), swaps());
            let (bounds, storage) = owner();
            let renaming = Renaming {
                moved: vec![(vec![crate::test_ids::universe_id(b"u")], &population, &map)],
                bounds: &bounds,
                storage: &storage,
            };
            let from = Value::Reference(shapes::reference(b"u", "k2"));
            let to = Value::Reference(shapes::reference(b"u", "k3"));
            for (value, expected) in [
                (
                    shapes::option_chain(100_000, copy(&from)),
                    shapes::option_chain(100_000, copy(&to)),
                ),
                (
                    shapes::sequence_chain(100_000, copy(&from)),
                    shapes::sequence_chain(100_000, copy(&to)),
                ),
            ] {
                let renamed = renaming.value(&value).expect("nothing to sort");
                assert_eq!(
                    format!("{renamed:?}"),
                    format!("{expected:?}"),
                    "the deep reference is renamed"
                );
            }
        });
    }
}
