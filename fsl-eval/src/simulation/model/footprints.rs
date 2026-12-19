// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-155 "Instantiation" and "Read enforcement": the footprint of a model
//! transition, and the check that the `pre` and `post` clauses of a step read
//! nothing outside it.
//!
//! The symbolic footprint of an operation is derived once, from its checked
//! clauses and frame, by `fsl_semantics::model::footprint`. Instantiating it
//! replaces the receiver and each reference parameter with the object the
//! transition binds. Enforcement runs a step's clauses with a read log
//! attached to their observations and compares the log with the footprint.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, PoisonError};

use filament_checked::key::DeclarationKey;
use filament_checked::model::observation::Observation;
use filament_checked::CheckedNode;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value, ValueType};
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::footprint::{
    derive_attempt_footprint_fallback_with_reference_literals,
    derive_selected_footprint_with_reference_literals, reference_literals_of, FootprintObject,
    FootprintRefusal, SymbolicFootprint, SymbolicLocation,
};
use fsl_semantics::model::object_environment::{ObservedRead, ReadLog};
use fsl_semantics::model::observation::AdmittedObservations;
use fsl_semantics::model::state::StateModel;
use ix_trace_rs::implements;

use crate::model_subject::ModelInstance;

use super::encode::{parse_optional_reference, parse_reference};
use super::walk::stop;
use super::{Application, BodyReads, ModelSimState, ModelSystem, ReferenceBinding, BROKEN};
use crate::simulation::expansion::{Expansion, ExpansionStop};
use crate::simulation::footprint::{Footprint, Location};

mod diagnostic;
pub(super) mod universe;

/// Why a transition has no footprint.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FootprintError {
    /// The operation's clauses read through a form FSpec FR-383 gives no
    /// footprint rule.
    #[error(transparent)]
    Refused(#[from] FootprintRefusal),
    /// The transition names no operation of its receiver's type, or a
    /// receiver or reference argument that is no reference text.
    #[error("the transition names no operation of its receiver's type")]
    UnknownTransition,
    /// The package declares no state clause of the name.
    #[error("the package declares no state constraint of that name")]
    UnknownConstraint,
}

/// A native static-footprint failure or the original diagnostic expansion stop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum DiagnosticFootprintError {
    Footprint(FootprintError),
    Expansion(ExpansionStop),
    Fault(filament_semantic_value::catalog::InternalFault),
}

impl ModelSystem<'_> {
    /// Compare the original native locations after funding that comparison
    /// from the actual controlled constructor. No footprint identity is
    /// encoded, reconstructed or substituted.
    #[implements("FR-155-AC-1", "FR-226-AC-13")]
    pub(crate) fn diagnostic_locations_equal(
        &self,
        left: &Location,
        right: &Location,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
    ) -> Result<bool, DiagnosticFootprintError> {
        self.diagnostic_location_comparison(left, right, construct, &|left, right| left == right)
    }

    /// Preserve the native affects policy after independently funding this
    /// comparison; an earlier equality check grants no ordering/read work.
    #[implements("FR-155-AC-5", "FR-226-AC-13")]
    pub(crate) fn diagnostic_location_affects(
        &self,
        left: &Location,
        right: &Location,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
    ) -> Result<bool, DiagnosticFootprintError> {
        self.diagnostic_location_comparison(left, right, construct, &Location::affects)
    }

    #[implements("FR-155-AC-1", "FR-226-AC-13")]
    fn diagnostic_location_comparison(
        &self,
        left: &Location,
        right: &Location,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        compare: &dyn Fn(&Location, &Location) -> bool,
    ) -> Result<bool, DiagnosticFootprintError> {
        use fsl_semantics::model::footprint::FootprintDerivationError;
        let mut refusal = None;
        let found = super::walk::prepare_diagnostic_metadata(self, construct, &mut |values| {
            match left.admit_comparisons(right, 1, values.budget) {
                Ok(()) => Ok(compare(left, right)),
                // Admission carries the original semantic/native distinction
                // even though this component visitor never produces Refused.
                Err(FootprintDerivationError::Refused(original)) => {
                    refusal = Some(original);
                    Ok(false)
                }
                Err(FootprintDerivationError::Denied) => Err(super::ModelKeyError::Denied.into()),
                Err(FootprintDerivationError::Allocation { requested }) => {
                    Err(super::ModelKeyError::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                    )
                    .into())
                }
                Err(FootprintDerivationError::SizeOverflow) => {
                    Err(super::ModelKeyError::SizeOverflow.into())
                }
            }
        })
        .map_err(DiagnosticFootprintError::Expansion)?;
        match refusal {
            Some(original) => Err(DiagnosticFootprintError::Footprint(
                FootprintError::Refused(original),
            )),
            None => Ok(found),
        }
    }
}

/// A step read a location outside its footprint (FR-155 "Read
/// enforcement"): an internal failure of the model checker, never a value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FootprintViolation {
    /// The transition whose clause read the location.
    pub transition: ModelTransition,
    /// The location read.
    pub location: Location,
    /// The instant the read observed.
    pub observation: Observation,
}

impl FootprintViolation {
    /// The catalog code the expansion stops with.
    pub fn cause(&self) -> filament_semantic_value::catalog::CatalogCode {
        BROKEN
    }
}

/// Why [`ModelSystem::successors_within`] returned no expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WithinStop {
    /// The expansion stopped as `successors` stops it.
    Expansion(ExpansionStop),
    /// A transition has no footprint to enforce.
    Footprint(FootprintError),
    /// A step read outside its footprint.
    Violation(Box<FootprintViolation>),
}

/// What an enforcing expansion found wrong, kept until the expansion's
/// error unwinds to [`ModelSystem::successors_within`].
pub(super) enum Fault {
    Footprint(FootprintError),
    Violation(Box<FootprintViolation>),
}

type CacheKey = (
    EffectiveId,
    String,
    Vec<(String, EffectiveId)>,
    Option<Arc<BTreeSet<NodeKey>>>,
);

/// Symbolic footprints already derived, by the receiver's type, the operation,
/// the types of the bound reference arguments and the clauses selected, all
/// when `None`. A selection is shared, so a lookup clones no set.
#[derive(Default)]
pub(super) struct FootprintCache(
    Mutex<BTreeMap<CacheKey, Result<SymbolicFootprint, FootprintRefusal>>>,
);

/// The footprints an enforcing expansion checks each step against.
pub(super) struct Enforcement<'e> {
    withhold: &'e dyn Fn(&ModelTransition) -> BTreeSet<Location>,
    fault: RefCell<Option<Fault>>,
}

impl Enforcement<'_> {
    /// The footprint `transition` is enforced against: the derived footprint
    /// of `application`, instantiated, less the locations the caller
    /// withholds.
    pub(super) fn footprint_of(
        &self,
        system: &ModelSystem<'_>,
        application: &Application,
        receiver: &ObjectReference,
        arguments: &[(String, Value)],
        transition: &ModelTransition,
    ) -> Result<Footprint, ExpansionStop> {
        let bound: Vec<(String, Option<ObjectReference>)> = arguments
            .iter()
            .map(|(name, value)| (name.clone(), referenced(value).cloned()))
            .collect();
        match system.footprint_for(application, receiver, &bound, None) {
            Ok(mut footprint) => {
                let withheld = (self.withhold)(transition);
                for locations in [
                    &mut footprint.reads,
                    &mut footprint.writes,
                    &mut footprint.enabling,
                ] {
                    locations.retain(|location| !withheld.contains(location));
                }
                Ok(footprint)
            }
            Err(refusal) => {
                self.fail(Fault::Footprint(FootprintError::Refused(refusal)));
                Err(stop(BROKEN))
            }
        }
    }

    fn fail(&self, fault: Fault) {
        self.fault.borrow_mut().get_or_insert(fault);
    }
}

/// The read log of one clause-set evaluation, and the footprint it is held
/// to.
pub(super) struct ReadCheck<'c, 'e> {
    model: &'c StateModel,
    enforcement: &'c Enforcement<'e>,
    footprint: &'c Footprint,
    transition: &'c ModelTransition,
    log: ReadLog,
}

impl<'c, 'e> ReadCheck<'c, 'e> {
    pub(super) fn new(
        model: &'c StateModel,
        enforcement: &'c Enforcement<'e>,
        footprint: &'c Footprint,
        transition: &'c ModelTransition,
    ) -> Self {
        Self {
            model,
            enforcement,
            footprint,
            transition,
            log: ReadLog::new(),
        }
    }

    /// `observations` with every environment logging into this check.
    pub(super) fn attach(&self, mut observations: AdmittedObservations) -> AdmittedObservations {
        for observation in [
            &mut observations.current,
            &mut observations.pre,
            &mut observations.post,
        ]
        .into_iter()
        .flatten()
        {
            observation.environment =
                std::mem::take(&mut observation.environment).with_read_log(self.log.clone());
        }
        observations
    }

    /// Hold the logged reads to the footprint.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` for the first read
    /// outside the footprint; the violation is kept for
    /// [`ModelSystem::successors_within`].
    pub(super) fn verify(&self) -> Result<(), ExpansionStop> {
        for read in self.log.reads() {
            let (observation, location) = self.location_of(read)?;
            let admitted = match observation {
                Observation::Pre => self.admits(&self.footprint.reads, &location),
                Observation::Current | Observation::Post => {
                    self.admits(&self.footprint.reads, &location)
                        || self.admits(&self.footprint.writes, &location)
                }
            };
            if !admitted {
                self.enforcement
                    .fail(Fault::Violation(Box::new(FootprintViolation {
                        transition: self.transition.clone(),
                        location,
                        observation,
                    })));
                return Err(stop(BROKEN));
            }
        }
        Ok(())
    }

    fn location_of(&self, read: ObservedRead) -> Result<(Observation, Location), ExpansionStop> {
        match read {
            ObservedRead::Field {
                observation,
                object,
                owner,
                name,
            } => {
                let owner = self.model.type_key(owner).ok_or_else(|| stop(BROKEN))?;
                Ok((
                    observation,
                    Location::Field {
                        object,
                        field: DeclarationKey {
                            package: owner.package.clone(),
                            node: format!("{}/{name}", owner.node),
                        },
                    },
                ))
            }
            ObservedRead::Membership {
                observation,
                population,
                object: Some(object),
            } => Ok((observation, Location::Membership { population, object })),
            ObservedRead::Membership {
                observation,
                population,
                object: None,
            } => Ok((observation, Location::AnyMembership { population })),
        }
    }

    /// Whether some location of `allowed` covers the whole of `read`.
    fn admits(&self, allowed: &BTreeSet<Location>, read: &Location) -> bool {
        allowed.iter().any(|location| match (location, read) {
            (Location::AnyField { field }, Location::Field { field: read, .. })
            | (Location::AnyField { field }, Location::AnyField { field: read }) => field == read,
            (
                Location::AnyMembership { population },
                Location::Membership {
                    population: read, ..
                }
                | Location::AnyMembership { population: read },
            ) => population == read,
            _ => location == read,
        })
    }
}

/// The object an argument value refers to: the reference itself, or the
/// payload of a present optional reference.
fn referenced(value: &Value) -> Option<&ObjectReference> {
    match value {
        Value::Reference(reference) => Some(reference),
        Value::Option(option) => match option.payload() {
            Some(Value::Reference(reference)) => Some(reference),
            _ => None,
        },
        _ => None,
    }
}

/// `symbolic` with the receiver and each reference parameter replaced by the
/// object the transition binds (FR-155 "Instantiation"). A location about a
/// parameter whose argument is absent is dropped.
fn instantiate(
    symbolic: &SymbolicFootprint,
    receiver: &ObjectReference,
    arguments: &[(String, Option<ObjectReference>)],
) -> Footprint {
    let bind = |object: &FootprintObject| match object {
        FootprintObject::Receiver => Some(receiver.clone()),
        FootprintObject::Param(name) => arguments
            .iter()
            .find(|(parameter, _)| parameter == name)
            .and_then(|(_, bound)| bound.clone()),
    };
    match instantiate_using(
        symbolic,
        &mut (),
        &mut |_, location| Ok::<_, std::convert::Infallible>(lower(location, &bind)),
        &mut |_, locations, location| {
            locations.insert(location);
            Ok(())
        },
    ) {
        Ok(footprint) => footprint,
        Err(never) => match never {},
    }
}

/// One original instantiation order, independent of allocation admission.
/// A missing bound object is omitted by the same native lowering rule.
fn instantiate_using<C, E>(
    symbolic: &SymbolicFootprint,
    context: &mut C,
    lower: &mut impl FnMut(&mut C, &SymbolicLocation) -> Result<Option<Location>, E>,
    insert: &mut impl FnMut(&mut C, &mut BTreeSet<Location>, Location) -> Result<(), E>,
) -> Result<Footprint, E> {
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    let mut enabling = BTreeSet::new();
    for (symbolic, locations) in [
        (&symbolic.reads, &mut reads),
        (&symbolic.writes, &mut writes),
        (&symbolic.enabling, &mut enabling),
    ] {
        for location in symbolic {
            if let Some(location) = lower(context, location)? {
                insert(context, locations, location)?;
            }
        }
    }
    Ok(Footprint {
        reads,
        writes,
        enabling,
    })
}

/// `location` with the object it names replaced by `bind`'s object; `None`
/// when a location about one object has no object to name.
fn lower(
    location: &SymbolicLocation,
    bind: &dyn Fn(&FootprintObject) -> Option<ObjectReference>,
) -> Option<Location> {
    match lower_using(
        location,
        &mut (),
        &mut |_, object| Ok::<_, std::convert::Infallible>(bind(object)),
        &mut |_, key| Ok(key.clone()),
    ) {
        Ok(location) => location,
        Err(never) => match never {},
    }
}

fn lower_using<C, E>(
    location: &SymbolicLocation,
    context: &mut C,
    bind: &mut impl FnMut(&mut C, &FootprintObject) -> Result<Option<ObjectReference>, E>,
    declaration: &mut impl FnMut(&mut C, &DeclarationKey) -> Result<DeclarationKey, E>,
) -> Result<Option<Location>, E> {
    Ok(match location {
        SymbolicLocation::Field { object, field } => {
            let Some(object) = bind(context, object)? else {
                return Ok(None);
            };
            Some(Location::Field {
                object,
                field: declaration(context, field)?,
            })
        }
        SymbolicLocation::AnyField { field } => Some(Location::AnyField {
            field: declaration(context, field)?,
        }),
        SymbolicLocation::Membership { population, object } => {
            let Some(object) = bind(context, object)? else {
                return Ok(None);
            };
            Some(Location::Membership {
                population: declaration(context, population)?,
                object,
            })
        }
        SymbolicLocation::AnyMembership { population } => Some(Location::AnyMembership {
            population: declaration(context, population)?,
        }),
    })
}

/// Local construction unwinding keeps native key/resource and static
/// derivation failures distinct until the controlled caller owns settlement.
#[derive(Debug)]
pub(crate) enum FootprintBuildError {
    Footprint(FootprintError),
    Derivation(fsl_semantics::model::footprint::FootprintDerivationError),
    Key(super::ModelKeyExpansionError),
    Fault(filament_semantic_value::catalog::InternalFault),
}
impl From<FootprintError> for FootprintBuildError {
    fn from(original: FootprintError) -> Self {
        Self::Footprint(original)
    }
}
impl From<super::ModelKeyExpansionError> for FootprintBuildError {
    fn from(error: super::ModelKeyExpansionError) -> Self {
        Self::Key(error)
    }
}
impl From<super::ModelKeyError> for FootprintBuildError {
    fn from(error: super::ModelKeyError) -> Self {
        Self::Key(error.into())
    }
}
impl From<fsl_semantics::model::footprint::FootprintDerivationError> for FootprintBuildError {
    fn from(error: fsl_semantics::model::footprint::FootprintDerivationError) -> Self {
        Self::Derivation(error)
    }
}

fn declaration_diagnostic(
    values: &mut super::domain::values::Values<'_>,
    key: &DeclarationKey,
) -> Result<DeclarationKey, FootprintBuildError> {
    let package = values.text(&key.package);
    let package = values.required(package)?;
    let node = values.text(&key.node);
    let node = values.required(node)?;
    Ok(DeclarationKey { package, node })
}

fn insert_diagnostic(
    values: &mut super::domain::values::Values<'_>,
    set: &mut BTreeSet<Location>,
    location: Location,
) -> Result<(), FootprintBuildError> {
    for previous in set.iter() {
        previous.admit_comparisons(&location, 1, values.budget)?;
        if *previous == location {
            return Ok(());
        }
    }
    // Each subsequent ordering comparison owns its own prior admission.
    for previous in set.iter() {
        previous.admit_comparisons(&location, 1, values.budget)?;
    }
    let admitted = values.storage(256);
    values.required(admitted)?;
    set.insert(location);
    Ok(())
}

fn object_order_admission(
    left: &ObjectReference,
    right: &ObjectReference,
    values: &mut super::domain::values::Values<'_>,
) -> Result<(), FootprintBuildError> {
    crate::simulation::footprint::admit_object_comparisons(left, right, 1, values.budget)?;
    Ok(())
}

fn instantiate_diagnostic(
    symbolic: &SymbolicFootprint,
    receiver: &ObjectReference,
    arguments: &[(String, Value)],
    values: &mut super::domain::values::Values<'_>,
) -> Result<Footprint, FootprintBuildError> {
    instantiate_using(
        symbolic,
        values,
        &mut |values, location| {
            let work = values.work(1);
            values.required(work)?;
            lower_using(
                location,
                values,
                &mut |values, object| {
                    let reference = match object {
                        FootprintObject::Receiver => Some(receiver),
                        FootprintObject::Param(name) => {
                            let mut found = None;
                            for (candidate, value) in arguments {
                                let bytes = candidate
                                    .len()
                                    .checked_add(name.len())
                                    .and_then(|n| u64::try_from(n).ok())
                                    .ok_or(super::ModelKeyError::SizeOverflow)?;
                                let work = values.work(bytes);
                                values.required(work)?;
                                if candidate == name {
                                    // Preserve the original single optional-reference
                                    // binding rule; no reconstruction from equal data.
                                    let work = values.work(1);
                                    values.required(work)?;
                                    found = referenced(value);
                                    break;
                                }
                            }
                            found
                        }
                    };
                    match reference {
                        Some(reference) => {
                            let copied = values.reference_copy(reference);
                            Ok(Some(values.required(copied)?))
                        }
                        None => Ok(None),
                    }
                },
                &mut |values, key| declaration_diagnostic(values, key),
            )
        },
        &mut |values, set, location| insert_diagnostic(values, set, location),
    )
}

/// The object type a reference or optional-reference parameter binds.
fn declared_target(value_type: &ValueType) -> Option<EffectiveId> {
    let mut value_type = value_type;
    loop {
        match value_type {
            ValueType::Reference(target) => return Some(target.clone()),
            ValueType::Option(payload) => value_type = payload,
            _ => return None,
        }
    }
}

/// Whether a value of `value_type` can hold an object reference, through
/// options, collections and the fields of records; a tuple, a union or a
/// population value is taken to. A record already followed adds nothing
/// when it is reached again, so a record that contains itself ends the
/// search.
///
/// The answer does not depend on the order types are read in, so they are
/// read from a pending list and each record is followed once, whatever the
/// nesting depth.
fn holds_reference<'t>(value_type: &'t ValueType, types: &'t TypeEnvironment) -> bool {
    let mut pending = vec![value_type];
    let mut followed: Vec<&'t NodeKey> = Vec::new();
    while let Some(value_type) = pending.pop() {
        match value_type {
            ValueType::Reference(_) | ValueType::Population(_) => return true,
            ValueType::Option(payload) => pending.push(payload),
            ValueType::Collection(collection) => pending.push(collection.element()),
            ValueType::Map(map) => pending.push(map.values()),
            ValueType::Composite(declaration) => {
                if followed.contains(&declaration) {
                    continue;
                }
                let Some(CompositeShape::Record(fields)) = types
                    .composite(declaration.clone())
                    .map(CompositeDeclaration::shape)
                else {
                    return true;
                };
                followed.push(declaration);
                pending.extend(fields.iter().map(|field| field.value_type()));
            }
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Integer
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Text(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::ClockReference
            | ValueType::Enum(_) => {}
        }
    }
    false
}

/// Whether `value_type` holds an object reference a footprint can bind.
fn binds_object(value_type: &ValueType) -> bool {
    let mut value_type = value_type;
    loop {
        match value_type {
            ValueType::Reference(_) => return true,
            ValueType::Option(payload) => value_type = payload,
            _ => return false,
        }
    }
}

impl<'a> ModelSystem<'a> {
    /// The footprint of `application` on `receiver` with the reference
    /// arguments `arguments`, derived from the object types the identities
    /// carry (FSpec FR-383) and instantiated.
    /// With `selected`, only the clauses it names are read (ADR-027 FT-1);
    /// with `None`, every clause of the operation.
    pub(super) fn footprint_for(
        &self,
        application: &Application,
        receiver: &ObjectReference,
        arguments: &[(String, Option<ObjectReference>)],
        selected: Option<&Arc<BTreeSet<NodeKey>>>,
    ) -> Result<Footprint, FootprintRefusal> {
        let types: Vec<(String, EffectiveId)> = arguments
            .iter()
            .filter_map(|(name, bound)| {
                bound
                    .as_ref()
                    .map(|bound| (name.clone(), bound.object_type().clone()))
            })
            .collect();
        let key = (
            receiver.object_type().clone(),
            application.text.clone(),
            types,
            selected.cloned(),
        );
        let reference_literals = self.reference_bindings.created_for_footprints();
        let mut cache = self
            .footprints
            .0
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let symbolic = cache
            .entry(key)
            .or_insert_with_key(|(_, _, types, selected)| {
                let select = |clause| selected.as_ref().is_none_or(|set| set.contains(&clause));
                let selected = if let Some(package) = self.source_package() {
                    derive_selected_footprint_with_reference_literals(
                        package,
                        &self.model,
                        receiver.object_type().clone(),
                        application.declaring.clone(),
                        &application.declaration,
                        types,
                        &reference_literals,
                        &select,
                    )
                } else {
                    self.evaluator().selected_footprint(
                        &self.model,
                        receiver.object_type().clone(),
                        application.declaring.clone(),
                        &application.declaration,
                        types,
                        &reference_literals,
                        &select,
                    )
                };
                match selected {
                    Err(FootprintRefusal::UnsupportedForm { .. }) => {
                        if let Some(package) = self.source_package() {
                            derive_attempt_footprint_fallback_with_reference_literals(
                                package,
                                &self.model,
                                receiver.object_type().clone(),
                                application.declaring.clone(),
                                &application.declaration,
                                types,
                                &reference_literals,
                                &select,
                            )
                        } else {
                            self.evaluator().attempt_footprint_fallback(
                                &self.model,
                                receiver.object_type().clone(),
                                application.declaring.clone(),
                                &application.declaration,
                                types,
                                &reference_literals,
                                &select,
                            )
                        }
                    }
                    derived => derived,
                }
            });
        symbolic
            .as_ref()
            .map(|symbolic| instantiate(symbolic, receiver, arguments))
            .map_err(Clone::clone)
    }

    /// The footprint of `transition` (FR-155 "Instantiation"): the operation's
    /// symbolic footprint with the receiver replaced by the transition's
    /// receiver and each reference parameter by its argument. It reads the
    /// transition's canonical texts alone, so a disabled transition, or one
    /// over an object that does not exist yet, has a footprint, and it
    /// depends on the checked package and the transition identity alone.
    ///
    /// # Errors
    ///
    /// [`FootprintError::Refused`] when the operation's clauses read through a
    /// form with no footprint rule, and [`FootprintError::UnknownTransition`]
    /// when the transition names no operation of its receiver's type, or a
    /// receiver or reference argument that is no reference text.
    pub fn footprint(&self, transition: &ModelTransition) -> Result<Footprint, FootprintError> {
        self.footprint_selecting(transition, None)
    }

    /// What enumerating the records of `value_type` reads (ADR-027 FT-3): a
    /// type that holds an object reference ranges over the objects of the
    /// state, so it reads the any-object membership of every population;
    /// any other type reads nothing.
    pub(crate) fn record_reads(&self, value_type: &ValueType) -> BTreeSet<Location> {
        if !holds_reference(value_type, self.types) {
            return BTreeSet::new();
        }
        self.model
            .populations()
            .into_iter()
            .map(|population| Location::AnyMembership {
                population: population.key,
            })
            .collect()
    }

    /// ST-16 and ST-17 observe membership and preconditions before trying
    /// any post-state. The original derivation resolves these against the
    /// operation and receiver. No part of its model frame is written.
    #[implements("FR-893-AC-6")]
    pub(crate) fn dispatch_footprint<E>(
        &self,
        derive: impl FnOnce(&Arc<BTreeSet<NodeKey>>) -> Result<Footprint, E>,
    ) -> Result<Footprint, E> {
        let mut footprint = derive(&self.clauses.precondition_ids)?;
        footprint.writes.clear();
        Ok(footprint)
    }

    /// [`Self::footprint`] over only the clauses `selected` names: a protocol
    /// attempt's application with the contracts its node selects (ADR-027
    /// FT-1).
    pub(crate) fn footprint_selecting(
        &self,
        transition: &ModelTransition,
        selected: Option<&Arc<BTreeSet<NodeKey>>>,
    ) -> Result<Footprint, FootprintError> {
        let unknown = || FootprintError::UnknownTransition;
        let receiver = transition
            .receiver()
            .and_then(parse_reference)
            .ok_or_else(unknown)?;
        let application = self
            .applications
            .get(receiver.object_type())
            .and_then(|applications| {
                applications
                    .iter()
                    .find(|application| application.text == transition.operation())
            })
            .ok_or_else(unknown)?;

        // A timed transition carries one place argument per `Clock`
        // parameter after its data arguments (FR-230 "Operation
        // parameters"); a footprint reads the data arguments.
        let declared = application.declaration.parameters().len()
            + application.declaration.clock_parameters().len();
        if declared != transition.arguments().len()
            && application.declaration.parameters().len() != transition.arguments().len()
        {
            return Err(unknown());
        }
        let mut arguments = Vec::new();
        for ((name, value_type), text) in application
            .declaration
            .parameters()
            .iter()
            .zip(transition.arguments())
        {
            if binds_object(value_type) {
                arguments.push((
                    name.clone(),
                    parse_optional_reference(text).ok_or_else(unknown)?,
                ));
            }
        }
        Ok(self.footprint_for(application, &receiver, &arguments, selected)?)
    }

    /// Whether every operation of the subject has a derivable footprint, each
    /// reference parameter taken at its declared type. A partial-order run
    /// asks for this before it expands a state, so an operation whose clauses
    /// read through a form with no footprint rule refuses the run instead of
    /// stopping an expansion.
    ///
    /// # Errors
    ///
    /// [`FootprintError::Refused`] naming the first clause with no rule.
    pub fn check_footprints_derivable(&self) -> Result<(), FootprintError> {
        for (receiver_type, applications) in &self.applications {
            for application in applications {
                let arguments: Vec<(String, EffectiveId)> = application
                    .declaration
                    .parameters()
                    .iter()
                    .filter_map(|(name, value_type)| {
                        declared_target(value_type).map(|target| (name.clone(), target))
                    })
                    .collect();
                self.evaluator().footprint(
                    &self.model,
                    receiver_type.clone(),
                    application.declaring.clone(),
                    &application.declaration,
                    &arguments,
                )?;
            }
        }
        Ok(())
    }

    /// FR-156 "Visibility": the locations the state constraint `name` reads.
    /// The constraint is evaluated for every object of its context type, so
    /// its reads are on any object.
    ///
    /// # Errors
    ///
    /// [`FootprintError::UnknownConstraint`] when the package declares no
    /// such clause, and [`FootprintError::Refused`] when the clause reads
    /// through a form FSpec FR-383 gives no footprint rule.
    pub fn constraint_reads(&self, name: &str) -> Result<BTreeSet<Location>, FootprintError> {
        let BodyReads {
            reads: mut symbolic,
            literals,
        } = self
            .evaluator()
            .constraint_reads(&self.model, name)
            .ok_or(FootprintError::UnknownConstraint)??;
        self.add_literal_memberships(&literals, &mut symbolic);
        Ok(symbolic
            .iter()
            .filter_map(|location| lower(location, &|_| None))
            .collect())
    }

    /// ADR-027 FT-3: the model locations a protocol expression `body`, typed
    /// over the binders `parameters` in slot order, reads: for each field
    /// read, the field of every object of the subject's universe whose type
    /// declares it (the field on any object when none does), and its
    /// membership reads.
    ///
    /// # Errors
    ///
    /// [`FootprintError::Refused`] when the expression reads through a form
    /// FSpec FR-383 gives no footprint rule.
    #[implements("FR-216-AC-6")]
    pub(crate) fn slot_reads(
        &self,
        name: &str,
        parameters: &[(String, ValueType)],
        body: &filament_checked::CheckedBody,
    ) -> Result<BTreeSet<Location>, FootprintError> {
        let symbolic = self
            .evaluator()
            .slot_reads(&self.model, name, parameters, body.root())?;
        Ok(self.slot_read_locations(BodyReads {
            reads: symbolic,
            literals: reference_literals_of(body.root()),
        }))
    }

    /// The native predicate counterpart of source slot reads. Selection and
    /// derivation retain their typed package failures and all-universe scope.
    #[implements("FR-216-AC-6", "FR-1048-AC-5")]
    pub(crate) fn package_slot_reads(
        &self,
        name: &str,
        slot: &crate::value::ProtocolSlot,
    ) -> Result<BTreeSet<Location>, super::ProtocolNodeReadError> {
        let reads = self
            .evaluator()
            .package_protocol_slot_reads(&self.model, name, slot)?;
        Ok(self.slot_read_locations(reads))
    }

    #[implements("FR-216-AC-6")]
    fn slot_read_locations(
        &self,
        BodyReads {
            reads: mut symbolic,
            literals,
        }: BodyReads,
    ) -> BTreeSet<Location> {
        self.add_literal_memberships(&literals, &mut symbolic);
        symbolic
            .iter()
            .filter_map(|location| lower(location, &|_| None))
            .flat_map(|location| match location {
                Location::AnyField { field } => match self.universe_declaring(&field) {
                    Some(objects) => objects
                        .into_iter()
                        .map(|object| Location::Field {
                            object,
                            field: field.clone(),
                        })
                        .collect(),
                    None => vec![Location::AnyField { field }],
                },
                other => vec![other],
            })
            .collect()
    }

    /// ADR-025 MA-1: the model locations the constraint `body` of a protocol
    /// node reads, typed over the protocol's binders `parameters` in slot
    /// order (slot 0 the `over` input, bound to `over`). A field read of the
    /// input is a read of `over`'s field; a field read through another
    /// binder is a read of the field of every object of the universe that
    /// declares it.
    ///
    /// # Errors
    ///
    /// [`FootprintError::Refused`] when the expression reads through a form
    /// FSpec FR-383 gives no footprint rule.
    pub(crate) fn node_reads(
        &self,
        name: &str,
        parameters: &[(String, ValueType)],
        body: &filament_checked::CheckedBody,
        over: Option<&ObjectReference>,
    ) -> Result<Option<BTreeSet<Location>>, FootprintError> {
        let symbolic = self
            .evaluator()
            .node_reads(&self.model, name, parameters, body.root())?;
        Ok(self.node_read_locations(
            BodyReads {
                reads: symbolic,
                literals: reference_literals_of(body.root()),
            },
            over,
        ))
    }

    /// MA-1 over the package's native projected constraint and binder frame.
    pub(crate) fn package_node_reads(
        &self,
        name: &str,
        slot: &crate::value::ProtocolSlot,
        over_key: &NodeKey,
        over: Option<&ObjectReference>,
    ) -> Result<Option<BTreeSet<Location>>, super::ProtocolNodeReadError> {
        let reads = self.evaluator().package_protocol_node_reads(
            &self.model,
            name,
            slot,
            Some(over_key),
        )?;
        Ok(self.node_read_locations(reads, over))
    }

    fn node_read_locations(
        &self,
        BodyReads {
            reads: mut symbolic,
            literals,
        }: BodyReads,
        over: Option<&ObjectReference>,
    ) -> Option<BTreeSet<Location>> {
        self.add_literal_memberships(&literals, &mut symbolic);
        if over.is_none() && !symbolic.is_empty() {
            return None;
        }
        Some(
            symbolic
                .iter()
                .filter_map(|location| {
                    lower(location, &|bound| match bound {
                        FootprintObject::Receiver => over.cloned(),
                        FootprintObject::Param(_) => None,
                    })
                })
                .flat_map(|location| match location {
                    Location::AnyField { field } => match self.universe_declaring(&field) {
                        Some(objects) => objects
                            .into_iter()
                            .map(|object| Location::Field {
                                object,
                                field: field.clone(),
                            })
                            .collect(),
                        None => vec![Location::AnyField { field }],
                    },
                    other => vec![other],
                })
                .collect(),
        )
    }

    /// FR-156 "Atom footprints": the symbolic locations the `holds` atom
    /// whose checked condition is `condition` reads, with the clause's `over`
    /// parameter `over` as the receiver. A [`ModelLetters`] over a checked
    /// package answers its `reads` with this.
    ///
    /// [`ModelLetters`]: crate::model_subject::ModelLetters
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] when the condition reads through a form FSpec
    /// FR-383 gives no footprint rule.
    pub fn atom_reads(
        &self,
        over: &(String, ValueType),
        condition: CheckedNode<'_>,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let mut reads = self.evaluator().atom_reads(&self.model, over, condition)?;
        self.add_reference_literal_memberships(condition, &mut reads);
        Ok(reads)
    }

    /// FR-156, FR-940 "Package form of a state-graph claim": the symbolic
    /// locations the predicate of `role` of `claim` reads, with the claim's
    /// `over` parameter as the receiver; none for the constant `true`. The
    /// source route derives them from the checked body, the package route
    /// from the predicate node's reader projection through the evaluator
    /// port, by the one derivation.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as [`Self::atom_reads`] refuses.
    pub fn state_graph_reads(
        &self,
        claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
        role: filament_checked::model::state_graph::PredicateRole,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        use filament_checked::model::state_graph::PredicateRole;
        let (from, target) = claim.form().node_predicates();
        let predicate = match role {
            PredicateRole::From => from,
            PredicateRole::Target => Some(target),
        };
        let Some(over) = claim.over() else {
            return Ok(BTreeSet::new());
        };
        let parameter = (
            over.name().to_owned(),
            ValueType::Reference(over.object().clone()),
        );
        match predicate {
            None => Ok(BTreeSet::new()),
            Some(predicate) if predicate.package().is_some() => {
                let occurrence = claim.occurrence().ok_or(FootprintRefusal::Unresolved {
                    what: "package-form state-graph claim occurrence",
                })?;
                let BodyReads {
                    reads: mut symbolic,
                    literals,
                } = self
                    .evaluator()
                    .state_graph_reads(&self.model, occurrence, role)?;
                self.add_literal_memberships(&literals, &mut symbolic);
                Ok(symbolic)
            }
            Some(predicate) => match predicate.body() {
                Some(body) => self.atom_reads(&parameter, body),
                None => Ok(BTreeSet::new()),
            },
        }
    }

    /// FR-156 "Atom footprints" over the package route: the symbolic
    /// locations the `holds` atom at use `position` of the temporal clause
    /// `clause` reads, read from the package's own nodes through the port, with
    /// the membership reads of the created reference literals it names.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation refuses.
    pub fn holds_reads(
        &self,
        clause: &NodeKey,
        position: usize,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let BodyReads {
            reads: mut symbolic,
            literals,
        } = self
            .evaluator()
            .holds_reads(&self.model, clause, position)?;
        self.add_literal_memberships(&literals, &mut symbolic);
        Ok(symbolic)
    }

    /// FR-125-AC-18, FR-337 over the package route: the symbolic locations the
    /// `when` guard of the `on each` activation of the temporal clause
    /// `clause` reads; none for a clause with no guard.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] as the derivation refuses.
    pub fn activation_guard_reads(
        &self,
        clause: &NodeKey,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let Some(BodyReads {
            reads: mut symbolic,
            literals,
        }) = self
            .evaluator()
            .activation_guard_reads(&self.model, clause)?
        else {
            return Ok(BTreeSet::new());
        };
        self.add_literal_memberships(&literals, &mut symbolic);
        Ok(symbolic)
    }

    /// The symbolic reads of a package capture initializer and memberships
    /// of reference literals it names, joined into activation visibility.
    #[implements("FR-337-AC-14")]
    pub fn capture_reads(
        &self,
        clause: &NodeKey,
        index: usize,
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let BodyReads {
            reads: mut symbolic,
            literals,
        } = self.evaluator().capture_reads(&self.model, clause, index)?;
        self.add_literal_memberships(&literals, &mut symbolic);
        Ok(symbolic)
    }

    /// FR-125-AC-18, FR-337: the symbolic locations the activation's
    /// expression `condition` (the `when` guard of an `on each` activation,
    /// or a capture's initializer) reads, with the `over` parameter first of
    /// `binders` as the receiver, then the trigger binder and the earlier
    /// captures in slot order.
    ///
    /// # Errors
    ///
    /// [`FootprintRefusal`] when the expression reads through a form FSpec
    /// FR-383 gives no footprint rule.
    pub fn guard_reads(
        &self,
        condition: CheckedNode<'_>,
        binders: &[(String, ValueType)],
    ) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        let mut reads = self
            .evaluator()
            .guard_reads(&self.model, binders, condition)?;
        self.add_reference_literal_memberships(condition, &mut reads);
        Ok(reads)
    }

    /// Adds the subject-dependent membership reads of created reference
    /// literals. Fixed literals are constants; their bound value contributes
    /// no model-state location.
    fn add_reference_literal_memberships(
        &self,
        root: CheckedNode<'_>,
        reads: &mut BTreeSet<SymbolicLocation>,
    ) {
        self.add_literal_memberships(&reference_literals_of(root), reads);
    }

    /// [`Self::add_reference_literal_memberships`] for the literals a port
    /// derivation reports, whichever route holds the body.
    pub(crate) fn add_literal_memberships(
        &self,
        literals: &[(EffectiveId, Vec<u8>)],
        reads: &mut BTreeSet<SymbolicLocation>,
    ) {
        for (object_type, identity) in literals {
            if let Some(ReferenceBinding::CreatedObject { populations, .. }) =
                self.reference_bindings.get(object_type, identity)
            {
                reads.extend(
                    populations
                        .iter()
                        .cloned()
                        .map(|population| SymbolicLocation::AnyMembership { population }),
                );
            }
        }
    }

    /// FR-156 "Atom footprints": the locations an atom reads for `instance`
    /// at `state`, from the atom's symbolic reads, which name the instance's
    /// object as the receiver. An instance whose object `state` does not
    /// hold reads the field on any object and the population's membership of
    /// any object: a dependence kept, never an independence denied.
    pub fn atom_locations(
        &self,
        reads: &BTreeSet<SymbolicLocation>,
        instance: &ModelInstance,
        state: &ModelSimState,
    ) -> BTreeSet<Location> {
        let object = state
            .state()
            .populations
            .get(&instance.population)
            .and_then(|objects| objects.get(instance.key.as_str()))
            .and_then(|object| {
                self.model
                    .object_reference(&object.type_identity, &instance.key)
                    .ok()
            });
        reads
            .iter()
            .filter_map(|location| match (location, &object) {
                (
                    SymbolicLocation::Field {
                        object: FootprintObject::Receiver,
                        field,
                    },
                    None,
                ) => Some(Location::AnyField {
                    field: field.clone(),
                }),
                (
                    SymbolicLocation::Membership {
                        population,
                        object: FootprintObject::Receiver,
                    },
                    None,
                ) => Some(Location::AnyMembership {
                    population: population.clone(),
                }),
                _ => lower(location, &|bound| match bound {
                    FootprintObject::Receiver => object.clone(),
                    FootprintObject::Param(_) => None,
                }),
            })
            .collect()
    }

    /// Expand `state` for a partial-order run (FR-155 "Read enforcement"):
    /// as [`Self::successors_within`] with nothing withheld, a read outside
    /// a step's footprint stopping the expansion as an internal failure.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] as `successors` returns it, or
    /// `runtime_invariant`/`established-invariant-broken` when a step reads
    /// outside its footprint or a transition has none.
    pub fn successors_enforced(
        &self,
        state: &ModelSimState,
    ) -> Result<Expansion<ModelTransition, ModelSimState, super::ModelFinding>, ExpansionStop> {
        self.successors_within(state, &|_| BTreeSet::new())
            .map_err(|stopped| match stopped {
                WithinStop::Expansion(stop) => stop,
                WithinStop::Footprint(_) | WithinStop::Violation(_) => stop(BROKEN),
            })
    }

    /// Expand `state` as `successors` does, holding every step's `pre` and
    /// `post` clauses to its derived footprint less the locations `withhold`
    /// names for it (FR-155 "Read enforcement"). The engine withholds
    /// nothing; withholding a location shows what a step reads beyond a
    /// narrower footprint, and a footprint can only shrink.
    ///
    /// # Errors
    ///
    /// [`WithinStop::Violation`] when a clause reads a location outside the
    /// footprint, [`WithinStop::Footprint`] when a transition has none, and
    /// [`WithinStop::Expansion`] when the expansion stops as `successors`
    /// stops it.
    pub fn successors_within(
        &self,
        state: &ModelSimState,
        withhold: &dyn Fn(&ModelTransition) -> BTreeSet<Location>,
    ) -> Result<Expansion<ModelTransition, ModelSimState, super::ModelFinding>, WithinStop> {
        self.successors_within_using(state, withhold, None)
    }

    /// [`Self::successors_within`] with the selected worker-local scalar
    /// evaluator carried into every clause call.
    pub(crate) fn successors_within_with_binding(
        &self,
        state: &ModelSimState,
        withhold: &dyn Fn(&ModelTransition) -> BTreeSet<Location>,
        binding: &dyn super::BoundScalarEvaluator,
    ) -> Result<Expansion<ModelTransition, ModelSimState, super::ModelFinding>, WithinStop> {
        self.successors_within_using(state, withhold, Some(binding))
    }

    fn successors_within_using(
        &self,
        state: &ModelSimState,
        withhold: &dyn Fn(&ModelTransition) -> BTreeSet<Location>,
        binding: Option<&dyn super::BoundScalarEvaluator>,
    ) -> Result<Expansion<ModelTransition, ModelSimState, super::ModelFinding>, WithinStop> {
        let enforcement = Enforcement {
            withhold,
            fault: RefCell::new(None),
        };
        match super::walk::expand_state_with_binding(self, state, Some(&enforcement), binding) {
            Ok(expansion) => Ok(expansion),
            Err(stopped) => Err(match enforcement.fault.into_inner() {
                Some(Fault::Footprint(error)) => WithinStop::Footprint(error),
                Some(Fault::Violation(violation)) => WithinStop::Violation(violation),
                None => WithinStop::Expansion(stopped),
            }),
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::{binds_object, holds_reference};
    use filament_exact::ValueType;
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference names no object, so it holds no
    /// object reference a footprint can bind.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_holds_no_object_reference() {
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        assert!(!holds_reference(&ValueType::ClockReference, &types));
        assert!(!binds_object(&ValueType::ClockReference));
    }
}

#[cfg(test)]
mod walk_tests {
    use super::super::frames::shapes::{on_small_stack, Rng};
    use super::{binds_object, declared_target, holds_reference};
    use filament_exact::{CollectionKind, CollectionType, MapType, NodeKey, Presence, ValueType};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration, TypeEnvironment,
    };
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;

    /// The recursive body [`holds_reference`] replaced, with its stack of
    /// records being followed.
    fn recursive(
        value_type: &ValueType,
        types: &TypeEnvironment,
        visiting: &mut Vec<NodeKey>,
    ) -> bool {
        match value_type {
            ValueType::Reference(_) | ValueType::Population(_) => true,
            ValueType::Option(payload) => recursive(payload, types, visiting),
            ValueType::Collection(collection) => recursive(collection.element(), types, visiting),
            ValueType::Composite(declaration) => {
                if visiting.contains(declaration) {
                    return false;
                }
                let Some(CompositeShape::Record(fields)) = types
                    .composite(declaration.clone())
                    .map(CompositeDeclaration::shape)
                else {
                    return true;
                };
                visiting.push(declaration.clone());
                let holds = fields
                    .iter()
                    .any(|field| recursive(field.value_type(), types, visiting));
                visiting.pop();
                holds
            }
            ValueType::Map(map) => recursive(map.values(), types, visiting),
            _ => false,
        }
    }

    fn record(index: usize) -> NodeKey {
        crate::test_ids::node_key(format!("record{index}"))
    }

    /// Four records whose fields name each other (cycles included), a
    /// tuple, and the leaf types.
    fn environment(rng: &mut Rng) -> TypeEnvironment {
        let records = (0..4).map(|index| {
            let fields = (0..rng.below(3))
                .map(|field| {
                    // The environment declares no object type, so the field
                    // that holds is the tuple; a record names a record only
                    // under an `Option`, which the recursion rule admits.
                    let value_type = match rng.below(4) {
                        0 => ValueType::Boolean,
                        1 => ValueType::Composite(record(4)),
                        _ => ValueType::option(ValueType::Composite(record(rng.below(5)))),
                    };
                    FieldDeclaration::new(format!("f{field}"), value_type, Presence::Required)
                })
                .collect();
            CompositeDeclaration::new(
                record(index),
                format!("R{index}"),
                CompositeShape::Record(fields),
            )
        });
        let tuple = CompositeDeclaration::new(
            record(4),
            "T",
            CompositeShape::Tuple(vec![ValueType::Boolean]),
        );
        TypeEnvironment::new(records.chain([tuple]), []).expect("the records admit")
    }

    fn random_type(rng: &mut Rng, depth: usize) -> ValueType {
        let choice = if depth == 0 { 0 } else { rng.below(5) };
        match choice {
            1 => ValueType::option(random_type(rng, depth - 1)),
            2 => ValueType::collection(CollectionType::new(
                CollectionKind::Sequence,
                random_type(rng, depth - 1),
                None,
            )),
            3 => ValueType::map(
                MapType::new(ValueType::Integer, random_type(rng, depth - 1), None)
                    .expect("an integer key is a leaf"),
            ),
            _ => match rng.below(5) {
                0 => ValueType::Boolean,
                1 => ValueType::Reference(crate::test_ids::effective_id(b"Thing")),
                _ => ValueType::Composite(record(rng.below(6))),
            },
        }
    }

    /// Whether a type holds a reference equals the recursive body's answer
    /// on random types over records that contain each other, a tuple and an
    /// undeclared record.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn holds_reference_matches_the_recursive_body() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let (mut held, mut not_held) = (0, 0);
        for _ in 0..2000 {
            let types = environment(&mut rng);
            let depth = 1 + rng.below(5);
            let value_type = random_type(&mut rng, depth);
            let expected = recursive(&value_type, &types, &mut Vec::new());
            assert_eq!(holds_reference(&value_type, &types), expected);
            if expected {
                held += 1;
            } else {
                not_held += 1;
            }
        }
        assert!(held > 100 && not_held > 100, "{held} held, {not_held} not");
    }

    /// A reference under 100,000 options binds and holds; a Boolean under
    /// 100,000 options, collections and map values does not, on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn type_walks_take_a_100000_deep_type_on_a_small_stack() {
        on_small_stack(|| {
            let target = crate::test_ids::effective_id(b"Thing");
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let mut optional = ValueType::Reference(target.clone());
            for _ in 0..DEPTH {
                optional = ValueType::option(optional);
            }
            assert!(binds_object(&optional));
            assert_eq!(declared_target(&optional), Some(target));
            assert!(holds_reference(&optional, &types));

            let mut nested = ValueType::Boolean;
            for level in 0..DEPTH {
                nested = match level % 3 {
                    0 => ValueType::option(nested),
                    1 => ValueType::collection(CollectionType::new(
                        CollectionKind::Bag,
                        nested,
                        None,
                    )),
                    _ => ValueType::map(
                        MapType::new(ValueType::Integer, nested, None)
                            .expect("an integer key is a leaf"),
                    ),
                };
            }
            assert!(!binds_object(&nested));
            assert_eq!(declared_target(&nested), None);
            assert!(!holds_reference(&nested, &types));
        });
    }
}
