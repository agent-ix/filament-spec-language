// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-140 (ADR-020 RM-2, RM-3, RM-7): `map(s)`, the abstract state a
//! concrete state maps to.
//!
//! Each abstract population is the key-preserving image of its source
//! population. Each image object has the abstract type whose object row names
//! the concrete object's most-specific type, and each visible field is the
//! value of its row, evaluated by the one clause evaluator over the concrete
//! state's synthesized observation with `self` bound to the concrete object
//! and a fresh meter per evaluation. A reference value maps to the reference
//! with the same key, and a whole-population reference row maps element by
//! element.
//!
//! The rows are read in an order that does not depend on how they were
//! written: populations by abstract population node-key digest, objects by ascending key, and
//! per object its object row, then its field rows by ascending field name as
//! UTF-8 bytes. Every row is read, because an internal fault in any of them
//! outranks every row outcome; of the row outcomes the first undefined one
//! outranks the first undetermined one (FSpec FR-377 "Failure precedence").

use std::collections::BTreeMap;

use super::read::{FieldMapping, ObjectMapping, PopulationMapping, RefinementRead};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    EffectiveId, FieldValue, ObjectReference, UnionMember, UnionValue, Value, ValueType,
};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::CompositeShape;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem, RowReading, StateObservation};
use fsl_eval::temporal::UndefinedCause;
use fsl_semantics::model::state::{ModelState, StateField, StateObject};
use ix_trace_rs::implements;

use crate::refinement::history::HistoryValues;

/// An object of a population, by the population and the object's key.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ObjectKey {
    /// The object's population.
    pub population: DeclarationKey,
    /// The object's key in that population.
    pub key: String,
}

/// The mapping row a failure is about (FR-140 `MappingRowRef`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MappingRowRef {
    /// A visible field row of an object row.
    Field {
        /// The abstract object type the row is of.
        object_type: DeclarationKey,
        /// The abstract field the row defines.
        field: DeclarationKey,
    },
    /// The object map itself: the object row of a concrete object's
    /// most-specific type, which names the abstract type it maps to.
    Object {
        /// The concrete most-specific type.
        concrete_type: DeclarationKey,
    },
    /// An expression of a `step` row, evaluated over the concrete pre-state.
    Argument {
        /// The concrete operation the row is for.
        operation: DeclarationKey,
        /// The expression.
        argument: StepArgument,
    },
    /// The update of a history field by one concrete operation (FR-138).
    History {
        /// The concrete object type the field is added to.
        object_type: DeclarationKey,
        /// The history field.
        field: String,
        /// The concrete operation whose update it is.
        operation: DeclarationKey,
    },
}

/// Which expression of an abstract-operation `step` row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StepArgument {
    /// The receiver.
    Receiver,
    /// The abstract parameter at this zero-based position; a `_` argument
    /// has no expression.
    Parameter(usize),
}

/// An abstract field a refinement leaves open, on one abstract object
/// (ADR-020 AX-2).
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct HiddenSlot {
    /// The abstract object.
    pub object: ObjectKey,
    /// The abstract field no row defines.
    pub field: DeclarationKey,
}

/// Why a row evaluation gave no value and no refutation (ADR-020 RE-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EvalFailure {
    /// The evaluator refused the row or ran out of meter.
    Evaluation(Box<ClauseOutcome>),
    /// No object row names the concrete object's most-specific type.
    UnmappedType(DeclarationKey),
    /// A history update's value lies outside the field's declared type
    /// (FR-138).
    OutOfType,
}

/// A mapping row that is refused or incomplete (FR-140 `MappingUndetermined`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MappingUndetermined {
    /// The row the mapping could not evaluate.
    pub row: MappingRowRef,
    /// The concrete object it was evaluated for.
    pub object: Option<ObjectKey>,
    /// Why.
    pub cause: EvalFailure,
}

/// Why `map_state` returned no state (FR-140).
#[derive(Clone, Debug)]
pub enum MappingFailure {
    /// A row evaluated undefined: the refinement is refuted at this state
    /// (ADR-020 RE-5).
    Undefined {
        /// The row.
        row: MappingRowRef,
        /// The concrete object it was evaluated for.
        object: Option<ObjectKey>,
        /// The evaluator's undefined cause.
        cause: Box<UndefinedCause>,
    },
    /// A row was refused or incomplete: the mapping is undetermined here
    /// (ADR-020 RE-4).
    Undetermined(MappingUndetermined),
    /// A system that is not the refinement's own was passed:
    /// `invalid_runtime_input`/`wrong-role-mapping`. It is not a verdict;
    /// the caller passed the wrong system, an internal fault of the calling
    /// code (FR-141).
    WrongSystem(CatalogCode),
    /// The evaluator hit an internal fault, with this catalog code. It is
    /// no row's outcome and takes no part in the failure order; the item
    /// settles `failed` (FSpec FR-383).
    Fault(CatalogCode),
}

/// The abstract state a concrete state maps to.
#[derive(Clone, Debug)]
pub struct MappedState {
    /// The abstract state with every hidden field unset.
    pub visible: ModelState,
    /// The abstract fields left open, in (object, field) order.
    pub hidden: Vec<HiddenSlot>,
}

/// `invalid_runtime_input`/`wrong-role-mapping`: a system over another model
/// than the refinement's.
const WRONG_ROLE_MAPPING: CatalogCode =
    CatalogCode::new("invalid_runtime_input", "wrong-role-mapping");

/// `runtime_invariant`/`established-invariant-broken`: the concrete state
/// names an object its own system cannot reference.
pub(super) const BROKEN_INVARIANT: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");

/// The first row outcome of each kind, in reading order.
#[derive(Default)]
pub(super) struct Outcomes {
    undefined: Option<MappingFailure>,
    undetermined: Option<MappingFailure>,
}

impl Outcomes {
    /// Keep `failure` when no earlier one of its kind was kept.
    pub(super) fn record(&mut self, failure: MappingFailure) {
        let slot = match failure {
            MappingFailure::Undefined { .. } => &mut self.undefined,
            MappingFailure::Undetermined(_) => &mut self.undetermined,
            MappingFailure::WrongSystem(_) | MappingFailure::Fault(_) => return,
        };
        slot.get_or_insert(failure);
    }

    /// The failure that outranks the rest: the first undefined row, else the
    /// first undetermined one.
    pub(super) fn first(self) -> Option<MappingFailure> {
        self.undefined.or(self.undetermined)
    }

    /// Both kept outcomes, the undefined one first.
    pub(super) fn into_failures(self) -> impl Iterator<Item = MappingFailure> {
        self.undefined.into_iter().chain(self.undetermined)
    }
}

/// FR-140: `map(state)`, the abstract state that the concrete `state` of
/// `concrete_system` maps to under `refinement`, built in `abstract_system`'s
/// state model. A function of its inputs only.
///
/// The rows are evaluated by the concrete package's clause evaluator over the
/// concrete state's observation, which only `concrete_system` holds, so it is
/// a parameter beside FR-140's listed inputs. A row reads a history field
/// (FR-138) from `history`, the values at `state`.
///
/// # Errors
///
/// [`MappingFailure::WrongSystem`] before any row is read when a system is
/// not over its model; [`MappingFailure::Fault`] at once for an internal
/// fault; otherwise [`MappingFailure::Undefined`] for the first row that
/// evaluates undefined, else [`MappingFailure::Undetermined`] for the first
/// that is refused or incomplete, in the reading order above. Neither
/// returns a partial state.
#[implements("FR-140-AC-1")]
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes MappingFailure's shape: a row, an object and the evaluator's cause"
)]
pub fn map_state(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    state: &ModelState,
    history: &HistoryValues,
) -> Result<MappedState, MappingFailure> {
    check_systems(refinement, concrete_system, abstract_system)?;
    let populations = ordered_populations(refinement.populations().collect());
    let mut visible = ModelState {
        populations: BTreeMap::new(),
        extents: Vec::new(),
    };
    let mut hidden = Vec::new();
    let mut outcomes = Outcomes::default();
    // The concrete state's observation, built once for every row read.
    let mut observed: Option<StateObservation> = None;
    for row in populations {
        let mut image = BTreeMap::new();
        for (key, object) in state
            .populations
            .get(row.concrete_population())
            .into_iter()
            .flat_map(|objects| objects.iter())
        {
            let at = ObjectKey {
                population: row.concrete_population().clone(),
                key: key.to_string(),
            };
            // Of the rows that name the object's type, the first whose
            // abstract type the abstract population admits (ADR-020 RM-2,
            // RM-3): a concrete type that two abstract populations map is the
            // source of one abstract object in each.
            let admits = |candidate: &&dyn ObjectMapping| {
                abstract_system
                    .populations()
                    .iter()
                    .find(|population| &population.key == row.abstract_population())
                    .is_none_or(|population| {
                        population.member_types.iter().any(|member| {
                            abstract_system.type_conforms(candidate.abstract_type(), member)
                        })
                    })
            };
            // Among the admitted rows one no other row is more specific than:
            // an admitted row whose abstract type is a proper subtype of
            // another's outranks it, whatever the source order (FR-140-AC-18);
            // rows no one outranks keep source order.
            let admitted: Vec<&dyn ObjectMapping> = refinement
                .objects()
                .filter(|candidate| candidate.concrete_type() == &object.type_identity)
                .filter(admits)
                .collect();
            let outranks = |sub: &dyn ObjectMapping, sup: &dyn ObjectMapping| {
                abstract_system.type_conforms(sub.abstract_type(), sup.abstract_type())
                    && !abstract_system.type_conforms(sup.abstract_type(), sub.abstract_type())
            };
            let Some(object_row) = admitted
                .iter()
                .copied()
                .find(|row| !admitted.iter().any(|other| outranks(*other, *row)))
                .or_else(|| admitted.first().copied())
            else {
                outcomes.record(unmapped(&object.type_identity, at));
                continue;
            };
            let observation = match &observed {
                Some(observation) => observation,
                None => observed.insert(
                    concrete_system
                        .observe_with_history(
                            state,
                            history
                                .environment(concrete_system, state)
                                .map_err(MappingFailure::Fault)?,
                        )
                        .map_err(|stop| MappingFailure::Fault(stop.cause))?,
                ),
            };
            if let Some(mapped) = map_object(
                refinement,
                concrete_system,
                abstract_system,
                observation,
                (object_row, &at),
                &mut outcomes,
            )? {
                for field in object_row.hidden() {
                    hidden.push(HiddenSlot {
                        object: ObjectKey {
                            population: row.abstract_population().clone(),
                            key: key.to_string(),
                        },
                        field: field.clone(),
                    });
                }
                image.insert(key.clone(), std::sync::Arc::new(mapped));
            }
        }
        visible.populations.insert(
            row.abstract_population().clone(),
            std::sync::Arc::new(image),
        );
    }
    if let Some(failure) = outcomes.first() {
        return Err(failure);
    }
    hidden.sort();
    Ok(MappedState { visible, hidden })
}

/// The model-node digest order FR-140 uses for the population rows it reads.
fn ordered_populations(
    mut populations: Vec<&dyn PopulationMapping>,
) -> Vec<&dyn PopulationMapping> {
    populations.sort_by_key(|row| row.order_key().clone());
    populations
}

/// The identities of the two domain packages `refinement` maps between,
/// concrete first, read off the declarations its rows name; `None` for a
/// refinement with no population or object row.
pub(crate) fn subject_models(refinement: &dyn RefinementRead) -> Option<(&str, &str)> {
    refinement.subject_models()
}

/// Check that `concrete_system` is over the refinement's concrete model and
/// `abstract_system` over its abstract one.
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes MappingFailure's shape: a row, an object and the evaluator's cause"
)]
fn check_systems(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
) -> Result<(), MappingFailure> {
    let over = |system: &ModelSystem<'_>, model: &str| system.model() == Some(model);
    match subject_models(refinement) {
        Some((concrete, abstracted))
            if !(over(concrete_system, concrete) && over(abstract_system, abstracted)) =>
        {
            Err(MappingFailure::WrongSystem(WRONG_ROLE_MAPPING))
        }
        _ => Ok(()),
    }
}

/// The population and key of `reference` in `state`: the object of that key
/// whose most-specific type is the reference's.
pub(super) fn object_of(
    system: &ModelSystem<'_>,
    state: &ModelState,
    reference: &ObjectReference,
) -> Option<ObjectKey> {
    let type_key = system.type_key_of(reference)?;
    state.populations.iter().find_map(|(population, objects)| {
        objects
            .get(reference.object().as_str())
            .filter(|object| object.type_identity == *type_key)
            .map(|_| ObjectKey {
                population: population.clone(),
                key: reference.object().as_str().to_owned(),
            })
    })
}

/// The failure of a concrete object whose type no object row maps. S3
/// requires an object row for each abstract type, not for each concrete
/// subtype a source population may hold, so the case is reported as a row
/// that cannot be evaluated, never as a dropped object.
fn unmapped(concrete_type: &DeclarationKey, at: ObjectKey) -> MappingFailure {
    MappingFailure::Undetermined(MappingUndetermined {
        row: MappingRowRef::Object {
            concrete_type: concrete_type.clone(),
        },
        object: Some(at),
        cause: EvalFailure::UnmappedType(concrete_type.clone()),
    })
}

/// The abstract object that the concrete object at `at` maps to, or `None`
/// once a row of it is undefined or undetermined (recorded in `outcomes`).
///
/// # Errors
///
/// [`MappingFailure::Fault`] at once for an internal fault.
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes MappingFailure's shape: a row, an object and the evaluator's cause"
)]
fn map_object(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    observed: &StateObservation,
    (object_row, at): (&dyn ObjectMapping, &ObjectKey),
    outcomes: &mut Outcomes,
) -> Result<Option<StateObject>, MappingFailure> {
    let receiver = concrete_system
        .object_reference(object_row.concrete_type(), &at.key)
        .map_err(|_| MappingFailure::Fault(BROKEN_INVARIANT))?;
    let declared = abstract_system
        .fields_of(object_row.abstract_type())
        .ok_or(MappingFailure::Fault(BROKEN_INVARIANT))?;
    let mut rows: Vec<(&dyn FieldMapping, &StateField)> = object_row
        .fields()
        .map(|row| {
            declared
                .iter()
                .find(|field| &field.key == row.field())
                .map(|field| (row, field))
                .ok_or(MappingFailure::Fault(BROKEN_INVARIANT))
        })
        .collect::<Result<_, _>>()?;
    rows.sort_by(|left, right| left.1.name.as_bytes().cmp(right.1.name.as_bytes()));
    let mut fields = BTreeMap::new();
    let mut mapped = true;
    for (row, field) in rows {
        let reading = row
            .expression()
            .read(
                concrete_system,
                observed,
                vec![Value::Reference(receiver.clone())],
            )
            .map_err(|stop| MappingFailure::Fault(stop.cause))?;
        let value = match reading {
            RowReading::Value(value) => value,
            RowReading::Undefined(cause) => {
                outcomes.record(MappingFailure::Undefined {
                    row: field_ref(object_row, row),
                    object: Some(at.clone()),
                    cause: Box::new(cause),
                });
                mapped = false;
                continue;
            }
            RowReading::Undetermined(outcome) => {
                outcomes.record(undetermined(
                    object_row,
                    row,
                    at,
                    EvalFailure::Evaluation(Box::new(outcome)),
                ));
                mapped = false;
                continue;
            }
        };
        match lift_field(refinement, concrete_system, abstract_system, field, value) {
            Ok(Some(lifted)) => {
                fields.insert(row.field().clone(), lifted);
            }
            Ok(None) => {}
            Err(Lifting::Unmapped(concrete_type)) => {
                outcomes.record(undetermined(
                    object_row,
                    row,
                    at,
                    EvalFailure::UnmappedType(concrete_type),
                ));
                mapped = false;
            }
            Err(Lifting::Fault) => return Err(MappingFailure::Fault(BROKEN_INVARIANT)),
        }
    }
    Ok(mapped.then(|| StateObject {
        type_identity: object_row.abstract_type().clone(),
        fields,
    }))
}

fn field_ref(object_row: &dyn ObjectMapping, row: &dyn FieldMapping) -> MappingRowRef {
    MappingRowRef::Field {
        object_type: object_row.abstract_type().clone(),
        field: row.field().clone(),
    }
}

fn undetermined(
    object_row: &dyn ObjectMapping,
    row: &dyn FieldMapping,
    at: &ObjectKey,
    cause: EvalFailure,
) -> MappingFailure {
    MappingFailure::Undetermined(MappingUndetermined {
        row: field_ref(object_row, row),
        object: Some(at.clone()),
        cause,
    })
}

/// Why a row's value could not be lifted into the abstract model.
#[derive(Debug)]
pub(super) enum Lifting {
    /// A reference names an object whose most-specific type no object row
    /// names.
    Unmapped(DeclarationKey),
    /// The concrete state names an object its own system cannot reference.
    Fault,
}

/// What `field` of the abstract model takes from the row value `value`
/// (RM-3, RM-7): `None` leaves the field unset.
///
/// A field declared `T?` takes `v` from `Some(v)` and stays unset for `none`;
/// a field declared `Option<T>` takes the option value unchanged, so `none`
/// stays an explicit `none`. A reference maps to the abstract reference with
/// the same key, and a reference nested in an option, collection or map, a
/// whole-population reference row (`Set<Reference<T>>`) among them, maps
/// element by element at every depth.
fn lift_field(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    field: &StateField,
    value: Value,
) -> Result<Option<Value>, Lifting> {
    let Some(value) = unwrap_optional(field, value) else {
        return Ok(None);
    };
    lift_nested_with_composites(
        &mut |reference, declared| {
            lift_reference(
                refinement,
                concrete_system,
                abstract_system,
                reference,
                declared,
            )
        },
        &field.value_type,
        value,
        concrete_system,
        abstract_system,
    )
    .map(Some)
}

/// `value` as the abstract type `declared` reads it: a reference maps to the
/// abstract reference with the same key, and an option, a collection or a
/// map maps its elements, and a map its reference keys, the same way at
/// every depth (FR-140, FR-630). `reference` lifts one reference. A value of
/// a leaf type is unchanged; an option, collection or map value whose
/// declared type has another shape is a fault. Record fields pair by name,
/// tuple positions pair by index, and union payloads pair by active tag;
/// each paired value recurses through the same rules. `reference` is given
/// the abstract object type the declared type names for the reference, when
/// it names one.
type ReferenceLifter<'a> =
    dyn FnMut(&ObjectReference, Option<&EffectiveId>) -> Result<ObjectReference, Lifting> + 'a;

fn lift_nested(
    reference: &mut ReferenceLifter<'_>,
    declared: &ValueType,
    value: Value,
) -> Result<Value, Lifting> {
    lift_nested_inner(reference, declared, value, None)
}

fn lift_nested_with_composites(
    reference: &mut ReferenceLifter<'_>,
    declared: &ValueType,
    value: Value,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
) -> Result<Value, Lifting> {
    lift_nested_inner(
        reference,
        declared,
        value,
        Some((concrete_system, abstract_system)),
    )
}

type CompositeSystems<'a> = (&'a ModelSystem<'a>, &'a ModelSystem<'a>);

fn lift_nested_inner<'a>(
    reference: &mut ReferenceLifter<'_>,
    declared: &'a ValueType,
    value: Value,
    systems: Option<CompositeSystems<'a>>,
) -> Result<Value, Lifting> {
    /// One step of the lift, on an explicit heap stack so a value of any
    /// depth runs on a small native stack. A `Lift` task pushes the lifted
    /// value onto the results; every other task folds the values its
    /// children left there into one.
    enum Task<'a> {
        Lift(Value, &'a ValueType),
        Option(&'a ValueType),
        Collection(&'a ValueType, usize),
        Map(&'a ValueType, usize),
        Record(filament_exact::NodeKey, Vec<Plan>),
        Tuple(filament_exact::NodeKey, usize),
        Union(filament_exact::NodeKey, String, usize),
    }
    /// A record slot: lifted from the results, or kept as it is.
    enum Plan {
        Lifted,
        Kept(FieldValue),
    }
    fn take(results: &mut Vec<Value>, count: usize) -> Vec<Value> {
        let at = results.len().saturating_sub(count);
        results.split_off(at)
    }

    let mut tasks = vec![Task::Lift(value, declared)];
    let mut results: Vec<Value> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Lift(value, declared) => match (value, declared) {
                (Value::Reference(found), declared) => {
                    let target = match declared {
                        ValueType::Reference(target) => Some(target),
                        _ => None,
                    };
                    results.push(reference(&found, target).map(Value::Reference)?);
                }
                (Value::Option(option), ValueType::Option(payload_type)) => {
                    match option.payload() {
                        None => results.push(filament_exact::OptionValue::from_admitted(
                            (**payload_type).clone(),
                            None,
                        )),
                        Some(payload) => {
                            let payload_type: &'a ValueType = payload_type;
                            tasks.push(Task::Option(declared));
                            tasks.push(Task::Lift(payload.clone(), payload_type));
                        }
                    }
                }
                (Value::Collection(collection), ValueType::Collection(declared_collection)) => {
                    let elements = collection.elements();
                    let element_type: &'a ValueType = declared_collection.element();
                    tasks.push(Task::Collection(declared, elements.len()));
                    tasks.extend(
                        elements
                            .iter()
                            .rev()
                            .map(|element| Task::Lift(element.clone(), element_type)),
                    );
                }
                (Value::Map(map), ValueType::Map(declared_map)) => {
                    let entries = map.entries();
                    let (key_type, value_type): (&'a ValueType, &'a ValueType) =
                        (declared_map.key(), declared_map.values());
                    tasks.push(Task::Map(declared, entries.len()));
                    for (key, value) in entries.iter().rev() {
                        tasks.push(Task::Lift(value.clone(), value_type));
                        tasks.push(Task::Lift(key.clone(), key_type));
                    }
                }
                (Value::Composite(value), ValueType::Composite(declared)) => {
                    let Some((concrete_system, abstract_system)) = systems else {
                        return Err(Lifting::Fault);
                    };
                    let actual_shape = concrete_system
                        .composite_shape(value.declaration())
                        .ok_or(Lifting::Fault)?;
                    let target_shape = abstract_system
                        .composite_shape(declared)
                        .ok_or(Lifting::Fault)?;
                    match (actual_shape, target_shape) {
                        (CompositeShape::Record(actual), CompositeShape::Record(target)) => {
                            if actual.len() != target.len() || value.slots().len() != actual.len() {
                                return Err(Lifting::Fault);
                            }
                            let mut plans = Vec::with_capacity(target.len());
                            let mut lifts = Vec::new();
                            for field in target {
                                let (index, _) = actual
                                    .iter()
                                    .enumerate()
                                    .find(|(_, source)| source.name() == field.name())
                                    .ok_or(Lifting::Fault)?;
                                let slot = value.slots().get(index).ok_or(Lifting::Fault)?;
                                match slot {
                                    FieldValue::Present(held) => {
                                        plans.push(Plan::Lifted);
                                        lifts.push(Task::Lift(held.clone(), field.value_type()));
                                    }
                                    FieldValue::Absent
                                        if field.presence()
                                            == filament_exact::Presence::Optional =>
                                    {
                                        plans.push(Plan::Kept(FieldValue::Absent));
                                    }
                                    FieldValue::Null
                                        if field.presence()
                                            == filament_exact::Presence::Optional =>
                                    {
                                        plans.push(Plan::Kept(FieldValue::Null));
                                    }
                                    _ => return Err(Lifting::Fault),
                                }
                            }
                            tasks.push(Task::Record(declared.clone(), plans));
                            tasks.extend(lifts.into_iter().rev());
                        }
                        (CompositeShape::Tuple(actual), CompositeShape::Tuple(target)) => {
                            if actual.len() != target.len() || value.slots().len() != actual.len() {
                                return Err(Lifting::Fault);
                            }
                            let mut lifts = Vec::with_capacity(target.len());
                            for (slot, ty) in value.slots().iter().zip(target) {
                                match slot {
                                    FieldValue::Present(held) => {
                                        lifts.push(Task::Lift(held.clone(), ty));
                                    }
                                    FieldValue::Absent | FieldValue::Null => {
                                        return Err(Lifting::Fault);
                                    }
                                }
                            }
                            tasks.push(Task::Tuple(declared.clone(), lifts.len()));
                            tasks.extend(lifts.into_iter().rev());
                        }
                        _ => return Err(Lifting::Fault),
                    }
                }
                (Value::Union(value), ValueType::Composite(declared)) => {
                    let Some((concrete_system, abstract_system)) = systems else {
                        return Err(Lifting::Fault);
                    };
                    let CompositeShape::Union(actual) = concrete_system
                        .composite_shape(value.declaration())
                        .ok_or(Lifting::Fault)?
                    else {
                        return Err(Lifting::Fault);
                    };
                    let CompositeShape::Union(target) = abstract_system
                        .composite_shape(declared)
                        .ok_or(Lifting::Fault)?
                    else {
                        return Err(Lifting::Fault);
                    };
                    let identifier = value.member().identifier();
                    let source = actual
                        .iter()
                        .find(|member| member.identifier() == identifier)
                        .ok_or(Lifting::Fault)?;
                    let member = target
                        .iter()
                        .find(|member| member.identifier() == identifier)
                        .ok_or(Lifting::Fault)?;
                    if source.positions().len() != value.payload().len()
                        || member.positions().len() != source.positions().len()
                    {
                        return Err(Lifting::Fault);
                    }
                    tasks.push(Task::Union(
                        declared.clone(),
                        identifier.to_owned(),
                        value.payload().len(),
                    ));
                    tasks.extend(
                        value
                            .payload()
                            .iter()
                            .zip(member.positions())
                            .rev()
                            .map(|(held, ty)| Task::Lift(held.clone(), ty)),
                    );
                }
                (Value::Option(_) | Value::Collection(_) | Value::Map(_), _) => {
                    return Err(Lifting::Fault);
                }
                (plain, _) => results.push(plain),
            },
            Task::Option(declared) => {
                let payload = results.pop().ok_or(Lifting::Fault)?;
                let ValueType::Option(payload_type) = declared else {
                    return Err(Lifting::Fault);
                };
                results.push(filament_exact::OptionValue::from_admitted(
                    (**payload_type).clone(),
                    Some(payload),
                ));
            }
            Task::Collection(declared, count) => {
                let elements = take(&mut results, count);
                let ValueType::Collection(declared) = declared else {
                    return Err(Lifting::Fault);
                };
                results.push(filament_exact::from_admitted(
                    (**declared).clone(),
                    elements,
                ));
            }
            Task::Map(declared, count) => {
                let lifted = take(&mut results, count * 2);
                let mut entries = Vec::with_capacity(count);
                let mut lifted = lifted.into_iter();
                while let (Some(key), Some(value)) = (lifted.next(), lifted.next()) {
                    entries.push((key, value));
                }
                let ValueType::Map(declared) = declared else {
                    return Err(Lifting::Fault);
                };
                results.push(
                    filament_exact::from_admitted_map((**declared).clone(), entries)
                        .map_err(|_| Lifting::Fault)?,
                );
            }
            Task::Record(declared, plans) => {
                let mut lifted = take(
                    &mut results,
                    plans
                        .iter()
                        .filter(|plan| matches!(plan, Plan::Lifted))
                        .count(),
                )
                .into_iter();
                let mut slots = Vec::with_capacity(plans.len());
                for plan in plans {
                    slots.push(match plan {
                        Plan::Lifted => FieldValue::Present(lifted.next().ok_or(Lifting::Fault)?),
                        Plan::Kept(slot) => slot,
                    });
                }
                results.push(filament_exact::from_admitted_slots(
                    declared,
                    slots.into_boxed_slice(),
                ));
            }
            Task::Tuple(declared, count) => {
                let slots: Vec<FieldValue> = take(&mut results, count)
                    .into_iter()
                    .map(FieldValue::Present)
                    .collect();
                results.push(filament_exact::from_admitted_slots(
                    declared,
                    slots.into_boxed_slice(),
                ));
            }
            Task::Union(declared, identifier, count) => {
                let payload = take(&mut results, count);
                let member = UnionMember::from_admitted(declared, &identifier)
                    .map_err(|_| Lifting::Fault)?;
                results.push(UnionValue::from_admitted(member, payload));
            }
        }
    }
    results.pop().ok_or(Lifting::Fault)
}

/// What `field` takes from the row value `value` before lifting: a field
/// declared `T?` takes `v` from `Some(v)` and stays unset (`None`) for
/// `none`; any other field takes the value unchanged, so a field declared
/// `Option<T>` keeps an explicit `none`.
fn unwrap_optional(field: &StateField, value: Value) -> Option<Value> {
    match value {
        Value::Option(option) if field.optional => option.payload().cloned(),
        other => Some(other),
    }
}

fn lift_reference(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    reference: &ObjectReference,
    declared: Option<&EffectiveId>,
) -> Result<ObjectReference, Lifting> {
    let concrete_type = concrete_system
        .type_key_of(reference)
        .ok_or(Lifting::Fault)?;
    let candidates: Vec<_> = refinement
        .objects()
        .filter(|row| row.concrete_type() == concrete_type)
        .map(|row| (row, abstract_system.type_identity(row.abstract_type())))
        .collect();
    let row = match choose_row(&candidates, declared, &|sub, sup| {
        abstract_system.identity_conforms(sub, sup)
    }) {
        Ok(row) => row,
        Err(RowChoice::NoRow) => return Err(Lifting::Unmapped(concrete_type.clone())),
        Err(RowChoice::Ambiguous) => return Err(Lifting::Fault),
    };
    abstract_system
        .object_reference(row.abstract_type(), reference.object().as_str())
        .map_err(|_| Lifting::Fault)
}

/// Why no object row lifts a reference.
#[derive(Debug, Eq, PartialEq)]
enum RowChoice {
    /// No object row names the concrete type.
    NoRow,
    /// Several rows name it and the declared type, if any, does not pick one.
    Ambiguous,
}

/// The object row that lifts a reference to a concrete type, among the
/// `candidates` that name that type as their source, each with its abstract
/// type's identity (ADR-020 RM-2, RM-3). A lone candidate is the row. Among
/// several, the row whose abstract type conforms to the `declared` type and
/// is the most specific such (it conforms to every other conforming one); no
/// conforming candidate, no most specific one, or no declared type is
/// [`RowChoice::Ambiguous`].
fn choose_row<T: Copy>(
    candidates: &[(T, Option<EffectiveId>)],
    declared: Option<&EffectiveId>,
    conforms: &dyn Fn(&EffectiveId, &EffectiveId) -> bool,
) -> Result<T, RowChoice> {
    match candidates {
        [] => return Err(RowChoice::NoRow),
        [(only, _)] => return Ok(*only),
        _ => {}
    }
    let declared = declared.ok_or(RowChoice::Ambiguous)?;
    let conforming: Vec<_> = candidates
        .iter()
        .filter_map(|(row, identity)| {
            identity
                .as_ref()
                .filter(|identity| conforms(identity, declared))
                .map(|identity| (*row, identity))
        })
        .collect();
    conforming
        .iter()
        .find(|(_, identity)| {
            conforming
                .iter()
                .all(|(_, other)| conforms(identity, other))
        })
        .map(|(row, _)| *row)
        .ok_or(RowChoice::Ambiguous)
}

/// `value` as the abstract model reads it: a reference maps to the abstract
/// reference with the same key (RM-3), and so does a reference nested in an
/// option, collection or map; any other value is unchanged. Used for the
/// receiver and arguments of an abstract-operation `step` row and for the
/// arguments of a protocol node row. `declared` is the abstract parameter's
/// declared type, for the receiver the row's target type (the declaring type
/// when the row carries none), and for a node-row argument the declared type
/// of the node field it fills; it picks the object row where a concrete type
/// is the source of several (RM-2, RM-3). Without a declared type the
/// abstract type is the value's own type with each reference type replaced by
/// the abstract type of the one object row that maps it, and a type several
/// rows map is a fault.
pub(super) fn lift_value(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    declared: Option<&ValueType>,
    value: Value,
) -> Result<Value, Lifting> {
    let mut reference = |found: &ObjectReference, target: Option<&EffectiveId>| {
        lift_reference(refinement, concrete_system, abstract_system, found, target)
    };
    if let Some(declared) = declared {
        return lift_nested(&mut reference, declared, value);
    }
    lift_own(
        &mut reference,
        &mut |concrete| {
            let mut rows = refinement.objects().filter(|row| {
                concrete_system.type_identity(row.concrete_type()).as_ref() == Some(concrete)
            });
            // A type several rows name has no abstract type without a
            // declared one.
            let (Some(row), None) = (rows.next(), rows.next()) else {
                return Err(Lifting::Fault);
            };
            abstract_system
                .type_identity(row.abstract_type())
                .ok_or(Lifting::Fault)
        },
        value,
    )
}

/// `value` with each nested reference lifted by `reference`, read as the
/// type its own type becomes when `types` lifts each reference type.
fn lift_own(
    reference: &mut ReferenceLifter<'_>,
    types: &mut dyn FnMut(&EffectiveId) -> Result<EffectiveId, Lifting>,
    value: Value,
) -> Result<Value, Lifting> {
    let Some(own) = type_of(&value) else {
        return Ok(value);
    };
    match lift_type(types, &own) {
        Ok(declared) => lift_nested(reference, &declared, value),
        // A type no row maps is named by the reference that holds it.
        Err(fault) => lift_nested(reference, &own, value).and(Err(fault)),
    }
}

/// The type of an option, collection, map or reference `value`; `None` for
/// any other value.
fn type_of(value: &Value) -> Option<ValueType> {
    match value {
        Value::Reference(reference) => Some(ValueType::Reference(reference.object_type().clone())),
        Value::Option(option) => Some(ValueType::option(option.payload_type().clone())),
        Value::Collection(collection) => {
            Some(ValueType::collection(collection.collection_type().clone()))
        }
        Value::Map(map) => Some(ValueType::Map(std::sync::Arc::new(map.map_type().clone()))),
        _ => None,
    }
}

/// `value_type` with each reference type replaced by `lift`'s result, at
/// every depth of an option, collection or map.
fn lift_type(
    lift: &mut dyn FnMut(&EffectiveId) -> Result<EffectiveId, Lifting>,
    value_type: &ValueType,
) -> Result<ValueType, Lifting> {
    /// The type is rebuilt from an explicit heap stack, so a type of any
    /// depth runs on a small native stack.
    enum Task<'a> {
        Lift(&'a ValueType),
        Rebuild(&'a ValueType),
    }
    let mut tasks = vec![Task::Lift(value_type)];
    let mut results: Vec<ValueType> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Lift(value_type) => match value_type {
                ValueType::Reference(object) => {
                    results.push(lift(object).map(ValueType::Reference)?)
                }
                ValueType::Option(payload) => {
                    tasks.push(Task::Rebuild(value_type));
                    tasks.push(Task::Lift(payload));
                }
                ValueType::Collection(collection) => {
                    tasks.push(Task::Rebuild(value_type));
                    tasks.push(Task::Lift(collection.element()));
                }
                ValueType::Map(map) => {
                    tasks.push(Task::Rebuild(value_type));
                    tasks.push(Task::Lift(map.values()));
                    tasks.push(Task::Lift(map.key()));
                }
                other => results.push(other.clone()),
            },
            Task::Rebuild(value_type) => match value_type {
                ValueType::Option(_) => {
                    let payload = results.pop().ok_or(Lifting::Fault)?;
                    results.push(ValueType::option(payload));
                }
                ValueType::Collection(collection) => {
                    let element = results.pop().ok_or(Lifting::Fault)?;
                    results.push(ValueType::collection(filament_exact::CollectionType::new(
                        collection.kind(),
                        element,
                        collection.bound(),
                    )));
                }
                ValueType::Map(map) => {
                    let values = results.pop().ok_or(Lifting::Fault)?;
                    let key = results.pop().ok_or(Lifting::Fault)?;
                    results.push(ValueType::Map(std::sync::Arc::new(
                        filament_exact::MapType::new(key, values, map.bound())
                            .map_err(|_| Lifting::Fault)?,
                    )));
                }
                _ => return Err(Lifting::Fault),
            },
        }
    }
    results.pop().ok_or(Lifting::Fault)
}

#[cfg(test)]
mod tests {
    use fsl_semantics::check::PopulationRow;
    use ix_trace_rs::trace;

    use super::*;

    fn field(optional: bool) -> StateField {
        StateField {
            key: DeclarationKey {
                package: "p".to_owned(),
                node: "head".to_owned(),
            },
            name: "head".to_owned(),
            value_type: ValueType::Boolean,
            optional,
        }
    }

    /// TC-1086 step 8: a field declared `T?` is unset for
    /// `none` and takes `v` from `Some(v)`; a field declared `Option<T>`
    /// keeps the option value unchanged, so `none` stays an explicit `none`.
    /// The constructors `none` and `Some(e)` are not yet a spelling of a
    /// refinement row (S2), so the rule is exercised on the values.
    #[trace("TC-1086")]
    #[test]
    fn an_optional_field_is_unset_for_none_and_takes_the_payload_of_some() {
        let none = filament_exact::OptionValue::none(ValueType::Boolean);
        let some = filament_exact::OptionValue::present(ValueType::Boolean, Value::Boolean(true))
            .expect("a present option");
        assert!(unwrap_optional(&field(true), none.clone()).is_none());
        assert!(matches!(
            unwrap_optional(&field(true), some.clone()),
            Some(Value::Boolean(true))
        ));
        assert!(matches!(
            unwrap_optional(&field(false), none),
            Some(Value::Option(_))
        ));
        assert!(matches!(
            unwrap_optional(&field(false), some),
            Some(Value::Option(_))
        ));
    }

    fn undefined(field: &str) -> MappingFailure {
        MappingFailure::Undefined {
            row: MappingRowRef::Object {
                concrete_type: DeclarationKey {
                    package: "p".to_owned(),
                    node: field.to_owned(),
                },
            },
            object: None,
            cause: Box::new(UndefinedCause::InsufficientData(
                fsl_eval::temporal::InsufficientData {
                    count: 0,
                    min_count: 1,
                },
            )),
        }
    }

    fn undetermined(field: &str) -> MappingFailure {
        unmapped(
            &DeclarationKey {
                package: "p".to_owned(),
                node: field.to_owned(),
            },
            ObjectKey {
                population: DeclarationKey {
                    package: "p".to_owned(),
                    node: "population".to_owned(),
                },
                key: "k".to_owned(),
            },
        )
    }

    /// FR-140-AC-13 (TC-1086 step 4): of the row outcomes read, the first
    /// undefined one is reported even when an undetermined one was read
    /// first, and a later outcome of a kind never replaces an earlier one.
    #[trace("TC-1086", "FR-140-AC-13")]
    #[test]
    fn the_first_undefined_row_outranks_every_undetermined_one() {
        let mut outcomes = Outcomes::default();
        outcomes.record(undetermined("first-undetermined"));
        outcomes.record(undefined("first-undefined"));
        outcomes.record(undefined("second-undefined"));
        outcomes.record(undetermined("second-undetermined"));
        let Some(MappingFailure::Undefined {
            row: MappingRowRef::Object { concrete_type },
            ..
        }) = outcomes.first()
        else {
            panic!("the first undefined row is reported");
        };
        assert_eq!(concrete_type.node, "first-undefined");

        let mut outcomes = Outcomes::default();
        outcomes.record(undetermined("first-undetermined"));
        outcomes.record(undetermined("second-undetermined"));
        let Some(MappingFailure::Undetermined(found)) = outcomes.first() else {
            panic!("the first undetermined row is reported");
        };
        assert_eq!(
            found.cause,
            EvalFailure::UnmappedType(DeclarationKey {
                package: "p".to_owned(),
                node: "first-undetermined".to_owned()
            })
        );
    }

    /// FR-140-AC-15 (TC-545): population row precedence follows the named
    /// abstract population's node-key digest, even when declaration order is
    /// the reverse.
    #[trace("TC-545", "FR-140-AC-15")]
    #[test]
    fn population_rows_sort_by_abstract_node_key_digest() {
        let later_digest = PopulationRow {
            abstract_population: DeclarationKey {
                package: "p".to_owned(),
                node: "a".to_owned(),
            },
            order_key: crate::fixture_node(0xff),
            concrete_population: DeclarationKey {
                package: "c".to_owned(),
                node: "first".to_owned(),
            },
        };
        let earlier_digest = PopulationRow {
            abstract_population: DeclarationKey {
                package: "p".to_owned(),
                node: "z".to_owned(),
            },
            order_key: crate::fixture_node(0x01),
            concrete_population: DeclarationKey {
                package: "c".to_owned(),
                node: "second".to_owned(),
            },
        };
        let ordered = ordered_populations(vec![&later_digest, &earlier_digest]);
        assert_eq!(ordered[0].abstract_population().node, "z");
        assert_eq!(ordered[1].abstract_population().node, "a");
    }

    fn effective(name: &str) -> EffectiveId {
        EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("test", name.to_owned()),
        )
    }

    /// The values' debug forms equal: `Value` has no equality of its own.
    fn same(found: &Value, expected: &Value) {
        assert_eq!(format!("{found:?}"), format!("{expected:?}"));
    }

    fn reference_to(type_name: &str, key: &str) -> ObjectReference {
        let root = filament_exact::NodeKey::new(
            "test",
            vec![filament_exact::PathSegment::Text("Root".to_owned())],
            0,
        )
        .expect("a valid structural key");
        ObjectReference::new(
            filament_exact::UniverseId::new(root),
            effective(type_name),
            filament_exact::ObjectId::new(key).expect("a key"),
        )
    }

    /// Lifts `Ring` references to `Queue` references with the same key; a
    /// `Sub` reference is unmapped.
    fn ring_to_queue(
        found: &ObjectReference,
        _declared: Option<&EffectiveId>,
    ) -> Result<ObjectReference, Lifting> {
        if *found.object_type() == effective("Ring") {
            Ok(reference_to("Queue", found.object().as_str()))
        } else {
            Err(Lifting::Unmapped(DeclarationKey {
                package: "test".to_owned(),
                node: "Sub".to_owned(),
            }))
        }
    }

    fn bound() -> Option<filament_exact::CardinalityBound> {
        Some(filament_exact::CardinalityBound::new(0, 2).expect("a bound"))
    }

    fn sequence_of(element: ValueType) -> filament_exact::CollectionType {
        filament_exact::CollectionType::new(
            filament_exact::CollectionKind::Sequence,
            element,
            bound(),
        )
    }

    fn option_of(reference: &str, type_name: &str) -> Value {
        filament_exact::OptionValue::from_admitted(
            ValueType::Reference(effective(type_name)),
            Some(Value::Reference(reference_to(type_name, reference))),
        )
    }

    /// FR-140-AC-16 (TC-1086 step 10): a `some` payload is lifted, a `none`
    /// stays `none`, and an unmapped payload is `Unmapped`.
    #[trace("TC-1086", "FR-140-AC-16")]
    #[test]
    fn an_option_payload_is_lifted_and_none_stays_none() {
        let declared = ValueType::option(ValueType::Reference(effective("Queue")));
        let lifted = lift_nested(&mut ring_to_queue, &declared, option_of("a", "Ring"))
            .expect("the payload lifts");
        same(&lifted, &option_of("a", "Queue"));

        let none = filament_exact::OptionValue::none(ValueType::Reference(effective("Ring")));
        let kept = lift_nested(&mut ring_to_queue, &declared, none).expect("none lifts");
        same(
            &kept,
            &filament_exact::OptionValue::from_admitted(
                ValueType::Reference(effective("Queue")),
                None,
            ),
        );

        let unmapped = lift_nested(&mut ring_to_queue, &declared, option_of("a", "Sub"));
        assert!(matches!(unmapped, Err(Lifting::Unmapped(found)) if found.node == "Sub"));
    }

    /// FR-140-AC-16 (TC-1086 step 10): a map keeps its entry order and the
    /// keys' identities while its values and its reference keys are lifted,
    /// and an unmapped value or key is `Unmapped`.
    #[trace("TC-1086", "FR-140-AC-16")]
    #[test]
    fn a_map_lifts_its_values_and_reference_keys_and_keeps_its_order() {
        let map = |key: &str, value: &str, entries: &[(&str, &str)]| {
            let map_type = filament_exact::MapType::new(
                ValueType::Reference(effective(key)),
                ValueType::Reference(effective(value)),
                bound(),
            )
            .expect("a leaf key");
            let entries = entries
                .iter()
                .map(|(entry_key, entry_value)| {
                    (
                        Value::Reference(reference_to(key, entry_key)),
                        Value::Reference(reference_to(value, entry_value)),
                    )
                })
                .collect();
            filament_exact::from_admitted_map(map_type, entries).expect("a map")
        };
        let declared = ValueType::Map(std::sync::Arc::new(
            filament_exact::MapType::new(
                ValueType::Reference(effective("Queue")),
                ValueType::Reference(effective("Queue")),
                bound(),
            )
            .expect("a leaf key"),
        ));
        let lifted = lift_nested(
            &mut ring_to_queue,
            &declared,
            map("Ring", "Ring", &[("a", "b"), ("c", "a")]),
        )
        .expect("the map lifts");
        same(&lifted, &map("Queue", "Queue", &[("a", "b"), ("c", "a")]));

        let value_unmapped = lift_nested(
            &mut ring_to_queue,
            &declared,
            map("Ring", "Sub", &[("a", "b")]),
        );
        assert!(matches!(value_unmapped, Err(Lifting::Unmapped(_))));
        let key_unmapped = lift_nested(
            &mut ring_to_queue,
            &declared,
            map("Sub", "Ring", &[("a", "b")]),
        );
        assert!(matches!(key_unmapped, Err(Lifting::Unmapped(_))));
    }

    /// FR-135-AC-6 "at every depth" (TC-1086 step 10): a `Sequence<Option<
    /// Reference<Ring>>>` lifts through both carriers, in order.
    #[trace("TC-1086", "FR-140-AC-16")]
    #[test]
    fn a_reference_two_carriers_deep_is_lifted_in_order() {
        let sequence = |type_name: &str| {
            filament_exact::from_admitted(
                sequence_of(ValueType::option(ValueType::Reference(effective(
                    type_name,
                )))),
                vec![
                    option_of("b", type_name),
                    filament_exact::OptionValue::none(ValueType::Reference(effective(type_name))),
                    option_of("a", type_name),
                ],
            )
        };
        let declared = ValueType::collection(sequence_of(ValueType::option(ValueType::Reference(
            effective("Queue"),
        ))));
        let lifted = lift_nested(&mut ring_to_queue, &declared, sequence("Ring"))
            .expect("the sequence lifts");
        same(&lifted, &sequence("Queue"));
    }

    /// FR-141-AC-13 (TC-546 step 8): the argument of an abstract-operation row
    /// carries no declared type, so a `Sequence<Option<Reference<Ring>>>` is
    /// read as the `Sequence<Option<Reference<Queue>>>` its own type lifts to,
    /// each element lifted and the type replaced; a leaf value is unchanged.
    #[trace("TC-546", "FR-141-AC-13")]
    #[test]
    fn an_argument_without_a_declared_type_is_lifted_by_its_own_type() {
        let sequence = |type_name: &str| {
            filament_exact::from_admitted(
                sequence_of(ValueType::option(ValueType::Reference(effective(
                    type_name,
                )))),
                vec![option_of("b", type_name), option_of("a", type_name)],
            )
        };
        let mut types = |concrete: &EffectiveId| {
            if *concrete == effective("Ring") {
                Ok(effective("Queue"))
            } else {
                Err(Lifting::Fault)
            }
        };
        let lifted =
            lift_own(&mut ring_to_queue, &mut types, sequence("Ring")).expect("the argument lifts");
        same(&lifted, &sequence("Queue"));
        let kept = lift_own(&mut ring_to_queue, &mut types, Value::Boolean(true));
        assert!(matches!(kept, Ok(Value::Boolean(true))));
        let unmapped = lift_own(&mut ring_to_queue, &mut types, sequence("Sub"));
        assert!(matches!(unmapped, Err(Lifting::Unmapped(_))));
    }

    /// FR-140-AC-17 (TC-1086 step 11): of the object rows that name a concrete
    /// type as their source (`Queue` and `Cell` from `Call`), the row whose
    /// abstract type conforms to the declared type, the most specific one;
    /// none, or several with no most specific, or no declared type, is
    /// ambiguous, and a lone row is the row.
    #[trace("TC-1086", "FR-140-AC-17")]
    #[test]
    fn the_declared_type_picks_among_rows_from_one_concrete_type() {
        let (queue, cell) = (effective("Queue"), effective("Cell"));
        let (parent, other, special) = (
            effective("Parent"),
            effective("Other"),
            effective("Special"),
        );
        // `Cell` and `Queue` both specialize `Parent`, and `Special`
        // specializes `Cell`.
        let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
            sub == sup
                || (*sup == parent && (*sub == cell || *sub == queue || *sub == special))
                || (*sub == special && *sup == cell)
        };
        let rows = [
            ("queue row", Some(queue.clone())),
            ("cell row", Some(cell.clone())),
        ];
        assert_eq!(choose_row(&rows, Some(&cell), &conforms), Ok("cell row"));
        assert_eq!(choose_row(&rows, Some(&queue), &conforms), Ok("queue row"));
        assert_eq!(
            choose_row(&rows, Some(&parent), &conforms),
            Err(RowChoice::Ambiguous)
        );
        assert_eq!(
            choose_row(&rows, Some(&other), &conforms),
            Err(RowChoice::Ambiguous)
        );
        assert_eq!(
            choose_row(&rows, None, &conforms),
            Err(RowChoice::Ambiguous)
        );
        // A supertype of exactly one candidate picks it.
        let supertype = [
            ("queue row", Some(queue.clone())),
            ("special row", Some(special.clone())),
        ];
        assert_eq!(
            choose_row(&supertype, Some(&cell), &conforms),
            Ok("special row")
        );
        // Of two conforming candidates the most specific wins.
        let nested = [
            ("cell row", Some(cell.clone())),
            ("special row", Some(special.clone())),
        ];
        assert_eq!(
            choose_row(&nested, Some(&parent), &conforms),
            Ok("special row")
        );
        let lone = [("queue row", Some(queue.clone()))];
        assert_eq!(choose_row(&lone, Some(&other), &conforms), Ok("queue row"));
        let none: [(&str, Option<EffectiveId>); 0] = [];
        assert_eq!(
            choose_row(&none, Some(&cell), &conforms),
            Err(RowChoice::NoRow)
        );
    }

    #[trace("TC-1086", "FR-140-AC-17")]
    #[test]
    fn incomparable_conforming_rows_are_ambiguous() {
        let (queue, cell, parent) = (effective("Queue"), effective("Cell"), effective("Parent"));
        let conforms = |sub: &EffectiveId, sup: &EffectiveId| {
            sub == sup || (*sup == parent && (*sub == queue || *sub == cell))
        };
        let rows = [
            ("queue row", Some(queue.clone())),
            ("cell row", Some(cell.clone())),
        ];

        assert_eq!(
            choose_row(&rows, Some(&parent), &conforms),
            Err(RowChoice::Ambiguous)
        );
    }

    /// FR-140-AC-16: two concrete map keys that lift to one abstract key are
    /// a fault, not a mapped map.
    #[trace("TC-1086", "FR-140-AC-16")]
    #[test]
    fn two_keys_lifting_to_one_abstract_key_are_a_fault() {
        let map_type = |type_name: &str| {
            filament_exact::MapType::new(
                ValueType::Reference(effective(type_name)),
                ValueType::Boolean,
                bound(),
            )
            .expect("a leaf key")
        };
        let concrete = filament_exact::from_admitted_map(
            map_type("Ring"),
            vec![
                (
                    Value::Reference(reference_to("Ring", "a")),
                    Value::Boolean(true),
                ),
                (
                    Value::Reference(reference_to("Ring", "b")),
                    Value::Boolean(false),
                ),
            ],
        )
        .expect("a map");
        let mut to_one_key =
            |_: &ObjectReference, _: Option<&EffectiveId>| -> Result<ObjectReference, Lifting> {
                Ok(reference_to("Queue", "k"))
            };
        let lifted = lift_nested(
            &mut to_one_key,
            &ValueType::Map(std::sync::Arc::new(map_type("Queue"))),
            concrete,
        );
        assert!(matches!(lifted, Err(Lifting::Fault)));
    }

    /// FR-140: a value whose shape is not the declared type's is a fault, as
    /// is an option value declared as a leaf type; a leaf value is unchanged.
    #[trace("TC-1086", "FR-140-AC-16")]
    #[test]
    fn a_value_of_another_shape_than_its_declared_type_is_a_fault() {
        let lifted = lift_nested(
            &mut ring_to_queue,
            &ValueType::Boolean,
            option_of("a", "Ring"),
        );
        assert!(matches!(lifted, Err(Lifting::Fault)));
        let kept = lift_nested(
            &mut ring_to_queue,
            &ValueType::Boolean,
            Value::Boolean(true),
        );
        assert!(matches!(kept, Ok(Value::Boolean(true))));
    }

    /// Among rows `Queue` and `Cell`, a declared type that conforms to
    /// neither picks no row, which `check_protocol_step` reports as a
    /// `StepVerdict::Fault`; a declared type one row conforms to picks that
    /// row whatever the source order. This is a unit test of the row choice
    /// only: it does not cover FR-141-AC-15's Fault clause through
    /// `check_protocol_step`, which no checked source reaches (S3 refuses the
    /// declared type).
    #[test]
    fn a_protocol_node_row_faults_when_no_object_row_conforms() {
        let queue = effective("Queue");
        let cell = effective("Cell");
        let other = effective("Other");
        let conforms = |sub: &EffectiveId, sup: &EffectiveId| sub == sup;
        for rows in [
            [("queue", Some(queue.clone())), ("cell", Some(cell.clone()))],
            [("cell", Some(cell.clone())), ("queue", Some(queue.clone()))],
        ] {
            assert_eq!(
                choose_row(&rows, Some(&other), &conforms),
                Err(RowChoice::Ambiguous)
            );
            assert_eq!(choose_row(&rows, Some(&queue), &conforms), Ok("queue"));
            assert_eq!(choose_row(&rows, Some(&cell), &conforms), Ok("cell"));
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// FR-356-AC-5: a type and a value nested 100,000 deep lift on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn deep_type_and_value_lift_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut declared = ValueType::Boolean;
                let mut value = Value::Boolean(true);
                for _ in 0..100_000 {
                    value =
                        filament_exact::OptionValue::from_admitted(declared.clone(), Some(value));
                    declared = ValueType::option(declared);
                }
                let mut lift = |id: &EffectiveId| Ok(id.clone());
                let lifted_type = lift_type(&mut lift, &declared).expect("the type lifts");
                let mut reference =
                    |found: &ObjectReference, _: Option<&EffectiveId>| Ok(found.clone());
                let lifted =
                    lift_nested(&mut reference, &declared, value).expect("the value lifts");
                // Dropping a deep type is a derived recursion of its own.
                std::mem::forget((declared, lifted_type, lifted));
            })
            .expect("the thread starts")
            .join()
            .expect("the lifts do not overflow the stack");
    }
}
