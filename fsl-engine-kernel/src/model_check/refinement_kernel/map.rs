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

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_checked::key::DeclarationKey;
use filament_exact::{
    EffectiveId, FieldValue, ObjectReference, Stop, StorageBox, UnionMember, UnionValue, Value,
    ValueType,
};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::declaration::CompositeShape;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, RowReading, StateObservation};
use fsl_eval::simulation::ExpansionFailure;
use fsl_eval::value::stop::into_stop;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::refinement::read::vocabulary::{
    FieldMapping, ObjectMapping, PopulationMapping, RefinementRead,
};
use fsl_semantics::model::observation::AdmissionFailure;
use fsl_semantics::model::state::{ModelState, StateField, StateObject};

use super::expression::read_expression;
use super::history::history_environment;
use fsl_replay_base::refinement::history::vocabulary::HistoryValues;

pub(super) use fsl_replay_base::model_check::counterexample::{
    MappingRowRef, ObjectKey, StepArgument,
};
pub(super) use fsl_replay_base::proof_result::refinement_values::{
    EvalFailure, MappingUndetermined,
};
pub(super) use fsl_replay_base::refinement::map::vocabulary::Lifting;
pub(super) use fsl_replay_base::refinement::map::vocabulary::{
    HiddenSlot, MappedState, MappingFailure,
};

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

/// A mapping read that gave no value: a mapping failure FR-140 reports, or
/// the route's stop, carried as it is and never turned into a failure.
#[derive(Debug)]
pub enum MapError {
    /// The FR-140 failure.
    Failed(Box<MappingFailure>),
    /// The route stopped.
    Stopped(ExpansionFailure),
}

impl From<MappingFailure> for MapError {
    fn from(failure: MappingFailure) -> Self {
        Self::Failed(Box::new(failure))
    }
}

impl From<ExpansionFailure> for MapError {
    fn from(stop: ExpansionFailure) -> Self {
        match stop {
            ExpansionFailure::Fault(cause) => MappingFailure::Fault(cause).into(),
            stop => Self::Stopped(stop),
        }
    }
}

impl From<StopRecord> for MapError {
    fn from(stop: StopRecord) -> Self {
        Self::Stopped(ExpansionFailure::Stopped(stop))
    }
}

impl From<Stop> for MapError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(ExpansionFailure::from_stop(stop))
    }
}

impl MapError {
    /// `result` with its failure inside and its stop outside.
    pub fn split<T>(
        result: Result<T, Self>,
    ) -> Result<Result<T, MappingFailure>, ExpansionFailure> {
        match result {
            Ok(value) => Ok(Ok(value)),
            Err(Self::Failed(failure)) => Ok(Err(*failure)),
            Err(Self::Stopped(stop)) => Err(stop),
        }
    }

    /// An admission failure of a system read: its stop is carried, and any
    /// other failure is the broken invariant `fault`.
    pub fn admission(failure: AdmissionFailure, fault: CatalogCode) -> Self {
        match failure {
            AdmissionFailure::Stopped(stop) => stop.into(),
            AdmissionFailure::Recorded(record) => record.into(),
            _ => MappingFailure::Fault(fault).into(),
        }
    }
}

/// A lift that gave no value: the FR-140 lifting outcome, or the route's
/// stop, carried as it is.
#[derive(Debug)]
pub enum LiftError {
    /// The lifting outcome.
    Lifting(Lifting),
    /// The route stopped.
    Stopped(ExpansionFailure),
}

impl From<Lifting> for LiftError {
    fn from(lifting: Lifting) -> Self {
        Self::Lifting(lifting)
    }
}

impl From<Stop> for LiftError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(ExpansionFailure::from_stop(stop))
    }
}

impl From<ExpansionFailure> for LiftError {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Stopped(stop)
    }
}

impl From<StopRecord> for LiftError {
    fn from(stop: StopRecord) -> Self {
        Self::Stopped(ExpansionFailure::Stopped(stop))
    }
}

/// Room for `additional` more items in `items`, reserved before they grow.
///
/// # Errors
///
/// The allocation failure, as the original physical stop.
pub(super) fn reserve<T>(items: &mut Vec<T>, additional: usize) -> Result<(), ExpansionFailure> {
    items.try_reserve(additional).map_err(|_| {
        ExpansionFailure::allocation(additional.saturating_mul(std::mem::size_of::<T>()))
    })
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
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes MappingFailure's shape: a row, an object and the evaluator's cause"
)]
#[implements("FR-140-AC-1")]
pub fn map_state(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    state: &ModelState,
    history: &HistoryValues,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<MappedState, MappingFailure>, ExpansionFailure> {
    if let Err(failure) = check_systems(refinement, concrete_system, abstract_system) {
        return Ok(Err(failure));
    }
    MapError::split(map_checked(
        refinement,
        (concrete_system, abstract_system),
        state,
        history,
        ctx,
    ))
}

/// [`map_state`] once both systems are known to be over their models.
fn map_checked(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    state: &ModelState,
    history: &HistoryValues,
    ctx: &mut EvalContext<'_>,
) -> Result<MappedState, MapError> {
    let populations = ordered_populations(super::read::population_mappings(refinement).collect());
    let mut visible = ModelState {
        populations: BTreeMap::new(),
        extents: Vec::new(),
    };
    let mut hidden = Vec::new();
    let mut outcomes = Outcomes::default();
    // The concrete state's observation, built once for every row read.
    let mut observed: Option<StateObservation> = None;
    for row in populations {
        ctx.bounds().poll()?;
        let mut image = BTreeMap::new();
        for (key, object) in state
            .populations
            .get(row.concrete_population())
            .into_iter()
            .flat_map(|objects| objects.iter())
        {
            ctx.bounds().poll()?;
            let at = ObjectKey {
                population: row.concrete_population().clone(),
                key: key.to_string(),
            };
            // Of the rows that name the object's type, the first whose
            // abstract type the abstract population admits (ADR-020 RM-2,
            // RM-3): a concrete type that two abstract populations map is the
            // source of one abstract object in each.
            let mut admitted: Vec<&dyn ObjectMapping> = Vec::new();
            for candidate in super::read::object_mappings(refinement) {
                ctx.bounds().poll()?;
                if candidate.concrete_type() != &object.type_identity {
                    continue;
                }
                if admits(abstract_system, row.abstract_population(), candidate, ctx)? {
                    reserve(&mut admitted, 1)?;
                    admitted.push(candidate);
                }
            }
            // Among the admitted rows one no other row is more specific than:
            // an admitted row whose abstract type is a proper subtype of
            // another's outranks it, whatever the source order (FR-140-AC-18);
            // rows no one outranks keep source order.
            let mut chosen = None;
            'rows: for candidate in &admitted {
                for other in &admitted {
                    ctx.bounds().poll()?;
                    if outranks(abstract_system, *other, *candidate, ctx)? {
                        continue 'rows;
                    }
                }
                chosen = Some(*candidate);
                break;
            }
            let Some(object_row) = chosen.or_else(|| admitted.first().copied()) else {
                outcomes.record(unmapped(&object.type_identity, at));
                continue;
            };
            let observation = match &observed {
                Some(observation) => observation,
                None => {
                    let environment = history_environment(history, concrete_system, state, ctx)?;
                    observed.insert(concrete_system.observe_with_history(
                        state,
                        environment,
                        ctx,
                    )?)
                }
            };
            if let Some(mapped) = map_object(
                refinement,
                (concrete_system, abstract_system),
                observation,
                (object_row, &at),
                &mut outcomes,
                ctx,
            )? {
                for field in object_row.hidden() {
                    ctx.bounds().poll()?;
                    reserve(&mut hidden, 1)?;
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
        return Err(failure.into());
    }
    hidden.sort();
    Ok(MappedState { visible, hidden })
}

/// Whether the abstract population `population` admits `candidate`'s
/// abstract type; a population the abstract system does not list admits it.
fn admits(
    abstract_system: &ModelSystem<'_>,
    population: &DeclarationKey,
    candidate: &dyn ObjectMapping,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    let Some(population) = abstract_system
        .populations()
        .iter()
        .find(|listed| &listed.key == population)
    else {
        return Ok(true);
    };
    for member in &population.member_types {
        ctx.bounds().poll()?;
        if abstract_system.type_conforms(candidate.abstract_type(), member, ctx)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `sub`'s abstract type is a proper subtype of `sup`'s.
fn outranks(
    abstract_system: &ModelSystem<'_>,
    sub: &dyn ObjectMapping,
    sup: &dyn ObjectMapping,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    Ok(
        abstract_system.type_conforms(sub.abstract_type(), sup.abstract_type(), ctx)?
            && !abstract_system.type_conforms(sup.abstract_type(), sub.abstract_type(), ctx)?,
    )
}

/// The model-node digest order FR-140 uses for the population rows it reads.
fn ordered_populations(
    mut populations: Vec<&dyn PopulationMapping>,
) -> Vec<&dyn PopulationMapping> {
    populations.sort_by_key(|row| row.order_key().clone());
    populations
}

/// The identities of the two domain packages `refinement` maps between,
/// concrete first. Package forms retain their declared roots; source forms
/// select the declarations named by their first population or object row.
pub fn subject_models(refinement: &dyn RefinementRead) -> Option<(&str, &str)> {
    if let fsl_replay_base::refinement::read::vocabulary::RefinementMemberView::Package(owner) =
        refinement.member_view()
    {
        return Some((&owner.concrete_model, &owner.abstract_model));
    }
    super::read::population_mappings(refinement)
        .next()
        .map(|row| {
            (
                row.concrete_population().package.as_str(),
                row.abstract_population().package.as_str(),
            )
        })
        .or_else(|| {
            super::read::object_mappings(refinement).next().map(|row| {
                (
                    row.concrete_type().package.as_str(),
                    row.abstract_type().package.as_str(),
                )
            })
        })
}

/// Check that `concrete_system` is over the refinement's concrete model and
/// `abstract_system` over its abstract one.
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes MappingFailure's shape: a row, an object and the evaluator's cause"
)]
#[implements("FR-140-AC-8")]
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
pub fn object_of(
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
fn map_object(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    observed: &StateObservation,
    (object_row, at): (&dyn ObjectMapping, &ObjectKey),
    outcomes: &mut Outcomes,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<StateObject>, MapError> {
    let receiver = concrete_system
        .object_reference(object_row.concrete_type(), &at.key, ctx)
        .map_err(|failure| MapError::admission(failure, BROKEN_INVARIANT))?;
    let declared = abstract_system
        .fields_of(object_row.abstract_type())
        .ok_or(MappingFailure::Fault(BROKEN_INVARIANT))?;
    let mut rows: Vec<(&dyn FieldMapping, &StateField)> = super::read::field_mappings(object_row)
        .map(|row| {
            declared
                .iter()
                .find(|field| &field.key == row.field())
                .map(|field| (row, field))
                .ok_or_else(|| MapError::from(MappingFailure::Fault(BROKEN_INVARIANT)))
        })
        .collect::<Result<_, MapError>>()?;
    rows.sort_by(|left, right| left.1.name.as_bytes().cmp(right.1.name.as_bytes()));
    let mut fields = BTreeMap::new();
    let mut mapped = true;
    for (row, field) in rows {
        ctx.bounds().poll()?;
        let mut bindings = Vec::new();
        reserve(&mut bindings, 1)?;
        bindings.push(Value::Reference(receiver.clone()));
        let reading = read_expression(row.expression(), concrete_system, observed, bindings, ctx)?;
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
        match lift_field(
            refinement,
            (concrete_system, abstract_system),
            field,
            value,
            ctx,
        ) {
            Ok(Some(lifted)) => {
                fields.insert(
                    row.field().clone(),
                    StorageBox::admitted(lifted, ctx.bounds(), ctx.builder())?,
                );
            }
            Ok(None) => {}
            Err(LiftError::Lifting(Lifting::Unmapped(concrete_type))) => {
                outcomes.record(undetermined(
                    object_row,
                    row,
                    at,
                    EvalFailure::UnmappedType(concrete_type),
                ));
                mapped = false;
            }
            Err(LiftError::Lifting(Lifting::Fault)) => {
                return Err(MappingFailure::Fault(BROKEN_INVARIANT).into())
            }
            Err(LiftError::Stopped(stop)) => return Err(stop.into()),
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
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    field: &StateField,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, LiftError> {
    let Some(value) = unwrap_optional(field, value, ctx)? else {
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
                ctx,
            )
        },
        &field.value_type,
        value,
        (concrete_system, abstract_system),
        ctx,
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
    dyn FnMut(&ObjectReference, Option<&EffectiveId>) -> Result<ObjectReference, LiftError> + 'a;

fn lift_nested(
    reference: &mut ReferenceLifter<'_>,
    declared: &ValueType,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Value, LiftError> {
    lift_nested_inner(reference, declared, value, None, ctx)
}

fn lift_nested_with_composites<'a>(
    reference: &mut ReferenceLifter<'_>,
    declared: &'a ValueType,
    value: Value,
    systems: CompositeSystems<'a>,
    ctx: &EvalContext<'_>,
) -> Result<Value, LiftError> {
    lift_nested_inner(reference, declared, value, Some(systems), ctx)
}

type CompositeSystems<'a> = (&'a ModelSystem<'a>, &'a ModelSystem<'a>);

/// `value` taken out of the funded [`Outcome`] of a kernel constructor.
fn built(outcome: filament_exact::Outcome<Value>) -> Result<Value, LiftError> {
    Ok(into_stop(outcome)?)
}

fn lift_nested_inner<'a>(
    reference: &mut ReferenceLifter<'_>,
    declared: &'a ValueType,
    value: Value,
    systems: Option<CompositeSystems<'a>>,
    ctx: &EvalContext<'_>,
) -> Result<Value, LiftError> {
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

    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let copy = |held: &Value| held.checked_copy(bounds, storage);
    let mut tasks = Vec::new();
    reserve(&mut tasks, 1)?;
    tasks.push(Task::Lift(value, declared));
    let mut results: Vec<Value> = Vec::new();
    while let Some(task) = tasks.pop() {
        ctx.bounds().poll().map_err(LiftError::from)?;
        match task {
            Task::Lift(value, declared) => match (value, declared) {
                (Value::Reference(found), declared) => {
                    let target = match declared {
                        ValueType::Reference(target) => Some(target),
                        _ => None,
                    };
                    let lifted = reference(&found, target)?;
                    reserve(&mut results, 1)?;
                    results.push(Value::Reference(lifted));
                }
                (Value::Option(option), ValueType::Option(payload_type)) => {
                    match option.payload() {
                        None => {
                            let empty = built(filament_exact::OptionValue::construct_admitted(
                                payload_type.payload().checked_copy(bounds, storage)?,
                                None,
                                bounds,
                                storage,
                            ))?;
                            reserve(&mut results, 1)?;
                            results.push(empty);
                        }
                        Some(payload) => {
                            let payload_type: &'a ValueType = payload_type.payload();
                            reserve(&mut tasks, 2)?;
                            tasks.push(Task::Option(declared));
                            tasks.push(Task::Lift(copy(payload)?, payload_type));
                        }
                    }
                }
                (Value::Collection(collection), ValueType::Collection(declared_collection)) => {
                    let elements = collection.elements();
                    let element_type: &'a ValueType = declared_collection.element();
                    reserve(&mut tasks, elements.len().saturating_add(1))?;
                    tasks.push(Task::Collection(declared, elements.len()));
                    for element in elements.iter().rev() {
                        tasks.push(Task::Lift(copy(element)?, element_type));
                    }
                }
                (Value::Map(map), ValueType::Map(declared_map)) => {
                    let entries = map.entries();
                    let (key_type, value_type): (&'a ValueType, &'a ValueType) =
                        (declared_map.key(), declared_map.values());
                    reserve(
                        &mut tasks,
                        entries.len().saturating_mul(2).saturating_add(1),
                    )?;
                    tasks.push(Task::Map(declared, entries.len()));
                    for (key, value) in entries.iter().rev() {
                        tasks.push(Task::Lift(copy(value)?, value_type));
                        tasks.push(Task::Lift(copy(key)?, key_type));
                    }
                }
                (Value::Composite(value), ValueType::Composite(declared)) => {
                    let Some((concrete_system, abstract_system)) = systems else {
                        return Err(Lifting::Fault.into());
                    };
                    let actual_shape = concrete_system
                        .composite_shape(value.declaration(), ctx)?
                        .ok_or(Lifting::Fault)?;
                    let target_shape = abstract_system
                        .composite_shape(declared, ctx)?
                        .ok_or(Lifting::Fault)?;
                    match (actual_shape, target_shape) {
                        (CompositeShape::Record(actual), CompositeShape::Record(target)) => {
                            if actual.len() != target.len() || value.slots().len() != actual.len() {
                                return Err(Lifting::Fault.into());
                            }
                            let mut plans = Vec::new();
                            reserve(&mut plans, target.len())?;
                            let mut lifts = Vec::new();
                            reserve(&mut lifts, target.len())?;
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
                                        lifts.push(Task::Lift(copy(held)?, field.value_type()));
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
                                    _ => return Err(Lifting::Fault.into()),
                                }
                            }
                            reserve(&mut tasks, lifts.len().saturating_add(1))?;
                            tasks.push(Task::Record(declared.clone(), plans));
                            tasks.extend(lifts.into_iter().rev());
                        }
                        (CompositeShape::Tuple(actual), CompositeShape::Tuple(target)) => {
                            if actual.len() != target.len() || value.slots().len() != actual.len() {
                                return Err(Lifting::Fault.into());
                            }
                            let mut lifts = Vec::new();
                            reserve(&mut lifts, target.len())?;
                            for (slot, ty) in value.slots().iter().zip(target) {
                                match slot {
                                    FieldValue::Present(held) => {
                                        lifts.push(Task::Lift(copy(held)?, ty));
                                    }
                                    FieldValue::Absent | FieldValue::Null => {
                                        return Err(Lifting::Fault.into());
                                    }
                                }
                            }
                            reserve(&mut tasks, lifts.len().saturating_add(1))?;
                            tasks.push(Task::Tuple(declared.clone(), lifts.len()));
                            tasks.extend(lifts.into_iter().rev());
                        }
                        _ => return Err(Lifting::Fault.into()),
                    }
                }
                (Value::Union(value), ValueType::Composite(declared)) => {
                    let Some((concrete_system, abstract_system)) = systems else {
                        return Err(Lifting::Fault.into());
                    };
                    let CompositeShape::Union(actual) = concrete_system
                        .composite_shape(value.declaration(), ctx)?
                        .ok_or(Lifting::Fault)?
                    else {
                        return Err(Lifting::Fault.into());
                    };
                    let CompositeShape::Union(target) = abstract_system
                        .composite_shape(declared, ctx)?
                        .ok_or(Lifting::Fault)?
                    else {
                        return Err(Lifting::Fault.into());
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
                        return Err(Lifting::Fault.into());
                    }
                    reserve(&mut tasks, value.payload().len().saturating_add(1))?;
                    tasks.push(Task::Union(
                        declared.clone(),
                        identifier.to_owned(),
                        value.payload().len(),
                    ));
                    for (held, ty) in value.payload().iter().zip(member.positions()).rev() {
                        tasks.push(Task::Lift(copy(held)?, ty));
                    }
                }
                (Value::Option(_) | Value::Collection(_) | Value::Map(_), _) => {
                    return Err(Lifting::Fault.into());
                }
                (plain, _) => {
                    reserve(&mut results, 1)?;
                    results.push(plain);
                }
            },
            Task::Option(declared) => {
                let payload = results.pop().ok_or(Lifting::Fault)?;
                let ValueType::Option(payload_type) = declared else {
                    return Err(Lifting::Fault.into());
                };
                let lifted = built(filament_exact::OptionValue::construct_admitted(
                    payload_type.payload().checked_copy(bounds, storage)?,
                    Some(payload),
                    bounds,
                    storage,
                ))?;
                results.push(lifted);
            }
            Task::Collection(declared, count) => {
                let elements = take(&mut results, count);
                let ValueType::Collection(declared) = declared else {
                    return Err(Lifting::Fault.into());
                };
                let lifted = built(filament_exact::form_collection(
                    declared, elements, bounds, storage,
                ))?;
                reserve(&mut results, 1)?;
                results.push(lifted);
            }
            Task::Map(declared, count) => {
                let lifted = take(&mut results, count.saturating_mul(2));
                let mut entries = Vec::new();
                reserve(&mut entries, count)?;
                let mut lifted = lifted.into_iter();
                while let (Some(key), Some(value)) = (lifted.next(), lifted.next()) {
                    entries.push((key, value));
                }
                let ValueType::Map(declared) = declared else {
                    return Err(Lifting::Fault.into());
                };
                let map = filament_exact::from_admitted_map(
                    declared.checked_copy(bounds, storage)?,
                    entries,
                    bounds,
                    storage,
                )?;
                reserve(&mut results, 1)?;
                results.push(map);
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
                let mut slots = Vec::new();
                reserve(&mut slots, plans.len())?;
                for plan in plans {
                    slots.push(match plan {
                        Plan::Lifted => FieldValue::Present(lifted.next().ok_or(Lifting::Fault)?),
                        Plan::Kept(slot) => slot,
                    });
                }
                let record = built(filament_exact::from_admitted_slots(
                    declared,
                    slots.into_boxed_slice(),
                    bounds,
                    storage,
                ))?;
                reserve(&mut results, 1)?;
                results.push(record);
            }
            Task::Tuple(declared, count) => {
                let held = take(&mut results, count);
                let mut slots = Vec::new();
                reserve(&mut slots, held.len())?;
                slots.extend(held.into_iter().map(FieldValue::Present));
                let tuple = built(filament_exact::from_admitted_slots(
                    declared,
                    slots.into_boxed_slice(),
                    bounds,
                    storage,
                ))?;
                reserve(&mut results, 1)?;
                results.push(tuple);
            }
            Task::Union(declared, identifier, count) => {
                let payload = take(&mut results, count);
                let member = UnionMember::construct(declared, identifier, bounds, storage)?;
                let union = built(UnionValue::construct_admitted(
                    member, payload, bounds, storage,
                ))?;
                reserve(&mut results, 1)?;
                results.push(union);
            }
        }
    }
    Ok(results.pop().ok_or(Lifting::Fault)?)
}

/// What `field` takes from the row value `value` before lifting: a field
/// declared `T?` takes `v` from `Some(v)` and stays unset (`None`) for
/// `none`; any other field takes the value unchanged, so a field declared
/// `Option<T>` keeps an explicit `none`.
fn unwrap_optional(
    field: &StateField,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, Stop> {
    match value {
        Value::Option(option) if field.optional => option
            .payload()
            .map(|payload| payload.checked_copy(ctx.bounds(), ctx.builder()))
            .transpose(),
        other => Ok(Some(other)),
    }
}

fn lift_reference(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    reference: &ObjectReference,
    declared: Option<&EffectiveId>,
    ctx: &EvalContext<'_>,
) -> Result<ObjectReference, LiftError> {
    let concrete_type = concrete_system
        .type_key_of(reference)
        .ok_or(Lifting::Fault)?;
    let candidates: Vec<_> = super::read::object_mappings(refinement)
        .filter(|row| row.concrete_type() == concrete_type)
        .map(|row| (row, abstract_system.type_identity(row.abstract_type())))
        .collect();
    let row = match choose_row(&candidates, declared, &|sub, sup| {
        abstract_system.identity_conforms(sub, sup, ctx)
    })? {
        Ok(row) => row,
        Err(RowChoice::NoRow) => return Err(Lifting::Unmapped(concrete_type.clone()).into()),
        Err(RowChoice::Ambiguous) => return Err(Lifting::Fault.into()),
    };
    abstract_system
        .object_reference(row.abstract_type(), reference.object().as_str(), ctx)
        .map_err(|failure| match failure {
            AdmissionFailure::Stopped(stop) => stop.into(),
            AdmissionFailure::Recorded(record) => record.into(),
            _ => Lifting::Fault.into(),
        })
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
/// [`RowChoice::Ambiguous`]. A stop of `conforms` is the outer error.
fn choose_row<T: Copy>(
    candidates: &[(T, Option<EffectiveId>)],
    declared: Option<&EffectiveId>,
    conforms: &dyn Fn(&EffectiveId, &EffectiveId) -> Result<bool, Stop>,
) -> Result<Result<T, RowChoice>, Stop> {
    match candidates {
        [] => return Ok(Err(RowChoice::NoRow)),
        [(only, _)] => return Ok(Ok(*only)),
        _ => {}
    }
    let Some(declared) = declared else {
        return Ok(Err(RowChoice::Ambiguous));
    };
    let mut conforming = Vec::new();
    for (row, identity) in candidates {
        if let Some(identity) = identity {
            if conforms(identity, declared)? {
                conforming
                    .try_reserve(1)
                    .map_err(|_| allocation_stop::<(T, &EffectiveId)>())?;
                conforming.push((*row, identity));
            }
        }
    }
    'rows: for (row, identity) in &conforming {
        for (_, other) in &conforming {
            if !conforms(identity, other)? {
                continue 'rows;
            }
        }
        return Ok(Ok(*row));
    }
    Ok(Err(RowChoice::Ambiguous))
}

/// The kernel stop of a refused allocation of one `T`.
fn allocation_stop<T>() -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes: std::mem::size_of::<T>(),
    })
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
///
/// # Errors
///
/// The route's stop, carried as it is; the lifting outcome is inside.
pub fn lift_value(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    abstract_system: &ModelSystem<'_>,
    declared: Option<&ValueType>,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Result<Value, Lifting>, ExpansionFailure> {
    let mut reference = |found: &ObjectReference, target: Option<&EffectiveId>| {
        lift_reference(
            refinement,
            concrete_system,
            abstract_system,
            found,
            target,
            ctx,
        )
    };
    let lifted = match declared {
        Some(declared) => lift_nested(&mut reference, declared, value, ctx),
        None => lift_own(
            &mut reference,
            &mut |concrete| {
                let mut rows = super::read::object_mappings(refinement).filter(|row| {
                    concrete_system.type_identity(row.concrete_type()).as_ref() == Some(concrete)
                });
                // A type several rows name has no abstract type without a
                // declared one.
                let (Some(row), None) = (rows.next(), rows.next()) else {
                    return Err(Lifting::Fault.into());
                };
                Ok(abstract_system
                    .type_identity(row.abstract_type())
                    .ok_or(Lifting::Fault)?)
            },
            value,
            ctx,
        ),
    };
    match lifted {
        Ok(value) => Ok(Ok(value)),
        Err(LiftError::Lifting(lifting)) => Ok(Err(lifting)),
        Err(LiftError::Stopped(stop)) => Err(stop),
    }
}

/// `value` with each nested reference lifted by `reference`, read as the
/// type its own type becomes when `types` lifts each reference type.
fn lift_own(
    reference: &mut ReferenceLifter<'_>,
    types: &mut dyn FnMut(&EffectiveId) -> Result<EffectiveId, LiftError>,
    value: Value,
    ctx: &EvalContext<'_>,
) -> Result<Value, LiftError> {
    let Some(own) = type_of(&value, ctx)? else {
        return Ok(value);
    };
    match lift_type(types, &own, ctx) {
        Ok(declared) => lift_nested(reference, &declared, value, ctx),
        Err(LiftError::Stopped(stop)) => Err(LiftError::Stopped(stop)),
        // A type no row maps is named by the reference that holds it.
        Err(fault) => lift_nested(reference, &own, value, ctx).and(Err(fault)),
    }
}

/// The type of an option, collection, map or reference `value`; `None` for
/// any other value.
fn type_of(value: &Value, ctx: &EvalContext<'_>) -> Result<Option<ValueType>, Stop> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    Ok(Some(match value {
        Value::Reference(reference) => ValueType::Reference(reference.object_type().clone()),
        Value::Option(option) => ValueType::option(
            option.payload_type().checked_copy(bounds, storage)?,
            bounds,
            storage,
        )?,
        Value::Collection(collection) => ValueType::collection(
            collection.collection_type().checked_copy(bounds, storage)?,
            bounds,
            storage,
        )?,
        Value::Map(map) => ValueType::map(
            map.map_type().checked_copy(bounds, storage)?,
            bounds,
            storage,
        )?,
        _ => return Ok(None),
    }))
}

/// `value_type` with each reference type replaced by `lift`'s result, at
/// every depth of an option, collection or map.
fn lift_type(
    lift: &mut dyn FnMut(&EffectiveId) -> Result<EffectiveId, LiftError>,
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<ValueType, LiftError> {
    /// The type is rebuilt from an explicit heap stack, so a type of any
    /// depth runs on a small native stack.
    enum Task<'a> {
        Lift(&'a ValueType),
        Rebuild(&'a ValueType),
    }
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let mut tasks = Vec::new();
    reserve(&mut tasks, 1)?;
    tasks.push(Task::Lift(value_type));
    let mut results: Vec<ValueType> = Vec::new();
    while let Some(task) = tasks.pop() {
        ctx.bounds().poll().map_err(LiftError::from)?;
        reserve(&mut tasks, 3)?;
        reserve(&mut results, 1)?;
        match task {
            Task::Lift(value_type) => match value_type {
                ValueType::Reference(object) => {
                    results.push(lift(object).map(ValueType::Reference)?)
                }
                ValueType::Option(payload) => {
                    tasks.push(Task::Rebuild(value_type));
                    tasks.push(Task::Lift(payload.payload()));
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
                other => results.push(other.checked_copy(bounds, storage)?),
            },
            Task::Rebuild(value_type) => match value_type {
                ValueType::Option(_) => {
                    let payload = results.pop().ok_or(Lifting::Fault)?;
                    results.push(ValueType::option(payload, bounds, storage)?);
                }
                ValueType::Collection(collection) => {
                    let element = results.pop().ok_or(Lifting::Fault)?;
                    results.push(ValueType::collection(
                        filament_exact::CollectionType::new(
                            collection.kind(),
                            element,
                            collection.bound(),
                        ),
                        bounds,
                        storage,
                    )?);
                }
                ValueType::Map(map) => {
                    let values = results.pop().ok_or(Lifting::Fault)?;
                    let key = results.pop().ok_or(Lifting::Fault)?;
                    let map_type = filament_exact::MapType::new(key, values, map.bound())
                        .map_err(|_| Lifting::Fault)?;
                    results.push(ValueType::map(map_type, bounds, storage)?);
                }
                _ => return Err(Lifting::Fault.into()),
            },
        }
    }
    Ok(results.pop().ok_or(Lifting::Fault)?)
}
