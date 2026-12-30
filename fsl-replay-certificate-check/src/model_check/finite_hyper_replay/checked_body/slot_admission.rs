// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned admission of a caller-supplied object environment
//! against the evaluating package's own declarations.
//!
//! `TypeEnvironment::admits` accepts a record by its declaration key, on the
//! premise that its members were admitted against that declaration. A value
//! in a caller-built `ObjectClosure` carries no such premise, so every record
//! member reachable through options, collections, nested records and union
//! payloads is admitted here against the package's own record declaration.
//! The closure names each slot by attribute name, so a slot is found by name
//! whatever order the caller's environment gave the attributes.
//!
//! [`admit_objects`] admits the whole environment at a call or expression
//! entry, before any evaluation. [`admits_slot`] is the same check for one read;
//! the reads keep it because the protocol, temporal and clause entries reach
//! the evaluator without passing [`admit_objects`]. The walks are explicit
//! worklists, so a deep value cannot overflow the stack.

use ix_trace_rs::implements;

use std::collections::BTreeMap;

use filament_eval::Exec;
use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure};
use filament_exact::{
    Bounds, FieldValue, ObjectReference, Presence, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::admission::{AdmissionRecord, PathStep};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::{
    CompositeShape, EnvironmentError, EnvironmentFailure, FieldDeclaration, TypeEnvironment,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::OutOfRange;

/// Admit every object of `objects` against `types`: each object's type is a
/// model object type of the package, each attribute the package declares
/// for it has an admitted slot ([`admits_slot`]), and the caller declared no
/// attribute the package does not. A defect is caller input and refuses
/// `invalid_runtime_input`/`wrong-value-kind` naming the object and the
/// attribute.
///
/// This finite entry runs under the route's bounds. Projection already
/// admitted the values, and this structural environment check creates no
/// supplied-value run or reference allowance. A stop of the walk is the
/// call's stop at `position`, the position after the last argument.
#[implements("FR-049-AC-2", "FR-049-AC-3")]
pub(super) fn admit_objects(
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    exec: &Exec<'_>,
    position: usize,
) -> Result<(), CallFailure> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
    for (reference, held) in objects.objects().iter() {
        bounds.poll().map_err(|stop| call_stop(position, stop))?;
        let object_type = reference.object_type().clone();
        let Some(declared) = types.attributes(object_type.clone()) else {
            return Err(refused(reference, None));
        };
        for attribute in declared {
            let field = attribute.field();
            let identity = attribute.identity();
            let Some(slot) = objects.attribute(types, reference, &identity) else {
                return Err(refused(reference, Some(field.name())));
            };
            let witnesses: Vec<&OutOfRange> =
                objects.witnesses(types, reference, &identity).collect();
            let admitted = admits_slot(
                types,
                field,
                slot,
                &witnesses,
                objects.holds_out_of_range(),
                bounds,
                storage,
            )
            .map_err(|failure| match failure {
                EnvironmentError::Failure(failure) => entry_fault(&failure),
                EnvironmentError::Stopped(stop) => call_stop(position, stop),
            })?;
            if !admitted {
                return Err(refused(reference, Some(field.name())));
            }
        }
        if let Some((surplus, _)) = held
            .iter()
            .find(|(name, _)| types.attribute(object_type.clone(), name).is_none())
        {
            return Err(refused(reference, Some(surplus)));
        }
    }
    Ok(())
}

/// The call failure of a stop at supplied position `parameter`: a cancel is
/// the call's cancellation, any other stop the position's storage stop.
pub(super) fn call_stop(parameter: usize, stop: Stop) -> CallFailure {
    match stop {
        Stop::Cancelled { cause } => CallFailure::Cancelled(cause),
        stop => CallFailure::Storage { parameter, stop },
    }
}

/// The locus member an object-environment entry refusal names.
const OBJECT_ENVIRONMENT: &str = "object-environment";

fn refused(reference: &ObjectReference, field: Option<&str>) -> CallFailure {
    let mut fields = BTreeMap::from([("object", reference.object().as_str().to_owned())]);
    if let Some(field) = field {
        fields.insert("field", field.to_owned());
    }
    CallFailure::Admission(Box::new(CallAdmissionFailure::Refused(
        CallAdmissionRecord {
            record: AdmissionRecord {
                catalog: CatalogCode::new("invalid_runtime_input", "wrong-value-kind"),
                fields: fields.into(),
                path: Vec::new(),
                kernel: None,
            },
            locus: CallAdmissionLocus::Member {
                name: OBJECT_ENVIRONMENT.to_owned(),
                index: None,
            },
        },
    )))
}

fn entry_fault(failure: &EnvironmentFailure) -> CallFailure {
    CallFailure::Fault(InternalFault::new("S6a", fault_identifier(failure)))
}

/// The FR-090 invariant a failed admission of a stored value reports: the
/// package's own declarations admit a value with no limit or refusal; a
/// stop is no failure here and propagates unchanged.
pub(super) fn fault_identifier(failure: &EnvironmentFailure) -> &'static str {
    match failure {
        EnvironmentFailure::Limit(_) | EnvironmentFailure::Refused(_) => {
            "object-field-admission-contract-broken"
        }
    }
}

/// Whether `slot` is admitted for the attribute `field` under `types`: a
/// required attribute holds a present value, and a present value is a
/// member of the declared type ([`admits`]). An absent or null slot carries
/// no integer, so a witness for it is forged.
pub(super) fn admits_slot(
    types: &TypeEnvironment,
    field: &FieldDeclaration,
    slot: &FieldValue,
    witnesses: &[&OutOfRange],
    widened: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, EnvironmentError> {
    match slot {
        FieldValue::Present(value) => {
            let root = presence_steps(field.presence());
            admits(
                types,
                field.value_type(),
                value,
                root,
                witnesses,
                widened,
                (bounds, storage),
            )
        }
        FieldValue::Absent | FieldValue::Null => {
            Ok(field.presence() == Presence::Optional && witnesses.is_empty())
        }
    }
}

/// The path step FR-106 enters for a present value of an attribute or
/// record member of `presence`: an optional one's present value is admitted
/// "one option-value step down" (`document.rs`'s `admit_value`), although the
/// slot holds the bare value.
fn presence_steps(presence: Presence) -> Vec<PathStep> {
    match presence {
        Presence::Optional => vec![PathStep::OptionValue],
        Presence::Required => Vec::new(),
    }
}

/// Whether `value` is a member of `declared` under `types`, with every record
/// member admitted against the package's own record declaration.
///
/// `witnesses` are the FR-106 check 6.5 out-of-range witnesses recorded for
/// the slot. Each names one integer by its path, in FR-106's step model: the
/// slot's `index` when the slot is a sequence and its element is the first
/// step, then `steps`, outermost first. The steps are `OptionValue` into an
/// `Option` value's payload and into the present value of an optional
/// attribute or record member, `Index` into a collection element and `Field`
/// into a record member; `root` is the slot's own prefix
/// ([`presence_steps`]). A witness relaxes the declared range at its
/// position only, for that observed integer. Every other integer is admitted at its declared
/// range, and every witness must name an integer the slot holds; a witness
/// that names none is forged. Type and unit are never relaxed. No witness
/// names a position inside a tuple or a union payload.
///
/// `widened`: the environment holds out-of-range witnesses, so FR-106 check
/// 6.5 built every option and collection it holds with `Int[lo, hi]` widened
/// to `Integer` in the type the value carries. Such a carried type is
/// admitted for its declared one; each integer is still checked at its
/// declared range.
fn admits(
    types: &TypeEnvironment,
    declared: &ValueType,
    value: &Value,
    root: Vec<PathStep>,
    witnesses: &[&OutOfRange],
    widened: bool,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<bool, EnvironmentError> {
    let carries = |actual: &ValueType, declared: &ValueType| -> Result<bool, Stop> {
        if types.same_type(actual, declared, bounds)? {
            return Ok(true);
        }
        if !widened {
            return Ok(false);
        }
        let declared = widen_integer_ranges(declared, bounds, storage)?;
        types.same_type(actual, &declared, bounds)
    };
    let targets: Vec<Vec<PathStep>> = witnesses
        .iter()
        .map(|witness| {
            witness
                .index
                .map(PathStep::Index)
                .into_iter()
                .chain(witness.steps.iter().cloned())
                .collect()
        })
        .collect();
    let mut named = vec![false; witnesses.len()];
    // A position's path, or `None` where no witness can name a position (no
    // witness at all, or inside a tuple or a union payload).
    let root = (!witnesses.is_empty()).then_some(root);
    let mut pending: Vec<(&ValueType, &Value, Option<Vec<PathStep>>)> =
        vec![(declared, value, root)];
    let child = |path: &Option<Vec<PathStep>>, step: PathStep| {
        path.as_ref().map(|path| {
            let mut child = path.clone();
            child.push(step);
            child
        })
    };
    while let Some((declared, value, path)) = pending.pop() {
        match (declared, value) {
            (ValueType::Int(range), Value::Integer(held)) => {
                if range
                    .try_contains_bounded(held, bounds.limits().integer_bits, bounds.cancel())
                    .map_err(super::stop::membership_stop)?
                {
                    continue;
                }
                let Some(path) = &path else {
                    return Ok(false);
                };
                let mut witnessed = false;
                for ((witness, target), named) in witnesses.iter().zip(&targets).zip(&mut named) {
                    if target == path && *witness.observed == *held {
                        *named = true;
                        witnessed = true;
                    }
                }
                if !witnessed {
                    return Ok(false);
                }
            }
            (ValueType::Option(payload), Value::Option(option)) => {
                if !carries(option.payload_type(), payload)? {
                    return Ok(false);
                }
                if let Some(present) = option.payload() {
                    pending.push((payload, present, child(&path, PathStep::OptionValue)));
                }
            }
            (ValueType::Collection(collection), Value::Collection(held)) => {
                let actual = held.collection_type();
                if actual.kind() != collection.kind()
                    || actual.bound() != collection.bound()
                    || !carries(actual.element(), collection.element())?
                {
                    return Ok(false);
                }
                for (index, element) in held.elements().iter().enumerate() {
                    pending.push((
                        collection.element(),
                        element,
                        child(&path, PathStep::Index(index)),
                    ));
                }
            }
            (ValueType::Composite(key), Value::Composite(record)) => {
                let own = record.declaration();
                if !types.composite_conforms(own, key, bounds, storage)? {
                    return Ok(false);
                }
                let Some(declaration) = types.composite(own, bounds, storage)? else {
                    return Ok(false);
                };
                match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        if fields.len() != record.slots().len() {
                            return Ok(false);
                        }
                        for (field, slot) in fields.iter().zip(record.slots()) {
                            match slot {
                                FieldValue::Present(member) => {
                                    let mut at =
                                        child(&path, PathStep::Field(field.name().to_owned()));
                                    for step in presence_steps(field.presence()) {
                                        at = child(&at, step);
                                    }
                                    pending.push((field.value_type(), member, at));
                                }
                                FieldValue::Absent | FieldValue::Null => {
                                    if field.presence() == Presence::Required {
                                        return Ok(false);
                                    }
                                }
                            }
                        }
                    }
                    CompositeShape::Tuple(positions) => {
                        if positions.len() != record.slots().len() {
                            return Ok(false);
                        }
                        for (position, slot) in positions.iter().zip(record.slots()) {
                            match slot {
                                FieldValue::Present(member) => {
                                    pending.push((position, member, None));
                                }
                                FieldValue::Absent | FieldValue::Null => return Ok(false),
                            }
                        }
                    }
                    CompositeShape::Union(_) => return Ok(false),
                }
            }
            (ValueType::Composite(_), Value::Union(union)) => {
                // Membership checks the member and each payload position's
                // declared type; a record in the payload is then admitted
                // member by member like any other.
                if !types.admits(declared, value, bounds, storage)? {
                    return Ok(false);
                }
                let Some((_, member)) =
                    types.union_member(union.declaration(), union.variant(), bounds)?
                else {
                    return Ok(false);
                };
                for (position, payload) in member.positions().iter().zip(union.payload()) {
                    pending.push((position, payload, None));
                }
            }
            _ => {
                if !types.admits(declared, value, bounds, storage)? {
                    return Ok(false);
                }
            }
        }
    }
    Ok(named.into_iter().all(|named| named))
}

/// `value_type` with every `Int[lo, hi]` it is, or holds as the payload of an
/// option or the element of a collection or map at any depth, widened to
/// `Integer`: the type FR-106 check 6.5's widened environment gives it.
fn widen_integer_ranges(
    value_type: &ValueType,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ValueType, Stop> {
    // The option, collection and map layers above the innermost type,
    // outermost first; they are rebuilt around the widened type inside out.
    let mut layers: Vec<Layer<'_>> = Vec::new();
    let mut value_type = value_type;
    let mut widened = loop {
        let (layer, inner) = match value_type {
            ValueType::Int(_) => break ValueType::Integer,
            ValueType::Option(payload) => (Layer::Option, payload.payload()),
            ValueType::Collection(collection) => {
                (Layer::Collection(collection), collection.element())
            }
            ValueType::Map(map) => (Layer::Map(map), map.values()),
            other => break other.checked_copy(bounds, storage)?,
        };
        layers.push(layer);
        value_type = inner;
    };
    while let Some(layer) = layers.pop() {
        widened = match layer {
            Layer::Option => ValueType::option(widened, bounds, storage)?,
            Layer::Collection(collection) => ValueType::collection(
                filament_exact::CollectionType::new(collection.kind(), widened, collection.bound()),
                bounds,
                storage,
            )?,
            Layer::Map(map) => ValueType::map(
                filament_exact::MapType::new(
                    map.key().checked_copy(bounds, storage)?,
                    widened,
                    map.bound(),
                )
                .expect("a built map key is a leaf"),
                bounds,
                storage,
            )?,
        };
    }
    Ok(widened)
}

/// One option, collection or map layer [`widen_integer_ranges`] rebuilds.
enum Layer<'t> {
    Option,
    Collection(&'t filament_exact::CollectionType),
    Map(&'t filament_exact::MapType),
}
