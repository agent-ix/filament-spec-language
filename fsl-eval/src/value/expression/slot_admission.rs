// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-049-AC-2/AC-3: admission of a caller-supplied object environment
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
//! entry, before any charge. [`admits_slot`] is the same check for one read;
//! the reads keep it because the protocol, temporal and clause entries reach
//! the evaluator without passing [`admit_objects`]. The walks are explicit
//! worklists, so a deep value cannot overflow the stack.

use std::collections::BTreeMap;

use filament_eval::{CallAdmissionFailure, CallAdmissionLocus, CallAdmissionRecord, CallFailure};
use filament_exact::{
    Bounds, FieldValue, ObjectReference, Presence, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::admission::{AdmissionRecord, PathStep};
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::declaration::{
    CompositeShape, EnvironmentError, EnvironmentFailure, FieldDeclaration, TypeEnvironment,
};
use filament_semantic_value::supplied_stop::{SuppliedPhase, SuppliedRun};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::OutOfRange;

/// Admit every object of `objects` against `types`: each object's type is a
/// model object type of the package, each attribute the package declares
/// for it has an admitted slot ([`admits_slot`]), and the caller declared no
/// attribute the package does not. A defect is caller input and refuses
/// `invalid_runtime_input`/`wrong-value-kind` naming the object and the
/// attribute; no dispatch is taken.
///
/// `run` is the call's supplied-value run (FR-277): the walk polls its
/// original cancellation before each object, stopping as a supplied-value
/// admission stop at `position`, the position after the last argument. It
/// charges nothing to the run's admission budget, which counts the supplied
/// arguments' membership events and has no unit for an environment value;
/// the walk is linear in the environment, whose size its own admission
/// (`ObjectClosure::new`, FR-106 document limits) already bounded.
pub(super) fn admit_objects(
    objects: &ObjectEnvironment,
    types: &TypeEnvironment,
    run: &mut SuppliedRun,
    position: usize,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), CallFailure> {
    for (reference, held) in objects.objects().iter() {
        run.check_cancelled(SuppliedPhase::Admission, position)?;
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
                EnvironmentError::Stopped(stop) => super::bare::call_stop(position, stop),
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

/// The locus member an object-environment entry refusal names.
const OBJECT_ENVIRONMENT: &str = "object-environment";

/// The record of `failure` when it is `admit_objects`'s refusal of the
/// object environment -- caller input, refused before any charge, that a
/// caller maps to its own typed input refusal -- and `None` for any other
/// call admission failure. The refusal's locus names its member by string, so
/// this reader is the one place that string is matched.
#[ix_trace_rs::string_edge]
pub fn object_environment_refusal(failure: &CallAdmissionFailure) -> Option<&AdmissionRecord> {
    match failure {
        CallAdmissionFailure::Refused(CallAdmissionRecord {
            record,
            locus: CallAdmissionLocus::Member { name, index: None },
        }) if name == OBJECT_ENVIRONMENT => Some(record),
        CallAdmissionFailure::Refused(_) | CallAdmissionFailure::Incomplete(_) => None,
    }
}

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
                bounds,
                storage,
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
#[allow(
    clippy::too_many_arguments,
    reason = "the walk takes the slot, its witnesses and the caller's bounds and storage"
)]
fn admits(
    types: &TypeEnvironment,
    declared: &ValueType,
    value: &Value,
    root: Vec<PathStep>,
    witnesses: &[&OutOfRange],
    widened: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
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
                if crate::value::interval_contains(range, held, bounds)? {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::test_ids;
    use filament_exact::UnionMember;
    use filament_semantic_value::declaration::{
        CompositeDeclaration, ObjectTypeDeclaration, UnionMemberDeclaration,
    };
    use ix_trace_rs::trace;

    fn record_key() -> filament_exact::NodeKey {
        test_ids::node_key(b"P")
    }

    fn union_handle() -> filament_exact::NodeKey {
        test_ids::node_key(b"U")
    }

    fn union_settled() -> filament_exact::NodeKey {
        test_ids::node_key(b"U-settled")
    }

    fn object_type() -> filament_exact::EffectiveId {
        test_ids::effective_id(b"E")
    }

    fn reference() -> ObjectReference {
        crate::value::expression::native_allocation_tests::fixture_reference(
            test_ids::universe_id(b"u"),
            object_type(),
            "e",
        )
    }

    fn required(name: &str, value_type: ValueType) -> FieldDeclaration {
        FieldDeclaration::new(name, value_type, Presence::Required)
    }

    /// `P { b: member }`, the sealed union `U { M(P) }`, and the model object
    /// type `E { u: U, m: map }`.
    fn types(member: ValueType, map: ValueType) -> TypeEnvironment {
        let mut types = crate::value::expression::native_allocation_tests::type_environment(
            [
                CompositeDeclaration::new(
                    record_key(),
                    "P",
                    CompositeShape::Record(vec![required("b", member)]),
                ),
                CompositeDeclaration::new(
                    union_handle(),
                    "U",
                    CompositeShape::Union(vec![UnionMemberDeclaration::resolved(
                        crate::value::expression::native_allocation_tests::fixture_identifier("M"),
                        vec![ValueType::Composite(record_key())],
                    )]),
                ),
            ],
            [ObjectTypeDeclaration::new(
                object_type(),
                "E",
                vec![
                    required("u", ValueType::Composite(union_handle())),
                    required("m", map),
                ],
            )],
        )
        .expect("the fixture declarations admit");
        let (bounds, storage) = crate::test_support::context();
        types
            .seal_union_verified(
                union_handle(),
                union_settled(),
                vec![member_m()],
                &bounds,
                &storage,
            )
            .expect("the fixture union seals");
        types
    }

    fn member_m() -> UnionMember {
        crate::test_support::union_member(union_settled(), "M")
    }

    fn map_type() -> ValueType {
        let (bounds, storage) = crate::test_support::context();
        ValueType::map(
            filament_exact::MapType::new(ValueType::String, ValueType::Integer, None)
                .expect("a leaf key"),
            &bounds,
            &storage,
        )
        .expect("admits")
    }

    /// An environment built under `caller` whose `E.u` holds `M(P { b })`
    /// and whose `E.m` holds `m`.
    fn environment(caller: &TypeEnvironment, b: Value, m: Value) -> ObjectEnvironment {
        let (bounds, storage) = crate::test_support::context();
        let record = caller
            .record(
                record_key(),
                vec![("b", FieldValue::Present(b))],
                &bounds,
                &storage,
            )
            .expect("the caller's record admits");
        let union = crate::test_support::union(member_m(), vec![record]);
        ObjectEnvironment::new(
            crate::value::expression::native_allocation_tests::fixture_closure(
                caller,
                [(
                    reference(),
                    vec![
                        ("u", FieldValue::Present(union)),
                        ("m", FieldValue::Present(m)),
                    ],
                )],
                &[],
            )
            .expect("the caller's closure admits"),
        )
    }

    fn refused_field(result: Result<(), CallFailure>) -> Option<String> {
        match result {
            Err(CallFailure::Admission(failure)) => match *failure {
                CallAdmissionFailure::Refused(record) => {
                    assert_eq!(
                        (record.record.catalog.code(), record.record.catalog.cause()),
                        ("invalid_runtime_input", "wrong-value-kind")
                    );
                    record.record.fields.get("field").cloned()
                }
                other => panic!("a refusal, not {other:?}"),
            },
            other => panic!("an entry refusal, not {other:?}"),
        }
    }

    /// QSL-1565 (FR-049-AC-2/AC-3): a record inside a union payload is
    /// admitted member by member against the package's record declaration,
    /// so a caller's `P { b: Integer }` inside `M(..)` refuses at entry where
    /// the package declares `P { b: Boolean }`.
    #[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
    #[test]
    fn a_record_inside_a_union_payload_is_admitted_against_the_package_record() {
        let package = types(ValueType::Boolean, ValueType::Integer);
        let declared = environment(&package, Value::Boolean(true), int(1));
        let (bounds, storage) = crate::test_support::context();
        let admit = |objects: &ObjectEnvironment| {
            admit_objects(objects, &package, &mut run(), 0, &bounds, &storage)
        };
        assert!(admit(&declared).is_ok());
        let caller = types(ValueType::Integer, ValueType::Integer);
        let foreign = environment(&caller, int(7), int(1));
        assert_eq!(refused_field(admit(&foreign)).as_deref(), Some("u"));
    }

    /// QSL-1565 (FR-049-AC-2/AC-3): the kernel has no map value, so a present
    /// value at a map-typed attribute -- here a caller's integer where the
    /// package declares `Map<String, Integer>` -- is never admitted.
    #[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
    #[test]
    fn a_present_value_at_a_map_typed_attribute_refuses_at_entry() {
        let (bounds, storage) = crate::test_support::context();
        let package = types(ValueType::Boolean, map_type());
        let caller = types(ValueType::Boolean, ValueType::Integer);
        let objects = environment(&caller, Value::Boolean(true), int(1));
        assert_eq!(
            refused_field(admit_objects(
                &objects,
                &package,
                &mut run(),
                0,
                &bounds,
                &storage
            ))
            .as_deref(),
            Some("m")
        );
    }

    fn int(value: i64) -> Value {
        Value::Integer(filament_exact::Integer::from(value))
    }

    fn run() -> SuppliedRun {
        let (bounds, storage) = crate::test_support::context();
        SuppliedRun::new(
            filament_semantic_value::supplied_stop::SuppliedLimits::default(),
            bounds,
            storage,
        )
        .expect("a run has a path arena")
    }

    /// The recursive body [`widen_integer_ranges`] replaces, kept as its
    /// oracle.
    fn widen_recursive(
        value_type: &ValueType,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> ValueType {
        let widen = |inner: &ValueType| widen_recursive(inner, (bounds, storage));
        match value_type {
            ValueType::Int(_) => ValueType::Integer,
            ValueType::Option(payload) => {
                ValueType::option(widen(payload.payload()), bounds, storage).expect("admits")
            }
            ValueType::Collection(collection) => ValueType::collection(
                filament_exact::CollectionType::new(
                    collection.kind(),
                    widen(collection.element()),
                    collection.bound(),
                ),
                bounds,
                storage,
            )
            .expect("admits"),
            ValueType::Map(map) => ValueType::map(
                filament_exact::MapType::new(
                    map.key().checked_copy(bounds, storage).expect("copies"),
                    widen(map.values()),
                    map.bound(),
                )
                .expect("a built map key is a leaf"),
                bounds,
                storage,
            )
            .expect("admits"),
            other => other.checked_copy(bounds, storage).expect("copies"),
        }
    }

    /// Wrap `inner` in the layer `choice` names: an option, a sequence, a
    /// bounded set or a map from strings.
    fn layer(
        choice: u64,
        inner: ValueType,
        (bounds, storage): (&Bounds, &StorageBudget),
    ) -> ValueType {
        let sequence = |kind, inner, bound| {
            ValueType::collection(
                filament_exact::CollectionType::new(kind, inner, bound),
                bounds,
                storage,
            )
        };
        match choice % 4 {
            0 => ValueType::option(inner, bounds, storage),
            1 => sequence(filament_exact::CollectionKind::Sequence, inner, None),
            2 => sequence(
                filament_exact::CollectionKind::Set,
                inner,
                Some(filament_exact::CardinalityBound::new(0, 3).expect("a bound")),
            ),
            _ => ValueType::map(
                filament_exact::MapType::new(ValueType::String, inner, None).expect("a leaf key"),
                bounds,
                storage,
            ),
        }
        .expect("admits")
    }

    fn ranged() -> ValueType {
        ValueType::Int(crate::value::expression::native_allocation_tests::fixture_interval(-2, 9))
    }

    /// The layer loop widens every random stack of option, collection and
    /// map layers over a ranged integer, an unranged leaf or a non-integer
    /// leaf exactly as the recursive body did.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn widening_matches_the_recursive_body() {
        let mut state = 0x9E37_79B9_7F4A_7C15_u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let (bounds, storage) = crate::test_support::context();
        let route = (&bounds, &storage);
        for _ in 0..2000 {
            let depth = next() % 41;
            let mut value_type = match next() % 3 {
                0 => ranged(),
                1 => ValueType::Integer,
                _ => ValueType::Boolean,
            };
            for _ in 0..depth {
                value_type = layer(next(), value_type, route);
            }
            assert_eq!(
                widen_integer_ranges(&value_type, &bounds, &storage).expect("widens"),
                widen_recursive(&value_type, route)
            );
        }
    }

    /// A 100,000-deep stack of layers over `Int[lo, hi]` widens to the same
    /// stack over `Integer` on a 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_100000_deep_type_widens_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Two 100,000-layer stacks and the widened copy are held at once,
                // well past the shared one-mebibyte fixture owner.
                let (bounds, _) = crate::test_support::context();
                let storage = StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 28);
                let route = (&bounds, &storage);
                let mut value_type = ranged();
                let mut expected = ValueType::Integer;
                for at in 0..100_000 {
                    value_type = layer(at, value_type, route);
                    expected = layer(at, expected, route);
                }
                let widened = widen_integer_ranges(&value_type, &bounds, &storage).expect("widens");
                assert!(widened == expected);
            })
            .expect("spawns")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }
}
