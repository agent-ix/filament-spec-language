// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-189 collection kind algebra over the real `value` boundary (FR-144).

use filament_checked::model::expression::ExpressionRecord;
use filament_eval::FamilyOutcome;
use filament_exact::EffectiveId;
use filament_exact::FloatType;
use filament_exact::NodeKey;
use filament_exact::{
    admit_text, BoundViolation, IeeeWidth, IllTyped, IllTypedCause, Presence, TextPayload,
    TextProfile, TextType,
};
use filament_exact::{
    construct_collection, form_collection, member_equal, CollectionType, Deferred, FieldValue,
    OptionValue, Value, ValueType,
};
use filament_exact::{
    Bounds, CardinalityBound, CollectionKind, Integer, LimitKind, ObjectReference, Outcome,
    Refusal, SemanticStop, Stop, UniverseId,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, EqualityCheckError, EqualityOperand, EqualityOperator,
    FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use fsl_semantics::source::NodeWalk;
use ix_trace_rs::trace;

use crate::support::{kernel, route};

fn key(label: &str) -> NodeKey {
    crate::support::ids::node_key(label.as_bytes())
}

/// A model object type's effective-declaration identity (ADR-013 O-05): the
/// identity `Reference<T>` and `ObjectTypeDeclaration` carry.
fn object_type(label: &str) -> EffectiveId {
    crate::support::ids::effective_id(label.as_bytes())
}

fn int(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

/// A copy of `value` under the roomy fixture bounds.
fn copy(value: &Value) -> Value {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn copy_type(value_type: &ValueType) -> ValueType {
    kernel::built(value_type.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn copy_collection_type(collection_type: &CollectionType) -> CollectionType {
    kernel::built(collection_type.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn copy_types(types: &TypeEnvironment) -> TypeEnvironment {
    kernel::built(types.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// `Collection<..>` of `collection_type` as a value type.
fn collection_value_type(collection_type: CollectionType) -> ValueType {
    kernel::built(ValueType::collection(
        collection_type,
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

fn collection_type(
    kind: CollectionKind,
    element: ValueType,
    minimum: u64,
    maximum: u64,
) -> CollectionType {
    CollectionType::new(
        kind,
        element,
        Some(CardinalityBound::new(minimum, maximum).unwrap()),
    )
}

fn integers(kind: CollectionKind, maximum: u64) -> CollectionType {
    collection_type(kind, ValueType::Integer, 0, maximum)
}

/// Evaluate the constructor `kind[values]` against `collection_type` under
/// `bounds`.
fn construct(
    collection_type: &CollectionType,
    values: Vec<Value>,
    bounds: &Bounds,
) -> Outcome<Value> {
    let elements: Vec<Deferred<'_>> = values
        .into_iter()
        .map(|value| -> Deferred<'_> { Box::new(move |_: &Bounds| Outcome::Completed(value)) })
        .collect();
    construct_collection(collection_type, elements, bounds, &kernel::storage())
}

fn completed(collection_type: &CollectionType, values: Vec<Value>) -> Value {
    match construct(collection_type, values, &route::bounds()) {
        Outcome::Completed(value) => value,
        other => panic!("construction completes, not {other:?}"),
    }
}

fn elements(value: &Value) -> &[Value] {
    match value {
        Value::Collection(collection) => collection.elements(),
        other => panic!("a collection, not {other:?}"),
    }
}

fn values(values: &[i64]) -> Vec<Value> {
    values.iter().copied().map(int).collect()
}

fn check_equality(
    env: &TypeEnvironment,
    operator: EqualityOperator,
    left: &ValueType,
    right: &ValueType,
) -> Result<filament_semantic_value::declaration::CheckedEquality, EqualityCheckError> {
    env.check_equality(
        operator,
        EqualityOperand::typed(copy_type(left)),
        EqualityOperand::typed(copy_type(right)),
        &EnumMemberIndex::default(),
        &kernel::bounds(),
        &kernel::storage(),
    )
}

fn equal(env: &TypeEnvironment, value_type: &ValueType, left: &Value, right: &Value) -> bool {
    let checked = check_equality(env, EqualityOperator::Equal, value_type, value_type).unwrap();
    match checked.evaluate(env, left, right, &kernel::bounds(), &kernel::storage()) {
        Outcome::Completed(result) => result,
        other => panic!("equality completes, not {other:?}"),
    }
}

/// The kernel refusal stop.
fn refused(refusal: Refusal) -> Outcome<Value> {
    Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal)))
}

fn out_of_bound(
    violation: BoundViolation,
    collection_type: &CollectionType,
    count: u64,
) -> Refusal {
    Refusal::CardinalityOutOfBound {
        violation,
        kind: collection_type.kind(),
        bound: collection_type
            .bound()
            .expect("the fixture collection type is bounded"),
        count,
    }
}

/// Roomy route bounds with one value limit set to `bound`.
fn only(limit: LimitKind, bound: u64) -> Bounds {
    let mut limits = route::LIMITS;
    match limit {
        LimitKind::ValueOccurrences => limits.value_occurrences = bound,
        LimitKind::IntegerBits => limits.integer_bits = bound,
        other => panic!("no fixture sets {other:?}"),
    }
    route::bounds_of(limits)
}

/// Whether `left` and `right` are the same value under the kernel member
/// equality. A value's `Debug` names only its kind, so no rendering
/// comparison tells two values of one kind apart.
pub(crate) fn same_value(left: &Value, right: &Value) -> bool {
    matches!(
        member_equal(left, right, &kernel::bounds(), &kernel::storage()),
        Outcome::Completed(true)
    )
}

/// Whether `left` and `right` hold the same values in the same order.
pub(crate) fn same_values(left: &[Value], right: &[Value]) -> bool {
    left.len() == right.len() && left.iter().zip(right).all(|(l, r)| same_value(l, r))
}

/// Whether two outcomes are the same: completed values under
/// [`same_value`], stops by their record.
pub(crate) fn same_outcome(left: &Outcome<Value>, right: &Outcome<Value>) -> bool {
    match (left, right) {
        (Outcome::Completed(left), Outcome::Completed(right)) => same_value(left, right),
        (Outcome::Stopped(left), Outcome::Stopped(right)) => {
            format!("{left:?}") == format!("{right:?}")
        }
        _ => false,
    }
}

fn assert_outcome(actual: &Outcome<Value>, expected: &Outcome<Value>) {
    assert!(
        same_outcome(actual, expected),
        "{actual:?} is not {expected:?}"
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-1")]
#[test]
fn c01_permutation_changes_only_sequence_and_ordered_set_equality() {
    let env = TypeEnvironment::default();
    for (kind, maximum, left, right, expected) in [
        (CollectionKind::Set, 2, vec![1, 2], vec![2, 1], true),
        (CollectionKind::Bag, 3, vec![1, 1, 2], vec![2, 1, 1], true),
        (CollectionKind::Sequence, 2, vec![1, 2], vec![2, 1], false),
        (CollectionKind::OrderedSet, 2, vec![1, 2], vec![2, 1], false),
    ] {
        let declared = integers(kind, maximum);
        let value_type = collection_value_type(copy_collection_type(&declared));
        let left = completed(&declared, values(&left));
        let right = completed(&declared, values(&right));
        assert_eq!(
            equal(&env, &value_type, &left, &right),
            expected,
            "{kind:?}"
        );
    }
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-2")]
#[test]
fn c02_duplicates_are_kept_by_sequence_and_bag_and_coalesced_by_sets() {
    let represents = |kind, occurrences: &[i64], list: &[i64]| {
        let value = completed(&integers(kind, 3), values(occurrences));
        same_values(elements(&value), &values(list))
    };
    assert!(represents(CollectionKind::Sequence, &[1, 1, 2], &[1, 1, 2]));
    assert!(represents(CollectionKind::Set, &[1, 1, 2], &[1, 2]));
    // A bag lists each occurrence: `1` twice, `2` once.
    assert!(represents(CollectionKind::Bag, &[1, 1, 2], &[1, 1, 2]));
    assert!(represents(CollectionKind::OrderedSet, &[2, 1, 2], &[2, 1]));
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-3")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-5")]
#[test]
fn c03_bound_violations_refuse_with_the_counted_members() {
    let set = integers(CollectionKind::Set, 2);
    assert_eq!(elements(&completed(&set, values(&[1, 1, 2]))).len(), 2);

    assert_outcome(
        &construct(&set, values(&[1, 2, 3]), &route::bounds()),
        &refused(out_of_bound(BoundViolation::AboveMaximum, &set, 3)),
    );

    let bag = integers(CollectionKind::Bag, 2);
    assert_outcome(
        &construct(&bag, values(&[1, 1, 2]), &route::bounds()),
        &refused(out_of_bound(BoundViolation::AboveMaximum, &bag, 3)),
    );
    let sequence = collection_type(CollectionKind::Sequence, ValueType::Integer, 1, 3);
    let refusal = out_of_bound(BoundViolation::BelowMinimum, &sequence, 0);
    assert_eq!(refusal.code(), Some("cardinality_out_of_bound"));
    assert_outcome(
        &construct(&sequence, vec![], &route::bounds()),
        &refused(refusal),
    );
    assert_eq!(BoundViolation::BelowMinimum.as_str(), "below-minimum");
    assert_eq!(BoundViolation::AboveMaximum.as_str(), "above-maximum");
    assert!(CardinalityBound::new(3, 1).is_err());
}

/// The same three occurrences `[1, 1, 2]` count as three for a sequence and a
/// bag and as two for a set and an ordered set, so one `[3, 3]` bound admits
/// only the occurrence-counting kinds and one `[2, 2]` bound only the
/// member-counting kinds.
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-5")]
#[test]
fn c03b_bound_counting_is_occurrences_or_unique_members_per_kind() {
    let occurrences = || values(&[1, 1, 2]);
    for kind in CollectionKind::ALL {
        let counted = if kind.is_unique() { 2 } else { 3 };
        let admitting = collection_type(kind, ValueType::Integer, counted, counted);
        assert_eq!(
            elements(&completed(&admitting, occurrences())).len(),
            usize::try_from(counted).unwrap()
        );

        // The other kind's count is out of this kind's bound, in the direction
        // unique-member coalescing moves it.
        let other = if kind.is_unique() { 3 } else { 2 };
        let refusing = collection_type(kind, ValueType::Integer, other, other);
        let violation = if kind.is_unique() {
            BoundViolation::BelowMinimum
        } else {
            BoundViolation::AboveMaximum
        };
        assert_outcome(
            &construct(&refusing, occurrences(), &route::bounds()),
            &refused(out_of_bound(violation, &refusing, counted)),
        );
    }
}

/// `Option<Integer>` holding `payload`, or `none`.
fn integer_option(payload: Option<i64>) -> Value {
    match OptionValue::construct(
        ValueType::Integer,
        payload.map(int),
        &kernel::bounds(),
        &kernel::storage(),
    ) {
        Outcome::Completed(option) => option,
        other => panic!("the option forms: {other:?}"),
    }
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-4")]
#[test]
fn c04_canonical_order_is_key_order() {
    let set = integers(CollectionKind::Set, 3);
    for source in [[3, 1, 2], [2, 3, 1]] {
        assert!(same_values(
            elements(&completed(&set, values(&source))),
            &values(&[1, 2, 3])
        ));
    }

    let options = collection_type(
        CollectionKind::Set,
        kernel::option_type(ValueType::Integer),
        0,
        2,
    );
    assert!(same_values(
        elements(&completed(
            &options,
            vec![integer_option(Some(1)), integer_option(None)]
        )),
        &[integer_option(None), integer_option(Some(1))]
    ));

    let text_type = || TextType::new(0, 4, TextProfile::BinaryUtf8).unwrap();
    let text = |payload: &str| {
        let (bounds, storage) = (kernel::bounds(), kernel::storage());
        let payload = kernel::built(TextPayload::construct(payload, None, &bounds, &storage));
        match admit_text(&payload, &text_type(), &bounds, &storage) {
            Outcome::Completed(text) => Value::Text(text),
            other => panic!("text admits, not {other:?}"),
        }
    };
    let texts = collection_type(CollectionKind::Set, ValueType::Text(text_type()), 0, 2);
    assert!(same_values(
        elements(&completed(&texts, vec![text("b"), text("a")])),
        &[text("a"), text("b")]
    ));
}

fn holder_environment() -> TypeEnvironment {
    kernel::type_environment(
        [
            CompositeDeclaration::new(
                key("Holder"),
                "Holder",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "r",
                    ValueType::Reference(object_type("M::Obj")),
                    Presence::Required,
                )]),
            ),
            CompositeDeclaration::new(
                key("F"),
                "F",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "x",
                    ValueType::Float(FloatType::exact(IeeeWidth::Binary32)),
                    Presence::Required,
                )]),
            ),
        ],
        [ObjectTypeDeclaration::new(
            object_type("M::Obj"),
            "Obj",
            vec![],
        )],
    )
    .unwrap()
}

fn universe_id(tag: &str) -> UniverseId {
    crate::support::ids::universe_id(tag.as_bytes())
}

fn reference(universe: &str, identity: &str) -> ObjectReference {
    kernel::object_reference(
        universe_id(universe),
        object_type("M::Obj"),
        kernel::object_id(identity).unwrap(),
    )
}

fn holder(env: &TypeEnvironment, universe: &str, identity: &str) -> Value {
    env.record(
        key("Holder"),
        vec![(
            "r",
            FieldValue::Present(Value::Reference(reference(universe, identity))),
        )],
        &kernel::bounds(),
        &kernel::storage(),
    )
    .unwrap()
}

fn admits_type(env: &TypeEnvironment, value_type: &ValueType) -> bool {
    env.try_check_type(value_type, &kernel::bounds(), &kernel::storage())
        .is_ok()
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-4")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
#[trace("TC-1339", "FR-534-AC-1")]
#[test]
fn c06_reference_holders_and_ieee_elements_are_admitted() {
    let env = holder_environment();
    let holders = collection_type(
        CollectionKind::Set,
        ValueType::Composite(key("Holder")),
        0,
        2,
    );
    let h = |identity| holder(&env, "u1", identity);
    let hs = completed(&holders, vec![h("h2"), h("h1")]);
    assert!(same_values(elements(&hs), &[h("h1"), h("h2")]));
    let hs_type = collection_value_type(holders);
    assert!(admits_type(&env, &hs_type));
    assert!(equal(&env, &hs_type, &hs, &hs));

    let floats = collection_type(
        CollectionKind::Set,
        ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
        0,
        2,
    );
    let records = collection_type(CollectionKind::Bag, ValueType::Composite(key("F")), 0, 2);
    for declared in [floats, records] {
        assert!(admits_type(&env, &collection_value_type(declared)));
    }
}

/// FSpec FR-149 "IEEE relations" and FR-144: a float element type is admitted,
/// and `=` over two sets matches members by bit identity. When this lands, the
/// IEEE half of `c06_reference_holders_are_keyed_and_ieee_elements_are_ineligible`
/// (and `equality_matrix.rs` `e28`) flips to admission.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-22")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-26")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
#[test]
fn set_of_float64_compares_by_bit_identity() {
    use filament_exact::IeeeValue;
    let env = holder_environment();
    let floats = collection_type(
        CollectionKind::Set,
        ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
        0,
        2,
    );
    let set_type = collection_value_type(copy_collection_type(&floats));
    assert!(admits_type(&env, &set_type));
    let records = collection_type(CollectionKind::Bag, ValueType::Composite(key("F")), 0, 2);
    assert!(admits_type(&env, &collection_value_type(records)));

    let bits = |b: u64| Value::Float(IeeeValue::binary64(b));
    let plus_zero = || bits(0);
    let minus_zero = || bits(0x8000_0000_0000_0000);
    let qnan = || bits(0x7ff8_0000_0000_0000);
    let qnan2 = || bits(0x7ff8_0000_0000_0001);
    let set = |values: Vec<Value>| completed(&floats, values);
    assert!(equal(
        &env,
        &set_type,
        &set(vec![qnan()]),
        &set(vec![qnan()])
    ));
    assert!(!equal(
        &env,
        &set_type,
        &set(vec![plus_zero()]),
        &set(vec![minus_zero()])
    ));
    let not_equal = check_equality(&env, EqualityOperator::NotEqual, &set_type, &set_type).unwrap();
    assert_eq!(
        not_equal.evaluate(
            &env,
            &set(vec![plus_zero()]),
            &set(vec![minus_zero()]),
            &kernel::bounds(),
            &kernel::storage(),
        ),
        Outcome::Completed(true),
        "sets containing +0 and -0 are not equal"
    );
    assert!(equal(
        &env,
        &set_type,
        &set(vec![plus_zero(), minus_zero()]),
        &set(vec![minus_zero(), plus_zero()])
    ));
    assert!(!equal(
        &env,
        &set_type,
        &set(vec![qnan()]),
        &set(vec![qnan2()])
    ));
}

/// Set construction keeps the first occurrence of each member, in key order.
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c07_set_construction_keeps_each_member_once() {
    let set = integers(CollectionKind::Set, 3);
    let outcome = construct(&set, values(&[1, 2, 1]), &route::bounds());
    let Outcome::Completed(value) = outcome else {
        panic!("construction completes");
    };
    assert!(same_values(elements(&value), &values(&[1, 2])));
}

/// A construction stopped by the caller's bounds exposes no collection: a
/// value-occurrence bound below the three formed occurrences stops naming
/// that bound, and a cancelled handle stops with its cause.
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c08_a_stopped_construction_exposes_no_collection() {
    let set = integers(CollectionKind::Set, 3);
    let short = construct(
        &set,
        values(&[1, 2, 1]),
        &only(LimitKind::ValueOccurrences, 1),
    );
    assert!(
        matches!(
            short,
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::ValueOccurrences,
                bound: 1,
                ..
            })
        ),
        "{short:?}"
    );
    let cancelled = construct(
        &set,
        values(&[1, 2, 1]),
        &route::cancelled(filament_exact::CancelCause::Requested),
    );
    assert!(
        matches!(cancelled, Outcome::Stopped(Stop::Cancelled { .. })),
        "{cancelled:?}"
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c09_a_sequence_completes_and_a_set_over_its_bound_refuses() {
    let sequence = integers(CollectionKind::Sequence, 3);
    assert!(matches!(
        construct(&sequence, values(&[1, 1]), &route::bounds()),
        Outcome::Completed(_)
    ));

    let set = integers(CollectionKind::Set, 1);
    assert_outcome(
        &construct(&set, values(&[1, 2]), &route::bounds()),
        &refused(out_of_bound(BoundViolation::AboveMaximum, &set, 2)),
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[test]
fn c10_reference_holder_sets_coalesce_and_refuse_foreign_universes() {
    let env = holder_environment();
    let holders = collection_type(
        CollectionKind::Set,
        ValueType::Composite(key("Holder")),
        0,
        3,
    );
    let h = |identity| holder(&env, "u1", identity);
    let Outcome::Completed(value) =
        construct(&holders, vec![h("h1"), h("h2"), h("h1")], &route::bounds())
    else {
        panic!("construction completes");
    };
    assert!(same_values(elements(&value), &[h("h1"), h("h2")]));

    let hx = holder(&env, "u2", "hx");
    // `coalesce` tests each later candidate (`hx`, universe `u2`) against an
    // already-retained member (`h1`, universe `u1`) via
    // `member_equal_stop(candidate, member, ..)`, whose `plan_pairs(member,
    // candidate)` call makes the already-retained member `required` and the
    // candidate `supplied` (`required` is the universe already in
    // force, `supplied` the one tested against it).
    assert_outcome(
        &construct(&holders, vec![h("h1"), hx], &route::bounds()),
        &refused(Refusal::ForeignReference {
            required: universe_id("u1"),
            supplied: universe_id("u2"),
        }),
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-3")]
#[test]
fn c11_the_bound_is_part_of_the_collection_type() {
    let env = TypeEnvironment::default();
    let x = collection_value_type(integers(CollectionKind::Set, 2));
    let s = collection_value_type(integers(CollectionKind::Set, 3));
    assert!(matches!(
        check_equality(&env, EqualityOperator::Equal, &x, &s),
        Err(EqualityCheckError::IllTyped(IllTyped {
            cause: IllTypedCause::TypeMismatch
        }))
    ));
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-2")]
#[trace("TC-136", "FR-049-AC-3")]
#[test]
fn formed_occurrences_outside_the_element_type_refuse_at_their_index() {
    let set = integers(CollectionKind::Set, 3);
    let refused = form_collection(
        &set,
        vec![int(1), Value::Boolean(true)],
        &kernel::bounds(),
        &kernel::storage(),
    );
    // `form_collection` is `filament_exact`'s own function now, so
    // its refusal is the kernel's own `Component`, not FSL's name-keyed one.
    let Outcome::Stopped(Stop::Semantic(SemanticStop::Construction(refusal))) = refused else {
        panic!("a construction refusal, not {refused:?}");
    };
    assert_eq!(refusal.component, filament_exact::Component::Element(1));
}

/// Rows that need the FR-145/FR-146 checker and evaluator boundary.
mod checked {
    use super::*;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use filament_semantic_value::object_closure::ObjectClosure;
    use filament_semantic_value::semantic_node::SemanticGraphCause;
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_forms::{BinaryOperator, BinderQuery, Expression, TypeForm};
    use fsl_package::CheckedPackage;
    use fsl_semantics::check::{
        CheckCause, EnumBinding, PackageDeclarations, SemanticCheckRefusal,
    };
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use fsl_semantics::value::enumeration::{
        AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
    };
    use fsl_semantics::value::{NodeOwner, OwnerSelection, OwnerSubject};

    fn name(spelling: &str) -> Expression {
        Expression::name(spelling.to_owned())
    }

    fn literal(value: i64) -> Expression {
        Expression::integer(value)
    }

    fn equal(left: Expression, right: Expression) -> Expression {
        Expression::binary(BinaryOperator::Equal, left, right)
    }

    fn literal_collection(kind: CollectionKind, values: &[i64]) -> Expression {
        Expression::collection(kind, values.iter().copied().map(literal).collect())
    }

    fn exists(source: &str, body: Expression) -> Expression {
        Expression::query(BinderQuery::Exists, "x".to_owned(), name(source), body)
    }

    fn package(declarations: PackageDeclarations) -> CheckedPackage {
        let graph = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap();
        // ADR-013 T-1 (FR-087): the S4 link step, over an
        // empty dependency closure -- this fixture declares no import.
        CheckedPackage::link(graph)
    }

    fn check(
        package: &CheckedPackage,
        parameters: &[(&str, ValueType)],
        expression: &Expression,
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
        package.checker_record().check_expression(
            parameters
                .iter()
                .map(|(name, value_type)| ((*name).to_owned(), copy_type(value_type)))
                .collect(),
            expression,
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
    }

    fn ill_typed(
        package: &CheckedPackage,
        parameters: &[(&str, ValueType)],
        expression: &Expression,
    ) -> IllTypedCause {
        match check(package, parameters, expression).map(|_| ()) {
            Err(SemanticCheckRefusal { cause, .. }) => match *cause {
                CheckCause::IllTyped(cause) => cause,
                cause => panic!("an ill_typed refusal, not {cause:?}"),
            },
            other => panic!("an ill_typed refusal, not {other:?}"),
        }
    }

    /// The completed value of one evaluation and the dispatch steps it took.
    fn evaluate(
        package: &CheckedPackage,
        parameters: &[(&str, ValueType)],
        expression: &Expression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
    ) -> (Value, u64) {
        let checked = check(package, parameters, expression).unwrap();
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = package
            .evaluate(&checked, arguments, objects, &mut ctx)
            .unwrap();
        match evaluation.outcome {
            FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(value)) => {
                (value, ctx.stop_record(None).steps)
            }
            other => panic!("a completed value, not {other:?}"),
        }
    }

    fn owners() -> OwnerSelection {
        OwnerSelection::new([NodeOwner::Definition(OwnerSubject::new(
            "agent-ix",
            "example-model",
            "fixture",
        ))])
    }

    fn owner() -> NodeOwner {
        NodeOwner::Definition(OwnerSubject::new("agent-ix", "example-model", "fixture"))
    }

    fn declaration_preimage(
        label: &str,
        ordered: bool,
        members: &[&str],
    ) -> EnumDeclarationPreimage {
        EnumDeclarationPreimage::new(
            owner(),
            vec!["Example".to_owned(), label.to_owned()],
            ordered,
            members.iter().map(|member| (*member).to_owned()).collect(),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
    }

    fn admit(label: &str, ordered: bool, members: &[&str]) -> EnumBinding {
        let preimage = declaration_preimage(label, ordered, members);
        let key = preimage.key(&kernel::bounds(), &kernel::storage()).unwrap();
        let declaration = AdmittedEnumDeclaration::admit(
            preimage,
            key,
            &owners(),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap();
        let members = members
            .iter()
            .map(|case| {
                let member = EnumMemberPreimage::new(
                    declaration.key(),
                    *case,
                    &kernel::bounds(),
                    &kernel::storage(),
                )
                .unwrap();
                let key = member.key(&kernel::bounds(), &kernel::storage()).unwrap();
                declaration
                    .admit_member(&member, key, &kernel::bounds(), &kernel::storage())
                    .unwrap()
            })
            .collect();
        EnumBinding::new(
            label.to_owned(),
            declaration,
            members,
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
    }

    fn member(binding: &EnumBinding, case: &str) -> Value {
        let member = binding
            .members
            .iter()
            .find(|member| member.case() == case)
            .unwrap();
        Value::Enum(kernel::enum_member(
            member.variant(),
            u32::try_from(member.position()).unwrap(),
        ))
    }

    fn formed(value_type: &CollectionType, values: Vec<Value>) -> Value {
        filament_exact::form_collection(value_type, values, &kernel::bounds(), &kernel::storage())
            .completed()
            .unwrap()
    }

    /// FR-144-AC-9 and TC-409 by held order: the unordered `Color` set holds
    /// `blue, green, red` (identifier bytes, not the formed order `red, blue,
    /// green`) and the ordered `Level` set `high, low` (declaration order, not
    /// the formed order `low, high`); `exists` finds each member.
    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-9")]
    // Also TC-409 steps 3-4 (FR-088-AC-11): a real kernel Set formed from
    // admitted enum values visits an unordered enum's members in
    // case-identifier byte order and an ordered enum's in declaration order.
    #[trace("TC-409", "FR-088-AC-11")]
    #[test]
    fn c05_enum_keys_order_unordered_members_by_identifier_bytes() {
        let color = admit("Color", false, &["blue", "green", "red"]);
        let level = admit("Level", true, &["high", "low"]);
        let colors = collection_type(CollectionKind::Set, ValueType::Enum(color.shape()), 0, 3);
        let levels = collection_type(CollectionKind::Set, ValueType::Enum(level.shape()), 0, 2);
        let package = package({
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.enums = vec![color.clone(), level.clone()];
            declarations
        });
        let c = formed(
            &colors,
            vec![
                member(&color, "red"),
                member(&color, "blue"),
                member(&color, "green"),
            ],
        );
        let l = formed(&levels, vec![member(&level, "low"), member(&level, "high")]);
        let parameters = [
            ("c", collection_value_type(colors)),
            ("l", collection_value_type(levels)),
        ];
        // A set's members are held, and so visited, in key order: `Color`
        // by case-identifier bytes, `Level` by declaration position.
        assert!(same_values(
            elements(&c),
            &[
                member(&color, "blue"),
                member(&color, "green"),
                member(&color, "red")
            ]
        ));
        assert!(same_values(
            elements(&l),
            &[member(&level, "high"), member(&level, "low")]
        ));
        for (source, case) in [
            ("c", "Color::blue"),
            ("c", "Color::red"),
            ("l", "Level::high"),
            ("l", "Level::low"),
        ] {
            let (value, _) = evaluate(
                &package,
                &parameters,
                &exists(source, equal(name("x"), name(case))),
                vec![copy(&c), copy(&l)],
                &ObjectEnvironment::default(),
            );
            assert!(matches!(&value, Value::Boolean(true)), "{case}");
        }

        // Reordering the source cases leaves one admitted declaration: an
        // unordered declaration node retains its members sorted, so a
        // declaration position never reaches the key.
        let reordered = declaration_preimage("Color", false, &["green", "red", "blue"]);
        let reordered_key = reordered
            .key(&kernel::bounds(), &kernel::storage())
            .unwrap();
        assert!(matches!(
            AdmittedEnumDeclaration::admit(
                reordered,
                reordered_key,
                &owners(),
                &kernel::bounds(),
                &kernel::storage(),
            )
            .unwrap_err(),
            fsl_semantics::value::NominalRefusal::Graph(invalid)
                if invalid.cause == SemanticGraphCause::UnsortedUnorderedMembers
        ));

        assert_eq!(
            ill_typed(
                &package,
                &[],
                &Expression::binary(
                    BinaryOperator::Less,
                    name("Color::red"),
                    name("Color::blue")
                ),
            ),
            IllTypedCause::OperatorIneligible
        );
    }

    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
    #[test]
    fn c06_reference_keyed_holder_sets_answer_every_query_form() {
        let types = holder_environment();
        let package = package({
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = copy_types(&types);
            declarations.models = vec![crate::support::model::object_model(
                "collection-algebra",
                "M::Obj",
                object_type("M::Obj"),
            )];
            declarations
        });
        let holder_type = ValueType::Composite(key("Holder"));
        let holders = collection_type(
            CollectionKind::Set,
            ValueType::Composite(key("Holder")),
            0,
            2,
        );
        let (h1, h2) = (holder(&types, "u1", "h1"), holder(&types, "u1", "h2"));
        let hs = formed(&holders, vec![copy(&h2), copy(&h1)]);
        let objects = ObjectEnvironment::new(
            ObjectClosure::new(
                &types,
                ["h1", "h2"].map(|identity| (reference("u1", identity), Vec::new())),
                &[],
                &kernel::bounds(),
                &kernel::storage(),
            )
            .unwrap(),
        );
        let parameters = [("hs", collection_value_type(holders)), ("h1", holder_type)];
        let run = |expression: Expression| {
            evaluate(
                &package,
                &parameters,
                &expression,
                vec![copy(&hs), copy(&h1)],
                &objects,
            )
            .0
        };
        let ordered = [copy(&h1), copy(&h2)];
        let mapped = run(Expression::query(
            BinderQuery::Map,
            "x".to_owned(),
            name("hs"),
            name("x"),
        ));
        assert!(same_values(elements(&mapped), &ordered));
        let converted = run(Expression::convert(
            TypeForm::collection(CollectionKind::Sequence, crate::support::type_form::SPAN)
                .with_arguments(vec![crate::support::type_form::named_type_form("Holder")])
                .with_bounds(vec!["0".to_owned(), "2".to_owned()]),
            name("hs"),
        ));
        let Value::Collection(sequence) = &converted else {
            panic!("a collection");
        };
        assert_eq!(sequence.collection_type().kind(), CollectionKind::Sequence);
        assert!(same_values(sequence.elements(), &ordered));
        assert!(same_value(
            &run(Expression::size(name("hs"), None)),
            &int(2)
        ));
        for expression in [
            Expression::contains(name("hs"), name("h1")),
            equal(name("hs"), name("hs")),
        ] {
            assert!(matches!(&run(expression), Value::Boolean(true)));
        }
    }

    /// SR-681 FND-002: `x in c` (`Contains`) is the second
    /// production caller of `member_equal`, distinct from collection
    /// construction's `coalesce` dedup (`c10` above). A foreign-universe
    /// probe raises `ForeignReference` with `required` the already-formed
    /// collection's member universe (`u1`) and `supplied` the probed item's
    /// (`u2`), the same `member_equal_stop(candidate, member, ..)` ->
    /// `plan_pairs(member, candidate)` convention `c10` exercises.
    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
    #[test]
    fn c06b_contains_a_foreign_universe_probe_refuses_required_is_the_member() {
        let types = holder_environment();
        let package = package({
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = copy_types(&types);
            declarations.models = vec![crate::support::model::object_model(
                "collection-algebra",
                "M::Obj",
                object_type("M::Obj"),
            )];
            declarations
        });
        let holder_type = ValueType::Composite(key("Holder"));
        let holders = collection_type(
            CollectionKind::Set,
            ValueType::Composite(key("Holder")),
            0,
            2,
        );
        let h1 = holder(&types, "u1", "h1");
        let probe = holder(&types, "u2", "h1");
        let hs = formed(&holders, vec![h1]);
        let objects = ObjectEnvironment::new(
            ObjectClosure::new(
                &types,
                [("u1", "h1"), ("u2", "h1")]
                    .map(|(universe, identity)| (reference(universe, identity), Vec::new())),
                &[],
                &kernel::bounds(),
                &kernel::storage(),
            )
            .unwrap(),
        );
        let parameters = [
            ("hs", collection_value_type(holders)),
            ("item", holder_type),
        ];
        let checked = check(
            &package,
            &parameters,
            &Expression::contains(name("hs"), name("item")),
        )
        .unwrap();
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = package
            .evaluate(&checked, vec![hs, probe], &objects, &mut ctx)
            .unwrap();
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                Refusal::ForeignReference { required, supplied },
            )))) => {
                assert_eq!(required, universe_id("u1"));
                assert_eq!(supplied, universe_id("u2"));
            }
            other => panic!("expected ForeignReference, got {other:?}"),
        }
    }

    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-9")]
    #[test]
    fn c11_converting_to_the_other_bound_admits_equality_without_loss() {
        let package = package({
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types =
                kernel::type_environment([crate::support::ids::declared_type()], []).unwrap();
            declarations
        });
        let x_type = collection_type(CollectionKind::Set, ValueType::Integer, 0, 2);
        let s_type = collection_type(CollectionKind::Set, ValueType::Integer, 0, 3);
        let parameters = [
            ("x", collection_value_type(copy_collection_type(&x_type))),
            ("s", collection_value_type(copy_collection_type(&s_type))),
        ];
        assert_eq!(
            ill_typed(&package, &parameters, &equal(name("x"), name("s"))),
            IllTypedCause::TypeMismatch
        );
        let widened = Expression::let_in(
            "y".to_owned(),
            Expression::convert(
                crate::support::type_form::type_form(&collection_value_type(copy_collection_type(
                    &s_type,
                ))),
                name("x"),
            ),
            equal(name("y"), name("s")),
        );
        let checked = check(&package, &parameters, &widened).unwrap();
        let losses = checked.term().body().root().losses();
        assert_eq!(losses.len(), 1);
        assert!(losses[0].discarded.is_empty());
        let (value, _) = evaluate(
            &package,
            &parameters,
            &widened,
            vec![
                formed(&x_type, values(&[1, 2])),
                formed(&s_type, values(&[1, 2])),
            ],
            &ObjectEnvironment::default(),
        );
        assert!(matches!(&value, Value::Boolean(true)), "{value:?}");
    }

    #[trace("FSpec-TC-189", "FSpec-FR-144-AC-10")]
    #[test]
    fn c12_collection_literals_take_their_unique_expected_type() {
        let package = package({
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types =
                kernel::type_environment([crate::support::ids::declared_type()], []).unwrap();
            declarations
        });
        let set = || literal_collection(CollectionKind::Set, &[2, 1]);
        assert_eq!(
            ill_typed(
                &package,
                &[],
                &equal(literal_collection(CollectionKind::Set, &[1, 2]), set()),
            ),
            IllTypedCause::AmbiguousLiteral
        );
        assert_eq!(
            ill_typed(
                &package,
                &[],
                &Expression::let_in(
                    "z".to_owned(),
                    literal_collection(CollectionKind::Set, &[1]),
                    Expression::size(name("z"), None)
                ),
            ),
            IllTypedCause::AmbiguousLiteral
        );

        let s_type = collection_type(CollectionKind::Set, ValueType::Integer, 0, 2);
        let parameters = [("s", collection_value_type(copy_collection_type(&s_type)))];
        let (value, _) = evaluate(
            &package,
            &parameters,
            &equal(name("s"), set()),
            vec![formed(&s_type, values(&[1, 2]))],
            &ObjectEnvironment::default(),
        );
        assert!(matches!(&value, Value::Boolean(true)), "{value:?}");
        assert_eq!(
            ill_typed(
                &package,
                &parameters,
                &equal(
                    name("s"),
                    literal_collection(CollectionKind::Sequence, &[1, 2])
                ),
            ),
            IllTypedCause::TypeMismatch
        );
    }
}

/// FSpec FR-144 "Indexing" and "Map values": a source map is read by `m[k]`,
/// `contains(m, k)` and `size(m)`, evaluated against supplied map values.
mod map_source {
    use crate::support::{kernel, route};
    use filament_eval::{FamilyOutcome, FamilyResult};
    use filament_exact::{
        from_admitted_map, CardinalityBound, Integer, MapType, Outcome, SemanticStop, Stop,
        Undefined, Value, ValueType,
    };
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_foundation::QualifiedName;
    use fsl_package::CheckedPackage;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use ix_trace_rs::trace;

    const FUNCTIONS: &str = "\
        function literal using v(): Map<Int[0, 3], Integer>[0, 4] pure { map[1 -> 10, 2 -> 20] }\n\
        function look using v(m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]): Integer pure \
        { if contains(m, k) then m[k] else 0 }\n\
        function has using v(m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]): Boolean pure \
        { contains(m, k) }\n\
        function entries using v(m: Map<Int[0, 3], Integer>[0, 4]): Integer pure { size(m) }\n";

    /// An unguarded read: linking refuses it, direct kernel evaluation runs it.
    const UNGUARDED: &str = "\
        function raw using v(m: Map<Int[0, 3], Integer>[0, 4], k: Int[0, 3]): Integer pure \
        { m[k] }\n";

    fn package(mode: CheckMode, functions: &str) -> CheckedPackage {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let text = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n{functions}"
        );
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
        crate::support::kernel::assemble(
            parsed.source().reference().clone(),
            "fixture".to_owned(),
            unit,
            Vec::new(),
            Vec::new(),
        )
        .expect("the assembler admits the declarations")
        .check(
            mode,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map(CheckedPackage::link)
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"))
    }

    fn integer(value: i64) -> Value {
        Value::Integer(Integer::from(value))
    }

    fn map(entries: &[(i64, i64)]) -> Value {
        let key = ValueType::Int(kernel::built(kernel::interval(
            Integer::from(0_i64),
            Integer::from(3_i64),
        )));
        let map_type = MapType::new(
            key,
            ValueType::Integer,
            Some(CardinalityBound::new(0, 4).unwrap()),
        )
        .expect("a scalar key");
        from_admitted_map(
            map_type,
            entries
                .iter()
                .map(|(key, value)| (integer(*key), integer(*value)))
                .collect(),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .expect("distinct keys")
    }

    fn call(package: &CheckedPackage, name: &str, arguments: Vec<Value>) -> Outcome<Value> {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = package
            .call(
                &QualifiedName::unqualified(
                    name,
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .expect("an identifier"),
                arguments,
                &ObjectEnvironment::default(),
                &mut ctx,
            )
            .expect("the call runs");
        let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
            panic!("a kernel outcome, not {:?}", evaluation.outcome);
        };
        outcome
    }

    fn whole(outcome: Outcome<Value>) -> i64 {
        match outcome {
            Outcome::Completed(Value::Integer(value)) => {
                i64::try_from(value.to_u64().expect("a small non-negative integer")).expect("fits")
            }
            Outcome::Completed(_) | Outcome::Stopped(_) => {
                panic!("a completed Integer")
            }
        }
    }

    fn truth(outcome: Outcome<Value>) -> bool {
        match outcome {
            Outcome::Completed(Value::Boolean(value)) => value,
            Outcome::Completed(_) | Outcome::Stopped(_) => {
                panic!("a completed Boolean")
            }
        }
    }

    #[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33")]
    #[test]
    fn map_lookup_and_bounds_evaluate() {
        let linked = package(CheckMode::Linked, FUNCTIONS);
        let held = || map(&[(2, 20), (1, 10)]);
        assert_eq!(whole(call(&linked, "look", vec![held(), integer(1)])), 10);
        assert_eq!(whole(call(&linked, "look", vec![held(), integer(2)])), 20);
        assert_eq!(whole(call(&linked, "look", vec![held(), integer(3)])), 0);
        assert!(truth(call(&linked, "has", vec![held(), integer(1)])));
        assert!(!truth(call(&linked, "has", vec![held(), integer(0)])));
        assert_eq!(whole(call(&linked, "entries", vec![held()])), 2);
        assert_eq!(whole(call(&linked, "entries", vec![map(&[])])), 0);
    }

    #[trace("FSpec-FR-144-AC-35", "FSpec-FR-322-AC-659")]
    #[test]
    fn evaluated_duplicate_map_keys_refuse_as_duplicate_member() {
        let linked = package(
            CheckMode::Linked,
            "function duplicate using v(): Map<Integer, Integer> pure { map[1 + 1 -> 10, 2 -> 20] }",
        );
        let evaluation = linked
            .call(
                &QualifiedName::unqualified(
                    "duplicate",
                    &crate::support::kernel::bounds(),
                    &crate::support::kernel::storage(),
                )
                .expect("an identifier"),
                vec![],
                &ObjectEnvironment::default(),
                &mut route::root(&route::bounds()),
            )
            .expect("the function evaluation is delivered");
        let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = evaluation.outcome
        else {
            panic!("expected the duplicate key to be a family refusal");
        };
        let code = cause.catalog_code();
        assert_eq!(
            (code.code(), code.cause()),
            ("ill_typed", "duplicate-member")
        );
    }

    #[trace("FSpec-FR-144-AC-35")]
    #[test]
    fn a_source_map_literal_evaluates_to_its_entries() {
        let linked = package(CheckMode::Linked, FUNCTIONS);
        let Outcome::Completed(Value::Map(actual)) = call(&linked, "literal", vec![]) else {
            panic!("the source map literal completes with a map");
        };
        let entries = actual.entries();
        assert_eq!(entries.len(), 2);
        assert_eq!(whole(Outcome::Completed(super::copy(&entries[0].0))), 1);
        assert_eq!(whole(Outcome::Completed(super::copy(&entries[0].1))), 10);
        assert_eq!(whole(Outcome::Completed(super::copy(&entries[1].0))), 2);
        assert_eq!(whole(Outcome::Completed(super::copy(&entries[1].1))), 20);
    }

    /// Direct kernel evaluation runs no linking proof, so an index with no
    /// element is the located `no-element` undefined outcome with no value.
    #[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-144-AC-33")]
    #[test]
    fn a_map_index_with_no_entry_is_undefined_under_kernel_evaluation() {
        let kernel = package(CheckMode::Kernel, UNGUARDED);
        assert_eq!(
            whole(call(&kernel, "raw", vec![map(&[(1, 10)]), integer(1)])),
            10
        );
        let absent = call(&kernel, "raw", vec![map(&[(1, 10)]), integer(2)]);
        assert!(
            matches!(
                absent,
                Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                    Undefined::NoElement
                )))
            ),
            "{absent:?}"
        );
    }
}
