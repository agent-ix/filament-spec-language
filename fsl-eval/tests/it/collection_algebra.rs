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
    construct_collection, form_collection, CollectionType, Deferred, FieldValue, OptionValue,
    Value, ValueType,
};
use filament_exact::{
    CardinalityBound, ChargePoint, CollectionKind, Incomplete, Integer, LimitKind, Meter, ObjectId,
    ObjectReference, Outcome, Refusal, ScalarLimits, UniverseId,
};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, EqualityOperand, EqualityOperator, FieldDeclaration,
    ObjectTypeDeclaration, TypeEnvironment,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use fsl_semantics::source::NodeWalk;
use ix_trace_rs::trace;

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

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

/// Evaluate the constructor `kind[values]` against `collection_type`.
fn construct(
    collection_type: &CollectionType,
    values: Vec<Value>,
    meter: &mut Meter,
) -> Outcome<Value> {
    let elements: Vec<Deferred<'_>> = values
        .into_iter()
        .map(|value| -> Deferred<'_> { Box::new(move |_: &mut Meter| Outcome::Completed(value)) })
        .collect();
    construct_collection(collection_type, elements, meter)
}

fn completed(collection_type: &CollectionType, values: Vec<Value>) -> Value {
    match construct(collection_type, values, &mut Meter::new(UNLIMITED)) {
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

fn equal(env: &TypeEnvironment, value_type: &ValueType, left: &Value, right: &Value) -> bool {
    let checked = env
        .check_equality(
            EqualityOperator::Equal,
            EqualityOperand::typed(value_type.clone()),
            EqualityOperand::typed(value_type.clone()),
            &EnumMemberIndex::default(),
        )
        .unwrap();
    match checked.evaluate(env, left, right, &mut Meter::new(UNLIMITED)) {
        Outcome::Completed(result) => result,
        other => panic!("equality completes, not {other:?}"),
    }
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

fn incomplete(
    limit_kind: LimitKind,
    limit: u64,
    consumed: u64,
    next_charge: i64,
    charge_point: ChargePoint,
) -> Outcome<Value> {
    Outcome::Incomplete(Incomplete {
        limit_kind,
        limit,
        consumed,
        next_charge: Integer::from(next_charge),
        charge_point,
    })
}

/// `Debug` comparison: completed values carry no `PartialEq`.
fn assert_outcome(actual: &Outcome<Value>, expected: &Outcome<Value>) {
    assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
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
        let value_type = ValueType::collection(declared.clone());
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
    let represented = |kind, occurrences: &[i64]| {
        let value = completed(&integers(kind, 3), values(occurrences));
        format!("{:?}", elements(&value))
    };
    let expect = |list: &[i64]| format!("{:?}", values(list));
    assert_eq!(
        represented(CollectionKind::Sequence, &[1, 1, 2]),
        expect(&[1, 1, 2])
    );
    assert_eq!(
        represented(CollectionKind::Set, &[1, 1, 2]),
        expect(&[1, 2])
    );
    // A bag lists each occurrence: `1` twice, `2` once.
    assert_eq!(
        represented(CollectionKind::Bag, &[1, 1, 2]),
        expect(&[1, 1, 2])
    );
    assert_eq!(
        represented(CollectionKind::OrderedSet, &[2, 1, 2]),
        expect(&[2, 1])
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-3")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-5")]
#[test]
fn c03_bound_violations_refuse_after_the_bound_charge() {
    let set = integers(CollectionKind::Set, 2);
    assert_eq!(elements(&completed(&set, values(&[1, 1, 2]))).len(), 2);

    let mut meter = Meter::new(UNLIMITED);
    assert_outcome(
        &construct(&set, values(&[1, 2, 3]), &mut meter),
        &Outcome::Refused(out_of_bound(BoundViolation::AboveMaximum, &set, 3)),
    );
    assert_eq!(
        crate::support::admitted_charge_points(&meter).last(),
        Some(&ChargePoint::CollectionBound)
    );
    assert!(!crate::support::admitted_charge_points(&meter)
        .contains(&ChargePoint::CollectionResultRetain));
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);

    let bag = integers(CollectionKind::Bag, 2);
    assert_outcome(
        &construct(&bag, values(&[1, 1, 2]), &mut Meter::new(UNLIMITED)),
        &Outcome::Refused(out_of_bound(BoundViolation::AboveMaximum, &bag, 3)),
    );
    let sequence = collection_type(CollectionKind::Sequence, ValueType::Integer, 1, 3);
    let refusal = out_of_bound(BoundViolation::BelowMinimum, &sequence, 0);
    assert_eq!(refusal.code(), Some("cardinality_out_of_bound"));
    assert_outcome(
        &construct(&sequence, vec![], &mut Meter::new(UNLIMITED)),
        &Outcome::Refused(refusal),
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
    let occurrences = values(&[1, 1, 2]);
    for kind in CollectionKind::ALL {
        let counted = if kind.is_unique() { 2 } else { 3 };
        let admitting = collection_type(kind, ValueType::Integer, counted, counted);
        assert_eq!(
            elements(&completed(&admitting, occurrences.clone())).len(),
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
            &construct(&refusing, occurrences.clone(), &mut Meter::new(UNLIMITED)),
            &Outcome::Refused(out_of_bound(violation, &refusing, counted)),
        );
    }
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-4")]
#[test]
fn c04_canonical_order_is_key_order() {
    let set = integers(CollectionKind::Set, 3);
    for source in [[3, 1, 2], [2, 3, 1]] {
        assert_eq!(
            format!("{:?}", elements(&completed(&set, values(&source)))),
            format!("{:?}", values(&[1, 2, 3]))
        );
    }

    let options = collection_type(
        CollectionKind::Set,
        ValueType::option(ValueType::Integer),
        0,
        2,
    );
    let none = OptionValue::none(ValueType::Integer);
    let one = OptionValue::present(ValueType::Integer, int(1)).unwrap();
    assert_eq!(
        format!(
            "{:?}",
            elements(&completed(&options, vec![one.clone(), none.clone()]))
        ),
        format!("{:?}", [none, one])
    );

    let text_type = TextType::new(0, 4, TextProfile::BinaryUtf8).unwrap();
    let text = |payload: &str| match admit_text(
        &TextPayload::from_utf8(payload.as_bytes()).unwrap(),
        &text_type,
        &mut Meter::new(UNLIMITED),
    ) {
        Outcome::Completed(text) => Value::Text(text),
        other => panic!("text admits, not {other:?}"),
    };
    let texts = collection_type(CollectionKind::Set, ValueType::Text(text_type), 0, 2);
    assert_eq!(
        format!(
            "{:?}",
            elements(&completed(&texts, vec![text("b"), text("a")]))
        ),
        format!("{:?}", [text("a"), text("b")])
    );
}

fn holder_environment() -> TypeEnvironment {
    TypeEnvironment::new(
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

fn holder(env: &TypeEnvironment, universe: &str, identity: &str) -> Value {
    let reference = ObjectReference::new(
        universe_id(universe),
        object_type("M::Obj"),
        ObjectId::new(identity).unwrap(),
    );
    env.record(
        key("Holder"),
        vec![("r", FieldValue::Present(Value::Reference(reference)))],
    )
    .unwrap()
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
    let (h1, h2) = (holder(&env, "u1", "h1"), holder(&env, "u1", "h2"));
    let hs = completed(&holders, vec![h2.clone(), h1.clone()]);
    assert_eq!(format!("{:?}", elements(&hs)), format!("{:?}", [h1, h2]));
    let hs_type = ValueType::collection(holders);
    assert!(env.try_check_type(&hs_type).is_ok());
    assert!(equal(&env, &hs_type, &hs, &hs));

    let floats = collection_type(
        CollectionKind::Set,
        ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
        0,
        2,
    );
    let records = collection_type(CollectionKind::Bag, ValueType::Composite(key("F")), 0, 2);
    for declared in [floats, records] {
        assert!(env.try_check_type(&ValueType::collection(declared)).is_ok());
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
    let set_type = ValueType::collection(floats.clone());
    assert!(env.try_check_type(&set_type).is_ok());
    let records = collection_type(CollectionKind::Bag, ValueType::Composite(key("F")), 0, 2);
    assert!(env.try_check_type(&ValueType::collection(records)).is_ok());

    let bits = |b: u64| Value::Float(IeeeValue::binary64(b));
    let (plus_zero, minus_zero) = (bits(0), bits(0x8000_0000_0000_0000));
    let (qnan, qnan2) = (bits(0x7ff8_0000_0000_0000), bits(0x7ff8_0000_0000_0001));
    let set = |values: Vec<Value>| completed(&floats, values);
    assert!(equal(
        &env,
        &set_type,
        &set(vec![qnan.clone()]),
        &set(vec![qnan.clone()])
    ));
    assert!(!equal(
        &env,
        &set_type,
        &set(vec![plus_zero.clone()]),
        &set(vec![minus_zero.clone()])
    ));
    let not_equal = env
        .check_equality(
            EqualityOperator::NotEqual,
            EqualityOperand::typed(set_type.clone()),
            EqualityOperand::typed(set_type.clone()),
            &EnumMemberIndex::default(),
        )
        .unwrap();
    assert_eq!(
        not_equal.evaluate(
            &env,
            &set(vec![plus_zero.clone()]),
            &set(vec![minus_zero.clone()]),
            &mut Meter::new(UNLIMITED),
        ),
        Outcome::Completed(true),
        "sets containing +0 and -0 are not equal"
    );
    assert!(equal(
        &env,
        &set_type,
        &set(vec![plus_zero.clone(), minus_zero.clone()]),
        &set(vec![minus_zero, plus_zero])
    ));
    assert!(!equal(&env, &set_type, &set(vec![qnan]), &set(vec![qnan2])));
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c07_set_construction_charges_membership_comparisons_in_retention_order() {
    let set = integers(CollectionKind::Set, 3);
    let mut meter = Meter::new(UNLIMITED);
    let outcome = construct(&set, values(&[1, 2, 1]), &mut meter);
    let Outcome::Completed(value) = outcome else {
        panic!("construction completes");
    };
    assert_eq!(
        format!("{:?}", elements(&value)),
        format!("{:?}", values(&[1, 2]))
    );
    assert_eq!(
        crate::support::admitted_charge_points(&meter),
        [
            ChargePoint::CollectionElement,
            ChargePoint::CollectionElement,
            ChargePoint::CollectionElement,
            ChargePoint::CollectionMemberWalk,
            ChargePoint::CollectionMemberTest,
            ChargePoint::CollectionMemberWalk,
            ChargePoint::CollectionMemberTest,
            ChargePoint::CollectionBound,
            ChargePoint::CollectionResultRetain,
        ]
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 11);
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 3);
    assert_eq!(meter.consumed(LimitKind::ValueOccurrences), 3);
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c08_denied_construction_charges_expose_no_collection() {
    let set = integers(CollectionKind::Set, 3);
    for (limits, expected) in [
        (
            ScalarLimits {
                work_units: 4,
                ..UNLIMITED
            },
            incomplete(
                LimitKind::WorkUnits,
                4,
                3,
                2,
                ChargePoint::CollectionMemberWalk,
            ),
        ),
        (
            ScalarLimits {
                work_units: 10,
                ..UNLIMITED
            },
            incomplete(
                LimitKind::WorkUnits,
                10,
                10,
                1,
                ChargePoint::CollectionResultRetain,
            ),
        ),
        (
            ScalarLimits {
                value_occurrences: 2,
                ..UNLIMITED
            },
            incomplete(
                LimitKind::ValueOccurrences,
                2,
                2,
                3,
                ChargePoint::CollectionResultRetain,
            ),
        ),
    ] {
        assert_outcome(
            &construct(&set, values(&[1, 2, 1]), &mut Meter::new(limits)),
            &expected,
        );
    }
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-8")]
#[test]
fn c09_sequence_and_rejected_set_charge_exact_work() {
    let sequence = integers(CollectionKind::Sequence, 3);
    let mut meter = Meter::new(UNLIMITED);
    assert!(matches!(
        construct(&sequence, values(&[1, 1]), &mut meter),
        Outcome::Completed(_)
    ));
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 4);
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 3);

    let set = integers(CollectionKind::Set, 1);
    let mut meter = Meter::new(UNLIMITED);
    assert_outcome(
        &construct(&set, values(&[1, 2]), &mut meter),
        &Outcome::Refused(out_of_bound(BoundViolation::AboveMaximum, &set, 2)),
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 6);
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-6")]
#[trace("FSpec-TC-189", "FSpec-FR-144-AC-7")]
#[test]
fn c10_reference_holder_sets_charge_pairs_and_refuse_foreign_universes() {
    let env = holder_environment();
    let holders = collection_type(
        CollectionKind::Set,
        ValueType::Composite(key("Holder")),
        0,
        3,
    );
    let (h1, h2) = (holder(&env, "u1", "h1"), holder(&env, "u1", "h2"));
    let mut meter = Meter::new(UNLIMITED);
    let Outcome::Completed(value) = construct(
        &holders,
        vec![h1.clone(), h2.clone(), h1.clone()],
        &mut meter,
    ) else {
        panic!("construction completes");
    };
    assert_eq!(
        format!("{:?}", elements(&value)),
        format!("{:?}", [&h1, &h2])
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 17);
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 5);

    let hx = holder(&env, "u2", "hx");
    let mut meter = Meter::new(UNLIMITED);
    // `coalesce` tests each later candidate (`hx`, universe `u2`) against an
    // already-retained member (`h1`, universe `u1`) via
    // `member_equal_stop(candidate, member, ..)`, whose `plan_pairs(member,
    // candidate)` call makes the already-retained member `required` and the
    // candidate `supplied` (`required` is the universe already in
    // force, `supplied` the one tested against it).
    assert_outcome(
        &construct(&holders, vec![h1, hx], &mut meter),
        &Outcome::Refused(Refusal::ForeignReference {
            required: universe_id("u1"),
            supplied: universe_id("u2"),
        }),
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 6);
    assert!(!crate::support::admitted_charge_points(&meter)
        .contains(&ChargePoint::CollectionMemberTest));
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-3")]
#[test]
fn c11_the_bound_is_part_of_the_collection_type() {
    let env = TypeEnvironment::default();
    let x = ValueType::collection(integers(CollectionKind::Set, 2));
    let s = ValueType::collection(integers(CollectionKind::Set, 3));
    assert_eq!(
        env.check_equality(
            EqualityOperator::Equal,
            EqualityOperand::typed(x),
            EqualityOperand::typed(s),
            &EnumMemberIndex::default(),
        ),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
}

#[trace("FSpec-TC-189", "FSpec-FR-144-AC-2")]
#[trace("TC-136", "FR-049-AC-3")]
#[test]
fn formed_occurrences_outside_the_element_type_refuse_at_their_index() {
    let set = integers(CollectionKind::Set, 3);
    let refused = form_collection(
        &set,
        vec![int(1), Value::Boolean(true)],
        &mut Meter::new(UNLIMITED),
    )
    .unwrap_err();
    // `form_collection` is `filament_exact`'s own function now, so
    // its refusal is the kernel's own `Component`, not FSL's name-keyed one.
    assert_eq!(refused.component, filament_exact::Component::Element(1));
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
        Expression::integer(Integer::from(value))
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
                .map(|(name, value_type)| ((*name).to_owned(), value_type.clone()))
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

    /// The completed value and the admitted charges of one evaluation.
    fn evaluate(
        package: &CheckedPackage,
        parameters: &[(&str, ValueType)],
        expression: &Expression,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
    ) -> (Value, Vec<ChargePoint>) {
        let checked = check(package, parameters, expression).unwrap();
        let mut meter = Meter::new(UNLIMITED);
        let evaluation = package
            .evaluate(&checked, arguments, objects, &mut meter)
            .unwrap();
        match evaluation.outcome {
            FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(value)) => {
                (value, crate::support::admitted_charge_points(&meter))
            }
            other => panic!("a completed value, not {other:?}"),
        }
    }

    fn visits(charges: &[ChargePoint]) -> usize {
        charges
            .iter()
            .filter(|charge| **charge == ChargePoint::CollectionVisit)
            .count()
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
        )
        .unwrap()
    }

    fn admit(label: &str, ordered: bool, members: &[&str]) -> EnumBinding {
        let preimage = declaration_preimage(label, ordered, members);
        let key = preimage.key().unwrap();
        let declaration = AdmittedEnumDeclaration::admit(preimage, key, &owners()).unwrap();
        let members = members
            .iter()
            .map(|case| {
                let member = EnumMemberPreimage::new(declaration.key(), *case).unwrap();
                let key = member.key().unwrap();
                declaration.admit_member(&member, key).unwrap()
            })
            .collect();
        EnumBinding {
            name: label.to_owned(),
            declaration,
            members,
        }
    }

    fn member(binding: &EnumBinding, case: &str) -> Value {
        let member = binding
            .members
            .iter()
            .find(|member| member.case() == case)
            .unwrap();
        Value::Enum(filament_exact::EnumMember::new(
            member.variant(),
            u32::try_from(member.position()).unwrap(),
        ))
    }

    fn formed(value_type: &CollectionType, values: Vec<Value>) -> Value {
        filament_exact::form_collection(value_type, values, &mut Meter::new(UNLIMITED))
            .unwrap()
            .completed()
            .unwrap()
    }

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
            ("c", ValueType::collection(colors)),
            ("l", ValueType::collection(levels)),
        ];
        for (source, case, expected_visits) in [
            ("c", "Color::blue", 1),
            ("c", "Color::red", 3),
            ("l", "Level::high", 1),
        ] {
            let (value, charges) = evaluate(
                &package,
                &parameters,
                &exists(source, equal(name("x"), name(case))),
                vec![c.clone(), l.clone()],
                &ObjectEnvironment::default(),
            );
            assert_eq!(format!("{value:?}"), format!("{:?}", Value::Boolean(true)));
            assert_eq!(visits(&charges), expected_visits, "{case}");
        }

        // Reordering the source cases leaves one admitted declaration: an
        // unordered declaration node retains its members sorted, so a
        // declaration position never reaches the key.
        let reordered = declaration_preimage("Color", false, &["green", "red", "blue"]);
        assert!(matches!(
            AdmittedEnumDeclaration::admit(
                reordered.clone(),
                reordered.key().unwrap(),
                &owners())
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
            declarations.types = types.clone();
            declarations.models = vec![crate::support::model::object_model(
                "collection-algebra",
                "M::Obj",
                object_type("M::Obj"),
            )];
            declarations
        });
        let holder_type = ValueType::Composite(key("Holder"));
        let holders = collection_type(CollectionKind::Set, holder_type.clone(), 0, 2);
        let (h1, h2) = (holder(&types, "u1", "h1"), holder(&types, "u1", "h2"));
        let hs = formed(&holders, vec![h2.clone(), h1.clone()]);
        let objects = ObjectEnvironment::new(
            ObjectClosure::new(
                &types,
                ["h1", "h2"].map(|identity| {
                    (
                        ObjectReference::new(
                            universe_id("u1"),
                            object_type("M::Obj"),
                            ObjectId::new(identity).unwrap(),
                        ),
                        Vec::new(),
                    )
                }),
                &[],
            )
            .unwrap(),
        );
        let parameters = [("hs", ValueType::collection(holders)), ("h1", holder_type)];
        let run = |expression: Expression| {
            evaluate(
                &package,
                &parameters,
                &expression,
                vec![hs.clone(), h1.clone()],
                &objects,
            )
            .0
        };
        let ordered = format!("{:?}", [h1.clone(), h2.clone()]);
        let mapped = run(Expression::query(
            BinderQuery::Map,
            "x".to_owned(),
            name("hs"),
            name("x"),
        ));
        assert_eq!(format!("{:?}", elements(&mapped)), ordered);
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
        assert_eq!(format!("{:?}", sequence.elements()), ordered);
        assert_eq!(
            format!("{:?}", run(Expression::size(name("hs"), None))),
            format!("{:?}", int(2))
        );
        for expression in [
            Expression::contains(name("hs"), name("h1")),
            equal(name("hs"), name("hs")),
        ] {
            assert_eq!(
                format!("{:?}", run(expression)),
                format!("{:?}", Value::Boolean(true))
            );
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
            declarations.types = types.clone();
            declarations.models = vec![crate::support::model::object_model(
                "collection-algebra",
                "M::Obj",
                object_type("M::Obj"),
            )];
            declarations
        });
        let holder_type = ValueType::Composite(key("Holder"));
        let holders = collection_type(CollectionKind::Set, holder_type.clone(), 0, 2);
        let h1 = holder(&types, "u1", "h1");
        let probe = holder(&types, "u2", "h1");
        let hs = formed(&holders, vec![h1]);
        let objects = ObjectEnvironment::new(
            ObjectClosure::new(
                &types,
                [("u1", "h1"), ("u2", "h1")].map(|(universe, identity)| {
                    (
                        ObjectReference::new(
                            universe_id(universe),
                            object_type("M::Obj"),
                            ObjectId::new(identity).unwrap(),
                        ),
                        Vec::new(),
                    )
                }),
                &[],
            )
            .unwrap(),
        );
        let parameters = [
            ("hs", ValueType::collection(holders)),
            ("item", holder_type),
        ];
        let checked = check(
            &package,
            &parameters,
            &Expression::contains(name("hs"), name("item")),
        )
        .unwrap();
        let mut meter = Meter::new(UNLIMITED);
        let evaluation = package
            .evaluate(&checked, vec![hs, probe], &objects, &mut meter)
            .unwrap();
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Refused(Refusal::ForeignReference {
                required,
                supplied,
            })) => {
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
                TypeEnvironment::new([crate::support::ids::declared_type()], []).unwrap();
            declarations
        });
        let x_type = collection_type(CollectionKind::Set, ValueType::Integer, 0, 2);
        let s_type = collection_type(CollectionKind::Set, ValueType::Integer, 0, 3);
        let parameters = [
            ("x", ValueType::collection(x_type.clone())),
            ("s", ValueType::collection(s_type.clone())),
        ];
        assert_eq!(
            ill_typed(&package, &parameters, &equal(name("x"), name("s"))),
            IllTypedCause::TypeMismatch
        );
        let widened = Expression::let_in(
            "y".to_owned(),
            Expression::convert(
                crate::support::type_form::type_form(&ValueType::collection(s_type.clone())),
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
        assert_eq!(format!("{value:?}"), format!("{:?}", Value::Boolean(true)));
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
                TypeEnvironment::new([crate::support::ids::declared_type()], []).unwrap();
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
        let parameters = [("s", ValueType::collection(s_type.clone()))];
        let (value, _) = evaluate(
            &package,
            &parameters,
            &equal(name("s"), set()),
            vec![formed(&s_type, values(&[1, 2]))],
            &ObjectEnvironment::default(),
        );
        assert_eq!(format!("{value:?}"), format!("{:?}", Value::Boolean(true)));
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
    use super::UNLIMITED;
    use filament_eval::{FamilyOutcome, FamilyResult};
    use filament_exact::{
        from_admitted_map, CardinalityBound, Integer, IntegerInterval, LimitKind, MapType, Meter,
        Outcome, Undefined, Value, ValueType,
    };
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_foundation::QualifiedName;
    use fsl_package::CheckedPackage;
    use fsl_semantics::check::PackageDeclarations;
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
        PackageDeclarations::assemble(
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
        let key = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(3_i64)).unwrap(),
        );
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
        )
        .expect("distinct keys")
    }

    fn call(package: &CheckedPackage, name: &str, arguments: Vec<Value>) -> Outcome<Value> {
        call_metered(package, name, arguments).0
    }

    /// The outcome of `name(arguments)` and the work units it charged.
    fn call_metered(
        package: &CheckedPackage,
        name: &str,
        arguments: Vec<Value>,
    ) -> (Outcome<Value>, u64) {
        let mut meter = Meter::new(UNLIMITED);
        meter.enable_charge_accounting();
        let evaluation = package
            .call(
                &QualifiedName::unqualified(name).expect("an identifier"),
                arguments,
                &ObjectEnvironment::default(),
                &mut meter,
            )
            .expect("the call runs");
        let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
            panic!("a kernel outcome, not {:?}", evaluation.outcome);
        };
        let work = meter
            .take_charge_accounting()
            .map_or(0, |accounting| accounting.amount(LimitKind::WorkUnits));
        (outcome, work)
    }

    fn whole(outcome: Outcome<Value>) -> i64 {
        match outcome {
            Outcome::Completed(Value::Integer(value)) => {
                i64::try_from(value.to_u64().expect("a small non-negative integer")).expect("fits")
            }
            Outcome::Completed(_)
            | Outcome::Undefined(_)
            | Outcome::Refused(_)
            | Outcome::Incomplete(_) => {
                panic!("a completed Integer")
            }
        }
    }

    fn truth(outcome: Outcome<Value>) -> bool {
        match outcome {
            Outcome::Completed(Value::Boolean(value)) => value,
            Outcome::Completed(_)
            | Outcome::Undefined(_)
            | Outcome::Refused(_)
            | Outcome::Incomplete(_) => {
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
                &QualifiedName::unqualified("duplicate").expect("an identifier"),
                vec![],
                &ObjectEnvironment::default(),
                &mut Meter::new(UNLIMITED),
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
        assert_eq!(whole(Outcome::Completed(entries[0].0.clone())), 1);
        assert_eq!(whole(Outcome::Completed(entries[0].1.clone())), 10);
        assert_eq!(whole(Outcome::Completed(entries[1].0.clone())), 2);
        assert_eq!(whole(Outcome::Completed(entries[1].1.clone())), 20);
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
        let (absent, absent_work) = call_metered(&kernel, "raw", vec![map(&[(1, 10)]), integer(2)]);
        assert!(matches!(absent, Outcome::Undefined(Undefined::NoElement)));
        // FR-144-AC-34: an absent key charges neither `collection.element` nor
        // `collection.result-retain`: a present read pays one work unit for each.
        let (_, present_work) = call_metered(&kernel, "raw", vec![map(&[(1, 10)]), integer(1)]);
        assert_eq!(present_work, absent_work + 2);
    }
}
