// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-190 collection query and conversion algebra over the real `value`
//! checker and evaluator boundary (FR-145).

use crate::cause_assertions;

use filament_checked::model::expression::ExpressionRecord;
use filament_checked::node::CollectionLoss;
use filament_checked::node::CollectionProperty;
use filament_eval::FamilyOutcome;
use filament_exact::EffectiveId;
use filament_exact::NodeKey;
use filament_exact::{
    BoundViolation, Bounds, CancelCause, CardinalityBound, CollectionKind, Integer,
    IntegerInterval, ObjectReference, Outcome, Refusal, SemanticStop, Stop, Undefined, UnitId,
    UniverseId,
};
use filament_exact::{
    CarriedQuantityType, DecimalType, Quantity, QuantityCarrier, Rational, RationalDomain,
    RoundingMode,
};
use filament_exact::{CollectionType, FieldValue, Value, ValueType};
use filament_exact::{IllTypedCause, Presence};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::{Accumulation, BinaryOperator, BinderQuery, Expression, FunctionDeclaration};
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    CheckCause, Obligation, OperandText, PackageDeclarations, ProvedInterval, SemanticCheckRefusal,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::source::NodeWalk;
use ix_trace_rs::trace;

use crate::collection_algebra::same_value;
use crate::support::{kernel, route};

/// A copy of `value` under the roomy fixture bounds.
fn copy(value: &Value) -> Value {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn copy_type(value_type: &ValueType) -> ValueType {
    kernel::built(value_type.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn copy_types(types: &TypeEnvironment) -> TypeEnvironment {
    kernel::built(types.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// A proved-interval end.
fn boxed(value: impl Into<Integer>) -> filament_exact::StorageBox<Integer> {
    kernel::built(filament_exact::StorageBox::admitted(
        value.into(),
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

fn copy_collection_type(collection_type: &CollectionType) -> CollectionType {
    kernel::built(collection_type.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// `collection_type` as a value type.
fn collection_value(collection_type: CollectionType) -> ValueType {
    kernel::built(ValueType::collection(
        collection_type,
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

/// A pre-cancelled handle: every evaluation under it stops with the cause
/// and exposes no value.
fn cancelled() -> Bounds {
    route::cancelled(CancelCause::Requested)
}

/// The kernel undefined stop.
fn undefined(undefined: Undefined) -> Outcome<Value> {
    Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(undefined)))
}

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

fn ints(values: &[i64]) -> Vec<Value> {
    values.iter().copied().map(int).collect()
}

fn int_type(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(kernel::built(kernel::interval(
        Integer::from(lower),
        Integer::from(upper),
    )))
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

fn of(kind: CollectionKind, element: ValueType, minimum: u64, maximum: u64) -> ValueType {
    kernel::built(ValueType::collection(
        collection_type(kind, element, minimum, maximum),
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

fn integers(kind: CollectionKind, minimum: u64, maximum: u64) -> ValueType {
    of(kind, ValueType::Integer, minimum, maximum)
}

fn name(spelling: &str) -> Expression {
    Expression::name(spelling.to_owned())
}

fn literal(value: i64) -> Expression {
    Expression::integer(value)
}

fn binary(operator: BinaryOperator, left: Expression, right: Expression) -> Expression {
    Expression::binary(operator, left, right)
}

fn query(query: BinderQuery, source: &str, body: Expression) -> Expression {
    Expression::query(query, "x".to_owned(), name(source), body)
}

fn accumulate(
    form: Accumulation,
    accumulator_type: &str,
    source: &str,
    step: Expression,
    identity: Option<Expression>,
) -> Expression {
    Expression::accumulate(
        form,
        fsl_forms::DeclaredName {
            name: accumulator_type.to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
        },
        "acc".to_owned(),
        "x".to_owned(),
        name(source),
        step,
        identity,
    )
}

fn convert(target: ValueType, operand: &str) -> Expression {
    Expression::convert(crate::support::type_form::type_form(&target), name(operand))
}

fn aliases() -> Vec<(String, ValueType)> {
    vec![
        ("Total".to_owned(), ValueType::Integer),
        ("Small".to_owned(), int_type(0, 30)),
        ("Flag".to_owned(), ValueType::Boolean),
        ("Tiny".to_owned(), int_type(0, 5)),
        ("Three".to_owned(), int_type(0, 3)),
        ("Positive".to_owned(), int_type(1, 3)),
        ("Hundred".to_owned(), int_type(0, 100)),
        ("Li".to_owned(), carried(integer_carrier(-5, 5))),
        ("Lp".to_owned(), carried(integer_carrier(1, 5))),
        (
            "Ld".to_owned(),
            carried(decimal_carrier(RoundingMode::NearestEven)),
        ),
        (
            "Lx".to_owned(),
            carried(decimal_carrier(RoundingMode::Exact)),
        ),
        ("Lr".to_owned(), carried(rational_carrier())),
    ]
}

fn package(types: TypeEnvironment, functions: Vec<FunctionDeclaration>) -> CheckedPackage {
    let graph = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.aliases = aliases();
        declarations.functions = functions;
        // FR-094: `holder_environment`'s `Reference<M::Obj>` field keys
        // over this model's node.
        declarations.models = vec![crate::support::model::object_model(
            "collection-queries",
            "M::Obj",
            object_type("M::Obj"),
        )];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap();
    // ADR-013 T-1 (FR-087): the S4 link step, over an empty
    // dependency closure -- this fixture declares no import.
    CheckedPackage::link(graph)
}

fn plain() -> CheckedPackage {
    package(TypeEnvironment::default(), Vec::new())
}

fn check(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
) -> Result<ExpressionRecord, SemanticCheckRefusal> {
    check_as(package, parameters, expression, None)
}

/// [`check`] against an expected type, which a collection literal needs to
/// fix its bound.
fn check_as(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    expected: Option<&ValueType>,
) -> Result<ExpressionRecord, SemanticCheckRefusal> {
    let parameters = parameters
        .iter()
        .map(|(name, value_type)| ((*name).to_owned(), copy_type(value_type)))
        .collect();
    package.checker_record().check_expression(
        parameters,
        expression,
        expected,
        CheckMode::Kernel,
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

/// A collection argument formed by the real kernel from `values`.
fn collection(value_type: &ValueType, values: Vec<Value>) -> Value {
    let ValueType::Collection(collection_type) = value_type else {
        panic!("a collection type");
    };
    filament_exact::form_collection(
        collection_type,
        values,
        &kernel::bounds(),
        &kernel::storage(),
    )
    .completed()
    .unwrap()
}

/// One evaluation's outcome.
struct Run {
    outcome: Outcome<Value>,
}

fn run(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    arguments: Vec<Value>,
    bounds: Bounds,
) -> Run {
    run_in(
        package,
        parameters,
        expression,
        arguments,
        bounds,
        &ObjectEnvironment::default(),
    )
}

fn run_in(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    arguments: Vec<Value>,
    bounds: Bounds,
    objects: &ObjectEnvironment,
) -> Run {
    let checked = check(package, parameters, expression).unwrap();
    evaluate_checked(package, &checked, arguments, bounds, objects)
}

fn evaluate_checked(
    package: &CheckedPackage,
    checked: &ExpressionRecord,
    arguments: Vec<Value>,
    bounds: Bounds,
    objects: &ObjectEnvironment,
) -> Run {
    let mut ctx = route::root(&bounds);
    // A handle cancelled before the evaluation stops it before admission;
    // the call failure carries the cause the kernel stop names.
    let evaluation = match package.evaluate(checked, arguments, objects, &mut ctx) {
        Ok(evaluation) => evaluation,
        Err(filament_eval::CallFailure::Cancelled(cause)) => {
            return Run {
                outcome: Outcome::Stopped(Stop::Cancelled { cause }),
            };
        }
        Err(failure) => panic!("the evaluation is admitted: {failure:?}"),
    };
    let outcome = match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    };
    Run { outcome }
}

fn completed(run: &Run) -> &Value {
    match &run.outcome {
        Outcome::Completed(value) => value,
        other => panic!("a completed value, not {other:?}"),
    }
}

#[trace("FSpec-TC-1320", "FSpec-FR-144-AC-31")]
#[trace("FSpec-TC-1927", "FSpec-FR-144-AC-34")]
#[test]
fn index_reads_ordered_collection_elements_and_returns_no_element_out_of_range() {
    let package = plain();
    for (kind, values, good_index, expected, bad_indexes) in [
        (CollectionKind::Sequence, vec![7, 8, 7], 2, 7, vec![-1, 3]),
        (CollectionKind::OrderedSet, vec![7, 8], 1, 8, vec![2]),
    ] {
        let collection_type = integers(kind, 0, 3);
        let good = run(
            &package,
            &[("c", copy_type(&collection_type))],
            &Expression::index(name("c"), literal(good_index)),
            vec![collection(&collection_type, ints(&values))],
            route::bounds(),
        );
        assert!(same_value(&completed(&good), &int(expected)));

        for bad_index in bad_indexes {
            let checked = check(
                &package,
                &[("c", copy_type(&collection_type))],
                &Expression::index(name("c"), literal(bad_index)),
            )
            .expect("Kernel checks leave the index obligation to evaluation");
            let bounds = route::bounds();
            let mut ctx = route::root(&bounds);
            let evaluation = package
                .evaluate(
                    &checked,
                    vec![collection(&collection_type, ints(&values))],
                    &ObjectEnvironment::default(),
                    &mut ctx,
                )
                .unwrap();
            assert!(matches!(
                evaluation.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(Undefined::NoElement)
                )))
            ));
            assert_eq!(
                evaluation.location.as_ref(),
                Some(checked.term().body().root().location())
            );
        }
    }
}

fn elements(value: &Value) -> Vec<Value> {
    match value {
        Value::Collection(collection) => collection.elements().iter().map(copy).collect(),
        other => panic!("a collection, not {other:?}"),
    }
}

/// The integer a value is, or a failed test.
fn integer_of(value: &Value) -> Integer {
    match value {
        Value::Integer(integer) => {
            kernel::built(integer.checked_copy(&kernel::bounds(), &kernel::storage()))
        }
        other => panic!("an integer, not {other:?}"),
    }
}

/// The boolean a value is, or a failed test.
fn boolean_of(value: &Value) -> bool {
    match value {
        Value::Boolean(boolean) => *boolean,
        other => panic!("a boolean, not {other:?}"),
    }
}

fn assert_elements(run: &Run, expected: &[i64]) {
    let held: Vec<Integer> = elements(completed(run)).iter().map(integer_of).collect();
    let expected: Vec<Integer> = expected.iter().copied().map(Integer::from).collect();
    assert_eq!(held, expected);
}

/// The cancellation stop of [`cancelled`], spelled.
fn cancelled_stop() -> String {
    format!(
        "{:?}",
        Outcome::<Value>::Stopped(Stop::Cancelled {
            cause: CancelCause::Requested
        })
    )
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-1")]
#[test]
fn q01_map_keeps_the_source_kind_and_derives_its_bound() {
    let package = plain();
    let body = query(BinderQuery::Map, "c", literal(0));
    let cases = [
        (CollectionKind::Sequence, 0, vec![1, 2], vec![0, 0], 0),
        (CollectionKind::Set, 1, vec![1, 2], vec![0], 1),
        (CollectionKind::Bag, 0, vec![1, 2], vec![0, 0], 0),
        (CollectionKind::OrderedSet, 0, vec![2, 1], vec![0], 0),
    ];
    for (kind, minimum, source, expected, result_minimum) in cases {
        let source_type = integers(kind, minimum, 2);
        let checked = check(&package, &[("c", copy_type(&source_type))], &body).unwrap();
        assert_eq!(
            checked.term().body().root().value_type(),
            &integers(kind, result_minimum, 2)
        );
        let result = run(
            &package,
            &[("c", copy_type(&source_type))],
            &body,
            vec![collection(&source_type, ints(&source))],
            route::bounds(),
        );
        assert_elements(&result, &expected);
    }
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-1")]
#[test]
fn q02_filter_keeps_multiplicity_and_first_occurrence_order() {
    let package = plain();
    let bag = integers(CollectionKind::Bag, 1, 3);
    let kept = query(
        BinderQuery::Filter,
        "b",
        binary(BinaryOperator::Equal, name("x"), literal(1)),
    );
    let checked = check(&package, &[("b", copy_type(&bag))], &kept).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &integers(CollectionKind::Bag, 0, 3)
    );
    let result = run(
        &package,
        &[("b", copy_type(&bag))],
        &kept,
        vec![collection(&bag, ints(&[1, 1, 2]))],
        route::bounds(),
    );
    assert_elements(&result, &[1, 1]);

    let ordered = integers(CollectionKind::OrderedSet, 1, 3);
    let dropped = query(
        BinderQuery::Filter,
        "o",
        binary(BinaryOperator::NotEqual, name("x"), literal(1)),
    );
    let checked = check(&package, &[("o", copy_type(&ordered))], &dropped).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &integers(CollectionKind::OrderedSet, 0, 3)
    );
    let result = run(
        &package,
        &[("o", copy_type(&ordered))],
        &dropped,
        vec![collection(&ordered, ints(&[2, 1, 3]))],
        route::bounds(),
    );
    assert_elements(&result, &[2, 3]);
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-4")]
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-6")]
#[test]
fn q03_flatten_admits_kinds_and_derives_bounds() {
    let package = plain();
    let flatten = Expression::flatten(name("c"));
    let cases = [
        (
            CollectionKind::Sequence,
            vec![vec![1, 2], vec![2]],
            vec![1, 2, 2],
        ),
        (CollectionKind::Set, vec![vec![1], vec![1, 2]], vec![1, 2]),
        (
            CollectionKind::Bag,
            vec![vec![1], vec![1, 2]],
            vec![1, 1, 2],
        ),
        (
            CollectionKind::OrderedSet,
            vec![vec![2, 1], vec![1, 3]],
            vec![2, 1, 3],
        ),
    ];
    for (kind, inner, expected) in cases {
        let inner_type = integers(kind, 0, 2);
        let outer_type = of(kind, copy_type(&inner_type), 0, 2);
        let inner = inner
            .iter()
            .map(|values| collection(&inner_type, ints(values)))
            .collect();
        let result = run(
            &package,
            &[("c", copy_type(&outer_type))],
            &flatten,
            vec![collection(&outer_type, inner)],
            route::bounds(),
        );
        assert_elements(&result, &expected);
    }

    let bounded = of(
        CollectionKind::Set,
        integers(CollectionKind::Set, 1, 2),
        1,
        3,
    );
    let checked = check(&package, &[("c", bounded)], &flatten).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &integers(CollectionKind::Set, 1, 6)
    );

    for (outer, inner) in [
        (CollectionKind::Sequence, CollectionKind::Set),
        (CollectionKind::OrderedSet, CollectionKind::Bag),
    ] {
        let refused = of(outer, integers(inner, 0, 2), 0, 2);
        assert_eq!(
            ill_typed(&package, &[("c", refused)], &flatten),
            IllTypedCause::TypeMismatch
        );
    }
    let admitted = of(
        CollectionKind::Set,
        integers(CollectionKind::Sequence, 0, 2),
        0,
        2,
    );
    let checked = check(&package, &[("c", admitted)], &flatten).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &integers(CollectionKind::Set, 0, 4)
    );
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-2", "TC-1907", "FR-701-AC-3")]
#[test]
fn q04_empty_fold_uses_identity_and_empty_reduce_is_undefined_or_refused() {
    let package = plain();
    let step = binary(BinaryOperator::Add, name("acc"), name("x"));
    let fold = accumulate(
        Accumulation::Fold,
        "Total",
        "e",
        step.clone(),
        Some(literal(0)),
    );
    let reduce = accumulate(Accumulation::Reduce, "Total", "e", step.clone(), None);
    for kind in [
        CollectionKind::Sequence,
        CollectionKind::Set,
        CollectionKind::Bag,
        CollectionKind::OrderedSet,
    ] {
        let source = integers(kind, 0, 2);
        let empty = || vec![collection(&source, Vec::new())];
        let folded = run(
            &package,
            &[("e", copy_type(&source))],
            &fold,
            empty(),
            route::bounds(),
        );
        assert!(same_value(&completed(&folded), &int(0)));

        let checked = check(&package, &[("e", copy_type(&source))], &reduce).unwrap();
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = package
            .evaluate(&checked, empty(), &ObjectEnvironment::default(), &mut ctx)
            .unwrap();
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::EmptyReduction
            ))))
        ));
        // FR-090-OQ-3 (ruled option A): `Evaluation.location` carries the
        // locus alongside `FamilyOutcome`.
        assert!(evaluation.location.is_some());
    }

    let linked = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.aliases = aliases();
        declarations.functions = vec![FunctionDeclaration::new(
            "r".to_owned(),
            vec![(
                "e".to_owned(),
                crate::support::type_form::type_form(&integers(CollectionKind::Set, 0, 2)),
            )],
            crate::support::type_form::type_form(&ValueType::Integer),
            None,
            reduce,
        )];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap_err();
    assert_eq!(linked.len(), 1);
    let refusal = &linked[0];
    assert_eq!(refusal.cause.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause.cause(), Some("unproved-range"));
    assert_cause_eq!(
        *refusal.cause,
        CheckCause::Unproved(Obligation::NonemptyReduction {
            size: Box::new(ProvedInterval {
                lower: Some(boxed(0_i64)),
                upper: Some(boxed(2_i64)),
            }),
        })
    );
    assert!(refusal.location.depth() == 0);

    let source = [("e", integers(CollectionKind::Sequence, 0, 2))];
    let without_identity = accumulate(Accumulation::Fold, "Total", "e", step.clone(), None);
    let with_identity = accumulate(Accumulation::Reduce, "Total", "e", step, Some(literal(0)));
    assert_eq!(
        ill_typed(&package, &source, &without_identity),
        IllTypedCause::TypeMismatch
    );
    assert_eq!(
        ill_typed(&package, &source, &with_identity),
        IllTypedCause::TypeMismatch
    );
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-5")]
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-9")]
#[test]
fn q05_set_and_bag_steps_must_be_in_the_syntactic_catalog() {
    let add = FunctionDeclaration::new(
        "add".to_owned(),
        vec![
            (
                "a".to_owned(),
                crate::support::type_form::type_form(&ValueType::Integer),
            ),
            (
                "b".to_owned(),
                crate::support::type_form::type_form(&ValueType::Integer),
            ),
        ],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        binary(BinaryOperator::Add, name("a"), name("b")),
    );
    let package = package(TypeEnvironment::default(), vec![add]);
    let set = integers(CollectionKind::Set, 0, 3);
    let parameters = [("s", copy_type(&set))];
    let fold = |step: Expression, identity: Expression| {
        accumulate(Accumulation::Fold, "Total", "s", step, Some(identity))
    };
    let sum = fold(
        binary(BinaryOperator::Add, name("acc"), name("x")),
        literal(0),
    );
    let result = run(
        &package,
        &parameters,
        &sum,
        vec![collection(&set, ints(&[1, 2, 3]))],
        route::bounds(),
    );
    assert!(same_value(&completed(&result), &int(6)));
    check(
        &package,
        &parameters,
        &fold(
            binary(BinaryOperator::Multiply, name("x"), name("acc")),
            literal(0),
        ),
    )
    .unwrap();

    let ineligible = [
        binary(BinaryOperator::Subtract, name("acc"), name("x")),
        binary(BinaryOperator::Add, name("acc"), name("acc")),
        Expression::call("add".to_owned(), vec![name("acc"), name("x")]),
    ];
    for step in ineligible {
        assert_eq!(
            ill_typed(&package, &parameters, &fold(step, literal(0))),
            IllTypedCause::OperatorIneligible
        );
    }
    assert_eq!(
        ill_typed(
            &package,
            &parameters,
            &fold(
                binary(BinaryOperator::Equal, name("x"), literal(1)),
                literal(0)
            )
        ),
        IllTypedCause::TypeMismatch
    );
    assert_eq!(
        ill_typed(
            &package,
            &parameters,
            &fold(
                binary(BinaryOperator::Add, name("acc"), name("x")),
                Expression::boolean(true)
            )
        ),
        IllTypedCause::TypeMismatch
    );

    let bounded_step = binary(BinaryOperator::Add, name("acc"), name("x"));
    for element in [int_type(0, 30), int_type(0, 10)] {
        let parameters = [("s", of(CollectionKind::Set, element, 0, 3))];
        let small = accumulate(
            Accumulation::Fold,
            "Small",
            "s",
            bounded_step.clone(),
            Some(literal(0)),
        );
        assert_eq!(
            ill_typed(&package, &parameters, &small),
            IllTypedCause::OperatorIneligible
        );
    }

    let flags = [("s", of(CollectionKind::Set, ValueType::Boolean, 0, 2))];
    let all = accumulate(
        Accumulation::Fold,
        "Flag",
        "s",
        binary(BinaryOperator::And, name("acc"), name("x")),
        Some(Expression::boolean(true)),
    );
    check(&package, &flags, &all).unwrap();
    let sequence = [("s", integers(CollectionKind::Sequence, 0, 3))];
    let difference = accumulate(
        Accumulation::Fold,
        "Total",
        "s",
        binary(BinaryOperator::Subtract, name("acc"), name("x")),
        Some(literal(0)),
    );
    check(&package, &sequence, &difference).unwrap();
}

#[trace("FSpec-FR-335-AC-6")]
#[test]
fn fold_over_a_set_of_non_integer_elements_follows_the_ruling() {
    let package = plain();
    let set_type = of(CollectionKind::Set, ValueType::Boolean, 0, 3);
    let parameters = [("s", copy_type(&set_type))];
    let fold = accumulate(
        Accumulation::Fold,
        "Flag",
        "s",
        binary(BinaryOperator::And, name("acc"), name("x")),
        Some(Expression::boolean(true)),
    );

    check(&package, &parameters, &fold).expect("FR-701 admits Boolean Set folds");

    // The input iterator order is immaterial for Set and the admitted `and`
    // step is commutative, so both representations produce the same value.
    for values in [[true, false, true], [false, true, true]] {
        let result = run(
            &package,
            &parameters,
            &fold,
            vec![collection(
                &set_type,
                values.into_iter().map(Value::Boolean).collect(),
            )],
            route::bounds(),
        );
        assert!(matches!(&completed(&result), Value::Boolean(false)));
    }
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-3")]
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-7")]
#[test]
fn q06_conversions_record_static_loss_and_check_the_target_bound() {
    use CollectionProperty::{Multiplicity, Order, Uniqueness};
    let package = plain();
    let cases = [
        (
            integers(CollectionKind::Sequence, 0, 3),
            integers(CollectionKind::Set, 0, 3),
            vec![1, 2, 3],
            vec![1, 2, 3],
            vec![Order, Multiplicity],
        ),
        (
            integers(CollectionKind::Bag, 0, 3),
            integers(CollectionKind::Sequence, 0, 3),
            vec![2, 1, 1],
            vec![1, 1, 2],
            vec![],
        ),
        (
            integers(CollectionKind::OrderedSet, 0, 2),
            integers(CollectionKind::Bag, 0, 2),
            vec![2, 1],
            vec![1, 2],
            vec![Order, Uniqueness],
        ),
        (
            integers(CollectionKind::Sequence, 0, 2),
            integers(CollectionKind::Set, 0, 1),
            vec![1, 1],
            vec![1],
            vec![Order, Multiplicity],
        ),
    ];
    for (source, target, values, expected, discarded) in cases {
        let expression = convert(target, "a");
        let parameters = [("a", copy_type(&source))];
        let checked = check(&package, &parameters, &expression).unwrap();
        let losses: Vec<CollectionLoss> = checked.term().body().root().losses();
        assert_eq!(losses.len(), 1);
        assert_eq!(losses[0].discarded, discarded);
        let result = run(
            &package,
            &parameters,
            &expression,
            vec![collection(&source, ints(&values))],
            route::bounds(),
        );
        assert_elements(&result, &expected);
    }

    let source = integers(CollectionKind::Sequence, 0, 2);
    let target = collection_type(CollectionKind::Set, ValueType::Integer, 0, 1);
    let result = run(
        &package,
        &[("e", copy_type(&source))],
        &convert(collection_value(copy_collection_type(&target)), "e"),
        vec![collection(&source, ints(&[1, 2]))],
        route::bounds(),
    );
    assert!(matches!(
        result.outcome,
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound {
                violation: BoundViolation::AboveMaximum,
                count: 2,
                ..
            }
        )))
    ));

    assert_eq!(
        ill_typed(
            &package,
            &[("x", integers(CollectionKind::Set, 0, 2))],
            &convert(of(CollectionKind::Set, int_type(0, 5), 0, 2), "x")
        ),
        IllTypedCause::TypeMismatch
    );
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[test]
fn q07_map_charges_visits_then_membership_formation() {
    let package = plain();
    let set = integers(CollectionKind::Set, 0, 3);
    let body = query(BinderQuery::Map, "s", literal(0));
    let arguments = || vec![collection(&set, ints(&[1, 2, 3]))];
    let parameters = [("s", copy_type(&set))];
    let result = run(&package, &parameters, &body, arguments(), route::bounds());
    assert_elements(&result, &[0]);

    let limited = run(&package, &parameters, &body, arguments(), cancelled());
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-5")]
#[test]
fn q08_exists_stops_at_the_first_witness_and_filter_exposes_no_partial_result() {
    let package = plain();
    let sequence = integers(CollectionKind::Sequence, 0, 3);
    let parameters = [("q", copy_type(&sequence))];
    let arguments = || vec![collection(&sequence, ints(&[1, 2, 3]))];
    let exists = query(
        BinderQuery::Exists,
        "q",
        binary(BinaryOperator::Equal, name("x"), literal(2)),
    );
    let result = run(&package, &parameters, &exists, arguments(), route::bounds());
    assert!(matches!(&completed(&result), Value::Boolean(true)));

    let filter = query(
        BinderQuery::Filter,
        "q",
        binary(BinaryOperator::Equal, name("x"), literal(1)),
    );
    let limited = run(&package, &parameters, &filter, arguments(), cancelled());
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[test]
fn q09_sequence_to_set_conversion_coalesces_with_membership_charges() {
    let package = plain();
    let sequence = integers(CollectionKind::Sequence, 0, 3);
    let expression = convert(integers(CollectionKind::Set, 0, 3), "q");
    let parameters = [("q", copy_type(&sequence))];
    let checked = check(&package, &parameters, &expression).unwrap();
    assert_eq!(
        checked.term().body().root().losses()[0].discarded,
        vec![CollectionProperty::Order, CollectionProperty::Multiplicity]
    );
    let result = run(
        &package,
        &parameters,
        &expression,
        vec![collection(&sequence, ints(&[1, 2, 1]))],
        route::bounds(),
    );
    assert_elements(&result, &[1, 2]);
}

fn holder_environment() -> TypeEnvironment {
    kernel::type_environment(
        [CompositeDeclaration::new(
            key("Holder"),
            "Holder",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "r",
                ValueType::Reference(object_type("M::Obj")),
                Presence::Required,
            )]),
        )],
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

fn object(identity: &str) -> ObjectReference {
    kernel::object_reference(
        universe_id("u1"),
        object_type("M::Obj"),
        kernel::object_id(identity).unwrap(),
    )
}

fn holder(types: &TypeEnvironment, identity: &str) -> Value {
    types
        .record(
            key("Holder"),
            vec![("r", FieldValue::Present(Value::Reference(object(identity))))],
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[test]
fn q10_contains_stops_at_the_first_equal_member_and_size_only_retains() {
    let types = holder_environment();
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [(object("h1"), Vec::new()), (object("h2"), Vec::new())],
            &[],
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap(),
    );
    let package = package(copy_types(&types), Vec::new());
    let holder_type = ValueType::Composite(key("Holder"));
    let set = of(CollectionKind::Set, copy_type(&holder_type), 0, 2);
    let (h1, h2) = (holder(&types, "h1"), holder(&types, "h2"));
    let parameters = [
        ("hs", copy_type(&set)),
        ("h1", copy_type(&holder_type)),
        ("h2", holder_type),
    ];
    let arguments = || {
        vec![
            collection(&set, vec![copy(&h2), copy(&h1)]),
            copy(&h1),
            copy(&h2),
        ]
    };
    let contains = |item: &str| Expression::contains(name("hs"), name(item));
    let second = run_in(
        &package,
        &parameters,
        &contains("h2"),
        arguments(),
        route::bounds(),
        &objects,
    );
    assert!(matches!(completed(&second), Value::Boolean(true)));

    let first = run_in(
        &package,
        &parameters,
        &contains("h1"),
        arguments(),
        route::bounds(),
        &objects,
    );
    assert!(matches!(completed(&first), Value::Boolean(true)));

    let limited = run_in(
        &package,
        &parameters,
        &contains("h2"),
        arguments(),
        cancelled(),
        &objects,
    );
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());

    let size = run_in(
        &package,
        &parameters,
        &Expression::size(name("hs"), None),
        arguments(),
        route::bounds(),
        &objects,
    );
    assert!(same_value(&completed(&size), &int(2)));
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[test]
fn q11_fold_charges_visit_step_and_one_accumulator_retain() {
    let package = plain();
    let sequence = integers(CollectionKind::Sequence, 0, 2);
    let parameters = [("q", copy_type(&sequence))];
    let fold = accumulate(
        Accumulation::Fold,
        "Total",
        "q",
        binary(BinaryOperator::Add, name("acc"), name("x")),
        Some(literal(0)),
    );
    let arguments = || vec![collection(&sequence, ints(&[1, 2]))];
    let result = run(&package, &parameters, &fold, arguments(), route::bounds());
    assert!(same_value(&completed(&result), &int(3)));

    let limited = run(&package, &parameters, &fold, arguments(), cancelled());
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

fn sum(result_type: &str, source: &str, summand: Expression) -> Expression {
    Expression::sum(
        fsl_forms::DeclaredName {
            name: result_type.to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
        },
        "x".to_owned(),
        name(source),
        summand,
    )
}

fn check_linked(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
) -> Result<ExpressionRecord, SemanticCheckRefusal> {
    let parameters = parameters
        .iter()
        .map(|(name, value_type)| ((*name).to_owned(), copy_type(value_type)))
        .collect();
    package.checker_record().check_expression(
        parameters,
        expression,
        None,
        CheckMode::Linked,
        CheckingLimits::default(),
    )
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[test]
fn q12_sum_charges_visits_additions_and_one_scalar_retain() {
    let package = plain();
    let sequence = of(CollectionKind::Sequence, int_type(0, 2), 0, 3);
    let parameters = [("q", copy_type(&sequence))];
    let total = sum("Total", "q", name("x"));
    let result = run(
        &package,
        &parameters,
        &total,
        vec![collection(&sequence, ints(&[1, 2]))],
        route::bounds(),
    );
    assert!(same_value(&completed(&result), &int(3)));
    // Two visits, one integer addition, then the scalar retain.

    let empty = run(
        &package,
        &parameters,
        &total,
        vec![collection(&sequence, Vec::new())],
        route::bounds(),
    );
    assert!(same_value(&completed(&empty), &int(0)));

    let limited = run(
        &package,
        &parameters,
        &total,
        vec![collection(&sequence, ints(&[1, 2]))],
        cancelled(),
    );
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

#[trace("FSpec-TC-190", "FSpec-FR-145-AC-6")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-6")]
#[test]
fn q13_sum_proves_every_prefix_inside_its_domain_for_every_order() {
    let package = plain();
    for kind in [CollectionKind::Sequence, CollectionKind::Bag] {
        let natural = [("q", of(kind, int_type(0, 2), 0, 3))];
        check_linked(&package, &natural, &sum("Small", "q", name("x"))).unwrap();
        check_linked(&package, &natural, &sum("Tiny", "q", name("x"))).unwrap_err();

        // A negative summand makes a prefix of `-3` reachable in some order.
        let signed = [("q", of(kind, int_type(-1, 2), 0, 3))];
        assert_cause_eq!(
            check_linked(&package, &signed, &sum("Small", "q", name("x")))
                .unwrap_err()
                .cause
                .as_ref(),
            &CheckCause::Unproved(Obligation::Range {
                required: Box::new(ProvedInterval {
                    lower: Some(boxed(0_i64)),
                    upper: Some(boxed(30_i64)),
                }),
                proved: Box::new(ProvedInterval {
                    lower: Some(boxed(-3_i64)),
                    upper: Some(boxed(6_i64)),
                }),
                operand: OperandText::default(),
            })
        );
    }

    let sequence = of(CollectionKind::Sequence, int_type(0, 2), 0, 3);
    let over = run(
        &package,
        &[("q", copy_type(&sequence))],
        &sum("Tiny", "q", name("x")),
        vec![collection(&sequence, ints(&[2, 2, 2]))],
        route::bounds(),
    );
    // FR-096: a running total outside `N` is undefined, never refused.
    assert_eq!(
        format!("{:?}", over.outcome),
        format!("{:?}", undefined(Undefined::SumOutOfDomain))
    );
    assert_eq!(
        ill_typed(&package, &[("q", sequence)], &sum("Flag", "q", name("x"))),
        IllTypedCause::TypeMismatch
    );
}

/// A collection literal under a cancelled handle stops with the cause and
/// exposes no collection, not a refusal.
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-5")]
#[test]
fn q14_collection_literal_formation_stops_on_a_cancelled_handle() {
    let package = plain();
    let literal = Expression::collection(CollectionKind::Set, vec![name("a"), name("b")]);
    let parameters = [("a", ValueType::Integer), ("b", ValueType::Integer)];
    let expected = integers(CollectionKind::Set, 0, 2);
    let checked = check_as(&package, &parameters, &literal, Some(&expected)).unwrap();
    let evaluate = |bounds| {
        evaluate_checked(
            &package,
            &checked,
            vec![int(2), int(1)],
            bounds,
            &ObjectEnvironment::default(),
        )
    };
    let result = evaluate(route::bounds());
    assert_elements(&result, &[1, 2]);

    let limited = evaluate(cancelled());
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

/// A sequence-to-set conversion under a cancelled handle stops with the
/// cause and exposes no collection.
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-5")]
#[test]
fn q15_sequence_to_set_conversion_stops_on_a_cancelled_handle() {
    let package = plain();
    let sequence = integers(CollectionKind::Sequence, 0, 3);
    let expression = convert(integers(CollectionKind::Set, 0, 3), "q");
    let parameters = [("q", copy_type(&sequence))];
    let limited = run(
        &package,
        &parameters,
        &expression,
        vec![collection(&sequence, ints(&[1, 2, 1]))],
        cancelled(),
    );
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

/// `flatten` under a cancelled handle stops with the cause and exposes no
/// collection.
#[trace("FSpec-TC-190", "FSpec-FR-145-AC-8")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-5")]
#[test]
fn q16_flatten_stops_on_a_cancelled_handle() {
    let package = plain();
    let inner_type = integers(CollectionKind::Sequence, 0, 2);
    let outer_type = of(CollectionKind::Sequence, copy_type(&inner_type), 0, 2);
    let flatten = Expression::flatten(name("c"));
    let parameters = [("c", copy_type(&outer_type))];
    let arguments = || {
        let inner = vec![
            collection(&inner_type, ints(&[1, 2])),
            collection(&inner_type, ints(&[2])),
        ];
        vec![collection(&outer_type, inner)]
    };
    let result = run(
        &package,
        &parameters,
        &flatten,
        arguments(),
        route::bounds(),
    );
    assert_elements(&result, &[1, 2, 2]);

    let limited = run(&package, &parameters, &flatten, arguments(), cancelled());
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

/// The unbounded `K<element>` (ADR-014 N-3).
fn unbounded(kind: CollectionKind, element: ValueType) -> ValueType {
    collection_value(CollectionType::new(kind, element, None))
}

#[trace("FSpec-FR-335-AC-6", "FSpec-FR-346")]
#[test]
fn forall_over_a_concrete_unbounded_set_visits_it() {
    let package = plain();
    let source_type = unbounded(CollectionKind::Set, int_type(0, 9_999));
    let forall = query(
        BinderQuery::Forall,
        "values",
        binary(BinaryOperator::Less, name("x"), literal(500)),
    );
    let counterexample = run(
        &package,
        &[("values", copy_type(&source_type))],
        &forall,
        vec![collection(&source_type, (0..1_000).map(int).collect())],
        route::bounds(),
    );
    assert!(!boolean_of(completed(&counterexample)));

    let all_true = run(
        &package,
        &[("values", copy_type(&source_type))],
        &forall,
        vec![collection(&source_type, (0..100).map(int).collect())],
        route::bounds(),
    );
    assert!(boolean_of(completed(&all_true)));

    let exists = query(
        BinderQuery::Exists,
        "values",
        binary(BinaryOperator::Equal, name("x"), literal(7)),
    );
    let witness = run(
        &package,
        &[("values", copy_type(&source_type))],
        &exists,
        vec![collection(&source_type, (0..100).map(int).collect())],
        route::bounds(),
    );
    assert!(boolean_of(completed(&witness)));

    let limited = run(
        &package,
        &[("values", copy_type(&source_type))],
        &forall,
        vec![collection(&source_type, (0..100).map(int).collect())],
        cancelled(),
    );
    assert_eq!(format!("{:?}", limited.outcome), cancelled_stop());
}

#[trace("FSpec-FR-335-AC-6")]
#[test]
fn forall_over_a_bounded_collection_still_enumerates() {
    let package = plain();
    let source_type = of(CollectionKind::Sequence, ValueType::Boolean, 0, 8);
    let expression = query(BinderQuery::Forall, "values", name("x"));
    let result = run(
        &package,
        &[("values", copy_type(&source_type))],
        &expression,
        vec![collection(
            &source_type,
            (0..5).map(|_| Value::Boolean(true)).collect(),
        )],
        route::bounds(),
    );
    assert!(matches!(&completed(&result), Value::Boolean(true)));
}

#[trace("FSpec-FR-145-AC-10")]
#[test]
fn drop_first_of_a_non_collection_refuses() {
    let package = plain();
    assert_eq!(
        ill_typed(&package, &[], &Expression::drop_first(literal(1)),),
        IllTypedCause::TypeMismatch
    );
}

#[trace("FSpec-FR-145-AC-11")]
#[test]
fn remove_one_with_a_mismatched_element_type_refuses() {
    let package = plain();
    let source = integers(CollectionKind::Sequence, 1, 3);
    assert_eq!(
        ill_typed(
            &package,
            &[("values", source)],
            &Expression::remove_one(name("values"), Expression::boolean(true)),
        ),
        IllTypedCause::TypeMismatch
    );
}

#[trace("FSpec-FR-145-AC-10")]
#[test]
fn drop_first_result_bound_is_size_minus_one_only_under_a_nonempty_guard() {
    let package = plain();
    let may_be_empty = of(CollectionKind::Sequence, ValueType::Integer, 0, 4);
    let definitely_nonempty = of(CollectionKind::Sequence, ValueType::Integer, 2, 4);
    let empty_ok = check(
        &package,
        &[("values", may_be_empty)],
        &Expression::drop_first(name("values")),
    )
    .unwrap();
    let guarded = check(
        &package,
        &[("values", definitely_nonempty)],
        &Expression::drop_first(name("values")),
    )
    .unwrap();
    assert_eq!(
        empty_ok.term().body().root().value_type(),
        &integers(CollectionKind::Sequence, 0, 3)
    );
    assert_eq!(
        guarded.term().body().root().value_type(),
        &integers(CollectionKind::Sequence, 1, 3)
    );
}

#[trace("FSpec-FR-145-AC-11")]
#[test]
fn remove_one_result_bound_needs_contains() {
    let package = plain();
    let source = of(CollectionKind::Set, ValueType::Integer, 2, 4);
    let removed = check(
        &package,
        &[("values", copy_type(&source))],
        &Expression::remove_one(name("values"), literal(5)),
    )
    .unwrap();
    assert_eq!(
        removed.term().body().root().value_type(),
        &of(CollectionKind::Set, ValueType::Integer, 1, 4),
        "without a proved member, removeOne may leave the source unchanged"
    );
}

/// TC-441 (ADR-014 §2, N-3): `map` and `flatMap` over an unbounded source
/// give an unbounded result, and evaluate over a concrete value of it.
#[trace("TC-441", "FR-097-AC-7")]
#[test]
fn tc_441_map_and_flat_map_over_an_unbounded_source_are_unbounded() {
    let package = plain();
    let source_type = unbounded(CollectionKind::Sequence, int_type(0, 9));
    let parameters = [("c", copy_type(&source_type))];
    let mapped = query(BinderQuery::Map, "c", literal(0));
    let checked = check(&package, &parameters, &mapped).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &unbounded(CollectionKind::Sequence, ValueType::Integer)
    );
    let result = run(
        &package,
        &parameters,
        &mapped,
        vec![collection(&source_type, ints(&[1, 2, 3, 4, 5]))],
        route::bounds(),
    );
    assert_elements(&result, &[0, 0, 0, 0, 0]);

    // `flatMap` over an unbounded source of bounded inner sequences.
    let outer = unbounded(
        CollectionKind::Sequence,
        integers(CollectionKind::Sequence, 0, 2),
    );
    let flat_mapped = query(BinderQuery::FlatMap, "c", name("x"));
    let checked = check(&package, &[("c", outer)], &flat_mapped).unwrap();
    assert_eq!(
        checked.term().body().root().value_type(),
        &unbounded(CollectionKind::Sequence, ValueType::Integer)
    );
}

/// TC-441: `filter` over an unbounded source gives an unbounded result.
#[trace("TC-441", "FR-097-AC-7")]
#[test]
fn tc_441_filter_over_an_unbounded_source_is_unbounded() {
    let package = plain();
    let source_type = unbounded(CollectionKind::Bag, ValueType::Integer);
    let parameters = [("b", copy_type(&source_type))];
    let kept = query(
        BinderQuery::Filter,
        "b",
        binary(BinaryOperator::Equal, name("x"), literal(1)),
    );
    let checked = check(&package, &parameters, &kept).unwrap();
    assert_eq!(checked.term().body().root().value_type(), &source_type);
    let result = run(
        &package,
        &parameters,
        &kept,
        vec![collection(&source_type, ints(&[1, 2, 1, 3]))],
        route::bounds(),
    );
    assert_elements(&result, &[1, 1]);
}

/// TC-441: `flatten` is unbounded when the outer, the inner or both are,
/// and keeps its derived bound when both are bounded.
#[trace("TC-441", "FR-097-AC-7")]
#[test]
fn tc_441_flatten_is_unbounded_when_either_level_is() {
    let package = plain();
    let flatten = Expression::flatten(name("c"));
    let bounded_inner = integers(CollectionKind::Sequence, 0, 2);
    let unbounded_inner = unbounded(CollectionKind::Sequence, ValueType::Integer);
    let cases = [
        (
            unbounded(CollectionKind::Sequence, copy_type(&bounded_inner)),
            unbounded(CollectionKind::Sequence, ValueType::Integer),
        ),
        (
            of(CollectionKind::Sequence, copy_type(&unbounded_inner), 0, 2),
            unbounded(CollectionKind::Sequence, ValueType::Integer),
        ),
        (
            unbounded(CollectionKind::Sequence, unbounded_inner),
            unbounded(CollectionKind::Sequence, ValueType::Integer),
        ),
        (
            of(CollectionKind::Sequence, bounded_inner, 0, 2),
            integers(CollectionKind::Sequence, 0, 4),
        ),
    ];
    for (outer, expected) in cases {
        let checked = check(&package, &[("c", copy_type(&outer))], &flatten).unwrap();
        assert_eq!(
            checked.term().body().root().value_type(),
            &expected,
            "flatten of {outer:?}"
        );
    }
}

/// TC-441 (checked facts): an unbounded source's size is `[0, +inf)`, so a
/// `sum` into a bounded result is unproved, with no proved upper bound,
/// where the same source bounded at `[0, 3]` proves it.
#[trace("TC-441", "FR-097-AC-7")]
#[test]
fn tc_441_an_unbounded_source_has_no_proved_size_maximum() {
    let package = plain();
    let bounded = [("q", of(CollectionKind::Sequence, int_type(0, 2), 0, 3))];
    check_linked(&package, &bounded, &sum("Small", "q", name("x"))).unwrap();
    let open = [("q", unbounded(CollectionKind::Sequence, int_type(0, 2)))];
    assert_cause_eq!(
        check_linked(&package, &open, &sum("Small", "q", name("x")))
            .unwrap_err()
            .cause
            .as_ref(),
        &CheckCause::Unproved(Obligation::Range {
            required: Box::new(ProvedInterval {
                lower: Some(boxed(0_i64)),
                upper: Some(boxed(30_i64)),
            }),
            proved: Box::new(ProvedInterval {
                lower: Some(boxed(0_i64)),
                upper: None,
            }),
            operand: OperandText::default(),
        })
    );
}

/// One kernel-mode `sum<Three>(x in q: x)` evaluation: its outcome, its
/// location, the summand's and the `sum` node's own locations, and every
/// admitted charge point.
struct SumRun {
    outcome: FamilyOutcome<Value>,
    location: Option<Location>,
    sum: Location,
    summand: Location,
}

fn run_three_sum(source: ValueType, values: &[i64]) -> SumRun {
    let package = plain();
    let parameters = [("q", copy_type(&source))];
    let checked = check(&package, &parameters, &sum("Three", "q", name("x"))).unwrap();
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![collection(&source, ints(values))],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap();
    SumRun {
        outcome: evaluation.outcome,
        location: evaluation.location,
        sum: checked.term().body().root().location().clone(),
        summand: checked.term().body().root().children()[1]
            .location()
            .clone(),
    }
}

/// TC-500 step 1 (FR-096-AC-14): `sum<Three>` over `2, 2` leaves `Int[0, 3]`
/// at its one addition: undefined at the `sum` node, not refused.
#[trace("TC-500", "FR-096-AC-14")]
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-6")]
#[test]
fn tc_500_a_running_total_outside_the_domain_is_undefined_at_the_sum_node() {
    let run = run_three_sum(of(CollectionKind::Sequence, int_type(0, 3), 0, 2), &[2, 2]);
    assert!(
        matches!(
            run.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain
            ))))
        ),
        "{:?}",
        run.outcome
    );
    assert_eq!(run.location.as_ref(), Some(&run.sum));
    assert_ne!(run.sum, run.summand);
}

/// TC-500 step 2 (FR-096-AC-14): the same `sum` over `1, 2` completes with
/// `3`.
#[trace("TC-500", "FR-096-AC-14")]
#[test]
fn tc_500_a_running_total_inside_the_domain_completes() {
    let run = run_three_sum(of(CollectionKind::Sequence, int_type(0, 3), 0, 2), &[1, 2]);
    match run.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
            assert!(same_value(&value, &int(3)), "{value:?}");
        }
        other => panic!("a completed 3, not {other:?}"),
    }
}

/// TC-500 step 3 (FR-096-AC-14): a seed outside `Int[0, 3]` (`5`, from a
/// `Sequence<Int[0, 9]>`) is undefined at the summand node, before any
/// addition, even though the next summand would bring the total back.
#[trace("TC-500", "FR-096-AC-14")]
#[test]
fn tc_500_a_seed_outside_the_domain_is_undefined_at_the_summand_node() {
    let run = run_three_sum(of(CollectionKind::Sequence, int_type(0, 9), 0, 2), &[5, 0]);
    assert!(
        matches!(
            run.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain
            ))))
        ),
        "{:?}",
        run.outcome
    );
    assert_eq!(run.location.as_ref(), Some(&run.summand));
}

fn count(result_type: &str, source: &str, predicate: Expression) -> Expression {
    Expression::count(
        fsl_forms::DeclaredName {
            name: result_type.to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
        },
        "x".to_owned(),
        name(source),
        predicate,
    )
}

/// The `Int[..]` domain a real kernel evaluation's `IntegerOutOfDomain`
/// refusal names, or a failed test.
fn refused_domain(outcome: &Outcome<Value>) -> IntegerInterval {
    match outcome {
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(Refusal::IntegerOutOfDomain {
            target,
        }))) => kernel::built(target.checked_copy(&kernel::bounds(), &kernel::storage())),
        other => panic!("an IntegerOutOfDomain refusal, not {other:?}"),
    }
}

/// TC-428 (FR-096-AC-8): a `Coerce` into `Int[0, 3]` refuses with that
/// declared domain, and `count<Three>` past `3` refuses with its own.
#[trace("TC-2195", "FR-766-AC-4")]
#[trace("TC-428", "FR-096-AC-8")]
#[test]
fn coerce_and_count_refusals_carry_the_declared_domain() {
    let package = plain();
    let three = kernel::built(kernel::interval(Integer::from(0_i64), Integer::from(3_i64)));

    let parameters = [("a", ValueType::Integer)];
    let checked = check_as(&package, &parameters, &name("a"), Some(&int_type(0, 3))).unwrap();
    let coerced = evaluate_checked(
        &package,
        &checked,
        vec![int(7)],
        route::bounds(),
        &ObjectEnvironment::default(),
    );
    assert_eq!(refused_domain(&coerced.outcome), three);

    // AC-8: the record built from that S6a `Evaluation` renders the domain.
    let evaluation = package
        .evaluate(
            &checked,
            vec![int(7)],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .unwrap();
    let record = fsl_eval::value::refusal_record(
        &evaluation,
        |location| package.checker_record().region(location),
        &fsl_foundation::diagnostic::Spelling::new(&kernel::bounds(), &kernel::storage()),
    )
    .expect("the record spells")
    .expect("integer_out_of_domain has a record");
    assert_eq!(
        (record.code().code(), record.code().cause()),
        ("integer_out_of_domain", "outside-domain")
    );
    assert_eq!(
        record.fields().get("expected").map(String::as_str),
        Some("Int[0, 3]")
    );

    let source = of(CollectionKind::Sequence, ValueType::Boolean, 0, 5);
    let counted = run(
        &package,
        &[("q", copy_type(&source))],
        &count("Three", "q", name("x")),
        vec![collection(
            &source,
            (0..5).map(|_| Value::Boolean(true)).collect(),
        )],
        route::bounds(),
    );
    assert_eq!(refused_domain(&counted.outcome), three);
}

/// TC-500 / FR-100-AC-10: `sum<Int[1, 3]>` over an empty sequence checks
/// under `CheckMode::Kernel` and the seed `0` is outside `N`: undefined at
/// the `sum` node, with no addition and no retain charged.
#[trace("TC-500", "FR-096-AC-14")]
#[test]
fn tc_500_an_empty_sum_whose_domain_excludes_zero_is_undefined_at_the_sum_node() {
    let package = plain();
    let source = of(CollectionKind::Sequence, int_type(1, 3), 0, 2);
    let parameters = [("q", copy_type(&source))];
    let checked = check(&package, &parameters, &sum("Positive", "q", name("x"))).unwrap();
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![collection(&source, ints(&[]))],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap();
    assert!(matches!(
        evaluation.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            Undefined::SumOutOfDomain
        ))))
    ));
    assert_eq!(
        evaluation.location.as_ref(),
        Some(checked.term().body().root().location())
    );
}

/// FSpec FR-041's example domain: `Amount` 1..20, `N = 5`, `Total` 0..100 and
/// `Count` 0..5, over the amounts `[2, 2, 3]`.
fn amounts() -> ValueType {
    of(CollectionKind::Sequence, int_type(1, 20), 0, 5)
}

fn run_amounts(expression: &Expression, values: &[i64]) -> Run {
    let source = amounts();
    run(
        &plain(),
        &[("q", copy_type(&source))],
        expression,
        vec![collection(&source, ints(values))],
        route::bounds(),
    )
}

fn is_two() -> Expression {
    binary(BinaryOperator::Equal, name("x"), literal(2))
}

#[trace("FSpec-TC-041", "FSpec-FR-041-AC-1")]
#[test]
fn fr041_the_amounts_example_keeps_duplicate_occurrences_and_its_exact_aggregates() {
    let map = run_amounts(&query(BinderQuery::Map, "q", name("x")), &[2, 2, 3]);
    assert_elements(&map, &[2, 2, 3]);
    let filter = run_amounts(
        &query(
            BinderQuery::Filter,
            "q",
            binary(BinaryOperator::GreaterOrEqual, name("x"), literal(2)),
        ),
        &[2, 2, 3],
    );
    assert_elements(&filter, &[2, 2, 3]);
    let counted = run_amounts(&count("Tiny", "q", is_two()), &[2, 2, 3]);
    assert_eq!(integer_of(completed(&counted)), Integer::from(2_i64));
    let summed = run_amounts(&sum("Hundred", "q", name("x")), &[2, 2, 3]);
    assert_eq!(integer_of(completed(&summed)), Integer::from(7_i64));
    let size = run_amounts(&Expression::size(name("q"), None), &[2, 2, 3]);
    assert_eq!(integer_of(completed(&size)), Integer::from(3_i64));
}

#[trace("FSpec-TC-041", "FSpec-FR-041-AC-2")]
#[test]
fn fr041_an_empty_domain_yields_the_declared_query_identities() {
    let empty = |expression: &Expression| copy(completed(&run_amounts(expression, &[])));
    let always = binary(BinaryOperator::Equal, literal(1), literal(1));
    assert!(boolean_of(&empty(&query(
        BinderQuery::Forall,
        "q",
        always.clone()
    ))));
    assert!(!boolean_of(&empty(&query(
        BinderQuery::Exists,
        "q",
        always
    ))));
    assert!(!boolean_of(&empty(&Expression::contains(
        name("q"),
        literal(2)
    ))));
    assert_elements(
        &run_amounts(&query(BinderQuery::Map, "q", name("x")), &[]),
        &[],
    );
    assert_elements(
        &run_amounts(&query(BinderQuery::Filter, "q", is_two()), &[]),
        &[],
    );
    for zero in [
        count("Tiny", "q", is_two()),
        sum("Hundred", "q", name("x")),
        Expression::size(name("q"), None),
    ] {
        assert_eq!(integer_of(&empty(&zero)), Integer::from(0_i64));
    }
}

#[trace("FSpec-TC-041", "FSpec-FR-041-AC-3")]
#[test]
fn fr041_a_wrong_domain_refuses_and_six_items_are_not_admitted_to_the_total() {
    let package = plain();
    // N = 5 over Amount 1..20 proves a total in 0..100; N = 6 does not, even
    // though the values observed in a run are small.
    let five = [("q", amounts())];
    check_linked(&package, &five, &sum("Hundred", "q", name("x"))).unwrap();
    let six = [("q", of(CollectionKind::Sequence, int_type(1, 20), 0, 6))];
    assert!(matches!(
        check_linked(&package, &six, &sum("Hundred", "q", name("x")))
            .unwrap_err()
            .cause
            .as_ref(),
        &CheckCause::Unproved(Obligation::Range { .. })
    ));
    // A non-integer total domain is ill typed.
    assert_eq!(
        ill_typed(&package, &five, &sum("Flag", "q", name("x"))),
        IllTypedCause::TypeMismatch
    );
    // A summand of a unit-carrying type does not fit a unitless total.
    let metres = [(
        "q",
        of(
            CollectionKind::Sequence,
            ValueType::Quantity(UnitId::Declared(key("metre"))),
            0,
            5,
        ),
    )];
    assert_eq!(
        ill_typed(&package, &metres, &sum("Hundred", "q", name("x"))),
        IllTypedCause::TypeMismatch
    );
    // Six supplied items do not form a collection of cardinality at most 5.
    let source = amounts();
    let ValueType::Collection(five_type) = &source else {
        panic!("a collection type")
    };
    let formed = filament_exact::form_collection(
        five_type,
        ints(&[1, 1, 1, 1, 1, 1]),
        &kernel::bounds(),
        &kernel::storage(),
    );
    let Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(Refusal::CardinalityOutOfBound {
        violation,
        kind,
        bound,
        count,
    }))) = formed
    else {
        panic!("six items refuse the cardinality bound, not {formed:?}");
    };
    assert_eq!(violation, BoundViolation::AboveMaximum);
    assert_eq!(kind, CollectionKind::Sequence);
    assert_eq!(Some(bound), five_type.bound());
    assert_eq!(count, 6);
}

#[trace("FSpec-TC-041", "FSpec-FR-041-AC-4")]
#[test]
fn fr041_decisive_forms_stop_and_the_rest_reach_every_occurrence() {
    // An occurrence a form reaches but should not read is poisoned: `q[100]`
    // is the undefined `no-element` outcome, so reading it stops the query.
    let poison = || {
        binary(
            BinaryOperator::Equal,
            Expression::index(name("q"), literal(100)),
            literal(1),
        )
    };
    let when = |condition: Expression, then: Expression, otherwise: Expression| {
        Expression::if_then_else(condition, then, otherwise)
    };
    let no_element = format!("{:?}", undefined(Undefined::NoElement));
    let outcome = |expression: &Expression, values: &[i64]| run_amounts(expression, values).outcome;
    let rendered =
        |expression: &Expression, values: &[i64]| format!("{:?}", outcome(expression, values));
    // `exists` stops at its first witness: the poisoned 3s after a leading 2
    // are never read, while a leading 3 is.
    let exists = query(
        BinderQuery::Exists,
        "q",
        when(is_two(), Expression::boolean(true), poison()),
    );
    assert!(matches!(
        outcome(&exists, &[2, 3, 3]),
        Outcome::Completed(Value::Boolean(true))
    ));
    assert_eq!(rendered(&exists, &[3, 3, 2]), no_element);
    // `forall` stops at its first false occurrence.
    let forall = query(
        BinderQuery::Forall,
        "q",
        when(is_two(), Expression::boolean(false), poison()),
    );
    assert!(matches!(
        outcome(&forall, &[2, 3, 3]),
        Outcome::Completed(Value::Boolean(false))
    ));
    assert_eq!(rendered(&forall, &[3, 3, 2]), no_element);
    // filter, map, count and sum retain every reached occurrence, duplicates
    // included, each read through its own binding of `x`.
    let values = [2, 2, 3];
    assert_elements(
        &run_amounts(&query(BinderQuery::Filter, "q", is_two()), &values),
        &[2, 2],
    );
    assert_elements(
        &run_amounts(
            &query(
                BinderQuery::Map,
                "q",
                binary(BinaryOperator::Multiply, name("x"), literal(10)),
            ),
            &values,
        ),
        &[20, 20, 30],
    );
    assert_eq!(
        integer_of(completed(&run_amounts(
            &count("Tiny", "q", is_two()),
            &values
        ))),
        Integer::from(2_i64)
    );
    assert_eq!(
        integer_of(completed(&run_amounts(
            &sum("Hundred", "q", name("x")),
            &values
        ))),
        Integer::from(7_i64)
    );
    // filter, map, count and sum visit every occurrence they reach: a poison
    // on the last occurrence alone stops each of them.
    let last_poisoned = || {
        when(
            binary(BinaryOperator::Equal, name("x"), literal(3)),
            poison(),
            Expression::boolean(true),
        )
    };
    let reaching = [
        query(BinderQuery::Filter, "q", last_poisoned()),
        query(BinderQuery::Map, "q", last_poisoned()),
        count("Tiny", "q", last_poisoned()),
        sum(
            "Hundred",
            "q",
            when(
                binary(BinaryOperator::Equal, name("x"), literal(3)),
                Expression::index(name("q"), literal(100)),
                name("x"),
            ),
        ),
    ];
    for expression in &reaching {
        assert_eq!(rendered(expression, &[2, 2, 3]), no_element);
        assert!(matches!(
            run_amounts(expression, &[2, 2]).outcome,
            Outcome::Completed(_)
        ));
    }
}

/// A stopped query domain reaches the enclosing query, aggregate and
/// membership test: none reads it as an empty domain, and none completes.
#[trace("FSpec-TC-041", "FSpec-FR-041-AC-5")]
#[test]
fn fr041_a_stopped_domain_is_never_read_as_empty_or_aggregated() {
    let package = plain();
    let source = amounts();
    let parameters = [("q", copy_type(&source))];
    // The filter domain is undefined at its last occurrence: `q[100]` has no
    // element.
    let domain = || {
        query(
            BinderQuery::Filter,
            "q",
            Expression::if_then_else(
                binary(BinaryOperator::Equal, name("x"), literal(3)),
                binary(
                    BinaryOperator::Equal,
                    Expression::index(name("q"), literal(100)),
                    literal(1),
                ),
                is_two(),
            ),
        )
    };
    let declared = |name: &str| fsl_forms::DeclaredName {
        name: name.to_owned(),
        span: fsl_foundation::Span { start: 0, end: 0 },
    };
    let over_domain = [
        // An empty domain would make `forall` true and `exists` false.
        Expression::query(
            BinderQuery::Forall,
            "x".to_owned(),
            domain(),
            binary(BinaryOperator::Equal, literal(1), literal(1)),
        ),
        Expression::query(
            BinderQuery::Exists,
            "x".to_owned(),
            domain(),
            binary(BinaryOperator::Equal, literal(1), literal(1)),
        ),
        // Unknown membership is not `false`.
        Expression::contains(domain(), literal(2)),
        // Zero is the aggregate of an empty domain.
        Expression::size(domain(), None),
        Expression::count(
            declared("Tiny"),
            "x".to_owned(),
            domain(),
            binary(BinaryOperator::Equal, literal(1), literal(1)),
        ),
        Expression::sum(declared("Hundred"), "x".to_owned(), domain(), name("x")),
    ];
    let arguments = |values: &[i64]| vec![collection(&source, ints(values))];
    let no_element = format!("{:?}", undefined(Undefined::NoElement));
    for expression in &over_domain {
        // Without the poisoned occurrence the expression completes.
        let whole = run(
            &package,
            &parameters,
            expression,
            arguments(&[2, 2]),
            route::bounds(),
        );
        assert!(matches!(whole.outcome, Outcome::Completed(_)));
        // A domain that stops stops the expression with the same outcome.
        let stopped = run(
            &package,
            &parameters,
            expression,
            arguments(&[2, 2, 3]),
            route::bounds(),
        );
        assert_eq!(format!("{:?}", stopped.outcome), no_element);
        let cancelled_run = run(
            &package,
            &parameters,
            expression,
            arguments(&[2, 2]),
            cancelled(),
        );
        assert_eq!(format!("{:?}", cancelled_run.outcome), cancelled_stop());
    }
}

// FSpec FR-142 "Carried quantity sum" (TC-187 U46 to U50), run directly
// through the kernel: a linked sum of this length is not provable, so the
// fold, its accounting and the empty sum are driven unlinked.

fn integer_carrier(lower: i64, upper: i64) -> QuantityCarrier {
    QuantityCarrier::Integer {
        domain: kernel::built(kernel::interval(Integer::from(lower), Integer::from(upper))),
        rounding: RoundingMode::Exact,
    }
}

fn decimal_carrier(rounding: RoundingMode) -> QuantityCarrier {
    QuantityCarrier::Decimal(
        DecimalType::from_bounds(
            Integer::from(-500_i64),
            Integer::from(500_i64),
            2,
            2,
            rounding,
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
        .unwrap(),
    )
}

fn rational_carrier() -> QuantityCarrier {
    let interval = |lower: i64, upper: i64| {
        kernel::built(kernel::interval(Integer::from(lower), Integer::from(upper)))
    };
    QuantityCarrier::Rational(
        RationalDomain::construct(
            interval(-3, 7),
            interval(1, 12),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap(),
    )
}

fn carried(carrier: QuantityCarrier) -> ValueType {
    kernel::built(ValueType::carried_quantity(
        CarriedQuantityType::new(UnitId::Declared(key("metre")), carrier),
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

fn metres(numerator: i64, denominator: i64) -> Value {
    Value::Quantity(Quantity::new(
        kernel::rational(Integer::from(numerator), Integer::from(denominator)).unwrap(),
        UnitId::Declared(key("metre")),
    ))
}

struct CarriedRun {
    outcome: FamilyOutcome<Value>,
    location: Option<Location>,
    sum: Location,
}

/// `sum<alias>(x in q: x)` over `values` (numerator, denominator pairs), under
/// `bounds`.
fn run_carried(alias: &str, values: &[(i64, i64)], bounds: Bounds) -> CarriedRun {
    let package = plain();
    let (_, element) = aliases()
        .into_iter()
        .find(|(name, _)| name == alias)
        .expect("the carried alias");
    let source = of(CollectionKind::Sequence, element, 0, 4);
    let checked = check(
        &package,
        &[("q", copy_type(&source))],
        &sum(alias, "q", name("x")),
    )
    .unwrap();
    let values_debug = values.to_vec();
    let values = values.iter().map(|(n, d)| metres(*n, *d)).collect();
    let ValueType::Collection(source_type) = &source else {
        panic!("a collection type");
    };
    // The kernel's constructor does not admit a carried element; `form` is the
    // one the evaluator builds its sequences with.
    let argument = filament_exact::form(source_type, values, &kernel::bounds(), &kernel::storage())
        .completed()
        .expect("the carried sequence forms");
    let mut ctx = route::root(&bounds);
    let evaluation = package.evaluate(
        &checked,
        vec![argument],
        &ObjectEnvironment::default(),
        &mut ctx,
    );
    let evaluation = match evaluation {
        Ok(evaluation) => evaluation,
        // A handle cancelled before the evaluation stops it before admission.
        Err(filament_eval::CallFailure::Cancelled(cause)) => {
            return CarriedRun {
                outcome: FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { cause })),
                location: None,
                sum: checked.term().body().root().location().clone(),
            };
        }
        Err(failure) => panic!("{alias} over {values_debug:?}: {failure:?}"),
    };
    CarriedRun {
        outcome: evaluation.outcome,
        location: evaluation.location,
        sum: checked.term().body().root().location().clone(),
    }
}

fn completed_quantity(run: &CarriedRun) -> &Rational {
    match &run.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(quantity))) => {
            quantity.magnitude()
        }
        other => panic!("a completed quantity, not {other:?}"),
    }
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    kernel::rational(Integer::from(numerator), Integer::from(denominator)).unwrap()
}

/// FR-142-AC-34 (TC-187 U46): `2 m, -1 m, 3 m` over `Li` is `4 m`; an
/// integer-bit bound of 2 admits the operands and stops the fold at the
/// `4 m` total naming that bound, and a cancelled handle stops it with the
/// cause and no value.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-34")]
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn a_carried_fold_adds_and_stops_on_the_callers_bounds() {
    let values = [(2, 1), (-1, 1), (3, 1)];
    let run = run_carried("Li", &values, route::bounds());
    assert_eq!(completed_quantity(&run), &ratio(4, 1));

    let narrow = route::bounds_of(filament_exact::ValueLimits {
        integer_bits: 2,
        ..route::LIMITS
    });
    let bits = run_carried("Li", &values, narrow).outcome;
    assert!(
        matches!(
            bits,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
                limit: filament_exact::LimitKind::IntegerBits,
                bound: 2,
                ..
            }))
        ),
        "{bits:?}"
    );
    let stopped = run_carried("Li", &values, cancelled()).outcome;
    assert!(
        matches!(
            stopped,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled {
                cause: CancelCause::Requested
            }))
        ),
        "{stopped:?}"
    );
}

/// FR-142-AC-35 (TC-187 U47): `3 m, 3 m, -2 m` is undefined at the second
/// addition, although the final `4 m` is inside; `5 m, 0 m` and `-3 m, -2 m`
/// are `5 m` and `-5 m`.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-35")]
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn a_carried_total_outside_the_carrier_is_undefined_at_its_addition() {
    let run = run_carried("Li", &[(3, 1), (3, 1), (-2, 1)], route::bounds());
    assert!(
        matches!(
            run.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain
            ))))
        ),
        "{:?}",
        run.outcome
    );
    assert_eq!(run.location.as_ref(), Some(&run.sum));
    assert_eq!(
        completed_quantity(&run_carried("Li", &[(5, 1), (0, 1)], route::bounds())),
        &ratio(5, 1)
    );
    assert_eq!(
        completed_quantity(&run_carried("Li", &[(-3, 1), (-2, 1)], route::bounds())),
        &ratio(-5, 1)
    );
}

/// FR-142-AC-36 (TC-187 U48): an empty `Li` sum is `0 m`; an empty sum over
/// `Int[1, 5]` is undefined.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-36")]
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn an_empty_carried_sum_is_the_carriers_zero_or_undefined() {
    let run = run_carried("Li", &[], route::bounds());
    assert_eq!(completed_quantity(&run), &ratio(0, 1));
    let run = run_carried("Lp", &[], route::bounds());
    assert!(
        matches!(
            run.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::SumOutOfDomain
            ))))
        ),
        "{:?}",
        run.outcome
    );
}

/// FR-142-AC-37 (TC-187 U49): a decimal carrier's fold never rounds, under
/// either mode; `4.00 m + 2.00 m` is undefined; the empty sum is zero.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-37")]
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn a_carried_decimal_fold_never_rounds() {
    for alias in ["Ld", "Lx"] {
        let run = run_carried(alias, &[(5, 4), (5, 2)], route::bounds());
        assert_eq!(completed_quantity(&run), &ratio(15, 4), "{alias}");
        let run = run_carried(alias, &[(4, 1), (2, 1)], route::bounds());
        assert!(
            matches!(
                run.outcome,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(Undefined::SumOutOfDomain)
                )))
            ),
            "{alias}: {:?}",
            run.outcome
        );
        assert_eq!(
            completed_quantity(&run_carried(alias, &[], route::bounds())),
            &ratio(0, 1),
            "{alias}"
        );
    }
}

/// FR-142-AC-38 (TC-187 U50): the empty sum over a rational carrier is `0 m`.
/// The fold itself (`1/4 m + 1/3 m`, the totals outside the bounds) is run
/// over the carrier by `carried_sum::tests`: the kernel's argument admission
/// refuses every non-empty `Sequence` of a rational-carried quantity as
/// `WrongValueKind`, so no such sequence reaches the evaluator from here.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-38")]
#[trace("FR-517-AC-20", "TC-1312")]
#[test]
fn an_empty_carried_rational_sum_is_zero() {
    let run = run_carried("Lr", &[], route::bounds());
    assert_eq!(completed_quantity(&run), &ratio(0, 1));
}

/// `undefined_expression`/`unproved-range` with these required and proved
/// intervals; `None` is an open bound.
fn unproved_count(required: (i64, i64), proved: (i64, Option<i64>)) -> CheckCause {
    CheckCause::Unproved(Obligation::Range {
        required: Box::new(ProvedInterval {
            lower: Some(boxed(required.0)),
            upper: Some(boxed(required.1)),
        }),
        proved: Box::new(ProvedInterval {
            lower: Some(boxed(proved.0)),
            upper: proved.1.map(boxed),
        }),
        operand: OperandText::default(),
    })
}

fn positive() -> Expression {
    binary(BinaryOperator::Greater, name("x"), literal(0))
}

const COUNTED_KINDS: [CollectionKind; 4] = [
    CollectionKind::Sequence,
    CollectionKind::Bag,
    CollectionKind::Set,
    CollectionKind::OrderedSet,
];

/// FR-766-AC-1 and AC-3: a linked `count<N>` whose `[0, size maximum]` is not
/// inside `N` is refused at check, as a `sum` prefix is.
#[trace(
    "TC-2195",
    "FR-766-AC-1",
    "FR-766-AC-3",
    "FSpec-TC-1653",
    "FSpec-FR-145-AC-16"
)]
#[test]
fn q14_count_refuses_unproved_range_at_check() {
    let package = plain();
    for kind in COUNTED_KINDS {
        let source = [("q", integers(kind, 0, 5))];
        assert_cause_eq!(
            check_linked(&package, &source, &count("Three", "q", positive()))
                .unwrap_err()
                .cause
                .as_ref(),
            &unproved_count((0, 3), (0, Some(5))),
            "{kind:?}"
        );
    }
    let three = [("q", integers(CollectionKind::Sequence, 0, 3))];
    assert_cause_eq!(
        check_linked(
            &package,
            &three,
            &count("Positive", "q", Expression::boolean(true))
        )
        .unwrap_err()
        .cause
        .as_ref(),
        &unproved_count((1, 3), (0, Some(3)))
    );
    let open = [("q", unbounded(CollectionKind::Sequence, ValueType::Integer))];
    assert_cause_eq!(
        check_linked(
            &package,
            &open,
            &count("Tiny", "q", Expression::boolean(true))
        )
        .unwrap_err()
        .cause
        .as_ref(),
        &unproved_count((0, 5), (0, None))
    );
}

/// Kernel count membership is decided at the count and retains its domain.
#[trace("TC-2195", "FR-766-AC-4", "FR-096-AC-8")]
#[test]
fn q14_count_kernel_refusal_records_its_domain_at_the_count() {
    let package = plain();
    let source = of(CollectionKind::Sequence, ValueType::Boolean, 0, 5);
    let checked = check(
        &package,
        &[("q", copy_type(&source))],
        &count("Three", "q", name("x")),
    )
    .expect("kernel checking leaves the final count membership to evaluation");
    let evaluation = package
        .evaluate(
            &checked,
            vec![collection(
                &source,
                (0..5).map(|_| Value::Boolean(true)).collect(),
            )],
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .unwrap();
    let FamilyOutcome::Evaluated(outcome) = &evaluation.outcome else {
        panic!(
            "count reaches an evaluated refusal: {:?}",
            evaluation.outcome
        );
    };
    assert_eq!(
        refused_domain(outcome),
        kernel::built(kernel::interval(0_i64.into(), 3_i64.into()))
    );
    assert_eq!(
        evaluation.location.as_ref(),
        Some(checked.term().body().root().location())
    );
    let record = fsl_eval::value::refusal_record(
        &evaluation,
        |location| package.checker_record().region(location),
        &fsl_foundation::diagnostic::Spelling::new(&kernel::bounds(), &kernel::storage()),
    )
    .expect("the record spells")
    .expect("a refused count carries its record");
    assert_eq!(
        (record.code().code(), record.code().cause()),
        ("integer_out_of_domain", "outside-domain")
    );
    assert_eq!(
        record.fields().get("expected").map(String::as_str),
        Some("Int[0, 3]")
    );
}

/// FR-766-AC-1: the same count into a domain that holds `[0, 5]` checks.
#[trace("TC-2195", "FR-766-AC-1")]
#[test]
fn q14_count_proves_when_the_bound_fits() {
    let package = plain();
    for kind in COUNTED_KINDS {
        let source = [("q", integers(kind, 0, 5))];
        for result in ["Tiny", "Total"] {
            check_linked(&package, &source, &count(result, "q", positive()))
                .unwrap_or_else(|refusal| panic!("{kind:?} into {result}: {refusal:?}"));
        }
    }
}

/// FR-766-AC-2: a `size(q)` guard narrows the count's upper bound.
#[trace("TC-2195", "FR-766-AC-2", "FSpec-TC-1653", "FSpec-FR-145-AC-16")]
#[test]
fn q14_count_under_a_size_guard_proves() {
    let package = plain();
    let guarded = |maximum: i64| {
        Expression::if_then_else(
            binary(
                BinaryOperator::LessOrEqual,
                Expression::size(name("q"), None),
                literal(maximum),
            ),
            count("Three", "q", positive()),
            literal(0),
        )
    };
    for kind in COUNTED_KINDS {
        let source = [("q", integers(kind, 0, 5))];
        check_linked(&package, &source, &guarded(3))
            .unwrap_or_else(|refusal| panic!("{kind:?}: {refusal:?}"));
        assert_cause_eq!(
            check_linked(&package, &source, &guarded(4))
                .unwrap_err()
                .cause
                .as_ref(),
            &unproved_count((0, 3), (0, Some(4))),
            "{kind:?}"
        );
    }
}
