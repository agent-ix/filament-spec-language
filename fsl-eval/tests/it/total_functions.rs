// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-191 total pure function checking over the real `value` checker and
//! evaluator boundary (FR-146).

use filament_eval::Evaluation;
use filament_eval::FamilyOutcome;
use filament_exact::EffectiveId;
use filament_exact::FloatType;
use filament_exact::NodeKey;
use filament_exact::{
    Bounds, CancelCause, CardinalityBound, CollectionKind, Integer, IntegerInterval, LimitKind,
    Outcome, Refusal, SemanticStop, Stop, StorageBox, Undefined, ValueLimits,
};
use filament_exact::{
    DecimalType, IeeeValue, IeeeWidth, IllTypedCause, ObjectReference, Presence, RoundingMode,
};
use filament_exact::{FieldValue, OptionValue, RationalDomain, Value, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, FieldDeclaration, ObjectTypeDeclaration, TypeEnvironment,
};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::{ApplicationObservationOptions, CheckedPackageEvaluation};
use fsl_forms::{Accumulation, BinaryOperator, Expression, FunctionDeclaration, TypeForm};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    CheckCause, CheckingLimitKind, CheckingStage, MeasureObligation, Obligation,
    PackageDeclarations, ProvedInterval, SemanticCheckRefusal,
};
use fsl_semantics::family::FamilyKind;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::{admit_ieee_profile, DefinitionReference, DefinitionRole};
use ix_trace_rs::trace;

use crate::collection_algebra::same_outcome;
use crate::support::{kernel, route};

/// FR-090: `CheckedPackage::call`/`evaluate` return `Evaluation { outcome:
/// FamilyOutcome, .. }` (FR-090-OQ-3, ruled option A); every fixture in this
/// file evaluates through the kernel path, so extracting `Evaluated`'s
/// outcome is all these tests need.
fn evaluated(evaluation: Evaluation) -> Outcome<Value> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    }
}

fn key(label: &str) -> NodeKey {
    crate::support::ids::node_key(label.as_bytes())
}

/// A model object type's effective-declaration identity (ADR-013 O-05): the
/// identity `Reference<T>` and `ObjectTypeDeclaration` carry.
fn object_type(label: &str) -> EffectiveId {
    crate::support::ids::effective_id(label.as_bytes())
}

fn integer(value: i64) -> Integer {
    Integer::from(value)
}

fn int(value: i64) -> Value {
    Value::Integer(integer(value))
}

/// A proved-interval end.
fn boxed(value: i64) -> StorageBox<Integer> {
    kernel::built(StorageBox::admitted(
        integer(value),
        &kernel::bounds(),
        &kernel::storage(),
    ))
}

fn type_copy(value_type: &ValueType) -> ValueType {
    kernel::built(value_type.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn types_copy(types: &TypeEnvironment) -> TypeEnvironment {
    kernel::built(types.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn name_of(spelling: &str) -> QualifiedName {
    QualifiedName::unqualified(spelling, &kernel::bounds(), &kernel::storage())
        .expect("a function name is an identifier")
}

/// The kernel's refusal stop.
fn refused<T>(outcome: &Outcome<T>) -> Option<&Refusal> {
    match outcome {
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(refusal))) => Some(refusal),
        _ => None,
    }
}

/// The kernel's undefined stop.
fn undefined<T>(outcome: &Outcome<T>) -> Option<&Undefined> {
    match outcome {
        Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(undefined))) => Some(undefined),
        _ => None,
    }
}

fn interval(lower: i64, upper: i64) -> IntegerInterval {
    kernel::built(kernel::interval(integer(lower), integer(upper)))
}

fn int_type(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(interval(lower, upper))
}

fn quotient_type() -> ValueType {
    ValueType::Rational(
        RationalDomain::construct(
            interval(-9, 9),
            interval(1, 9),
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap(),
    )
}

fn sequence(minimum: u64, maximum: u64) -> ValueType {
    kernel::collection_type(
        CollectionKind::Sequence,
        ValueType::Integer,
        Some(CardinalityBound::new(minimum, maximum).unwrap()),
    )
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

fn call(target: &str, arguments: Vec<Expression>) -> Expression {
    Expression::call(target.to_owned(), arguments)
}

fn if_then(condition: Expression, then: Expression, otherwise: Expression) -> Expression {
    Expression::if_then_else(condition, then, otherwise)
}

fn field(operand: Expression, spelling: &str) -> Expression {
    Expression::field(operand, spelling.to_owned())
}

fn present(operand: Expression) -> Expression {
    Expression::present(operand)
}

fn value(operand: Expression) -> Expression {
    Expression::value(operand)
}

/// `crate::support::type_form::type_form` can't recover a
/// declared composite/object type's own name from a bare `ValueType::
/// Composite`/`Reference` digest, so this file's own fixtures (whose only
/// three such parameter/result types are "Node", "Box" and the object type
/// registered at `object_type("M::Obj")` but declared as "Obj") map those back
/// explicitly instead.
fn param_type_form(value_type: &ValueType) -> TypeForm {
    match value_type {
        ValueType::Composite(k) if *k == key("Node") => {
            crate::support::type_form::named_type_form("Node")
        }
        ValueType::Composite(k) if *k == key("Box") => {
            crate::support::type_form::named_type_form("Box")
        }
        ValueType::Reference(k) if *k == object_type("M::Obj") => {
            crate::support::type_form::named_type_form("Obj")
        }
        ValueType::Option(payload) => TypeForm::builtin(
            fsl_forms::BuiltinType::Option,
            crate::support::type_form::SPAN,
        )
        .with_arguments(vec![param_type_form(payload)]),
        _ => crate::support::type_form::type_form(value_type),
    }
}

fn function(
    spelling: &str,
    parameters: &[(&str, ValueType)],
    result: ValueType,
    measure: Option<Expression>,
    body: Expression,
) -> FunctionDeclaration {
    FunctionDeclaration::new(
        spelling.to_owned(),
        parameters
            .iter()
            .map(|(name, value_type)| ((*name).to_owned(), param_type_form(value_type)))
            .collect(),
        param_type_form(&result),
        measure,
        body,
    )
}

fn declarations(
    types: TypeEnvironment,
    functions: Vec<FunctionDeclaration>,
) -> PackageDeclarations {
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.aliases = vec![("Total".to_owned(), ValueType::Integer)];
        declarations.functions = functions;
        declarations
    }
}

fn check(
    functions: Vec<FunctionDeclaration>,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    declarations(TypeEnvironment::default(), functions).check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
}

/// The quotient fixture uses integer operands with a Rational result; `/`
/// therefore needs the complete value profile on that function.
fn check_quotient(
    functions: Vec<FunctionDeclaration>,
) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let mut package = declarations(TypeEnvironment::default(), functions);
    let index = package
        .functions
        .iter()
        .position(|function| function.name == "q")
        .expect("the quotient fixture declares q");
    package.function_selections.insert(
        index,
        AuthoredProfileSelection {
            selection: filament_semantic_value::selection::ProfileSelection {
                alias: "v".to_owned(),
                identity: DefinitionRole::Root.identity().to_owned(),
            },
            span: fsl_foundation::Span { start: 0, end: 0 },
            identity_span: fsl_foundation::Span { start: 0, end: 0 },
        },
    );
    package.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
}

/// The single refusal of a package check.
fn refusal(result: Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>) -> SemanticCheckRefusal {
    match result {
        Err(mut refusals) if refusals.len() == 1 => refusals.remove(0),
        Err(refusals) => panic!("one refusal, not {refusals:?}"),
        Ok(_) => panic!("a refusal, not an admitted package"),
    }
}

fn unproved_decrease(
    result: Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>,
) -> (Vec<String>, MeasureObligation) {
    let refusal = refusal(result);
    assert_eq!(refusal.cause.code().as_str(), "undefined_expression");
    assert_eq!(refusal.cause.cause(), Some("unproved-decrease"));
    match *refusal.cause {
        CheckCause::UnprovedDecrease { cycle, obligation } => (cycle, obligation),
        other => panic!("unproved-decrease, not {other:?}"),
    }
}

fn names(spellings: &[&str]) -> Vec<String> {
    spellings
        .iter()
        .map(|spelling| (*spelling).to_owned())
        .collect()
}

fn node_environment() -> TypeEnvironment {
    kernel::type_environment(
        [CompositeDeclaration::new(
            key("Node"),
            "Node",
            CompositeShape::Record(vec![
                FieldDeclaration::new("head", ValueType::Integer, Presence::Required),
                FieldDeclaration::new(
                    "next",
                    kernel::option_type(ValueType::Composite(key("Node"))),
                    Presence::Required,
                ),
            ]),
        )],
        [],
    )
    .unwrap()
}

fn last() -> FunctionDeclaration {
    let next = || field(name("n"), "next");
    function(
        "last",
        &[("n", ValueType::Composite(key("Node")))],
        ValueType::Integer,
        Some(name("n")),
        if_then(
            present(next()),
            call("last", vec![value(next())]),
            field(name("n"), "head"),
        ),
    )
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-1")]
#[test]
fn p01_projection_under_a_presence_guard_decreases_structurally() {
    declarations(node_environment(), vec![last()])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
}

fn down_body(decrement: i64) -> Expression {
    if_then(
        binary(BinaryOperator::Greater, name("n"), literal(decrement - 1)),
        call(
            "down",
            vec![binary(
                BinaryOperator::Subtract,
                name("n"),
                literal(decrement),
            )],
        ),
        literal(0),
    )
}

fn down() -> FunctionDeclaration {
    function(
        "down",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        Some(name("n")),
        down_body(1),
    )
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-2")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[test]
fn p02_self_call_without_a_decrease_or_a_measure_is_refused() {
    let looping = |measure| {
        function(
            "loop",
            &[("n", int_type(0, 9))],
            ValueType::Integer,
            measure,
            call("loop", vec![name("n")]),
        )
    };
    let refused = refusal(check(vec![looping(Some(name("n")))]));
    assert_eq!(
        refused.location.origin,
        Origin::Body {
            function: "loop".to_owned(),
            index: 0
        }
    );
    assert!(refused.location.depth() == 0);
    assert_eq!(
        unproved_decrease(check(vec![looping(Some(name("n")))])),
        (names(&["loop", "loop"]), MeasureObligation::Decrease)
    );
    assert_eq!(
        unproved_decrease(check(vec![looping(None)])),
        (names(&["loop", "loop"]), MeasureObligation::MissingMeasure)
    );
}

fn parity(own: &str, other: &str, measure: Expression) -> FunctionDeclaration {
    function(
        own,
        &[("n", int_type(0, 9))],
        ValueType::Boolean,
        Some(measure),
        if_then(
            binary(BinaryOperator::Equal, name("n"), literal(0)),
            Expression::boolean(true),
            call(
                other,
                vec![binary(BinaryOperator::Subtract, name("n"), literal(1))],
            ),
        ),
    )
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-4")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[test]
fn p03_mutual_recursion_needs_measures_of_one_arity() {
    check(vec![
        parity("even", "odd", name("n")),
        parity("odd", "even", name("n")),
    ])
    .unwrap();

    let types = kernel::type_environment(
        [CompositeDeclaration::new(
            key("M2"),
            "M2",
            CompositeShape::Tuple(vec![ValueType::Integer, ValueType::Integer]),
        )],
        [],
    )
    .unwrap();
    let result = declarations(
        types,
        vec![
            parity("even", "odd", name("n")),
            parity("odd", "even", call("M2", vec![name("n"), literal(0)])),
        ],
    )
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    assert_eq!(
        unproved_decrease(result),
        (
            names(&["even", "odd", "even"]),
            MeasureObligation::MeasureArity
        )
    );
}

fn quotient(body: Expression) -> FunctionDeclaration {
    function(
        "q",
        &[("a", int_type(-9, 9)), ("b", int_type(-9, 9))],
        quotient_type(),
        None,
        body,
    )
}

fn divide() -> Expression {
    binary(BinaryOperator::Divide, name("a"), name("b"))
}

fn zero_quotient() -> Expression {
    Expression::rational(0_i64.into(), 1_i64.into())
}

fn unproved(
    result: Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>,
) -> (Obligation, &'static str) {
    let refusal = refusal(result);
    assert_eq!(refusal.cause.code().as_str(), "undefined_expression");
    let cause = refusal.cause.cause().unwrap();
    match *refusal.cause {
        CheckCause::Unproved(obligation) => (obligation, cause),
        other => panic!("an unproved obligation, not {other:?}"),
    }
}

fn reduce_total(source: &str) -> Expression {
    Expression::accumulate(
        Accumulation::Reduce,
        fsl_forms::DeclaredName {
            name: "Total".to_owned(),
            span: fsl_foundation::Span { start: 0, end: 0 },
        },
        "acc".to_owned(),
        "x".to_owned(),
        name(source),
        binary(BinaryOperator::Add, name("acc"), name("x")),
        None,
    )
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-6")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-8")]
#[test]
fn p04_division_presence_and_reduction_need_static_proofs() {
    assert_eq!(
        unproved(check_quotient(vec![quotient(divide())])),
        (Obligation::Nonzero, "unproved-nonzero")
    );
    check_quotient(vec![quotient(if_then(
        binary(BinaryOperator::NotEqual, name("b"), literal(0)),
        divide(),
        zero_quotient(),
    ))])
    .unwrap();

    let unguarded = function(
        "v",
        &[("o", kernel::option_type(ValueType::Integer))],
        ValueType::Integer,
        None,
        value(name("o")),
    );
    assert_eq!(
        unproved(check(vec![unguarded])),
        (Obligation::Presence, "unproved-presence")
    );

    let reducing = |minimum, body| {
        function(
            "total",
            &[("s", sequence(minimum, 3))],
            ValueType::Integer,
            None,
            body,
        )
    };
    assert_eq!(
        unproved(check(vec![reducing(0, reduce_total("s"))])),
        (
            Obligation::NonemptyReduction {
                size: Box::new(ProvedInterval {
                    lower: Some(boxed(0)),
                    upper: Some(boxed(3)),
                }),
            },
            "unproved-range"
        )
    );
    check(vec![reducing(1, reduce_total("s"))]).unwrap();
    check(vec![reducing(
        0,
        if_then(
            binary(
                BinaryOperator::GreaterOrEqual,
                Expression::size(name("s"), None),
                literal(1),
            ),
            reduce_total("s"),
            literal(0),
        ),
    )])
    .unwrap();
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-3")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[test]
fn p05_unreachable_calls_still_resolve_and_model_operations_are_ineligible() {
    let calling = |target: &str| {
        function(
            "r",
            &[("x", ValueType::Integer)],
            ValueType::Integer,
            None,
            if_then(
                Expression::boolean(true),
                literal(1),
                call(target, vec![name("x")]),
            ),
        )
    };
    let missing = refusal(check(vec![calling("undeclaredHost")]));
    assert_eq!(missing.cause.code().as_str(), "missing_declaration");
    assert_eq!(missing.cause.cause(), Some("missing-name"));
    assert_eq!(missing.location.path(), vec![2]);

    let model = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.model_operations = vec!["M::pay".to_owned()];
        declarations.functions = vec![calling("M::pay")];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    let ineligible = refusal(model);
    assert!(matches!(
        &*ineligible.cause,
        CheckCause::IllTyped(IllTypedCause::OperatorIneligible)
    ));
    assert_eq!(ineligible.location.path(), vec![2]);
}

/// A `Node` record of `head` linking to the option `next`.
fn node(types: &TypeEnvironment, head: i64, next: Value) -> Value {
    types
        .record(
            key("Node"),
            vec![
                ("head", FieldValue::Present(int(head))),
                ("next", FieldValue::Present(next)),
            ],
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
}

fn option_of(payload: Option<Value>) -> Value {
    match OptionValue::construct(
        ValueType::Composite(key("Node")),
        payload,
        &kernel::bounds(),
        &kernel::storage(),
    ) {
        Outcome::Completed(option) => option,
        other => panic!("the option forms: {other:?}"),
    }
}

fn chain(types: &TypeEnvironment, heads: &[i64]) -> Value {
    let (first, rest) = heads.split_first().expect("a chain has a head");
    let mut next = option_of(None);
    for head in rest.iter().rev() {
        next = option_of(Some(node(types, *head, next)));
    }
    node(types, *first, next)
}

/// `last` over a `Node` chain of `heads` on a context of `bounds`: the
/// outcome and the context's dispatch count.
fn last_of(
    package: &CheckedPackage,
    types: &TypeEnvironment,
    heads: &[i64],
    bounds: &Bounds,
) -> (Outcome<Value>, u64) {
    let mut ctx = route::root(bounds);
    let evaluation = package
        .call(
            &name_of("last"),
            vec![chain(types, heads)],
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap();
    (evaluated(evaluation), ctx.stop_record(None).steps)
}

/// Every nested self-call runs on the caller's context: `last` over a
/// three-node chain recurses twice more than over one node, so it dispatches
/// more steps on that context, and a cancelled caller handle stops the call
/// before admission with the cause and no value.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-5")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-6")]
#[test]
fn p06_each_call_runs_on_the_callers_context() {
    let types = node_environment();
    let graph = declarations(types_copy(&types), vec![last()])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    // ADR-013 T-1 (FR-087): the S4 link step, over an empty
    // dependency closure -- this fixture declares no import.
    let package = CheckedPackage::link(graph);
    let (three, three_steps) = last_of(&package, &types, &[1, 2, 3], &route::bounds());
    assert!(
        same_outcome(&three, &Outcome::Completed(int(3))),
        "{three:?}"
    );
    let (one, one_steps) = last_of(&package, &types, &[7], &route::bounds());
    assert!(same_outcome(&one, &Outcome::Completed(int(7))), "{one:?}");
    assert!(
        three_steps > one_steps,
        "the nested calls dispatch on the caller's context: {three_steps} vs {one_steps}"
    );

    let bounds = route::cancelled(CancelCause::Requested);
    let mut ctx = route::root(&bounds);
    let cancelled = package.call(
        &name_of("last"),
        vec![chain(&types, &[1, 2, 3])],
        &ObjectEnvironment::default(),
        &mut ctx,
    );
    assert!(
        matches!(
            cancelled,
            Err(filament_eval::CallFailure::Cancelled(
                CancelCause::Requested
            ))
        ),
        "{cancelled:?}"
    );
}

/// ValueValidity observes a call only after its callee body has supplied the
/// call result; values left on the caller's stack are not call results.
#[trace("FSpec-TC-973", "FSpec-FR-484-AC-2")]
#[test]
fn call_observation_is_recorded_only_after_the_callee_returns() {
    let callee = function(
        "double",
        &[("x", ValueType::Integer)],
        ValueType::Integer,
        None,
        binary(
            BinaryOperator::Add,
            Expression::name("x".to_owned()),
            Expression::name("x".to_owned()),
        ),
    );
    let caller = function(
        "subject",
        &[("x", ValueType::Integer)],
        ValueType::Integer,
        None,
        binary(
            BinaryOperator::Add,
            literal(100),
            call("double", vec![Expression::name("x".to_owned())]),
        ),
    );
    let package = CheckedPackage::link(
        declarations(TypeEnvironment::default(), vec![callee, caller])
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the nested calls are admitted"),
    );
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let result = package.call_observing_applications(
        &QualifiedName::unqualified(
            "subject",
            &crate::support::kernel::bounds(),
            &crate::support::kernel::storage(),
        )
        .unwrap(),
        vec![Value::Integer(integer(3))],
        &ObjectEnvironment::default(),
        &mut ctx,
        ApplicationObservationOptions {
            function_case_limit: u64::MAX,
        },
    );
    let observed = &result.observed;

    assert!(same_outcome(
        &evaluated(result.evaluation.expect("the call evaluates")),
        &Outcome::Completed(Value::Integer(integer(106)))
    ));
    let observed_values: Vec<_> = observed
        .iter()
        .map(|(_, value)| match value {
            Value::Integer(value) => kernel::integer_text(value),
            other => panic!("an integer application result, got {other:?}"),
        })
        .collect();
    assert_eq!(observed_values, ["6", "6", "106"]);
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[test]
fn p07_nonrecursive_functions_need_no_measure() {
    let double = |measure| {
        function(
            "double",
            &[("n", ValueType::Integer)],
            ValueType::Integer,
            measure,
            binary(BinaryOperator::Add, name("n"), name("n")),
        )
    };
    let quad = function(
        "quad",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        None,
        call("double", vec![call("double", vec![name("n")])]),
    );
    check(vec![double(None), quad.clone()]).unwrap();
    check(vec![double(Some(name("n"))), quad]).unwrap();
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[test]
fn p07_a_call_interval_is_its_declared_result_so_a_ranged_nesting_is_unproved() {
    let double = function(
        "double",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        None,
        binary(BinaryOperator::Add, name("n"), name("n")),
    );
    let quad = function(
        "quad",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        None,
        call("double", vec![call("double", vec![name("n")])]),
    );
    let refused = refusal(check(vec![double, quad]));
    assert_eq!(refused.cause.cause(), Some("unproved-range"));
    assert_eq!(
        refused.location.origin,
        Origin::Body {
            function: "quad".to_owned(),
            index: 1
        }
    );
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-2")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-7")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-8")]
#[test]
fn p08_measures_decrease_lexicographically_by_accepted_forms() {
    check(vec![down()]).unwrap();
    check(vec![function(
        "down",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        Some(name("n")),
        down_body(2),
    )])
    .unwrap();

    let shifted = function(
        "down",
        &[("n", int_type(0, 9))],
        ValueType::Integer,
        Some(binary(BinaryOperator::Add, name("n"), literal(0))),
        down_body(1),
    );
    assert_eq!(
        unproved_decrease(check(vec![shifted])).1,
        MeasureObligation::MeasureKind
    );
    let unbounded = function(
        "down",
        &[("n", ValueType::Integer)],
        ValueType::Integer,
        Some(name("n")),
        down_body(1),
    );
    assert_eq!(
        unproved_decrease(check(vec![unbounded])).1,
        MeasureObligation::Nonnegative
    );

    let two = function(
        "two",
        &[("n", int_type(0, 9)), ("m", int_type(0, 9))],
        ValueType::Integer,
        Some(name("n")),
        if_then(
            binary(BinaryOperator::Greater, name("m"), literal(0)),
            call(
                "two",
                vec![
                    binary(BinaryOperator::Subtract, name("m"), literal(1)),
                    binary(BinaryOperator::Subtract, name("m"), literal(1)),
                ],
            ),
            literal(0),
        ),
    );
    assert_eq!(
        unproved_decrease(check(vec![two])).1,
        MeasureObligation::Decrease
    );

    let size = || Expression::size(name("s"), None);
    let cardinality = function(
        "g",
        &[("s", sequence(0, 3))],
        ValueType::Integer,
        Some(size()),
        if_then(
            binary(BinaryOperator::Greater, size(), literal(0)),
            call("g", vec![name("s")]),
            literal(0),
        ),
    );
    assert_eq!(
        unproved_decrease(check(vec![cardinality])).1,
        MeasureObligation::Decrease
    );

    let types = kernel::type_environment(
        [CompositeDeclaration::new(
            key("P2"),
            "P2",
            CompositeShape::Tuple(vec![ValueType::Integer, ValueType::Integer]),
        )],
        [],
    )
    .unwrap();
    let lex = function(
        "lex",
        &[("a", int_type(0, 9)), ("b", int_type(0, 9))],
        ValueType::Integer,
        Some(call("P2", vec![name("a"), name("b")])),
        if_then(
            binary(BinaryOperator::Greater, name("b"), literal(0)),
            call(
                "lex",
                vec![
                    name("a"),
                    binary(BinaryOperator::Subtract, name("b"), literal(1)),
                ],
            ),
            if_then(
                binary(BinaryOperator::Greater, name("a"), literal(0)),
                call(
                    "lex",
                    vec![
                        binary(BinaryOperator::Subtract, name("a"), literal(1)),
                        literal(9),
                    ],
                ),
                literal(0),
            ),
        ),
    );
    declarations(types, vec![lex])
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-8")]
#[test]
fn p09_intervals_come_only_from_declared_types_and_literal_guards() {
    let body = |body| {
        function(
            "f",
            &[("a", int_type(0, 3)), ("b", int_type(0, 3))],
            int_type(0, 9),
            None,
            body,
        )
    };
    let product = || binary(BinaryOperator::Multiply, name("a"), name("b"));
    let successor = || binary(BinaryOperator::Add, product(), literal(1));
    check(vec![body(product())]).unwrap();
    let range = |lower, upper| {
        (
            Obligation::Range {
                required: Box::new(ProvedInterval {
                    lower: Some(boxed(0)),
                    upper: Some(boxed(9)),
                }),
                proved: Box::new(ProvedInterval {
                    lower: Some(boxed(lower)),
                    upper: Some(boxed(upper)),
                }),
                operand: fsl_semantics::check::OperandText::default(),
            },
            "unproved-range",
        )
    };
    assert_eq!(unproved(check(vec![body(successor())])), range(1, 10));
    check(vec![body(if_then(
        binary(BinaryOperator::Less, name("a"), literal(3)),
        successor(),
        literal(0),
    ))])
    .unwrap();
    // FSpec FR-146 item 7: `a < b` records the difference bound `a - b <= -1`,
    // so `b - a` is `[1, 3]` and fits `Int[0, 9]`; under `a > b` the bound
    // `b - a <= -1` caps it at `[-3, -1]`, which does not.
    check(vec![body(if_then(
        binary(BinaryOperator::Less, name("a"), name("b")),
        binary(BinaryOperator::Subtract, name("b"), name("a")),
        literal(0),
    ))])
    .unwrap();
    assert_eq!(
        unproved(check(vec![body(if_then(
            binary(BinaryOperator::Greater, name("a"), name("b")),
            binary(BinaryOperator::Subtract, name("b"), name("a")),
            literal(0),
        ))])),
        range(-3, -1)
    );
    check(vec![body(binary(
        BinaryOperator::Add,
        Expression::negate(name("a")),
        literal(3),
    ))])
    .unwrap();

    check_quotient(vec![quotient(if_then(
        binary(BinaryOperator::Greater, name("b"), literal(0)),
        divide(),
        zero_quotient(),
    ))])
    .unwrap();
    assert_eq!(
        unproved(check_quotient(vec![quotient(if_then(
            binary(BinaryOperator::GreaterOrEqual, name("b"), name("a")),
            divide(),
            zero_quotient(),
        ))])),
        (Obligation::Nonzero, "unproved-nonzero")
    );
}

fn ieee_profile() -> fsl_semantics::value::AdmittedIeeeProfile {
    admit_ieee_profile(&[ieee_reference()], &[]).unwrap()
}

fn ieee_reference() -> DefinitionReference {
    DefinitionRole::IeeeProfile.reference()
}

fn object() -> ObjectReference {
    kernel::object_reference(
        crate::support::ids::universe_id(b"u1"),
        object_type("M::Obj"),
        kernel::object_id("o1").unwrap(),
    )
}

/// FR-094: the domain package declaring `M::Obj`, under [`object_type`]'s
/// fixed identity, whose declaration `check` keys `Reference<M::Obj>` by.
fn obj_model() -> fsl_semantics::check::AdmittedModel {
    crate::support::model::object_model("total-functions", "M::Obj", object_type("M::Obj"))
}

fn box_environment() -> TypeEnvironment {
    kernel::type_environment(
        [CompositeDeclaration::new(
            key("Box"),
            "Box",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "o",
                kernel::option_type(ValueType::Integer),
                Presence::Required,
            )]),
        )],
        [ObjectTypeDeclaration::new(
            object_type("M::Obj"),
            "Obj",
            vec![FieldDeclaration::new(
                "n",
                ValueType::Integer,
                Presence::Required,
            )],
        )],
    )
    .unwrap()
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-6")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-8")]
#[test]
fn p10_stable_paths_ieee_conversion_references_duplicates_and_node_limits() {
    let types = box_environment();
    let pick = || {
        function(
            "pick",
            &[("x", ValueType::Composite(key("Box")))],
            kernel::option_type(ValueType::Integer),
            None,
            field(name("x"), "o"),
        )
    };
    let package = |body: Expression| {
        {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = types_copy(&types);
            declarations.functions = vec![
                pick(),
                function(
                    "f",
                    &[
                        ("x", ValueType::Composite(key("Box"))),
                        ("f", ValueType::Float(FloatType::exact(IeeeWidth::Binary64))),
                        (
                            "ro",
                            kernel::option_type(ValueType::Reference(object_type("M::Obj"))),
                        ),
                    ],
                    ValueType::Integer,
                    None,
                    body,
                ),
            ];
            declarations.ieee_profile = Some(ieee_profile());
            declarations.models = vec![obj_model()];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
    };
    let guarded = |operand: &dyn Fn() -> Expression| {
        if_then(present(operand()), value(operand()), literal(0))
    };
    package(guarded(&|| field(name("x"), "o"))).unwrap();
    assert_eq!(
        unproved(package(guarded(&|| call("pick", vec![name("x")])))),
        (Obligation::Presence, "unproved-presence")
    );
    package(Expression::let_in(
        "y".to_owned(),
        call("pick", vec![name("x")]),
        guarded(&|| name("y")),
    ))
    .unwrap();

    let admitted = package(literal(0)).unwrap();
    let converted = admitted
        .check_expression(
            vec![(
                "f".to_owned(),
                ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
            )],
            &Expression::convert(
                crate::support::type_form::type_form(&quotient_type()),
                name("f"),
            ),
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap();
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [(object(), vec![("n", FieldValue::Present(int(7)))])],
            &[],
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap(),
    );
    // ADR-013 T-1 (FR-087): the S4 link step, over an empty
    // dependency closure -- this fixture declares no import. `converted`
    // above is checked against `admitted` (S3, `CheckedGraph`) directly;
    // evaluation needs the S4 `CheckedPackage` `admitted` links into.
    let admitted = CheckedPackage::link(admitted);
    let convert = |bits: u64| {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = admitted
            .evaluate(
                &converted,
                vec![Value::Float(IeeeValue::binary64(bits))],
                &objects,
                &mut ctx,
            )
            .unwrap();
        evaluated(evaluation)
    };
    let nan = convert(0x7FF8_0000_0000_0000);
    assert!(
        matches!(undefined(&nan), Some(Undefined::IeeeNotFinite)),
        "{nan:?}"
    );
    let twenty = convert(0x4034_0000_0000_0000);
    assert!(
        matches!(
            refused(&twenty),
            Some(Refusal::IeeeRationalOutOfDomain { .. })
        ),
        "{twenty:?}"
    );
    assert!(same_outcome(
        &convert(0x3FE0_0000_0000_0000),
        &Outcome::Completed(Value::Rational(
            kernel::rational(integer(1), integer(2)).unwrap()
        ))
    ));

    let dereference = package(if_then(
        present(name("ro")),
        field(Expression::deref(value(name("ro"))), "n"),
        literal(0),
    ))
    .unwrap();
    assert_eq!(dereference.dereferences("f").unwrap().len(), 1);
    let dereference_refusal =
        refusal(package(field(Expression::deref(name("ro")), "n")).map(|_| unreachable!()));
    let CheckCause::StateModel(owner) = &*dereference_refusal.cause else {
        panic!("StateModel ownership: {dereference_refusal:?}");
    };
    assert_eq!(owner.family(), FamilyKind::StateModel);
    assert!(matches!(
        &owner.cause,
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    ));

    let dup = || function("dup", &[], ValueType::Integer, None, literal(1));
    let duplicates = check(vec![dup(), dup()]).unwrap_err();
    assert_eq!(duplicates.len(), 2);
    for refusal in &duplicates {
        assert_eq!(refusal.cause.code().as_str(), "ambiguous_declaration");
        assert_eq!(refusal.cause.cause(), Some("ambiguous-name"));
        let CheckCause::AmbiguousName { loci, .. } = &*refusal.cause else {
            panic!("ambiguous-name");
        };
        assert_eq!(loci.len(), 2);
    }

    let limited = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![down()];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::new(4),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    let exhausted = refusal(limited);
    assert_eq!(exhausted.cause.code().as_str(), "stage_limit_exceeded");
    assert_eq!(exhausted.cause.cause(), Some("node-count-exceeded"));
    assert!(
        matches!(
            exhausted.cause.as_ref(),
            CheckCause::ResourceExhausted(ref exceeded)
                if exceeded.stage == CheckingStage::Typing
                    && exceeded.kind == CheckingLimitKind::Nodes
                    && exceeded.limit == 4
        ),
        "{:?}",
        exhausted
    );
}

/// PR #303 review round 3, finding F1: `CheckingLimits::new`'s own doc
/// ("at most `nodes` expression nodes per checked package") is a bound on
/// the whole package, not on any one declaration in it -- the move of
/// typing into `ValueFunctionFamily::check` briefly reset the `Typer` node
/// counter to zero for every declaration (`check::family::
/// check_declaration_body`), so two declarations that each individually fit
/// comfortably under a small `nodes` budget were both admitted even though
/// their combined node count exceeded it; a package of many small
/// declarations could exceed a caller's configured `nodes` budget without
/// limit. Fixed by threading the package's running node total through
/// `ValueDeclarations::nodes_used`/`CheckedDeclarationBody::nodes_used`
/// (ordinary `Ok` payloads, not a side channel) -- see
/// `check_declaration_body`'s own doc for the mechanism.
#[trace("TC-381", "FR-062-AC-11")]
#[test]
fn nodes_limit_is_enforced_across_the_whole_package_not_per_declaration() {
    fn small(name: &str) -> FunctionDeclaration {
        function(
            name,
            &[],
            ValueType::Integer,
            None,
            binary(BinaryOperator::Add, literal(1), literal(1)),
        )
    }

    // One such declaration, alone, fits comfortably under a budget of 4.
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![small("a")];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::new(4),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("one small declaration admits under a budget of 4");

    // Two declarations under a budget wide enough for both still admit --
    // the fix does not just refuse every multi-declaration package.
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![small("a"), small("b")];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::new(100),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("two small declarations admit under a generous package-wide budget");

    // The same two declarations, under the reviewer's own measured budget
    // (main refuses the second at exactly this limit; the PR before this
    // fix admitted both): combined, they exceed 4 nodes even though neither
    // does alone.
    let exhausted = refusal(
        {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.functions = vec![small("a"), small("b")];
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::new(4),
            &fsl_eval::value::S6aRewardEvaluator,
        ),
    );
    let CheckCause::ResourceExhausted(cause) = &*exhausted.cause else {
        panic!("typing node limit refusal: {exhausted:?}");
    };
    assert_eq!(cause.stage, CheckingStage::Typing);
    assert_eq!(cause.kind, CheckingLimitKind::Nodes);
    // The caller's own original configured limit (4), not a remaining or
    // partial figure: Typer's cap is never modified, only its counter start.
    assert_eq!(cause.limit, 4);
    assert_eq!(cause.actual, 5);
    assert!(cause.region.is_none());
}

/// PR #302 review finding 1: `CheckingLimits::with_input_bytes` is a real,
/// caller-configurable knob on the public entry point, not just the
/// `ValueFunctionFamily::check`-level mechanism `family_contract_tests`
/// exercises directly -- one byte of budget cannot afford even the
/// declaration's own package-identity/name/parameter preimage, so `check`
/// refuses through `PackageDeclarations::check` naming
/// `CheckingLimitKind::InputBytes`, and the unconfigured (unlimited)
/// default admits the identical package.
#[test]
fn p_input_bytes_limit_refuses_through_package_declarations_check() {
    let limited = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![down()];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default().with_input_bytes(1),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    let exhausted = refusal(limited);
    assert!(
        matches!(
            exhausted.cause.as_ref(),
            CheckCause::ResourceExhausted(ref exceeded)
                if exceeded.stage == CheckingStage::Typing
                    && exceeded.kind == CheckingLimitKind::InputBytes
                    && exceeded.limit == 1
        ),
        "{:?}",
        exhausted
    );
    assert_eq!(exhausted.cause.code().as_str(), "stage_limit_exceeded");
    assert_eq!(exhausted.cause.cause(), Some("input-bytes-exceeded"));

    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![down()];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unconfigured default is unlimited, so the same package admits");
}

/// `package.call(function, arguments)` on a context of `bounds`: the outcome
/// and the context's dispatch count.
fn invoke_under(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    bounds: &Bounds,
) -> (Outcome<Value>, u64) {
    let mut ctx = route::root(bounds);
    let evaluation = package
        .call(
            &name_of(function),
            arguments,
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap();
    (evaluated(evaluation), ctx.stop_record(None).steps)
}

/// Calls, orderings and rational arithmetic evaluate under the caller's
/// bounds: `down(2)` is 0 and `q(3, 2)` is 3/2; `q`'s arithmetic stops on an
/// integer-bit bound of 2, naming that bound; a skipped implication operand
/// is not evaluated, so `a > 0 ==> b > 0` with `a = -1` dispatches fewer
/// steps than with `a = 3`.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-5")]
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-6")]
#[test]
fn p11_evaluation_runs_calls_orderings_arithmetic_and_skips_operands_under_the_bounds() {
    let graph = check_quotient(vec![
        down(),
        quotient(if_then(
            binary(BinaryOperator::NotEqual, name("b"), literal(0)),
            divide(),
            zero_quotient(),
        )),
    ])
    .unwrap();
    // ADR-013 T-1 (FR-087): the S4 link step, over an empty
    // dependency closure -- this fixture declares no import.
    let package = CheckedPackage::link(graph);
    let objects = ObjectEnvironment::default();

    assert!(same_outcome(
        &invoke_under(&package, "down", vec![int(2)], &route::bounds()).0,
        &Outcome::Completed(int(0))
    ));
    let half = Value::Rational(kernel::rational(integer(3), integer(2)).unwrap());
    assert!(same_outcome(
        &invoke_under(&package, "q", vec![int(3), int(2)], &route::bounds()).0,
        &Outcome::Completed(half)
    ));
    let narrow = route::bounds_of(ValueLimits {
        integer_bits: 2,
        ..route::LIMITS
    });
    let (stopped, _) = invoke_under(&package, "q", vec![int(3), int(2)], &narrow);
    assert!(
        matches!(
            stopped,
            Outcome::Stopped(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 2,
                ..
            })
        ),
        "{stopped:?}"
    );

    let implication = binary(
        BinaryOperator::Implies,
        binary(BinaryOperator::Greater, name("a"), literal(0)),
        binary(BinaryOperator::Greater, name("b"), literal(0)),
    );
    let checked = package
        .checker_record()
        .check_expression(
            vec![
                ("a".to_owned(), ValueType::Integer),
                ("b".to_owned(), ValueType::Integer),
            ],
            &implication,
            None,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .unwrap();
    let steps = |a: i64| {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let evaluation = package
            .evaluate(&checked, vec![int(a), int(2)], &objects, &mut ctx)
            .unwrap();
        assert!(same_outcome(
            &evaluated(evaluation),
            &Outcome::Completed(Value::Boolean(true))
        ));
        ctx.stop_record(None).steps
    };
    let (evaluated_both, skipped) = (steps(3), steps(-1));
    assert!(
        skipped < evaluated_both,
        "the skipped operand takes no dispatch: {skipped} vs {evaluated_both}"
    );
}

/// One S6a result through `CheckedPackage::call`: the kernel outcome inside
/// `FamilyOutcome::Evaluated`, and the call's recorded location and losses.
/// Any other arm or an `Err` fails the test.
fn call_evaluated(
    package: &CheckedPackage,
    function: &str,
    arguments: Vec<Value>,
    bounds: &Bounds,
) -> (Outcome<Value>, Option<Location>, Vec<LocatedLoss>) {
    let mut ctx = route::root(bounds);
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                function,
                &crate::support::kernel::bounds(),
                &crate::support::kernel::storage(),
            )
            .unwrap(),
            arguments,
            &ObjectEnvironment::default(),
            &mut ctx,
        )
        .unwrap_or_else(|failure| panic!("{function}: expected Ok, got Err({failure:?})"));
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => (outcome, evaluation.location, evaluation.losses),
        FamilyOutcome::FamilyEvaluated(result) => {
            panic!("{function}: expected Evaluated, got FamilyEvaluated({result:?})")
        }
    }
}

/// TC-382 (FR-090-AC-1): S6a returns each kernel outcome of
/// `f(x: Float[binary64]): Rational[-9..9 / 1..9] = convert(x)` unchanged in
/// `FamilyOutcome::Evaluated`, through `CheckedPackage::call`, with the
/// location and losses the hook records. Each outcome is compared with a
/// fixed literal. A second function, a rounding decimal division, records a
/// loss, so `call` is shown to carry the hook's losses too.
#[trace("FR-090-AC-1", "TC-382")]
#[test]
fn s6a_returns_kernel_outcomes_unchanged_in_evaluated() {
    let decimal_target = ValueType::Decimal(
        DecimalType::from_bounds(
            integer(1),
            integer(10_000),
            2,
            2,
            RoundingMode::NearestEven,
            &kernel::bounds(),
            &kernel::storage(),
        )
        .unwrap()
        .unwrap(),
    );
    let package = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![
            function(
                "f",
                &[("x", ValueType::Float(FloatType::exact(IeeeWidth::Binary64)))],
                quotient_type(),
                None,
                Expression::convert(
                    crate::support::type_form::type_form(&quotient_type()),
                    name("x"),
                ),
            ),
            function(
                "divide",
                &[("p", type_copy(&decimal_target))],
                type_copy(&decimal_target),
                None,
                // The divisor is a nonzero `decimal(c, s)` literal: only such a
                // literal discharges a decimal divisor's obligation (FR-093
                // "Decimal constructors").
                binary(
                    BinaryOperator::Divide,
                    name("p"),
                    Expression::decimal(3_i64.into(), 0),
                ),
            ),
        ];
        declarations.ieee_profile = Some(ieee_profile());
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("convert(x) carries no definedness obligation, and the divisor is a nonzero literal");
    let package = CheckedPackage::link(package);
    let float = |bits: u64| vec![Value::Float(IeeeValue::binary64(bits))];

    let (half, location, losses) = call_evaluated(
        &package,
        "f",
        float(0x3FE0_0000_0000_0000),
        &route::bounds(),
    );
    assert!(
        same_outcome(
            &half,
            &Outcome::<Value>::Completed(Value::Rational(
                kernel::rational(integer(1), integer(2)).unwrap()
            ))
        ),
        "{half:?}"
    );
    assert_eq!(location, None);
    assert!(losses.is_empty());

    let (nan, location, losses) = call_evaluated(
        &package,
        "f",
        float(0x7FF8_0000_0000_0000),
        &route::bounds(),
    );
    assert!(
        matches!(undefined(&nan), Some(Undefined::IeeeNotFinite)),
        "{nan:?}"
    );
    assert!(location.is_some());
    assert!(losses.is_empty());

    let (twenty, location, losses) = call_evaluated(
        &package,
        "f",
        float(0x4034_0000_0000_0000),
        &route::bounds(),
    );
    assert!(
        matches!(
            refused(&twenty),
            Some(Refusal::IeeeRationalOutOfDomain { .. })
        ),
        "{twenty:?}"
    );
    assert!(location.is_some());
    assert!(losses.is_empty());

    // A value bound the conversion result exceeds is the kernel's stop,
    // returned unchanged inside `Evaluated` with its location.
    let (bounded, location, losses) = call_evaluated(
        &package,
        "f",
        float(0x3FE0_0000_0000_0000),
        &route::bounds_of(filament_exact::ValueLimits {
            integer_bits: 0,
            ..route::LIMITS
        }),
    );
    assert!(
        matches!(
            bounded,
            Outcome::Stopped(Stop::ValueLimit {
                limit: filament_exact::LimitKind::IntegerBits,
                bound: 0,
                ..
            })
        ),
        "an integer-bit bound of zero stops the conversion: {bounded:?}"
    );
    assert!(location.is_some());
    assert!(losses.is_empty());

    // A handle cancelled before the call stops it before admission: the
    // call failure carries the cause, and no value.
    let bounds = route::cancelled(CancelCause::Requested);
    let mut ctx = route::root(&bounds);
    let denied = package.call(
        &name_of("f"),
        float(0x3FE0_0000_0000_0000),
        &ObjectEnvironment::default(),
        &mut ctx,
    );
    assert!(
        matches!(
            denied,
            Err(filament_eval::CallFailure::Cancelled(
                CancelCause::Requested
            ))
        ),
        "a cancelled handle stops the call: {denied:?}"
    );

    let decimal = |coefficient: i64| Value::Decimal(kernel::decimal(integer(coefficient), 0));
    let (third, location, losses) =
        call_evaluated(&package, "divide", vec![decimal(1)], &route::bounds());
    assert!(
        same_outcome(
            &third,
            &Outcome::<Value>::Completed(Value::Decimal(kernel::decimal(integer(33), 2)))
        ),
        "{third:?}"
    );
    assert_eq!(location, None);
    assert_eq!(losses.len(), 1, "{losses:?}");
    assert!(
        matches!(losses[0].loss, ValueLoss::Decimal(_)),
        "{losses:?}"
    );
}
