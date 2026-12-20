// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-194 complete equality matrix over the real `value` boundary (FR-149).
//!
//! Every equality is type-checked from the operands' declared types by
//! `TypeEnvironment::check_equality` and then evaluated over completed values.
//! Unit and enum node keys come from an independent RFC 8785 canonicalizer;
//! composite and object-type keys are opaque producer-assigned fixture keys.
//! E20's source-order row and E26's `let`-bound rows run through the FR-146
//! expression checker and evaluator, as do the scalar operator rows.

use crate::cause_assertions;

use filament_checked::model::expression::ExpressionRecord;
use std::cell::Cell;
use std::num::NonZeroU64;
use std::sync::OnceLock;

use filament_eval::FamilyOutcome;
use filament_eval::{CallFailure, Evaluation, StopAtStep};
use filament_exact::EffectiveId;
use filament_exact::FloatType;
use filament_exact::NodeKey;
use filament_exact::{
    admit_text, compare_ieee, convert_ieee_width, DecimalType, IeeeComparison, IeeeExactLoss,
    IeeeFlag, IeeeValue, IeeeWidth, IllTyped, IllTypedCause, ObjectReference, Outcome, Presence,
    Quantity, Rational, Refusal, RoundingMode, Text, TextPayload, TextProfile, TextType, Undefined,
    UnitDomain, UnitId, UniverseId,
};
use filament_exact::{
    form_collection, CollectionType, FieldValue, OptionValue, RationalDomain, Value, ValueType,
};
use filament_exact::{
    Bounds, CancelCause, CardinalityBound, CollectionKind, Integer, IntegerInterval, SemanticStop,
    Stop, StorageBudget,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::{
    CheckedEquality, Component, CompositeDeclaration, CompositeShape, ConstructionCause,
    ConstructionError, ConstructionRefusal, EnvironmentError, EqualityCheckError, EqualityOperand,
    EqualityOperator, FieldDeclaration, FieldExpression, FieldRef, ObjectTypeDeclaration,
    TypeEnvironment,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use filament_semantic_value::loss::{LocatedLoss, ValueLoss};
use filament_semantic_value::object_closure::ObjectClosure;
use filament_semantic_value::quantity::UnitTable;
use fsl_eval::context::EvalContext;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::{BinaryOperator, Expression, FunctionDeclaration};
use fsl_package::CheckedPackage;
use fsl_semantics::check::{CheckCause, Obligation, PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::value::enumeration::{
    AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
};
use fsl_semantics::value::{
    admit_ieee_profile, admit_unit_graph, AdmittedIeeeProfile, DefinitionRole, DimensionPreimage,
    NodeOwner, OwnerSelection, OwnerSubject, UnitPreimage,
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::support::kernel::{self, bounds, built, storage};
use crate::support::route;

// ---- fixtures --------------------------------------------------------------

/// A copy of `value` under the roomy fixture limits.
fn copy(value: &Value) -> Value {
    built(value.checked_copy(&bounds(), &storage()))
}

/// A copy of `value_type` under the roomy fixture limits.
fn copy_type(value_type: &ValueType) -> ValueType {
    built(value_type.checked_copy(&bounds(), &storage()))
}

/// A copy of `table` under the roomy fixture limits.
fn copy_table(table: &UnitTable) -> UnitTable {
    built(table.checked_copy(&bounds(), &storage()))
}

/// Copies of `values` under the roomy fixture limits.
fn copies(values: &[&Value]) -> Vec<Value> {
    values.iter().map(|value| copy(value)).collect()
}

/// The environment over `composites` and `objects`.
fn environment(
    composites: impl IntoIterator<Item = CompositeDeclaration>,
    objects: impl IntoIterator<Item = ObjectTypeDeclaration>,
) -> Result<TypeEnvironment, EnvironmentError> {
    kernel::type_environment(composites, objects)
}

/// The refusal of a construction that refused rather than stopped.
fn construction_refusal(result: Result<Value, ConstructionError>) -> ConstructionRefusal {
    match result {
        Err(ConstructionError::Refused(refusal)) => refusal,
        other => panic!("a construction refusal, not {other:?}"),
    }
}

/// Record and tuple construction under the roomy fixture limits.
trait Construct {
    fn record_of(
        &self,
        declaration: NodeKey,
        fields: Vec<(&str, FieldValue)>,
    ) -> Result<Value, ConstructionError>;
    fn tuple_of(
        &self,
        declaration: NodeKey,
        positions: Vec<Value>,
    ) -> Result<Value, ConstructionError>;
}

impl Construct for TypeEnvironment {
    fn record_of(
        &self,
        declaration: NodeKey,
        fields: Vec<(&str, FieldValue)>,
    ) -> Result<Value, ConstructionError> {
        self.record(declaration, fields, &bounds(), &storage())
    }

    fn tuple_of(
        &self,
        declaration: NodeKey,
        positions: Vec<Value>,
    ) -> Result<Value, ConstructionError> {
        self.tuple(declaration, positions, &bounds(), &storage())
    }
}

/// The object closure of `objects` under `types` and the roomy fixture
/// limits.
fn closure<'n>(
    types: &TypeEnvironment,
    objects: impl IntoIterator<Item = (ObjectReference, Vec<(&'n str, FieldValue)>)>,
) -> ObjectClosure {
    ObjectClosure::new(types, objects, &[], &bounds(), &storage())
        .expect("the fixture objects close")
}

/// An opaque producer-assigned declaration key.
fn key(label: &str) -> NodeKey {
    crate::support::ids::node_key(label.as_bytes())
}

/// A model object type's effective-declaration identity (ADR-013 O-05): the
/// identity `Reference<T>` and `ObjectTypeDeclaration` carry.
fn object_type(label: &str) -> EffectiveId {
    crate::support::ids::effective_id(label.as_bytes())
}

fn owners() -> OwnerSelection {
    OwnerSelection::new([NodeOwner::Definition(OwnerSubject::new(
        "agent-ix",
        "example-model",
        "fixture",
    ))])
}

fn owner_json() -> serde_json::Value {
    json!({"kind": "definition", "authority": "agent-ix", "identity": "example-model",
        "package_name": "fixture"})
}

fn node_id(key: NodeKey) -> serde_json::Value {
    fsl_foundation::node_wire::node_key_to_json(&key, &bounds(), &storage())
        .expect("a fixture node key encodes")
}

fn dimension_preimage(preimage: serde_json::Value) -> DimensionPreimage {
    DimensionPreimage::from_json(preimage, &bounds(), &storage()).unwrap()
}

fn unit_preimage(preimage: serde_json::Value) -> UnitPreimage {
    UnitPreimage::from_json(preimage, &bounds(), &storage()).unwrap()
}

/// Three declared units by their kernel ids, and the table that resolves
/// them.
struct Units {
    m: UnitId,
    cm: UnitId,
    s: UnitId,
    table: UnitTable,
}

fn units() -> Units {
    let dimension = |name: &str| {
        json!({
            "version": "filament.dimension-node/v1",
            "owner": owner_json(),
            "qualified_declaration": ["Example", name],
            "terms": [],
        })
    };
    let unit = |name: &str, dimension: NodeKey, target: Option<NodeKey>, scale: &str| {
        json!({
            "version": "filament.unit-node/v1",
            "owner": owner_json(),
            "qualified_declaration": ["Example", name],
            "dimension_node_id": node_id(dimension),
            "target_unit_node_id": target.map_or(serde_json::Value::Null, node_id),
            "scale": {"numerator": "1", "denominator": scale},
            "offset": {"numerator": "0", "denominator": "1"},
        })
    };
    let dimension_key = |preimage: &serde_json::Value| {
        dimension_preimage(preimage.clone())
            .key(&bounds(), &storage())
            .unwrap()
    };
    let unit_key = |preimage: &serde_json::Value| {
        unit_preimage(preimage.clone())
            .key(&bounds(), &storage())
            .unwrap()
    };
    let length = dimension("Length");
    let time = dimension("Time");
    let (length_key, time_key) = (dimension_key(&length), dimension_key(&time));
    let m = unit("metre", length_key.clone(), None, "1");
    let m_key = unit_key(&m);
    let s = unit("second", time_key, None, "1");
    let cm = unit("centimetre", length_key, Some(m_key), "100");
    let keys = [unit_key(&m), unit_key(&cm), unit_key(&s)];
    let graph = admit_unit_graph(
        [length, time].into_iter().map(|preimage| {
            let key = dimension_key(&preimage);
            (dimension_preimage(preimage), key)
        }),
        [m, cm, s].into_iter().map(|preimage| {
            let key = unit_key(&preimage);
            (unit_preimage(preimage), key)
        }),
        &owners(),
        &bounds(),
        &storage(),
    )
    .unwrap();
    let declared = |key: NodeKey| graph.declared_unit_id(key).unwrap();
    Units {
        m: declared(keys[0].clone()),
        cm: declared(keys[1].clone()),
        s: declared(keys[2].clone()),
        table: built(UnitTable::declared(&graph, &bounds(), &storage())),
    }
}

fn enum_declaration(name: &str) -> AdmittedEnumDeclaration {
    let preimage = json!({
        "version": "filament.enum-declaration-node/v1",
        "owner": owner_json(),
        "qualified_declaration": ["Example", name],
        "ordered": false,
        "members": ["DONE", "READY"],
    });
    let parsed = EnumDeclarationPreimage::from_json(preimage, &bounds(), &storage()).unwrap();
    let key = parsed.key(&bounds(), &storage()).unwrap();
    AdmittedEnumDeclaration::admit(parsed, key, &owners(), &bounds(), &storage()).unwrap()
}

fn enum_value(
    declaration: &AdmittedEnumDeclaration,
    case: &str,
) -> filament_semantic_value::enumeration::EnumValue {
    let preimage = json!({
        "version": "filament.enum-member-node/v1",
        "declaration_node_id": node_id(declaration.key()),
        "case": case,
    });
    let parsed = EnumMemberPreimage::from_json(preimage, &bounds(), &storage()).unwrap();
    let key = parsed.key(&bounds(), &storage()).unwrap();
    declaration
        .admit_member(&parsed, key, &bounds(), &storage())
        .unwrap()
}

/// ADR-013 O-14/OQ-D: a bare kernel `Value::Enum` (`VariantId` and rank),
/// which `equal`'s `check`-then-`evaluate` path resolves back to its full
/// [`enum_value`] through the `Enum` schedule's own captured index
/// (`check_with_enums`).
fn member(declaration: &AdmittedEnumDeclaration, case: &str) -> Value {
    let member = enum_value(declaration, case);
    Value::Enum(kernel::enum_member(
        member.variant(),
        u32::try_from(member.position()).unwrap(),
    ))
}

/// The cancellation cause of a stopped call, or `None` when the call did
/// not stop on cancellation.
fn cancelled_by(evaluation: &Evaluation) -> Option<CancelCause> {
    match &evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { cause })) => Some(*cause),
        _ => None,
    }
}

#[test]
#[trace("TC-918", "FR-096-AC-19", "FR-090-AC-17", "FR-401-AC-9")]
fn real_public_enum_comparator_fault_retains_its_nested_ill_typed_cause() {
    use fsl_forms::{BuiltinType, TypeForm};
    use fsl_foundation::QualifiedName;
    use fsl_semantics::check::EnumBinding;
    let left_declaration = enum_declaration("Left");
    let right_declaration = enum_declaration("Right");
    let span = fsl_foundation::Span { start: 0, end: 0 };
    let source = Expression::binary(
        BinaryOperator::Equal,
        Expression::name("left"),
        Expression::name("right"),
    );
    for mixed_declarations in [true, false] {
        let left = enum_value(&left_declaration, "DONE");
        let right = enum_value(
            if mixed_declarations {
                &right_declaration
            } else {
                &left_declaration
            },
            "READY",
        );
        // Every declaration/member was canonically admitted above. Deliberately
        // violate only the checked binding's one-declaration member-list
        // prerequisite; the native comparator itself is not replaced.
        let binding = EnumBinding::new(
            "State".to_owned(),
            left_declaration.clone(),
            vec![left.clone(), right.clone()],
            &bounds(),
            &storage(),
        )
        .unwrap();
        let shape = ValueType::Enum(binding.shape());
        let declarations = {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.enums = vec![binding];
            declarations.functions = vec![FunctionDeclaration::new(
                "Compare",
                vec![
                    ("left".to_owned(), TypeForm::name("State", span)),
                    ("right".to_owned(), TypeForm::name("State", span)),
                ],
                TypeForm::builtin(BuiltinType::Boolean, span),
                None,
                source.clone(),
            )];
            declarations
        };
        let package = CheckedPackage::link(
            declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &fsl_eval::value::S6aRewardEvaluator,
                )
                .unwrap(),
        );
        let checked = package
            .checker_record()
            .check_expression(
                vec![
                    ("left".to_owned(), copy_type(&shape)),
                    ("right".to_owned(), shape),
                ],
                &source,
                None,
                CheckMode::Kernel,
                CheckingLimits::default(),
            )
            .unwrap();
        let arguments = || {
            vec![
                Value::Enum(kernel::enum_member(left.variant(), 0)),
                Value::Enum(kernel::enum_member(right.variant(), 1)),
            ]
        };
        let objects = ObjectEnvironment::default();
        let compare = QualifiedName::unqualified("Compare", &bounds(), &storage()).unwrap();
        for call in [false, true] {
            let invoke = |args: Vec<Value>, ctx: &mut EvalContext<'_>| {
                if call {
                    package.call(&compare, args, &objects, ctx)
                } else {
                    package.evaluate(&checked, args, &objects, ctx)
                }
            };
            let input_bounds = route::bounds();
            let mut input_ctx = route::root(&input_bounds);
            assert!(matches!(
                invoke(
                    vec![Value::Boolean(true), Value::Boolean(true)],
                    &mut input_ctx
                ),
                Err(CallFailure::Input(
                    filament_semantic_value::call::InputRefusal::WrongValueKind { .. }
                ))
            ));
            assert_eq!(
                input_ctx.stop_record(None).steps,
                0,
                "a refused input dispatches nothing"
            );
            let result = route::with_ctx(|ctx| invoke(arguments(), ctx));
            if mixed_declarations {
                // The bounded filament-eval delivers a broken body invariant as
                // the body failure `Fault`.
                let fault = match result {
                    Err(CallFailure::Body(body)) => match *body {
                        filament_eval::BodyFailure::Fault(fault) => fault,
                        other => panic!("a body invariant fault, not {other:?}"),
                    },
                    other => panic!("real scheduled comparator producer, not {other:?}"),
                };
                assert_eq!(fault.stage(), "S6a");
                assert_eq!(fault.invariant(), "checked-program-invariant");
                let Some(filament_exact::CheckedInvariantCause::ScheduledComparisonRefused {
                    cause,
                }) = fault.kernel_cause()
                else {
                    panic!("nested cause wrapper was lost");
                };
                assert_eq!(cause, IllTypedCause::DistinctEnumDeclarations);
                assert_eq!(
                    fault.category(),
                    filament_semantic_value::catalog::Category::InternalFailure
                );
                if call {
                    // A stop before the call's first dispatch stops the call
                    // before the faulting comparator runs; a handle cancelled
                    // before the call starts refuses the call at entry.
                    let stop_bounds = route::bounds();
                    let mut stopped = route::root(&stop_bounds).stopping_at(StopAtStep {
                        step: NonZeroU64::new(1).unwrap(),
                        cause: CancelCause::Requested,
                    });
                    let evaluation = invoke(arguments(), &mut stopped).unwrap();
                    assert_eq!(cancelled_by(&evaluation), Some(CancelCause::Requested));
                    for cause in [CancelCause::Requested, CancelCause::Deadline] {
                        let cancelled = route::cancelled(cause);
                        let mut ctx = route::root(&cancelled);
                        assert!(matches!(
                            invoke(arguments(), &mut ctx),
                            Err(CallFailure::Cancelled(observed)) if observed == cause
                        ));
                    }
                }
            } else {
                assert!(matches!(
                    result.unwrap().outcome,
                    FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false)))
                ));
            }
        }
    }
}

fn integer(value: i64) -> Integer {
    Integer::from(value)
}

fn int(value: i64) -> Value {
    Value::Integer(integer(value))
}

fn interval(lower: i64, upper: i64) -> IntegerInterval {
    kernel::interval(integer(lower), integer(upper)).unwrap()
}

fn int_type(lower: i64, upper: i64) -> ValueType {
    ValueType::Int(interval(lower, upper))
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    kernel::rational(integer(numerator), integer(denominator)).unwrap()
}

fn whole(value: i64) -> Rational {
    kernel::whole(integer(value))
}

fn rational(numerator: i64, denominator: i64) -> Value {
    Value::Rational(ratio(numerator, denominator))
}

fn rational_domain(numerator: IntegerInterval, denominator: IntegerInterval) -> RationalDomain {
    built(RationalDomain::construct(
        numerator,
        denominator,
        &bounds(),
        &storage(),
    ))
}

fn rational_type(n1: i64, n2: i64, d1: i64, d2: i64) -> ValueType {
    ValueType::Rational(rational_domain(interval(n1, n2), interval(d1, d2)))
}

fn decimal(coefficient: i64, scale: u32) -> Value {
    Value::Decimal(kernel::decimal(integer(coefficient), scale))
}

fn decimal_type(lower: i64, upper: i64, min_scale: u64, max_scale: u64) -> ValueType {
    decimal_type_mode(lower, upper, min_scale, max_scale, RoundingMode::Exact)
}

fn decimal_type_mode(
    lower: i64,
    upper: i64,
    min_scale: u64,
    max_scale: u64,
    mode: RoundingMode,
) -> ValueType {
    ValueType::Decimal(
        built(DecimalType::from_bounds(
            integer(lower),
            integer(upper),
            min_scale,
            max_scale,
            mode,
            &bounds(),
            &storage(),
        ))
        .unwrap(),
    )
}

fn text_type(profile: TextProfile) -> TextType {
    TextType::new(0, 16, profile).unwrap()
}

fn text(payload: &str, profile: TextProfile) -> Value {
    let payload = built(TextPayload::construct(payload, None, &bounds(), &storage()));
    let text: Text = admit_text(&payload, &text_type(profile), &bounds(), &storage())
        .completed()
        .unwrap();
    Value::Text(text)
}

fn bound(minimum: u64, maximum: u64) -> CardinalityBound {
    CardinalityBound::new(minimum, maximum).unwrap()
}

fn collection_type(kind: CollectionKind, element: ValueType, maximum: u64) -> CollectionType {
    CollectionType::new(kind, element, Some(bound(0, maximum)))
}

fn collection_value_type(collection_type: &CollectionType) -> ValueType {
    built(ValueType::collection(
        built(collection_type.checked_copy(&bounds(), &storage())),
        &bounds(),
        &storage(),
    ))
}

/// `value` boxed on the roomy fixture builder.
fn boxed<T>(value: T) -> filament_exact::StorageBox<T> {
    built(filament_exact::StorageBox::admitted(
        value,
        &bounds(),
        &storage(),
    ))
}

fn copy_interval(interval: &IntegerInterval) -> IntegerInterval {
    built(interval.checked_copy(&bounds(), &storage()))
}

fn option_type(payload: ValueType) -> ValueType {
    kernel::option_type(payload)
}

fn option_value(payload_type: &ValueType, payload: Option<Value>) -> Value {
    OptionValue::construct(copy_type(payload_type), payload, &bounds(), &storage())
        .completed()
        .expect("the fixture option builds")
}

/// A parameter value of `collection_type` holding `occurrences`.
fn collection(collection_type: &CollectionType, occurrences: Vec<Value>) -> Value {
    form_collection(collection_type, occurrences, &bounds(), &storage())
        .completed()
        .unwrap()
}

fn integers(values: &[i64]) -> Vec<Value> {
    values.iter().copied().map(int).collect()
}

fn typed(value_type: &ValueType) -> EqualityOperand {
    EqualityOperand::typed(copy_type(value_type))
}

/// The ill-typed refusal of an equality check that refused rather than
/// stopped.
fn ill_typed_check<T>(result: Result<T, EqualityCheckError>) -> Result<T, IllTyped> {
    result.map_err(|error| match error {
        EqualityCheckError::IllTyped(ill_typed) => ill_typed,
        EqualityCheckError::Stopped(stop) => panic!("the equality check stops: {stop:?}"),
    })
}

/// `left operator right` checked under the roomy fixture limits with an
/// empty enum index.
fn check_operands(
    env: &TypeEnvironment,
    operator: EqualityOperator,
    left: EqualityOperand,
    right: EqualityOperand,
) -> Result<CheckedEquality, IllTyped> {
    ill_typed_check(env.check_equality(
        operator,
        left,
        right,
        &EnumMemberIndex::default(),
        &bounds(),
        &storage(),
    ))
}

/// No test using this helper (or `equal`, built over it) exercises an `Enum`
/// schedule, so an empty index is correct for every one of them; `e07_...`
/// below builds its own real index with [`check_with_enums`] instead.
fn check(
    env: &TypeEnvironment,
    left: &ValueType,
    right: &ValueType,
) -> Result<CheckedEquality, IllTyped> {
    check_with_enums(env, left, right, &EnumMemberIndex::default())
}

fn check_with_enums(
    env: &TypeEnvironment,
    left: &ValueType,
    right: &ValueType,
    enum_members: &EnumMemberIndex,
) -> Result<CheckedEquality, IllTyped> {
    ill_typed_check(env.check_equality(
        EqualityOperator::Equal,
        typed(left),
        typed(right),
        enum_members,
        &bounds(),
        &storage(),
    ))
}

/// `checked` over `left` and `right` under the roomy fixture limits.
fn evaluate(
    checked: &CheckedEquality,
    env: &TypeEnvironment,
    left: &Value,
    right: &Value,
) -> Outcome<bool> {
    checked.evaluate(env, left, right, &bounds(), &storage())
}

/// `left = right` for parameters of the declared types, under the roomy
/// fixture limits.
fn equal(
    env: &TypeEnvironment,
    (left_type, left): (&ValueType, &Value),
    (right_type, right): (&ValueType, &Value),
) -> Result<Outcome<bool>, IllTyped> {
    check(env, left_type, right_type).map(|checked| evaluate(&checked, env, left, right))
}

fn is(expected: bool) -> Result<Outcome<bool>, IllTyped> {
    Ok(Outcome::Completed(expected))
}

fn ill_typed(cause: IllTypedCause) -> Result<Outcome<bool>, IllTyped> {
    Err(IllTyped { cause })
}

/// The fewest builder bytes `run` completes under, checking that one byte
/// fewer stops it on the storage bound; `None` when it needs none.
fn builder_threshold<T>(run: impl Fn(&StorageBudget) -> Outcome<T>) -> Option<u64> {
    let completes = |bytes: u64| match run(&route::builder(bytes)) {
        Outcome::Completed(_) => true,
        Outcome::Stopped(Stop::Physical(_)) => false,
        Outcome::Stopped(stop) => panic!("a storage stop, not {stop:?}"),
    };
    assert!(
        completes(1 << 24),
        "the run completes under a roomy builder"
    );
    if completes(0) {
        return None;
    }
    let (mut short, mut enough) = (0_u64, 1_u64 << 24);
    while enough - short > 1 {
        let middle = short + (enough - short) / 2;
        if completes(middle) {
            enough = middle;
        } else {
            short = middle;
        }
    }
    Some(enough)
}

/// Every value-kind row also compares its left operand with a disjoint kind.
fn assert_disjoint(env: &TypeEnvironment, left: &ValueType) {
    let disjoint = match left {
        ValueType::Boolean => ValueType::Integer,
        _ => ValueType::Boolean,
    };
    let mismatch = Err(IllTyped {
        cause: IllTypedCause::TypeMismatch,
    });
    assert_eq!(
        check(env, left, &disjoint).map(|_| ()),
        mismatch,
        "{left:?}"
    );
    assert_eq!(
        check(env, &disjoint, left).map(|_| ()),
        mismatch,
        "{left:?}"
    );
}

// ---- scalar rows -------------------------------------------------------------

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-1")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e01_boolean_identical_truth_value() {
    let env = TypeEnvironment::default();
    let b = ValueType::Boolean;
    let t = Value::Boolean(true);
    assert_eq!(equal(&env, (&b, &t), (&b, &Value::Boolean(true))), is(true));
    assert_eq!(
        equal(&env, (&b, &t), (&b, &Value::Boolean(false))),
        is(false)
    );
    assert_disjoint(&env, &b);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-3")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-5")]
#[test]
fn e02_integers_and_admitted_rational_conversion() {
    let env = TypeEnvironment::default();
    let i = ValueType::Integer;
    assert_eq!(equal(&env, (&i, &int(1)), (&i, &int(1))), is(true));
    assert_eq!(equal(&env, (&i, &int(1)), (&i, &int(2))), is(false));
    let (small, ratio) = (int_type(0, 2), rational_type(0, 2, 1, 1));
    let source = int(1);
    let converted = check_operands(
        &env,
        EqualityOperator::Equal,
        EqualityOperand::converted(copy_type(&small), copy_type(&ratio)),
        typed(&ratio),
    )
    .unwrap();
    assert_eq!(
        evaluate(&converted, &env, &source, &rational(1, 1)),
        Outcome::Completed(true)
    );
    assert!(matches!(&source, Value::Integer(value) if *value == integer(1)));
    assert_eq!(
        equal(&env, (&small, &source), (&ratio, &rational(1, 1))),
        ill_typed(IllTypedCause::TypeMismatch)
    );
    assert_disjoint(&env, &i);
    assert_disjoint(&env, &ratio);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-5")]
#[test]
fn e03_decimals_compare_mathematically_and_convert_without_mutation() {
    let env = TypeEnvironment::default();
    let d = decimal_type(0, 1000, 0, 2);
    let left = decimal(10, 1);
    assert_eq!(equal(&env, (&d, &left), (&d, &decimal(100, 2))), is(true));
    assert_eq!(equal(&env, (&d, &left), (&d, &decimal(11, 1))), is(false));
    let (source_type, target) = (decimal_type(0, 100, 0, 2), rational_type(0, 100, 1, 100));
    let converted = check_operands(
        &env,
        EqualityOperator::Equal,
        EqualityOperand::converted(source_type, copy_type(&target)),
        typed(&target),
    )
    .unwrap();
    let one = rational(1, 1);
    assert_eq!(
        converted.evaluate(&env, &left, &one, &bounds(), &storage()),
        Outcome::Completed(true)
    );
    let Value::Decimal(source) = &left else {
        panic!("the source stays a decimal");
    };
    assert_eq!(source.representation().coefficient(), &integer(10));
    assert_eq!(source.representation().scale(), 1);
    assert!(matches!(&one, Value::Rational(_)));
    assert_disjoint(&env, &d);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-3")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn e04_rational_with_denominator_above_one_has_no_decimal_equality_conversion() {
    let env = TypeEnvironment::default();
    let target = decimal_type_mode(0, 100, 2, 2, RoundingMode::NearestEven);
    assert_eq!(
        check_operands(
            &env,
            EqualityOperator::Equal,
            EqualityOperand::converted(rational_type(0, 1, 1, 3), copy_type(&target)),
            typed(&target)
        ),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-3")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-5")]
#[test]
fn e05_quantities_after_explicit_canonical_unit_conversion() {
    let units = units();
    let env = TypeEnvironment::default().with_units(copy_table(&units.table));
    let (metres, centimetres, seconds) = (
        ValueType::Quantity(units.m.clone()),
        ValueType::Quantity(units.cm.clone()),
        ValueType::Quantity(units.s.clone()),
    );
    let source = Quantity::new(whole(100), units.cm);
    let snapshot = built(source.checked_copy(&bounds(), &storage()));
    let one_metre = Value::Quantity(Quantity::new(whole(1), units.m));
    let converted = check_operands(
        &env,
        EqualityOperator::Equal,
        EqualityOperand::converted(copy_type(&centimetres), copy_type(&metres)),
        typed(&metres),
    )
    .unwrap();
    let source_value = Value::Quantity(built(source.checked_copy(&bounds(), &storage())));
    assert_eq!(
        evaluate(&converted, &env, &source_value, &one_metre),
        Outcome::Completed(true)
    );
    assert_eq!(source, snapshot);
    assert_eq!(
        equal(
            &env,
            (&centimetres, &Value::Quantity(source)),
            (&metres, &one_metre)
        ),
        ill_typed(IllTypedCause::DistinctUnits)
    );
    let one_second = Value::Quantity(Quantity::new(whole(1), units.s));
    assert_eq!(
        equal(&env, (&metres, &one_metre), (&seconds, &one_second)),
        ill_typed(IllTypedCause::IncompatibleDimensions)
    );
    assert_disjoint(&env, &metres);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e06_text_under_one_pinned_profile() {
    let env = TypeEnvironment::default();
    let nfc = ValueType::Text(text_type(TextProfile::Nfc));
    let binary = ValueType::Text(text_type(TextProfile::BinaryUtf8));
    let composed = text("\u{e9}", TextProfile::Nfc);
    assert_eq!(
        evaluate(
            &check(&env, &nfc, &nfc).unwrap(),
            &env,
            &composed,
            &text("e\u{301}", TextProfile::Nfc),
        ),
        Outcome::Completed(true)
    );
    assert_eq!(
        equal(
            &env,
            (&nfc, &text("a", TextProfile::Nfc)),
            (&nfc, &text("b", TextProfile::Nfc))
        ),
        is(false)
    );
    assert_eq!(
        equal(
            &env,
            (&nfc, &composed),
            (&binary, &text("\u{e9}", TextProfile::BinaryUtf8))
        ),
        ill_typed(IllTypedCause::DistinctTextProfiles)
    );
    assert_disjoint(&env, &nfc);
}

/// ADR-013 O-14: a bare kernel `Value::Enum` carries no declaration of its
/// own, so unlike every other `equal` call in this file, an enum comparison
/// needs a real `EnumMemberIndex` -- built here from a declaration's
/// admitted members into a shared index, exactly as
/// `check::check::enum_member_index` builds one from `scope.enums` in
/// production.
fn enum_shape(
    declaration: &AdmittedEnumDeclaration,
    cases: &[&str],
    index: &mut EnumMemberIndex,
) -> ValueType {
    let variants: Vec<_> = cases
        .iter()
        .map(|case| {
            let member = enum_value(declaration, case);
            let variant = member.variant();
            index
                .record(member, &bounds(), &storage())
                .expect("the fixture index records the member");
            variant
        })
        .collect();
    ValueType::Enum(built(filament_exact::EnumShape::construct(
        declaration.declaration().is_ordered(),
        variants,
        &bounds(),
        &storage(),
    )))
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-3")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e07_enumerations_by_declaration_node_and_case() {
    let env = TypeEnvironment::default();
    let (a, b) = (enum_declaration("EnumA"), enum_declaration("EnumB"));
    let mut index = EnumMemberIndex::default();
    let a_type = enum_shape(&a, &["DONE", "READY"], &mut index);
    let b_type = enum_shape(&b, &["DONE", "READY"], &mut index);
    let equal_enum =
        |left_type: &ValueType, left: &Value, right_type: &ValueType, right: &Value| {
            check_with_enums(&env, left_type, right_type, &index)
                .map(|checked| checked.evaluate(&env, left, right, &bounds(), &storage()))
        };
    let ready = member(&a, "READY");
    assert_eq!(
        equal_enum(&a_type, &ready, &a_type, &member(&a, "READY")),
        is(true)
    );
    assert_eq!(
        equal_enum(&a_type, &ready, &a_type, &member(&a, "DONE")),
        is(false)
    );
    assert_eq!(
        equal_enum(&a_type, &ready, &b_type, &member(&b, "READY")),
        ill_typed(IllTypedCause::DistinctEnumDeclarations)
    );
    assert_disjoint(&env, &a_type);
}

// ---- presence, composite and collection rows -------------------------------

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-6")]
#[test]
fn e08_options_compare_state_then_payload() {
    let env = TypeEnvironment::default();
    let option = option_type(ValueType::Integer);
    let none = || option_value(&ValueType::Integer, None);
    let present = |value| option_value(&ValueType::Integer, Some(int(value)));
    let eq = |left: &Value, right: &Value| equal(&env, (&option, left), (&option, right));
    assert_eq!(eq(&none(), &none()), is(true));
    assert_eq!(eq(&present(1), &present(1)), is(true));
    assert_eq!(eq(&none(), &present(1)), is(false));
    let rational_option = option_type(ValueType::Rational(rational_domain(
        interval(0, 2),
        interval(1, 1),
    )));
    assert_eq!(
        check(&env, &option, &rational_option),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
    assert_disjoint(&env, &option);
}

fn holder_environment() -> TypeEnvironment {
    environment(
        [CompositeDeclaration::new(
            key("Holder"),
            "Holder",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "value",
                ValueType::Integer,
                Presence::Optional,
            )]),
        )],
        [],
    )
    .unwrap()
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-6")]
#[test]
fn e09_absence_and_null_stay_distinct() {
    let env = holder_environment();
    let holder_type = ValueType::Composite(key("Holder"));
    let holder = |state| {
        env.record_of(key("Holder"), vec![("value", state)])
            .unwrap()
    };
    let eq = |left: &Value, right: &Value| equal(&env, (&holder_type, left), (&holder_type, right));
    let null = holder(FieldValue::Null);
    assert_eq!(eq(&null, &holder(FieldValue::Null)), is(true));
    assert_eq!(
        eq(&holder(FieldValue::Absent), &holder(FieldValue::Absent)),
        is(true)
    );
    assert_eq!(eq(&holder(FieldValue::Absent), &null), is(false));
    assert_eq!(eq(&holder(FieldValue::Present(int(1))), &null), is(false));
    assert_eq!(
        eq(
            &holder(FieldValue::Present(int(1))),
            &holder(FieldValue::Present(int(1)))
        ),
        is(true)
    );
    assert_disjoint(&env, &holder_type);
}

fn record_environment() -> TypeEnvironment {
    let inner = CompositeShape::Record(vec![FieldDeclaration::new(
        "v",
        ValueType::Integer,
        Presence::Required,
    )]);
    let outer = || {
        CompositeShape::Record(vec![
            FieldDeclaration::new("id", ValueType::Integer, Presence::Required),
            FieldDeclaration::new(
                "inner",
                ValueType::Composite(key("Inner")),
                Presence::Required,
            ),
        ])
    };
    let pair = || CompositeShape::Tuple(vec![ValueType::Integer, ValueType::Boolean]);
    environment(
        [
            CompositeDeclaration::new(key("Inner"), "Inner", inner),
            CompositeDeclaration::new(key("record-A"), "RecordA", outer()),
            CompositeDeclaration::new(key("record-B"), "RecordB", outer()),
            CompositeDeclaration::new(key("tuple-A"), "TupleA", pair()),
            CompositeDeclaration::new(key("tuple-B"), "TupleB", pair()),
        ],
        [],
    )
    .unwrap()
}

fn nested(env: &TypeEnvironment, declaration: &str, id: i64, v: i64) -> Value {
    let inner = env
        .record_of(key("Inner"), vec![("v", FieldValue::Present(int(v)))])
        .unwrap();
    env.record_of(
        key(declaration),
        vec![
            ("id", FieldValue::Present(int(id))),
            ("inner", FieldValue::Present(inner)),
        ],
    )
    .unwrap()
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-2")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e10_records_compare_structurally_within_one_declaration() {
    let env = record_environment();
    let (a, b) = (
        ValueType::Composite(key("record-A")),
        ValueType::Composite(key("record-B")),
    );
    let left = nested(&env, "record-A", 1, 2);
    assert_eq!(
        equal(&env, (&a, &left), (&a, &nested(&env, "record-A", 1, 2))),
        is(true)
    );
    assert_eq!(
        equal(&env, (&a, &left), (&a, &nested(&env, "record-A", 1, 3))),
        is(false)
    );
    assert_eq!(
        equal(&env, (&a, &left), (&b, &nested(&env, "record-B", 1, 2))),
        ill_typed(IllTypedCause::TypeMismatch)
    );
    assert_disjoint(&env, &a);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e11_tuples_compare_positionally_within_one_declaration() {
    let env = record_environment();
    let (a, b) = (
        ValueType::Composite(key("tuple-A")),
        ValueType::Composite(key("tuple-B")),
    );
    let tuple = |declaration: &str, first, second| {
        env.tuple_of(key(declaration), vec![int(first), Value::Boolean(second)])
            .unwrap()
    };
    let left = tuple("tuple-A", 1, true);
    assert_eq!(
        equal(&env, (&a, &left), (&a, &tuple("tuple-A", 1, true))),
        is(true)
    );
    assert_eq!(
        equal(&env, (&a, &left), (&a, &tuple("tuple-A", 1, false))),
        is(false)
    );
    assert_eq!(
        equal(&env, (&a, &left), (&b, &tuple("tuple-B", 1, true))),
        ill_typed(IllTypedCause::TypeMismatch)
    );
    assert_disjoint(&env, &a);
}

/// Equal, unequal and wrong-kind mutations of one collection row.
fn collection_row(kind: CollectionKind, left: &[i64], equal_to: &[&[i64]], unequal_to: &[&[i64]]) {
    let env = TypeEnvironment::default();
    let declared = collection_type(kind, ValueType::Integer, 3);
    let value_type = collection_value_type(&declared);
    let left = collection(&declared, integers(left));
    for (rights, expected) in [(equal_to, true), (unequal_to, false)] {
        for right in rights {
            let right = collection(&declared, integers(right));
            assert_eq!(
                equal(&env, (&value_type, &left), (&value_type, &right)),
                is(expected),
                "{kind:?} {right:?}"
            );
        }
    }
    for other in CollectionKind::ALL
        .into_iter()
        .filter(|other| *other != kind)
    {
        let other = collection_value_type(&collection_type(other, ValueType::Integer, 3));
        assert_eq!(
            check(&env, &value_type, &other),
            Err(IllTyped {
                cause: IllTypedCause::TypeMismatch
            })
        );
    }
    let rationals = collection_value_type(&collection_type(kind, rational_type(0, 2, 1, 1), 3));
    assert_eq!(
        check(&env, &value_type, &rationals),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
    assert_disjoint(&env, &value_type);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e12_sequences_compare_by_index() {
    collection_row(
        CollectionKind::Sequence,
        &[1, 2],
        &[&[1, 2]],
        &[&[2, 1], &[1, 2, 2]],
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-8")]
#[test]
fn e13_sets_ignore_insertion_order() {
    collection_row(
        CollectionKind::Set,
        &[1, 2],
        &[&[2, 1], &[2, 1, 2]],
        &[&[1, 3]],
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-8")]
#[test]
fn e14_bags_compare_multiplicity() {
    collection_row(
        CollectionKind::Bag,
        &[1, 1, 2],
        &[&[2, 1, 1]],
        &[&[1, 2, 2], &[1, 2]],
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e15_ordered_sets_normalize_to_first_occurrence() {
    collection_row(
        CollectionKind::OrderedSet,
        &[1, 2, 1],
        &[&[1, 2]],
        &[&[2, 1]],
    );
}

fn object_environment() -> TypeEnvironment {
    environment(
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
            vec![FieldDeclaration::new(
                "balance",
                ValueType::Integer,
                Presence::Required,
            )],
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

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-2")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-11")]
#[test]
fn e16_references_compare_identity_triple_only() {
    let env = object_environment();
    let state = |balance| vec![("balance", FieldValue::Present(int(balance)))];
    let a = reference("u1", "a");
    let before = closure(&env, [(a.clone(), state(1))]);
    let after = closure(
        &env,
        [(a.clone(), state(2)), (reference("u1", "b"), state(1))],
    );
    let balance = |objects: &ObjectClosure| match objects.attribute(
        &env,
        &a,
        &FieldRef::new(object_type("M::Obj"), "balance"),
    ) {
        Some(FieldValue::Present(Value::Integer(value))) => {
            built(value.checked_copy(&bounds(), &storage()))
        }
        other => panic!("balance is a present integer, not {other:?}"),
    };
    assert_ne!(balance(&before), balance(&after));
    let r = ValueType::Reference(object_type("M::Obj"));
    let left = Value::Reference(a.clone());
    assert_eq!(
        equal(&env, (&r, &left), (&r, &Value::Reference(a))),
        is(true)
    );
    assert_eq!(
        equal(
            &env,
            (&r, &left),
            (&r, &Value::Reference(reference("u1", "b")))
        ),
        is(false)
    );
    assert_eq!(
        evaluate(
            &check(&env, &r, &r).unwrap(),
            &env,
            &left,
            &Value::Reference(reference("u2", "a")),
        ),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::ForeignReference {
                required: universe_id("u1"),
                supplied: universe_id("u2"),
            }
        )))
    );
    assert_eq!(
        Refusal::ForeignReference {
            required: universe_id("u1"),
            supplied: universe_id("u2"),
        }
        .code(),
        Some("foreign_reference")
    );
    assert_disjoint(&env, &r);
}

/// `M::Animal`, `M::Dog` (a subtype of `Animal`) and the unrelated `M::Rock`.
fn animal_environment() -> TypeEnvironment {
    environment(
        [],
        [
            ObjectTypeDeclaration::new(object_type("M::Animal"), "Animal", vec![]),
            ObjectTypeDeclaration::new(object_type("M::Dog"), "Dog", vec![])
                .with_supertypes(vec![object_type("M::Animal")]),
            ObjectTypeDeclaration::new(object_type("M::Cat"), "Cat", vec![])
                .with_supertypes(vec![object_type("M::Animal")]),
            ObjectTypeDeclaration::new(object_type("M::Rock"), "Rock", vec![]),
        ],
    )
    .unwrap()
}

/// TC-198 L08: `Reference<Animal>` and `Reference<Dog>`
/// admit `=` in either operand order, because `Dog` conforms to `Animal`.
/// The comparison is still the identity triple: the same `Dog` object on
/// both sides is `true`, another object is `false`.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-6")]
#[trace("FSpec-TC-198", "FSpec-FR-153-AC-6", "FSpec-FR-149-AC-12")]
#[test]
fn e16a_references_admit_a_conforming_upcast_in_either_order() {
    let env = animal_environment();
    let (animal, dog) = (
        ValueType::Reference(object_type("M::Animal")),
        ValueType::Reference(object_type("M::Dog")),
    );
    let rex = |identity: &str| {
        Value::Reference(kernel::object_reference(
            universe_id("u1"),
            object_type("M::Dog"),
            kernel::object_id(identity).unwrap(),
        ))
    };
    assert_eq!(
        equal(&env, (&animal, &rex("rex")), (&dog, &rex("rex"))),
        is(true)
    );
    assert_eq!(
        equal(&env, (&dog, &rex("rex")), (&animal, &rex("rex"))),
        is(true)
    );
    assert_eq!(
        equal(&env, (&animal, &rex("rex")), (&dog, &rex("fido"))),
        is(false)
    );
    // The upcast row is not a conversion: the checked comparison of the
    // two reference types compares the identity triple directly.
    let checked = check(&env, &animal, &dog).unwrap();
    assert_eq!(
        evaluate(&checked, &env, &rex("rex"), &rex("rex")),
        Outcome::Completed(true)
    );
}

/// TC-198 L08's adverse case: two object-reference types
/// with no generalization relation between them still refuse `=` at check
/// time, `ill_typed`/`type-mismatch`, in either order; siblings under one
/// supertype are no more related than unrelated roots.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-6", "FSpec-FR-149-AC-12")]
#[test]
fn e16b_references_to_unrelated_object_types_refuse() {
    let env = animal_environment();
    let (dog, cat, rock) = (
        ValueType::Reference(object_type("M::Dog")),
        ValueType::Reference(object_type("M::Cat")),
        ValueType::Reference(object_type("M::Rock")),
    );
    for (left, right) in [(&dog, &rock), (&rock, &dog), (&dog, &cat), (&cat, &dog)] {
        assert_eq!(
            check(&env, left, right).map(|_| ()),
            Err(IllTyped {
                cause: IllTypedCause::TypeMismatch
            }),
            "{left:?} = {right:?}"
        );
    }
}

// ---- IEEE rows -------------------------------------------------------------

fn profile() -> &'static AdmittedIeeeProfile {
    static PROFILE: OnceLock<AdmittedIeeeProfile> = OnceLock::new();
    PROFILE.get_or_init(|| {
        admit_ieee_profile(&[DefinitionRole::IeeeProfile.reference()], &[]).unwrap()
    })
}

/// Numeric equality, total-order equivalence (both directions) and bit
/// identity.
fn ieee_relations(left: IeeeValue, right: IeeeValue) -> [bool; 3] {
    let compare = |comparison, a, b| {
        compare_ieee(comparison, a, b, &bounds(), &storage())
            .unwrap()
            .completed()
            .unwrap()
    };
    [
        compare(IeeeComparison::NumericEqual, left, right),
        compare(IeeeComparison::TotalOrder, left, right)
            && compare(IeeeComparison::TotalOrder, right, left),
        compare(IeeeComparison::BitIdentical, left, right),
    ]
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-1")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e17_signed_zeros_under_each_selected_ieee_relation() {
    let (positive, negative) = (IeeeValue::binary32(0), IeeeValue::binary32(0x8000_0000));
    assert_eq!(ieee_relations(positive, negative), [true, false, false]);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-1")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-4")]
#[test]
fn e18_quiet_nan_under_each_selected_ieee_relation() {
    let nan = IeeeValue::binary32(0x7fc0_0001);
    assert_eq!(ieee_relations(nan, nan), [false, true, true]);
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-3")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-5")]
#[test]
fn e19_ieee_widths_need_explicit_conversion() {
    let narrow = IeeeValue::binary32(0x3f80_0000);
    let wide = IeeeValue::binary64(0x3ff0_0000_0000_0000);
    assert_eq!(
        compare_ieee(
            IeeeComparison::NumericEqual,
            narrow,
            wide,
            &bounds(),
            &storage()
        ),
        Err(IllTyped {
            cause: IllTypedCause::DistinctIeeeWidths
        })
    );
    let converted = convert_ieee_width(
        narrow,
        IeeeWidth::Binary64,
        RoundingMode::Exact,
        &bounds(),
        &storage(),
    )
    .completed()
    .unwrap()
    .value();
    assert!(ieee_relations(converted, wide)[0]);
    assert_eq!(narrow.width(), IeeeWidth::Binary32);
    assert_eq!(wide.width(), IeeeWidth::Binary64);
}

// ---- dispositions and accounting -------------------------------------------

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-7")]
#[test]
fn e20_nested_construction_dispositions_propagate_in_declaration_order() {
    let env = record_environment();
    let invariant = || {
        Stop::Semantic(SemanticStop::Refused(Refusal::CheckedInvariant {
            cause: filament_exact::CheckedInvariantCause::DeferredResultNotAdmitted,
        }))
    };
    let stopped: [Stop; 3] = [
        Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero)),
        Stop::Semantic(SemanticStop::Refused(Refusal::ForeignReference {
            required: universe_id("u1"),
            supplied: universe_id("u2"),
        })),
        Stop::Cancelled {
            cause: CancelCause::Requested,
        },
    ];
    for nested in stopped {
        let inner_ran = Cell::new(false);
        let outer = env
            .evaluate_record(
                key("record-A"),
                vec![
                    (
                        "inner",
                        FieldExpression::Evaluate(Box::new(|bounds: &Bounds| {
                            inner_ran.set(true);
                            env.evaluate_record(
                                key("Inner"),
                                vec![(
                                    "v",
                                    FieldExpression::Evaluate(Box::new(|_: &Bounds| {
                                        Outcome::Stopped(nested.clone())
                                    })),
                                )],
                                bounds,
                                &storage(),
                            )
                            .unwrap()
                        })),
                    ),
                    (
                        "id",
                        FieldExpression::Evaluate(Box::new(|_: &Bounds| {
                            Outcome::Stopped(invariant())
                        })),
                    ),
                ],
                &bounds(),
                &storage(),
            )
            .unwrap();
        // `id` is declared first, so its refusal wins and `inner` never runs.
        assert!(matches!(outer, Outcome::Stopped(stop) if stop == invariant()));
        assert!(!inner_ran.get());
        let only_inner = env
            .evaluate_record(
                key("record-A"),
                vec![
                    (
                        "inner",
                        FieldExpression::Evaluate(Box::new(|bounds: &Bounds| {
                            env.evaluate_record(
                                key("Inner"),
                                vec![(
                                    "v",
                                    FieldExpression::Evaluate(Box::new(|_: &Bounds| {
                                        Outcome::Stopped(nested.clone())
                                    })),
                                )],
                                bounds,
                                &storage(),
                            )
                            .unwrap()
                        })),
                    ),
                    (
                        "id",
                        FieldExpression::Evaluate(Box::new(|_: &Bounds| {
                            Outcome::Completed(int(1))
                        })),
                    ),
                ],
                &bounds(),
                &storage(),
            )
            .unwrap();
        assert!(matches!(only_inner, Outcome::Stopped(stop) if stop == nested));
    }
}

fn list_environment() -> TypeEnvironment {
    environment(
        [CompositeDeclaration::new(
            key("List"),
            "List",
            CompositeShape::Record(vec![
                FieldDeclaration::new("head", ValueType::Integer, Presence::Required),
                FieldDeclaration::new(
                    "tail",
                    ValueType::Composite(key("List")),
                    Presence::Optional,
                ),
            ]),
        )],
        [],
    )
    .unwrap()
}

/// `[from..=8]` ending in `tail`, or an absent tail.
fn list_onto(env: &TypeEnvironment, from: i64, tail: Option<Value>) -> Value {
    (from..=8)
        .rev()
        .fold(tail, |tail, head| {
            let tail = tail.map_or(FieldValue::Absent, FieldValue::Present);
            Some(
                env.record_of(
                    key("List"),
                    vec![("head", FieldValue::Present(int(head))), ("tail", tail)],
                )
                .unwrap(),
            )
        })
        .unwrap()
}

fn e21_operands(env: &TypeEnvironment) -> [(Value, Value); 2] {
    let duplicated = (list_onto(env, 1, None), list_onto(env, 1, None));
    let shared_tail = list_onto(env, 5, None);
    let prefix = |tail: &Value| {
        (1..=4).rev().fold(copy(tail), |tail, head| {
            env.record_of(
                key("List"),
                vec![
                    ("head", FieldValue::Present(int(head))),
                    ("tail", FieldValue::Present(tail)),
                ],
            )
            .unwrap()
        })
    };
    [duplicated, (prefix(&shared_tail), prefix(&shared_tail))]
}

/// The duplicated and the shared-tail lists compare equal; the comparison
/// stops on a cancelled handle and, when it needs builder storage, on one
/// byte less than it needs.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-7")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-11")]
#[test]
fn e21_duplicated_and_shared_lists_compare_equal_and_stop_on_their_bounds() {
    let env = list_environment();
    let list = ValueType::Composite(key("List"));
    let checked = check(&env, &list, &list).unwrap();
    for (left, right) in e21_operands(&env) {
        assert_eq!(built(left.occ(&bounds(), &storage())), integer(16));
        assert_eq!(
            evaluate(&checked, &env, &left, &right),
            Outcome::Completed(true)
        );
        builder_threshold(|builder| checked.evaluate(&env, &left, &right, &bounds(), builder));
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            assert_eq!(
                checked.evaluate(&env, &left, &right, &route::cancelled(cause), &storage()),
                Outcome::Stopped(Stop::Cancelled { cause })
            );
        }
    }
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-8")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-11")]
#[test]
fn e22_sets_and_bags_match_reference_holders_by_key_rank() {
    let env = object_environment();
    let holder_type = ValueType::Composite(key("Holder"));
    let holder = |name: &str| {
        env.record_of(
            key("Holder"),
            vec![(
                "r",
                FieldValue::Present(Value::Reference(reference("u1", name))),
            )],
        )
        .unwrap()
    };
    let (h1, h2, h3) = (holder("h1"), holder("h2"), holder("h3"));
    let run = |value_type: &ValueType, left: &Value, right: &Value| {
        evaluate(
            &check(&env, value_type, value_type).unwrap(),
            &env,
            left,
            right,
        )
    };
    let set_type = collection_type(CollectionKind::Set, copy_type(&holder_type), 2);
    let set_value_type = collection_value_type(&set_type);
    let set = |members: &[&Value]| collection(&set_type, copies(members));
    let left = set(&[&h1, &h2]);
    for (right, expected) in [
        (set(&[&h2, &h1]), true),
        (set(&[&h1, &h2]), true),
        (set(&[&h1, &h3]), false),
    ] {
        assert_eq!(
            run(&set_value_type, &left, &right),
            Outcome::Completed(expected)
        );
        assert_eq!(
            run(&set_value_type, &right, &left),
            Outcome::Completed(expected)
        );
    }
    assert_eq!(
        run(&set_value_type, &left, &set(&[&h1])),
        Outcome::Completed(false)
    );
    let bag_type = collection_type(CollectionKind::Bag, holder_type, 3);
    let bag_value_type = collection_value_type(&bag_type);
    let bag = |members: &[&Value]| collection(&bag_type, copies(members));
    let left = bag(&[&h1, &h1, &h2]);
    for (right, expected) in [
        (bag(&[&h2, &h1, &h1]), true),
        (bag(&[&h1, &h2, &h1]), true),
        (bag(&[&h1, &h2, &h2]), false),
        (bag(&[&h2, &h2, &h2]), false),
    ] {
        assert_eq!(
            run(&bag_value_type, &left, &right),
            Outcome::Completed(expected)
        );
        assert_eq!(
            run(&bag_value_type, &right, &left),
            Outcome::Completed(expected)
        );
    }
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-7")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-11")]
#[test]
fn e24_quantity_leaf_records_compare_equal() {
    let units = units();
    let env = environment(
        [CompositeDeclaration::new(
            key("Length"),
            "Length",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "d",
                ValueType::Quantity(units.cm.clone()),
                Presence::Required,
            )]),
        )],
        [],
    )
    .unwrap();
    let length = ValueType::Composite(key("Length"));
    let record = || {
        let d = Quantity::new(whole(1), units.cm.clone());
        env.record_of(
            key("Length"),
            vec![("d", FieldValue::Present(Value::Quantity(d)))],
        )
        .unwrap()
    };
    let checked = check(&env, &length, &length).unwrap();
    assert_eq!(
        evaluate(&checked, &env, &record(), &record()),
        Outcome::Completed(true)
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-9")]
#[test]
fn e25_top_level_scalar_and_reference_equality_is_a_one_pair_plan() {
    let env = object_environment();
    let decimal_type = decimal_type(0, 100, 1, 2);
    let reference_type = ValueType::Reference(object_type("M::Obj"));
    let a = Value::Reference(reference("u1", "a"));
    let rows: [(EqualityOperator, &ValueType, Value, Value, bool); 4] = [
        (
            EqualityOperator::Equal,
            &ValueType::Boolean,
            Value::Boolean(true),
            Value::Boolean(true),
            true,
        ),
        (
            EqualityOperator::NotEqual,
            &ValueType::Integer,
            int(7),
            int(7),
            false,
        ),
        (
            EqualityOperator::Equal,
            &decimal_type,
            decimal(10, 1),
            decimal(100, 2),
            true,
        ),
        (EqualityOperator::Equal, &reference_type, copy(&a), a, true),
    ];
    for (operator, value_type, left, right, expected) in rows {
        let checked = check_operands(&env, operator, typed(value_type), typed(value_type)).unwrap();
        assert_eq!(
            evaluate(&checked, &env, &left, &right),
            Outcome::Completed(expected)
        );
    }
}

fn native_uuid(text: &str) -> Value {
    Value::Uuid(filament_exact::Uuid::from_canonical_text(text).expect("a canonical UUID"))
}

fn native_timestamp(text: &str) -> Value {
    Value::Timestamp(
        filament_exact::Timestamp::from_canonical_text(text, &bounds(), &storage())
            .expect("a canonical Timestamp"),
    )
}

/// The key relation of two values under the roomy fixture limits.
fn keys(left: &Value, right: &Value) -> Option<std::cmp::Ordering> {
    built(filament_exact::compare_keys(
        left,
        right,
        &bounds(),
        &storage(),
    ))
}

const NATIVE_UUID: &str = "00112233-4455-6677-8899-aabbccddeeff";
const NATIVE_UUID_LAST_DIGIT_E: &str = "00112233-4455-6677-8899-aabbccddeefe";

/// FR-149-AC-14: independently admitted UUID values of one payload compare
/// equal and have equal keys, changing the final digit compares unequal;
/// Timestamp `0` equals `0` and not `1`; each comparison is one terminal pair
/// under the existing equality schedule.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-14")]
#[test]
fn e30_uuid_and_timestamp_compare_by_payload_as_one_terminal_pair() {
    let env = TypeEnvironment::default();
    let rows = [
        (
            ValueType::Uuid,
            native_uuid(NATIVE_UUID),
            native_uuid(NATIVE_UUID),
            true,
        ),
        (
            ValueType::Uuid,
            native_uuid(NATIVE_UUID),
            native_uuid(NATIVE_UUID_LAST_DIGIT_E),
            false,
        ),
        (
            ValueType::Timestamp,
            native_timestamp("0"),
            native_timestamp("0"),
            true,
        ),
        (
            ValueType::Timestamp,
            native_timestamp("0"),
            native_timestamp("1"),
            false,
        ),
    ];
    for (value_type, left, right, expected) in rows {
        let checked = check(&env, &value_type, &value_type).unwrap();
        assert_eq!(
            evaluate(&checked, &env, &left, &right),
            Outcome::Completed(expected)
        );
        assert_eq!(
            keys(&left, &right).map(std::cmp::Ordering::is_eq),
            Some(expected)
        );
    }
}

/// FR-149-AC-15: UUID against Timestamp, and either kind against `Int`,
/// `Integer`, `Text`, `String` or `Boolean`, refuse `ill_typed`/`type-mismatch`
/// before any equality charge and produce no Boolean; direct mixed-kind key
/// comparison returns no key relation.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-15")]
#[test]
fn e31_uuid_and_timestamp_never_compare_with_another_kind() {
    let env = TypeEnvironment::default();
    let others = [
        ValueType::Int(interval(0, 9)),
        ValueType::Integer,
        ValueType::Text(text_type(TextProfile::Nfc)),
        ValueType::String,
        ValueType::Boolean,
    ];
    let mismatch = Err(IllTyped {
        cause: IllTypedCause::TypeMismatch,
    });
    for native in [ValueType::Uuid, ValueType::Timestamp] {
        for other in &others {
            assert_eq!(
                check(&env, &native, other),
                mismatch,
                "{native:?} {other:?}"
            );
            assert_eq!(
                check(&env, other, &native),
                mismatch,
                "{other:?} {native:?}"
            );
        }
    }
    assert_eq!(
        check(&env, &ValueType::Uuid, &ValueType::Timestamp),
        mismatch
    );
    assert_eq!(
        check(&env, &ValueType::Timestamp, &ValueType::Uuid),
        mismatch
    );
    assert_eq!(
        keys(&native_uuid(NATIVE_UUID), &native_timestamp("0")),
        None
    );
    assert_eq!(
        keys(&native_timestamp("0"), &native_uuid(NATIVE_UUID)),
        None
    );

    // An attempted equality conversion between the kinds is no conversion
    // the table admits, so it refuses at check time as well.
    for (source, target) in [
        (ValueType::Uuid, ValueType::Timestamp),
        (ValueType::Timestamp, ValueType::Uuid),
        (ValueType::Integer, ValueType::Uuid),
        (ValueType::Integer, ValueType::Timestamp),
        (ValueType::Uuid, ValueType::Integer),
        (ValueType::Timestamp, ValueType::Integer),
    ] {
        assert_eq!(
            check_operands(
                &env,
                EqualityOperator::Equal,
                EqualityOperand::converted(copy_type(&source), copy_type(&target)),
                typed(&target)
            ),
            mismatch,
            "{source:?} to {target:?}"
        );
    }

    // The check-time refusal above precedes every evaluation. A kernel
    // comparison of the two kinds stops on the typed checked-invariant
    // refusal.
    let invariant = Refusal::CheckedInvariant {
        cause: filament_exact::CheckedInvariantCause::ValueKindMismatch,
    };
    for (left, right) in [
        (native_uuid(NATIVE_UUID), native_timestamp("0")),
        (native_timestamp("0"), native_uuid(NATIVE_UUID)),
    ] {
        assert_eq!(
            filament_exact::planned_equality(&left, &right, &bounds(), &storage()),
            Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(invariant.clone())))
        );
    }
}

/// FR-149-AC-16: same-kind keys compare canonical payload content unsigned
/// ASCII bytewise with a proper prefix first: Timestamp `10` orders before
/// `2` and `-1` before `-2`, equal payloads have equal keys.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-16")]
#[test]
fn e32_native_keys_order_by_canonical_payload_bytes() {
    use std::cmp::Ordering;
    let key = |left: &str, right: &str| keys(&native_timestamp(left), &native_timestamp(right));
    assert_eq!(key("10", "2"), Some(Ordering::Less));
    assert_eq!(key("2", "10"), Some(Ordering::Greater));
    assert_eq!(key("-1", "-2"), Some(Ordering::Less));
    assert_eq!(key("7", "7"), Some(Ordering::Equal));
    assert_eq!(key("1", "10"), Some(Ordering::Less));
    assert_eq!(
        keys(
            &native_uuid(NATIVE_UUID),
            &native_uuid(NATIVE_UUID_LAST_DIGIT_E)
        ),
        Some(Ordering::Greater)
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn e26_exactly_the_tabled_equality_conversions_are_admitted() {
    let env = TypeEnvironment::default();
    let d_200 = decimal_type(0, 200, 2, 2);
    let rows: [(ValueType, ValueType, Value, Value, Option<bool>); 8] = [
        (
            int_type(0, 2),
            copy_type(&d_200),
            int(1),
            decimal(100, 2),
            Some(true),
        ),
        (
            decimal_type(0, 9, 0, 0),
            int_type(0, 9),
            decimal(3, 0),
            int(3),
            Some(true),
        ),
        (
            rational_type(0, 5, 1, 1),
            int_type(0, 5),
            rational(4, 1),
            int(4),
            Some(true),
        ),
        (
            decimal_type(0, 9, 0, 1),
            int_type(0, 9),
            decimal(1, 0),
            int(1),
            None,
        ),
        (int_type(0, 300), d_200, int(1), decimal(100, 2), None),
        (
            ValueType::Integer,
            rational_type(0, 2, 1, 1),
            int(1),
            rational(1, 1),
            None,
        ),
        (
            decimal_type(0, 100, 1, 2),
            decimal_type(0, 100, 0, 2),
            decimal(10, 1),
            decimal(1, 0),
            Some(true),
        ),
        (
            decimal_type(0, 100, 0, 2),
            decimal_type(0, 100, 1, 2),
            decimal(1, 0),
            decimal(10, 1),
            None,
        ),
    ];
    for (row, (source, target, left, right, expected)) in rows.into_iter().enumerate() {
        let checked = check_operands(
            &env,
            EqualityOperator::Equal,
            EqualityOperand::converted(source, copy_type(&target)),
            typed(&target),
        );
        match expected {
            Some(expected) => assert_eq!(
                checked
                    .unwrap()
                    .evaluate(&env, &left, &right, &bounds(), &storage()),
                Outcome::Completed(expected),
                "row {row}"
            ),
            None => assert_eq!(
                checked,
                Err(IllTyped {
                    cause: IllTypedCause::TypeMismatch
                }),
                "row {row}"
            ),
        }
    }
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-11")]
#[test]
fn e27_structural_mismatch_and_cardinality_rows_compare_unequal() {
    let env = environment(
        [CompositeDeclaration::new(
            key("R"),
            "R",
            CompositeShape::Record(vec![
                FieldDeclaration::new("a", ValueType::Integer, Presence::Required),
                FieldDeclaration::new("b", ValueType::Integer, Presence::Optional),
            ]),
        )],
        [],
    )
    .unwrap();
    let run = |value_type: &ValueType, left: &Value, right: &Value| {
        evaluate(
            &check(&env, value_type, value_type).unwrap(),
            &env,
            left,
            right,
        )
        .completed()
        .unwrap()
    };
    let option = option_type(ValueType::Integer);
    let none = || option_value(&ValueType::Integer, None);
    let present = |value| option_value(&ValueType::Integer, Some(int(value)));
    assert!(run(&option, &none(), &none()));
    assert!(!run(&option, &present(1), &present(2)));
    assert!(!run(&option, &none(), &present(1)));

    let r_type = ValueType::Composite(key("R"));
    let r = |a, b| {
        env.record_of(key("R"), vec![("a", FieldValue::Present(int(a))), ("b", b)])
            .unwrap()
    };
    let absent = || FieldValue::Absent;
    assert!(run(&r_type, &r(1, absent()), &r(1, absent())));
    assert!(!run(&r_type, &r(1, FieldValue::Null), &r(1, absent())));
    assert!(!run(
        &r_type,
        &r(1, FieldValue::Present(int(2))),
        &r(2, FieldValue::Present(int(2)))
    ));

    let of = |kind| {
        let declared = collection_type(kind, ValueType::Integer, 3);
        let value_type = collection_value_type(&declared);
        (value_type, move |values: &[i64]| {
            collection(&declared, integers(values))
        })
    };
    let (sequence, seq) = of(CollectionKind::Sequence);
    assert!(!run(&sequence, &seq(&[1, 2]), &seq(&[1, 2, 3])));
    assert!(!run(&sequence, &seq(&[1, 2]), &seq(&[1, 3])));
    let (set_type, set) = of(CollectionKind::Set);
    assert!(run(&set_type, &set(&[1, 2]), &set(&[2, 1])));
    assert!(!run(&set_type, &set(&[1, 2]), &set(&[1, 2, 3])));
    let (bag_type, bag) = of(CollectionKind::Bag);
    assert!(!run(&bag_type, &bag(&[1, 1, 2]), &bag(&[1, 2, 2])));
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn e29_integer_to_decimal_conversion_compares_at_the_target_scale() {
    let env = TypeEnvironment::default();
    let target = decimal_type(0, 200, 2, 2);
    let checked = check_operands(
        &env,
        EqualityOperator::Equal,
        EqualityOperand::converted(int_type(0, 2), copy_type(&target)),
        typed(&target),
    )
    .unwrap();
    assert_eq!(
        evaluate(&checked, &env, &int(1), &decimal(100, 2)),
        Outcome::Completed(true)
    );
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-5")]
#[test]
fn e_construction_refusals_are_located() {
    let env = record_environment();
    assert_eq!(
        construction_refusal(env.record_of(
            key("Inner"),
            vec![("v", FieldValue::Present(Value::Boolean(true)))]
        )),
        ConstructionRefusal {
            component: Component::Field("v".into()),
            cause: ConstructionCause::TypeMismatch,
        }
    );
}

// ---- scalar operators through the expression checker and evaluator ----------

fn expression_package(types: TypeEnvironment, ieee: bool) -> CheckedPackage {
    let types = if types.composites().next().is_none() {
        environment(
            [crate::support::ids::declared_type()],
            types
                .object_types()
                .map(|declaration| built(declaration.checked_copy(&bounds(), &storage()))),
        )
        .unwrap()
        .with_units(copy_table(types.units()))
    } else {
        types
    };
    let graph = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.ieee_profile = ieee.then(|| profile().clone());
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

fn plain_package() -> CheckedPackage {
    expression_package(TypeEnvironment::default(), false)
}

fn operand(spelling: &str) -> Expression {
    Expression::name(spelling.to_owned())
}

fn operation(operator: BinaryOperator, left: &str, right: &str) -> Expression {
    Expression::binary(operator, operand(left), operand(right))
}

fn negation(spelling: &str) -> Expression {
    Expression::negate(operand(spelling))
}

fn check_in(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    expected: Option<&ValueType>,
    mode: CheckMode,
) -> Result<ExpressionRecord, SemanticCheckRefusal> {
    let parameters = parameters
        .iter()
        .map(|(name, value_type)| ((*name).to_owned(), copy_type(value_type)))
        .collect();
    package.checker_record().check_expression(
        parameters,
        expression,
        expected,
        mode,
        CheckingLimits::default(),
    )
}

/// The cause of a checking refusal.
fn refused(result: Result<ExpressionRecord, SemanticCheckRefusal>) -> CheckCause {
    match result {
        Err(refusal) => *refusal.cause,
        Ok(_) => panic!("a checking refusal"),
    }
}

/// Like [`run_in_losses`], discarding `location`/`losses` for the many
/// fixtures in this file that do not assert on either.
fn run_in(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    expected: Option<&ValueType>,
    arguments: Vec<Value>,
) -> filament_exact::Outcome<Value> {
    run_in_losses(package, parameters, expression, expected, arguments).0
}

/// FR-090: `CheckedPackage::evaluate` returns `Evaluation { outcome:
/// FamilyOutcome, losses, .. }` (FR-090-OQ-3, ruled option A); `Evaluated`
/// carries the kernel `filament_exact::Outcome<Value>` unchanged (ADR-013
/// O-16). Every fixture in this file completes, refuses, is undefined or
/// incomplete through the kernel path -- none hits a family-owned
/// evaluation-time result.
fn run_in_losses(
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    expected: Option<&ValueType>,
    arguments: Vec<Value>,
) -> (filament_exact::Outcome<Value>, Vec<LocatedLoss>) {
    run_under(
        &route::bounds(),
        package,
        parameters,
        expression,
        expected,
        arguments,
    )
}

/// [`run_in_losses`] under `bounds`.
fn run_under(
    bounds: &Bounds,
    package: &CheckedPackage,
    parameters: &[(&str, ValueType)],
    expression: &Expression,
    expected: Option<&ValueType>,
    arguments: Vec<Value>,
) -> (filament_exact::Outcome<Value>, Vec<LocatedLoss>) {
    let checked = check_in(package, parameters, expression, expected, CheckMode::Kernel).unwrap();
    let mut ctx = route::root(bounds);
    let evaluation: Evaluation = package
        .evaluate(&checked, arguments, &ObjectEnvironment::default(), &mut ctx)
        .unwrap();
    let outcome = match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    };
    (outcome, evaluation.losses)
}

fn completed_as(outcome: &filament_exact::Outcome<Value>, expected: &Value) {
    assert_eq!(
        format!("{outcome:?}"),
        format!("{:?}", Outcome::Completed(copy(expected)))
    );
}

#[trace("FSpec-TC-191", "FSpec-FR-146-AC-6")]
#[test]
fn x01_rational_arithmetic_evaluates_and_its_range_and_divisor_are_obligations() {
    let package = plain_package();
    let parameters = [
        ("a", rational_type(0, 3, 1, 2)),
        ("b", rational_type(-2, 2, 1, 3)),
    ];
    let arguments = || vec![rational(3, 2), rational(-1, 3)];
    let rows = [
        (operation(BinaryOperator::Add, "a", "b"), rational(7, 6)),
        (
            operation(BinaryOperator::Subtract, "a", "b"),
            rational(11, 6),
        ),
        (
            operation(BinaryOperator::Multiply, "a", "b"),
            rational(-1, 2),
        ),
        (negation("a"), rational(-3, 2)),
    ];
    for (expression, expected) in &rows {
        let evaluation = run_in(&package, &parameters, expression, None, arguments());
        completed_as(&evaluation, expected);
        check_in(&package, &parameters, expression, None, CheckMode::Linked).unwrap();
    }

    // `a + b` has numerator `[0,9] + [-4,4]` over `[1,6]`, outside `[0,3]/[1,6]`.
    let narrow = rational_type(0, 3, 1, 6);
    let sum = operation(BinaryOperator::Add, "a", "b");
    assert_cause_eq!(
        refused(check_in(
            &package,
            &parameters,
            &sum,
            Some(&narrow),
            CheckMode::Linked
        )),
        CheckCause::Unproved(Obligation::RationalRange)
    );
    let evaluation = run_in(&package, &parameters, &sum, Some(&narrow), arguments());
    assert!(matches!(
        evaluation,
        filament_exact::Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::RationalOutOfDomain { .. }
        )))
    ));
    assert_cause_eq!(
        refused(check_in(
            &package,
            &parameters,
            &operation(BinaryOperator::Divide, "a", "b"),
            Some(&rational_type(-100, 100, 1, 100)),
            CheckMode::Linked
        )),
        CheckCause::Unproved(Obligation::Nonzero)
    );
}

#[trace("FSpec-TC-185", "FSpec-FR-140-AC-3")]
#[test]
fn x02_decimal_arithmetic_takes_its_target_and_retains_the_loss() {
    let package = plain_package();
    let target = decimal_type_mode(1, 10_000, 2, 2, RoundingMode::NearestEven);
    let parameters = [("p", copy_type(&target)), ("q", copy_type(&target))];
    let quotient = operation(BinaryOperator::Divide, "p", "q");
    let (evaluation, losses) = run_in_losses(
        &package,
        &parameters,
        &quotient,
        Some(&target),
        vec![decimal(1, 0), decimal(3, 0)],
    );
    completed_as(&evaluation, &decimal(33, 2));
    // FR-090-OQ-3 (ruled option A): `Evaluation.losses` carries the division's
    // own rounding loss.
    assert_eq!(losses.len(), 1);
    assert!(matches!(losses[0].loss, ValueLoss::Decimal(_)));
    assert_eq!(losses[0].location.path(), Vec::<usize>::new());
    // The divisor parameter `q` is no nonzero fact, whatever interval its
    // type declares (FR-093 "Decimal constructors"): the linked check keeps
    // the obligation.
    assert_cause_eq!(
        refused(check_in(
            &package,
            &parameters,
            &quotient,
            Some(&target),
            CheckMode::Linked,
        )),
        CheckCause::Unproved(Obligation::Nonzero)
    );

    let (exact, exact_losses) = run_in_losses(
        &package,
        &parameters,
        &operation(BinaryOperator::Add, "p", "q"),
        Some(&target),
        vec![decimal(1, 0), decimal(3, 0)],
    );
    completed_as(&exact, &decimal(400, 2));
    assert!(exact_losses.is_empty());

    let zero_target = decimal_type_mode(0, 10_000, 2, 2, RoundingMode::NearestEven);
    let zero_divisor = [
        ("p", copy_type(&zero_target)),
        ("q", copy_type(&zero_target)),
    ];
    assert_cause_eq!(
        refused(check_in(
            &package,
            &zero_divisor,
            &quotient,
            Some(&zero_target),
            CheckMode::Linked
        )),
        CheckCause::Unproved(Obligation::Nonzero)
    );
    // FR-104: a quotient of two operands of one decimal type is typed by it
    // wherever it is written, with no expected type. Its nonzero obligation
    // is discharged only by a nonzero `decimal(c, s)` literal (FR-093
    // "Decimal constructors"), not by a declared interval excluding zero.
    check_in(&package, &parameters, &quotient, None, CheckMode::Kernel)
        .expect("the quotient is typed by its operands' decimal type");
    assert_cause_eq!(
        refused(check_in(
            &package,
            &parameters,
            &quotient,
            None,
            CheckMode::Linked
        )),
        CheckCause::Unproved(Obligation::Nonzero)
    );
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn x03_text_orders_lexicographically_within_one_profile() {
    let package = plain_package();
    let nfc = ValueType::Text(text_type(TextProfile::Nfc));
    let binary = ValueType::Text(text_type(TextProfile::BinaryUtf8));
    let less = operation(BinaryOperator::Less, "s", "t");
    let evaluation = run_in(
        &package,
        &[("s", copy_type(&nfc)), ("t", copy_type(&nfc))],
        &less,
        None,
        vec![text("a", TextProfile::Nfc), text("b", TextProfile::Nfc)],
    );
    completed_as(&evaluation, &Value::Boolean(true));
    assert_cause_eq!(
        refused(check_in(
            &package,
            &[("s", nfc), ("t", binary)],
            &less,
            None,
            CheckMode::Kernel
        )),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    );
}

#[trace("FSpec-TC-187", "FSpec-FR-142-AC-9")]
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-2")]
#[test]
fn x04_quantities_order_and_add_only_in_one_unit() {
    let units = units();
    let package = expression_package(
        TypeEnvironment::default().with_units(copy_table(&units.table)),
        false,
    );
    let metres = ValueType::Quantity(units.m.clone());
    let metre = |value| Value::Quantity(Quantity::new(whole(value), units.m.clone()));
    let parameters = [
        ("x", copy_type(&metres)),
        ("y", copy_type(&metres)),
        ("c", ValueType::Quantity(units.cm.clone())),
        ("s", ValueType::Quantity(units.s.clone())),
    ];
    let arguments = || {
        vec![
            metre(1),
            metre(2),
            Value::Quantity(Quantity::new(whole(1), units.cm.clone())),
            Value::Quantity(Quantity::new(whole(1), units.s.clone())),
        ]
    };
    let ordered = run_in(
        &package,
        &parameters,
        &operation(BinaryOperator::Less, "x", "y"),
        None,
        arguments(),
    );
    completed_as(&ordered, &Value::Boolean(true));
    let added = run_in(
        &package,
        &parameters,
        &operation(BinaryOperator::Add, "x", "y"),
        None,
        arguments(),
    );
    completed_as(&added, &metre(3));

    let cause = |expression: &Expression| {
        refused(check_in(
            &package,
            &parameters,
            expression,
            None,
            CheckMode::Kernel,
        ))
    };
    // Checking reports the kernel's distinct-units and incompatible-dimensions
    // causes under their FR-272 tag, `type-mismatch`.
    for operator in [BinaryOperator::Less, BinaryOperator::Add] {
        for other in ["c", "s"] {
            assert_cause_eq!(
                cause(&operation(operator, "x", other)),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            );
        }
    }
    // FR-093-AC-49: the unary `-` over a non-affine quantity keeps its unit.
    let negated = run_in(&package, &parameters, &negation("x"), None, arguments());
    completed_as(&negated, &metre(-1));
}

/// One unit declared by a graph the evaluating package does not hold: its
/// own `Mass` dimension, so neither its id nor its dimension is in `units()`.
fn foreign_unit() -> (UnitId, UnitTable) {
    let dimension = json!({
        "version": "filament.dimension-node/v1",
        "owner": owner_json(),
        "qualified_declaration": ["Foreign", "Mass"],
        "terms": [],
    });
    let dimension_key = dimension_preimage(dimension.clone())
        .key(&bounds(), &storage())
        .unwrap();
    let unit = json!({
        "version": "filament.unit-node/v1",
        "owner": owner_json(),
        "qualified_declaration": ["Foreign", "kilogram"],
        "dimension_node_id": node_id(dimension_key.clone()),
        "target_unit_node_id": serde_json::Value::Null,
        "scale": {"numerator": "1", "denominator": "1"},
        "offset": {"numerator": "0", "denominator": "1"},
    });
    let unit_key = unit_preimage(unit.clone())
        .key(&bounds(), &storage())
        .unwrap();
    let graph = admit_unit_graph(
        [(dimension_preimage(dimension), dimension_key)],
        [(unit_preimage(unit), unit_key.clone())],
        &owners(),
        &bounds(),
        &storage(),
    )
    .unwrap();
    (
        graph.declared_unit_id(unit_key).unwrap(),
        built(UnitTable::declared(&graph, &bounds(), &storage())),
    )
}

/// FR-049-AC-2 (TC-136 H5 shape): `result` is the entry-level refusal of an
/// object environment that is not admitted under the package's declarations
/// -- `CallFailure::Admission` with `invalid_runtime_input`/`wrong-value-kind`,
/// naming `field` when the defect is one attribute -- and `steps`, the dispatches
/// the evaluation took, is zero: nothing was evaluated.
fn assert_object_environment_refused(
    result: Result<Evaluation, CallFailure>,
    field: Option<&str>,
    steps: u64,
    label: &str,
) {
    let failure = result.expect_err(label);
    let CallFailure::Admission(failure) = failure else {
        panic!("{label}: an entry admission refusal, not {failure:?}");
    };
    let filament_eval::CallAdmissionFailure::Refused(record) = *failure else {
        panic!("{label}: a refusal, not {failure:?}");
    };
    assert_eq!(
        (record.record.catalog.code(), record.record.catalog.cause()),
        ("invalid_runtime_input", "wrong-value-kind"),
        "{label}"
    );
    assert_eq!(
        record.record.fields.get("field").map(String::as_str),
        field,
        "{label}"
    );
    assert_eq!(steps, 0, "{label}: the refusal dispatches nothing");
}

/// `package.evaluate(checked, [r], objects)` under a fresh route context: the
/// result and the dispatches it took.
fn evaluate_over(
    package: &CheckedPackage,
    checked: &ExpressionRecord,
    reference: &ObjectReference,
    objects: &ObjectEnvironment,
) -> (Result<Evaluation, CallFailure>, u64) {
    let bounds = route::bounds();
    let mut ctx = route::root(&bounds);
    let result = package.evaluate(
        checked,
        vec![Value::Reference(reference.clone())],
        objects,
        &mut ctx,
    );
    (result, ctx.stop_record(None).steps)
}

/// QSL-1470/QSL-1565 (FR-049-AC-2/AC-3): the package declares
/// `E { q: Quantity(metre) }`. A caller-built `ObjectClosure` typed under
/// another `TypeEnvironment` gives `q` a unit the package does not hold (a
/// foreign graph's kilogram) or one it does hold but not the declared one
/// (second). `evaluate` refuses that environment at entry, naming `q`, with
/// the meter unchanged -- never an internal fault and never a completed
/// quantity in the wrong unit -- while the same read over an environment typed
/// as declared completes.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn an_object_environment_typed_under_another_unit_is_refused_at_entry() {
    let units = units();
    let (kilogram, foreign_table) = foreign_unit();
    let object = |unit: &UnitId| {
        ObjectTypeDeclaration::new(
            object_type("E"),
            "E",
            vec![FieldDeclaration::new(
                "q",
                ValueType::Quantity(unit.clone()),
                Presence::Required,
            )],
        )
    };
    let package = expression_package(
        environment([], [object(&units.m)])
            .unwrap()
            .with_units(copy_table(&units.table)),
        false,
    );
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let environment = |declared: &UnitId, table: &UnitTable, held: &UnitId| {
        let caller = environment([], [object(declared)])
            .unwrap()
            .with_units(copy_table(table));
        let quantity = FieldValue::Present(Value::Quantity(Quantity::new(whole(1), held.clone())));
        ObjectEnvironment::new(closure(
            &caller,
            [(reference.clone(), vec![("q", quantity)])],
        ))
    };
    let read = || Expression::field(Expression::deref(operand("r")), "q".to_owned());
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let checked = |expression: &Expression| {
        check_in(&package, &parameters, expression, None, CheckMode::Kernel).unwrap()
    };
    let sum = Expression::binary(BinaryOperator::Add, read(), read());
    let less = Expression::binary(BinaryOperator::Less, read(), read());

    let declared = environment(&units.m, &units.table, &units.m);
    let (result, _) = evaluate_over(&package, &checked(&sum), &reference, &declared);
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Quantity(total))) =
        result.unwrap().outcome
    else {
        panic!("an environment typed as declared completes");
    };
    assert_eq!((total.magnitude(), total.unit()), (&whole(2), &units.m));

    for (label, objects) in [
        ("foreign", environment(&kilogram, &foreign_table, &kilogram)),
        ("held", environment(&units.s, &units.table, &units.s)),
    ] {
        for expression in [&sum, &less, &read()] {
            let (result, steps) =
                evaluate_over(&package, &checked(expression), &reference, &objects);
            assert_object_environment_refused(result, Some("q"), steps, label);
        }
    }
}

/// QSL-1470/QSL-1565 (FR-049-AC-2/AC-3): a witness the caller built does not
/// exempt a slot from its type and unit; only an integer's range is relaxed,
/// and a witness naming no integer the slot holds is forged.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn a_forged_range_witness_does_not_admit_a_foreign_unit() {
    let units = units();
    let (kilogram, foreign_table) = foreign_unit();
    let object = |unit: &UnitId| {
        ObjectTypeDeclaration::new(
            object_type("E"),
            "E",
            vec![FieldDeclaration::new(
                "q",
                ValueType::Quantity(unit.clone()),
                Presence::Required,
            )],
        )
    };
    let package = expression_package(
        environment([], [object(&units.m)])
            .unwrap()
            .with_units(copy_table(&units.table)),
        false,
    );
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let caller = environment([], [object(&kilogram)])
        .unwrap()
        .with_units(foreign_table);
    let held = Quantity::new(whole(1), kilogram);
    let closure = closure(
        &caller,
        [(
            reference.clone(),
            vec![("q", FieldValue::Present(Value::Quantity(held)))],
        )],
    );
    let forged = fsl_semantics::model::observation::OutOfRange {
        object: reference.clone(),
        field: FieldRef::new(object_type("E"), "q"),
        index: None,
        range: boxed(interval(0, 1)),
        observed: boxed(integer(9)),
        steps: Vec::new(),
    };
    let objects = ObjectEnvironment::new(closure).with_out_of_range(vec![forged]);
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let read = || Expression::field(Expression::deref(operand("r")), "q".to_owned());
    for expression in [
        read(),
        Expression::binary(BinaryOperator::Add, read(), read()),
    ] {
        let checked =
            check_in(&package, &parameters, &expression, None, CheckMode::Kernel).unwrap();
        let (result, steps) = evaluate_over(&package, &checked, &reference, &objects);
        assert_object_environment_refused(result, Some("q"), steps, "forged witness");
    }
}

/// QSL-1565 (FR-049-AC-2/AC-3, FR-106-AC-12): the closure names each slot by
/// its attribute name, so a caller layout that orders the package's
/// attributes differently -- same-typed `{b, a}` for the package's `{a, b}`,
/// or differently typed -- reads each attribute's own slot. A layout that
/// cannot hold the package's attributes (one missing, one ill-typed, one the
/// package does not declare, or an object of a type the package does not
/// declare) refuses at entry with the meter unchanged.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn a_caller_attribute_layout_is_read_by_name_and_refused_at_entry_when_it_cannot_hold_the_package()
{
    let field =
        |name: &str, value_type| FieldDeclaration::new(name, value_type, Presence::Required);
    let object = |label: &str, fields: Vec<FieldDeclaration>| {
        ObjectTypeDeclaration::new(object_type(label), label, fields)
    };
    let reference = |label: &str| {
        kernel::object_reference(
            crate::support::ids::universe_id([0x42]),
            object_type(label),
            kernel::object_id("e").unwrap(),
        )
    };
    let int = |value: i64| FieldValue::Present(Value::Integer(integer(value)));
    let truth = || FieldValue::Present(Value::Boolean(true));
    let environment =
        |types: Vec<ObjectTypeDeclaration>,
         objects: Vec<(ObjectReference, Vec<(&str, FieldValue)>)>| {
            let caller = environment([], types).unwrap();
            ObjectEnvironment::new(closure(&caller, objects))
        };
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let read = |package: &CheckedPackage, objects: &ObjectEnvironment, name: &str| {
        let expression = Expression::field(Expression::deref(operand("r")), name.to_owned());
        let checked = check_in(package, &parameters, &expression, None, CheckMode::Kernel).unwrap();
        evaluate_over(package, &checked, &reference("E"), objects)
    };
    let completed = |result: (Result<Evaluation, CallFailure>, u64)| match result.0.unwrap().outcome
    {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("the read completes, not {other:?}"),
    };

    // Same-typed reorder: positional slots read `b` for `a` (QSL-1565).
    let same_typed = expression_package(
        kernel::type_environment(
            [],
            [object(
                "E",
                vec![
                    field("a", ValueType::Integer),
                    field("b", ValueType::Integer),
                ],
            )],
        )
        .unwrap(),
        false,
    );
    let reordered = environment(
        vec![object(
            "E",
            vec![
                field("b", ValueType::Integer),
                field("a", ValueType::Integer),
            ],
        )],
        vec![(reference("E"), vec![("a", int(1)), ("b", int(2))])],
    );
    assert!(matches!(
        completed(read(&same_typed, &reordered, "a")),
        Value::Integer(held) if held == integer(1)
    ));
    assert!(matches!(
        completed(read(&same_typed, &reordered, "b")),
        Value::Integer(held) if held == integer(2)
    ));

    let package = expression_package(
        kernel::type_environment(
            [],
            [object(
                "E",
                vec![
                    field("a", ValueType::Integer),
                    field("b", ValueType::Boolean),
                ],
            )],
        )
        .unwrap(),
        false,
    );
    let swapped = environment(
        vec![object(
            "E",
            vec![
                field("b", ValueType::Boolean),
                field("a", ValueType::Integer),
            ],
        )],
        vec![(reference("E"), vec![("a", int(1)), ("b", truth())])],
    );
    assert!(matches!(
        completed(read(&package, &swapped, "a")),
        Value::Integer(held) if held == integer(1)
    ));
    assert!(matches!(
        completed(read(&package, &swapped, "b")),
        Value::Boolean(true)
    ));

    let refusals = [
        (
            "missing",
            environment(
                vec![object("E", vec![field("a", ValueType::Integer)])],
                vec![(reference("E"), vec![("a", int(1))])],
            ),
            Some("b"),
        ),
        (
            "ill-typed",
            environment(
                vec![object(
                    "E",
                    vec![
                        field("a", ValueType::Boolean),
                        field("b", ValueType::Boolean),
                    ],
                )],
                vec![(reference("E"), vec![("a", truth()), ("b", truth())])],
            ),
            Some("a"),
        ),
        (
            "surplus",
            environment(
                vec![object(
                    "E",
                    vec![
                        field("a", ValueType::Integer),
                        field("b", ValueType::Boolean),
                        field("c", ValueType::Integer),
                    ],
                )],
                vec![(
                    reference("E"),
                    vec![("a", int(1)), ("b", truth()), ("c", int(1))],
                )],
            ),
            Some("c"),
        ),
        (
            "foreign object type",
            environment(
                vec![
                    object(
                        "E",
                        vec![
                            field("a", ValueType::Integer),
                            field("b", ValueType::Boolean),
                        ],
                    ),
                    object("F", vec![field("a", ValueType::Integer)]),
                ],
                vec![
                    (reference("E"), vec![("a", int(1)), ("b", truth())]),
                    (reference("F"), vec![("a", int(1))]),
                ],
            ),
            None,
        ),
    ];
    for (label, objects, field) in refusals {
        for name in ["a", "b"] {
            let (result, steps) = read(&package, &objects, name);
            assert_object_environment_refused(result, field, steps, label);
        }
    }
}

/// QSL-1470/QSL-1565 (FR-049-AC-2/AC-3): the members of a record-typed
/// attribute are admitted against the package's own record declaration, not
/// the caller's: a record built under a caller environment that gives `P.q` a
/// foreign unit and `P.b` an integer is refused at entry, bare and nested in a
/// record, an option and a sequence, with the meter unchanged, and never
/// reaches a member read, a quantity operation or an equality.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn the_members_of_a_caller_built_record_attribute_are_admitted_against_the_package_declaration() {
    let units = units();
    let (kilogram, foreign_table) = foreign_unit();
    let record = CompositeShape::Record;
    let field =
        |name: &str, value_type| FieldDeclaration::new(name, value_type, Presence::Required);
    let p_key = key("P");
    let n_key = key("N");
    let sequence = |element: ValueType| {
        collection_value_type(&CollectionType::new(
            CollectionKind::Sequence,
            element,
            None,
        ))
    };
    let p = ValueType::Composite(p_key.clone());
    // `only` names the one record-holding attribute `E` declares; `None`
    // declares all four.
    let declarations = |q: &UnitId, b: ValueType, only: Option<&str>| {
        let composites = [
            CompositeDeclaration::new(
                p_key.clone(),
                "P",
                record(vec![
                    field("q", ValueType::Quantity(q.clone())),
                    field("b", b),
                ]),
            ),
            CompositeDeclaration::new(
                n_key.clone(),
                "N",
                record(vec![field("inner", copy_type(&p))]),
            ),
        ];
        let attributes = [
            field("p", copy_type(&p)),
            field("o", option_type(copy_type(&p))),
            field("s", sequence(copy_type(&p))),
            field("n", ValueType::Composite(n_key.clone())),
        ]
        .into_iter()
        .filter(|attribute| only.is_none_or(|only| attribute.name() == only))
        .collect();
        let object = ObjectTypeDeclaration::new(object_type("E"), "E", attributes);
        environment(composites, [object]).unwrap()
    };
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let environment = |caller: TypeEnvironment, unit: &UnitId, b: Value, only: Option<&str>| {
        let q = FieldValue::Present(Value::Quantity(Quantity::new(whole(1), unit.clone())));
        let p = caller
            .record_of(p_key.clone(), vec![("q", q), ("b", FieldValue::Present(b))])
            .unwrap();
        let present = |value: &Value| FieldValue::Present(copy(value));
        let optional = option_value(&ValueType::Composite(p_key.clone()), Some(copy(&p)));
        let collection_type = CollectionType::new(
            CollectionKind::Sequence,
            ValueType::Composite(p_key.clone()),
            None,
        );
        let many = filament_exact::form_collection(
            &collection_type,
            vec![copy(&p)],
            &bounds(),
            &storage(),
        )
        .completed()
        .unwrap();
        let n = caller
            .record_of(n_key.clone(), vec![("inner", present(&p))])
            .unwrap();
        let attributes = vec![
            ("p", present(&p)),
            ("o", present(&optional)),
            ("s", present(&many)),
            ("n", present(&n)),
        ]
        .into_iter()
        .filter(|(name, _)| only.is_none_or(|only| *name == only))
        .collect();
        ObjectEnvironment::new(closure(&caller, [(reference.clone(), attributes)]))
    };
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let member = |attribute: &str, name: &str| {
        Expression::field(
            Expression::field(Expression::deref(operand("r")), attribute.to_owned()),
            name.to_owned(),
        )
    };
    let attribute =
        |name: &str| Expression::field(Expression::deref(operand("r")), name.to_owned());
    let expressions = [
        member("p", "b"),
        Expression::binary(BinaryOperator::Add, member("p", "q"), member("p", "q")),
        Expression::binary(BinaryOperator::Equal, member("p", "b"), member("p", "b")),
        attribute("p"),
        attribute("o"),
        attribute("s"),
        attribute("n"),
    ];

    let package = expression_package(
        declarations(&units.m, ValueType::Boolean, None).with_units(copy_table(&units.table)),
        false,
    );
    let checked = |package: &CheckedPackage, expression: &Expression| {
        check_in(package, &parameters, expression, None, CheckMode::Kernel).unwrap()
    };
    let declared = environment(
        declarations(&units.m, ValueType::Boolean, None).with_units(copy_table(&units.table)),
        &units.m,
        Value::Boolean(true),
        None,
    );
    for expression in &expressions {
        let (result, _) = evaluate_over(
            &package,
            &checked(&package, expression),
            &reference,
            &declared,
        );
        assert!(
            matches!(result.unwrap().outcome, FamilyOutcome::Evaluated(_)),
            "a record typed as declared completes"
        );
    }
    // Each carrier alone, so the refusal names the carrier's own attribute.
    for carrier in ["p", "o", "s", "n"] {
        let package = expression_package(
            declarations(&units.m, ValueType::Boolean, Some(carrier))
                .with_units(copy_table(&units.table)),
            false,
        );
        let foreign = environment(
            declarations(&kilogram, ValueType::Integer, Some(carrier))
                .with_units(copy_table(&foreign_table)),
            &kilogram,
            Value::Integer(integer(7)),
            Some(carrier),
        );
        let read = checked(&package, &attribute(carrier));
        let (result, steps) = evaluate_over(&package, &read, &reference, &foreign);
        assert_object_environment_refused(result, Some(carrier), steps, carrier);
    }
}

/// QSL-1470/QSL-1565 (FR-049-AC-2/AC-3): a range witness relaxes the integer
/// range only at the position it names, for the integer it observed. A
/// witness for element 0 does not admit an out-of-range element 1, and a
/// witness whose observed integer is not the stored one is forged. The
/// sequence carries the range-widened type FR-106 check 6.5 gives a witnessed
/// environment's collections.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn a_range_witness_relaxes_only_the_position_it_names() {
    let range = interval(0, 9);
    let sequence =
        |element: ValueType| CollectionType::new(CollectionKind::Sequence, element, None);
    let object = |element: ValueType| {
        ObjectTypeDeclaration::new(
            object_type("E"),
            "E",
            vec![FieldDeclaration::new(
                "xs",
                collection_value_type(&sequence(element)),
                Presence::Required,
            )],
        )
    };
    let package = expression_package(
        environment([], [object(ValueType::Int(copy_interval(&range)))]).unwrap(),
        false,
    );
    let caller = environment([], [object(ValueType::Integer)]).unwrap();
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let held = filament_exact::form_collection(
        &sequence(ValueType::Integer),
        vec![Value::Integer(integer(20)), Value::Integer(integer(30))],
        &bounds(),
        &storage(),
    )
    .completed()
    .unwrap();
    let base = ObjectEnvironment::new(closure(
        &caller,
        [(reference.clone(), vec![("xs", FieldValue::Present(held))])],
    ));
    let witness = |index: usize, observed: i64| fsl_semantics::model::observation::OutOfRange {
        object: reference.clone(),
        field: FieldRef::new(object_type("E"), "xs"),
        index: Some(index),
        range: boxed(copy_interval(&range)),
        observed: boxed(integer(observed)),
        steps: Vec::new(),
    };
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let read = Expression::field(Expression::deref(operand("r")), "xs".to_owned());
    let checked = check_in(&package, &parameters, &read, None, CheckMode::Kernel).unwrap();
    let run = |witnesses: Vec<_>| {
        let objects = base.clone().with_out_of_range(witnesses);
        evaluate_over(&package, &checked, &reference, &objects)
    };
    for witnesses in [
        vec![witness(0, 20)],
        vec![witness(0, 20), witness(1, 31)],
        vec![witness(0, 21), witness(1, 30)],
    ] {
        let (result, steps) = run(witnesses);
        assert_object_environment_refused(result, Some("xs"), steps, "witness");
    }
    let (result, _) = run(vec![witness(0, 20), witness(1, 30)]);
    assert!(matches!(
        result.unwrap().outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(_))
    ));
}

/// QSL-1565 (FR-049-AC-2/AC-3): only an environment holding range witnesses
/// carries range-widened option and collection types. Without one, a
/// `Sequence<Integer>` at a `Sequence<Int[0, 9]>` attribute and an
/// `Option<Integer>` at an `Option<Int[0, 9]>` attribute refuse at entry even
/// when every integer is in range: no implicit conversion of the carried type.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn an_unwitnessed_range_widened_carried_type_refuses_at_entry() {
    let digit = ValueType::Int(interval(0, 9));
    let sequence =
        |element: ValueType| CollectionType::new(CollectionKind::Sequence, element, None);
    let declared = |name: &str, value_type: ValueType| {
        environment(
            [],
            [ObjectTypeDeclaration::new(
                object_type("E"),
                "E",
                vec![FieldDeclaration::new(name, value_type, Presence::Required)],
            )],
        )
        .unwrap()
    };
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let held_sequence = filament_exact::form_collection(
        &sequence(ValueType::Integer),
        vec![Value::Integer(integer(1))],
        &bounds(),
        &storage(),
    )
    .completed()
    .unwrap();
    let held_option = option_value(&ValueType::Integer, Some(Value::Integer(integer(1))));
    for (name, package_type, caller_type, held) in [
        (
            "xs",
            collection_value_type(&sequence(copy_type(&digit))),
            collection_value_type(&sequence(ValueType::Integer)),
            held_sequence,
        ),
        (
            "o",
            option_type(copy_type(&digit)),
            option_type(ValueType::Integer),
            held_option,
        ),
    ] {
        let package = expression_package(declared(name, package_type), false);
        let objects = ObjectEnvironment::new(closure(
            &declared(name, caller_type),
            [(reference.clone(), vec![(name, FieldValue::Present(held))])],
        ));
        let parameters = [("r", ValueType::Reference(object_type("E")))];
        let read = Expression::field(Expression::deref(operand("r")), name.to_owned());
        let checked = check_in(&package, &parameters, &read, None, CheckMode::Kernel).unwrap();
        let (result, steps) = evaluate_over(&package, &checked, &reference, &objects);
        assert_object_environment_refused(result, Some(name), steps, name);
    }
}

/// QSL-1565 (FR-049-AC-2/AC-3): a range witness inside a record relaxes only
/// the record member its steps name. The package declares
/// `E { r: R }`, `R { lo: Int[0, 9], hi: Int[0, 9] }`; a witness for `r.lo`
/// observing 20 admits `lo = 20` but not an out-of-range `hi`, and not a `lo`
/// other than the observed one.
#[trace("TC-136", "FR-049-AC-2", "FR-049-AC-3")]
#[test]
fn a_range_witness_inside_a_record_relaxes_only_the_member_it_names() {
    let range = interval(0, 9);
    let r_key = key("R");
    let declarations = |member: ValueType| {
        let field =
            |name: &str| FieldDeclaration::new(name, copy_type(&member), Presence::Required);
        environment(
            [CompositeDeclaration::new(
                r_key.clone(),
                "R",
                CompositeShape::Record(vec![field("lo"), field("hi")]),
            )],
            [ObjectTypeDeclaration::new(
                object_type("E"),
                "E",
                vec![FieldDeclaration::new(
                    "r",
                    ValueType::Composite(r_key.clone()),
                    Presence::Required,
                )],
            )],
        )
        .unwrap()
    };
    let package = expression_package(declarations(ValueType::Int(copy_interval(&range))), false);
    let caller = declarations(ValueType::Integer);
    let reference = kernel::object_reference(
        crate::support::ids::universe_id([0x42]),
        object_type("E"),
        kernel::object_id("e").unwrap(),
    );
    let objects = |lo: i64, hi: i64, observed: i64| {
        let int = |value: i64| FieldValue::Present(Value::Integer(integer(value)));
        let record = caller
            .record_of(r_key.clone(), vec![("lo", int(lo)), ("hi", int(hi))])
            .unwrap();
        ObjectEnvironment::new(closure(
            &caller,
            [(reference.clone(), vec![("r", FieldValue::Present(record))])],
        ))
        .with_out_of_range(vec![fsl_semantics::model::observation::OutOfRange {
            object: reference.clone(),
            field: FieldRef::new(object_type("E"), "r"),
            index: None,
            range: boxed(copy_interval(&range)),
            observed: boxed(integer(observed)),
            steps: vec![filament_semantic_value::admission::PathStep::Field(
                "lo".to_owned(),
            )],
        }])
    };
    let parameters = [("r", ValueType::Reference(object_type("E")))];
    let read = Expression::field(
        Expression::field(Expression::deref(operand("r")), "r".to_owned()),
        "lo".to_owned(),
    );
    let checked = check_in(&package, &parameters, &read, None, CheckMode::Kernel).unwrap();
    let (result, _) = evaluate_over(&package, &checked, &reference, &objects(20, 5, 20));
    assert!(matches!(
        result.unwrap().outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(held))) if held == integer(20)
    ));
    for (label, lo, hi) in [("unwitnessed hi", 20, 30), ("other lo", 21, 5)] {
        let (result, steps) = evaluate_over(&package, &checked, &reference, &objects(lo, hi, 20));
        assert_object_environment_refused(result, Some("r"), steps, label);
    }
}

/// A product or quotient's unit is a compound unit no package declares:
/// checking forms it as the node's static type, and evaluation forms it again
/// when the value exists, so a further operation reads it by its `UnitId`.
#[trace("FSpec-TC-187", "FSpec-FR-142-AC-6")]
#[test]
fn x04_compound_results_feed_further_quantity_operations() {
    let units = units();
    let package = expression_package(
        TypeEnvironment::default().with_units(copy_table(&units.table)),
        false,
    );
    let parameters = [
        ("x", ValueType::Quantity(units.m.clone())),
        ("y", ValueType::Quantity(units.m.clone())),
        ("t", ValueType::Quantity(units.s.clone())),
    ];
    let arguments = || {
        vec![
            Value::Quantity(Quantity::new(whole(2), units.m.clone())),
            Value::Quantity(Quantity::new(whole(3), units.m.clone())),
            Value::Quantity(Quantity::new(whole(4), units.s.clone())),
        ]
    };
    let binary = |operator, left, right| Expression::binary(operator, left, right);
    let times_t = |name: &str| binary(BinaryOperator::Multiply, operand(name), operand("t"));

    let quotient = run_in(
        &package,
        &parameters,
        &binary(BinaryOperator::Divide, times_t("x"), operand("t")),
        None,
        arguments(),
    );
    let filament_exact::Outcome::Completed(Value::Quantity(quotient)) = quotient else {
        panic!("expected a completed quantity, got {quotient:?}");
    };
    assert_eq!(quotient.magnitude(), &whole(2));
    // `m*s/s` is the compound unit `m^1`, never the declared unit `m`.
    assert_eq!(quotient.unit().domain(), UnitDomain::Compound);
    assert_ne!(quotient.unit(), &units.m);

    // Ordering and FR-149 equality over two compound operands: checking
    // resolves the formed unit, and the checked equality evaluates with it.
    for (operator, left, right, expected) in [
        (BinaryOperator::Less, "x", "y", true),
        (BinaryOperator::Equal, "x", "y", false),
        (BinaryOperator::Equal, "x", "x", true),
        (BinaryOperator::NotEqual, "x", "y", true),
        (BinaryOperator::NotEqual, "x", "x", false),
    ] {
        let compared = run_in(
            &package,
            &parameters,
            &binary(operator, times_t(left), times_t(right)),
            None,
            arguments(),
        );
        completed_as(&compared, &Value::Boolean(expected));
    }
}

#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[trace("FSpec-TC-193", "FSpec-FR-148-AC-6")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-13")]
#[trace("TC-1091", "FR-397-AC-14")]
#[test]
fn x05_ieee_arithmetic_records_flags_and_float_ordering_composes() {
    let package = expression_package(TypeEnvironment::default(), true);
    let double = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
    let parameters = [
        ("f", copy_type(&double)),
        ("g", copy_type(&double)),
        ("h", ValueType::Float(FloatType::exact(IeeeWidth::Binary32))),
        ("i", ValueType::Integer),
    ];
    let one = IeeeValue::binary64(0x3ff0_0000_0000_0000);
    let three = IeeeValue::binary64(0x4008_0000_0000_0000);
    let arguments = |left, right| {
        vec![
            Value::Float(left),
            Value::Float(right),
            Value::Float(IeeeValue::binary32(0)),
            int(0),
        ]
    };
    let divide = operation(BinaryOperator::Divide, "f", "g");
    // An omitted rounding spelling is strict `exact`: `1 / 3` refuses.
    let (inexact, inexact_losses) =
        run_in_losses(&package, &parameters, &divide, None, arguments(one, three));
    assert!(matches!(
        inexact,
        filament_exact::Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::IeeeNotExact { .. }
        )))
    ));
    assert!(inexact_losses.is_empty());
    let (infinite, infinite_losses) = run_in_losses(
        &package,
        &parameters,
        &divide,
        None,
        arguments(one, IeeeValue::binary64(0)),
    );
    completed_as(
        &infinite,
        &Value::Float(IeeeValue::binary64(0x7ff0_0000_0000_0000)),
    );
    // FR-090-OQ-3 (ruled option A): `Evaluation.losses` carries the
    // `DivideByZero` flag this division records.
    match infinite_losses.as_slice() {
        [LocatedLoss {
            loss: ValueLoss::IeeeFlags(flags),
            ..
        }] => assert!(flags.contains(IeeeFlag::DivideByZero)),
        other => panic!("one flag record, not {other:?}"),
    }

    let negative_zero = IeeeValue::binary64(0x8000_0000_0000_0000);
    let (exact, exact_losses) = run_in_losses(
        &package,
        &parameters,
        &Expression::convert(
            crate::support::type_form::type_form(&rational_type(0, 0, 1, 1)),
            operand("f"),
        ),
        None,
        arguments(negative_zero, three),
    );
    completed_as(&exact, &rational(0, 1));
    // FR-090-OQ-3 (ruled option A): `Evaluation.losses` carries the
    // `NegativeZeroSign` loss this conversion records.
    assert!(matches!(
        exact_losses.as_slice(),
        [LocatedLoss {
            loss: ValueLoss::IeeeExact(IeeeExactLoss::NegativeZeroSign),
            ..
        }]
    ));

    let cause = |package: &CheckedPackage, expression: &Expression| {
        refused(check_in(
            package,
            &parameters,
            expression,
            None,
            CheckMode::Kernel,
        ))
    };
    let ill = |cause| CheckCause::IllTyped(cause);
    // FR-397-AC-12: a same-type float ordering checks as the IEEE
    // comparison composition; unlike widths are a mismatch.
    assert!(check_in(
        &package,
        &parameters,
        &operation(BinaryOperator::Less, "f", "g"),
        None,
        CheckMode::Kernel,
    )
    .is_ok());
    let width_mismatch = cause(&package, &operation(BinaryOperator::Less, "f", "h"));
    assert_cause_eq!(
        width_mismatch,
        CheckCause::OperandTypeMismatch {
            operator: BinaryOperator::Less,
            left_type: Box::new(copy_type(&double)),
            right_type: Box::new(ValueType::Float(FloatType::exact(IeeeWidth::Binary32))),
        }
    );
    assert_eq!(
        width_mismatch.catalog_code(),
        Some(filament_semantic_value::catalog::CatalogCode::new(
            "ill_typed",
            "type-mismatch",
        ))
    );
    // FR-397-AC-14: an admitted IEEE profile makes unary negation valid;
    // it flips the sign bit without recording a loss.
    let negate_float = negation("f");
    assert!(check_in(
        &package,
        &parameters,
        &negate_float,
        None,
        CheckMode::Kernel,
    )
    .is_ok());
    let (negated, negated_losses) = run_in_losses(
        &package,
        &parameters,
        &negate_float,
        None,
        arguments(one, three),
    );
    completed_as(
        &negated,
        &Value::Float(IeeeValue::binary64(0xbff0_0000_0000_0000)),
    );
    assert!(negated_losses.is_empty());
    assert_cause_eq!(
        cause(&package, &operation(BinaryOperator::Add, "f", "h")),
        ill(IllTypedCause::TypeMismatch)
    );
    // FR-397-AC-6, FR-397-AC-12: arithmetic or ordering over a float and an
    // exact type is a mismatch.
    for operator in [BinaryOperator::Add, BinaryOperator::Less] {
        let exact_type_mismatch = cause(&package, &operation(operator, "f", "i"));
        assert_cause_eq!(
            exact_type_mismatch,
            CheckCause::OperandTypeMismatch {
                operator,
                left_type: Box::new(copy_type(&double)),
                right_type: Box::new(ValueType::Integer),
            }
        );
        assert_eq!(
            exact_type_mismatch.catalog_code(),
            Some(filament_semantic_value::catalog::CatalogCode::new(
                "ill_typed",
                "type-mismatch",
            ))
        );
    }
    assert_cause_eq!(
        cause(&plain_package(), &operation(BinaryOperator::Add, "f", "g")),
        CheckCause::IeeeProfileNotAdmitted
    );
}

/// The connectives under `node`: whether each is one the checker synthesized
/// (true) or one the source wrote (false), by the origin the node carries.
fn connective_sites(node: filament_checked::CheckedNode<'_>, found: &mut Vec<bool>) {
    use filament_checked::node::{ConnectiveOrigin, NodeKind};
    match node.kind() {
        NodeKind::Connective(_, origin, left, right) => {
            found.push(matches!(origin, ConnectiveOrigin::Synthesized));
            connective_sites(node.at(*left), found);
            connective_sites(node.at(*right), found);
        }
        NodeKind::Not(operand) => connective_sites(node.at(*operand), found),
        NodeKind::Let { value, body, .. } => {
            connective_sites(node.at(*value), found);
            connective_sites(node.at(*body), found);
        }
        _ => {}
    }
}

/// FR-265 records a decision for each authored `and`, `or`, `implies` and
/// `if`; the connectives a float ordering lowers to carry the synthesized
/// origin, which is how the evaluator tells them from authored ones.
#[trace("FSpec-TC-193", "FSpec-FR-148-AC-8")]
#[trace("TC-1091", "FR-397-AC-12")]
#[test]
fn a_float_ordering_adds_no_connective_a_decision_could_attach_to() {
    let package = expression_package(TypeEnvironment::default(), true);
    let double = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
    let parameters = [("f", copy_type(&double)), ("g", double)];
    let checked = |expression: &Expression| {
        check_in(&package, &parameters, expression, None, CheckMode::Kernel)
            .expect("the expression checks")
    };
    for operator in [
        BinaryOperator::Less,
        BinaryOperator::LessOrEqual,
        BinaryOperator::Greater,
        BinaryOperator::GreaterOrEqual,
    ] {
        let ordering = operation(operator, "f", "g");
        let mut sites = Vec::new();
        connective_sites(checked(&ordering).term().body().root(), &mut sites);
        assert!(!sites.is_empty() && sites.iter().all(|synthetic| *synthetic));
        // Written inside an `and`, only the written connective is one a
        // decision attaches to.
        let both = Expression::binary(BinaryOperator::And, ordering.clone(), ordering);
        let mut sites = Vec::new();
        connective_sites(checked(&both).term().body().root(), &mut sites);
        assert_eq!(sites.iter().filter(|synthetic| !**synthetic).count(), 1);
    }
}

fn record(name: &str, fields: Vec<(&str, Expression)>) -> Expression {
    Expression::record(
        name.to_owned(),
        fields
            .into_iter()
            .map(|(field, value)| (field.to_owned(), Some(value)))
            .collect(),
    )
}

fn plus_one(spelling: &str) -> Expression {
    Expression::binary(
        BinaryOperator::Add,
        operand(spelling),
        Expression::integer(1_i64),
    )
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-7")]
#[test]
fn e20_source_order_row_evaluates_fields_in_declaration_order() {
    let types = environment(
        [CompositeDeclaration::new(
            key("Two"),
            "Two",
            CompositeShape::Record(vec![
                FieldDeclaration::new("a", ValueType::Integer, Presence::Required),
                FieldDeclaration::new("b", ValueType::Integer, Presence::Required),
            ]),
        )],
        [],
    )
    .unwrap();
    let graph = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types;
        declarations.functions = vec![FunctionDeclaration::new(
            "pick".to_owned(),
            vec![(
                "n".to_owned(),
                crate::support::type_form::type_form(&int_type(0, 1)),
            )],
            crate::support::type_form::type_form(&ValueType::Integer),
            None,
            operand("n"),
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
    let package = CheckedPackage::link(graph);
    let parameters = [("p", ValueType::Integer)];
    // `eA = pick(p)` refuses its `Int[0,1]` argument before `function.call`;
    // `eB = p + 1` stops on the three-bit integer limit, since `p + 1 = 8`
    // needs four.
    let e_a = || Expression::call("pick".to_owned(), vec![operand("p")]);
    let right = || record("Two", vec![("a", plus_one("p")), ("b", plus_one("p"))]);
    let compare = |left: Expression| Expression::binary(BinaryOperator::Equal, left, right());

    let three_bits = route::bounds_of(filament_exact::ValueLimits {
        integer_bits: 3,
        ..route::LIMITS
    });
    let (refused, _) = run_under(
        &three_bits,
        &package,
        &parameters,
        &compare(record("Two", vec![("b", plus_one("p")), ("a", e_a())])),
        None,
        vec![int(7)],
    );
    assert!(matches!(
        refused,
        filament_exact::Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            filament_exact::Refusal::IntegerOutOfDomain { .. }
        )))
    ));

    let (incomplete, _) = run_under(
        &three_bits,
        &package,
        &parameters,
        &compare(record(
            "Two",
            vec![("b", plus_one("p")), ("a", operand("p"))],
        )),
        None,
        vec![int(7)],
    );
    assert!(matches!(
        incomplete,
        filament_exact::Outcome::Stopped(Stop::ValueLimit {
            limit: filament_exact::LimitKind::IntegerBits,
            ..
        })
    ));
}

#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn e26_let_bound_conversions_are_ordinary_conversions() {
    let package = plain_package();
    let let_equal = |target: ValueType| {
        Expression::let_in(
            "x".to_owned(),
            Expression::convert(crate::support::type_form::type_form(&target), operand("e")),
            operation(BinaryOperator::Equal, "x", "d"),
        )
    };

    let whole = [("e", decimal_type(0, 9, 0, 0)), ("d", int_type(0, 9))];
    let (evaluation, evaluation_losses) = run_in_losses(
        &package,
        &whole,
        &let_equal(int_type(0, 9)),
        None,
        vec![decimal(3, 0), int(3)],
    );
    completed_as(&evaluation, &Value::Boolean(true));
    assert!(evaluation_losses.is_empty());

    // E04's `r` and `d`: no equality conversion, but an ordinary FR-140 one.
    let target = decimal_type_mode(0, 100, 2, 2, RoundingMode::NearestEven);
    let thirds = [("e", rational_type(0, 1, 1, 3)), ("d", copy_type(&target))];
    let (evaluation, evaluation_losses) = run_in_losses(
        &package,
        &thirds,
        &let_equal(copy_type(&target)),
        None,
        vec![rational(1, 3), decimal(33, 2)],
    );
    completed_as(&evaluation, &Value::Boolean(true));
    // FR-090-OQ-3 (ruled option A): `Evaluation.losses` carries this
    // conversion's own decimal loss.
    match evaluation_losses.as_slice() {
        [LocatedLoss {
            location,
            loss: ValueLoss::Decimal(_),
        }] => assert_eq!(location.path(), vec![0]),
        other => panic!("one decimal loss, not {other:?}"),
    }
    let direct = Expression::binary(
        BinaryOperator::Equal,
        Expression::convert(crate::support::type_form::type_form(&target), operand("e")),
        operand("d"),
    );
    assert_cause_eq!(
        refused(check_in(
            &package,
            &thirds,
            &direct,
            None,
            CheckMode::Kernel
        )),
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    );
}

/// FR-093-AC-31: a converted equality operand is checked as its own typed
/// conversion node, so evaluation converts it once and compares the
/// converted values: `=` and `!=`, the converted operand on either side,
/// equal and unequal values, across the numeric families.
#[trace("FR-093-AC-31", "TC-415")]
#[test]
fn a_converted_equality_operand_is_converted_once_and_compared() {
    let package = plain_package();
    let dec = decimal_type(-1000, 1000, 0, 2);
    let rat = rational_type(-100, 100, 1, 1);
    let wide = int_type(-200, 200);
    let source = int_type(-100, 100);
    let convert = |target: &ValueType| {
        Expression::convert(crate::support::type_form::type_form(target), operand("a"))
    };
    // (peer type, peer equal to 3, peer not equal to 3)
    let peers = [
        (copy_type(&dec), decimal(300, 2), decimal(301, 2)),
        (copy_type(&rat), rational(3, 1), rational(4, 1)),
        (copy_type(&wide), int(3), int(4)),
    ];
    for (peer_type, same, other) in peers {
        let parameters = [("a", copy_type(&source)), ("b", copy_type(&peer_type))];
        for operator in [BinaryOperator::Equal, BinaryOperator::NotEqual] {
            for converted_first in [true, false] {
                let (left, right) = if converted_first {
                    (convert(&peer_type), operand("b"))
                } else {
                    (operand("b"), convert(&peer_type))
                };
                let expression = Expression::binary(operator, left, right);
                for (peer, equal) in [(&same, true), (&other, false)] {
                    let (outcome, _) = run_in_losses(
                        &package,
                        &parameters,
                        &expression,
                        None,
                        vec![int(3), copy(peer)],
                    );
                    let expected = equal == (operator == BinaryOperator::Equal);
                    completed_as(&outcome, &Value::Boolean(expected));
                }
            }
        }
    }
}

/// FSpec FR-149 "Equality conversions": `admits_equality_conversion` admits the
/// identical type and the closed table only. `String` and `Text[..]` convert in
/// neither direction, no float width converts to another or to an exact type,
/// and every float-bearing composite admits only itself; `=` over a `String`
/// and a `Text` operand is `ill_typed`/`type-mismatch`, never
/// `operator-ineligible`.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-22")]
#[test]
fn admits_equality_conversion_is_exactly_the_closed_table() {
    use filament_semantic_value::declaration::admits_equality_conversion;
    use filament_semantic_value::quantity::UnitScope;

    let table = UnitTable::default();
    let scope = UnitScope::new(&table);
    let string = ValueType::String;
    let text = ValueType::Text(text_type(TextProfile::Nfc));
    let single = ValueType::Float(FloatType::exact(IeeeWidth::Binary32));
    let double = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
    let float_record = ValueType::Composite(key("F"));
    let float_set =
        collection_value_type(&collection_type(CollectionKind::Set, copy_type(&double), 2));
    for identical in [&string, &text, &single, &double, &float_record, &float_set] {
        assert!(
            built(admits_equality_conversion(
                identical,
                identical,
                &scope,
                &bounds(),
                &storage()
            )),
            "{identical:?}"
        );
    }
    for (source, target) in [
        (&string, &text),
        (&text, &string),
        (&single, &double),
        (&double, &single),
        (&double, &ValueType::Integer),
        (&int_type(0, 3), &double),
    ] {
        assert!(
            !built(admits_equality_conversion(
                source,
                target,
                &scope,
                &bounds(),
                &storage()
            )),
            "{source:?} -> {target:?}"
        );
    }

    let env = TypeEnvironment::default();
    let mismatch = Err(IllTyped {
        cause: IllTypedCause::TypeMismatch,
    });
    assert_eq!(check(&env, &string, &text), mismatch);
    assert_eq!(check(&env, &text, &string), mismatch);
}

/// FSpec FR-149-AC-9 and AC-25/26: float-bearing composites and collections
/// are admitted under the settled IEEE equality matrix.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-9")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-25")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-26")]
#[test]
fn e28b_equality_on_float_bearing_types_is_admitted() {
    let env = environment(
        [CompositeDeclaration::new(
            key("F"),
            "F",
            CompositeShape::Record(vec![FieldDeclaration::new(
                "x",
                ValueType::Float(FloatType::exact(IeeeWidth::Binary32)),
                Presence::Required,
            )]),
        )],
        [],
    )
    .unwrap();
    let float = ValueType::Float(FloatType::exact(IeeeWidth::Binary32));
    let set = collection_value_type(&collection_type(
        CollectionKind::Set,
        ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
        2,
    ));
    assert!(env.try_check_type(&set, &bounds(), &storage()).is_ok());
    for value_type in [float, ValueType::Composite(key("F")), set] {
        assert!(
            check(&env, &value_type, &value_type).is_ok(),
            "{value_type:?}"
        );
    }
}

/// FSpec FR-149's `Map` row: two maps of one map type admit `=`; maps that
/// differ in bound or key type stay `type-mismatch`.
#[trace("TC-1822", "FR-680-AC-3", "FSpec-FR-149-AC-28")]
#[test]
fn map_equality_is_admitted_over_one_map_type() {
    let env = TypeEnvironment::default();
    let map = |key: ValueType, maximum: Option<u64>| {
        built(ValueType::map(
            filament_exact::MapType::new(key, ValueType::Integer, maximum.map(|max| bound(0, max)))
                .expect("a scalar key"),
            &bounds(),
            &storage(),
        ))
    };
    let bounded = map(int_type(0, 3), Some(4));
    assert!(check(&env, &bounded, &bounded).is_ok());
    assert_eq!(
        check(&env, &bounded, &map(int_type(0, 3), None)).map(|_| ()),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
    assert_eq!(
        check(&env, &bounded, &map(int_type(0, 4), Some(4))).map(|_| ()),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
}

// ---- QSL-2057: the FR-149 equality-conversion table, with random bounds -----
//
// The oracle is an exact rational reference written here: a type is a membership
// predicate over exact rationals (`n/d` in lowest terms, `i128`), a conversion
// between numeric families keeps the rational and a conversion between quantity
// units multiplies by the ratio of the two unit factors. The table
// (`admits_equality_conversion`) and the checker are the code under test.

mod table_properties {
    use super::*;
    use proptest::prelude::*;
    use proptest::strategy::ValueTree;

    /// A numeric type, drawn with random bounds, before it is a `ValueType`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Ty {
        Integer,
        Int(i64, i64),
        Rat(i64, i64, i64, i64),
        Dec(i64, i64, u32, u32),
        F32,
        F64,
        /// 0 = metre, 1 = centimetre, 2 = second.
        Qty(u8),
        Opt(Box<Ty>),
    }

    /// An exact rational in lowest terms with a positive denominator.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Q {
        n: i128,
        d: i128,
    }

    fn gcd(a: i128, b: i128) -> i128 {
        if b == 0 {
            a.abs()
        } else {
            gcd(b, a % b)
        }
    }

    impl Q {
        pub fn new(n: i128, d: i128) -> Self {
            let g = gcd(n, d).max(1);
            let sign = if d < 0 { -1 } else { 1 };
            Self {
                n: sign * n / g,
                d: sign * d / g,
            }
        }
        fn times(self, other: Self) -> Self {
            Self::new(self.n * other.n, self.d * other.d)
        }
    }

    fn pow10(k: u32) -> i128 {
        10i128.pow(k)
    }

    /// Quantity unit: (dimension, factor to the dimension's reference unit).
    fn unit(index: u8) -> (u8, Q) {
        match index {
            0 => (0, Q::new(1, 1)),
            1 => (0, Q::new(1, 100)),
            _ => (1, Q::new(1, 1)),
        }
    }

    /// Whether `q` is a member of `ty`, from the declarations alone.
    pub fn member(ty: &Ty, q: Q) -> bool {
        match ty {
            Ty::Integer => q.d == 1,
            Ty::Int(lo, hi) => q.d == 1 && i128::from(*lo) <= q.n && q.n <= i128::from(*hi),
            Ty::Rat(nl, nu, dl, du) => {
                i128::from(*nl) <= q.n
                    && q.n <= i128::from(*nu)
                    && i128::from(*dl) <= q.d
                    && q.d <= i128::from(*du)
            }
            Ty::Dec(lo, hi, smin, smax) => match decimal_form(q, *smin) {
                Some((c, s)) => s <= *smax && i128::from(*lo) <= c && c <= i128::from(*hi),
                None => false,
            },
            Ty::Qty(_) => true,
            Ty::F32 | Ty::F64 | Ty::Opt(_) => false,
        }
    }

    /// `(coefficient, scale)` with `scale = max(minimal scale, smin)`, when `q` is decimal.
    fn decimal_form(q: Q, smin: u32) -> Option<(i128, u32)> {
        let mut scale = 0u32;
        while pow10(scale) % q.d != 0 {
            scale += 1;
            if scale > 12 {
                return None;
            }
        }
        let scale = scale.max(smin);
        Some((q.n * (pow10(scale) / q.d), scale))
    }

    /// The rational a member of `from` becomes when converted into `to`, per the
    /// reference rules; `None` when the standard defines no conversion.
    fn converted(from: &Ty, to: &Ty, q: Q) -> Option<Q> {
        let numeric = |ty: &Ty| matches!(ty, Ty::Integer | Ty::Int(..) | Ty::Rat(..) | Ty::Dec(..));
        match (from, to) {
            (Ty::Qty(a), Ty::Qty(b)) => {
                let ((da, fa), (db, fb)) = (unit(*a), unit(*b));
                (da == db).then(|| q.times(Q::new(fa.n * fb.d, fa.d * fb.n)))
            }
            (a, b) if numeric(a) && numeric(b) => Some(q),
            (a, b) if a == b => Some(q),
            _ => None,
        }
    }

    /// Boundary values of a type, one step inside and outside each limit.
    fn limits(ty: &Ty) -> Vec<Q> {
        let around = |lo: i64, hi: i64| {
            [lo - 1, lo, lo + 1, hi - 1, hi, hi + 1, 0, 1, -1]
                .into_iter()
                .map(i128::from)
                .collect::<Vec<_>>()
        };
        match ty {
            Ty::Integer => [0, 1, -1, 300, -300, 70_000]
                .into_iter()
                .map(|n| Q::new(n, 1))
                .collect(),
            Ty::Int(lo, hi) => around(*lo, *hi).into_iter().map(|n| Q::new(n, 1)).collect(),
            Ty::Rat(nl, nu, dl, du) => {
                let denominators = [*dl, dl + 1, du - 1, *du, du + 1, 1, 2, 3];
                around(*nl, *nu)
                    .into_iter()
                    .flat_map(|n| {
                        denominators
                            .into_iter()
                            .filter(|d| *d >= 1)
                            .map(move |d| Q::new(n, i128::from(d)))
                    })
                    .collect()
            }
            Ty::Dec(lo, hi, smin, smax) => {
                let scales = [*smin, *smax, smax + 1, 0, 1, 2];
                around(*lo, *hi)
                    .into_iter()
                    .flat_map(|c| scales.into_iter().map(move |s| Q::new(c, pow10(s))))
                    .collect()
            }
            Ty::Qty(_) => [(0, 1), (1, 1), (-1, 1), (7, 3), (100, 1)]
                .into_iter()
                .map(|(n, d)| Q::new(n, d))
                .collect(),
            Ty::F32 | Ty::F64 | Ty::Opt(_) => Vec::new(),
        }
    }

    /// Members of `source` worth converting: the limits of both types, kept when `source` has them.
    pub fn samples(source: &Ty, target: &Ty) -> Vec<Q> {
        let mut out: Vec<Q> = Vec::new();
        for q in limits(source).into_iter().chain(limits(target)) {
            if member(source, q) && !out.contains(&q) {
                out.push(q);
            }
        }
        out
    }

    fn value_type(ty: &Ty, units: &Units) -> ValueType {
        match ty {
            Ty::Integer => ValueType::Integer,
            Ty::Int(lo, hi) => int_type(*lo, *hi),
            Ty::Rat(a, b, c, d) => rational_type(*a, *b, *c, *d),
            Ty::Dec(lo, hi, smin, smax) => {
                decimal_type(*lo, *hi, u64::from(*smin), u64::from(*smax))
            }
            Ty::F32 => ValueType::Float(FloatType::exact(IeeeWidth::Binary32)),
            Ty::F64 => ValueType::Float(FloatType::exact(IeeeWidth::Binary64)),
            Ty::Qty(0) => ValueType::Quantity(units.m.clone()),
            Ty::Qty(1) => ValueType::Quantity(units.cm.clone()),
            Ty::Qty(_) => ValueType::Quantity(units.s.clone()),
            Ty::Opt(member) => option_type(value_type(member, units)),
        }
    }

    /// The runtime value of `q` as a member of `ty`.
    fn value_of(ty: &Ty, q: Q, units: &Units) -> Option<Value> {
        let big = |n: i128| Integer::from(i64::try_from(n).expect("small reference values"));
        match ty {
            Ty::Integer | Ty::Int(..) => (q.d == 1).then(|| Value::Integer(big(q.n))),
            Ty::Rat(..) => Some(Value::Rational(kernel::rational(big(q.n), big(q.d)).ok()?)),
            Ty::Dec(_, _, smin, _) => {
                let (c, s) = decimal_form(q, *smin)?;
                Some(Value::Decimal(kernel::decimal(big(c), s)))
            }
            Ty::Qty(index) => {
                let id = match index {
                    0 => units.m.clone(),
                    1 => units.cm.clone(),
                    _ => units.s.clone(),
                };
                Some(Value::Quantity(Quantity::new(
                    kernel::rational(big(q.n), big(q.d)).ok()?,
                    id,
                )))
            }
            Ty::F32 | Ty::F64 | Ty::Opt(_) => None,
        }
    }

    /// The code under test: the shared kernel's table.
    pub fn real_table(units: &Units, source: &Ty, target: &Ty) -> bool {
        use filament_semantic_value::declaration::admits_equality_conversion;
        use filament_semantic_value::quantity::UnitScope;
        built(admits_equality_conversion(
            &value_type(source, units),
            &value_type(target, units),
            &UnitScope::new(&units.table),
            &bounds(),
            &storage(),
        ))
    }

    // ---- generators ------------------------------------------------------

    fn scalar() -> BoxedStrategy<Ty> {
        prop_oneof![
            1 => Just(Ty::Integer),
            4 => (-50i64..=50, 0i64..=400).prop_map(|(lo, w)| Ty::Int(lo, lo + w)),
            3 => (-20i64..=20, 0i64..=40, 1i64..=4, 0i64..=8)
                .prop_map(|(nl, w, dl, dw)| Ty::Rat(nl, nl + w, dl, dl + dw)),
            3 => (-50i64..=50, 0i64..=400, 0u32..=3, 0u32..=3)
                .prop_map(|(lo, w, smin, sw)| Ty::Dec(lo, lo + w, smin, smin + sw)),
            1 => Just(Ty::F32),
            1 => Just(Ty::F64),
            1 => (0u8..3).prop_map(Ty::Qty),
        ]
        .boxed()
    }

    /// A target near `source`: the same family with bounds moved by a few steps, or
    /// another numeric family whose bounds start from the source's bounds.
    fn near(source: &Ty, moves: [i64; 4], family: u8) -> Ty {
        let [a, b, c, d] = moves;
        let widen = |lo: i64, hi: i64| (lo - a.abs(), hi + b.abs());
        let shift = |lo: i64, hi: i64| (lo + a, hi + b);
        match (source, family % 4) {
            (Ty::Int(lo, hi), 0) => {
                let (l, h) = shift(*lo, *hi);
                Ty::Int(l.min(h), h.max(l))
            }
            (Ty::Int(lo, hi), 1) => {
                let (l, h) = widen(*lo, *hi);
                Ty::Rat(l, h, 1, 1 + c.abs() % 3)
            }
            (Ty::Int(lo, hi), 2) => {
                let s = (d.unsigned_abs() % 3) as u32;
                let (l, h) = widen(*lo, *hi);
                Ty::Dec(l * pow10(s) as i64, h * pow10(s) as i64 + c, s, s + 1)
            }
            (Ty::Rat(nl, nu, dl, du), 0) => {
                let (l, h) = shift(*nl, *nu);
                Ty::Rat(
                    l.min(h),
                    h.max(l),
                    (*dl + c % 2).max(1),
                    (*du + d % 3).max(*dl).max(1),
                )
            }
            (Ty::Rat(nl, nu, _, du), _) if *du == 1 => {
                let (l, h) = shift(*nl, *nu);
                Ty::Int(l.min(h), h.max(l))
            }
            (Ty::Dec(lo, hi, smin, smax), 0) => {
                let (l, h) = shift(*lo, *hi);
                let (l, h) = (l.min(h), h.max(l));
                Ty::Dec(
                    l,
                    h,
                    smin.saturating_sub((c.unsigned_abs() % 2) as u32),
                    smax + (d.unsigned_abs() % 2) as u32,
                )
            }
            (Ty::Dec(lo, hi, smin, smax), 1) => {
                let _ = (smin, smax);
                let (l, h) = shift(*lo, *hi);
                Ty::Rat(l.min(h) * 10, h.max(l) * 10, 1, 10 + c.abs() % 5)
            }
            (Ty::Dec(lo, hi, 0, 0), _) => {
                let (l, h) = shift(*lo, *hi);
                Ty::Int(l.min(h), h.max(l))
            }
            (Ty::Qty(u), _) => Ty::Qty(((i64::from(*u) + a.abs()) % 3) as u8),
            (other, _) => other.clone(),
        }
    }

    pub fn pairs() -> BoxedStrategy<(Ty, Ty)> {
        let source = prop_oneof![
            8 => scalar(),
            1 => scalar().prop_map(|ty| Ty::Opt(Box::new(ty))),
        ];
        let target = (
            source,
            (-6i64..=6, -6i64..=6, -6i64..=6, -6i64..=6),
            0u8..4,
            scalar(),
            0u8..4,
        )
            .prop_map(|(source, moves, family, other, pick)| {
                let near_target = match &source {
                    Ty::Opt(inner) => Ty::Opt(Box::new(near(inner, moves.into(), family))),
                    _ => near(&source, moves.into(), family),
                };
                let target = match pick {
                    0 => other,
                    1 => source.clone(),
                    _ => near_target,
                };
                (source, target)
            });
        target.boxed()
    }

    fn environment(units: &Units) -> TypeEnvironment {
        TypeEnvironment::default().with_units(copy_table(&units.table))
    }

    /// P1 on one pair: when `admits` says the conversion is a row, the real checker
    /// accepts the converted equality and every sampled member compares equal to its image.
    pub fn conversion_loses_nothing(
        units: &Units,
        admits: &dyn Fn(&Ty, &Ty) -> bool,
        source: &Ty,
        target: &Ty,
    ) -> Result<(), String> {
        if !admits(source, target) {
            return Ok(());
        }
        let env = environment(units);
        let (from, to) = (value_type(source, units), value_type(target, units));
        let checked = check_operands(
            &env,
            EqualityOperator::Equal,
            EqualityOperand::converted(from, copy_type(&to)),
            EqualityOperand::typed(to),
        )
        .map_err(|refusal| {
            format!("{source:?} -> {target:?} admitted but the checker refuses `=`: {refusal:?}")
        })?;
        for q in samples(source, target) {
            let Some(image) = converted(source, target, q) else {
                continue;
            };
            if !member(target, image) {
                continue; // reported by `lossy_conversions_are_not_admitted`
            }
            let (Some(left), Some(right)) =
                (value_of(source, q, units), value_of(target, image, units))
            else {
                continue;
            };
            let outcome = checked.evaluate(&env, &left, &right, &bounds(), &storage());
            if outcome != Outcome::Completed(true) {
                return Err(format!(
                    "{source:?} -> {target:?}: member {q:?} = {left:?} and its image {right:?} do not compare equal: {outcome:?}"
                ));
            }
        }
        Ok(())
    }

    /// P2 on one pair: a member of `source` that the reference says does not survive
    /// conversion, found among the boundary samples, while `admits` still says yes.
    pub fn lossy_member_admitted(
        admits: &dyn Fn(&Ty, &Ty) -> bool,
        source: &Ty,
        target: &Ty,
    ) -> Option<String> {
        if !admits(source, target) {
            return None;
        }
        let non_numeric = |ty: &Ty| matches!(ty, Ty::F32 | Ty::F64 | Ty::Opt(_));
        if source != target && (non_numeric(source) || non_numeric(target)) {
            return Some(format!(
                "{source:?} -> {target:?}: the standard's table admits only the identical type for floats and options"
            ));
        }
        samples(source, target).into_iter().find_map(|q| {
            let lost = match converted(source, target, q) {
                None => true,
                Some(image) => !member(target, image),
            };
            lost.then(|| format!("{source:?} -> {target:?} admitted, but the member {q:?} is lost"))
        })
    }

    /// P2's other direction (completeness): a pair the reference says is exactly representable,
    /// that is every boundary sample of the source survives into the target (or the two types are
    /// identical), found while `admits` says no. Floats and options convert only to the identical
    /// type, so they are lossless only when `source == target`.
    pub fn lossless_pair_refused(
        admits: &dyn Fn(&Ty, &Ty) -> bool,
        source: &Ty,
        target: &Ty,
    ) -> Option<String> {
        if admits(source, target) {
            return None;
        }
        let lossless = if source == target {
            true
        } else if matches!(source, Ty::F32 | Ty::F64 | Ty::Opt(_))
            || matches!(target, Ty::F32 | Ty::F64 | Ty::Opt(_))
        {
            false
        } else {
            let members = samples(source, target);
            !members.is_empty()
                && members.into_iter().all(|q| {
                    converted(source, target, q).is_some_and(|image| member(target, image))
                })
        };
        lossless.then(|| {
            format!("{source:?} -> {target:?} is exactly representable, but the table refuses it")
        })
    }

    fn config() -> proptest::test_runner::Config {
        fsl_proptest_policy::config(256)
    }

    /// Provenance: QSL-2057 P1 (FR-149-AC-10). Every admitted pair converts every sampled member without loss.
    #[test]
    fn admitted_conversions_lose_nothing() {
        let units = units();
        let admits = |s: &Ty, t: &Ty| real_table(&units, s, t);
        fsl_proptest_policy::run(
            "admitted_conversions_lose_nothing",
            config(),
            &pairs(),
            |(source, target)| {
                conversion_loses_nothing(&units, &admits, &source, &target)
                    .map_err(TestCaseError::fail)
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2057 P2 (FR-149-AC-10). A pair with a lossy member is not admitted.
    #[test]
    fn lossy_conversions_are_not_admitted() {
        let units = units();
        let admits = |s: &Ty, t: &Ty| real_table(&units, s, t);
        fsl_proptest_policy::run(
            "lossy_conversions_are_not_admitted",
            config(),
            &pairs(),
            |(source, target)| match lossy_member_admitted(&admits, &source, &target) {
                Some(why) => Err(TestCaseError::fail(why)),
                None => Ok(()),
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2057 P2, completeness direction (FR-149-AC-10). A pair the reference says is
    /// exactly representable is admitted: the table is not needlessly strict.
    #[test]
    fn lossless_conversions_are_admitted() {
        let units = units();
        let admits = |s: &Ty, t: &Ty| real_table(&units, s, t);
        fsl_proptest_policy::run(
            "lossless_conversions_are_admitted",
            config(),
            &pairs(),
            |(source, target)| match lossless_pair_refused(&admits, &source, &target) {
                Some(why) => Err(TestCaseError::fail(why)),
                None => Ok(()),
            },
        )
        .unwrap();
    }

    /// Provenance: QSL-2057 negative. A table without the widening row `Int[0, 3]` to `Int[0, 9]`
    /// fails the completeness property with that pair named, and a table that keeps it does not.
    #[test]
    fn a_missing_row_is_caught() {
        let units = units();
        let (narrow, wide) = (Ty::Int(0, 3), Ty::Int(0, 9));
        let missing = |s: &Ty, t: &Ty| real_table(&units, s, t) && !(s == &narrow && t == &wide);
        let named =
            lossless_pair_refused(&missing, &narrow, &wide).expect("the missing row is caught");
        assert!(named.contains("Int(0, 3) -> Int(0, 9)"), "{named}");
        let real = |s: &Ty, t: &Ty| real_table(&units, s, t);
        assert_eq!(lossless_pair_refused(&real, &narrow, &wide), None);
    }

    /// The generator reaches both admitted and refused rows; the rates are printed.
    #[test]
    fn pair_generator_reaches_admitted_and_refused_rows() {
        let units = units();
        let mut runner = proptest::test_runner::TestRunner::new(config());
        let strategy = pairs();
        let (mut admitted, mut lossy_refused, total) = (0, 0, 512);
        for _ in 0..total {
            let (s, t) = strategy.new_tree(&mut runner).unwrap().current();
            if real_table(&units, &s, &t) {
                admitted += 1;
            } else if s != t {
                lossy_refused += 1;
            }
        }
        eprintln!("pair generator: {admitted}/{total} admitted, {lossy_refused}/{total} refused");
        assert!(
            admitted * 5 >= total,
            "admitted rows under 20%: {admitted}/{total}"
        );
        assert!(
            lossy_refused * 5 >= total,
            "refused rows under 20%: {lossy_refused}/{total}"
        );
    }

    /// A hand-written wrong table: the real rows, plus `Int[a,b]` to `Int[c,d]` whenever the ranges overlap.
    fn wrong_table(units: &Units) -> impl Fn(&Ty, &Ty) -> bool + '_ {
        move |source, target| {
            real_table(units, source, target)
                || matches!((source, target),
                    (Ty::Int(a, b), Ty::Int(c, d)) if a <= d && c <= b)
        }
    }

    /// Provenance: QSL-2057 negative. `Int[0, 300]` to `Int[0, 255]` as a table row fails
    /// P2 with the lost member named, and a random wrong row shrinks to a small `Int` pair.
    #[test]
    #[trace("FSpec-FR-149-AC-10")]
    fn wrong_row_is_caught() {
        let units = units();
        let wrong = wrong_table(&units);
        let named = lossy_member_admitted(&wrong, &Ty::Int(0, 300), &Ty::Int(0, 255))
            .expect("the wrong row must be caught");
        assert!(
            named.contains("Int(0, 300)") && named.contains("is lost"),
            "{named}"
        );
        // P1 sees it too, through the real checker. Generate a wider source range while keeping
        // the target fixed so shrinking retains a lossy row and reaches the ticket's exact pair.
        let mut p1_config = config();
        p1_config.failure_persistence = None;
        let p1 = (0i64..=300).prop_map(|extra| (Ty::Int(0, 300 + extra), Ty::Int(0, 255)));
        let outcome =
            fsl_proptest_policy::run("wrong_row_p1_is_caught", p1_config, &p1, |(s, t)| {
                conversion_loses_nothing(&units, &wrong, &s, &t).map_err(TestCaseError::fail)
            });
        match outcome {
            Err(proptest::test_runner::TestError::Fail(
                reason,
                (Ty::Int(0, 300), Ty::Int(0, 255)),
            )) => {
                assert!(
                    reason
                        .to_string()
                        .contains("Int(0, 300) -> Int(0, 255) admitted but the checker refuses"),
                    "unexpected minimized P1 failure: {reason}"
                );
            }
            other => panic!("the wrong row did not make P1 fail at the ticket pair: {other:?}"),
        }

        let mut config = config();
        config.failure_persistence = None;
        let outcome =
            fsl_proptest_policy::run("wrong_row_is_caught", config, &pairs(), |(s, t)| {
                match lossy_member_admitted(&wrong, &s, &t) {
                    Some(why) => Err(TestCaseError::fail(why)),
                    None => Ok(()),
                }
            });
        match outcome {
            Err(proptest::test_runner::TestError::Fail(_, (Ty::Int(a, b), Ty::Int(c, d)))) => {
                assert!(
                    b - a <= 8 && d - c <= 8,
                    "did not shrink: Int({a},{b}) -> Int({c},{d})"
                );
            }
            other => panic!("the wrong row went unnoticed or shrank badly: {other:?}"),
        }
    }

    /// Provenance: QSL-2057 negative (FR-149-AC-9, AC-22). A float format against a decimal,
    /// an exact type or another width is refused, and is never sampled as admitted.
    #[test]
    fn floats_against_exact_types_are_refused() {
        let units = units();
        let exact = [
            Ty::Integer,
            Ty::Int(0, 3),
            Ty::Rat(0, 3, 1, 2),
            Ty::Dec(0, 100, 0, 2),
        ];
        for float in [Ty::F32, Ty::F64] {
            for other in &exact {
                assert!(!real_table(&units, &float, other), "{float:?} -> {other:?}");
                assert!(!real_table(&units, other, &float), "{other:?} -> {float:?}");
            }
        }
        assert!(!real_table(&units, &Ty::F32, &Ty::F64));
        assert!(!real_table(&units, &Ty::F64, &Ty::F32));
        // Whatever the generator draws, a float pair is admitted only when identical.
        fsl_proptest_policy::run(
            "floats_against_exact_types_are_refused",
            config(),
            &pairs(),
            |(s, t)| {
                let float = matches!(s, Ty::F32 | Ty::F64) || matches!(t, Ty::F32 | Ty::F64);
                prop_assert!(
                    !float || s == t || !real_table(&units, &s, &t),
                    "{:?} -> {:?}",
                    s,
                    t
                );
                Ok(())
            },
        )
        .unwrap();
    }
}
