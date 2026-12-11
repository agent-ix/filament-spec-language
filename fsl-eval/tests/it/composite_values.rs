// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-188 records, tuples and finite recursive values over the real `value`
//! boundary (FR-143).
//!
//! Declaration node keys are opaque producer-assigned fixture keys; the
//! declarations that intentionally share names and shapes get distinct keys.
//! R03's library-import row runs through FR-307 library resolution. R04, a
//! layer-1 parse refusal, is in `fsl-cst/tests/it/complete_cst.rs`.

#[macro_use]
#[path = "support/cause_assertions.rs"]
mod cause_assertions;

use filament_checked::model::expression::ExpressionRecord;
use std::cell::Cell;

use filament_exact::EffectiveId;
use filament_exact::NodeKey;
use filament_exact::{
    CardinalityBound, ChargePoint, CollectionKind, Incomplete, Integer, LimitKind, Meter, Outcome,
    Refusal, ScalarLimits,
};
use filament_exact::{CollectionType, FieldValue, OptionValue, Value, ValueType};
use filament_exact::{
    EmptyObjectIdentity, IllTyped, IllTypedCause, ObjectId, ObjectReference, Presence, UniverseId,
};
use filament_semantic_value::containment::{
    GraphCause, GraphNode, GraphNodeId, GraphRefusal, GraphSlot, ValueGraph,
};
use filament_semantic_value::declaration::{
    Component, CompositeDeclaration, CompositeShape, ConstructionCause, ConstructionRefusal,
    DeclarationCause, EqualityOperand, EqualityOperator, FieldDeclaration, FieldExpression,
    FieldRef, InvalidDeclaration, ObjectTypeDeclaration, RecursionEdges, TypeEnvironment,
};
use filament_semantic_value::enumeration::EnumMemberIndex;
use filament_semantic_value::object_closure::{
    ObjectClosure, ObjectClosureCause, ObjectClosureRefusal,
};
use fsl_foundation::QualifiedName;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics_library::library::{
    resolve_libraries, ImportDeclaration, LibraryName, LibraryPackage,
};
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

fn field(name: &str, value_type: ValueType, presence: Presence) -> FieldDeclaration {
    FieldDeclaration::new(name, value_type, presence)
}

fn record(label: &str, fields: Vec<FieldDeclaration>) -> CompositeDeclaration {
    CompositeDeclaration::new(key(label), label, CompositeShape::Record(fields))
}

fn composite(label: &str) -> ValueType {
    ValueType::Composite(key(label))
}

fn sequence_of(element: ValueType, minimum: u64, maximum: u64) -> ValueType {
    ValueType::collection(CollectionType::new(
        CollectionKind::Sequence,
        element,
        Some(CardinalityBound::new(minimum, maximum).unwrap()),
    ))
}

fn refusal(component: Component, cause: ConstructionCause) -> ConstructionRefusal {
    ConstructionRefusal { component, cause }
}

/// `left = right` for two parameters of `value_type`.
fn equal(
    env: &TypeEnvironment,
    value_type: &ValueType,
    left: &Value,
    right: &Value,
) -> Result<Outcome<bool>, IllTyped> {
    env.check_equality(
        EqualityOperator::Equal,
        EqualityOperand::typed(value_type.clone()),
        EqualityOperand::typed(value_type.clone()),
        &EnumMemberIndex::default(),
    )
    .map(|checked| checked.evaluate(env, left, right, &mut Meter::new(UNLIMITED)))
}

/// `record P { a: Integer; b: Integer?; }` and `tuple T(Integer, Integer);`.
fn p_environment() -> TypeEnvironment {
    TypeEnvironment::new(
        [
            record(
                "P",
                vec![
                    field("a", ValueType::Integer, Presence::Required),
                    field("b", ValueType::Integer, Presence::Optional),
                ],
            ),
            CompositeDeclaration::new(
                key("T"),
                "T",
                CompositeShape::Tuple(vec![ValueType::Integer, ValueType::Integer]),
            ),
        ],
        [],
    )
    .unwrap()
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-1")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-5")]
#[test]
fn r01_equal_records_compare_structurally_whatever_the_source_field_order() {
    let env = p_environment();
    let p = composite("P");
    let a1 = || env.record(key("P"), vec![("a", FieldValue::Present(int(1)))]);
    assert_eq!(
        equal(&env, &p, &a1().unwrap(), &a1().unwrap()),
        Ok(Outcome::Completed(true))
    );
    let ab = env
        .record(
            key("P"),
            vec![
                ("a", FieldValue::Present(int(1))),
                ("b", FieldValue::Present(int(2))),
            ],
        )
        .unwrap();
    let ba = env
        .record(
            key("P"),
            vec![
                ("b", FieldValue::Present(int(2))),
                ("a", FieldValue::Present(int(1))),
            ],
        )
        .unwrap();
    assert_eq!(equal(&env, &p, &ab, &ba), Ok(Outcome::Completed(true)));
    let t = composite("T");
    let tuple = |second| env.tuple(key("T"), vec![int(1), int(second)]).unwrap();
    assert_eq!(
        equal(&env, &t, &tuple(2), &tuple(2)),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        equal(&env, &t, &tuple(2), &tuple(3)),
        Ok(Outcome::Completed(false))
    );
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-2")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-5")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-6")]
#[trace("TC-136", "FR-049-AC-3")]
#[test]
fn r02_equal_shapes_of_distinct_declarations_do_not_compare() {
    let x = || vec![field("x", ValueType::Integer, Presence::Required)];
    let env = TypeEnvironment::new([record("A", x()), record("B", x())], []).unwrap();
    assert_eq!(
        env.check_equality(
            EqualityOperator::Equal,
            EqualityOperand::typed(composite("A")),
            EqualityOperand::typed(composite("B")),
            &EnumMemberIndex::default(),
        ),
        Err(IllTyped {
            cause: IllTypedCause::TypeMismatch
        })
    );
    // A value of one declaration is not a member of the other.
    let a = env
        .record(key("A"), vec![("x", FieldValue::Present(int(1)))])
        .unwrap();
    assert!(composite("A").admits(&a));
    assert!(!composite("B").admits(&a));
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-3")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-7")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-9")]
#[test]
fn r05_recursion_rule_admits_escaping_and_named_recursion() {
    let admitted = TypeEnvironment::new(
        [
            record(
                "List",
                vec![
                    field("head", ValueType::Integer, Presence::Required),
                    field("tail", composite("List"), Presence::Optional),
                ],
            ),
            record(
                "N",
                vec![field(
                    "kids",
                    sequence_of(composite("N"), 0, 2),
                    Presence::Required,
                )],
            ),
            record("A", vec![field("b", composite("B"), Presence::Required)]),
            record("B", vec![field("a", composite("A"), Presence::Optional)]),
            record(
                "O",
                vec![field(
                    "r",
                    ValueType::Reference(object_type("M::Obj")),
                    Presence::Required,
                )],
            ),
        ],
        [ObjectTypeDeclaration::new(
            object_type("M::Obj"),
            "Obj",
            vec![],
        )],
    );
    assert!(admitted.is_ok(), "{admitted:?}");

    let bad = TypeEnvironment::new(
        [
            record(
                "P",
                vec![field("x", ValueType::Integer, Presence::Required)],
            ),
            record(
                "Bad",
                vec![field(
                    "r",
                    ValueType::Reference(object_type("P")),
                    Presence::Required,
                )],
            ),
        ],
        [],
    )
    .unwrap_err()
    .into_refused()
    .unwrap();
    assert_eq!(
        bad,
        InvalidDeclaration {
            declaration: "Bad".into(),
            cause: DeclarationCause::Type(IllTypedCause::TypeMismatch),
        }
    );
    assert_eq!(bad.code(), "ill_typed");
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-3")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-7")]
#[test]
fn r06_recursion_rule_names_each_refused_cycle() {
    let cycle = |edges, name: &str| InvalidDeclaration {
        declaration: name.into(),
        cause: DeclarationCause::Recursion {
            edges,
            cycle: vec![name.into(), name.into()],
        },
    };
    let cases = [
        (
            record(
                "Loop",
                vec![field("next", composite("Loop"), Presence::Required)],
            ),
            cycle(RecursionEdges::NonEscaping, "Loop"),
        ),
        (
            record(
                "M",
                vec![field(
                    "kids",
                    sequence_of(composite("M"), 1, 2),
                    Presence::Required,
                )],
            ),
            cycle(RecursionEdges::NonEscaping, "M"),
        ),
        (
            CompositeDeclaration::new(
                key("Pair"),
                "Pair",
                CompositeShape::Tuple(vec![
                    ValueType::Integer,
                    ValueType::option(composite("Pair")),
                ]),
            ),
            cycle(RecursionEdges::Unnamed, "Pair"),
        ),
    ];
    for (declaration, expected) in cases {
        let refused = TypeEnvironment::new([declaration], [])
            .unwrap_err()
            .into_refused()
            .unwrap();
        assert_eq!(refused, expected);
        assert_eq!(refused.code(), "ill_typed");
    }
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-4")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-6")]
#[trace("TC-136", "FR-049-AC-3")]
#[test]
fn r07_absence_null_and_malformed_constructions_refuse_at_their_origin() {
    let env = p_environment();
    let p = composite("P");
    let absent = env
        .record(key("P"), vec![("a", FieldValue::Present(int(1)))])
        .unwrap();
    let null = env
        .record(
            key("P"),
            vec![("a", FieldValue::Present(int(1))), ("b", FieldValue::Null)],
        )
        .unwrap();
    let slot = |value: &Value| match value {
        Value::Composite(record) => record.slots()[1].clone(),
        other => panic!("a record, not {other:?}"),
    };
    assert!(matches!(slot(&absent), FieldValue::Absent));
    assert!(matches!(slot(&null), FieldValue::Null));
    assert_eq!(
        equal(&env, &p, &absent, &null),
        Ok(Outcome::Completed(false))
    );

    let field_refusal = |name: &str, cause| refusal(Component::Field(name.into()), cause);
    let cases = [
        (
            vec![("b", FieldValue::Present(int(2)))],
            field_refusal("a", ConstructionCause::MissingField),
        ),
        (
            vec![
                ("a", FieldValue::Present(int(1))),
                ("c", FieldValue::Present(int(2))),
            ],
            field_refusal("c", ConstructionCause::UndeclaredField),
        ),
        (
            vec![
                ("a", FieldValue::Present(int(1))),
                ("a", FieldValue::Present(int(2))),
            ],
            field_refusal("a", ConstructionCause::DuplicateField),
        ),
        (
            vec![("a", FieldValue::Null)],
            field_refusal("a", ConstructionCause::NullForRequiredField),
        ),
    ];
    for (fields, expected) in cases {
        let refused = env.record(key("P"), fields).unwrap_err();
        assert_eq!(refused, expected);
        assert_eq!(ConstructionRefusal::CODE, "ill_typed");
    }
    assert_eq!(
        env.tuple(key("T"), vec![int(1)]).unwrap_err(),
        refusal(
            Component::Value,
            ConstructionCause::WrongArity {
                declared: 2,
                supplied: 1
            }
        )
    );

    // `null` is not an option value: a required `Option<Integer>` slot
    // refuses it.
    let options = TypeEnvironment::new(
        [record(
            "Holder",
            vec![field(
                "o",
                ValueType::option(ValueType::Integer),
                Presence::Required,
            )],
        )],
        [],
    )
    .unwrap();
    assert_eq!(
        options
            .record(key("Holder"), vec![("o", FieldValue::Null)])
            .unwrap_err(),
        field_refusal("o", ConstructionCause::NullForRequiredField)
    );
    let none = OptionValue::none(ValueType::Integer);
    assert!(options
        .record(key("Holder"), vec![("o", FieldValue::Present(none))])
        .is_ok());
}

fn node_environment() -> TypeEnvironment {
    TypeEnvironment::new(
        [crate::support::ids::declared_type()],
        [ObjectTypeDeclaration::new(
            object_type("M::Node"),
            "Node",
            vec![field(
                "peer",
                ValueType::Reference(object_type("M::Node")),
                Presence::Required,
            )],
        )],
    )
    .unwrap()
}

fn universe_id(tag: &[u8]) -> UniverseId {
    crate::support::ids::universe_id(tag)
}

fn node_reference(name: &str) -> ObjectReference {
    ObjectReference::new(
        universe_id(b"snapshot-1"),
        object_type("M::Node"),
        ObjectId::new(name).unwrap(),
    )
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-3")]
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-9")]
#[test]
fn r09_object_reference_cycles_are_admitted_and_compare_by_identity() {
    let env = node_environment();
    let peer = |name: &str| {
        vec![(
            "peer",
            FieldValue::Present(Value::Reference(node_reference(name))),
        )]
    };
    let objects = ObjectClosure::new(
        &env,
        [
            (node_reference("o1"), peer("o2")),
            (node_reference("o2"), peer("o1")),
        ],
        &[],
    )
    .unwrap();
    let project = |object: &str| match objects.attribute(
        &env,
        &node_reference(object),
        &FieldRef::new(object_type("M::Node"), "peer"),
    ) {
        Some(FieldValue::Present(value)) => value.clone(),
        other => panic!("peer is present, not {other:?}"),
    };
    let reference_type = ValueType::Reference(object_type("M::Node"));
    assert_eq!(
        equal(&env, &reference_type, &project("o1"), &project("o1")),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        equal(&env, &reference_type, &project("o1"), &project("o2")),
        Ok(Outcome::Completed(false))
    );
    assert_eq!(
        ObjectClosure::new(&env, [(node_reference("o1"), peer("missing"))], &[]).unwrap_err(),
        ObjectClosureRefusal {
            object: Box::new(node_reference("o1")),
            cause: ObjectClosureCause::DanglingReference(Box::new(node_reference("missing"))),
        }
    );
    assert_eq!(ObjectId::new("").map(|_| ()), Err(EmptyObjectIdentity));
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-8")]
#[test]
fn r10_record_construction_charges_one_result_retain() {
    let env = p_environment();
    let run = |limits| {
        let mut meter = Meter::new(limits);
        let outcome = env
            .evaluate_record(
                key("P"),
                vec![(
                    "a",
                    FieldExpression::Evaluate(Box::new(|_: &mut Meter| Outcome::Completed(int(1)))),
                )],
                &mut meter,
            )
            .unwrap();
        (outcome, meter)
    };
    let (outcome, meter) = run(ScalarLimits {
        result_units: 1,
        projection_bytes: 1,
        ..UNLIMITED
    });
    assert_eq!(
        format!("{outcome:?}"),
        format!(
            "{:?}",
            Outcome::<Value>::Incomplete(Incomplete {
                limit_kind: LimitKind::ResultUnits,
                limit: 1,
                consumed: 0,
                next_charge: Integer::from(2_i64),
                charge_point: ChargePoint::CompositeResultRetain,
            })
        )
    );
    assert!(meter.admitted_charges().is_empty());

    let (outcome, meter) = run(UNLIMITED);
    let Outcome::Completed(value) = outcome else {
        panic!("the record completes");
    };
    assert_eq!(value.occ(), Integer::from(2_i64));
    assert_eq!(
        crate::support::admitted_charge_points(&meter),
        [ChargePoint::CompositeResultRetain]
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 1);
    assert_eq!(meter.consumed(LimitKind::ResultUnits), 2);
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-8")]
#[test]
fn record_fields_run_in_declaration_order_and_the_first_stop_propagates() {
    let env = p_environment();
    let b_ran = Cell::new(false);
    let mut meter = Meter::new(UNLIMITED);
    let outcome = env
        .evaluate_record(
            key("P"),
            vec![
                (
                    "b",
                    FieldExpression::Evaluate(Box::new(|_: &mut Meter| {
                        b_ran.set(true);
                        Outcome::Completed(int(2))
                    })),
                ),
                (
                    "a",
                    FieldExpression::Evaluate(Box::new(|_: &mut Meter| {
                        Outcome::Refused(Refusal::CheckedInvariant {
                            cause: filament_exact::CheckedInvariantCause::DeferredResultNotAdmitted,
                        })
                    })),
                ),
            ],
            &mut meter,
        )
        .unwrap();
    assert!(matches!(
        outcome,
        Outcome::Refused(Refusal::CheckedInvariant {
            cause: filament_exact::CheckedInvariantCause::DeferredResultNotAdmitted
        })
    ));
    assert!(!b_ran.get());
    assert!(meter.admitted_charges().is_empty());
}

fn list_environment() -> TypeEnvironment {
    TypeEnvironment::new(
        [
            record(
                "List",
                vec![
                    field("head", ValueType::Integer, Presence::Required),
                    field("tail", composite("List"), Presence::Optional),
                ],
            ),
            CompositeDeclaration::new(
                key("Lists"),
                "Lists",
                CompositeShape::Tuple(vec![composite("List"), composite("List")]),
            ),
        ],
        [],
    )
    .unwrap()
}

fn cons(head: i64, tail: GraphSlot) -> GraphNode {
    GraphNode::Record {
        declaration: key("List"),
        fields: vec![
            ("head".into(), GraphSlot::Value(int(head))),
            ("tail".into(), tail),
        ],
    }
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-3")]
#[test]
fn containment_cycles_refuse_while_shared_finite_values_construct() {
    let env = list_environment();
    let node = GraphNodeId;
    // Two lists sharing one immutable tail node form a DAG.
    let shared = ValueGraph::new([
        (node(0), cons(2, GraphSlot::Absent)),
        (node(1), cons(1, GraphSlot::Node(node(0)))),
        (
            node(2),
            GraphNode::Tuple {
                declaration: key("Lists"),
                positions: vec![GraphSlot::Node(node(1)), GraphSlot::Node(node(0))],
            },
        ),
    ])
    .unwrap();
    assert!(env.build(&shared, node(2)).is_ok());
    let list = composite("List");
    assert_eq!(
        equal(
            &env,
            &list,
            &env.build(&shared, node(1)).unwrap(),
            &env.build(&shared, node(1)).unwrap()
        ),
        Ok(Outcome::Completed(true))
    );

    let cyclic = ValueGraph::new([
        (node(0), cons(1, GraphSlot::Node(node(1)))),
        (node(1), cons(2, GraphSlot::Node(node(0)))),
    ])
    .unwrap();
    assert_eq!(
        env.build(&cyclic, node(0)).unwrap_err(),
        GraphRefusal {
            node: node(0),
            cause: GraphCause::ContainmentCycle
        }
    );
    assert_eq!(
        env.build(&cyclic, node(9)).unwrap_err(),
        GraphRefusal {
            node: node(9),
            cause: GraphCause::UnknownNode
        }
    );
    // A tuple position has no absent or null state.
    let tuple = ValueGraph::new([
        (node(0), cons(1, GraphSlot::Absent)),
        (
            node(1),
            GraphNode::Tuple {
                declaration: key("Lists"),
                positions: vec![GraphSlot::Node(node(0)), GraphSlot::Null],
            },
        ),
    ])
    .unwrap();
    assert_eq!(
        env.build(&tuple, node(1)).unwrap_err(),
        GraphRefusal {
            node: node(1),
            cause: GraphCause::Construction(refusal(
                Component::Position(1),
                ConstructionCause::TypeMismatch
            )),
        }
    );
}

#[trace("FSpec-TC-188", "FSpec-FR-143-AC-4")]
#[test]
fn malformed_declarations_refuse_at_admission() {
    let x = || field("x", ValueType::Integer, Presence::Required);
    let cases = [
        (
            vec![record("R", vec![x()]), record("R", vec![x()])],
            InvalidDeclaration {
                declaration: "R".into(),
                cause: DeclarationCause::DuplicateKey,
            },
        ),
        (
            vec![record("R", vec![x(), x()])],
            InvalidDeclaration {
                declaration: "R".into(),
                cause: DeclarationCause::DuplicateMember("x".into()),
            },
        ),
        (
            vec![record(
                "R",
                vec![field("x", composite("S"), Presence::Required)],
            )],
            InvalidDeclaration {
                declaration: "R".into(),
                cause: DeclarationCause::UnknownDeclaration(key("S")),
            },
        ),
    ];
    for (declarations, expected) in cases {
        let refused = TypeEnvironment::new(declarations, [])
            .unwrap_err()
            .into_refused()
            .unwrap();
        assert_eq!(refused.code(), "invalid_semantic_graph");
        assert_eq!(refused, expected);
    }
}

/// An object type whose declared supertype names no admitted object type
/// refuses at admission as `UnknownObjectType` (`invalid_semantic_graph`),
/// rather than being admitted with a dangling ancestor.
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-4")]
#[test]
fn unknown_supertype_refuses_at_admission() {
    let unknown = crate::support::ids::effective_id([9]);
    let refused = TypeEnvironment::new(
        [],
        [
            ObjectTypeDeclaration::new(object_type("M::Sub"), "Sub", vec![])
                .with_supertypes(vec![unknown.clone()]),
        ],
    )
    .unwrap_err()
    .into_refused()
    .unwrap();
    assert_eq!(
        refused,
        InvalidDeclaration {
            declaration: "Sub".into(),
            cause: DeclarationCause::UnknownObjectType(unknown),
        }
    );
    assert_eq!(refused.code(), "invalid_semantic_graph");
}

/// Rows that need the FR-146 checker and evaluator boundary.
mod checked {
    use super::*;
    // FR-090: `CheckedPackage::evaluate` returns `FamilyOutcome`, whose
    // `Evaluated` arm carries the kernel `filament_exact::Outcome<T>` (ADR-013
    // O-16), not this crate's own kernel-copy `Outcome`/`Refusal`/
    // `BoundViolation` the outer module's glob import brings in -- these
    // three explicit imports shadow that glob for every real evaluation
    // result this submodule compares.
    use filament_eval::CallFailure;
    use filament_exact::{BoundViolation, Outcome, Refusal};
    use filament_semantic_value::call::InputRefusal;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_eval::value::{input_refusal_code, CheckedPackageEvaluation};
    use fsl_forms::{BinaryOperator, Expression, FunctionDeclaration, TypeForm};
    use fsl_package::CheckedPackage;
    use fsl_semantics::check::{CheckCause, Obligation, PackageDeclarations, SemanticCheckRefusal};

    fn name(spelling: &str) -> Expression {
        Expression::name(spelling.to_owned())
    }

    fn literal(value: i64) -> Expression {
        Expression::integer(Integer::from(value))
    }

    fn binary(operator: BinaryOperator, left: Expression, right: Expression) -> Expression {
        Expression::binary(operator, left, right)
    }

    fn project(operand: Expression, spelling: &str) -> Expression {
        Expression::field(operand, spelling.to_owned())
    }

    fn call(target: &str) -> Expression {
        Expression::call(target.to_owned(), Vec::new())
    }

    /// `crate::support::type_form::type_form` can't recover a
    /// declared composite's own name from `ValueType::Composite`'s bare
    /// digest, so this file's own fixtures (whose only two composite
    /// parameter types are "P::R", "P", "M::Parent" and "M::Child") map
    /// them back explicitly instead.
    fn param_type_form(value_type: &ValueType) -> TypeForm {
        match value_type {
            ValueType::Composite(k) if *k == key("P::R") => {
                crate::support::type_form::named_type_form("P::R")
            }
            ValueType::Composite(k) if *k == key("P") => {
                crate::support::type_form::named_type_form("P")
            }
            ValueType::Composite(k) if *k == key("M::Parent") => {
                crate::support::type_form::named_type_form("M::Parent")
            }
            ValueType::Composite(k) if *k == key("M::Child") => {
                crate::support::type_form::named_type_form("M::Child")
            }
            _ => crate::support::type_form::type_form(value_type),
        }
    }

    fn function(
        spelling: &str,
        parameters: &[(&str, ValueType)],
        body: Expression,
    ) -> FunctionDeclaration {
        FunctionDeclaration::new(
            spelling.to_owned(),
            parameters
                .iter()
                .map(|(name, value_type)| ((*name).to_owned(), param_type_form(value_type)))
                .collect(),
            crate::support::type_form::type_form(&ValueType::Integer),
            None,
            body,
        )
    }

    fn owned(parameters: &[(&str, ValueType)]) -> Vec<(String, ValueType)> {
        parameters
            .iter()
            .map(|(name, value_type)| ((*name).to_owned(), value_type.clone()))
            .collect()
    }

    fn package(
        types: TypeEnvironment,
        aliases: Vec<(String, ValueType)>,
        functions: Vec<FunctionDeclaration>,
    ) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
        {
            let mut declarations = PackageDeclarations::new(
                fsl_semantics::check::fixture_source(),
                "fixture".to_owned(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            );
            declarations.types = types;
            declarations.aliases = aliases;
            declarations.functions = functions;
            declarations
        }
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        // ADR-013 T-1 (FR-087): the S4 link step, over an
        // empty dependency closure -- this fixture declares no import.
        .map(CheckedPackage::link)
    }

    fn check(
        package: &CheckedPackage,
        parameters: &[(&str, ValueType)],
        expression: &Expression,
        mode: CheckMode,
    ) -> Result<ExpressionRecord, SemanticCheckRefusal> {
        package.checker_record().check_expression(
            owned(parameters),
            expression,
            None,
            mode,
            CheckingLimits::default(),
        )
    }

    fn evaluate(
        package: &CheckedPackage,
        checked: &ExpressionRecord,
        arguments: Vec<Value>,
        limits: ScalarLimits,
    ) -> (Outcome<Value>, Meter) {
        let mut meter = Meter::new(limits);
        let evaluation = package
            .evaluate(
                checked,
                arguments,
                &ObjectEnvironment::default(),
                &mut meter,
            )
            .unwrap();
        match evaluation.outcome {
            filament_eval::FamilyOutcome::Evaluated(outcome) => (outcome, meter),
            other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
        }
    }

    fn cause(result: Result<ExpressionRecord, SemanticCheckRefusal>) -> CheckCause {
        match result {
            Err(refusal) => *refusal.cause,
            Ok(_) => panic!("a refusal, not a checked expression"),
        }
    }

    fn mismatch() -> CheckCause {
        CheckCause::IllTyped(IllTypedCause::TypeMismatch)
    }

    fn assert_completed(outcome: &Outcome<Value>, expected: Value) {
        assert_eq!(
            format!("{outcome:?}"),
            format!("{:?}", Outcome::Completed(expected))
        );
    }

    #[trace("TC-1821", "FR-680-AC-2")]
    #[test]
    fn a_tuple_position_read_returns_the_stored_value() {
        let types = TypeEnvironment::new(
            [CompositeDeclaration::new(
                key("P"),
                "P",
                CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Integer]),
            )],
            [],
        )
        .unwrap();
        let package = package(types.clone(), Vec::new(), Vec::new()).unwrap();
        let checked = check(
            &package,
            &[("p", composite("P"))],
            &Expression::index(name("p"), literal(1)),
            CheckMode::Kernel,
        )
        .unwrap();
        let tuple = types
            .tuple(key("P"), vec![Value::Boolean(true), int(23)])
            .unwrap();

        let (outcome, meter) = evaluate(&package, &checked, vec![tuple], UNLIMITED);

        assert_completed(&outcome, int(23));
        assert!(meter.admitted_charges().is_empty());
    }

    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-2")]
    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-6")]
    #[test]
    fn r02_an_alias_creates_no_declaration_identity() {
        let x = || vec![field("x", ValueType::Integer, Presence::Required)];
        let types = TypeEnvironment::new([record("A", x()), record("B", x())], []).unwrap();
        let package = package(
            types.clone(),
            vec![("C".to_owned(), composite("A"))],
            Vec::new(),
        )
        .unwrap();
        let parameters = [("a", composite("A")), ("b", composite("B"))];
        let equal = |left, right| binary(BinaryOperator::Equal, left, right);
        assert_cause_eq!(
            cause(check(
                &package,
                &parameters,
                &equal(name("a"), name("b")),
                CheckMode::Kernel
            )),
            mismatch()
        );

        let aliased = Expression::record("C".to_owned(), vec![("x".to_owned(), Some(literal(1)))]);
        let checked = check(
            &package,
            &parameters,
            &equal(aliased, name("a")),
            CheckMode::Kernel,
        )
        .unwrap();
        let value = |declaration| {
            types
                .record(key(declaration), vec![("x", FieldValue::Present(int(1)))])
                .unwrap()
        };
        let (outcome, _) = evaluate(&package, &checked, vec![value("A"), value("B")], UNLIMITED);
        assert_completed(&outcome, Value::Boolean(true));
    }

    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-6")]
    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-9")]
    #[test]
    fn r03_declaration_keys_of_another_package_refuse_at_checking_and_input() {
        let r = |label| {
            TypeEnvironment::new(
                [record(
                    label,
                    vec![field("x", ValueType::Integer, Presence::Required)],
                )],
                [],
            )
            .unwrap()
        };
        let (p_types, q_types) = (r("P::R"), r("Q::R"));
        let p = package(
            p_types,
            Vec::new(),
            vec![function("id", &[("r", composite("P::R"))], literal(1))],
        )
        .unwrap();
        assert_cause_eq!(
            cause(check(
                &p,
                &[("a", composite("P::R")), ("b", composite("Q::R"))],
                &binary(BinaryOperator::Equal, name("a"), name("b")),
                CheckMode::Kernel,
            )),
            mismatch()
        );

        let foreign = q_types
            .record(key("Q::R"), vec![("x", FieldValue::Present(int(1)))])
            .unwrap();
        let mut meter = Meter::new(UNLIMITED);
        let refused = p
            .call(
                &QualifiedName::unqualified("id").unwrap(),
                vec![foreign],
                &ObjectEnvironment::default(),
                &mut meter,
            )
            .unwrap_err();
        match refused {
            CallFailure::Input(refused) => {
                assert_eq!(refused, InputRefusal::WrongValueKind { parameter: 0 });
                assert_eq!(
                    input_refusal_code(&refused).as_str(),
                    "invalid_runtime_input"
                );
                assert_eq!(refused.cause(), "wrong-value-kind");
            }
            other => panic!("expected CallFailure::Input(_), got {other:?}"),
        }
        assert!(meter.admitted_charges().is_empty());
    }

    /// Runtime input admission (`TypeEnvironment::admits`): a call argument of
    /// a child composite is admitted at a parent-typed parameter and a parent
    /// is refused at a child-typed one. Check-time acceptance is not covered.
    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-9")]
    #[test]
    fn a_call_admits_a_child_composite_at_its_parent_parameter_only() {
        let types = TypeEnvironment::new(
            [
                record(
                    "M::Parent",
                    vec![field("x", ValueType::Integer, Presence::Required)],
                ),
                record(
                    "M::Child",
                    vec![field("x", ValueType::Integer, Presence::Required)],
                )
                .with_supertypes(vec![key("M::Parent")]),
            ],
            [],
        )
        .unwrap();
        let package = package(
            types.clone(),
            Vec::new(),
            vec![
                function("takesParent", &[("r", composite("M::Parent"))], literal(1)),
                function("takesChild", &[("r", composite("M::Child"))], literal(1)),
            ],
        )
        .unwrap();
        let value = |label: &str| {
            types
                .record(key(label), vec![("x", FieldValue::Present(int(1)))])
                .unwrap()
        };
        let call = |function: &str, argument: Value| {
            let mut meter = Meter::new(UNLIMITED);
            package.call(
                &QualifiedName::unqualified(function).unwrap(),
                vec![argument],
                &ObjectEnvironment::default(),
                &mut meter,
            )
        };
        assert!(call("takesParent", value("M::Child")).is_ok());
        assert!(call("takesParent", value("M::Parent")).is_ok());
        match call("takesChild", value("M::Parent")).unwrap_err() {
            CallFailure::Input(refused) => {
                assert_eq!(refused, InputRefusal::WrongValueKind { parameter: 0 });
            }
            other => panic!("expected CallFailure::Input(_), got {other:?}"),
        }
    }

    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-8")]
    #[test]
    fn r08_field_a_stops_construction_before_field_b_is_evaluated() {
        let set = ValueType::collection(CollectionType::new(
            CollectionKind::Set,
            ValueType::Integer,
            Some(CardinalityBound::new(0, 1).unwrap()),
        ));
        let types = TypeEnvironment::new(
            [record(
                "Two",
                vec![
                    field("a", set.clone(), Presence::Required),
                    field("b", ValueType::Integer, Presence::Required),
                ],
            )],
            [],
        )
        .unwrap();
        let package = package(
            types,
            Vec::new(),
            vec![
                function("f", &[], literal(1)),
                function("g", &[], call("f")),
            ],
        )
        .unwrap();
        let q_type = sequence_of(ValueType::Integer, 0, 2);
        let construction = Expression::record(
            "Two".to_owned(),
            vec![
                ("b".to_owned(), Some(call("g"))),
                (
                    "a".to_owned(),
                    Some(Expression::convert(
                        crate::support::type_form::type_form(&set),
                        name("q"),
                    )),
                ),
            ],
        );
        let checked = check(
            &package,
            &[("q", q_type.clone())],
            &construction,
            CheckMode::Linked,
        )
        .unwrap();
        let ValueType::Collection(q_collection) = &q_type else {
            panic!("a collection type");
        };
        let q = filament_exact::form_collection(
            q_collection,
            vec![int(1), int(2)],
            &mut Meter::new(UNLIMITED),
        )
        .unwrap()
        .completed()
        .unwrap();
        let (outcome, meter) = evaluate(
            &package,
            &checked,
            vec![q],
            ScalarLimits {
                work_units: 6,
                ..UNLIMITED
            },
        );
        let ValueType::Collection(set_type) = &set else {
            panic!("a collection type");
        };
        assert_eq!(
            format!("{outcome:?}"),
            format!(
                "{:?}",
                Outcome::<Value>::Refused(Refusal::CardinalityOutOfBound {
                    violation: BoundViolation::AboveMaximum,
                    kind: CollectionKind::Set,
                    bound: set_type.bound().expect("the set type is bounded"),
                    count: 2,
                })
            )
        );
        assert_eq!(
            crate::support::admitted_charge_points(&meter),
            [
                ChargePoint::CollectionVisit,
                ChargePoint::CollectionVisit,
                ChargePoint::CollectionMemberWalk,
                ChargePoint::CollectionMemberTest,
                ChargePoint::CollectionBound,
            ]
        );
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 6);
        assert_eq!(meter.consumed(LimitKind::ResultUnits), 0);
    }

    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-9")]
    #[test]
    fn r09_no_source_form_converts_into_a_reference() {
        let package = package(node_environment(), Vec::new(), Vec::new()).unwrap();
        // `node_environment()` registers this object type under the key
        // `object_type("M::Node")` but the declared *name* "Node" (see that
        // function's own `ObjectTypeDeclaration::new` call) -- the `TypeForm`
        // below names it as source syntax would, by that declared name, not
        // by the digest.
        let conversion = Expression::convert(
            crate::support::type_form::named_type_form("Node"),
            literal(1),
        );
        assert_cause_eq!(
            cause(check(&package, &[], &conversion, CheckMode::Kernel)),
            mismatch()
        );
    }

    #[trace("FSpec-TC-188", "FSpec-FR-143-AC-10")]
    #[test]
    fn r11_optional_field_projections_need_present_or_value() {
        let x = [("x", composite("P"))];
        let b = || project(name("x"), "b");
        let body = |body| package(p_environment(), Vec::new(), vec![function("f", &x, body)]);
        body(Expression::if_then_else(
            Expression::present(b()),
            Expression::value(b()),
            literal(0),
        ))
        .unwrap();
        let only = |result: Result<CheckedPackage, Vec<SemanticCheckRefusal>>| match result {
            Err(mut refusals) => match refusals.len() {
                1 => *refusals.remove(0).cause,
                other => panic!("one refusal, not {other:?}"),
            },
            Ok(_) => panic!("a refusal, not an admitted package"),
        };
        let unguarded = only(body(Expression::value(b())));
        assert_cause_eq!(unguarded, CheckCause::Unproved(Obligation::Presence));
        assert_eq!(unguarded.code().as_str(), "undefined_expression");
        assert_eq!(unguarded.cause(), Some("unproved-presence"));
        assert_cause_eq!(
            only(body(binary(BinaryOperator::Add, b(), literal(1)))),
            CheckCause::OperandTypeMismatch {
                operator: BinaryOperator::Add,
                left_type: Box::new(ValueType::option(ValueType::Integer)),
                right_type: Box::new(ValueType::Integer),
            }
        );
        body(binary(
            BinaryOperator::Add,
            project(name("x"), "a"),
            literal(1),
        ))
        .unwrap();

        let package = package(p_environment(), Vec::new(), Vec::new()).unwrap();
        let checked = check(&package, &x, &Expression::present(b()), CheckMode::Linked).unwrap();
        let env = p_environment();
        for (slot, expected) in [
            (None, false),
            (Some(FieldValue::Null), false),
            (Some(FieldValue::Present(int(2))), true),
        ] {
            let mut fields = vec![("a", FieldValue::Present(int(1)))];
            fields.extend(slot.map(|slot| ("b", slot)));
            let value = env.record(key("P"), fields).unwrap();
            let (outcome, _) = evaluate(&package, &checked, vec![value], UNLIMITED);
            assert_completed(&outcome, Value::Boolean(expected));
        }
    }
}

mod library_import {
    use super::*;

    fn name(library: &str) -> LibraryName {
        LibraryName::new(library).unwrap()
    }

    fn package(library: &str, imports: &[&str], exports: bool) -> LibraryPackage {
        LibraryPackage {
            library: name(library),
            imports: imports
                .iter()
                .map(|imported| ImportDeclaration {
                    library: name(imported),
                    qualifier: Some(imported.to_lowercase()),
                })
                .collect(),
            exports: if exports {
                vec![(
                    "R".to_owned(),
                    NodeKey::new(
                        "lib",
                        vec![filament_exact::PathSegment::Text(format!("{library}::R"))],
                        0,
                    )
                    .unwrap(),
                )]
            } else {
                Vec::new()
            },
            model_correspondence: Vec::new(),
        }
    }

    // FR-143-AC-6's own claim -- one library export reached by two import
    // paths (A and B, both over L) evaluates as one declaration at the
    // composite-value level -- is not backed here. FR-087 (#213 S-3a)
    // relocated `resolve_name`/`ExportIdentity` out of `library` (name
    // resolution is E3's own, over an `ImportView`, per ADR-013 R-06), and
    // no E3 resolution exists yet to derive each path's own export node id
    // for a real, independent comparison: the previous version of this test
    // built both "paths'" `NodeKey`s from the same `declaration_key`
    // variable, so its composite-value equality check compared a key with
    // itself and could not have failed for any resolution defect. Left
    // untraced (FR-143-AC-6 unbacked by this vector) until E3 exists to
    // derive two real, independently-resolved node ids to compare.
    #[trace("FSpec-TC-227", "FSpec-FR-307-AC-2")]
    #[test]
    fn r03_one_library_export_reached_by_two_paths_is_one_declaration() {
        let root = package("P", &["A", "B"], false);
        let supplied = [
            package("A", &["L"], false),
            package("B", &["L"], false),
            package("L", &[], true),
        ];
        // `resolve_libraries` unifies the diamond into a single selection
        // for `L` (TC-227 l04's own claim, re-demonstrated here over the
        // real `value::library`... boundary this test module exercises).
        let lock = resolve_libraries(&root, &supplied).unwrap();
        let l_selections: Vec<_> = lock
            .selections()
            .into_iter()
            .filter(|library| *library == name("L"))
            .collect();
        assert_eq!(
            l_selections.len(),
            1,
            "L is selected once despite two import paths"
        );
    }
}

/// FSpec FR-149 "IEEE relations": `=` over a record, tuple, option, union or
/// sequence holding a float leaf is admitted and compares the leaf by
/// `numericEqual` (`+0 = -0` true, a NaN unequal to itself).
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-9")]
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-25")]
#[test]
fn float_leaf_record_union_option_and_sequence_compare_under_numeric_equal() {
    use filament_exact::{FloatType, IeeeValue, IeeeWidth, UnionMember, VariantId};
    use filament_semantic_value::declaration::UnionMemberDeclaration;

    let double = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
    let single = ValueType::Float(FloatType::exact(IeeeWidth::Binary32));
    let env = TypeEnvironment::new(
        [
            record(
                "F",
                vec![
                    field("x", double.clone(), Presence::Required),
                    field("y", ValueType::Integer, Presence::Required),
                ],
            ),
            CompositeDeclaration::new(
                key("T"),
                "T",
                CompositeShape::Tuple(vec![single.clone(), ValueType::Integer]),
            ),
            CompositeDeclaration::new(
                key("U"),
                "U",
                CompositeShape::Union(vec![
                    UnionMemberDeclaration::from_verified(
                        UnionMember::from_admitted(key("U"), "V").unwrap(),
                        vec![double.clone()],
                    ),
                    UnionMemberDeclaration::from_verified(
                        UnionMember::from_admitted(key("U"), "N").unwrap(),
                        vec![],
                    ),
                ]),
            ),
        ],
        [],
    )
    .unwrap();
    let plus_zero = Value::Float(IeeeValue::binary64(0x0000_0000_0000_0000));
    let minus_zero = Value::Float(IeeeValue::binary64(0x8000_0000_0000_0000));
    let qnan = Value::Float(IeeeValue::binary64(0x7ff8_0000_0000_0000));
    let one = Value::Float(IeeeValue::binary64(0x3ff0_0000_0000_0000));
    let f = |x: &Value, y: i64| {
        env.record(
            key("F"),
            vec![
                ("x", FieldValue::Present(x.clone())),
                ("y", FieldValue::Present(int(y))),
            ],
        )
        .unwrap()
    };
    let record_type = composite("F");
    assert_eq!(
        equal(&env, &record_type, &f(&plus_zero, 1), &f(&minus_zero, 1)),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        equal(&env, &record_type, &f(&qnan, 1), &f(&qnan, 1)),
        Ok(Outcome::Completed(false))
    );
    assert_eq!(
        equal(&env, &record_type, &f(&plus_zero, 1), &f(&plus_zero, 2)),
        Ok(Outcome::Completed(false))
    );

    let t = |bits: u32| {
        env.tuple(
            key("T"),
            vec![Value::Float(IeeeValue::binary32(bits)), int(1)],
        )
        .unwrap()
    };
    assert_eq!(
        equal(&env, &composite("T"), &t(0x8000_0000), &t(0x0000_0000)),
        Ok(Outcome::Completed(true))
    );

    let option = ValueType::option(double.clone());
    let present = |value: &Value| OptionValue::present(double.clone(), value.clone()).unwrap();
    assert_eq!(
        equal(&env, &option, &present(&qnan), &present(&qnan)),
        Ok(Outcome::Completed(false))
    );
    assert_eq!(
        equal(
            &env,
            &option,
            &OptionValue::none(double.clone()),
            &OptionValue::none(double.clone())
        ),
        Ok(Outcome::Completed(true))
    );

    let sequence = sequence_of(double.clone(), 0, 2);
    let seq = |values: Vec<Value>| {
        filament_exact::form_collection(
            &CollectionType::new(
                CollectionKind::Sequence,
                double.clone(),
                Some(CardinalityBound::new(0, 2).unwrap()),
            ),
            values,
            &mut Meter::new(UNLIMITED),
        )
        .unwrap()
        .completed()
        .unwrap()
    };
    assert_eq!(
        equal(
            &env,
            &sequence,
            &seq(vec![plus_zero.clone(), one.clone()]),
            &seq(vec![minus_zero.clone(), one.clone()])
        ),
        Ok(Outcome::Completed(true))
    );

    let union = |value: &Value| {
        env.union(
            key("U"),
            VariantId::new(key("U"), "V").unwrap(),
            vec![value.clone()],
        )
        .unwrap()
    };
    assert_eq!(
        equal(
            &env,
            &composite("U"),
            &union(&plus_zero),
            &union(&minus_zero)
        ),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        equal(&env, &composite("U"), &union(&qnan), &union(&qnan)),
        Ok(Outcome::Completed(false))
    );
    // The union type is admitted as an `=` operand.
    assert!(env
        .check_equality(
            EqualityOperator::Equal,
            EqualityOperand::typed(composite("U")),
            EqualityOperand::typed(composite("U")),
            &EnumMemberIndex::default(),
        )
        .is_ok());
}

/// FR-149-AC-25: NaN leaves are unequal to themselves, while signed zero
/// leaves compare equal inside a composite equality plan.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-25")]
#[test]
fn nan_leaf_and_signed_zero_leaf_cases() {
    use filament_exact::{FloatType, IeeeValue, IeeeWidth};

    let float = ValueType::Float(FloatType::exact(IeeeWidth::Binary64));
    let env = TypeEnvironment::new(
        [record(
            "FloatLeaf",
            vec![field("value", float, Presence::Required)],
        )],
        [],
    )
    .unwrap();
    let record_type = composite("FloatLeaf");
    let value = |bits| {
        env.record(
            key("FloatLeaf"),
            vec![(
                "value",
                FieldValue::Present(Value::Float(IeeeValue::binary64(bits))),
            )],
        )
        .unwrap()
    };
    assert_eq!(
        equal(&env, &record_type, &value(0), &value(0x8000_0000_0000_0000)),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        equal(
            &env,
            &record_type,
            &value(0x7ff8_0000_0000_0000),
            &value(0x7ff8_0000_0000_0000)
        ),
        Ok(Outcome::Completed(false))
    );
    let not_equal = env.check_equality(
        EqualityOperator::NotEqual,
        EqualityOperand::typed(record_type.clone()),
        EqualityOperand::typed(record_type.clone()),
        &EnumMemberIndex::default(),
    );
    assert_eq!(
        not_equal.map(|checked| {
            checked.evaluate(
                &env,
                &value(0x7ff8_0000_0000_0000),
                &value(0x7ff8_0000_0000_0000),
                &mut Meter::new(UNLIMITED),
            )
        }),
        Ok(Outcome::Completed(true)),
        "a record containing NaN is unequal to itself"
    );
}
