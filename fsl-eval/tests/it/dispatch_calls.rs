// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-196 D06-D08: the checked-layer/runtime half of FR-151 dispatch calls
//! that `tests/model_dispatch.rs`'s D01-D05 (link-time linking) explicitly
//! do not cover — `dispatch.select` evaluation with effective-precondition
//! decision (D06), the clause-kind restriction on a dispatched
//! `receiver.member(args)` call (D07), and the FR-146 call-graph refusal of
//! a cycle through a dispatch edge (D08) — plus one end-to-end test of the
//! `crate::check::checked_dispatch` bridge (ADR-011 §7.3 M-2: moved
//! here from `crate::model::checked_dispatch`) linking a real model family
//! and evaluating a dispatched call through it.

use crate::cause_assertions;
use crate::support::route;
use crate::RouteCopy as _;

use std::collections::BTreeMap;

use ix_trace_rs::trace;

use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::model::domain_package::OperationEffect;
use filament_eval::{CallFailure, Evaluation};
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::EffectiveId;
use filament_exact::IllTypedCause;
use filament_exact::{Integer, IntegerInterval, LimitKind, Outcome};
use filament_exact::{ObjectId, ObjectReference, UniverseId};
use filament_exact::{Value, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use filament_semantic_value::declaration::{ObjectTypeDeclaration, TypeEnvironment};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_forms::{
    BinaryOperator, ClauseKind, DeclarationSpans, DeclaredClauseKind, Expression, ExpressionSpans,
    FunctionDeclaration, TypeForm,
};
use fsl_foundation::diagnostic::Code;
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::QualifiedName;
use fsl_foundation::Span;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    checked_dispatch_operation, object_type_supertypes, DispatchBridgeRefusal, DispatchRoot,
    OperationClauses,
};
use fsl_semantics::check::{
    AdmittedModel, CheckCause, DispatchFunctionRole, InvalidDispatchDeclaration, ModelClause,
    PackageDeclarations, SemanticCheckRefusal,
};
use fsl_semantics::family::FamilyKind;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::dispatch::GeneralizationClosure;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, NativeValueType,
    ObjectTypeRecord, OperationMemberRecord, OperationResult, ProcessRecord, ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::normalize::{
    normalize, EffectiveView, ModelRefusalCause, NormalizeOutcome,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmissionUsage, AdmittedObservations, DocumentRef, Observation,
};

fn assert_state_model_ill_typed(
    refusal: &SemanticCheckRefusal,
    expected: IllTypedCause,
    raw: &str,
) {
    let CheckCause::StateModel(owner) = &*refusal.cause else {
        panic!("StateModel ownership: {refusal:?}");
    };
    assert_eq!(owner.family(), FamilyKind::StateModel);
    assert_cause_eq!(owner.cause, CheckCause::IllTyped(expected));
    let code = owner.catalog_code().expect("StateModel catalog code");
    assert_eq!((code.code(), code.cause()), ("ill_typed", raw));
    assert_eq!(code.prefix(), Some("state-model"));
}

/// An object type's effective-declaration identity (ADR-013 O-05) for a
/// hand-built fixture with no domain package behind it.
fn object_type(label: &str) -> EffectiveId {
    crate::support::ids::effective_id(label.as_bytes())
}

/// `label`'s effective identity in `view`: the identity the bridge resolves a
/// linked subtype to, and so the one a `Reference<T>` naming it carries.
/// Read from `view`'s declarations directly -- the type-level entry (no
/// owner effective type) whose original key is `label` -- never through
/// `EffectiveView::type_identities`, the accessor the bridge itself uses.
fn view_type(view: &EffectiveView, label: &str) -> EffectiveId {
    let original = DeclarationKey::fixture(label);
    view.declarations()
        .iter()
        .find(|entry| entry.owner_effective_type().is_none() && *entry.original() == original)
        .map(|entry| entry.effective_id())
        .unwrap_or_else(|| panic!("{label} has a type-level effective declaration"))
}

/// `label`'s effective identity in [`bridge_bundle`]'s view.
fn ab_type(label: &str) -> EffectiveId {
    view_type(&bridge_view(&bridge_bundle()), label)
}

/// This file's `types(receiver_type)` always registers
/// `receiver_type` under the fixed declared name "Receiver" -- see that
/// function's own `ObjectTypeDeclaration::new` call -- so a
/// `FunctionDeclaration`'s own `self` parameter names it this way,
/// regardless of what `receiver_type`'s own digest happens to be.
fn receiver_type_form() -> TypeForm {
    crate::support::type_form::named_type_form("Receiver")
}

/// FR-094: the domain package this file's hand-built fixtures dispatch
/// over, declaring every object type they name (`Receiver`, `Super`, `Sub`,
/// `Unrelated`) under [`object_type`]'s fixed identities. `check` keys each
/// `Reference<T>` by `T`'s declaration in this package.
fn receiver_model() -> AdmittedModel {
    let labels = [
        "ix://test/orders/dispatch-calls.Receiver",
        "ix://test/orders/dispatch-calls.Super",
        "ix://test/orders/dispatch-calls.Sub",
        "ix://test/orders/dispatch-calls.Unrelated",
    ];
    let records = labels
        .iter()
        .map(|label| {
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: DeclarationKey::fixture(*label),
                interface_features: None,
                abstract_type: false,
                supertypes: Vec::new(),
            })
        })
        .collect();
    let domain_package = DomainPackage::new(DomainPackageRef::fixture("dispatch-calls"), records);
    AdmittedModel::fixture(
        &domain_package,
        labels
            .iter()
            .map(|label| (object_type(label), DeclarationKey::fixture(*label))),
    )
}

/// FR-094: a hand-built clause function's owner, `Receiver.size`'s clause
/// of `kind`.
fn size_clause(kind: DeclaredClauseKind) -> ModelClause {
    ModelClause {
        declaration: DeclarationKey::fixture("ix://test/orders/dispatch-calls.Receiver.size"),
        kind,
        source_declaration: None,
    }
}

fn types(receiver_type: EffectiveId) -> TypeEnvironment {
    TypeEnvironment::new(
        [],
        [ObjectTypeDeclaration::new(
            receiver_type,
            "Receiver",
            vec![],
        )],
    )
    .unwrap()
}

fn universe() -> UniverseId {
    crate::support::ids::universe_id(b"dispatch-calls-universe")
}

fn receiver_reference(receiver_type: EffectiveId, identity: &str) -> ObjectReference {
    crate::object_reference(universe(), receiver_type, crate::object_id(identity))
}

fn objects(receiver_type: EffectiveId, identity: &str) -> ObjectEnvironment {
    let types = types(receiver_type.clone());
    ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [(receiver_reference(receiver_type, identity), vec![])],
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    )
}

/// Unwraps a completed kernel evaluation, panicking with the actual shape on
/// any family-owned refusal/undefined result -- the completed-value tests in
/// this file assert only on `Outcome`, never on a family cause (TC-386/OQ
/// concrete-cause assertions belong to the producing family's own unit
/// tests, per FR-090's own AC).
fn evaluated(evaluation: Evaluation) -> Outcome<Value> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected FamilyOutcome::Evaluated(_), got {other:?}"),
    }
}

/// Unwraps a family-owned `Undefined` result's [`UndefinedRecord`] -- the
/// seam-level assertion FR-090-AC-11/AC-12 call for (reason + fields), never
/// the concrete producing type.
fn undefined_record(evaluation: Evaluation) -> UndefinedRecord {
    match evaluation.outcome {
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => cause.undefined_record(),
        other => panic!("expected FamilyOutcome::FamilyEvaluated(Undefined(_)), got {other:?}"),
    }
}

fn dispatch_expression_on(receiver: &str) -> Expression {
    Expression::dispatch(
        Expression::name(receiver.to_owned()),
        "size".to_owned(),
        Vec::new(),
    )
}

fn dispatch_expression() -> Expression {
    dispatch_expression_on("self")
}

/// A one-candidate dispatch package: `functions[0]` is the linked
/// candidate's body (always `1`); `functions[1]`, when `precondition` is
/// given, is its effective precondition. `dispatch_tables[0]` links
/// `receiver_type` to it; `dispatch_operations[0]` is the `self.size()`
/// call site's target, declared `result`.
fn one_candidate_package(
    receiver_type: EffectiveId,
    precondition: Option<Expression>,
    result: ValueType,
) -> PackageDeclarations {
    let body_value = match &result {
        ValueType::Integer => Expression::integer(1_i64),
        ValueType::Boolean => Expression::boolean(true),
        other => panic!("this fixture only supports Integer/Boolean results, not {other:?}"),
    };
    let mut functions = vec![FunctionDeclaration::clause(
        "candidate.body()",
        vec![("self".to_owned(), receiver_type_form())],
        crate::support::type_form::type_form(&result),
        None,
        body_value,
        DeclaredClauseKind::Body,
    )];
    let precondition_index = precondition.map(|expression| {
        functions.push(FunctionDeclaration::clause(
            "candidate.precondition",
            vec![("self".to_owned(), receiver_type_form())],
            crate::support::type_form::type_form(&ValueType::Boolean),
            None,
            expression,
            DeclaredClauseKind::Precondition,
        ));
        functions.len() - 1
    });
    // The precondition function (when present) is its own authored clause,
    // reachable from the static FR-146 call-graph regardless of the runtime
    // guard's own decision (`DispatchCandidate::precondition_clauses`); this
    // single-candidate fixture has no redefinition ancestry, so the set is
    // just the precondition function itself (D08's self-loop depends on this).
    let precondition_clauses = precondition_index.into_iter().collect();
    let mut model_clauses = BTreeMap::from([(0, size_clause(DeclaredClauseKind::Body))]);
    if let Some(index) = precondition_index {
        model_clauses.insert(index, size_clause(DeclaredClauseKind::Precondition));
    }
    let table = filament_checked::construct::dispatch_table(
        vec![(
            receiver_type.clone(),
            filament_checked::construct::dispatch_candidate(
                0,
                precondition_index,
                precondition_clauses,
            ),
        )],
        1,
    );
    {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types(receiver_type.clone());
        declarations.functions = functions;
        declarations.dispatch_operations = vec![DispatchOperation {
            receiver_type: receiver_type.clone(),
            member: "size".to_owned(),
            parameters: Vec::new(),
            required_arity: 0,
            result,
            selected_operation_owner: receiver_type,
            selected_operation: "size".to_owned(),
            table: 0,
        }];
        declarations.dispatch_tables = vec![table];
        declarations.models = vec![receiver_model()];
        declarations.model_clauses = model_clauses;
        declarations
    }
}

/// D07 (FR-151-AC-2): a dispatched `receiver.member(args)` call is admitted
/// while checking an invariant, precondition or postcondition, and refused
/// `ill_typed`/`operator-ineligible` while checking a function or operation
/// body — the same `ClauseKind` context every ordinary named-function body
/// checks under.
#[trace("FSpec-TC-196")]
#[test]
fn d07_dispatch_call_admitted_only_inside_invariant_precondition_postcondition() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![("self".to_owned(), ValueType::Reference(receiver_type))];
    let expression = dispatch_expression();

    for allowed in [
        ClauseKind::Invariant,
        ClauseKind::Precondition,
        ClauseKind::Postcondition,
    ] {
        let checked = package.check_clause_expression(
            parameters.clone(),
            &expression,
            None,
            allowed,
            CheckMode::Kernel,
            CheckingLimits::default(),
        );
        assert!(
            checked.is_ok(),
            "{allowed:?} should admit a dispatched call, got {checked:?}"
        );
    }

    let refusal = package
        .check_clause_expression(
            parameters,
            &expression,
            None,
            ClauseKind::Body,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect_err("a function/operation body must refuse a dispatched call");
    assert_state_model_ill_typed(
        &refusal,
        IllTypedCause::OperatorIneligible,
        "operator-ineligible",
    );
}

/// D07, in TC-196's own shape: `function f using V(r: Reference<M::A>):
/// Integer pure { if r.size() >= 1 then 1 else 0 }` is refused
/// `ill_typed`/`operator-ineligible` at `r.size()` — an ordinary named
/// function admitted alongside the dispatch table, not a standalone
/// clause expression.
#[trace("FSpec-TC-196")]
#[test]
fn d07_own_shape_a_dispatch_call_inside_an_ordinary_function_body_is_refused() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type, None, ValueType::Integer);
    let body = Expression::if_then_else(
        Expression::binary(
            BinaryOperator::GreaterOrEqual,
            dispatch_expression_on("r"),
            Expression::integer(1_i64),
        ),
        Expression::integer(1_i64),
        Expression::integer(0_i64),
    );
    package.functions.push(FunctionDeclaration::new(
        "f",
        vec![("r".to_owned(), receiver_type_form())],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        body,
    ));
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a dispatch call inside an ordinary function body must be refused");
    let refusal = refusals
        .iter()
        .find(|refusal| matches!(refusal.cause.as_ref(), CheckCause::StateModel(owner) if matches!(&owner.cause, CheckCause::IllTyped(IllTypedCause::OperatorIneligible))))
        .unwrap_or_else(|| panic!("expected a StateModel OperatorIneligible refusal, got {refusals:?}"));
    assert_state_model_ill_typed(
        refusal,
        IllTypedCause::OperatorIneligible,
        "operator-ineligible",
    );
}

/// FR-151 (`filament.model.dispatch.single/v1`): a dispatch call argument is
/// type-checked "with reference upcasts only" — never the `Integer`/`Int[..]`
/// widening an ordinary call's argument admits.
#[trace("FSpec-TC-196")]
#[test]
fn dispatch_argument_never_admits_integer_to_int_coercion() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let narrow = ValueType::Int(
        IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(10_i64),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );
    let mut package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    package.functions[0].parameters.push((
        "n".to_owned(),
        crate::support::type_form::type_form(&narrow),
    ));
    package.dispatch_operations[0].parameters = vec![narrow];
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![
        ("self".to_owned(), ValueType::Reference(receiver_type)),
        ("n".to_owned(), ValueType::Integer),
    ];
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("n".to_owned())],
    );
    let refusal = checked_package
        .check_clause_expression(
            parameters,
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect_err("an unbounded Integer argument must not coerce into a dispatch operation's Int[..] parameter");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// H1 (#204 round 1), FR-151 (`filament.model.dispatch.single/v1`): a dispatch
/// call argument admits a reference upcast -- an argument statically typed
/// as a proper subtype of the declared parameter type is admitted, and the
/// checked node's own static type narrows to the declared parameter type.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn dispatch_argument_admits_a_reference_upcast() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let super_type = object_type("ix://test/orders/dispatch-calls.Super");
    let sub_type = object_type("ix://test/orders/dispatch-calls.Sub");
    let mut package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    package.functions[0].parameters.push((
        "arg".to_owned(),
        crate::support::type_form::named_type_form("Super"),
    ));
    package.dispatch_operations[0].parameters = vec![ValueType::Reference(super_type.clone())];
    package.types = TypeEnvironment::new(
        [],
        [
            ObjectTypeDeclaration::new(receiver_type.clone(), "Receiver", vec![]),
            ObjectTypeDeclaration::new(super_type.clone(), "Super", vec![]),
            ObjectTypeDeclaration::new(sub_type.clone(), "Sub", vec![])
                .with_supertypes(vec![super_type]),
        ],
    )
    .unwrap();
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![
        ("self".to_owned(), ValueType::Reference(receiver_type)),
        ("arg".to_owned(), ValueType::Reference(sub_type)),
    ];
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("arg".to_owned())],
    );
    let checked = checked_package
        .check_clause_expression(
            parameters,
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect("a proper subtype argument must be admitted as a static upcast");
    assert_eq!(
        *checked.term().body().root().value_type(),
        ValueType::Integer
    );
}

/// `Money <- TaxedMoney` and the unrelated `Fee`, declared beside the
/// receiver object type, with the dispatch operation taking a `Money`.
fn record_dispatch_package() -> (
    fsl_semantics::check::PackageDeclarations,
    [filament_exact::NodeKey; 3],
) {
    record_dispatch_package_guarded(None)
}

/// [`record_dispatch_package`] whose candidate carries the effective
/// `precondition` over `(self, arg)` when given.
fn record_dispatch_package_guarded(
    precondition: Option<Expression>,
) -> (
    fsl_semantics::check::PackageDeclarations,
    [filament_exact::NodeKey; 3],
) {
    use filament_exact::{NodeKey, Presence};
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration,
    };
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let [money, taxed, fee] = [1, 2, 3].map(|byte| crate::support::ids::node_key([byte]));
    let record = |key, name: &str, supertypes: Vec<NodeKey>| {
        CompositeDeclaration::new(
            key,
            name,
            CompositeShape::Record(vec![FieldDeclaration::new(
                "amount",
                ValueType::Integer,
                Presence::Required,
            )]),
        )
        .with_supertypes(supertypes)
    };
    let mut package =
        one_candidate_package(receiver_type.clone(), precondition, ValueType::Integer);
    for function in &mut package.functions {
        function.parameters.push((
            "arg".to_owned(),
            crate::support::type_form::named_type_form("Money"),
        ));
    }
    // The candidate body reads the argument's `amount`, so the value that
    // reaches it is observable.
    package.functions[0] = FunctionDeclaration::clause(
        "candidate.body()",
        package.functions[0].parameters.clone(),
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        Expression::field(Expression::name("arg".to_owned()), "amount"),
        DeclaredClauseKind::Body,
    );
    package.dispatch_operations[0].parameters = vec![ValueType::Composite(money.clone())];
    package.types = TypeEnvironment::new(
        [
            record(money.clone(), "Money", vec![]),
            record(taxed.clone(), "TaxedMoney", vec![money.clone()]),
            record(fee.clone(), "Fee", vec![]),
        ],
        [ObjectTypeDeclaration::new(
            receiver_type,
            "Receiver",
            vec![],
        )],
    )
    .unwrap();
    (package, [money, taxed, fee])
}

/// FR-359-AC-8 (TC-1001 step 2): a dispatch call's argument admits a record
/// whose type conforms to the declared parameter, as it admits a reference
/// upcast, and the checked call node's static type is the operation's result;
/// a parent at a child-typed parameter and an unrelated record refuse
/// `ill_typed`/`type-mismatch`, in the dispatch call's own location.
#[trace("FR-359-AC-8", "TC-1001")]
#[test]
fn dispatch_argument_admits_a_conforming_record_and_refuses_the_rest() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let (package, [money, taxed, fee]) = record_dispatch_package();
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("arg".to_owned())],
    );
    let check = |argument: filament_exact::NodeKey| {
        checked_package.check_clause_expression(
            vec![
                (
                    "self".to_owned(),
                    ValueType::Reference(receiver_type.clone()),
                ),
                ("arg".to_owned(), ValueType::Composite(argument)),
            ],
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
    };
    for admitted in [taxed, money.clone()] {
        let checked = check(admitted).expect("a record conforming to Money is admitted");
        assert_eq!(
            *checked.term().body().root().value_type(),
            ValueType::Integer
        );
    }
    let refusal = check(fee).expect_err("an unrelated record is refused");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
    // A Money at a TaxedMoney-typed parameter is the downcast direction.
    let (mut package, [_, taxed, _]) = record_dispatch_package();
    package.functions[0].parameters.pop();
    package.functions[0].parameters.push((
        "arg".to_owned(),
        crate::support::type_form::named_type_form("TaxedMoney"),
    ));
    package.dispatch_operations[0].parameters = vec![ValueType::Composite(taxed)];
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let refusal = checked_package
        .check_clause_expression(
            vec![
                ("self".to_owned(), ValueType::Reference(receiver_type)),
                ("arg".to_owned(), ValueType::Composite(money)),
            ],
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect_err("a parent at a child-typed parameter is refused");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// FR-359-AC-8 (TC-1001 step 2), run level: a dispatched call with a
/// `TaxedMoney` argument at the `Money` parameter evaluates through the
/// linked candidate's body, and through its effective precondition when it
/// holds; a false guard is `Undefined::PreconditionFalse` and never runs the
/// body. The body returns the argument's `amount`, so the child's value
/// reaches the candidate.
#[trace("FR-359-AC-8", "TC-1001")]
#[test]
fn a_dispatched_call_with_a_child_argument_runs_through_guard_and_body() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("arg".to_owned())],
    );
    for (guard, expected) in [
        (None, Some(5_i64)),
        (Some(true), Some(5)),
        (Some(false), None),
    ] {
        let precondition = guard.map(Expression::boolean);
        let (declarations, [_, taxed, _]) = record_dispatch_package_guarded(precondition);
        let types = declarations.types.route_copy();
        let checked_package = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap();
        let checked = checked_package
            .check_clause_expression(
                vec![
                    (
                        "self".to_owned(),
                        ValueType::Reference(receiver_type.clone()),
                    ),
                    ("arg".to_owned(), ValueType::Composite(taxed.clone())),
                ],
                &call,
                None,
                ClauseKind::Invariant,
                CheckMode::Kernel,
                CheckingLimits::default(),
            )
            .expect("a TaxedMoney checks at the Money parameter");
        let package = CheckedPackage::link(checked_package);
        let argument = types
            .record(
                taxed,
                vec![(
                    "amount",
                    filament_exact::FieldValue::Present(Value::Integer(Integer::from(5_i64))),
                )],
            )
            .unwrap();
        let evaluation = package
            .evaluate(
                &checked,
                vec![
                    Value::Reference(receiver_reference(receiver_type.clone(), "r1")),
                    argument,
                ],
                &objects(receiver_type.clone(), "r1"),
                &mut route::root(&route::bounds()),
            )
            .unwrap();
        match (expected, evaluation.outcome) {
            (Some(value), FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(found)))) => {
                assert_eq!(found, Integer::from(value), "guard {guard:?}");
            }
            (None, FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause))) => {
                assert_eq!(
                    cause.undefined_record().reason,
                    UndefinedReason::PreconditionFalse,
                    "guard {guard:?}"
                );
            }
            (_, other) => panic!("guard {guard:?}: unexpected {other:?}"),
        }
    }
}

/// H1 (#204 round 1), FR-151: the upcast admission is one-directional --
/// passing an argument statically typed as a proper *supertype* of the
/// declared parameter (the "downcast" direction) is refused
/// `ill_typed`/`type-mismatch`, exactly as an unrelated type would be.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn dispatch_argument_refuses_a_reference_downcast() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let super_type = object_type("ix://test/orders/dispatch-calls.Super");
    let sub_type = object_type("ix://test/orders/dispatch-calls.Sub");
    let mut package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    package.functions[0].parameters.push((
        "arg".to_owned(),
        crate::support::type_form::named_type_form("Sub"),
    ));
    package.dispatch_operations[0].parameters = vec![ValueType::Reference(sub_type.clone())];
    package.types = TypeEnvironment::new(
        [],
        [
            ObjectTypeDeclaration::new(receiver_type.clone(), "Receiver", vec![]),
            ObjectTypeDeclaration::new(super_type.clone(), "Super", vec![]),
            ObjectTypeDeclaration::new(sub_type, "Sub", vec![])
                .with_supertypes(vec![super_type.clone()]),
        ],
    )
    .unwrap();
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![
        ("self".to_owned(), ValueType::Reference(receiver_type)),
        ("arg".to_owned(), ValueType::Reference(super_type)),
    ];
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("arg".to_owned())],
    );
    let refusal = checked_package
        .check_clause_expression(
            parameters,
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect_err("a supertype argument must never be admitted where a subtype is required");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// H1 (#204 round 1), FR-151: an argument statically typed as a reference to
/// an object type unrelated to the declared parameter (neither an ancestor
/// nor a descendant) is refused `ill_typed`/`type-mismatch`.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn dispatch_argument_refuses_an_unrelated_reference_type() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let super_type = object_type("ix://test/orders/dispatch-calls.Super");
    let unrelated_type = object_type("ix://test/orders/dispatch-calls.Unrelated");
    let mut package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    package.functions[0].parameters.push((
        "arg".to_owned(),
        crate::support::type_form::named_type_form("Super"),
    ));
    package.dispatch_operations[0].parameters = vec![ValueType::Reference(super_type.clone())];
    package.types = TypeEnvironment::new(
        [],
        [
            ObjectTypeDeclaration::new(receiver_type.clone(), "Receiver", vec![]),
            ObjectTypeDeclaration::new(super_type, "Super", vec![]),
            ObjectTypeDeclaration::new(unrelated_type.clone(), "Unrelated", vec![]),
        ],
    )
    .unwrap();
    let checked_package = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![
        ("self".to_owned(), ValueType::Reference(receiver_type)),
        ("arg".to_owned(), ValueType::Reference(unrelated_type)),
    ];
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("arg".to_owned())],
    );
    let refusal = checked_package
        .check_clause_expression(
            parameters,
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect_err("an unrelated reference type must never be admitted");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// D07: a synthesized dispatch candidate body is never
/// `callable_by_name` — an ordinary named `Call` targeting it by its
/// internal name (`"candidate.body()"`) is refused `missing-name`, the same
/// as any other undeclared name, closing the bypass that would otherwise
/// let an ordinary function body reach a dispatch candidate's own body or
/// precondition clause without ever going through `dispatch_call`'s
/// clause-kind restriction.
#[trace("FSpec-TC-196")]
#[test]
fn synthesized_dispatch_candidate_is_not_callable_by_name() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type, None, ValueType::Integer);
    package.functions.push(FunctionDeclaration::new(
        "f",
        vec![("self".to_owned(), receiver_type_form())],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        Expression::call(
            "candidate.body()".to_owned(),
            vec![Expression::name("self".to_owned())],
        ),
    ));
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a synthesized candidate body must not be callable by name");
    assert!(
        refusals
            .iter()
            .any(|refusal: &SemanticCheckRefusal| matches!(refusal.cause.as_ref(), CheckCause::MissingName(name) if name == "candidate.body()")),
        "expected a MissingName(\"candidate.body()\") refusal, got {refusals:?}"
    );
}

/// D07's bypass closed at the other entry point: `CheckedPackage::call`, the
/// public runtime path that invokes a function by name directly (never
/// through a checked expression tree, so `check.rs`'s own
/// `callable_by_name` gate on `Expression::Call` never runs), must not be
/// able to reach a synthesized dispatch candidate body either.
///
/// **Rebuilt (PR #262 review, finding F5).** An earlier version of this
/// test named the target with a two-segment `QualifiedName` (`["candidate",
/// "body"]`), reasoning that a real FR-151 synthesized name always contains
/// a literal `.` and so can never be a single identifier segment
/// `QualifiedName::new` accepts (`is_identifier` admits no `.`). That is
/// true, but it means the test never reached the `callable_by_name` filter
/// at all: `function.as_unqualified()` already returns `None` for two
/// segments, so `package.call` refuses at that guard, before
/// `self.function(name).filter(|(_, checked)|
/// checked.signature.callable_by_name)` -- the actual mechanism this test
/// exists to probe -- ever runs. Deleting the `.filter(...)` call still made
/// the old assertion pass, which is exactly F5's "test that cannot fail the
/// way it is written" shape. This version instead builds a minimal package
/// (no dispatch table needed) whose one function is declared through
/// [`FunctionDeclaration::clause`] -- the same crate-internal, never
/// name-callable constructor FR-151 dispatch candidates use -- under a
/// name that *is* a single plain identifier (`FunctionDeclaration::clause`
/// itself places no dot-free restriction on `name`; only `QualifiedName`
/// does), so `as_unqualified()` succeeds, `self.function` finds a real
/// declaration by that identifier, and refusal can only come from the
/// `callable_by_name` filter itself.
#[trace("FSpec-TC-196")]
#[test]
fn checked_package_call_refuses_a_non_callable_by_name_function_found_by_lookup() {
    let graph = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.functions = vec![FunctionDeclaration::clause(
            "internal_guard",
            vec![],
            crate::support::type_form::type_form(&ValueType::Boolean),
            None,
            Expression::boolean(true),
            DeclaredClauseKind::Body,
        )];
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("a single clause-kind function with no dispatch table checks cleanly");
    let package = CheckedPackage::link(graph);
    let objects = ObjectEnvironment::default();
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let refusal = package
        .call(
            &QualifiedName::unqualified(
                "internal_guard",
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .unwrap(),
            Vec::new(),
            &objects,
            &mut meter,
        )
        .expect_err(
            "a function declared through FunctionDeclaration::clause must not be callable by \
             name even when found by plain-identifier lookup",
        );
    assert_eq!(
        refusal,
        CallFailure::Input(InputRefusal::UnknownFunction("internal_guard".to_owned()))
    );
}

// The deletion of this crate's second v2 producer removed its round-trip
// test here; FR-065-AC-2 is now backed by `fsl-package/src/emit/tests.rs`'s
// `a_function_identity_survives_emission_and_the_i2_read`.

/// [`FunctionDeclaration::clause`] takes [`DeclaredClauseKind`], which has
/// no `Postcondition` variant: the only path that can actually stand behind
/// a real postcondition, `CheckedPackage::check_postcondition_expression`,
/// remains fully reachable and unaffected by that narrowing — it is a
/// standalone expression check outside `PackageDeclarations::functions`
/// entirely, never routed through `FunctionDeclaration::clause` at all.
#[trace("FSpec-TC-196")]
#[test]
fn check_postcondition_expression_still_admits_a_real_postcondition() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let parameters = vec![("self".to_owned(), ValueType::Reference(receiver_type))];
    let checked = package
        .check_postcondition_expression(
            parameters,
            &Expression::boolean(true),
            Some(&ValueType::Boolean),
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect("check_postcondition_expression must still admit an ordinary postcondition");
    assert_eq!(
        checked.term().body().root().value_type(),
        &ValueType::Boolean
    );
}

/// FR-151: an out-of-range candidate body function index is refused
/// `invalid_package`/`invalid-value` upfront, before any node is typed —
/// never an `unwrap_or_default`/panic on the malformed table — and the
/// refusal names the out-of-range role and index rather than a free-form
/// string.
#[trace("FSpec-TC-196")]
#[test]
fn dispatch_candidate_with_an_out_of_range_body_index_is_refused_invalid_dispatch() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    package.dispatch_tables[0] = filament_checked::construct::dispatch_table(
        vec![(
            receiver_type,
            filament_checked::construct::dispatch_candidate(99, None, Vec::new()),
        )],
        1,
    );
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("an out-of-range candidate body index must be refused");
    assert!(
        refusals
            .iter()
            .any(|refusal: &SemanticCheckRefusal| matches!(
                refusal.cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(detail)
                    if matches!(
                        **detail,
                        InvalidDispatchDeclaration::FunctionOutOfRange {
                            role: DispatchFunctionRole::Body,
                            index: 99,
                        }
                    )
            )),
        "expected an InvalidDispatchDeclaration/FunctionOutOfRange refusal, got {refusals:?}"
    );
}

/// FR-151: a candidate body whose declared parameter count does not match
/// the dispatch operation's own arity (receiver plus arguments) is refused
/// `invalid_package`/`invalid-value`, not admitted with a silently
/// mismatched call frame — and the refusal is located at the candidate
/// function's own declaration, not the expression root.
#[trace("FSpec-TC-196")]
#[test]
fn dispatch_candidate_with_a_mismatched_arity_is_refused_invalid_dispatch() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type, None, ValueType::Integer);
    // The operation declares one extra Integer argument that no candidate
    // function accepts (`one_candidate_package`'s body only takes `self`).
    package.dispatch_operations[0].parameters = vec![ValueType::Integer];
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a candidate/operation arity mismatch must be refused");
    assert!(
        refusals
            .iter()
            .any(|refusal: &SemanticCheckRefusal| matches!(
                refusal.cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(detail)
                    if matches!(
                        **detail,
                        InvalidDispatchDeclaration::Arity {
                            role: DispatchFunctionRole::Body,
                            index: 0,
                            declared: 1,
                            expected: 2,
                        }
                    )
            )),
        "expected an InvalidDispatchDeclaration/Arity refusal, got {refusals:?}"
    );
    let location = refusals
        .iter()
        .find(|refusal| {
            matches!(
                refusal.cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(detail)
                    if matches!(**detail, InvalidDispatchDeclaration::Arity { .. })
            )
        })
        .map(|refusal| &refusal.location)
        .expect("an Arity refusal must be present");
    assert_eq!(
        location,
        &Location::root(Origin::Body {
            function: "candidate.body()".to_owned(),
            index: 0,
        }),
        "an Arity refusal must point at the candidate function's own declaration, not the expression root"
    );
}

/// FR-151: a candidate body whose non-receiver parameter type does not
/// match the dispatch operation's own declared argument type is refused
/// `invalid_package`/`invalid-value`, distinct from an arity mismatch, and
/// still located at the candidate function's own declaration.
#[trace("FSpec-TC-196")]
#[test]
fn dispatch_candidate_with_a_mismatched_parameter_type_is_refused_invalid_dispatch() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type, None, ValueType::Integer);
    package.dispatch_operations[0].parameters = vec![ValueType::Integer];
    package.functions[0] = FunctionDeclaration::clause(
        "candidate.body()",
        vec![
            ("self".to_owned(), receiver_type_form()),
            (
                "n".to_owned(),
                crate::support::type_form::type_form(&ValueType::Boolean),
            ),
        ],
        crate::support::type_form::type_form(&ValueType::Integer),
        None,
        Expression::integer(1_i64),
        DeclaredClauseKind::Body,
    );
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a candidate/operation parameter type mismatch must be refused");
    let location = refusals
        .iter()
        .find_map(|refusal| match &*refusal.cause {
            CheckCause::InvalidDispatchDeclaration(detail)
                if matches!(
                    **detail,
                    InvalidDispatchDeclaration::ParameterType {
                        role: DispatchFunctionRole::Body,
                        index: 0,
                    }
                ) =>
            {
                Some(&refusal.location)
            }
            _ => None,
        })
        .unwrap_or_else(|| {
            panic!("expected an InvalidDispatchDeclaration/ParameterType refusal, got {refusals:?}")
        });
    assert_eq!(
        location,
        &Location::root(Origin::Body {
            function: "candidate.body()".to_owned(),
            index: 0,
        }),
        "a ParameterType refusal must point at the candidate function's own declaration, not the expression root"
    );
}

/// FR-151: a candidate body whose declared result type does not match the
/// dispatch operation's own declared result type is refused
/// `invalid_package`/`invalid-value`, distinct from an arity or parameter
/// mismatch, and still located at the candidate function's own declaration.
#[trace("FSpec-TC-196")]
#[test]
fn dispatch_candidate_with_a_mismatched_result_type_is_refused_invalid_dispatch() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let mut package = one_candidate_package(receiver_type, None, ValueType::Integer);
    package.dispatch_operations[0].result = ValueType::Boolean;
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a candidate/operation result type mismatch must be refused");
    let location = refusals
        .iter()
        .find_map(|refusal| match &*refusal.cause {
            CheckCause::InvalidDispatchDeclaration(detail)
                if matches!(
                    **detail,
                    InvalidDispatchDeclaration::ResultType {
                        role: DispatchFunctionRole::Body,
                        index: 0,
                    }
                ) =>
            {
                Some(&refusal.location)
            }
            _ => None,
        })
        .unwrap_or_else(|| {
            panic!("expected an InvalidDispatchDeclaration/ResultType refusal, got {refusals:?}")
        });
    assert_eq!(
        location,
        &Location::root(Origin::Body {
            function: "candidate.body()".to_owned(),
            index: 0,
        }),
        "a ResultType refusal must point at the candidate function's own declaration, not the expression root"
    );
}

/// A two-candidate `model.A`/`model.B` (`B <= A`) bridge fixture, `size`
/// returning `1` for A's own body and `2` for B's, with an optional own
/// precondition on each (`PA`/`PB`). `B.size` redefines `A.size`.
fn ab_bridge_clauses(
    receiver_type: EffectiveId,
    pa: Option<Expression>,
    pb: Option<Expression>,
) -> OperationClauses {
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let b = DeclarationKey::fixture("ix://test/orders/B/size");
    let mut clauses = OperationClauses::default();
    // Both members get a `member` entry (not only the family's original
    // `a`): M5 (#204 round 1) roots a call through `B` at `b` itself, since
    // `B`'s own effective member for "size" is `B.size`, not `A.size`.
    clauses.member.insert(a.clone(), "size".to_owned());
    clauses.member.insert(b.clone(), "size".to_owned());
    for (operation, result) in [(&a, 1_i64), (&b, 2_i64)] {
        clauses.parameters.insert(
            operation.clone(),
            vec![(
                "self".to_owned(),
                ValueType::Reference(receiver_type.clone()),
            )],
        );
        clauses.result.insert(operation.clone(), ValueType::Integer);
        clauses.own_body.insert(
            operation.clone(),
            Expression::integer(Integer::from(result)),
        );
    }
    if let Some(pa) = pa {
        clauses.own_precondition.insert(a, pa);
    }
    if let Some(pb) = pb {
        clauses.own_precondition.insert(b, pb);
    }
    clauses
}

/// Links the `model.A`/`model.B` bridge fixture (see [`bridge_bundle`]) with
/// the given `PA`/`PB` own-precondition clauses, for a call site whose
/// static receiver type is `receiver_type`. The root operation is
/// `receiver_type`'s own effective member for "size" -- `model.A.size` for
/// `model.A` itself, `model.B.size` for `model.B`, since `B` redefines it
/// (M5, #204 round 1: a redefiner is exposed only by its own root, never by
/// its ancestor's) — unchecked, so a caller expecting the check itself to be
/// refused (e.g. a D08 cycle) can inspect the refusals directly.
fn ab_bridge_declarations(
    receiver_type: EffectiveId,
    pa: Option<Expression>,
    pb: Option<Expression>,
) -> PackageDeclarations {
    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let b_type = view_type(&view, "ix://test/orders/B");
    let clauses = ab_bridge_clauses(a_type.clone(), pa, pb);
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let root_key = if receiver_type == b_type {
        DeclarationKey::fixture("ix://test/orders/B/size")
    } else {
        DeclarationKey::fixture("ix://test/orders/A/size")
    };
    let root = DispatchRoot {
        key: root_key,
        closure: GeneralizationClosure::Closed,
    };
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| {
        panic!("expected a linked, checked dispatch family, got {refusal:?}")
    });
    declarations
}

/// [`ab_bridge_declarations`], checked and unwrapped, for callers that
/// expect the check to succeed.
fn ab_bridge_package(
    receiver_type: EffectiveId,
    pa: Option<Expression>,
    pb: Option<Expression>,
) -> CheckedPackage {
    let graph = ab_bridge_declarations(receiver_type, pa, pb)
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    CheckedPackage::link(graph)
}

/// D06 (FR-151-AC-7/AC-8): a `B`-typed receiver, statically declared
/// `Reference<B>` at the call site, always selects `B.size` — the
/// most-specific redefining candidate — never `A.size`, the less-specific
/// method `B.size` redefines. `B` declares no own precondition at all, and
/// `A`'s own precondition is `false`: since the absent-precondition-is-true
/// rule makes `B`'s effective precondition `true`
/// unconditionally (its own clause is absent, so no ancestor's precondition
/// is even consulted), the call still completes with `B`'s own body value,
/// proving both properties at once.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-7", "FSpec-FR-151-AC-8")]
#[test]
fn d06_bridge_absent_precondition_selects_most_specific_never_the_less_specific() {
    let b_type = ab_type("ix://test/orders/B");
    let package = ab_bridge_package(b_type.clone(), Some(Expression::boolean(false)), None);

    let objects = objects(b_type.clone(), "b1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(b_type.clone()))];
    let checked = package
        .checker_record()
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(b_type, "b1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    match evaluated(evaluation) {
        Outcome::Completed(Value::Integer(value)) => assert_eq!(value, Integer::from(2_i64)),
        other => panic!("expected a completed Integer(2) (B's own body), got {other:?}"),
    }
    // Rooted at `model.B.size` itself (M5, #204 round 1: `B` redefines
    // `A.size`, so it is exposed only by its own root, never `A`'s), this
    // table has `B.size` as its one and only candidate: `dispatch.select`
    // sizes `value_occurrences` and its own work-unit charge by that one
    // candidate; `function.call` then charges one further work unit for
    // B's own body — A's body is never even built into this table's own
    // `functions`, let alone charged.
    assert_eq!(meter.consumed(LimitKind::ValueOccurrences), 1);
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 2);
}

/// D06 (FR-151-AC-7/AC-8): an `A`-typed receiver with `A`'s own precondition
/// `false` (no ancestor to inherit from — `A` is the family's root) is
/// refused `Undefined::PreconditionFalse`, and the candidate body's own
/// `function.call` never charges: only `dispatch.select`'s own charge is
/// consumed.
#[trace(
    "FSpec-TC-196",
    "TC-407",
    "FSpec-FR-151-AC-7",
    "FSpec-FR-151-AC-8",
    "FR-090-AC-11"
)]
#[test]
fn d06_bridge_false_precondition_is_undefined_and_never_charges_function_call() {
    let a_type = ab_type("ix://test/orders/A");
    let package = ab_bridge_package(a_type.clone(), Some(Expression::boolean(false)), None);

    let objects = objects(a_type.clone(), "a1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(a_type.clone()))];
    let checked = package
        .checker_record()
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(a_type, "a1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    // The dispatched `receiver.member(args)` call is this checked clause
    // expression's own root (`dispatch_expression()` is a bare `self.size()`
    // call, nothing wraps it), so `precondition-false`'s locus is the root
    // location `check_clause_expression` itself uses: `Origin::Expression`,
    // an empty path. The call is the root here, so this does not by itself
    // tell the call's locus from the root's -- see the sibling test below,
    // which nests the dispatch call one level deep so the two differ.
    assert_eq!(
        evaluation.location,
        Some(Location::root(Origin::Expression))
    );
    assert_eq!(
        undefined_record(evaluation),
        UndefinedRecord {
            reason: UndefinedReason::PreconditionFalse,
            fields: BTreeMap::from([
                ("operation", "size".to_owned()),
                ("selected", "ix://test/orders/A/size".to_owned()),
                ("receiver", "a1".to_owned()),
            ]),
        }
    );
    // Only `dispatch.select` charges (sized by the family's two distinct
    // candidates); the candidate body's own `function.call` never runs.
    assert_eq!(meter.consumed(LimitKind::ValueOccurrences), 2);
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 2);
}

/// FR-090-AC-11/TC-407: a dispatched `receiver.member(args)` call nested
/// one level inside a wrapping expression (`0 + self.size()`, the dispatch
/// call as `Binary`'s `right` child, path `[1]`) reports `precondition-
/// false`'s locus as the dispatch call itself, never the whole checked
/// clause expression's own root (`Origin::Expression`, path `[]`).
/// `DispatchGuard` carries the dispatch node's own location, set at push
/// time from the `NodeKind::Dispatch` node the D06 tests above dispatch
/// through (`fsl-eval/src/value/expression/evaluate.rs`).
#[trace("FSpec-TC-196", "TC-407", "FSpec-FR-151-AC-7", "FR-090-AC-11")]
#[test]
fn d06_bridge_false_precondition_reports_the_dispatched_calls_own_locus_not_the_root() {
    let a_type = ab_type("ix://test/orders/A");
    let package = ab_bridge_package(a_type.clone(), Some(Expression::boolean(false)), None);

    let objects = objects(a_type.clone(), "a1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(a_type.clone()))];
    let nested = Expression::binary(
        BinaryOperator::Add,
        Expression::integer(0_i64),
        dispatch_expression(),
    );
    let checked = package
        .checker_record()
        .check_clause_expression(
            parameters,
            &nested,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(a_type, "a1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    assert_eq!(
        evaluation.location,
        Some(Location::at(Origin::Expression, &[1])),
        "expected the dispatch call's own locus (path [1], the Binary's \
         right child), not the whole expression's root"
    );
    assert_eq!(
        undefined_record(evaluation).reason,
        UndefinedReason::PreconditionFalse
    );
}

/// Two distinct dispatch operations (`size`, `weight`) that happen to share
/// one [`DispatchTable`](filament_checked::model::dispatch::DispatchTable) index: dispatching through `weight` must report
/// `PreconditionFailure.operation == "weight"`, not `"size"`, so the
/// reported operation always comes from this node's own `operation` index
/// (set once, at `check.rs`'s `dispatch_call`) rather than being re-derived
/// at evaluation time by searching `dispatch_operations` for whichever
/// operation happens to name the same `table` first.
#[trace("FSpec-TC-196", "TC-407", "FSpec-FR-151-AC-7", "FR-090-AC-11")]
#[test]
fn d06_two_operations_sharing_one_table_report_the_operation_actually_dispatched() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let functions = vec![
        FunctionDeclaration::clause(
            "shared.body",
            vec![("self".to_owned(), receiver_type_form())],
            crate::support::type_form::type_form(&ValueType::Integer),
            None,
            Expression::integer(1_i64),
            DeclaredClauseKind::Body,
        ),
        FunctionDeclaration::clause(
            "shared.precondition",
            vec![("self".to_owned(), receiver_type_form())],
            crate::support::type_form::type_form(&ValueType::Boolean),
            None,
            Expression::boolean(false),
            DeclaredClauseKind::Precondition,
        ),
    ];
    let table = filament_checked::construct::dispatch_table(
        vec![(
            receiver_type.clone(),
            filament_checked::construct::dispatch_candidate(0, Some(1), vec![1]),
        )],
        1,
    );
    let package = {
        let mut declarations = PackageDeclarations::new(
            fsl_semantics::check::fixture_source(),
            "fixture".to_owned(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        declarations.types = types(receiver_type.clone());
        declarations.functions = functions;
        declarations.dispatch_operations = vec![
            DispatchOperation {
                receiver_type: receiver_type.clone(),
                member: "size".to_owned(),
                parameters: Vec::new(),
                required_arity: 0,
                result: ValueType::Integer,
                selected_operation_owner: receiver_type.clone(),
                selected_operation: "size".to_owned(),
                table: 0,
            },
            DispatchOperation {
                receiver_type: receiver_type.clone(),
                member: "weight".to_owned(),
                parameters: Vec::new(),
                required_arity: 0,
                result: ValueType::Integer,
                selected_operation_owner: receiver_type.clone(),
                selected_operation: "weight".to_owned(),
                table: 0,
            },
        ];
        declarations.dispatch_tables = vec![table];
        declarations.models = vec![receiver_model()];
        declarations.model_clauses = BTreeMap::from([
            (0, size_clause(DeclaredClauseKind::Body)),
            (1, size_clause(DeclaredClauseKind::Precondition)),
        ]);
        declarations
    }
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .unwrap();

    let objects = objects(receiver_type.clone(), "r1");
    let parameters = vec![(
        "self".to_owned(),
        ValueType::Reference(receiver_type.clone()),
    )];
    let weight_call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "weight".to_owned(),
        Vec::new(),
    );
    let checked = package
        .check_clause_expression(
            parameters,
            &weight_call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let package = CheckedPackage::link(package);

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(receiver_type, "r1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    assert_eq!(
        undefined_record(evaluation),
        UndefinedRecord {
            reason: UndefinedReason::PreconditionFalse,
            fields: BTreeMap::from([
                ("operation", "weight".to_owned()),
                ("selected", "shared.body".to_owned()),
                ("receiver", "r1".to_owned()),
            ]),
        }
    );
}

/// D08 (FR-151-AC-3): a strongly connected component reached only through a
/// dispatch edge is refused `invalid_package`/`definition-cycle` — here the
/// candidate's own effective precondition dispatches back to itself, the
/// smallest possible dispatch cycle (call graph nodes `{"candidate.precondition"}`,
/// a single self-loop edge `"candidate.precondition" -> "candidate.precondition"`)
/// — before the measure-decrease obligation (which this pseudo-function,
/// having no `decreases` clause, would otherwise fail on `missing-measure`)
/// is even attempted.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-3")]
#[test]
fn d08_a_cycle_through_a_dispatch_edge_is_refused_definition_cycle() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let package = one_candidate_package(
        receiver_type,
        Some(dispatch_expression()),
        ValueType::Boolean,
    );
    let refusals = package
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a dispatch-edge cycle must be refused");
    let refusal = refusals
        .iter()
        .find(|refusal: &&SemanticCheckRefusal| {
            matches!(refusal.cause.as_ref(), CheckCause::DefinitionCycle { .. })
        })
        .unwrap_or_else(|| panic!("expected a DefinitionCycle refusal, got {refusals:?}"));
    assert_cause_eq!(
        *refusal.cause,
        CheckCause::DefinitionCycle {
            edges: vec![(
                "candidate.precondition".to_owned(),
                "candidate.precondition".to_owned(),
            )],
        }
    );
    assert_eq!(
        refusal.location,
        Location::root(Origin::Body {
            function: "candidate.precondition".to_owned(),
            index: 1,
        })
    );
}

/// FR-151-AC-7: a `B`-typed receiver whose own precondition is `false`,
/// combined through the "own OR ancestor" combinator with `A`'s own
/// (ancestor) precondition also `false`, is refused
/// `Undefined::PreconditionFalse` naming `model.B.size` — never falling back
/// to the less-specific `model.A.size` the ancestor term belongs to.
#[trace("FSpec-TC-196", "TC-407", "FSpec-FR-151-AC-7", "FR-090-AC-11")]
#[test]
fn d06_bridge_own_and_ancestor_precondition_both_false_selects_b_never_a() {
    let b_type = ab_type("ix://test/orders/B");
    let package = ab_bridge_package(
        b_type.clone(),
        Some(Expression::boolean(false)),
        Some(Expression::boolean(false)),
    );

    let objects = objects(b_type.clone(), "b1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(b_type.clone()))];
    let checked = package
        .checker_record()
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(b_type, "b1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    assert_eq!(
        undefined_record(evaluation),
        UndefinedRecord {
            reason: UndefinedReason::PreconditionFalse,
            fields: BTreeMap::from([
                ("operation", "size".to_owned()),
                ("selected", "ix://test/orders/B/size".to_owned()),
                ("receiver", "b1".to_owned()),
            ]),
        }
    );
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 2);
}

/// FR-151-AC-7: the same `B`-typed receiver with `A`'s own precondition
/// `true` completes through the combinator — `B`'s own `false` clause does
/// not block the call once the ancestor term is satisfied. Both `B`'s own
/// clause and the combinator are present and genuinely evaluated (unlike
/// the absent-precondition case, which never builds a combinator at all),
/// so this charges one work unit more than that case: `dispatch.select`,
/// the combinator's own `function.call`, and the candidate body's
/// `function.call`.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-7")]
#[test]
fn d06_bridge_own_false_ancestor_true_completes_through_combinator() {
    let b_type = ab_type("ix://test/orders/B");
    let package = ab_bridge_package(
        b_type.clone(),
        Some(Expression::boolean(true)),
        Some(Expression::boolean(false)),
    );

    let objects = objects(b_type.clone(), "b1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(b_type.clone()))];
    let checked = package
        .checker_record()
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(b_type, "b1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    match evaluated(evaluation) {
        Outcome::Completed(Value::Integer(value)) => assert_eq!(value, Integer::from(2_i64)),
        other => panic!("expected a completed Integer(2) (B's own body), got {other:?}"),
    }
    assert_eq!(meter.consumed(LimitKind::WorkUnits), 3);
}

/// `self.size() >= 0`: a precondition that dispatches back into the same
/// operation it guards, for the D08 bridge tests below.
fn self_recursive_precondition() -> Expression {
    Expression::binary(
        BinaryOperator::GreaterOrEqual,
        dispatch_expression(),
        Expression::integer(0_i64),
    )
}

/// D08 (FR-151-AC-3), through the real [`checked_dispatch_operation`] bridge
/// rather than the hand-built single-candidate fixture
/// [`d08_a_cycle_through_a_dispatch_edge_is_refused_definition_cycle`] above:
/// `A`'s own precondition dispatches back into `A.size` itself
/// (`self.size() >= 0`); `B` declares no own precondition. The static
/// FR-146 ancestry the bridge builds gives exactly one cycle edge,
/// `model.A/size.precondition -> model.A/size.precondition`.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-3")]
#[test]
fn d08_bridge_self_recursive_precondition_is_refused_definition_cycle() {
    let a_type = ab_type("ix://test/orders/A");
    let declarations = ab_bridge_declarations(a_type, Some(self_recursive_precondition()), None);
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a dispatch-edge cycle through the bridge must be refused");
    let refusal = refusals
        .iter()
        .find(|refusal: &&SemanticCheckRefusal| {
            matches!(refusal.cause.as_ref(), CheckCause::DefinitionCycle { .. })
        })
        .unwrap_or_else(|| panic!("expected a DefinitionCycle refusal, got {refusals:?}"));
    assert_cause_eq!(
        *refusal.cause,
        CheckCause::DefinitionCycle {
            edges: vec![(
                "ix://test/orders/A/size.precondition".to_owned(),
                "ix://test/orders/A/size.precondition".to_owned(),
            )],
        }
    );
}

/// D08, with `B` also declaring its own precondition (`false`): this forces
/// the "own OR ancestor" combinator (`model.B/size.precondition.effective`)
/// the bridge only builds for a genuine multi-term disjunction. The cycle
/// is still exactly `model.A/size.precondition -> model.A/size.precondition`
/// — `B`'s combinator dispatches into the same family but never back into
/// itself, so it never joins the cycle. This case is the one that
/// regresses if `DispatchTable::callees` ever goes back to reading
/// `DispatchCandidate::precondition` (the single runtime-absorbed index)
/// instead of `precondition_clauses` (the full static ancestry): `B`'s
/// runtime-absorbed precondition is the combinator's own index, not the
/// authored clauses it disjoins, so the case-1 test above (a single-term
/// candidate with no ancestor) cannot tell the two apart on its own.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-3")]
#[test]
fn d08_bridge_ancestor_cycle_survives_a_sibling_combinator() {
    let a_type = ab_type("ix://test/orders/A");
    let declarations = ab_bridge_declarations(
        a_type,
        Some(self_recursive_precondition()),
        Some(Expression::boolean(false)),
    );
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect_err("a dispatch-edge cycle through the bridge must be refused");
    let refusal = refusals
        .iter()
        .find(|refusal: &&SemanticCheckRefusal| {
            matches!(refusal.cause.as_ref(), CheckCause::DefinitionCycle { .. })
        })
        .unwrap_or_else(|| panic!("expected a DefinitionCycle refusal, got {refusals:?}"));
    assert_cause_eq!(
        *refusal.cause,
        CheckCause::DefinitionCycle {
            edges: vec![(
                "ix://test/orders/A/size.precondition".to_owned(),
                "ix://test/orders/A/size.precondition".to_owned(),
            )],
        }
    );
}

/// FR-151-AC-7: importing an ancestor's own precondition into a
/// descendant's own parameter names is capture-avoiding. `A`'s own
/// precondition, `let b = 5 in a = a`, uses a `let`-bound name (`b`) that
/// happens to collide with `B`'s own parameter name (`b`); renaming `A`'s
/// free `a` into `B`'s `b` while splicing this term into `B`'s combinator
/// must not let that renamed reference fall under the unrelated `let`
/// (which would either wrongly refuse `AmbiguousName { name: "b" }` or
/// silently change what the precondition means, by comparing the `let`'s
/// own `5` to itself instead of `B`'s own receiver parameter to itself).
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-7")]
#[test]
fn d06_bridge_ancestor_let_binder_colliding_with_descendant_parameter_does_not_capture() {
    let a_type = ab_type("ix://test/orders/A");
    let b_type = ab_type("ix://test/orders/B");
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let b = DeclarationKey::fixture("ix://test/orders/B/size");
    let mut clauses = OperationClauses::default();
    clauses.member.insert(a.clone(), "size".to_owned());
    clauses.member.insert(b.clone(), "size".to_owned());
    clauses.parameters.insert(
        a.clone(),
        vec![("a".to_owned(), ValueType::Reference(a_type.clone()))],
    );
    clauses.parameters.insert(
        b.clone(),
        vec![("b".to_owned(), ValueType::Reference(b_type.clone()))],
    );
    clauses.result.insert(a.clone(), ValueType::Integer);
    clauses.result.insert(b.clone(), ValueType::Integer);
    clauses
        .own_body
        .insert(a.clone(), Expression::integer(1_i64));
    clauses
        .own_body
        .insert(b.clone(), Expression::integer(2_i64));
    clauses.own_precondition.insert(
        a.clone(),
        Expression::let_in(
            "b".to_owned(),
            Expression::integer(5_i64),
            Expression::binary(
                BinaryOperator::Equal,
                Expression::name("a".to_owned()),
                Expression::name("a".to_owned()),
            ),
        ),
    );
    clauses
        .own_precondition
        .insert(b.clone(), Expression::boolean(false));

    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let root = DispatchRoot {
        // #204 round 1, M5: rooted at `b`, not the family's original `a` --
        // `B`'s own effective member for "size" is `B.size`, and this test
        // calls through a `B`-typed receiver, so only `B`'s own root exposes
        // `DispatchOperation { receiver_type: b_type, .. }`.
        key: b.clone(),
        closure: GeneralizationClosure::Closed,
    };
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| {
        panic!("expected a linked, checked dispatch family, got {refusal:?}")
    });

    let package = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| {
            panic!("expected the capture-avoiding rename to check cleanly, got {refusals:?}")
        });

    let objects = objects(b_type.clone(), "b1");
    let parameters = vec![("self".to_owned(), ValueType::Reference(b_type.clone()))];
    let checked = package
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let package = CheckedPackage::link(package);

    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(b_type, "b1"))],
            &objects,
            &mut meter,
        )
        .unwrap();
    match evaluated(evaluation) {
        Outcome::Completed(Value::Integer(value)) => assert_eq!(value, Integer::from(2_i64)),
        other => panic!(
            "expected a completed Integer(2) (B's own body) — A's ancestor term reduces to \
             the receiver compared to itself, always true once capture-avoided — got {other:?}"
        ),
    }
}

// --- Bridge integration: crate::check::checked_dispatch -------------------

fn object_type_record(identity: &str, supertypes: Vec<&str>) -> DomainPackageRecord {
    DomainPackageRecord::ObjectType(ObjectTypeRecord {
        key: DeclarationKey::fixture(identity),
        interface_features: None,
        abstract_type: false,
        supertypes: supertypes
            .into_iter()
            .map(DeclarationKey::fixture)
            .collect(),
    })
}

/// #174: every fixture operation in this file is dispatched (checked
/// through `checked_dispatch_operation`), so its model-layer record must
/// itself be a query -- FR-151's own restriction, not merely a checker-layer
/// convention -- a declared result and the default (empty) effect. The
/// result's own value type is never consulted by `link_dispatch`/
/// `checked_dispatch_operation` (only `OperationClauses`'s pre-translated
/// checker `ValueType` is); `normalize`'s own phase-1 reference validation
/// does require it to name a real declared type, so this reuses the
/// operation's own `owner` key, always declared by every fixture bundle in
/// this file.
fn operation_record(
    identity: &str,
    owner: &str,
    has_body: bool,
    redefines: Option<&str>,
) -> DomainPackageRecord {
    DomainPackageRecord::OperationMember(OperationMemberRecord {
        key: DeclarationKey::fixture(identity),
        owner: DeclarationKey::fixture(owner),
        parameters: Vec::new(),
        result: Some(OperationResult {
            value_type: ValueTypeRef::Package(DeclarationKey::fixture(owner)),
            multiplicity: Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
        }),
        effect: OperationEffect::default(),
        requires: Vec::new(),
        ensures: Vec::new(),
        has_body,
        redefines: redefines.map(DeclarationKey::fixture),
    })
}

/// `model.A`/`model.B` (`B` <= `A`), each declaring its own `size` body;
/// `B.size` redefines `A.size`. Mirrors `tests/model_dispatch.rs`'s D01
/// fixture style, minus the diamond (only one redefinition edge is needed
/// to prove the bridge links a real family end to end).
fn bridge_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls"),
        vec![
            object_type_record("ix://test/orders/A", vec![]),
            object_type_record("ix://test/orders/B", vec!["ix://test/orders/A"]),
            operation_record("ix://test/orders/A/size", "ix://test/orders/A", true, None),
            operation_record(
                "ix://test/orders/B/size",
                "ix://test/orders/B",
                true,
                Some("ix://test/orders/A/size"),
            ),
        ],
    )
}

fn bridge_view(domain_package: &DomainPackage) -> EffectiveView {
    match normalize(
        domain_package,
        ModelNormalizationLimits::UNLIMITED,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    ) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("expected a completed effective view, got {other:?}"),
    }
}

/// ADR-013 O-05: the bridge keys each object type by the effective
/// identity `model` computed over the view -- the identity a `Reference<T>`
/// value's type component carries -- never a caller-supplied key. `B`'s
/// declared supertype `A` resolves through the same view, so the result
/// admits into a `TypeEnvironment` in which `B` conforms to `A`.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn bridge_keys_object_types_by_their_effective_identity() {
    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let (a, b) = (
        view_type(&view, "ix://test/orders/A"),
        view_type(&view, "ix://test/orders/B"),
    );
    let supertypes = object_type_supertypes(&view).unwrap();
    assert_eq!(
        supertypes,
        BTreeMap::from([(a.clone(), vec![]), (b.clone(), vec![a.clone()])])
    );

    let types = TypeEnvironment::new(
        [],
        supertypes.into_iter().map(|(key, supertypes)| {
            let name = if key == a { "A" } else { "B" };
            ObjectTypeDeclaration::new(key, name, vec![]).with_supertypes(supertypes)
        }),
    )
    .unwrap();
    assert!(types.conforms(b.clone(), a.clone()));
    assert!(!types.conforms(a, b));
}

/// `EffectiveView::type_identities` holds exactly the view's type-level
/// declarations, each with its own entry's effective identity: the two
/// object types, never a member declaration.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn type_identities_hold_only_type_level_declarations() {
    // `bridge_bundle` plus one field member `model.A.next: model.A`, which
    // `B` inherits, so the view carries member entries next to the types.
    let mut domain_package = bridge_bundle();
    domain_package
        .records
        .push(DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: DeclarationKey::fixture("ix://test/orders/A/next"),
            owner: DeclarationKey::fixture("ix://test/orders/A"),
            value_type: ValueTypeRef::Package(DeclarationKey::fixture("ix://test/orders/A")),
            multiplicity: Multiplicity {
                lower: 0,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
            presence: filament_exact::Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: 0,
        }));
    let view = bridge_view(&domain_package);
    let expected: BTreeMap<DeclarationKey, EffectiveId> =
        ["ix://test/orders/A", "ix://test/orders/B"]
            .into_iter()
            .map(|label| (DeclarationKey::fixture(label), view_type(&view, label)))
            .collect();
    assert_eq!(view.type_identities(), &expected);

    let members: Vec<&DeclarationKey> = view
        .declarations()
        .iter()
        .filter(|entry| entry.owner_effective_type().is_some())
        .map(|entry| entry.original())
        .collect();
    assert!(!members.is_empty(), "the fixture must declare a member");
    for member in members {
        assert!(!view.type_identities().contains_key(member), "{member:?}");
    }
}

fn bridge_clauses(receiver_type: EffectiveId) -> OperationClauses {
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let b = DeclarationKey::fixture("ix://test/orders/B/size");
    let mut clauses = OperationClauses::default();
    clauses.member.insert(a.clone(), "size".to_owned());
    clauses.member.insert(b.clone(), "size".to_owned());
    for (operation, result) in [(&a, 1_i64), (&b, 2_i64)] {
        clauses.parameters.insert(
            operation.clone(),
            vec![(
                "self".to_owned(),
                ValueType::Reference(receiver_type.clone()),
            )],
        );
        clauses.result.insert(operation.clone(), ValueType::Integer);
        clauses.own_body.insert(
            operation.clone(),
            Expression::integer(Integer::from(result)),
        );
    }
    clauses
}

/// End-to-end: `crate::check::checked_dispatch::checked_dispatch_operation`
/// links `model.A.size`'s real two-candidate dispatch family (`model.A.size`
/// and `model.B.size`, which redefines it) from a `DomainPackage`, types both
/// candidates' bodies, and hands back a `PackageDeclarations` whose
/// `.check()` succeeds and whose evaluator runs `self.size()` for an `A`
/// receiver through the real bridge-built table.
///
/// This test evaluates an `A` receiver only; it proves the *bridge* assembles
/// a real multi-candidate table and functions array correctly
/// (`value_occurrences == 2`, below). A `B` receiver does bind at the
/// `Reference<A>` call site -- argument admission is
/// `TypeEnvironment::admits`, which accepts a reference whose type conforms --
/// and `dispatch_selects_the_redeclared_body_for_a_subtype_receiver_over_a_child_argument`
/// evaluates one through this same bridge.
#[trace("FSpec-TC-196")]
#[test]
fn bridge_links_a_real_family_and_evaluates_through_the_built_table() {
    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let b_type = view_type(&view, "ix://test/orders/B");
    let clauses = bridge_clauses(a_type.clone());
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );

    let root = DispatchRoot {
        key: DeclarationKey::fixture("ix://test/orders/A/size"),
        closure: GeneralizationClosure::Closed,
    };
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| {
        panic!("expected a linked, checked dispatch family, got {refusal:?}")
    });
    let types = declarations.types.route_copy();
    let package = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();

    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [
                (receiver_reference(a_type.clone(), "a1"), vec![]),
                (receiver_reference(b_type, "b1"), vec![]),
            ],
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );

    let parameters = vec![("self".to_owned(), ValueType::Reference(a_type.clone()))];
    let checked = package
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap();
    let package = CheckedPackage::link(package);

    let meter_a_bounds = route::bounds();
    let mut meter_a = route::root(&meter_a_bounds);
    let evaluation_a = package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver_reference(a_type, "a1"))],
            &objects,
            &mut meter_a,
        )
        .unwrap();
    match evaluated(evaluation_a) {
        Outcome::Completed(Value::Integer(value)) => assert_eq!(value, Integer::from(1_i64)),
        other => panic!("expected a completed Integer(1) for an A receiver, got {other:?}"),
    }
    // The linked family has two candidates (`model.A.size`, `model.B.size`
    // via its redefinition of `model.A.size`): `dispatch.select` sizes
    // `value_occurrences` by that count, exercising the bridge's own
    // `distinct` candidate-count assembly, not only a single-candidate
    // table (already covered by this file's `d06_*`/`d07_*`/`d08_*` tests
    // against a hand-built package).
    assert_eq!(meter_a.consumed(LimitKind::ValueOccurrences), 2);
}

/// The environment the bridge returns declares the domain package's object
/// types with their supertypes, so a call whose argument is a subtype
/// reference admits at a supertype-typed parameter at check time.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn bridge_environment_admits_a_subtype_argument_at_a_supertype_parameter() {
    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let b_type = view_type(&view, "ix://test/orders/B");
    let mut clauses = bridge_clauses(a_type.clone());
    for operation in ["ix://test/orders/A/size", "ix://test/orders/B/size"] {
        clauses
            .parameters
            .get_mut(&DeclarationKey::fixture(operation))
            .expect("bridge_clauses declares every operation")
            .push(("other".to_owned(), ValueType::Reference(a_type.clone())));
    }
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &DispatchRoot {
            key: DeclarationKey::fixture("ix://test/orders/A/size"),
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| panic!("expected a linked dispatch family, got {refusal:?}"));
    let conforms = declarations.types.conforms(
        &b_type.clone(),
        &a_type.clone(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let package = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("other".to_owned())],
    );
    let parameters = vec![
        ("self".to_owned(), ValueType::Reference(a_type.clone())),
        ("other".to_owned(), ValueType::Reference(b_type)),
    ];
    package
        .check_clause_expression(
            parameters,
            &call,
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .expect("a B reference admits at the Reference<A> parameter");
    assert!(
        conforms,
        "the bridge's environment must record B as a subtype of A"
    );
}

/// An object type specializing a process links and checks: the environment
/// the bridge carries declares the process as an object type, so the
/// subtype's supertype edge resolves.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn bridge_links_an_object_type_specializing_a_process() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls-process"),
        vec![
            DomainPackageRecord::Process(ProcessRecord {
                key: DeclarationKey::fixture("ix://test/orders/P"),
                identity_fields: vec![DeclarationKey::fixture("ix://test/orders/P/id")],
                identity_fields_declared: true,
                supertypes: Vec::new(),
                steps: Vec::new(),
            }),
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: DeclarationKey::fixture("ix://test/orders/P/id"),
                owner: DeclarationKey::fixture("ix://test/orders/P"),
                value_type: ValueTypeRef::Native(NativeValueType::Integer),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }),
            object_type_record("ix://test/orders/A", vec!["ix://test/orders/P"]),
            operation_record("ix://test/orders/A/size", "ix://test/orders/A", true, None),
        ],
    );
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let operation = DeclarationKey::fixture("ix://test/orders/A/size");
    let mut clauses = OperationClauses::default();
    clauses.member.insert(operation.clone(), "size".to_owned());
    clauses.parameters.insert(
        operation.clone(),
        vec![("self".to_owned(), ValueType::Reference(a_type.clone()))],
    );
    clauses.result.insert(operation.clone(), ValueType::Integer);
    clauses
        .own_body
        .insert(operation.clone(), Expression::integer(Integer::from(1_i64)));
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &DispatchRoot {
            key: operation,
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| panic!("expected a linked dispatch family, got {refusal:?}"));
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .expect("the linked family checks");
}

fn expression_spans(expression: &Expression) -> DeclarationSpans {
    fn node_count(expression: fsl_forms::ExprRef<'_>) -> usize {
        1 + expression
            .children()
            .into_iter()
            .map(node_count)
            .sum::<usize>()
    }

    fn add_children(
        expression: fsl_forms::ExprRef<'_>,
        parent: fsl_forms::SpanId,
        parent_span: Span,
        spans: &mut ExpressionSpans,
    ) {
        let mut next = parent_span.start + 1;
        for child in expression.children() {
            let child_span = Span {
                start: next,
                end: next + 2 * node_count(child),
            };
            let child_id = spans.push_child(parent, child_span).unwrap();
            add_children(child, child_id, child_span, spans);
            next = child_span.end;
        }
    }

    let body_span = Span {
        start: 0,
        end: 2 * node_count(expression.root()) + 1,
    };
    let mut body = ExpressionSpans::new(body_span).unwrap();
    add_children(expression.root(), body.root(), body_span, &mut body);
    DeclarationSpans {
        declaration: body_span,
        body,
        measure: None,
    }
}

/// TC-196 D01's runtime half: the real linked diamond dispatches a `D`
/// receiver through `B.size` and a `C` receiver through `A.size`, and a
/// cancelled handle stops the dispatched call with its cause.
#[trace("FSpec-TC-196", "FSpec-FR-151-AC-8")]
#[test]
fn d01_runtime_dispatches_d_and_c_receivers_and_stops_when_cancelled() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls-d01"),
        vec![
            object_type_record("ix://test/orders/A", vec![]),
            object_type_record("ix://test/orders/B", vec!["ix://test/orders/A"]),
            object_type_record("ix://test/orders/C", vec!["ix://test/orders/A"]),
            object_type_record(
                "ix://test/orders/D",
                vec!["ix://test/orders/B", "ix://test/orders/C"],
            ),
            operation_record("ix://test/orders/A/size", "ix://test/orders/A", true, None),
            operation_record(
                "ix://test/orders/B/size",
                "ix://test/orders/B",
                true,
                Some("ix://test/orders/A/size"),
            ),
        ],
    );
    let view = bridge_view(&domain_package);
    let (a_type, c_type, d_type) = (
        view_type(&view, "ix://test/orders/A"),
        view_type(&view, "ix://test/orders/C"),
        view_type(&view, "ix://test/orders/D"),
    );
    let clauses = bridge_clauses(a_type.clone());
    let mut normalization_meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let mut declarations_a = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &DispatchRoot {
            key: DeclarationKey::fixture("ix://test/orders/A/size"),
            closure: GeneralizationClosure::Closed,
        },
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut normalization_meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| panic!("expected D01's linked dispatch family, got {refusal:?}"));
    let types = declarations_a.types.route_copy();
    assert!(types.conforms(d_type.clone(), a_type.clone()));
    assert!(types.conforms(c_type.clone(), a_type.clone()));

    let invariant = Expression::binary(
        BinaryOperator::GreaterOrEqual,
        dispatch_expression(),
        Expression::integer(1_i64),
    );
    let selected_d = Expression::binary(
        BinaryOperator::Equal,
        dispatch_expression(),
        Expression::integer(2_i64),
    );
    let selected_c = Expression::binary(
        BinaryOperator::Equal,
        dispatch_expression(),
        Expression::integer(1_i64),
    );
    let profile_identity = fsl_semantics::value::DefinitionRole::Root
        .identity()
        .to_owned();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "d01-invariant"),
        "dispatch-invariant.native",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
object A {}
invariant I using v on A at current { true }
"#,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the invariant source parses");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let mut invariant_template = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        fsl_forms::build_unit(&parsed).expect("the invariant forms build"),
        fsl_semantics::model::intake::SelectedModels::default(),
        Vec::new(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("the original assembler creates the invariant")
    .state_clauses
    .pop()
    .expect("the invariant is retained");
    invariant_template.source_owner = None;
    invariant_template.name_span = Span { start: 0, end: 0 };
    invariant_template.context = a_type.clone();
    invariant_template.selection = AuthoredProfileSelection {
        selection: filament_semantic_value::selection::ProfileSelection {
            alias: "v".to_owned(),
            identity: profile_identity.clone(),
        },
        span: Span { start: 0, end: 0 },
        identity_span: Span { start: 0, end: 0 },
    };
    let add_invariant = |name: &str, body: Expression| {
        let mut clause = invariant_template.route_copy();
        clause.name = name.to_owned();
        clause.spans = expression_spans(&body);
        clause.body = body;
        clause
    };
    declarations_a.state_clauses.extend([
        add_invariant("D01Invariant", invariant),
        add_invariant("D01SelectD", selected_d),
        add_invariant("D01SelectA", selected_c),
    ]);
    let graph_a = declarations_a
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &types,
            [
                (receiver_reference(a_type.clone(), "a1"), vec![]),
                (receiver_reference(d_type.clone(), "d1"), vec![]),
                (receiver_reference(c_type.clone(), "c1"), vec![]),
            ],
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );

    let package = CheckedPackage::link(graph_a);

    // These values are explicitly pre-admitted inputs to the state-clause
    // evaluator. This test covers TC-196 D01's runtime dispatch half, not
    // FR-106's document-admission path.
    let current = Observation {
        identity: DocumentRef {
            authority: "test".to_owned(),
            identity: "tc-196-d01-current".to_owned(),
        },
        environment: objects.clone(),
        populations: BTreeMap::new(),
        out_of_range: Vec::new(),
    };
    let admit_fixture_observation =
        |clause_name: &str, receiver: ObjectReference| AdmittedObservations {
            usage: AdmissionUsage::default(),
            clause: package
                .checked()
                .state_clause(clause_name)
                .expect("the invariant is checked")
                .identity()
                .clone(),
            current: Some(current.clone()),
            pre: None,
            post: None,
            self_object: receiver,
            self_population: None,
            value_origins: Default::default(),
            invocation: None,
            self_kind: fsl_semantics::model::observation::SelfKind::Object,
            receiver_pre: None,
            receiver_post: None,
            parameters: Vec::new(),
            result: None,
            created: Vec::new(),
            deleted: Vec::new(),
        };
    let evaluate_clause =
        |clause_name: &str, receiver_type, identity: &str, bounds: &filament_exact::Bounds| {
            let observations =
                admit_fixture_observation(clause_name, receiver_reference(receiver_type, identity));
            package
                .evaluate_clause(
                    &QualifiedName::unqualified(
                        clause_name,
                        &route::bounds(),
                        &route::builder(route::STORAGE_BYTES),
                    )
                    .unwrap(),
                    &observations,
                    &mut route::root(bounds),
                )
                .unwrap()
                .evaluation
        };

    let selected_d = evaluate_clause("D01SelectD", d_type.clone(), "d1", &route::bounds());
    assert!(matches!(
        evaluated(selected_d),
        Outcome::Completed(Value::Boolean(true))
    ));
    let d_candidate_on_c = evaluate_clause("D01SelectD", c_type.clone(), "c1", &route::bounds());
    assert!(matches!(
        evaluated(d_candidate_on_c),
        Outcome::Completed(Value::Boolean(false))
    ));
    let selected_c = evaluate_clause("D01SelectA", c_type.clone(), "c1", &route::bounds());
    assert!(matches!(
        evaluated(selected_c),
        Outcome::Completed(Value::Boolean(true))
    ));
    let a_candidate_on_d = evaluate_clause("D01SelectA", d_type.clone(), "d1", &route::bounds());
    assert!(matches!(
        evaluated(a_candidate_on_d),
        Outcome::Completed(Value::Boolean(false))
    ));

    let evaluation_a = evaluate_clause("D01Invariant", a_type, "a1", &route::bounds());
    assert!(matches!(
        evaluated(evaluation_a),
        Outcome::Completed(Value::Boolean(true))
    ));

    for (receiver_type, identity) in [(d_type.clone(), "d1"), (c_type, "c1")] {
        let evaluation = evaluate_clause("D01Invariant", receiver_type, identity, &route::bounds());
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ));
    }

    let stopped = evaluate_clause(
        "D01Invariant",
        d_type,
        "d1",
        &route::cancelled(filament_exact::CancelCause::Requested),
    );
    assert!(
        matches!(
            stopped.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(filament_exact::Stop::Cancelled {
                cause: filament_exact::CancelCause::Requested
            }))
        ),
        "a cancelled handle stops the dispatched call: {:?}",
        stopped.outcome
    );
}

/// `model.A` (declares `size`), `model.C` (`<- model.A`, no operation record
/// of its own at all -- inherits `size` unredefined).
fn inherited_only_bridge_bundle() -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls-inherited"),
        vec![
            object_type_record("ix://test/orders/A", vec![]),
            object_type_record("ix://test/orders/C", vec!["ix://test/orders/A"]),
            operation_record("ix://test/orders/A/size", "ix://test/orders/A", true, None),
        ],
    )
}

fn inherited_only_clauses(receiver_type: EffectiveId) -> OperationClauses {
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let mut clauses = OperationClauses::default();
    clauses.member.insert(a.clone(), "size".to_owned());
    clauses.parameters.insert(
        a.clone(),
        vec![("self".to_owned(), ValueType::Reference(receiver_type))],
    );
    clauses.result.insert(a.clone(), ValueType::Integer);
    clauses.own_body.insert(a, Expression::integer(1_i64));
    clauses
}

/// #176: one `checked_dispatch_operation` call for `A.size`, rooted at `A`
/// (`root.receiver_type = a_type`), exposes the dispatch through both `A`
/// (the operation's own declared owner) and `C` (a conforming subtype that
/// only inherits `size`, never redefines it) -- `link_dispatch`'s own table
/// already links `C` to the identical candidate `A.size` (its own
/// conformance-only linking never depended on redefinition), but before
/// #176 only `root.receiver_type` itself ever reached
/// `PackageDeclarations::dispatch_operations`, so a call whose receiver's
/// declared static type was `C` refused `ineligible` even though `C`
/// exposes `size` unambiguously. FR-151 (`filament.model.dispatch.single/v1`):
/// "member-name resolves statically to exactly one exposed effective
/// operation... of the receiver's static type `T`" -- `T` is not required to
/// be the operation's own declared owner.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn bridge_exposes_dispatch_through_an_inherited_static_type_that_never_redefines() {
    let domain_package = inherited_only_bridge_bundle();
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let c_type = view_type(&view, "ix://test/orders/C");
    let clauses = inherited_only_clauses(a_type.clone());
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );

    let root = DispatchRoot {
        key: DeclarationKey::fixture("ix://test/orders/A/size"),
        closure: GeneralizationClosure::Closed,
    };
    let declarations = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| {
        panic!("expected a linked, checked dispatch family, got {refusal:?}")
    });

    let mut receiver_types: Vec<EffectiveId> = declarations
        .dispatch_operations
        .iter()
        .map(|operation| operation.receiver_type.clone())
        .collect();
    receiver_types.sort();
    let mut expected = vec![a_type.clone(), c_type.clone()];
    expected.sort();
    assert_eq!(
        receiver_types, expected,
        "the bridge must expose size through both A (its own declared \
         owner) and C (a conforming subtype that only inherits it)"
    );
    assert!(
        declarations
            .dispatch_operations
            .iter()
            .all(|operation| operation.table == 0),
        "every exposed static type shares the identical linked table"
    );

    let package = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .unwrap();

    // The real proof: a clause whose own `self` parameter is declared
    // `Reference<C>` -- not `A`, the operation's own declared owner --
    // still type-checks `self.size()` as a dispatch call.
    let parameters = vec![("self".to_owned(), ValueType::Reference(c_type))];
    package
        .check_clause_expression(
            parameters,
            &dispatch_expression(),
            None,
            ClauseKind::Invariant,
            CheckMode::Kernel,
            CheckingLimits::default(),
        )
        .unwrap_or_else(|refusal| {
            panic!("a C-typed receiver must dispatch through the inherited A.size: {refusal:?}")
        });
}

/// One declared object type `A` and one operation `A.size`, varied per test
/// below by `result`/`effect` -- the minimal shape needed to reach #174's
/// query-only check without any redefinition family to also link.
fn not_a_query_bundle(result: Option<OperationResult>, effect: OperationEffect) -> DomainPackage {
    DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls-not-a-query"),
        vec![
            object_type_record("ix://test/orders/A", vec![]),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: DeclarationKey::fixture("ix://test/orders/A/size"),
                owner: DeclarationKey::fixture("ix://test/orders/A"),
                parameters: Vec::new(),
                result,
                effect,
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: true,
                redefines: None,
            }),
        ],
    )
}

/// Runs `checked_dispatch_operation` against `not_a_query_bundle`'s own
/// `model.A.size` and returns the refusal it must produce.
fn not_a_query_refusal(domain_package: &DomainPackage) -> DispatchBridgeRefusal {
    let view = bridge_view(domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let clauses = inherited_only_clauses(a_type);
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let root = DispatchRoot {
        key: DeclarationKey::fixture("ix://test/orders/A/size"),
        closure: GeneralizationClosure::Closed,
    };
    checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect_err("a non-query dispatch target must refuse, not link")
}

/// #174 (FR-151, `filament.model.dispatch.single/v1`): "Only query operations,
/// whose result is present and whose effect set is empty, may be called."
/// `model.A.size` declares no result at all -- refused `NotAQuery`, not
/// silently admitted as a dispatch target.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn checked_dispatch_operation_refuses_a_dispatch_target_with_no_result() {
    let domain_package = not_a_query_bundle(None, OperationEffect::default());
    match not_a_query_refusal(&domain_package) {
        DispatchBridgeRefusal::NotAQuery(refusal) => {
            assert_eq!(refusal.code, Code::IllTyped);
            assert_eq!(refusal.cause, ModelRefusalCause::OperatorIneligible);
            assert!(
                refusal.detail.contains("ix://test/orders/A/size"),
                "detail must name the offending operation: {}",
                refusal.detail
            );
        }
        other => panic!("expected NotAQuery, got {other:?}"),
    }
}

/// #174: `model.A.size` declares a result but a non-empty effect (it
/// `creates` `model.A`) -- refused `NotAQuery` for the identical reason: FR-151
/// admits only an operation whose effect set is empty as a dispatch target.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn checked_dispatch_operation_refuses_a_dispatch_target_with_a_non_empty_effect() {
    let domain_package = not_a_query_bundle(
        Some(OperationResult {
            value_type: ValueTypeRef::Package(DeclarationKey::fixture("ix://test/orders/A")),
            multiplicity: Multiplicity {
                lower: 1,
                upper: Some(1),
                ordered: false,
                unique: true,
            },
        }),
        OperationEffect {
            modifies: Vec::new(),
            creates: vec![DeclarationKey::fixture("ix://test/orders/A")],
            deletes: Vec::new(),
            ..Default::default()
        },
    );
    match not_a_query_refusal(&domain_package) {
        DispatchBridgeRefusal::NotAQuery(refusal) => {
            assert_eq!(refusal.code, Code::IllTyped);
            assert_eq!(refusal.cause, ModelRefusalCause::OperatorIneligible);
            assert!(
                refusal.detail.contains("ix://test/orders/A/size"),
                "detail must name the offending operation: {}",
                refusal.detail
            );
        }
        other => panic!("expected NotAQuery, got {other:?}"),
    }
}

/// FR-154: an effect set holding only a receiver-scoped write, `deletes
/// self` or a deleted argument is not empty, so each is refused `NotAQuery`
/// exactly as a type-wide `modifies` is.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn checked_dispatch_operation_refuses_a_target_with_only_a_receiver_scoped_effect() {
    let effects = [
        OperationEffect {
            receiver_modifies: vec![DeclarationKey::fixture("ix://test/orders/A/x")],
            ..Default::default()
        },
        OperationEffect {
            deletes_receiver: true,
            ..Default::default()
        },
        OperationEffect {
            deletes_arguments: vec!["p".to_owned()],
            ..Default::default()
        },
    ];
    for effect in effects {
        let mut domain_package = not_a_query_bundle(
            Some(OperationResult {
                value_type: ValueTypeRef::Package(DeclarationKey::fixture("ix://test/orders/A")),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
            }),
            effect.clone(),
        );
        // `model.A.x` must be a declared field for the receiver-scoped write
        // to reach the query-only check.
        domain_package
            .records
            .push(DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: DeclarationKey::fixture("ix://test/orders/A/x"),
                owner: DeclarationKey::fixture("ix://test/orders/A"),
                value_type: ValueTypeRef::Package(DeclarationKey::fixture("ix://test/orders/A")),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }));
        match not_a_query_refusal(&domain_package) {
            DispatchBridgeRefusal::NotAQuery(refusal) => {
                assert_eq!(refusal.code, Code::IllTyped, "{effect:?}");
                assert_eq!(refusal.cause, ModelRefusalCause::OperatorIneligible);
                assert!(
                    refusal.detail.contains("ix://test/orders/A/size"),
                    "{}",
                    refusal.detail
                );
            }
            other => panic!("{effect:?}: expected NotAQuery, got {other:?}"),
        }
    }
}

/// #174 (FR-151, `filament.model.dispatch.single/v1`), H3 (#204 round 1): the
/// query-only check runs against `root.key` first, then every other
/// distinct candidate in plain `DeclarationKey` order -- never
/// `domain_package.records`' own insertion order. `model.B.size` (which
/// redefines `model.A.size`) is declared *before* `model.A.size` in this
/// bundle's own `records`, and is itself also not a query; if the check
/// still walked `ordered_candidates`' record-order sort (the pre-#204-
/// round-1 shape), it would report `model.B.size` first. It must report
/// `model.A.size` -- `root.key`, the statically resolved operation this
/// whole call is about -- regardless.
#[trace("FSpec-TC-196", "FSpec-FR-151")]
#[test]
fn checked_dispatch_operation_checks_root_key_first_not_record_order() {
    let domain_package = DomainPackage::new(
        DomainPackageRef::fixture("bundle.dispatch-calls-h3-root-first"),
        vec![
            object_type_record("ix://test/orders/A", vec![]),
            object_type_record("ix://test/orders/B", vec!["ix://test/orders/A"]),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: DeclarationKey::fixture("ix://test/orders/B/size"),
                owner: DeclarationKey::fixture("ix://test/orders/B"),
                parameters: Vec::new(),
                result: None,
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: true,
                redefines: Some(DeclarationKey::fixture("ix://test/orders/A/size")),
            }),
            DomainPackageRecord::OperationMember(OperationMemberRecord {
                key: DeclarationKey::fixture("ix://test/orders/A/size"),
                owner: DeclarationKey::fixture("ix://test/orders/A"),
                parameters: Vec::new(),
                result: None,
                effect: OperationEffect::default(),
                requires: Vec::new(),
                ensures: Vec::new(),
                has_body: true,
                redefines: None,
            }),
        ],
    );
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let b_type = view_type(&view, "ix://test/orders/B");
    let mut clauses = OperationClauses::default();
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let b = DeclarationKey::fixture("ix://test/orders/B/size");
    for (operation, receiver) in [(&a, a_type), (&b, b_type)] {
        clauses.member.insert(operation.clone(), "size".to_owned());
        clauses.parameters.insert(
            operation.clone(),
            vec![("self".to_owned(), ValueType::Reference(receiver))],
        );
        clauses
            .own_body
            .insert(operation.clone(), Expression::integer(1_i64));
    }
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let root = DispatchRoot {
        key: a.clone(),
        closure: GeneralizationClosure::Closed,
    };
    let refusal = checked_dispatch_operation(
        &view,
        fsl_semantics::check::model_type_environment(
            "fixture",
            &view,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect_err("neither candidate declares a result: the family must refuse, not link");
    match refusal {
        DispatchBridgeRefusal::NotAQuery(refusal) => {
            assert!(
                refusal.detail.contains("ix://test/orders/A/size"),
                "root.key (model.A.size) must be the one reported, not model.B.size \
                 (declared first in domain_package.records): {}",
                refusal.detail
            );
        }
        other => panic!("expected NotAQuery, got {other:?}"),
    }
}

/// `Money <- TaxedMoney` and the unrelated `Fee`, as the composite
/// declarations a `model.A`/`model.B` bridge package carries beside its object
/// types. `TaxedMoney` declares `tax` BEFORE `amount`, so `amount` is field 0
/// of `Money` and field 1 of `TaxedMoney`: a positional read of the child
/// through the parent-typed parameter would return `tax`.
fn money_family() -> (
    [filament_exact::NodeKey; 3],
    [filament_semantic_value::declaration::CompositeDeclaration; 3],
) {
    use filament_exact::Presence;
    use filament_semantic_value::declaration::{
        CompositeDeclaration, CompositeShape, FieldDeclaration,
    };
    let [money, taxed, fee] = [1, 2, 3].map(|byte| crate::support::ids::node_key([byte]));
    let field = |name: &str| FieldDeclaration::new(name, ValueType::Integer, Presence::Required);
    let record = |key, name: &str, fields: Vec<FieldDeclaration>| {
        CompositeDeclaration::new(key, name, CompositeShape::Record(fields))
    };
    (
        [money.clone(), taxed.clone(), fee.clone()],
        [
            record(money.clone(), "Money", vec![field("amount")]),
            record(taxed, "TaxedMoney", vec![field("tax"), field("amount")])
                .with_supertypes(vec![money]),
            record(fee, "Fee", vec![field("amount")]),
        ],
    )
}

/// The `model.A`/`model.B` bridge fixture whose `size` takes `m: Money`:
/// `A.size` returns `m.amount` under the own precondition `m.amount == 3`
/// (which does not imply B's);
/// `B.size`, which redeclares it, returns `m.amount + 100` under the own
/// precondition `m.amount >= 5`, so its effective guard is `B OR A`. Rooted at
/// `B` when `root_at_b` (one candidate), else at `A` (both candidates).
struct MoneyBridge {
    package: CheckedPackage,
    a_type: EffectiveId,
    b_type: EffectiveId,
    keys: [filament_exact::NodeKey; 3],
    types: TypeEnvironment,
}

fn money_bridge(root_at_b: bool) -> MoneyBridge {
    let domain_package = bridge_bundle();
    let view = bridge_view(&domain_package);
    let a_type = view_type(&view, "ix://test/orders/A");
    let b_type = view_type(&view, "ix://test/orders/B");
    let (keys, composites) = money_family();
    let amount = || Expression::field(Expression::name("m".to_owned()), "amount");
    let compare = |operator: BinaryOperator, bound: i64| {
        Expression::binary(
            operator,
            amount(),
            Expression::integer(Integer::from(bound)),
        )
    };
    let a = DeclarationKey::fixture("ix://test/orders/A/size");
    let b = DeclarationKey::fixture("ix://test/orders/B/size");
    let mut clauses = OperationClauses::default();
    clauses.member.insert(a.clone(), "size".to_owned());
    clauses.member.insert(b.clone(), "size".to_owned());
    for operation in [&a, &b] {
        clauses.parameters.insert(
            operation.clone(),
            vec![
                ("self".to_owned(), ValueType::Reference(a_type.clone())),
                ("m".to_owned(), ValueType::Composite(keys[0].clone())),
            ],
        );
        clauses.result.insert(operation.clone(), ValueType::Integer);
    }
    clauses.own_body.insert(a.clone(), amount());
    clauses.own_body.insert(
        b.clone(),
        Expression::binary(
            BinaryOperator::Add,
            amount(),
            Expression::integer(Integer::from(100_i64)),
        ),
    );
    clauses
        .own_precondition
        .insert(a.clone(), compare(BinaryOperator::Equal, 3));
    clauses
        .own_precondition
        .insert(b.clone(), compare(BinaryOperator::GreaterOrEqual, 5));
    let root = DispatchRoot {
        key: if root_at_b { b } else { a },
        closure: GeneralizationClosure::Closed,
    };
    let mut meter = fsl_semantics::model::accounting::NormalizationMeter::new(
        ModelNormalizationLimits::UNLIMITED,
    );
    let types = TypeEnvironment::new(
        composites,
        [
            ObjectTypeDeclaration::new(a_type.clone(), "A", vec![]),
            ObjectTypeDeclaration::new(b_type.clone(), "B", vec![])
                .with_supertypes(vec![a_type.clone()]),
        ],
    )
    .unwrap();
    let declarations = checked_dispatch_operation(
        &view,
        types.clone(),
        &root,
        &clauses,
        fsl_semantics::check::fixture_source(),
        "fixture".to_owned(),
        &mut meter,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .unwrap_or_else(|refusal| panic!("expected a linked dispatch family, got {refusal:?}"));
    let package = CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .unwrap(),
    );
    MoneyBridge {
        package,
        a_type,
        b_type,
        keys,
        types,
    }
}

/// Runs `self.size(m)` over a [`money_bridge`]. The call site is typed
/// `Reference<B>` when `root_at_b`, else `Reference<A>`; the runtime receiver
/// is a `B` when `receiver_is_b`, else an `A`. `argument` names the argument
/// record's declaration and its fields in declared order.
fn run_money_call(
    root_at_b: bool,
    receiver_is_b: bool,
    argument: impl Fn(
        &[filament_exact::NodeKey; 3],
    ) -> (filament_exact::NodeKey, Vec<(&'static str, i64)>),
) -> Result<Evaluation, SemanticCheckRefusal> {
    let bridge = money_bridge(root_at_b);
    let site_type = if root_at_b {
        bridge.b_type.clone()
    } else {
        bridge.a_type.clone()
    };
    let runtime_type = if receiver_is_b {
        bridge.b_type
    } else {
        bridge.a_type
    };
    let (declaration, fields) = argument(&bridge.keys);
    let call = Expression::dispatch(
        Expression::name("self".to_owned()),
        "size".to_owned(),
        vec![Expression::name("m".to_owned())],
    );
    let checked = bridge.package.checker_record().check_clause_expression(
        vec![
            ("self".to_owned(), ValueType::Reference(site_type)),
            ("m".to_owned(), ValueType::Composite(declaration.clone())),
        ],
        &call,
        None,
        ClauseKind::Invariant,
        CheckMode::Kernel,
        CheckingLimits::default(),
    )?;
    let value = bridge
        .types
        .record(
            declaration,
            fields
                .into_iter()
                .map(|(name, amount)| {
                    (
                        name,
                        filament_exact::FieldValue::Present(Value::Integer(Integer::from(amount))),
                    )
                })
                .collect(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap();
    let receiver = receiver_reference(runtime_type, "r1");
    let objects = ObjectEnvironment::new(
        ObjectClosure::new(
            &bridge.types,
            [(receiver.clone(), vec![])],
            &[],
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .unwrap(),
    );
    Ok(bridge
        .package
        .evaluate(
            &checked,
            vec![Value::Reference(receiver), value],
            &objects,
            &mut route::root(&route::bounds()),
        )
        .unwrap())
}

fn completed_integer(evaluation: Evaluation) -> Integer {
    match evaluated(evaluation) {
        Outcome::Completed(Value::Integer(found)) => found,
        other => panic!("expected a completed Integer, got {other:?}"),
    }
}

/// A `TaxedMoney` (`tax` declared first) holding `amount`.
fn taxed_money(
    amount: i64,
) -> impl Fn(&[filament_exact::NodeKey; 3]) -> (filament_exact::NodeKey, Vec<(&'static str, i64)>) {
    move |keys| (keys[1].clone(), vec![("tax", 2), ("amount", amount)])
}

/// FR-359-AC-8 (TC-1001 step 2), run level, B-rooted: `B` redeclares `size`
/// with its own body and guard; a `TaxedMoney` at the `Money` parameter runs
/// `B`'s body over the child's `amount` (read by name, `tax` sits at the
/// position `amount` has in `Money`), the guard decides over the child, a
/// plain `Money` runs the same way, and a `Fee` is refused `type-mismatch`.
/// `B.size` is this table's only candidate.
#[trace("FR-359-AC-8", "TC-1001")]
#[test]
fn a_redeclared_subtype_body_runs_with_a_child_argument() {
    assert_eq!(
        completed_integer(run_money_call(true, true, taxed_money(5)).unwrap()),
        Integer::from(105_i64)
    );
    assert_eq!(
        completed_integer(run_money_call(true, true, taxed_money(40)).unwrap()),
        Integer::from(140_i64)
    );
    let record = undefined_record(run_money_call(true, true, taxed_money(4)).unwrap());
    assert_eq!(record.reason, UndefinedReason::PreconditionFalse);
    assert_eq!(record.fields["selected"], "ix://test/orders/B/size");
    let parent = run_money_call(true, true, |keys| (keys[0].clone(), vec![("amount", 7)])).unwrap();
    assert_eq!(completed_integer(parent), Integer::from(107_i64));
    let refusal = run_money_call(true, true, |keys| (keys[2].clone(), vec![("amount", 7)]))
        .expect_err("a Fee at a Money parameter is refused");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// FR-359-AC-8 (TC-1001 step 2), run level, the FR-151 dispatch case: the call
/// site is typed `Reference<A>` (the family has candidates `A.size` and
/// `B.size`), the runtime receiver is a `B`, and `dispatch.select` picks
/// `B.size` with the effective guard `B OR A` over a `TaxedMoney` argument:
/// B's body runs when either guard holds over the child's `amount` (5 by B's
/// own, 3 by A's alone), and
/// `PreconditionFalse` names `model.B.size` when neither does.
#[trace("FR-359-AC-8", "TC-1001")]
#[test]
fn dispatch_selects_the_redeclared_body_for_a_subtype_receiver_over_a_child_argument() {
    // B's own guard (>= 5) holds, A's (== 3) does not.
    assert_eq!(
        completed_integer(run_money_call(false, true, taxed_money(5)).unwrap()),
        Integer::from(105_i64)
    );
    // Only A's guard holds (3 < 5): the OR admits it, B's body runs.
    assert_eq!(
        completed_integer(run_money_call(false, true, taxed_money(3)).unwrap()),
        Integer::from(103_i64)
    );
    let record = undefined_record(run_money_call(false, true, taxed_money(4)).unwrap());
    assert_eq!(record.reason, UndefinedReason::PreconditionFalse);
    assert_eq!(record.fields["selected"], "ix://test/orders/B/size");
    let refusal = run_money_call(false, true, |keys| (keys[2].clone(), vec![("amount", 9)]))
        .expect_err("a Fee at a Money parameter is refused");
    assert_state_model_ill_typed(&refusal, IllTypedCause::TypeMismatch, "type-mismatch");
}

/// FR-359-AC-8 (TC-1001 step 2), run level: through the same `Reference<A>`
/// call site an `A` receiver selects `A.size`, whose own guard (== 3)
/// decides over the child, and A's body reads the child's `amount` by name.
#[trace("FR-359-AC-8", "TC-1001")]
#[test]
fn dispatch_selects_the_ancestor_body_for_an_ancestor_receiver_over_a_child_argument() {
    assert_eq!(
        completed_integer(run_money_call(false, false, taxed_money(3)).unwrap()),
        Integer::from(3_i64)
    );
    assert_eq!(
        completed_integer(
            run_money_call(false, false, |keys| (keys[0].clone(), vec![("amount", 3)])).unwrap()
        ),
        Integer::from(3_i64)
    );
    // 9 satisfies B's guard but A's is the one in force for an A receiver.
    let record = undefined_record(run_money_call(false, false, taxed_money(9)).unwrap());
    assert_eq!(record.reason, UndefinedReason::PreconditionFalse);
    assert_eq!(record.fields["selected"], "ix://test/orders/A/size");
}

/// FR-495-AC-13 (dispatch half): a dispatch operation naming a table index
/// equal to the table count, and a dispatch table naming a candidate function
/// index equal to the function count, are each refused
/// `invalid_package`/`invalid-value` with the same refusal under both check
/// modes; `Kernel` leaves neither to the evaluator.
#[trace("FR-495-AC-13", "TC-1420")]
#[test]
fn dispatch_declaration_refusals_are_the_same_under_both_check_modes() {
    let receiver_type = object_type("ix://test/orders/dispatch-calls.Receiver");
    let package = || one_candidate_package(receiver_type.clone(), None, ValueType::Integer);
    let refusals_of = |declarations: PackageDeclarations, mode: CheckMode| {
        declarations
            .check(
                mode,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect_err("the malformed dispatch declaration is refused")
    };
    let table_out_of_range = || {
        let mut declarations = package();
        declarations.dispatch_tables.clear();
        declarations
    };
    let functions = package().functions.len();
    let function_out_of_range = || {
        let mut declarations = package();
        declarations.dispatch_tables[0] = filament_checked::construct::dispatch_table(
            vec![(
                receiver_type.clone(),
                filament_checked::construct::dispatch_candidate(functions, None, Vec::new()),
            )],
            1,
        );
        declarations
    };
    let linked = refusals_of(table_out_of_range(), CheckMode::Linked);
    let kernel = refusals_of(table_out_of_range(), CheckMode::Kernel);
    assert_eq!(linked.len(), kernel.len());
    for (left, right) in linked.iter().zip(&kernel) {
        assert_eq!(left.location, right.location);
        assert_cause_eq!(left.cause.as_ref(), right.cause.as_ref());
    }
    assert!(
        matches!(
            linked.as_slice(),
            [SemanticCheckRefusal { cause, .. }] if matches!(
                cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(detail) if matches!(
                    **detail,
                InvalidDispatchDeclaration::TableOutOfRange { table: 0, .. }
                )
            )
        ),
        "{linked:?}"
    );

    let linked = refusals_of(function_out_of_range(), CheckMode::Linked);
    let kernel = refusals_of(function_out_of_range(), CheckMode::Kernel);
    assert_eq!(linked.len(), kernel.len());
    for (left, right) in linked.iter().zip(&kernel) {
        assert_eq!(left.location, right.location);
        assert_cause_eq!(left.cause.as_ref(), right.cause.as_ref());
    }
    assert!(
        matches!(
            linked.as_slice(),
            [SemanticCheckRefusal { cause, .. }] if matches!(
                cause.as_ref(),
                CheckCause::InvalidDispatchDeclaration(detail) if matches!(
                    **detail,
                InvalidDispatchDeclaration::FunctionOutOfRange {
                    role: DispatchFunctionRole::Body,
                    index,
                } if index == functions
                )
            )
        ),
        "{linked:?}"
    );
}
