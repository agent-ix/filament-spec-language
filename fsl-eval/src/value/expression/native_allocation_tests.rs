// SPDX-License-Identifier: AGPL-3.0-or-later
//! Storage stops of ordinary clause evaluation, and the shared fixtures the
//! expression tests build their route context from.

use std::collections::BTreeMap;

use crate::context::{EvalContext, StorageSettings};
use filament_checked::node::NodeKind;
use filament_eval::{FamilyOutcome, StorageLimits};
use filament_exact::{
    Bounds, Cancel, Outcome, PhysicalStop, Stop, StorageClass, Value, ValueLimits,
};
use filament_semantic_value::location::ExpressionLocation;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentProvision, ModelSelections, ObservationLimits, Provisions,
    SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;

use super::{CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};

/// The storage settings the test routes name in a storage stop.
pub(super) const TEST_SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// Finite value limits wide enough for every fixture of the expression tests.
pub(super) fn test_bounds() -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 24,
        },
        Cancel::new(),
    )
}

/// Storage limits wide enough for every fixture of the expression tests.
pub(super) const fn test_limits() -> StorageLimits {
    StorageLimits {
        pending_bytes: 64 << 20,
        builder_bytes: 64 << 20,
    }
}

/// The context of one test route over `bounds`.
pub(super) fn test_context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(bounds, test_limits(), TEST_SETTINGS)
}

/// The closed type environment of `composites` and `object_types`, admitted
/// under the fixture limits of the test support.
pub(crate) fn type_environment(
    composites: impl IntoIterator<Item = filament_semantic_value::declaration::CompositeDeclaration>,
    object_types: impl IntoIterator<Item = filament_semantic_value::declaration::ObjectTypeDeclaration>,
) -> filament_semantic_value::declaration::Admission<
    filament_semantic_value::declaration::TypeEnvironment,
> {
    let (bounds, storage) = crate::test_support::context();
    filament_semantic_value::declaration::TypeEnvironment::bounded(
        composites,
        object_types,
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        &bounds,
        &storage,
    )
}

/// The integer interval `[lower, upper]`, admitted under the fixture limits.
pub(crate) fn fixture_interval(lower: i64, upper: i64) -> filament_exact::IntegerInterval {
    let (bounds, storage) = crate::test_support::context();
    filament_exact::IntegerInterval::construct(
        filament_exact::Integer::from(lower),
        filament_exact::Integer::from(upper),
        &bounds,
        &storage,
    )
    .expect("a fixture interval is ordered")
}

/// The identifier `text`, admitted under the fixture limits.
pub(crate) fn fixture_identifier(text: &str) -> filament_exact::Identifier {
    let (bounds, storage) = crate::test_support::context();
    filament_exact::Identifier::construct(text.to_owned(), &bounds, &storage)
        .expect("a fixture identifier is well formed")
}

/// The population identity of `node`, admitted under the fixture limits.
pub(crate) fn fixture_population_id(node: filament_exact::NodeKey) -> filament_exact::PopulationId {
    let (bounds, storage) = crate::test_support::context();
    filament_exact::PopulationId::construct(node, &bounds, &storage)
        .expect("a fixture population identity is admitted")
}

/// The collection value type over a bounded copy of `collection_type`.
pub(crate) fn fixture_collection_type(
    collection_type: &filament_exact::CollectionType,
) -> filament_exact::ValueType {
    let (bounds, storage) = crate::test_support::context();
    crate::test_support::built(
        collection_type
            .checked_copy(&bounds, &storage)
            .and_then(|copy| filament_exact::ValueType::collection(copy, &bounds, &storage)),
    )
}

/// The object closure of `objects` over `types`, admitted under the fixture
/// limits.
pub(crate) fn fixture_closure<'n>(
    types: &filament_semantic_value::declaration::TypeEnvironment,
    objects: impl IntoIterator<
        Item = (
            filament_exact::ObjectReference,
            Vec<(&'n str, filament_exact::FieldValue)>,
        ),
    >,
    tolerated_dangling: &[filament_exact::ObjectReference],
) -> Result<
    filament_semantic_value::object_closure::ObjectClosure,
    filament_semantic_value::object_closure::ObjectClosureError,
> {
    let (bounds, storage) = crate::test_support::context();
    filament_semantic_value::object_closure::ObjectClosure::new(
        types,
        objects,
        tolerated_dangling,
        &bounds,
        &storage,
    )
}

/// An object identity, admitted under the fixture limits of the test support.
pub(super) fn fixture_object_id(object: &str) -> filament_exact::ObjectId {
    let (bounds, storage) = crate::test_support::context();
    filament_exact::ObjectId::construct(object.to_owned(), &bounds, &storage)
        .expect("a fixture object identity is non-empty")
}

/// A reference to the object `object` of `object_type` in `universe`.
pub(super) fn fixture_reference(
    universe: filament_exact::UniverseId,
    object_type: filament_exact::EffectiveId,
    object: &str,
) -> filament_exact::ObjectReference {
    let (bounds, storage) = crate::test_support::context();
    filament_exact::ObjectReference::construct(
        universe,
        object_type,
        fixture_object_id(object),
        &bounds,
        &storage,
    )
    .expect("a fixture object reference is admitted")
}

/// A collection of `elements` formed under the fixture limits.
pub(super) fn fixture_collection(
    collection_type: &filament_exact::CollectionType,
    elements: Vec<Value>,
) -> Value {
    let (bounds, storage) = crate::test_support::context();
    match filament_exact::form_collection(collection_type, elements, &bounds, &storage) {
        Outcome::Completed(value) => value,
        other => panic!("the fixture collection forms: {other:?}"),
    }
}

/// A present optional value of `payload_type` holding `payload`.
pub(super) fn fixture_option(payload_type: filament_exact::ValueType, payload: Value) -> Value {
    let (bounds, storage) = crate::test_support::context();
    match filament_exact::OptionValue::construct(payload_type, Some(payload), &bounds, &storage) {
        Outcome::Completed(value) => value,
        other => panic!("the fixture optional value forms: {other:?}"),
    }
}

/// A bounded copy of `value`, sharing the stored frame of a collection, record
/// or optional value.
pub(super) fn fixture_copy(value: &Value) -> Value {
    let (bounds, storage) = crate::test_support::context();
    value
        .checked_copy(&bounds, &storage)
        .expect("a fixture value copies within the fixture limits")
}

pub(super) fn observations(
    clause_name: &str,
    package: &CheckedPackage,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    packages: &ModelPackageInput,
    snapshots: &DocumentProvision,
) -> AdmittedObservations {
    let declaration = package
        .checked()
        .state_clause(clause_name)
        .expect("checked clause");
    let facts = ClauseFacts {
        identity: declaration.identity().clone(),
        kind: declaration.kind(),
        context: declaration.context().clone(),
        operation: None,
        operations: {
            let (bounds, storage) = crate::test_support::context();
            crate::test_support::built(
                package
                    .checked()
                    .scope()
                    .operations()
                    .checked_copy(&bounds, &storage),
            )
        },
        named_populations: fsl_semantics::source::state_clause_named_reads(declaration),
    };
    observations_from(
        clause_name,
        package.model_inputs(),
        types,
        &facts,
        packages,
        snapshots,
    )
}

pub(super) fn observations_from(
    clause_name: &str,
    models: ModelSelections<'_>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    facts: &ClauseFacts,
    packages: &ModelPackageInput,
    snapshots: &DocumentProvision,
) -> AdmittedObservations {
    let (bounds, storage) = crate::test_support::context();
    let observations = admit_observations(
        models,
        types,
        facts,
        packages,
        ModelNormalizationLimits::default(),
        &Provisions {
            snapshots,
            invocations: &BTreeMap::new(),
        },
        &ClauseSelection {
            name: clause_name.to_owned(),
            input: ClauseSelectionInput::Current {
                snapshot: crate::test_native_clock::identity(),
                anchor: SelectedAnchor {
                    kind: AnchorKind::Initialization,
                    name: "start".to_owned(),
                },
                self_object: Some(SelectedObject {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        crate::test_native_clock::node(crate::test_native_clock::CLOCKS, "calls"),
                    ),
                    key: "c1".to_owned(),
                }),
            },
        },
        ObservationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("the original complete observation admits");
    assert!(
        observations.self_population.is_some(),
        "the actual self binding has declared population authority"
    );
    observations
}

fn attribute_location(
    package: &CheckedPackage,
    clause_name: &str,
    field_name: &str,
) -> ExpressionLocation {
    let mut pending = vec![package
        .checked()
        .state_clause(clause_name)
        .expect("checked clause")
        .body()
        .root()];
    while let Some(node) = pending.pop() {
        if let NodeKind::Attribute { field, .. } = node.kind() {
            if field.name == field_name {
                return node.location().clone();
            }
        }
        pending.extend(node.children().into_iter().rev());
    }
    panic!("the checked {clause_name} clause reads {field_name}");
}

/// The context of a route whose builder budget is `builder_bytes`.
fn context_with_builder(bounds: &Bounds, builder_bytes: u64) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits {
            builder_bytes,
            ..test_limits()
        },
        TEST_SETTINGS,
    )
}

// Inspect the evaluation's own report after it completed. This does not
// request another capture or add an operation to the evaluated clause.
fn assert_heap_comparison(package: &CheckedPackage, clause_name: &str, result: &ClauseEvaluation) {
    if result.completed_boolean() != Some(true) {
        return;
    }
    let (bounds, storage) = crate::test_support::context();
    let expected = filament_exact::Integer::parse_canonical(
        "340282366920938463463374607431768211457",
        &bounds,
        &storage,
    )
    .expect("the authored LargeDigits snapshot datum");
    let mut pending = vec![package
        .checked()
        .state_clause(clause_name)
        .expect("the original checked clause")
        .body()
        .root()];
    let mut reported = 0;
    while let Some(node) = pending.pop() {
        if let Some(comparison) = result.comparison(node.location()) {
            let [filament_exact::Value::Integer(actual), filament_exact::Value::Integer(zero)] =
                &comparison.operands
            else {
                panic!("the authored comparison retains both native Integer operands");
            };
            assert_eq!(actual, &expected);
            assert_eq!(zero, &filament_exact::Integer::zero());
            assert!(comparison.result);
            reported += 1;
        }
        pending.extend(node.children().into_iter().rev());
    }
    assert_eq!(reported, 1, "the actual clause reports its heap comparison");
}

/// A builder budget too small for the observed heap integer stops the clause
/// at the attribute that reads it, as a physical storage stop naming the
/// builder owner; the same clause completes under the route's own budget.
#[trace("FR-262-AC-14")]
#[test]
fn an_exhausted_builder_budget_stops_the_heap_integer_observation_physically() {
    let checked = crate::test_native_clock::checked_with_heap_integer();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots_with_required_heap();
    let observations = observations(
        "Number",
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let bounds = test_bounds();
    let mut ctx = test_context(&bounds);
    let name = QualifiedName::unqualified("Number", ctx.bounds(), ctx.builder())
        .expect("declared clause name");
    let completed = package
        .evaluate_clause(&name, &observations, &mut ctx)
        .expect("the ordinary checked clause evaluates");
    assert_eq!(completed.completed_boolean(), Some(true));
    assert_heap_comparison(&package, "Number", &completed);

    let mut starved = context_with_builder(&bounds, 0);
    let stopped = package
        .evaluate_clause(&name, &observations, &mut starved)
        .expect("a storage stop is a raw evaluator outcome");
    let FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
        class: StorageClass::Builder,
        bound: 0,
        ..
    }))) = &stopped.evaluation.outcome
    else {
        panic!(
            "the heap integer copy reserves from the builder budget: {:?}",
            stopped.evaluation.outcome
        );
    };
    assert_eq!(
        stopped.evaluation.location,
        Some(attribute_location(&package, "Number", "heap")),
        "the detecting point is the attribute that reads the heap integer"
    );
    assert!(
        stopped.evaluation.stop.is_some(),
        "a stopped evaluation carries its stop record"
    );
}

/// An absent optional owns no Integer copy, so an empty builder budget does
/// not stop its clause.
#[trace("FR-262-AC-14")]
#[test]
fn an_absent_optional_integer_reserves_no_builder_storage() {
    let checked = crate::test_native_clock::checked_optional();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots_with_optional_heap(None);
    let observations = observations(
        "OptionalAbsent",
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let bounds = test_bounds();
    let name = {
        let (name_bounds, name_storage) = crate::test_support::context();
        QualifiedName::unqualified("OptionalAbsent", &name_bounds, &name_storage)
            .expect("declared clause name")
    };
    let mut starved = context_with_builder(&bounds, 0);
    let result = package
        .evaluate_clause(&name, &observations, &mut starved)
        .expect("the optional None projection evaluates");
    assert_eq!(result.completed_boolean(), Some(true));
}

/// An inline integer literal needs no heap block, so an empty builder budget
/// does not stop its clause.
#[trace("FR-262-AC-14")]
#[test]
fn an_inline_integer_literal_reserves_no_builder_storage() {
    let checked = crate::test_native_clock::checked_with_inline_integer();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    let observations = observations(
        "Literal",
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let bounds = test_bounds();
    let name = {
        let (name_bounds, name_storage) = crate::test_support::context();
        QualifiedName::unqualified("Literal", &name_bounds, &name_storage)
            .expect("declared clause name")
    };
    let mut starved = context_with_builder(&bounds, 0);
    let result = package
        .evaluate_clause(&name, &observations, &mut starved)
        .expect("the inline literal evaluates");
    assert_eq!(result.completed_boolean(), Some(true));
}
