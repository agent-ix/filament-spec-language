// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real ordinary native allocation failures through original clause runners.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use crate::simulation::model::PackageModelInput;
use filament_checked::node::NodeKind;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Cancel, Meter, Outcome, Reservation, ReservationDenied};
use filament_semantic_value::location::ExpressionLocation;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_foundation::native_allocation::NoQuotaReservation;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentProvision, ModelSelections, ObservationLimits, Provisions,
    SelectedAnchor, SelectedObject,
};
use ix_trace_rs::trace;

use super::{CallFailure, CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};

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
        operations: package.checked().scope().operations().clone(),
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
    )
    .expect("the original complete observation admits");
    assert!(
        observations.self_population.is_some(),
        "the actual self binding has declared population authority"
    );
    observations
}

fn observed_meter(polls: &Arc<AtomicUsize>) -> Meter {
    let polls = Arc::clone(polls);
    Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED).with_cancel(Cancel::observing(
        move || {
            polls.fetch_add(1, Ordering::Relaxed);
        },
    ))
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

struct Permit {
    calls: usize,
    requests: Vec<usize>,
}

// Inspect the original VM's existing report after evaluation. This does not
// request another capture or add a native operation to the evaluated clause.
fn assert_heap_comparison(package: &CheckedPackage, clause_name: &str, result: &ClauseEvaluation) {
    if result.completed_boolean() != Some(true) {
        return;
    }
    let expected = "340282366920938463463374607431768211457"
        .parse::<filament_exact::Integer>()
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

impl Reservation for Permit {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.calls += 1;
        self.requests.push(bytes);
        NoQuotaReservation.reserve(bytes)
    }
}

fn assert_route(
    ordinary: impl Fn(&mut Meter) -> Result<ClauseEvaluation, CallFailure>,
    using: impl Fn(&mut Meter, &mut dyn Reservation) -> Result<ClauseEvaluation, CallFailure>,
    expected_point: Option<ExpressionLocation>,
    expected_calls: usize,
    require_prefix: bool,
) -> (Vec<usize>, usize) {
    let ordinary_polls = Arc::new(AtomicUsize::new(0));
    let mut ordinary_meter = observed_meter(&ordinary_polls);
    let ordinary_result =
        ordinary(&mut ordinary_meter).expect("the ordinary checked clause evaluates");
    assert_eq!(ordinary_result.completed_boolean(), Some(true));

    let using_polls = Arc::new(AtomicUsize::new(0));
    let mut using_meter = observed_meter(&using_polls);
    let mut permitted = Permit {
        calls: 0,
        requests: Vec::new(),
    };
    let permitted_result = using(&mut using_meter, &mut permitted)
        .expect("the lent ordinary policy evaluates the same clause");
    assert_eq!(permitted_result.completed_boolean(), Some(true));
    assert_eq!(
        permitted.calls, expected_calls,
        "the actual native constructors are reached"
    );
    assert_eq!(
        using_meter.admitted_charges(),
        ordinary_meter.admitted_charges()
    );
    assert_eq!(
        using_polls.load(Ordering::Relaxed),
        ordinary_polls.load(Ordering::Relaxed)
    );
    assert_eq!(
        permitted_result.evaluation.frame_depth,
        ordinary_result.evaluation.frame_depth
    );
    assert_eq!(
        permitted_result.evaluation.peak_live_occurrences,
        ordinary_result.evaluation.peak_live_occurrences
    );

    let mut failed_meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let failed = using(
        &mut failed_meter,
        &mut crate::test_native_clock::FailNativeAllocation,
    );
    let requested =
        fsv_failing_allocator::disarm().expect("the original native allocator actually failed");
    let failed = failed.expect("physical allocation returns the original raw evaluation");
    let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(cause)) = &failed.evaluation.outcome
    else {
        panic!(
            "the original native physical failure reaches the raw family exit: {:?}",
            failed.evaluation
        );
    };
    assert_eq!(
        cause.catalog_code(),
        fsl_foundation::diagnostic::ALLOCATION_FAILED
    );
    let fields = cause
        .catalog_fields()
        .expect("the original physical request metadata");
    assert_eq!(fields.get("requested"), Some(&requested.to_string()));
    assert!(!fields.contains_key("bound"));
    assert!(!fields.contains_key("setting"));
    assert_eq!(
        failed.evaluation.location, expected_point,
        "the detecting point comes from this route's actual nodes"
    );
    assert!(
        ordinary_meter
            .admitted_charges()
            .starts_with(failed_meter.admitted_charges()),
        "the failure retains its original admitted charge prefix"
    );

    if require_prefix {
        assert!(
            !failed_meter.admitted_charges().is_empty(),
            "the actual function-call charge precedes the native allocation"
        );
    }

    let retry_polls = Arc::new(AtomicUsize::new(0));
    let mut retry_meter = observed_meter(&retry_polls);
    let retry = using(&mut retry_meter, &mut NoQuotaReservation)
        .expect("a disarmed identical retry succeeds");
    assert_eq!(retry.completed_boolean(), Some(true));
    assert_eq!(
        retry_meter.admitted_charges(),
        ordinary_meter.admitted_charges()
    );
    assert_eq!(
        retry_polls.load(Ordering::Relaxed),
        ordinary_polls.load(Ordering::Relaxed)
    );
    assert_eq!(
        retry.evaluation.frame_depth,
        ordinary_result.evaluation.frame_depth
    );
    assert_eq!(
        retry.evaluation.peak_live_occurrences,
        ordinary_result.evaluation.peak_live_occurrences
    );

    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let mut ordinary_cancelled_meter =
        Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED).with_cancel(cancel.clone());
    let ordinary_cancelled = ordinary(&mut ordinary_cancelled_meter)
        .expect("the ordinary cancelled clause retains its raw outcome");
    let mut cancelled_meter =
        Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED).with_cancel(cancel);
    let mut not_reached = Permit {
        calls: 0,
        requests: Vec::new(),
    };
    let cancelled = using(&mut cancelled_meter, &mut not_reached)
        .expect("ordinary cancellation is a raw evaluator outcome");
    let (
        FamilyOutcome::Evaluated(Outcome::Incomplete(actual)),
        FamilyOutcome::Evaluated(Outcome::Incomplete(expected)),
    ) = (
        &cancelled.evaluation.outcome,
        &ordinary_cancelled.evaluation.outcome,
    )
    else {
        panic!("both original entries retain the actual cancellation outcome");
    };
    assert_eq!(
        actual, expected,
        "the full original cancellation record is unchanged"
    );
    assert_eq!(
        cancelled.evaluation.location,
        ordinary_cancelled.evaluation.location
    );
    if require_prefix {
        assert_eq!(
            not_reached.calls, 0,
            "the native allocator is not reached after an earlier cancellation"
        );
    } else {
        // PlaceReference is a non-reading constructor. Without an earlier
        // semantic charge, cancellation is first polled by the comparison;
        // the original native text constructions precede that poll.
        assert_eq!(not_reached.calls, expected_calls);
        assert_eq!(
            not_reached.requests, permitted.requests,
            "direct construction retains the original allocation order before the first poll"
        );
    }
    assert!(cancelled_meter.admitted_charges().is_empty());
    assert_eq!(
        cancelled_meter.admitted_charges(),
        ordinary_cancelled_meter.admitted_charges()
    );
    (permitted.requests, requested)
}

#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_source_clock_failure_preserves_detecting_point_and_usage() {
    let checked = crate::test_native_clock::checked();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    assert_source_clock_route(&package, &checked.packages, &snapshots, false);
}

fn assert_source_clock_route(
    package: &CheckedPackage,
    packages: &ModelPackageInput,
    snapshots: &DocumentProvision,
    require_prefix: bool,
) {
    let observations = observations(
        "Stored",
        package,
        package.checked().scope().types(),
        packages,
        snapshots,
    );
    let name = QualifiedName::unqualified("Stored").expect("declared clause name");
    let mut pending = vec![package
        .checked()
        .state_clause("Stored")
        .expect("clause")
        .body()
        .root()];
    let expected_point = loop {
        let node = pending
            .pop()
            .expect("the actual source body reaches ref(self.x)");
        if matches!(node.kind(), NodeKind::PlaceReference { .. }) {
            break Some(node.location().clone());
        }
        let mut children = node.children();
        children.reverse();
        pending.extend(children);
    };
    assert!(
        expected_point.is_some(),
        "the checked source supplies its original detecting point"
    );
    assert_route(
        |meter| package.evaluate_clause(&name, &observations, meter),
        |meter, allocation| {
            super::evaluate_source_clause_with_observation_using_allocation(
                package,
                &name,
                &observations,
                None,
                meter,
                None,
                allocation,
            )
        },
        expected_point,
        2,
        require_prefix,
    );
}

#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_strict_package_clock_failure_preserves_admitted_point_and_usage() {
    let checked = crate::test_native_clock::checked();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    assert_strict_clock_route(&package, &checked.packages, &snapshots, false);
}

fn assert_strict_clock_route(
    package: &CheckedPackage,
    packages: &ModelPackageInput,
    snapshots: &DocumentProvision,
    require_prefix: bool,
) {
    let read = fsl_package::read_evaluation_package(
        package,
        fsl_semantics::library::LibraryName::new(package.checked().package_name())
            .expect("actual library name"),
        packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| {
        let omissions = fsl_package::emit(package, &fsl_package::EmitRequest::new(EmitLimits::fixture()))
            .map(|emission| format!("{:?}", emission.omitted()));
        panic!("strict admission of this source's real emission: {refusal:?}; omissions: {omissions:?}");
    });
    let identities = fsl_package::identity_rows(
        &read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual emitted identity rows");
    let equality = fsl_package::equality_witness(
        &read.emission(),
        read.admitted(),
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("actual emitted equality witness");
    let bare = BarePackage::new(read.admitted())
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the strict package's actual native supply")
        .with_call_model(packages, ModelNormalizationLimits::default());
    let prepared =
        PackageModelInput::of_timed_trace(&bare, packages, ModelNormalizationLimits::default())
            .expect("the original package model prepares its checked data attributes");
    let input = prepared.input();
    let declaration = prepared
        .state_clauses()
        .iter()
        .find(|declaration| declaration.name == "Stored")
        .expect("the admitted Stored declaration");
    assert!(declaration.invariant);
    assert!(declaration.operation.is_none());
    assert!(
        input
            .types
            .attributes(declaration.context.clone())
            .is_some(),
        "the actual native Bare context {:?} has checked attributes in {:?}; selected {:?}",
        declaration.context,
        input.types.object_types().collect::<Vec<_>>(),
        bare.model_selections(),
    );
    let name = QualifiedName::unqualified("Stored").expect("declared clause name");
    let clause = bare
        .project_state_clause(&declaration.identity, "Stored")
        .expect("actual admitted clause projection");
    let projection = clause.projection();
    let mut pending = vec![projection.root()];
    let mut expected_point = None;
    while let Some(index) = pending.pop() {
        assert!(
            !matches!(
                projection.kind(index),
                Some(NodeKind::NamedPopulation { .. })
            ),
            "this actual clause reads only its admitted self object"
        );
        if expected_point.is_none()
            && matches!(
                projection.kind(index),
                Some(NodeKind::PlaceReference { .. })
            )
        {
            expected_point = projection.location(index).cloned();
        }
        let mut children = projection
            .children(index)
            .expect("actual reader operands")
            .to_vec();
        children.reverse();
        pending.extend(children);
    }
    let expected_point = Some(expected_point.expect("the actual reader body reaches ref(self.x)"));
    let selected_model = bare
        .selection_of_object(&declaration.context)
        .expect("the actual declared context has one package owner")
        .expect("the original context belongs to a selected model");
    let selected_model = input
        .model_selections
        .iter()
        .find(|selection| selection.identity == selected_model)
        .expect("the authenticated model owner is an original retained selection");
    let clock_declarations = bare
        .clock_declaration_table()
        .expect("the strict package authenticates its actual Clock declarations");
    let facts = ClauseFacts {
        identity: declaration.identity.clone(),
        kind: StateClauseKind::Invariant,
        context: declaration.context.clone(),
        operation: None,
        operations: input.operations.clone(),
        named_populations: Vec::new(),
    };
    let observations = observations_from(
        "Stored",
        ModelSelections::new(std::slice::from_ref(selected_model), &[])
            .with_clock_declaration_table(&clock_declarations),
        input.types,
        &facts,
        packages,
        snapshots,
    );
    assert_route(
        |meter| bare.evaluate_clause(&name, &observations, meter),
        |meter, allocation| {
            super::bare::evaluate_state_clause_observed_using_allocation(
                &bare,
                &name,
                &observations,
                input.types,
                meter,
                None,
                allocation,
            )
        },
        expected_point,
        2,
        require_prefix,
    );
}

/// Zero native allocations require a real semantic poll before either Clock constructor.
#[trace("FR-1040-AC-13", "FR-262-AC-14")]
#[test]
fn ordinary_precharged_clock_failure_preserves_source_and_strict_cancellation_order() {
    let checked = crate::test_native_clock::checked_precharged();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    assert_source_clock_route(&package, &checked.packages, &snapshots, true);
    assert_strict_clock_route(&package, &checked.packages, &snapshots, true);
}

#[trace("FR-262-AC-14")]
#[test]
fn ordinary_inline_integer_literal_preserves_data_and_usage_without_reservation() {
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
    let function = package
        .checked()
        .functions()
        .function_by_identity(
            &package
                .checker_record()
                .function_identity("inline_integer")
                .expect("the original called function identity"),
        )
        .expect("the checked function");
    let mut literal = function.body();
    while let NodeKind::Coerce(operand, _) = literal.kind() {
        literal = literal.at(*operand);
    }
    assert!(matches!(literal.kind(), NodeKind::Literal(_)));
    let name = QualifiedName::unqualified("Literal").expect("declared clause name");
    let ordinary_polls = Arc::new(AtomicUsize::new(0));
    let mut ordinary_meter = observed_meter(&ordinary_polls);
    let ordinary = package
        .evaluate_clause(&name, &observations, &mut ordinary_meter)
        .expect("the original inline literal evaluates");
    assert_eq!(ordinary.completed_boolean(), Some(true));
    let polls = Arc::new(AtomicUsize::new(0));
    let mut meter = observed_meter(&polls);
    let mut allocation = Permit {
        calls: 0,
        requests: Vec::new(),
    };
    let actual = super::evaluate_source_clause_with_observation_using_allocation(
        &package,
        &name,
        &observations,
        None,
        &mut meter,
        None,
        &mut allocation,
    )
    .expect("the same inline literal evaluates with the ordinary owner loan");
    assert_eq!(actual.completed_boolean(), Some(true));
    assert_eq!(
        allocation.calls, 0,
        "the actual inline literal needs no heap block"
    );
    assert_eq!(meter.admitted_charges(), ordinary_meter.admitted_charges());
    assert_eq!(
        polls.load(Ordering::Relaxed),
        ordinary_polls.load(Ordering::Relaxed)
    );
    assert_eq!(
        actual.evaluation.frame_depth,
        ordinary.evaluation.frame_depth
    );
    assert_eq!(
        actual.evaluation.peak_live_occurrences,
        ordinary.evaluation.peak_live_occurrences,
    );
}

#[trace("FR-262-AC-14")]
#[test]
fn ordinary_integer_observation_failure_preserves_original_charge_prefix_and_point() {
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
    let name = QualifiedName::unqualified("Number").expect("declared clause name");
    let expected_point = Some(attribute_location(&package, "Number", "heap"));
    assert_route(
        |meter| {
            package
                .evaluate_clause(&name, &observations, meter)
                .inspect(|result| {
                    assert_heap_comparison(&package, "Number", result);
                })
        },
        |meter, allocation| {
            super::evaluate_source_clause_with_observation_using_allocation(
                &package,
                &name,
                &observations,
                None,
                meter,
                None,
                allocation,
            )
            .inspect(|result| assert_heap_comparison(&package, "Number", result))
        },
        expected_point,
        1,
        true,
    );
}

#[trace("FR-262-AC-14")]
#[test]
fn ordinary_optional_integer_observation_failure_preserves_charge_prefix_and_point() {
    let checked = crate::test_native_clock::checked_optional();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots_with_optional_integer();
    let observations = observations(
        "OptionalNumber",
        &package,
        package.checked().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let name = QualifiedName::unqualified("OptionalNumber").expect("declared clause name");
    let expected_point = Some(attribute_location(
        &package,
        "OptionalNumber",
        "optionalHeap",
    ));
    let (requests, requested) = assert_route(
        |meter| {
            package
                .evaluate_clause(&name, &observations, meter)
                .inspect(|result| {
                    assert_heap_comparison(&package, "OptionalNumber", result);
                })
        },
        |meter, allocation| {
            super::evaluate_source_clause_with_observation_using_allocation(
                &package,
                &name,
                &observations,
                None,
                meter,
                None,
                allocation,
            )
            .inspect(|result| assert_heap_comparison(&package, "OptionalNumber", result))
        },
        expected_point,
        3,
        true,
    );
    assert_eq!(requests, vec![requested; 3]);
    // The three requests are the present-check projection, the value-call
    // projection, and the `value(...)` payload extraction, each at the same
    // original observed LargeDigits value.
}

#[trace("FR-262-AC-14")]
#[test]
fn ordinary_optional_none_observation_does_not_request_integer_copy() {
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
    let name = QualifiedName::unqualified("OptionalAbsent").expect("declared clause name");
    let mut ordinary_meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let ordinary = package
        .evaluate_clause(&name, &observations, &mut ordinary_meter)
        .expect("ordinary optional None clause evaluates");
    assert_eq!(ordinary.completed_boolean(), Some(true));

    let mut meter = Meter::new(fsl_semantics::check::SCALAR_LIMITS_UNLIMITED);
    let mut allocation = Permit {
        calls: 0,
        requests: Vec::new(),
    };
    let result = super::evaluate_source_clause_with_observation_using_allocation(
        &package,
        &name,
        &observations,
        None,
        &mut meter,
        None,
        &mut allocation,
    )
    .expect("the optional None projection evaluates");
    assert_eq!(result.completed_boolean(), Some(true));
    assert_eq!(allocation.calls, 0, "None owns no Integer copy");
    assert_eq!(meter.admitted_charges(), ordinary_meter.admitted_charges());
}
