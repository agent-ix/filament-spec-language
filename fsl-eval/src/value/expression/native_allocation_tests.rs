// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real ordinary native allocation failures through original clause runners.

use std::collections::BTreeMap;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

use filament_checked::node::NodeKind;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Cancel, Meter, Outcome, Reservation, ReservationDenied};
use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::native_allocation::NoQuotaReservation;
use fsl_package::{BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::PackageInput;
use fsl_semantics::model::observation::{
    admit_observations, AdmittedObservations, AnchorKind, ClauseFacts, ClauseSelection,
    ClauseSelectionInput, DocumentProvision, ObservationLimits, Provisions, SelectedAnchor,
    SelectedObject,
};
use ix_trace_rs::trace;

use super::{CallFailure, CheckedPackageEvaluation, ClauseEvaluation, QualifiedName};

fn observations(
    clause_name: &str,
    package: &CheckedPackage,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    packages: &PackageInput,
    snapshots: &DocumentProvision,
) -> AdmittedObservations {
    let declaration = package
        .graph()
        .state_clause(clause_name)
        .expect("checked clause");
    let facts = ClauseFacts {
        identity: declaration.identity(),
        kind: declaration.kind(),
        context: declaration.context(),
        operation: None,
        operations: package.graph().scope().operations().clone(),
        named_populations: declaration.named_reads(),
    };
    let observations = admit_observations(
        package.graph().model_inputs(),
        types,
        &facts,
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
                    population: crate::test_native_clock::node(
                        crate::test_native_clock::CLOCKS,
                        "calls",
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

struct Permit {
    calls: usize,
}

impl Reservation for Permit {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.calls += 1;
        NoQuotaReservation.reserve(bytes)
    }
}

fn assert_route(
    ordinary: impl Fn(&mut Meter) -> Result<ClauseEvaluation, CallFailure>,
    using: impl Fn(&mut Meter, &mut dyn Reservation) -> Result<ClauseEvaluation, CallFailure>,
    expected_point: Option<ExpressionLocation>,
    expected_calls: usize,
    require_prefix: bool,
) {
    let ordinary_polls = Arc::new(AtomicUsize::new(0));
    let mut ordinary_meter = observed_meter(&ordinary_polls);
    let ordinary_result =
        ordinary(&mut ordinary_meter).expect("the ordinary checked clause evaluates");
    assert_eq!(ordinary_result.completed_boolean(), Some(true));

    let using_polls = Arc::new(AtomicUsize::new(0));
    let mut using_meter = observed_meter(&using_polls);
    let mut permitted = Permit { calls: 0 };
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
    let mut not_reached = Permit { calls: 0 };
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
    assert_eq!(
        not_reached.calls, 0,
        "the native allocator is not reached after an earlier cancellation"
    );
    assert!(cancelled_meter.admitted_charges().is_empty());
    assert_eq!(
        cancelled_meter.admitted_charges(),
        ordinary_cancelled_meter.admitted_charges()
    );
}

#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_source_clock_failure_preserves_detecting_point_and_usage() {
    let checked = crate::test_native_clock::checked();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    let observations = observations(
        "Stored",
        &package,
        package.graph().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let name = QualifiedName::unqualified("Stored").expect("declared clause name");
    let mut pending = vec![package
        .graph()
        .state_clause("Stored")
        .expect("clause")
        .body()
        .evaluator_node()];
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
                &package,
                &name,
                &observations,
                meter,
                None,
                allocation,
            )
        },
        expected_point,
        2,
        false,
    );
}

#[trace("FR-1040-AC-13")]
#[test]
fn ordinary_strict_package_clock_failure_preserves_admitted_point_and_usage() {
    let checked = crate::test_native_clock::checked();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    let read = fsl_package::read_evaluation_package(
        &package,
        fsl_semantics::library::LibraryName::new(package.graph().package_name())
            .expect("actual library name"),
        &checked.packages,
        V2ReadLimits::fixture(),
        EmitLimits::fixture(),
    )
    .expect("strict admission of this source's real emission");
    let identities = read
        .emission()
        .identity_rows(
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("actual emitted identity rows");
    let equality = read
        .emission()
        .equality_witness(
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
        .with_call_model(&checked.packages, ModelNormalizationLimits::default());
    let world = bare
        .world()
        .expect("this actual Bare model's ordinary world");
    let observations = observations(
        "Stored",
        &package,
        world.types(),
        &checked.packages,
        &snapshots,
    );
    let name = QualifiedName::unqualified("Stored").expect("declared clause name");
    let clause = bare
        .project_state_clause(&observations.clause, "Stored")
        .expect("actual admitted clause projection");
    let projection = clause.projection();
    let mut pending = vec![projection.root()];
    let expected_point = loop {
        let index = pending
            .pop()
            .expect("the actual reader body reaches ref(self.x)");
        if matches!(
            projection.kind(index),
            Some(NodeKind::PlaceReference { .. })
        ) {
            break projection.location(index).cloned();
        }
        let mut children = projection
            .children(index)
            .expect("actual reader operands")
            .to_vec();
        children.reverse();
        pending.extend(children);
    };
    assert_route(
        |meter| bare.evaluate_clause(&name, &observations, meter),
        |meter, allocation| {
            super::bare::evaluate_state_clause_observed_using_allocation(
                &bare,
                &name,
                &observations,
                world.types(),
                meter,
                None,
                allocation,
            )
        },
        expected_point,
        2,
        false,
    );
}

#[trace("FR-262-AC-14")]
#[test]
fn ordinary_integer_call_failure_preserves_original_charge_prefix_and_point() {
    let checked = crate::test_native_clock::checked();
    let package = CheckedPackage::link(checked.graph);
    let snapshots = crate::test_native_clock::snapshots();
    let observations = observations(
        "Number",
        &package,
        package.graph().scope().types(),
        &checked.packages,
        &snapshots,
    );
    let name = QualifiedName::unqualified("Number").expect("declared clause name");
    let function = package
        .graph()
        .function_by_identity(
            package
                .graph()
                .function_identity("huge")
                .expect("the actual called function"),
        )
        .expect("the checked called function");
    let mut node = function.body.evaluator_node();
    while let NodeKind::Coerce(operand, _) = node.kind() {
        node = node.at(*operand);
    }
    assert!(
        matches!(node.kind(), NodeKind::Literal(_)),
        "the actual checked heap Integer literal"
    );
    let expected_point = Some(node.location().clone());
    assert!(
        expected_point.is_some(),
        "the source body carries its genuine native point"
    );
    assert_route(
        |meter| package.evaluate_clause(&name, &observations, meter),
        |meter, allocation| {
            super::evaluate_source_clause_with_observation_using_allocation(
                &package,
                &name,
                &observations,
                meter,
                None,
                allocation,
            )
        },
        expected_point,
        1,
        true,
    );
}
