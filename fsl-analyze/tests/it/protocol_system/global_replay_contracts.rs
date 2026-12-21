// SPDX-License-Identifier: AGPL-3.0-or-later
//! The diagnostic wrapper retains the original global selection and denials.

use super::*;
use crate::route::TestRoot;
use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::CatalogCoded;
use fsl_analyze::analyze::{ClaimItem, ItemForm, TemporalItem};
use fsl_analyze::protocol_analysis::conformance::{
    replay_counterexample, ConformanceCounterexample, ConformanceReplay, ConformanceReplaySelection,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_certificate_check::model_check::replay::global_conformance::{
    check_global_conformance_pending, GlobalConformanceScan,
};

fn selection_of(case: &Case, protocol: &str) -> ClaimItem {
    let (_, claim) = protocol_anchor(&case.checked, protocol);
    let fixture = FixtureContext::new();
    let mut selected = ClaimItem::new(
        &case.checked,
        fsl_foundation::RequestIndex::new(0),
        claim,
        Capability::GlobalConformance,
        fsl_route::request::ExtentClassification::Bounded,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the original checked protocol admits the global claim");
    selected.form = Some(ItemForm::Temporal(TemporalItem::default()));
    selected
}

fn selection(case: &Case) -> ClaimItem {
    selection_of(case, "P")
}

fn request<'p, 'r>(
    subject: &'r fsl_replay::ProtocolCheckSubject<'p>,
    selected: &'r ClaimItem,
    limits: &'r ModelCheckLimits,
) -> GlobalConformanceRequest<'p, 'r> {
    let Some(ItemForm::Temporal(form)) = &selected.form else {
        panic!("the admitted global request retains its selected run");
    };
    GlobalConformanceRequest {
        subject,
        claim: &selected.claim,
        kind: selected.kind,
        item_kind: form.item_kind,
        limits,
        replay_limits: ReplayLimits::default(),
        max_store_buffer: form.max_store_buffer,
        max_messages: form.max_messages,
        max_live_instances: form.max_live_instances,
    }
}

fn witness(
    request: &GlobalConformanceRequest<'_, '_>,
    output: &mut OutputAdmission,
    cancel: &Cancel,
) -> Box<TemporalCounterexample<ProtocolTransition>> {
    let root = TestRoot::with_cancel(cancel);
    let GlobalConformanceScan::Pending(witness) =
        check_global_conformance_pending(request, output, &mut root.exec())
            .expect("the native global scan completes")
    else {
        panic!("the genuine send leaves an exactly-once delivery pending at Finish");
    };
    witness
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43")]
fn diagnostic_global_replay_binds_the_admitted_kind_owner_claim_and_instance_on_both_routes() {
    let mut case = Case::new(&pending_case().body, &[0]);
    case.initial = vec![case.documents.start("two-cells", &[("c", 0), ("d", 0)])];
    let selected = selection(&case);
    let foreign = Case::new(
        &case
            .body
            .replace("protocol P using", "protocol Other using"),
        &[0, 0],
    );
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || {
            let mut native = case.subject("P");
            native.model.simulation.universes = crate::fill::universe(&["c", "d"]);
            native
        },
        "P",
        |source, package, _| {
            for route in [source, package] {
                let cancel = Cancel::new();
                let limits = ModelCheckLimits::default();
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the original subordinate checker subject");
                let mut request = request(&certificate.subject, &selected, &limits);
                let mut output = owner();
                let payload = witness(&request, &mut output, &Cancel::new());
                assert_eq!(payload.over_binding.as_ref(), Some(&route.over));
                let evidence =
                    ConformanceCounterexample::Protocol(Box::new(payload.fixture_copy()));
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &evidence,
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    ),
                    Ok(ConformanceReplay::Reproduced)
                ));

                let ModelCheckOutcome::Holds {
                    certificate: proof,
                    stats,
                } = native_outcome(route, &cancel)
                else {
                    panic!("ordinary deadlock genuinely holds at pending Finish");
                };
                for (kind, item_kind) in [
                    (Capability::TemporalSatisfaction, ItemKind::Formula),
                    (Capability::GlobalConformance, ItemKind::DeadlockFreedom),
                ] {
                    request.kind = kind;
                    request.item_kind = item_kind;
                    assert!(replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &evidence,
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    )
                    .is_err());
                    for holding in holding_candidates(proof.clone(), stats) {
                        assert!(fsl_replay::settle_global_conformance(
                            holding,
                            &request,
                            &mut output,
                            &mut TestRoot::new().exec()
                        )
                        .is_err());
                    }
                }
                request.kind = selected.kind;
                request.item_kind = ItemKind::Formula;
                let (_, other_claim) = protocol_anchor(&foreign.checked, "Other");
                request.claim = &other_claim;
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &evidence,
                    &mut TestRoot::with_cancel(&cancel).exec(),
                )
                .is_err());
                request.claim = &selected.claim;

                let foreign_certificate = fsl_analyze::model_check::protocol_certificate_request(
                    foreign.subject("Other"),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("a real foreign checked owner");
                request.subject = &foreign_certificate.subject;
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &evidence,
                    &mut TestRoot::with_cancel(&cancel).exec(),
                )
                .is_err());
                let mut other_native = crate::package_protocol_forms::copied_subject(route);
                other_native.over.key = route
                    .model
                    .simulation
                    .universes
                    .iter()
                    .find(|universe| universe.population == route.over.population)
                    .and_then(|universe| universe.keys.iter().find(|key| *key != &route.over.key))
                    .expect("the other instance is genuinely in the original admitted universe")
                    .clone();
                let other_instance = fsl_analyze::model_check::protocol_certificate_request(
                    other_native,
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the other instance is admitted");
                request.subject = &other_instance.subject;
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &evidence,
                    &mut TestRoot::with_cancel(&cancel).exec(),
                )
                .is_err());
                request.subject = &certificate.subject;

                let recording = ConformanceCounterexample::Recording {
                    recording: Vec::new(),
                    trace_position: None,
                    deciding_node: selected.claim.node().clone(),
                };
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &recording,
                    &mut TestRoot::with_cancel(&cancel).exec(),
                )
                .is_err());
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Recording {
                        subject: route,
                        limits: ReplayLimits::default(),
                        exec: &mut TestRoot::with_cancel(&cancel).exec(),
                        selected_execution_instance: None,
                        selected_workflow_bindings: None,
                    },
                    &evidence,
                    &mut TestRoot::with_cancel(&cancel).exec(),
                )
                .is_err());

                let mut blocked = payload;
                blocked.blocked = fill_blocked();
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(blocked),
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    ),
                    Ok(ConformanceReplay::ReplayParity { .. })
                ));
            }
        },
    );
}

#[test]
#[trace("FR-991-AC-3", "FR-991-AC-5")]
fn diagnostic_global_replay_keeps_send_shape_and_untimed_delay_positions_on_both_routes() {
    let case = pending_case();
    let selected = selection(&case);
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let cancel = Cancel::new();
                let limits = ModelCheckLimits::default();
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("original checked subject");
                let request = request(&certificate.subject, &selected, &limits);
                let mut output = owner();
                let original = witness(&request, &mut output, &Cancel::new());
                let send = original
                    .prefix
                    .iter()
                    .position(|step| step.transition.kind() == StepKind::Send)
                    .expect("a genuine send");
                let mut shape = Box::new(original.fixture_copy());
                shape.prefix[send].transition =
                    shape.prefix[send].transition.clone().carrying(None);
                let mut delay = Box::new(original.fixture_copy());
                delay.prefix[send].delay = Some(fixture_rational(0, 1));
                let mut final_delay = original;
                final_delay.final_delay = Some(fixture_rational(0, 1));
                for (payload, position) in [
                    (shape, Some(send)),
                    (delay, Some(send)),
                    (final_delay, None),
                ] {
                    let refusal = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(payload),
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    )
                    .expect_err("the exact malformed field is refused");
                    assert_eq!(refusal.code().code(), "invalid_runtime_input");
                    assert_eq!(refusal.cause(), "invalid-value");
                    assert_eq!(refusal.position(), position);
                }
            }
        },
    );
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43", "FR-255-AC-49")]
fn diagnostic_global_replay_preserves_original_cancellation_and_byte_ceiling_on_both_routes() {
    let case = pending_case();
    let selected = selection(&case);
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let limits = ModelCheckLimits::default();
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("original checked subject");
                let mut request = request(&certificate.subject, &selected, &limits);
                let mut output = owner();
                let payload = ConformanceCounterexample::Protocol(witness(
                    &request,
                    &mut output,
                    &Cancel::new(),
                ));
                request.replay_limits.input_bytes = 0;
                let refusal = replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &payload,
                    &mut TestRoot::new().exec(),
                )
                .expect_err("the original zero byte ceiling refuses");
                assert_eq!(refusal.code().code(), "stage_limit_exceeded");
                let fields = refusal
                    .catalog_fields()
                    .expect("the original bound fields remain available");
                assert_eq!(fields["bound"], "0");
                assert!(fields["actual"].parse::<u128>().unwrap() > 0);
                assert_eq!(fields["setting"], "replay.input_bytes");
                request.replay_limits = ReplayLimits::default();
                let ConformanceCounterexample::Protocol(ref payload) = payload else {
                    panic!("a protocol counterexample was constructed");
                };
                for cause in [
                    filament_exact::CancelCause::Requested,
                    filament_exact::CancelCause::Deadline,
                ] {
                    let fixture = if cause == filament_exact::CancelCause::Deadline {
                        FixtureContext::new().with_deadline()
                    } else {
                        let cancel = Cancel::new();
                        cancel.cancel(cause);
                        FixtureContext::new().with_cancel(cancel)
                    };
                    let refusal = fsl_replay::replay_global_conformance(
                        &request,
                        payload,
                        &mut fsl_replay_spine::route::route_ctx(
                            fixture.bounds(),
                            crate::route::storage(),
                        ),
                    )
                    .expect_err("the original handle remains interrupted");
                    let ReplayRefusal::Stopped(record) = refusal else {
                        panic!("expected a bounded interruption, got {refusal:?}");
                    };
                    assert_eq!(
                        record.cause,
                        match cause {
                            filament_exact::CancelCause::Requested => {
                                fsl_foundation::stop_record::StopCause::Cancelled
                            }
                            filament_exact::CancelCause::Deadline => {
                                fsl_foundation::stop_record::StopCause::Deadline
                            }
                        }
                    );
                }
            }
        },
    );
}

/// Seed the original join from the actual checked-package read on the caller's
/// route. A zero visit limit refuses a real reader visit and latches its locus.
fn seeded_native_join(
    case: &Case,
    route: &ProtocolSubject<'_>,
    clocks: &[TemporalClockSelection],
    exec: &fsl_eval::context::EvalContext<'_>,
    exhausted: bool,
) -> std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>> {
    use filament_contract_model::{
        read_checked_package_with_budget, CheckedPackageBudgetedDispatchResult,
        CheckedPackageReadLimits, NativeJoinBudget,
    };
    let emission = fsl_package::emit(
        &case.checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(clocks),
            ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
        },
    )
    .expect("the original checked package emits");
    let mut evidence = emission.evidence().clone();
    for (identity, document) in route.model.simulation.packages.iter() {
        evidence
            .insert_domain_package_document(
                identity.clone(),
                document.to_json_bytes().into_boxed_slice(),
            )
            .expect("the original model evidence");
    }
    let visits = if exhausted { 0 } else { 1_000_000_000 };
    let mut budget = NativeJoinBudget::new(visits, exec.builder().bound())
        .with_execution(exec.bounds(), exec.builder());
    let read = read_checked_package_with_budget(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
        &mut budget,
    );
    if exhausted {
        assert!(!matches!(
            read,
            CheckedPackageBudgetedDispatchResult::AdmittedV2(_)
        ));
        assert!(
            budget.visit_denial().is_some(),
            "the actual reader visit is refused"
        );
    } else {
        assert!(matches!(
            read,
            CheckedPackageBudgetedDispatchResult::AdmittedV2(_)
        ));
        assert!(budget.visit_denial().is_none());
    }
    std::sync::Arc::new(std::sync::Mutex::new(budget))
}

fn certificate_with_native_join<'a>(
    route: &ProtocolSubject<'a>,
    budget: &std::sync::Arc<std::sync::Mutex<filament_contract_model::NativeJoinBudget>>,
    limits: &ModelCheckLimits,
) -> fsl_replay::ProtocolCertificateRequest<'a> {
    let mut native = crate::package_protocol_forms::copied_subject(route);
    native.model.simulation.input = native
        .model
        .simulation
        .input
        .clone()
        .with_reference_budget(std::sync::Arc::clone(budget), limits.identity);
    let checked = fsl_analyze::model_check::protocol_certificate_request(
        native,
        &TestRoot::new().exec(),
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the original native selection retains its join owner");
    assert!(std::sync::Arc::ptr_eq(
        &checked.subject.model.reference_budget.as_ref().unwrap().0,
        budget,
    ));
    checked
}

fn original_visit_denial(
    budget: &filament_contract_model::NativeJoinBudget,
) -> (
    filament_contract_model::NativeJoinVisitDenial,
    Option<filament_contract_model::NativeJoinLocus>,
) {
    (
        budget
            .visit_denial()
            .expect("the original reader refused a visit"),
        budget.denial_locus(),
    )
}

fn assert_original_visit_denial(
    refusal: &ReplayRefusal,
    expected: (
        filament_contract_model::NativeJoinVisitDenial,
        Option<filament_contract_model::NativeJoinLocus>,
    ),
) {
    let ReplayRefusal::NativeProtocolKey(original) = refusal else {
        panic!("the visit denial remains a native refusal: {refusal:?}");
    };
    let fsl_replay::NativeProtocolPrefixRefusal::Visits { denied, locus } = original.as_ref()
    else {
        panic!("the original reader visit denial is retained: {original:?}");
    };
    assert_eq!((*denied, *locus), expected);
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43")]
fn diagnostic_global_replay_retains_the_first_native_visit_denial_on_both_routes() {
    use std::error::Error as _;
    let case = pending_case();
    let selected = selection(&case);
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, clocks| {
            for route in [source, package] {
                let limits = ModelCheckLimits::default();
                let original = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the original checked protocol");
                let original_request = request(&original.subject, &selected, &limits);
                let mut output = owner();
                let payload = witness(&original_request, &mut output, &Cancel::new());
                for exhausted in [false, true] {
                    let cancel = Cancel::new();
                    let root = TestRoot::with_cancel(&cancel);
                    let mut exec = root.exec();
                    let budget = seeded_native_join(&case, route, clocks, &exec, exhausted);
                    let checked = certificate_with_native_join(route, &budget, &limits);
                    let request = request(&checked.subject, &selected, &limits);
                    if exhausted {
                        let before = budget.lock().unwrap().visits();
                        let first = original_visit_denial(&budget.lock().unwrap());
                        let refusal =
                            fsl_replay::replay_global_conformance(&request, &payload, &mut exec)
                                .expect_err(
                                    "native replay cannot replace the exhausted join owner",
                                );
                        assert_original_visit_denial(&refusal, first);
                        let diagnostic = replay_counterexample(
                            ConformanceReplaySelection::Protocol(&request),
                            &ConformanceCounterexample::Protocol(Box::new(payload.fixture_copy())),
                            &mut exec,
                        )
                        .expect_err("the wrapper preserves the same visit denial");
                        assert_eq!(diagnostic.catalog_code().code(), "stage_limit_exceeded");
                        let fields = diagnostic
                            .catalog_fields()
                            .expect("the visit refusal has fields");
                        assert_eq!(fields["actual"], first.0.visits.to_string());
                        if let Some(locus) = first.1 {
                            assert_eq!(fields["native_form"], locus.form);
                        }
                        let original = diagnostic
                            .source()
                            .and_then(|error| error.downcast_ref::<ReplayRefusal>())
                            .expect("the diagnostic retains its native cause");
                        assert_original_visit_denial(original, first);
                        let Err(scan) =
                            check_global_conformance_pending(&request, &mut output, &mut exec)
                        else {
                            panic!("independent scan also preserves the original denial");
                        };
                        assert_original_visit_denial(&scan, first);
                        cancel.cancel(filament_exact::CancelCause::Requested);
                        let repeated =
                            fsl_replay::replay_global_conformance(&request, &payload, &mut exec)
                                .expect_err(
                                    "the original visit denial precedes later cancellation",
                                );
                        let retained = budget.lock().unwrap();
                        assert_original_visit_denial(&repeated, first);
                        assert_eq!(original_visit_denial(&retained), first);
                        assert_eq!(retained.visits(), before);
                    } else {
                        for _ in 0..2 {
                            let replay = fsl_replay::replay_global_conformance(
                                &request, &payload, &mut exec,
                            )
                            .expect("the original owner reproduces the pending delivery");
                            assert!(matches!(
                                replay.settlement(),
                                ModelTraceObservation::Reproduced { .. }
                            ));
                        }
                        assert!(matches!(
                            check_global_conformance_pending(&request, &mut output, &mut exec),
                            Ok(GlobalConformanceScan::Pending(_))
                        ));
                    }
                }
            }
        },
    );
}

/// Storage may stop subject reconstruction, expansion, or the native key.
/// Every route carries the actual builder limit through one of those typed
/// boundaries.
fn assert_global_storage_stop(refusal: &ReplayRefusal) {
    use filament_exact::{PhysicalStop, Stop, StorageClass};
    use fsl_replay::NativeProtocolPrefixRefusal;
    use fsl_semantics::model::observation::AdmissionFailure;
    let stop = match refusal {
        ReplayRefusal::ValueMaterialization(stop)
        | ReplayRefusal::Admission(AdmissionFailure::Stopped(stop)) => Some(stop),
        ReplayRefusal::NativeExpansion(expansion) => expansion.kernel.as_deref(),
        ReplayRefusal::ModelTrace(trace) => match trace.as_ref() {
            ModelTraceRefusal::Protocol(ProtocolRefusal::InitialStop(expansion)) => {
                expansion.kernel.as_deref()
            }
            _ => None,
        },
        ReplayRefusal::NativeProtocolKey(original) => match original.as_ref() {
            NativeProtocolPrefixRefusal::Stopped { stop, .. }
            | NativeProtocolPrefixRefusal::Key(
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
            ) => Some(stop),
            _ => None,
        },
        _ => None,
    };
    assert!(
        matches!(
            stop,
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                bound: 0,
                ..
            }))
        ),
        "the route's zero builder storage bound is retained: {refusal:?}"
    );
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43", "FR-120-AC-42")]
fn global_replay_preserves_tso_and_ra_visit_and_storage_bounds_on_both_routes() {
    use filament_contract_model::NativeJoinBudget;
    use std::sync::{Arc, Mutex};
    for memory in ["tso", "ra"] {
        let body = fill_unit("self.v = 0", "")
            .replace(
                "parallel Both {",
                &format!("parallel Both memory {memory} {{"),
            )
            .replace("::inc contracts", "::inc ordering seq_cst contracts")
            .replace("::setTwo contracts", "::setTwo ordering seq_cst contracts");
        let case = Case::new(&body, &[0]);
        let selected = selection_of(&case, "Fill");
        crate::package_protocol_forms::with_routes(
            &case.checked,
            || case.subject("Fill"),
            "Fill",
            |source, package, clocks| {
                for route in [source, package] {
                    let cancel = Cancel::new();
                    let ModelCheckOutcome::Violated { counterexample, .. } =
                        native_outcome(route, &cancel)
                    else {
                        panic!("the original {memory} owner reaches the genuine Fill deadlock");
                    };
                    assert!(matches!(
                        counterexample.kind,
                        fsl_replay::CounterexampleKind::Deadlock
                    ));
                    assert!(!counterexample.prefix.is_empty());
                    let mut limits = ModelCheckLimits::default();
                    limits.identity.input_bytes = 1_000_003;
                    let fixture = FixtureContext::new();
                    for resource in ["genuine", "visits", "storage"] {
                        let mut storage = crate::route::storage();
                        if resource == "storage" {
                            storage.builder_bytes = 0;
                        }
                        let mut exec =
                            fsl_replay_spine::route::route_ctx(fixture.bounds(), storage);
                        let budget = if resource == "storage" {
                            Arc::new(Mutex::new(
                                NativeJoinBudget::new(1_000_000_000, 0)
                                    .with_execution(exec.bounds(), exec.builder()),
                            ))
                        } else {
                            seeded_native_join(&case, route, clocks, &exec, resource == "visits")
                        };
                        let checked = certificate_with_native_join(route, &budget, &limits);
                        let request = request(&checked.subject, &selected, &limits);
                        let first = (resource == "visits")
                            .then(|| original_visit_denial(&budget.lock().unwrap()));
                        let result = fsl_replay::replay_global_conformance(
                            &request,
                            &counterexample,
                            &mut exec,
                        );
                        match resource {
                            "genuine" => {
                                let replay = result.expect("the original memory owner reproduces");
                                assert!(
                                    matches!(
                                        replay.settlement(),
                                        ModelTraceObservation::Reproduced { .. }
                                    ),
                                    "{memory}: {replay:?}"
                                );
                                let repeated = fsl_replay::replay_global_conformance(
                                    &request,
                                    &counterexample,
                                    &mut exec,
                                )
                                .expect("the same owner reproduces on repeated replay");
                                assert!(matches!(
                                    repeated.settlement(),
                                    ModelTraceObservation::Reproduced { .. }
                                ));
                            }
                            "visits" => {
                                let error = result
                                    .expect_err("the original reader visit denial stops replay");
                                let first = first.expect("the reader refused a visit");
                                assert_original_visit_denial(&error, first);
                                assert_eq!(original_visit_denial(&budget.lock().unwrap()), first);
                            }
                            "storage" => {
                                let error = result.expect_err("zero builder storage stops replay");
                                assert_global_storage_stop(&error);
                            }
                            _ => unreachable!("fixture resource"),
                        }
                    }
                }
            },
        );
    }
}

#[test]
#[trace("FR-991-AC-5", "FR-217-AC-3")]
fn diagnostic_global_replay_keeps_ordinary_deadlock_and_exact_blocked_comparison_distinct() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let selected = selection_of(&case, "Fill");
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("Fill"),
        "Fill",
        |source, package, _| {
            for route in [source, package] {
                let cancel = Cancel::new();
                let limits = ModelCheckLimits::default();
                let checked = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the actual ordinary deadlock subject");
                let request = request(&checked.subject, &selected, &limits);
                let ModelCheckOutcome::Violated { counterexample, .. } =
                    native_outcome(route, &cancel)
                else {
                    panic!("the genuine ordinary deadlock is reached");
                };
                assert!(!counterexample.blocked.is_empty());
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(Box::new(
                            counterexample.fixture_copy()
                        )),
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    ),
                    Ok(ConformanceReplay::Reproduced)
                ));
                let mut different = counterexample;
                different.blocked.clear();
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(different),
                        &mut TestRoot::with_cancel(&cancel).exec(),
                    ),
                    Ok(ConformanceReplay::ReplayParity { .. })
                ));
            }
        },
    );
}

#[test]
#[trace("FR-1051-AC-43", "FR-991-AC-5")]
fn global_settlement_retains_the_original_native_visit_denial_on_both_routes() {
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let selected = selection_of(&case, "Fill");
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("Fill"),
        "Fill",
        |source, package, clocks| {
            for route in [source, package] {
                for exhausted in [false, true] {
                    let cancel = Cancel::new();
                    let limits = ModelCheckLimits::default();
                    let outcome = native_outcome(route, &cancel);
                    assert!(
                        matches!(&outcome, ModelCheckOutcome::Violated { counterexample, .. }
                        if !counterexample.blocked.is_empty())
                    );
                    let root = TestRoot::with_cancel(&cancel);
                    let mut exec = root.exec();
                    let budget = seeded_native_join(&case, route, clocks, &exec, exhausted);
                    let before = budget.lock().unwrap().visits();
                    let first = exhausted.then(|| original_visit_denial(&budget.lock().unwrap()));
                    let checked = certificate_with_native_join(route, &budget, &limits);
                    let request = request(&checked.subject, &selected, &limits);
                    let settled = fsl_replay::settle_global_conformance(
                        outcome,
                        &request,
                        &mut owner(),
                        &mut exec,
                    );
                    if exhausted {
                        let error =
                            settled.expect_err("settlement preserves the first visit denial");
                        let fsl_replay::ModelCheckSettlementError::ReplayMaterialization(original) =
                            error
                        else {
                            panic!(
                                "the settlement error carries the typed replay refusal: {error:?}"
                            );
                        };
                        let retained = budget.lock().unwrap();
                        let first = first.expect("the original reader refused a visit");
                        assert_original_visit_denial(&original, first);
                        assert_eq!(original_visit_denial(&retained), first);
                        assert_eq!(retained.visits(), before);
                    } else {
                        let record =
                            settled.expect("the original owner reproduces the genuine violation");
                        assert_eq!(record.label(), ResultLabel::Refuted);
                        assert!(record.counterexample().is_some());
                    }
                }
            }
        },
    );
}

#[test]
#[trace("FR-896-AC-13", "FR-1051-AC-43", "FSpec-FR-331-AC-87")]
fn independent_pending_scan_preserves_positive_state_and_output_limits_on_both_routes() {
    use fsl_foundation::budget::OutputAdmissionFailure;
    use fsl_replay::{IncompleteCause, ModelCheckLimit, ReachedLimit};

    let case = pending_case();
    let selected = selection(&case);
    let cancel = Cancel::new();
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let checked = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &TestRoot::new().exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the original checked protocol");
                let mut limits = ModelCheckLimits::default();
                let original = request(&checked.subject, &selected, &limits);
                assert!(!witness(&original, &mut owner(), &Cancel::new())
                    .prefix
                    .is_empty());

                let mut denied = OutputAdmission::new(OutputAdmissionLimits {
                    work_units: 1,
                    output_bytes: 1,
                });
                assert!(matches!(
                    check_global_conformance_pending(&original, &mut denied, &mut TestRoot::new().exec()),
                    Err(ReplayRefusal::OutputAdmission(OutputAdmissionFailure::OutputBytes {
                        limit: 1,
                        consumed: 0,
                        requested,
                    })) if requested > 1
                ));
                assert_eq!(denied.output_bytes(), 0);
                assert_eq!(denied.work_units(), 0);

                limits.limits.max_states = 1;
                let bounded = request(&checked.subject, &selected, &limits);
                let mut output = owner();
                let scan = check_global_conformance_pending(
                    &bounded,
                    &mut output,
                    &mut TestRoot::new().exec(),
                )
                .expect("a state cut is an independent scan outcome");
                assert!(matches!(
                    scan,
                    GlobalConformanceScan::Stopped {
                        cause: IncompleteCause::ResourceExhausted,
                        limit: Some(ReachedLimit {
                            limit: ModelCheckLimit::MaxStates,
                            value: 1,
                        }),
                    }
                ));
                assert_eq!(output.work_units(), 1);
            }
        },
    );
}

#[test]
#[trace("FR-255-AC-1", "FR-1051-AC-43")]
fn source_protocol_emission_denial_survives_both_settlement_entries_and_the_item_join() {
    use crate::derived_request_support::items_of_kind;
    use fsl_analyze::analyze::{
        analyze_items, derived_protocol_item, split_records, Engines, ProtocolItem,
    };
    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let mut native = case.subject("Fill");
    native.model.simulation.limits.emit = native.model.simulation.limits.emit.with_output_bytes(10);
    let cancel = Cancel::new();
    let limits = ModelCheckLimits::default();
    let mut output = owner();
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        crate::package_protocol_forms::copied_subject(&native),
        &TestRoot::new().exec(),
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the actual original source protocol");
    for before_diagnostics in [false, true] {
        let outcome = native_outcome(&native, &cancel);
        assert!(matches!(outcome, ModelCheckOutcome::Violated { .. }));
        let request = fsl_replay::ProtocolSettlementRequest {
            limits: &limits,
            certificate: &certificate,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            replay: Ok(case.replay_data("Fill")),
        };
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let error = if before_diagnostics {
            fsl_replay::settle_protocol_verdict_before_diagnostics(
                outcome,
                request,
                &mut output,
                &mut exec,
            )
        } else {
            fsl_replay::settle_protocol_check(outcome, request, &mut output, &mut exec)
        }
        .expect_err("native emission failure is not reduced to a parity code");
        let Some(ReplayRefusal::Provision(original)) = error.replay_refusal() else {
            panic!("the original provision refusal is retained: {error:?}");
        };
        let fsl_package::ImportViewRefusal::RootEmission { refusal } = original.as_ref() else {
            panic!("the original root emitter refused");
        };
        let limit = refusal
            .limit()
            .expect("the emitter's original output limit");
        assert_eq!(limit.setting(), fsl_foundation::Setting::EmitOutputBytes);
        assert_eq!(limit.configured_bound(), 10);
        assert_eq!(limit.actual(), 11);
    }
    let (protocol, facts) = protocol_of(case.checked.checker_record(), "Fill");
    let occurrence = protocol_anchor(&case.checked, "Fill").1;
    let models: Vec<_> = native
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let items = [ProtocolTemporalItem {
        occurrence: &occurrence,
        subject: &native.protocol,
        protocol,
        facts,
        models: &models,
        non_atomic_access: false,
    }];
    let written = protocol_request(&items);
    let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..] else {
        panic!("the admitted derived deadlock item");
    };
    let item = ProtocolItem {
        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: native,
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits,
            ignore_memory_constraints: false,
        },
        certificate,
        replay: Ok(case.replay_data("Fill")),
        engines: Default::default(),
        value: fsl_foundation::default_value_limits(),
    };
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![derived_protocol_item(derived, obligation, item).expect("the original admitted item")],
        &cancel,
        &TestRoot::with_cancel(&cancel).exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output,
    )
    .expect("the item returns its original emission disposition");
    let (records, witnesses) = split_records(
        records,
        &case.checked,
        &TestRoot::with_cancel(&cancel).exec(),
    );
    assert!(witnesses.is_empty());
    let detail = records[0]
        .disposition_detail()
        .expect("the original emitter refusal reaches the item");
    assert_eq!(
        detail["setting"],
        fsl_foundation::Setting::EmitOutputBytes.name()
    );
    assert_eq!(detail["bound"], "10");
    assert_eq!(detail["actual"], "11");
}
