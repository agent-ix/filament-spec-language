// SPDX-License-Identifier: AGPL-3.0-or-later
//! The diagnostic wrapper retains the original global selection and denials.

use super::*;
use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::CatalogCoded;
use fsl_analyze::analyze::{ClaimItem, ItemForm, TemporalItem};
use fsl_analyze::protocol_analysis::conformance::{
    replay_counterexample, ConformanceCounterexample, ConformanceReplay, ConformanceReplaySelection,
};
use fsl_replay_certificate_check::model_check::replay::global_conformance::{
    check_global_conformance_pending, GlobalConformanceScan,
};

fn selection_of(case: &Case, protocol: &str) -> ClaimItem {
    let (_, claim) = protocol_anchor(&case.checked, protocol);
    let mut selected = ClaimItem::new(
        &case.checked,
        fsl_foundation::RequestIndex::new(0),
        claim,
        Capability::GlobalConformance,
        fsl_route::request::ExtentClassification::Bounded,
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
    cancel: &'r Cancel,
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
        cancel,
    }
}

fn witness(
    request: &GlobalConformanceRequest<'_, '_>,
    output: &mut OutputAdmission,
) -> Box<TemporalCounterexample<ProtocolTransition>> {
    let GlobalConformanceScan::Pending(witness) = check_global_conformance_pending(request, output)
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
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the original subordinate checker subject");
                let mut request = request(&certificate.subject, &selected, &limits, &cancel);
                let mut output = owner();
                let payload = witness(&request, &mut output);
                assert_eq!(payload.over_binding.as_ref(), Some(&route.over));
                let evidence = ConformanceCounterexample::Protocol(payload.clone());
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &evidence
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
                        &evidence
                    )
                    .is_err());
                    for holding in holding_candidates(proof.clone(), stats) {
                        assert!(fsl_replay::settle_global_conformance(
                            holding,
                            &request,
                            &mut output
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
                    &evidence
                )
                .is_err());
                request.claim = &selected.claim;

                let foreign_certificate = fsl_analyze::model_check::protocol_certificate_request(
                    foreign.subject("Other"),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("a real foreign checked owner");
                request.subject = &foreign_certificate.subject;
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &evidence
                )
                .is_err());
                let mut other_instance = certificate.subject.clone();
                other_instance.over.key = route
                    .model
                    .simulation
                    .universes
                    .iter()
                    .find(|universe| universe.population == route.over.population)
                    .and_then(|universe| universe.keys.iter().find(|key| *key != &route.over.key))
                    .expect("the other instance is genuinely in the original admitted universe")
                    .clone();
                request.subject = &other_instance;
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Protocol(&request),
                    &evidence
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
                    &recording
                )
                .is_err());
                assert!(replay_counterexample(
                    ConformanceReplaySelection::Recording {
                        subject: route,
                        limits: ReplayLimits::default(),
                        cancel: &cancel,
                        selected_execution_instance: None,
                        selected_workflow_bindings: None,
                    },
                    &evidence
                )
                .is_err());

                let mut blocked = payload;
                blocked.blocked = fill_blocked();
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(blocked)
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
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("original checked subject");
                let request = request(&certificate.subject, &selected, &limits, &cancel);
                let mut output = owner();
                let original = witness(&request, &mut output);
                let send = original
                    .prefix
                    .iter()
                    .position(|step| step.transition.kind() == StepKind::Send)
                    .expect("a genuine send");
                let mut shape = original.clone();
                shape.prefix[send].transition =
                    shape.prefix[send].transition.clone().carrying(None);
                let mut delay = original.clone();
                delay.prefix[send].delay =
                    Some(filament_exact::Rational::from_integer(0_i64.into()));
                let mut final_delay = original;
                final_delay.final_delay =
                    Some(filament_exact::Rational::from_integer(0_i64.into()));
                for (payload, position) in [
                    (shape, Some(send)),
                    (delay, Some(send)),
                    (final_delay, None),
                ] {
                    let refusal = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(payload),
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
                let original_cancel = Cancel::new();
                let limits = ModelCheckLimits::default();
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("original checked subject");
                let mut request =
                    request(&certificate.subject, &selected, &limits, &original_cancel);
                let mut output = owner();
                let payload = ConformanceCounterexample::Protocol(witness(&request, &mut output));
                request.replay_limits.input_bytes = 0;
                let refusal =
                    replay_counterexample(ConformanceReplaySelection::Protocol(&request), &payload)
                        .expect_err("the original zero byte ceiling refuses");
                assert_eq!(refusal.code().code(), "stage_limit_exceeded");
                let fields = refusal
                    .catalog_fields()
                    .expect("the original bound fields remain available");
                assert_eq!(fields["bound"], "0");
                assert!(fields["actual"].parse::<u128>().unwrap() > 0);
                assert_eq!(fields["setting"], "replay.input_bytes");
                request.replay_limits = ReplayLimits::default();
                for cause in [
                    filament_exact::CancelCause::Requested,
                    filament_exact::CancelCause::Deadline,
                ] {
                    let cancelled = Cancel::new();
                    cancelled.cancel(cause);
                    let cancelled_request = GlobalConformanceRequest {
                        cancel: &cancelled,
                        ..request
                    };
                    let refusal = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&cancelled_request),
                        &payload,
                    )
                    .expect_err("the original handle remains interrupted");
                    assert_eq!(refusal.code().code(), "cancelled");
                    assert_eq!(
                        refusal.catalog_fields().unwrap()["source"],
                        match cause {
                            filament_exact::CancelCause::Requested => "requested",
                            filament_exact::CancelCause::Deadline => "deadline",
                        }
                    );
                }
            }
        },
    );
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43")]
fn diagnostic_global_replay_uses_the_same_cumulative_native_ledger_on_both_routes() {
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use std::sync::{Arc, Mutex};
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
                let original = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the original checked protocol");
                let original_request = request(&original.subject, &selected, &limits, &cancel);
                let mut output = owner();
                let evidence =
                    ConformanceCounterexample::Protocol(witness(&original_request, &mut output));
                for exhausted in [false, true] {
                    let work = if exhausted { 1 } else { 1_000_000_000 };
                    let budget = Arc::new(Mutex::new(NativeJoinBudget::new(work, 1_000_000_000)));
                    budget
                        .lock()
                        .unwrap()
                        .accounted_charge(
                            NativeJoinChargeKind::Work,
                            1,
                            NativeJoinLocus {
                                source: NativeJoinLocusSource::Package,
                                form: "global-replay-prior-work",
                            },
                        )
                        .expect("the original invocation has already paid one work unit");
                    let mut native = crate::package_protocol_forms::copied_subject(route);
                    native.model.simulation.input = native
                        .model
                        .simulation
                        .input
                        .clone()
                        .with_reference_budget(Arc::clone(&budget), limits.identity);
                    let checked = fsl_analyze::model_check::protocol_certificate_request(
                        native,
                        &[],
                        ModelCheckItem::DeadlockFreedom,
                        None,
                        None,
                        None,
                        None,
                    )
                    .expect("the same owner retains the original ledger");
                    assert!(Arc::ptr_eq(
                        &checked.subject.model.reference_budget.as_ref().unwrap().0,
                        &budget
                    ));
                    let request = request(&checked.subject, &selected, &limits, &cancel);
                    let before = budget.lock().unwrap().consumed();
                    let replayed = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &evidence,
                    );
                    if exhausted {
                        let refusal = replayed.expect_err(
                            "native reconstruction cannot replace the exhausted original ledger",
                        );
                        assert_eq!(refusal.code().code(), "stage_limit_exceeded");
                        assert_eq!(budget.lock().unwrap().consumed(), before);
                        assert_eq!(
                            budget.lock().unwrap().first_unpaid().unwrap().kind,
                            NativeJoinChargeKind::Work
                        );
                        let fields = refusal
                            .catalog_fields()
                            .expect("the native ledger limit retains its fields");
                        assert_eq!(fields["bound"], "1");
                        assert_eq!(fields["setting"], "i2.work_units");
                        assert_eq!(fields["consumed"], "1");
                        let first = budget.lock().unwrap().first_unpaid();
                        let first_locus = budget.lock().unwrap().first_unpaid_locus();
                        let Err(ReplayRefusal::NativeProtocolKey(scan)) =
                            check_global_conformance_pending(&request, &mut output)
                        else {
                            panic!("the independent scan preserves the original native denial");
                        };
                        assert!(
                            matches!(*scan, fsl_replay::NativeProtocolPrefixRefusal::Budget {
                            denied, consumed, limits: native_limits, locus
                        } if Some(denied) == first && consumed == before
                            && native_limits.work == 1 && locus == first_locus)
                        );
                        cancel.cancel(filament_exact::CancelCause::Requested);
                        let repeated = replay_counterexample(
                            ConformanceReplaySelection::Protocol(&request),
                            &evidence,
                        )
                        .expect_err("the original native denial precedes later cancellation");
                        assert_eq!(repeated.catalog_code(), refusal.catalog_code());
                        assert_eq!(repeated.catalog_fields(), refusal.catalog_fields());
                        assert_eq!(budget.lock().unwrap().first_unpaid(), first);
                        assert_eq!(budget.lock().unwrap().first_unpaid_locus(), first_locus);
                    } else {
                        assert!(matches!(replayed, Ok(ConformanceReplay::Reproduced)));
                        let once = budget.lock().unwrap().consumed();
                        assert!(once.work > before.work);
                        assert!(matches!(
                            replay_counterexample(
                                ConformanceReplaySelection::Protocol(&request),
                                &evidence
                            ),
                            Ok(ConformanceReplay::Reproduced)
                        ));
                        assert!(budget.lock().unwrap().consumed().work > once.work);
                        let twice = budget.lock().unwrap().consumed();
                        assert!(matches!(
                            check_global_conformance_pending(&request, &mut output),
                            Ok(GlobalConformanceScan::Pending(_))
                        ));
                        assert!(budget.lock().unwrap().consumed().work > twice.work);
                    }
                }
            }
        },
    );
}

#[test]
#[trace("FR-991-AC-5", "FR-1051-AC-43", "FR-120-AC-42")]
fn global_replay_funds_the_original_tso_and_ra_owners_on_both_routes() {
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use std::error::Error as _;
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
            |source, package, _| {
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
                    let evidence = ConformanceCounterexample::Protocol(counterexample);
                    let mut limits = ModelCheckLimits::default();
                    limits.identity.input_bytes = 1_000_003;
                    for resource in ["genuine", "work", "storage"] {
                        let budget = Arc::new(Mutex::new(NativeJoinBudget::new(
                            if resource == "work" { 7 } else { 1_000_000_000 },
                            if resource == "storage" {
                                0
                            } else {
                                1_000_000_000
                            },
                        )));
                        budget
                            .lock()
                            .unwrap()
                            .accounted_charge(
                                NativeJoinChargeKind::Work,
                                7,
                                NativeJoinLocus {
                                    source: NativeJoinLocusSource::Package,
                                    form: "prior-weak-global-work",
                                },
                            )
                            .unwrap();
                        let mut native = crate::package_protocol_forms::copied_subject(route);
                        native.model.simulation.input = native
                            .model
                            .simulation
                            .input
                            .clone()
                            .with_reference_budget(Arc::clone(&budget), limits.identity);
                        let checked = fsl_analyze::model_check::protocol_certificate_request(
                            native,
                            &[],
                            ModelCheckItem::DeadlockFreedom,
                            None,
                            None,
                            None,
                            None,
                        )
                        .expect("the original native selection retains its ledger");
                        assert!(Arc::ptr_eq(
                            &checked.subject.model.reference_budget.as_ref().unwrap().0,
                            &budget
                        ));
                        let request = request(&checked.subject, &selected, &limits, &cancel);
                        let result = replay_counterexample(
                            ConformanceReplaySelection::Protocol(&request),
                            &evidence,
                        );
                        if resource == "genuine" {
                            assert!(
                                matches!(result, Ok(ConformanceReplay::Reproduced)),
                                "{memory}: {result:?}"
                            );
                            let first = budget.lock().unwrap().consumed();
                            assert!(first.work > 7 && first.storage > 0);
                            assert!(matches!(
                                replay_counterexample(
                                    ConformanceReplaySelection::Protocol(&request),
                                    &evidence
                                ),
                                Ok(ConformanceReplay::Reproduced)
                            ));
                            assert!(budget.lock().unwrap().consumed().work > first.work);
                        } else {
                            let error = result
                                .expect_err("the original native owner refuses before parity");
                            assert_eq!(
                                error.code().code(),
                                "stage_limit_exceeded",
                                "{memory}: {error:?}"
                            );
                            let fields = error
                                .catalog_fields()
                                .expect("the original native denial has its fields");
                            assert_eq!(
                                fields["setting"],
                                if resource == "work" {
                                    "i2.work_units"
                                } else {
                                    "i2.native_join_storage"
                                }
                            );
                            assert_eq!(fields["bound"], if resource == "work" { "7" } else { "0" });
                            let unpaid = budget.lock().unwrap().first_unpaid().unwrap();
                            assert_eq!(
                                unpaid.kind,
                                if resource == "work" {
                                    NativeJoinChargeKind::Work
                                } else {
                                    NativeJoinChargeKind::Storage
                                }
                            );
                            let original = error
                                .source()
                                .and_then(|original| original.downcast_ref::<ReplayRefusal>())
                                .expect(
                                    "the diagnostic error retains the original typed checker cause",
                                );
                            let ReplayRefusal::NativeProtocolKey(original) = original else {
                                panic!(
                                    "the native key denial is not recoded as parity: {original:?}"
                                );
                            };
                            let fsl_replay::NativeProtocolPrefixRefusal::Budget {
                                denied,
                                consumed,
                                limits: native_limits,
                                locus,
                            } = original.as_ref()
                            else {
                                panic!("the original native ledger retains its exact denial: {original:?}");
                            };
                            let ledger = budget.lock().unwrap();
                            assert_eq!(*denied, unpaid);
                            assert_eq!(*consumed, ledger.consumed());
                            assert_eq!(native_limits.work, ledger.work_limit());
                            assert_eq!(native_limits.storage, ledger.storage_limit());
                            assert_eq!(*locus, ledger.first_unpaid_locus());
                            assert_eq!(locus.as_ref().unwrap().form, "global-protocol-state-key");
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
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the actual ordinary deadlock subject");
                let request = request(&checked.subject, &selected, &limits, &cancel);
                let ModelCheckOutcome::Violated { counterexample, .. } =
                    native_outcome(route, &cancel)
                else {
                    panic!("the genuine ordinary deadlock is reached");
                };
                assert!(!counterexample.blocked.is_empty());
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(counterexample.clone())
                    ),
                    Ok(ConformanceReplay::Reproduced)
                ));
                let mut different = counterexample;
                different.blocked.clear();
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(different)
                    ),
                    Ok(ConformanceReplay::ReplayParity { .. })
                ));
            }
        },
    );
}

#[test]
#[trace("FR-1051-AC-43", "FR-991-AC-5")]
fn global_settlement_retains_the_original_native_key_denial_on_both_routes() {
    use filament_contract_model::{
        NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
    };
    use std::sync::{Arc, Mutex};

    let case = Case::new(&fill_unit("self.v = 0", ""), &[0]);
    let selected = selection_of(&case, "Fill");
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("Fill"),
        "Fill",
        |source, package, _| {
            for route in [source, package] {
                for exhausted in [false, true] {
                    let cancel = Cancel::new();
                    let limits = ModelCheckLimits::default();
                    let outcome = native_outcome(route, &cancel);
                    assert!(
                        matches!(&outcome, ModelCheckOutcome::Violated { counterexample, .. }
                        if !counterexample.blocked.is_empty())
                    );
                    let work = if exhausted { 1 } else { 1_000_000_000 };
                    let budget = Arc::new(Mutex::new(NativeJoinBudget::new(work, 1_000_000_000)));
                    budget
                        .lock()
                        .unwrap()
                        .accounted_charge(
                            NativeJoinChargeKind::Work,
                            1,
                            NativeJoinLocus {
                                source: NativeJoinLocusSource::Package,
                                form: "global-settlement-prior-work",
                            },
                        )
                        .expect("the same invocation has already paid one work unit");
                    let before = budget.lock().unwrap().consumed();
                    let mut native = crate::package_protocol_forms::copied_subject(route);
                    native.model.simulation.input = native
                        .model
                        .simulation
                        .input
                        .clone()
                        .with_reference_budget(Arc::clone(&budget), limits.identity);
                    let checked = fsl_analyze::model_check::protocol_certificate_request(
                        native,
                        &[],
                        ModelCheckItem::DeadlockFreedom,
                        None,
                        None,
                        None,
                        None,
                    )
                    .expect("the checked subject retains its original native ledger");
                    assert!(Arc::ptr_eq(
                        &checked.subject.model.reference_budget.as_ref().unwrap().0,
                        &budget,
                    ));
                    let request = request(&checked.subject, &selected, &limits, &cancel);
                    let settled =
                        fsl_replay::settle_global_conformance(outcome, &request, &mut owner());
                    if !exhausted {
                        let record = settled
                            .expect("funded global settlement reproduces the genuine violation");
                        assert_eq!(record.label(), ResultLabel::Refuted);
                        assert!(record.counterexample().is_some());
                        assert!(budget.lock().unwrap().consumed().work > before.work);
                        continue;
                    }
                    let error =
                        settled.expect_err("settlement preserves the original first native denial");
                    let fsl_replay::ModelCheckSettlementError::ReplayMaterialization(original) =
                        error
                    else {
                        panic!("the settlement error carries the typed replay refusal: {error:?}");
                    };
                    let original = original.as_ref();
                    let ReplayRefusal::NativeProtocolKey(original) = original else {
                        panic!(
                            "the native key denial must not become a code-only row: {original:?}"
                        );
                    };
                    let fsl_replay::NativeProtocolPrefixRefusal::Budget {
                        denied,
                        consumed,
                        limits: native_limits,
                        locus,
                    } = original.as_ref()
                    else {
                        panic!("the original budget denial remains typed: {original:?}");
                    };
                    let ledger = budget.lock().unwrap();
                    assert_eq!(ledger.consumed(), before);
                    assert_eq!(*consumed, before);
                    assert_eq!(Some(*denied), ledger.first_unpaid());
                    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
                    assert_eq!(native_limits.work, 1);
                    assert_eq!(native_limits.storage, ledger.storage_limit());
                    assert_eq!(*locus, ledger.first_unpaid_locus());
                    assert_eq!(locus.as_ref().unwrap().form, "global-protocol-state-key");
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
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the original checked protocol");
                let mut limits = ModelCheckLimits::default();
                let original = request(&checked.subject, &selected, &limits, &cancel);
                assert!(!witness(&original, &mut owner()).prefix.is_empty());

                let mut denied = OutputAdmission::new(OutputAdmissionLimits {
                    work_units: 1,
                    output_bytes: 1,
                });
                assert!(matches!(
                    check_global_conformance_pending(&original, &mut denied),
                    Err(ReplayRefusal::OutputAdmission(OutputAdmissionFailure::OutputBytes {
                        limit: 1,
                        consumed: 0,
                        requested,
                    })) if requested > 1
                ));
                assert_eq!(denied.output_bytes(), 0);
                assert_eq!(denied.work_units(), 0);

                limits.limits.max_states = 1;
                let bounded = request(&checked.subject, &selected, &limits, &cancel);
                let mut output = owner();
                let scan = check_global_conformance_pending(&bounded, &mut output)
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
#[trace("FR-896-AC-14", "FR-991-AC-5")]
fn every_original_pending_scan_poll_retains_its_cancel_cause_on_both_routes() {
    use std::sync::atomic::Ordering;
    let case = pending_case();
    let selected = selection(&case);
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let limits = ModelCheckLimits::default();
                let checked = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the actual pending-Finish protocol");
                let (uncancelled, polls) =
                    crate::protocol_projection::cancel_after_polls(usize::MAX);
                let original = request(&checked.subject, &selected, &limits, &uncancelled);
                let mut output = owner();
                let evidence = witness(&original, &mut output);
                let complete_polls = polls.load(Ordering::Relaxed);
                assert!(complete_polls > 1);
                // Every poll of the genuine admission and native channel expansion is
                // covered, including the cancellation-coded CallFailure path.
                for threshold in 1..=complete_polls {
                    let (cancel, observed) =
                        crate::protocol_projection::cancel_after_polls(threshold);
                    let request = request(&checked.subject, &selected, &limits, &cancel);
                    let scan = check_global_conformance_pending(&request, &mut output)
                        .expect("cancellation is a cut, not an expansion refusal");
                    assert!(matches!(
                        scan,
                        GlobalConformanceScan::Stopped {
                            cause: fsl_replay::IncompleteCause::Cancelled {
                                source: filament_exact::CancelCause::Requested
                            },
                            limit: None
                        }
                    ));
                    assert!(observed.load(Ordering::Relaxed) >= threshold);
                    let refusal = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&request),
                        &ConformanceCounterexample::Protocol(evidence.clone()),
                    )
                    .expect_err("the same original cancellation remains latched at replay");
                    assert_eq!(refusal.code().code(), "cancelled");
                    assert_eq!(refusal.catalog_fields().unwrap()["source"], "requested");
                }
                let (live, replay_polls) =
                    crate::protocol_projection::cancel_after_polls(usize::MAX);
                let live_request = request(&checked.subject, &selected, &limits, &live);
                let evidence = ConformanceCounterexample::Protocol(evidence);
                assert!(matches!(
                    replay_counterexample(
                        ConformanceReplaySelection::Protocol(&live_request),
                        &evidence
                    ),
                    Ok(ConformanceReplay::Reproduced)
                ));
                let complete_replay_polls = replay_polls.load(Ordering::Relaxed);
                assert!(complete_replay_polls > 1);
                for threshold in 1..=complete_replay_polls {
                    let (cancel, observed) =
                        crate::protocol_projection::cancel_after_polls(threshold);
                    let replay_request = request(&checked.subject, &selected, &limits, &cancel);
                    let refusal = replay_counterexample(
                        ConformanceReplaySelection::Protocol(&replay_request),
                        &evidence,
                    )
                    .expect_err(
                        "each original reconstruction or native replay poll preserves interruption",
                    );
                    assert!(observed.load(Ordering::Relaxed) >= threshold);
                    assert_eq!(refusal.code().code(), "cancelled");
                    assert_eq!(refusal.catalog_fields().unwrap()["source"], "requested");
                }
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
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("the actual original source protocol");
    for before_diagnostics in [false, true] {
        let outcome = native_outcome(&native, &cancel);
        assert!(matches!(outcome, ModelCheckOutcome::Violated { .. }));
        let request = fsl_replay::ProtocolSettlementRequest {
            limits: &limits,
            certificate: &certificate,
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            replay: Ok(case.replay_data("Fill")),
            cancel: &cancel,
        };
        let error = if before_diagnostics {
            fsl_replay::settle_protocol_verdict_before_diagnostics(outcome, request, &mut output)
        } else {
            fsl_replay::settle_protocol_check(outcome, request, &mut output)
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
    };
    let records = analyze_items(
        &Engines::fsl().unwrap(),
        vec![derived_protocol_item(derived, obligation, item).expect("the original admitted item")],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output,
    )
    .expect("the item returns its original emission disposition");
    let (records, witnesses) = split_records(records, &case.checked);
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
