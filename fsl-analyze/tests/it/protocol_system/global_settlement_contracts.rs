// SPDX-License-Identifier: AGPL-3.0-or-later
//! The global pending-at-Finish join is independent of ordinary deadlock.

use super::*;
use filament_exact::Cancel;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_replay::{GlobalConformanceRequest, ProofCertificate, RunStats};

#[path = "global_replay_contracts.rs"]
mod replay_contracts;

fn holding_candidates(
    proof: ProofCertificate,
    stats: RunStats,
) -> [ModelCheckOutcome<ProtocolTransition>; 4] {
    [
        ModelCheckOutcome::Holds {
            certificate: proof,
            stats,
        },
        ModelCheckOutcome::HoldsReduced {
            reductions: Vec::new(),
            stats,
        },
        ModelCheckOutcome::FingerprintComplete {
            fingerprint_bits: 64,
            fingerprint_seed: [7; 32],
            fingerprint_key_inputs: 3,
            stats,
        },
        ModelCheckOutcome::BoundReached { depth: 1, stats },
    ]
}

fn pending_case() -> Case {
    let channel = "channel ch from w to w carries Boolean ordering unordered \
        delivery exactly-once-premise capacity 2 overflow reject;";
    Case::new(
        &(contracts("self.v = 0")
            + &protocol(
                "P",
                channel,
                "sequence Main { send Sent via ch as (sent: Boolean) { true }; }",
                "d",
            )),
        &[0],
    )
}

fn owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 10_000_000,
        output_bytes: 16_777_216,
    })
}

fn native_outcome(
    subject: &ProtocolSubject<'_>,
    cancel: &Cancel,
) -> ModelCheckOutcome<ProtocolTransition> {
    check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: crate::package_protocol_forms::copied_subject(subject),
            item: ModelCheckItem::DeadlockFreedom,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
            ignore_memory_constraints: false,
        },
        &mut crate::route::TestRoot::with_cancel(cancel).exec(),
    )
    .expect("the native protocol search completes")
}

#[test]
#[trace("FR-896-AC-16", "FR-1051-AC-43", "FR-211-AC-2")]
fn pending_finish_is_checked_for_all_four_holding_candidates_on_source_and_package() {
    let case = pending_case();
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let cancel = Cancel::new();
                let native = native_outcome(route, &cancel);
                let ModelCheckOutcome::Holds {
                    certificate: proof,
                    stats,
                } = native
                else {
                    panic!("pending Finish is not an ordinary deadlock: {native:?}");
                };
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &crate::route::TestRoot::with_cancel(&cancel).exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the same checked protocol owner");
                let (_, claim) = protocol_anchor(&case.checked, "P");
                let limits = ModelCheckLimits::default();
                let request = GlobalConformanceRequest {
                    subject: &certificate.subject,
                    claim: &claim,
                    kind: filament_checked::model::capability::Capability::GlobalConformance,
                    item_kind: fsl_route::request::ItemKind::Formula,
                    limits: &limits,
                    replay_limits: ReplayLimits::default(),
                    max_store_buffer: None,
                    max_messages: None,
                    max_live_instances: None,
                };
                let ordinary = settle_protocol_check(
                    ModelCheckOutcome::Holds {
                        certificate: proof.clone(),
                        stats,
                    },
                    fsl_replay::ProtocolSettlementRequest {
                        certificate: &certificate,
                        limits: &limits,
                        clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                        replay: Err(ReplayRefusal::Fault(
                            filament_semantic_value::catalog::InternalFault::new(
                                "test",
                                "ordinary-proof-does-not-replay",
                            ),
                        )),
                    },
                    &mut owner(),
                    &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                )
                .expect("ordinary deadlock proof checks its real closure");
                assert_eq!(ordinary.label(), ResultLabel::Proved);
                assert!(ordinary.counterexample().is_none());
                for candidate in holding_candidates(proof, stats) {
                    let record = fsl_replay::settle_global_conformance(
                        candidate,
                        &request,
                        &mut owner(),
                        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                    )
                    .expect("the independent global check completes");
                    assert_eq!(record.label(), ResultLabel::Refuted);
                    let witness = record
                        .counterexample()
                        .expect("native pending-delivery evidence");
                    assert!(witness
                        .prefix
                        .iter()
                        .any(|step| step.transition.kind() == StepKind::Send));
                    let replay = fsl_replay::replay_global_conformance(
                        &request,
                        &witness,
                        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                    )
                    .expect("the same checked-owner global witness replays");
                    assert!(matches!(
                        replay.settlement(),
                        ModelTraceObservation::Reproduced { .. }
                    ));
                }
            }
        },
    );
}

#[test]
#[trace("FR-896-AC-13", "FR-896-AC-14", "FR-896-AC-16", "FR-1051-AC-43")]
fn global_pending_join_keeps_original_stops_and_first_native_denials() {
    let case = pending_case();
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        case.subject("P"),
        &crate::route::TestRoot::new().exec(),
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the original checked protocol");
    let (_, claim) = protocol_anchor(&case.checked, "P");
    let cancel = Cancel::new();
    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 0,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    let mut request = GlobalConformanceRequest {
        subject: &certificate.subject,
        claim: &claim,
        kind: filament_checked::model::capability::Capability::GlobalConformance,
        item_kind: fsl_route::request::ItemKind::Formula,
        limits: &limits,
        replay_limits: ReplayLimits::default(),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let candidate = || ModelCheckOutcome::BoundReached {
        depth: 1,
        stats: RunStats::default(),
    };
    let cut = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the original state ceiling is a typed stop");
    assert!(matches!(
        cut.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit: fsl_replay::ModelCheckLimit::MaxStates,
            value: 0,
            ..
        })
    ));
    assert!(cut.counterexample().is_none());
    let transitions = ModelCheckLimits {
        limits: ExplorationLimits {
            max_transitions: 0,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    request.limits = &transitions;
    let cut = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the original transition ceiling is a typed stop");
    assert!(matches!(
        cut.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::LimitReached {
            limit: fsl_replay::ModelCheckLimit::MaxTransitions,
            value: 0,
            ..
        })
    ));
    assert!(cut.counterexample().is_none());
    request.limits = &limits;
    let stopped = fsl_replay::settle_global_conformance(
        ModelCheckOutcome::Stopped {
            cause: fsl_replay::IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Requested,
            },
            limit: None,
            stats: RunStats::default(),
        },
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("an existing native stop has precedence");
    assert!(matches!(
        stopped.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Requested
        })
    ));
    assert!(stopped.counterexample().is_none());
    let undecided = fsl_replay::settle_global_conformance(
        ModelCheckOutcome::Undecided {
            cause: fsl_replay::UndecidedCause::NoInitialState,
            stats: RunStats::default(),
        },
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("an undecided native result does not run the positive join");
    assert!(matches!(
        undecided.value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
    assert!(undecided.counterexample().is_none());
    let original_limits = ModelCheckLimits::default();
    request.limits = &original_limits;
    let mut denied_owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 0,
        output_bytes: 0,
    });
    let denied = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut denied_owner,
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect_err("the original owner refuses native scan storage");
    assert!(matches!(
        denied.replay_refusal(),
        Some(ReplayRefusal::OutputAdmission(_))
    ));
    assert_eq!(denied_owner.output_bytes(), 0);
    let mut expansion_certificate = fsl_analyze::model_check::protocol_certificate_request(
        case.subject("P"),
        &crate::route::TestRoot::with_cancel(&cancel).exec(),
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        None,
        None,
    )
    .expect("certificate request stays within route bounds")
    .expect("the same protocol with its native candidate ceiling");
    expansion_certificate
        .subject
        .model
        .limits
        .expansion
        .max_candidates = 0;
    request.subject = &expansion_certificate.subject;
    let expansion_denial = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect_err("a native expansion refusal is not absence of pending delivery");
    assert!(matches!(
        expansion_denial.replay_refusal(),
        Some(ReplayRefusal::NativeExpansion(_))
    ));
    request.subject = &certificate.subject;
    let foreign = OccurrenceKey::new(
        claim.node().clone(),
        fsl_replay_base::test_support::fixture_origin("declaration", 1),
    );
    request.claim = &foreign;
    let refused = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect_err("a different global occurrence is not this claim");
    assert!(
        matches!(refused.replay_refusal(), Some(ReplayRefusal::ModelTrace(reason))
        if matches!(reason.as_ref(), ModelTraceRefusal::ItemIdentity { .. }))
    );
    request.claim = &claim;
    cancel.cancel(filament_exact::CancelCause::Requested);
    let cancelled = fsl_replay::settle_global_conformance(
        candidate(),
        &request,
        &mut owner(),
        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the original cancellation interrupts the positive join");
    assert!(matches!(
        cancelled.value(),
        TerminalValue::Incomplete(fsl_replay::IncompleteCause::Cancelled {
            source: filament_exact::CancelCause::Requested
        })
    ));
    assert!(cancelled.counterexample().is_none());
}

#[test]
#[trace("FR-896-AC-11", "FR-896-AC-16")]
fn complete_absence_keeps_each_holding_candidates_ordinary_policy_on_both_routes() {
    let channel = "channel ch from w to w carries Boolean ordering unordered \
        delivery exactly-once-premise capacity 2 overflow reject;";
    let case = Case::new(
        &(contracts("self.v = 0")
            + &protocol(
                "P",
                channel,
                "sequence Main { send Sent via ch as (sent: Boolean) { true }; \
         receive Received via ch of Sent as (received: Boolean) { true }; }",
                "d",
            )),
        &[0],
    );
    crate::package_protocol_forms::with_routes(
        &case.checked,
        || case.subject("P"),
        "P",
        |source, package, _| {
            for route in [source, package] {
                let cancel = Cancel::new();
                let native = native_outcome(route, &cancel);
                let ModelCheckOutcome::Holds {
                    certificate: proof,
                    stats,
                } = native
                else {
                    panic!("the complete send/receive protocol closes: {native:?}");
                };
                let certificate = fsl_analyze::model_check::protocol_certificate_request(
                    crate::package_protocol_forms::copied_subject(route),
                    &crate::route::TestRoot::with_cancel(&cancel).exec(),
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("certificate request stays within route bounds")
                .expect("the same checked protocol owner");
                let (_, claim) = protocol_anchor(&case.checked, "P");
                let limits = ModelCheckLimits::default();
                let request = GlobalConformanceRequest {
                    subject: &certificate.subject,
                    claim: &claim,
                    kind: filament_checked::model::capability::Capability::GlobalConformance,
                    item_kind: fsl_route::request::ItemKind::Formula,
                    limits: &limits,
                    replay_limits: ReplayLimits::default(),
                    max_store_buffer: None,
                    max_messages: None,
                    max_live_instances: None,
                };
                for (candidate, expected) in holding_candidates(proof, stats).into_iter().zip([
                    ResultLabel::Proved,
                    ResultLabel::Proved,
                    ResultLabel::Inconclusive,
                    ResultLabel::Inconclusive,
                ]) {
                    let record = fsl_replay::settle_global_conformance(
                        candidate,
                        &request,
                        &mut owner(),
                        &mut crate::route::TestRoot::with_cancel(&cancel).exec(),
                    )
                    .expect("complete absence adds no certificate authority");
                    assert_eq!(record.label(), expected);
                    if expected == ResultLabel::Proved {
                        assert!(matches!(
                            record.value(),
                            TerminalValue::Proved {
                                certification: fsl_replay::Certification::Uncertified,
                                ..
                            }
                        ));
                    }
                    assert!(record.counterexample().is_none());
                }
            }
        },
    );
}
