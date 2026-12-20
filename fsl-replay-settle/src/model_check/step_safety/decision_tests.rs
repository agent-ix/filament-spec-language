// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conditional folding is tested inside its owner; public input binding is
//! covered through actual operation-contract issuers and the public certifier.

use super::*;
use crate::refinement_fixture::{cas_refines_counter, Variant, World};
use crate::refinement_proofs::{smt_request, with_request};
use fsl_foundation::budget::OutputAdmissionLimits;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, RefinementFailure, TemporalCounterexample,
};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;

mod initial_replay;
mod retained_rules;

fn output_owner() -> OutputAdmission {
    OutputAdmission::new(OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 1_000_000,
    })
}

fn decisions<'a>(
    entries: &'a [StepSimulationEntry],
    parts: &'a [QueryPart],
    effective: &[EffectiveStepDecision],
) -> Vec<StepRecordVerdict<'a>> {
    entries
        .iter()
        .zip(parts)
        .zip(effective)
        .map(|((entry, part), decision)| StepRecordVerdict {
            occurrence: entry.occurrence(),
            kind: filament_checked::model::capability::Capability::OperationContract,
            part,
            decision: *decision,
            context: None,
            matches_original: true,
            supplied: false,
        })
        .collect()
}

#[test]
#[trace("TC-551", "FR-146-AC-7", "FR-146-AC-8")]
fn the_private_fold_keeps_row_certification_and_query_rejection_mapping() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let selected = smt_request(request);
        let fixture = FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        for standing in [
            BackendCertificate::Verified,
            BackendCertificate::Absent,
            BackendCertificate::Unverifiable,
        ] {
            let expected = if matches!(standing, BackendCertificate::Verified) {
                Certification::Certified
            } else {
                Certification::Uncertified
            };
            let checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            let verdicts = decisions(checked.entries, &parts, &effective);
            let checked = StepCertification {
                standing,
                ..checked
            };
            let settled = fold_selected_records(&verdicts, checked, &[], None, &mut eval).unwrap();
            for row in &settled.records {
                assert_eq!(row.certification(), Some(expected));
                assert_eq!(
                    row.metadata(),
                    (SettlementBasis::DecisiveWitness, Truth::Satisfied)
                );
            }
            let StepSafety::Settlement(safety) = &settled.safety else {
                panic!("the proof owns its aggregate")
            };
            assert_eq!(safety.value.certification(), Some(expected));
        }
        for rejected in [Some(0), Some(3), None] {
            let mut checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            let part = match rejected {
                Some(0) => QueryPart::Base,
                Some(index) => QueryPart::Step {
                    row: Some(index as u64 - 1),
                },
                None => QueryPart::Step { row: Some(7) },
            };
            checked.rejected = Some(
                retain_rejection(
                    CertificateRejection {
                        rule: CertificateRule::ProofStepInvalid,
                        at: CertificateLocus::ProofStep { part, index: 3 },
                    },
                    rejected,
                    &mut checked.output_owner,
                )
                .unwrap(),
            );
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            let verdicts = decisions(checked.entries, &parts, &effective);
            let settled = fold_selected_records(&verdicts, checked, &[], None, &mut eval).unwrap();
            for (index, row) in settled.records.iter().enumerate() {
                if Some(index) == rejected {
                    let StepRowSettlement::Generated(row) = row else {
                        panic!("the rejected query has its own output")
                    };
                    assert!(
                        matches!(row.value.native_value(), TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule: CertificateRule::ProofStepInvalid, at }) if matches!(at.as_locus(), CertificateLocus::ProofStep { part: actual, index: 3 } if *actual == part))
                    );
                } else {
                    assert_eq!(row.certification(), Some(Certification::Uncertified));
                }
            }
            let StepSafety::Settlement(safety) = &settled.safety else {
                panic!("aggregate rejection stays separate")
            };
            assert!(
                matches!(safety.value.native_value(), TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule: CertificateRule::ProofStepInvalid, at }) if matches!(at.as_locus(), CertificateLocus::ProofStep { part: actual, index: 3 } if *actual == part))
            );
        }
    });
}

#[test]
#[trace("TC-551", "FR-146-AC-8", "FR-1051-AC-44")]
fn the_private_fold_selects_original_other_rows_after_counterexamples_and_rejection() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let selected = smt_request(request);
        let fixture = FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        for (changes, rejection, counterexample, original) in [
            (&[(2, false), (4, true)][..], false, true, None),
            (&[(0, false), (4, true)][..], false, true, None),
            (&[(2, true), (4, false)][..], true, true, None),
            (&[(2, false), (4, false)][..], false, false, Some(2)),
            (&[(0, false), (4, false)][..], false, false, Some(0)),
            (&[(2, false), (4, false)][..], true, false, None),
        ] {
            let mut checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            if rejection {
                checked.rejected = Some(
                    retain_rejection(
                        CertificateRejection {
                            rule: CertificateRule::QueryMismatch,
                            at: CertificateLocus::Query {
                                part: QueryPart::Step { row: Some(4) },
                            },
                        },
                        Some(5),
                        &mut checked.output_owner,
                    )
                    .unwrap(),
                );
            }
            let mut effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            for (index, counterexample) in changes {
                effective[*index] = if *counterexample {
                    EffectiveStepDecision::Counterexample
                } else {
                    EffectiveStepDecision::Other {
                        label: if *index == 4 {
                            ItemLabel::Incomplete
                        } else {
                            ItemLabel::Inconclusive
                        },
                    }
                };
            }
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let verdicts = decisions(checked.entries, &parts, &effective);
            let settled = fold_selected_records(&verdicts, checked, &[], None, &mut eval).unwrap();
            match settled.safety {
                StepSafety::Record(actual) => assert_eq!(Some(actual), original),
                StepSafety::Settlement(safety) if counterexample => assert!(matches!(
                    safety.value.native_value(),
                    TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })
                )),
                StepSafety::Settlement(safety) if rejection => assert!(matches!(
                    safety.value.native_value(),
                    TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                        rule: CertificateRule::QueryMismatch,
                        ..
                    })
                )),
                other => panic!("the exact first applicable rule is retained: {other:?}"),
            }
        }
    });
}
