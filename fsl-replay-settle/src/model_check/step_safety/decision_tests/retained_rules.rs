// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conditional aggregate order and native stopped-cause identity.

use super::*;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_replay_base::proof_result::RetainedOutput;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

#[test]
#[trace("TC-551", "FR-146-AC-8", "FR-1051-AC-44")]
fn the_private_fold_checks_its_own_invariants_before_steps_rejections_and_other_rows() {
    let world = World::new(&format!(
        "{}\ninvariant Hypothesis using inf on Impl::Counter at current {{ self.value >= 0 }}\n",
        cas_refines_counter(),
    ));
    with_request(&world, |request| {
        let selected = smt_request(request);
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        let entries = selected
            .package
            .checker_record()
            .refinement_emitting(&selected.refinement)
            .unwrap()
            .1
            .step_simulations();
        let node = &entries[0].record().hypotheses[0];
        let clause = selected
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.identity() == node)
            .unwrap();
        let occurrence = OccurrenceKey::new(node.clone(), clause.claim().clone());
        let storage = crate::settling::reserve_transfer_context(
            selected.package.checked().package_name(),
            &occurrence,
            &selected.concrete,
            Some(&selected.abstract_.initial),
            fixture.bounds(),
            eval.builder(),
        )
        .unwrap();
        // This is conditional folding DATA, never installed into a native
        // invariant record or passed to the public input-binding entry.
        let context = crate::settling::transfer_context(
            fsl_replay_base::proof_result::transfer_context::TransferOwner::Source(
                selected.package.shared_graph(),
            ),
            crate::settling::TransferSubject {
                claim: &occurrence,
                binding: &selected.concrete,
                abstract_initial: Some(&selected.abstract_.initial),
                stutter_closure: false,
            },
            &TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 }),
            filament_checked::model::capability::Capability::OperationContract,
            None,
            None,
            storage,
        );
        for initial_counterexample in [false, true] {
            let mut checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            checked.rejected = Some(
                retain_rejection(
                    CertificateRejection {
                        rule: CertificateRule::QueryMismatch,
                        at: CertificateLocus::Query {
                            part: QueryPart::Step { row: Some(4) },
                        },
                    },
                    Some(5),
                    &eval,
                )
                .unwrap(),
            );
            let mut effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            effective[0] = if initial_counterexample {
                EffectiveStepDecision::Counterexample
            } else {
                EffectiveStepDecision::Other {
                    label: ItemLabel::Incomplete,
                }
            };
            effective[2] = EffectiveStepDecision::NoCandidate;
            effective[5] = EffectiveStepDecision::Counterexample;
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let verdicts = decisions(checked.entries, &parts, &effective);
            let hypothesis = HypothesisVerdict {
                occurrence: &occurrence,
                label: ItemLabel::Inconclusive,
                certification: None,
                context: &context,
                matches_original: true,
            };
            let settled =
                fold_selected_records(&verdicts, checked, &[hypothesis], None, &mut eval).unwrap();
            let StepSafety::Settlement(safety) = settled.safety else {
                panic!("the decisive rule owns its aggregate")
            };
            if initial_counterexample {
                assert!(matches!(
                    safety.value.native_value(),
                    TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
                ));
            } else {
                assert!(
                    matches!(safety.value.native_value(), TerminalValue::Inconclusive(InconclusiveCause::HypothesesNotEstablished { hypothesis, result: ItemLabel::Inconclusive }) if hypothesis == node)
                );
            }
        }
    });
}

#[test]
#[trace("TC-551", "FR-146-AC-8", "FR-289-AC-3", "FSpec-FR-331-AC-87")]
fn aggregate_safety_retains_the_original_incomplete_hypothesis() {
    use crate::model_check::step_records::{
        settle_step_simulations, StepRecordResult, StepSimulationItem,
    };
    use fsl_foundation::{BackendId, RequestIndex};
    use fsl_replay_base::contract_check::vocabulary::ContractReplayRequest;
    use fsl_replay_certificate_check::certificate::subject::checked_subject;
    use std::num::NonZeroU64;

    let world = World::new(&format!(
        "{}\ninvariant CasInv using inf on Impl::Counter at current {{ self.tmpA <= self.value }}\n\
         pre PeekReady using v on Impl::Counter::peek {{ true }}\n",
        cas_refines_counter(),
    ));
    with_request(&world, |request| {
        let selected = smt_request(request);
        let fixture = FixtureContext::new();
        let mut eval = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let backend = BackendId::new("contract-checker");
        let entries = world.refinement().facts().step_simulations();
        let mut issue = |claim, index, limit| {
            let native = ContractReplayRequest {
                subject: checked_subject(&request.concrete.simulation, Vec::new())
                    .expect("the original concrete subject names its package"),
                claim,
                abstract_initial: request.abstract_.simulation.initial.clone(),
            };
            let report = fsl_engine_arms::contract_check::check_contract_record(
                &native,
                None,
                NonZeroU64::new(limit).unwrap(),
                &mut eval,
            )
            .expect("the original contract request admits");
            let (record, _, refusal) = crate::settle::settle_contract_report(
                RequestIndex::new(index),
                backend.clone(),
                report,
                eval.route(),
            )
            .expect("the native record is retained");
            assert!(refusal.is_none(), "{refusal:?}");
            record
        };
        let records = entries
            .iter()
            .enumerate()
            .map(|(index, entry)| {
                StepRecordResult::from_terminal(issue(entry.occurrence().clone(), index, 1_000_000))
                    .expect("the original step row retains its custody")
            })
            .collect();
        let node = &entries[0].record().hypotheses[0];
        let clause = selected
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.identity() == node)
            .expect("the hypothesis belongs to this refinement");
        let occurrence = OccurrenceKey::new(node.clone(), clause.claim().clone());
        let (hypothesis, original) = issue(occurrence, entries.len(), 1)
            .try_share_value(eval.bounds(), eval.builder())
            .expect("the original incomplete value can be shared");
        assert!(matches!(
            hypothesis.value().incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ContractCheckMaxCases.setting())
                    && stop.bound == Some(1)
        ));
        let settled = settle_step_simulations(
            StepSimulationItem {
                request: &selected,
                backend,
                records,
                certificate: None,
                hypotheses: vec![hypothesis],
                certificate_limits: CertificateCheckLimits::default(),
                replay_initial: None,
                source_read: None,
                output_owner: output_owner(),
            },
            &mut eval,
        )
        .expect("the original rows and hypothesis settle");
        assert_eq!(settled.records().len(), entries.len());
        assert!(settled
            .records()
            .iter()
            .all(|record| record.value().proof_view().is_some()));
        let safety = settled.safety();
        assert!(std::ptr::eq(safety.value, original.as_ref().as_ref()));
        assert_eq!(safety.basis, SettlementBasis::Unavailable);
        assert_eq!(safety.truth, Truth::Unavailable);
        let TerminalValue::Shared(retained) = settled.into_safety().value else {
            panic!("the original retained value is moved into aggregate safety");
        };
        assert!(Arc::ptr_eq(&retained, &original));
    });
}

#[test]
#[trace("TC-551", "FR-146-AC-8")]
fn the_private_fold_preserves_stopped_source_identity_and_fault_and_other_row_order() {
    let world = World::new(&cas_refines_counter());
    with_request(&world, |request| {
        let selected = smt_request(request);
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.pending_bytes",
            },
        );
        for fault in [false, true] {
            let mut checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            let source = if fault {
                None
            } else {
                Some(
                    RetainedOutput::admit(
                        IncompleteCause::Stopped {
                            stop: Box::new(
                                ModelCheckLimit::CertificateMaxBytes.stop_record(1, None),
                            ),
                        },
                        eval.bounds(),
                        eval.builder(),
                    )
                    .expect("retain the original certificate stop"),
                )
            };
            checked.standing = source.as_ref().map_or(BackendCertificate::Fault, |source| {
                BackendCertificate::StoppedShared(Arc::clone(source))
            });
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            let verdicts = decisions(checked.entries, &parts, &effective);
            let settled = fold_selected_records(&verdicts, checked, &[], None, &mut eval).unwrap();
            assert!(matches!(settled.safety, StepSafety::Record(0)));
            for row in settled.records {
                let StepRowSettlement::Generated(row) = row else {
                    panic!("each native check outcome has its own row")
                };
                assert_eq!(row.basis, SettlementBasis::Unavailable);
                if let Some(source) = &source {
                    assert!(std::ptr::eq(
                        row.value.incomplete_cause().unwrap(),
                        source.as_ref().as_ref()
                    ));
                    assert!(matches!(
                        row.value.incomplete_cause(),
                        Some(IncompleteCause::Stopped { stop })
                            if stop.setting == Some(ModelCheckLimit::CertificateMaxBytes.setting())
                                && stop.bound == Some(1)
                    ));
                } else {
                    assert!(matches!(row.value.native_value(), TerminalValue::Failed));
                }
            }
        }
        for counterexample in [false, true] {
            let mut checked = certify_step_records(
                &selected,
                None,
                &CertificateCheckLimits::default(),
                &mut eval,
                output_owner(),
            )
            .unwrap();
            let cause = RetainedOutput::admit(
                IncompleteCause::Stopped {
                    stop: Box::new(crate::settling::cancellation_stop(
                        filament_exact::CancelCause::Deadline,
                    )),
                },
                eval.bounds(),
                eval.builder(),
            )
            .expect("retain the original timeout");
            checked.standing = BackendCertificate::StoppedShared(cause);
            let mut effective = vec![EffectiveStepDecision::Holds; checked.entries.len()];
            effective[0] = EffectiveStepDecision::Other {
                label: ItemLabel::Inconclusive,
            };
            if counterexample {
                effective[3] = EffectiveStepDecision::Counterexample;
            }
            let parts = checked.entries.iter().map(entry_part).collect::<Vec<_>>();
            let verdicts = decisions(checked.entries, &parts, &effective);
            let settled = fold_selected_records(&verdicts, checked, &[], None, &mut eval).unwrap();
            if counterexample {
                assert!(
                    matches!(settled.safety, StepSafety::Settlement(safety) if matches!(safety.value.native_value(), TerminalValue::Inconclusive(InconclusiveCause::InductionNotClosed { depth: 1 })))
                );
            } else {
                assert!(matches!(settled.safety, StepSafety::Record(0)));
            }
        }
    });
}
