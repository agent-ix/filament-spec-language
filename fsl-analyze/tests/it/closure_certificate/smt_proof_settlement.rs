// SPDX-License-Identifier: AGPL-3.0-or-later

// QSL-4021 W: held with its parent `mod` (`#[cfg(any())]` in closure_certificate.rs).
// This inner attribute only lets the dependency-inventory file scan see the hold;
// remove with QSL-4148 together with the parent hold.
#![cfg(any())]

use std::{ffi::OsString, num::NonZeroUsize, path::Path, time::Duration};

use filament_checked::model::capability::Capability;
use filament_contract_codegen::smt::temporal::{
    run_and_settle_temporal_smt_proof, TemporalSmtProofResult,
};
use filament_contract_codegen::smt::ProcessLimits;
use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    settle_run_with_temporal_smt_outcomes, AnalyzeRun, ResolvedClaim, ResolvedItem, SettledRun,
    SubjectSelection, TemporalSmtOutcomeRefusal,
};
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm, ItemOptions, SourceProvision,
    SubjectBinding, TemporalItem,
};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::settle::TerminalRecordCrossCheck;
use fsl_replay::{
    CertificateCheckLimits, Certification, ModelCheckItem, Operation, OutcomeDocument, OutcomeItem,
    OutcomeStage, SmtProofBasis, SmtProofOutcome, SmtQueryKind, TerminalRecord, TerminalValue,
};
use fsl_route::request::ExtentClassification;
use ix_trace_rs::trace;

use super::*;

fn counter_refutation(query: &[u8]) -> String {
    let query = String::from_utf8(query.to_vec()).expect("the canonical SMT query is UTF-8");
    let assertions = query
        .lines()
        .filter_map(|line| {
            line.strip_prefix("(assert ")?
                .strip_suffix(')')
                .map(str::to_owned)
        })
        .collect::<Vec<_>>();
    let final_assertion = assertions
        .last()
        .expect("the bounded query ends with its counterexample assertion");
    let mut proof = String::from("(assume negative-0 (not h0))\n");
    let mut resolution = vec!["split".to_owned(), "negative-0".to_owned()];
    for position in 0..=3 {
        let domain = format!("(and (<= 0 s{position}.c.value) (<= s{position}.c.value 3))");
        assert!(
            assertions.contains(&domain),
            "query contains Counter domain at {position}"
        );
        let range = format!("range-{position}");
        let upper = format!("upper-{position}");
        proof.push_str(&format!(
            "(assume {range} {domain})\n(step {upper} (cl (<= s{position}.c.value 3)) :rule and :premises ({range}) :args (1))\n"
        ));
        resolution.push(upper);
        if position > 0 {
            let transition = format!("(= h{position} h{})", position - 1);
            assert!(
                assertions.contains(&transition),
                "query contains {transition}"
            );
            let equality = format!("equality-{position}");
            let negative = format!("negative-{position}");
            let previous = format!("negative-{}", position - 1);
            proof.push_str(&format!(
                "(assume transition-{position} {transition})\n(step {equality} (cl h{} (not h{position})) :rule equiv2 :premises (transition-{position}))\n(step {negative} (cl (not h{position})) :rule resolution :premises ({equality} {previous}))\n",
                position - 1
            ));
            resolution.push(negative);
        }
    }
    proof.push_str(&format!(
        "(assume final {final_assertion})\n(step split (cl {}) :rule or :premises (final))\n",
        final_assertion
            .strip_prefix("(or ")
            .and_then(|terms| terms.strip_suffix(')'))
            .expect("the final query assertion is a disjunction")
    ));
    proof.push_str(&format!(
        "(step empty (cl) :rule resolution :premises ({}))\n",
        resolution.join(" ")
    ));
    proof
}

fn assert_item_round_trip(settled: &SettledRun, item_index: usize) {
    assert!(std::ptr::eq(
        &settled.items()[item_index],
        &settled.document["items"][item_index],
    ));
    let serialized = settled_bytes(settled);
    let read_back = settled
        .read_outcome(&serialized)
        .expect("the serialized FR-621 document reads back strictly");
    assert_eq!(read_back.items()[item_index], settled.items()[item_index]);
}

fn settled_bytes(settled: &SettledRun) -> Vec<u8> {
    filament_canonical::to_vec(&settled.document, filament_canonical::Limits::new(u64::MAX))
        .expect("the FR-621 document serializes")
}

#[trace("FR-314-AC-23", "TC-774", "TC-1642", "FR-290-AC-16", "FR-621-AC-29")]
#[test]
fn counter_smt_proof_settlement_emits_the_fr621_checker_member() {
    let world = world(CONTRACT, &[("c", 0)]);
    let package = crate::counter::bounded_package_with_clauses(
        &world.documents.document,
        &[
            ("Bounded", "", "always[0,3] holds(c.value <= 3)"),
            ("BoundedOther", "", "always[0,3] holds(c.value >= 1)"),
        ],
    );
    let clause_node = &package.checked().temporal_clauses()[0];
    let claim = fsl_replay::node_occurrence(clause_node);
    let clause = clause_node.clause();
    let letters = crate::counter::Letters {
        atom: |value| Some(value <= 3),
    };
    let temporal_clock_selections = fsl_replay::spine::request_model_selections(&package)
        .expect("the model temporal declarations have valid clock selections");
    let mut request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause,
            letters: &letters,
        },
        Some(&claim),
    );
    request.temporal_clock_selections = &temporal_clock_selections;
    let expected_query = fsl_replay::encode_smt_query(
        &request.subject,
        request.item,
        SmtQueryKind::Unrolling { depth: 3 },
        &request.smt_encoding,
        &mut TestRoot::new().exec(),
    )
    .expect("the Counter TP-2 query encodes");
    let proof = counter_refutation(&expected_query);
    let solver = format!("cat >/dev/null; printf '%s\\n' 'unsat' '({proof})'");

    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let result = run_and_settle_temporal_smt_proof(
        &request,
        SmtProofBasis::BoundedComplete { depth: 3 },
        Path::new("/bin/sh"),
        &[
            OsString::from("-c"),
            OsString::from(solver),
            OsString::from("fake-cvc5"),
            OsString::from("--dump-proofs"),
            OsString::from("--proof-format-mode=alethe"),
        ],
        None,
        ProcessLimits {
            input_bytes: NonZeroUsize::new(1 << 20).expect("positive input limit"),
            wall_clock: Duration::from_secs(2),
            output_bytes: NonZeroUsize::new(1 << 20).expect("positive output limit"),
            memory_bytes: None,
        },
        &CertificateCheckLimits::default(),
        &cancel,
    )
    .expect("CG's temporal runner returns typed solver evidence");
    let TemporalSmtProofResult::Settled(cg_settlement) = result else {
        panic!("the solver answered unsat: {result:?}");
    };
    assert_eq!(cg_settlement.queries[0].query_bytes(), expected_query);
    assert!(cg_settlement.queries[0].proof_bytes().is_some());
    let backend = BackendId::new("en-1");

    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let candidates = registry.candidates_for_evidence(
        Capability::TemporalSatisfaction,
        &fsl_route::ItemEvidence::Absent,
        Some(&backend),
    );
    let fsl_route::CandidateOutcome::Candidates(set) = &candidates else {
        panic!("the temporal satisfaction item has an engine candidate");
    };
    let source = crate::counter::unit_text("")
        + &crate::counter::clause_text("Bounded", "", "always[0,3] holds(c.value <= 3)")
        + &crate::counter::clause_text("BoundedOther", "", "always[0,3] holds(c.value >= 1)");
    let source = source.replace(
        "filament.temporal.infinite-trace/v1",
        "filament.temporal.event-position.false-extension/v1",
    );
    let claim_item = || ClaimItem {
        request_index: RequestIndex::new(0),
        claim: claim.clone(),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: set.candidates().to_vec(),
        options: ItemOptions {
            required: true,
            ..ItemOptions::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem::default())),
    };
    let bound_request = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &claim_item(),
        backend.clone(),
        request,
        &root.exec(),
    )
    .expect("bounded request identity")
    .expect("the proof request is bound to the exact temporal claim");
    let request_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&request_limits);
    let evidence = |output_admission: &mut fsl_foundation::budget::OutputAdmission| {
        fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Ok(&cg_settlement.outcome),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict: fsl_replay::CrossCheckVerdict::Refuted,
            })],
            &CertificateCheckLimits::default(),
            output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds")
    };
    let second_node = &package.checked().temporal_clauses()[1];
    let second_item = || ClaimItem {
        request_index: RequestIndex::new(1),
        claim: fsl_replay::node_occurrence(second_node),
        kind: Capability::TemporalSatisfaction,
        extent: ExtentClassification::Bounded,
        backend: Some(backend.clone()),
        candidates: set.candidates().to_vec(),
        options: ItemOptions {
            required: true,
            ..ItemOptions::default()
        },
        form: Some(ItemForm::Temporal(TemporalItem::default())),
    };
    let second_clause_node = &package.checked().temporal_clauses()[1];
    let second_letters = crate::counter::Letters {
        atom: |value| Some(value >= 1),
    };
    let second_temporal_clock_selections = fsl_replay::spine::request_model_selections(&package)
        .expect("the model temporal declarations have valid clock selections");
    let second_claim = fsl_replay::node_occurrence(second_clause_node);
    let mut second_request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause: second_clause_node.clause(),
            letters: &second_letters,
        },
        Some(&second_claim),
    );
    second_request.temporal_clock_selections = &second_temporal_clock_selections;
    let second_bound_request = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &second_item(),
        backend.clone(),
        second_request,
        &root.exec(),
    )
    .expect("bounded second request identity")
    .expect("the second proof request is bound to its temporal claim");
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &world.documents.packages,
        snapshots: &world.documents.snapshots,
        initial: world.initial.clone(),
        universes: bound_request
            .certificate_request()
            .subject
            .binding
            .universes
            .clone(),
    };
    let make_run = || AnalyzeRun {
        source_observation: None,
        selections: &[],
        package: &package,
        binding: binding.clone(),
        provision: SourceProvision::single(package.checker_record().source(), source.as_bytes()),
        items: vec![
            ResolvedItem::Claim(Box::new(ResolvedClaim {
                item: claim_item(),
                claim_name: "Bounded".to_owned(),
                candidates: candidates.clone(),
                subject: SubjectSelection::default_over(&world.documents.snapshots),
                unrouted: false,
            })),
            ResolvedItem::Claim(Box::new(ResolvedClaim {
                item: second_item(),
                claim_name: "BoundedOther".to_owned(),
                candidates: candidates.clone(),
                subject: SubjectSelection::default_over(&world.documents.snapshots),
                unrouted: false,
            })),
        ],
        engines: &engines,
        limits: request_limits,
        certification: Default::default(),
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        invocation: None,
    };
    let duplicated = vec![
        evidence(&mut output_admission),
        evidence(&mut output_admission),
    ];
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            duplicated,
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::DuplicateRequestIndex { request_index }
            )
        ) if request_index == RequestIndex::new(0)
    ));

    let multiple_runs = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Ok(&cg_settlement.outcome),
        vec![
            fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict: fsl_replay::CrossCheckVerdict::Proved,
            }),
            fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict: fsl_replay::CrossCheckVerdict::Refuted,
            }),
        ],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![multiple_runs],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::MultipleCrossCheckRuns { request_index }
            )
        ) if request_index == RequestIndex::new(0)
    ));

    let wrong_tool = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Ok(&cg_settlement.outcome),
        vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "other-solver".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Proved,
        })],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![wrong_tool],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::UnexpectedCrossCheckTool {
                    request_index,
                    tool,
                }
            )
        ) if request_index == RequestIndex::new(0) && tool == "other-solver"
    ));

    let mut unknown_item = claim_item();
    unknown_item.request_index = RequestIndex::new(99);
    let unknown_letters = crate::counter::Letters {
        atom: |value| Some(value <= 3),
    };
    let mut unknown_request = world.request_in(
        &package,
        ModelCheckItem::Clause {
            clause: clause_node.clause(),
            letters: &unknown_letters,
        },
        Some(&claim),
    );
    unknown_request.temporal_clock_selections = &temporal_clock_selections;
    let unknown_bound = fsl_analyze::model_check::smt::BoundSmtProofRequest::new(
        &unknown_item,
        backend.clone(),
        unknown_request,
        &root.exec(),
    )
    .expect("bounded unknown request identity")
    .expect("the unknown item still binds to its checked temporal claim");
    let unknown_evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &unknown_bound,
        Err(fsl_analyze::model_check::smt::SolverStatus::Unknown),
        Vec::new(),
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![unknown_evidence],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::UnknownRequestIndex { request_index }
            )
        ) if request_index == RequestIndex::new(99)
    ));

    let non_temporal_item = || ClaimItem {
        kind: Capability::ValueValidity,
        form: None,
        candidates: Vec::new(),
        ..claim_item()
    };
    let non_temporal_run = || AnalyzeRun {
        source_observation: None,
        selections: &[],
        package: &package,
        binding: binding.clone(),
        provision: SourceProvision::single(package.checker_record().source(), source.as_bytes()),
        items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
            item: non_temporal_item(),
            claim_name: "Bounded".to_owned(),
            candidates: candidates.clone(),
            subject: SubjectSelection::default_over(&world.documents.snapshots),
            unrouted: false,
        }))],
        engines: &engines,
        limits: request_limits,
        certification: Default::default(),
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        invocation: None,
    };
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            non_temporal_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence(&mut output_admission)],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::NotTemporalRequest { request_index }
            )
        ) if request_index == RequestIndex::new(0)
    ));
    let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        vec![evidence(&mut output_admission)],
    )
    .expect("the full FR-621 writer settles the SMT evidence");
    assert_item_round_trip(&settled, 0);
    let serialized = settled_bytes(&settled);
    let document: serde_json::Value =
        serde_json::from_slice(&serialized).expect("the serialized document parses");
    assert_eq!(document["format"], "filament-outcome/1");
    assert_eq!(document["items"][0]["record"]["result"], "proved");
    // FR-290-AC-16: a certified proof stands whatever Z3 says, and the
    // settled item records Z3's verdict beside it.
    assert_eq!(
        document["items"][0]["record"]["cross_check"],
        serde_json::json!({"tool": "z3", "verdict": "refuted"})
    );
    assert_eq!(document["items"][0]["certificate"]["checker"], "smt-proof");
    assert_eq!(document["items"][0]["certificate"]["accepted"], true);

    for verdict in [
        fsl_replay::CrossCheckVerdict::Proved,
        fsl_replay::CrossCheckVerdict::Inconclusive,
    ] {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Ok(&cg_settlement.outcome),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })],
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds");
        let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence],
        )
        .expect("certified proof settles beside each Z3 verdict");
        assert_item_round_trip(&settled, 0);
        let serialized = settled_bytes(&settled);
        let document: serde_json::Value =
            serde_json::from_slice(&serialized).expect("the serialized document parses");
        let expected_verdict = match verdict {
            fsl_replay::CrossCheckVerdict::Proved => "proved",
            fsl_replay::CrossCheckVerdict::Inconclusive => "inconclusive",
            fsl_replay::CrossCheckVerdict::Refuted => unreachable!(),
        };
        assert_eq!(document["items"][0]["record"]["result"], "proved");
        assert_eq!(
            document["items"][0]["record"]["cross_check"]["verdict"],
            expected_verdict
        );
        assert_eq!(document["items"][0]["certificate"]["accepted"], true);
    }

    let uncertified_outcome = SmtProofOutcome {
        basis: SmtProofBasis::BoundedComplete { depth: 3 },
        certificate: None,
    };
    for (verdict, expected_result) in [
        (fsl_replay::CrossCheckVerdict::Proved, "proved"),
        (fsl_replay::CrossCheckVerdict::Refuted, "inconclusive"),
    ] {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Ok(&uncertified_outcome),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })],
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds");
        let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence],
        )
        .expect("FSL derives the uncertified SMT proof then applies the AC-16 table");
        assert_item_round_trip(&settled, 0);
        if verdict == fsl_replay::CrossCheckVerdict::Proved {
            assert_eq!(
                settled.records[0].value(),
                &TerminalValue::Proved {
                    basis: fsl_replay::ProofBasis::BoundedComplete { depth: 3 },
                    certification: Certification::Uncertified,
                }
            );
        } else {
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CrossCheckDisagreement {
                        primary: fsl_replay::CrossCheckVerdict::Proved,
                        cross_check: fsl_replay::CrossCheckVerdict::Refuted,
                        ..
                    }
                )
            ));
        }
        let serialized = settled_bytes(&settled);
        let document: serde_json::Value =
            serde_json::from_slice(&serialized).expect("the serialized document parses");
        assert_eq!(document["items"][0]["record"]["result"], expected_result);
        if verdict == fsl_replay::CrossCheckVerdict::Proved {
            assert_eq!(
                document["items"][0]["record"]["certification"],
                "uncertified"
            );
        } else {
            assert_eq!(
                document["items"][0]["record"]["cause"]["kind"],
                "cross-check-disagreement"
            );
        }
    }

    for (verdict, expected_result) in [
        (fsl_replay::CrossCheckVerdict::Proved, "inconclusive"),
        (fsl_replay::CrossCheckVerdict::Refuted, "refuted"),
    ] {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &second_bound_request,
            Err(fsl_analyze::model_check::smt::SolverStatus::Sat),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })],
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds");
        let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence],
        )
        .expect("the FSL refutation settles through the AC-16 table");
        assert_item_round_trip(&settled, 1);
        let mut base_run =
            crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
                make_run(),
                &mut crate::analyze_cli_support::Fr290,
                &cancel,
                Vec::new(),
            )
            .expect("the base FSL records settle without SMT outcomes");
        let expected_record = base_run
            .records
            .remove(1)
            .with_cross_check(fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            }))
            .expect("the base FSL record has an AC-16 row");
        assert_eq!(settled.records[1].value(), expected_record.value());
        assert_eq!(settled.records[1].label(), expected_record.label());
        assert_eq!(
            settled.records[1].cross_check(),
            expected_record.cross_check()
        );
        let serialized = settled_bytes(&settled);
        let document: serde_json::Value =
            serde_json::from_slice(&serialized).expect("the serialized document parses");
        assert_eq!(
            document["items"][1]["record"]["result"], expected_result,
            "item record: {}",
            document["items"][1]["record"]
        );
        if verdict == fsl_replay::CrossCheckVerdict::Proved {
            assert_eq!(
                document["items"][1]["record"]["cause"]["kind"],
                "cross-check-disagreement"
            );
        } else {
            assert!(document["items"][1]["record"].get("cross_check").is_none());
        }
    }

    let sat_without_replay = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Err(fsl_analyze::model_check::smt::SolverStatus::Sat),
        vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Proved,
        })],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![sat_without_replay],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::NonProofPrimaryMismatch {
                    status: fsl_analyze::model_check::smt::SolverStatus::Sat,
                    ..
                }
            )
        )
    ));

    let missing_tool = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Err(fsl_analyze::model_check::smt::SolverStatus::MissingTool),
        vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Proved,
        })],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![missing_tool],
        ),
        Err(
            fsl_analyze::analyze::document::AnalyzeDocumentError::TemporalSmtOutcome(
                TemporalSmtOutcomeRefusal::NonProofCrossCheckRefused {
                    status: fsl_analyze::model_check::smt::SolverStatus::MissingTool,
                    refusal: fsl_replay::CrossCheckRefusal::NotAnSmtProof,
                    ..
                }
            )
        )
    ));

    // FR-290-AC-16: NonProof(Unknown) becomes an FSL-owned
    // SolverInconclusive primary at the production writer.
    for verdict in [
        fsl_replay::CrossCheckVerdict::Proved,
        fsl_replay::CrossCheckVerdict::Refuted,
        fsl_replay::CrossCheckVerdict::Inconclusive,
    ] {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Err(fsl_analyze::model_check::smt::SolverStatus::Unknown),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })],
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds");
        let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence],
        )
        .expect("NonProof(Unknown) settles through the FR-621 writer");
        assert_item_round_trip(&settled, 0);
        if verdict == fsl_replay::CrossCheckVerdict::Inconclusive {
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::SolverInconclusive { .. }
                )
            ));
        } else {
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CrossCheckDisagreement {
                        primary: fsl_replay::CrossCheckVerdict::Inconclusive,
                        ..
                    }
                )
            ));
        }
        let item = &settled.items()[0];
        assert_eq!(item["record"]["result"], "inconclusive");
        if verdict == fsl_replay::CrossCheckVerdict::Inconclusive {
            assert_eq!(item["record"]["cause"]["kind"], "solver-inconclusive");
            assert!(item["record"].get("cross_check").is_none());
        } else {
            assert_eq!(item["record"]["cause"]["kind"], "cross-check-disagreement");
            assert_eq!(item["record"]["cause"]["primary"], "inconclusive");
        }
    }

    // FR-290-AC-16: reaching the memory ceiling is an FSL-owned
    // SolverInconclusive primary, so the same Z3 table applies.
    for verdict in [
        fsl_replay::CrossCheckVerdict::Proved,
        fsl_replay::CrossCheckVerdict::Refuted,
        fsl_replay::CrossCheckVerdict::Inconclusive,
    ] {
        let evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
            &bound_request,
            Err(fsl_replay::SolverStatus::StoppedAtMemoryLimit),
            vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            })],
            &CertificateCheckLimits::default(),
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the fixture native construction succeeds");
        let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
            make_run(),
            &mut crate::analyze_cli_support::Fr290,
            &cancel,
            vec![evidence],
        )
        .expect("StoppedAtMemoryLimit maps to SolverInconclusive at the FR-621 writer");
        assert_item_round_trip(&settled, 0);
        if verdict == fsl_replay::CrossCheckVerdict::Inconclusive {
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::SolverInconclusive { .. }
                )
            ));
            assert!(settled.items()[0]["record"].get("cross_check").is_none());
            assert_eq!(
                settled.items()[0]["record"]["cause"]["kind"],
                "solver-inconclusive"
            );
        } else {
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::CrossCheckDisagreement {
                        primary: fsl_replay::CrossCheckVerdict::Inconclusive,
                        ..
                    }
                )
            ));
            assert_eq!(
                settled.items()[0]["record"]["cause"]["kind"],
                "cross-check-disagreement"
            );
            assert_eq!(
                settled.items()[0]["record"]["cause"]["primary"],
                "inconclusive"
            );
            let expected_cross_check = match verdict {
                fsl_replay::CrossCheckVerdict::Proved => "proved",
                fsl_replay::CrossCheckVerdict::Refuted => "refuted",
                fsl_replay::CrossCheckVerdict::Inconclusive => {
                    unreachable!("the disagreement branch excludes inconclusive Z3")
                }
            };
            assert_eq!(
                settled.items()[0]["record"]["cause"]["cross_check"],
                expected_cross_check
            );
        }
    }

    let inconclusive_absent = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Err(fsl_analyze::model_check::smt::SolverStatus::Unknown),
        Vec::new(),
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    let settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        vec![inconclusive_absent],
    )
    .expect("NonProof(Unknown) keeps the FR-290 absent warning");
    assert_item_round_trip(&settled, 0);
    assert_eq!(
        settled.items()[0]["record"]["warnings"],
        serde_json::json!([{"code": "cross-check-absent", "tool": "z3"}])
    );

    for verdict in [
        fsl_replay::CrossCheckVerdict::Proved,
        fsl_replay::CrossCheckVerdict::Refuted,
    ] {
        let record = TerminalRecord::proved_by_provider(
            RequestIndex::new(0),
            backend.clone(),
            Certification::Uncertified,
        );
        let mut record = record
            .with_cross_check(fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
                tool: "z3".to_owned(),
                verdict,
            }))
            .expect("the uncertified FSL terminal has an AC-16 row");
        let document = OutcomeDocument::settled(
            Operation::Analyze,
            Some(OutcomeStage::S4),
            vec![
                OutcomeItem::from_terminal_using(&mut record, &mut output_admission)
                    .expect("bounded terminal projection"),
            ],
        )
        .with_empty_analyze_members();
        let serialized = document
            .to_bytes()
            .expect("the uncertified FR-290 row serializes");
        let read_back = fsl_replay::read_outcome_document(&serialized)
            .expect("the uncertified FR-290 row reads back strictly");
        let item = &read_back.items()[0];
        assert_eq!(
            item["result"],
            if verdict == fsl_replay::CrossCheckVerdict::Proved {
                "proved"
            } else {
                "inconclusive"
            }
        );
        if verdict == fsl_replay::CrossCheckVerdict::Proved {
            assert_eq!(item["certification"], "uncertified");
        } else {
            assert_eq!(item["cause"]["kind"], "cross-check-disagreement");
        }
    }

    let absent_evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Ok(&cg_settlement.outcome),
        Vec::new(),
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    let absent_evidence = vec![absent_evidence];
    let mut settled = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        absent_evidence,
    )
    .expect("the full FR-621 writer settles the absent Z3 handoff");
    assert_item_round_trip(&settled, 0);
    let serialized = settled_bytes(&settled);
    let document: serde_json::Value =
        serde_json::from_slice(&serialized).expect("the serialized document parses");
    assert_eq!(document["items"][0]["record"]["result"], "proved");
    assert_eq!(
        document["items"][0]["record"]["warnings"],
        serde_json::json!([{"code": "cross-check-absent", "tool": "z3"}])
    );
    assert!(document["items"][0]["record"].get("cross_check").is_none());
    let read = fsl_replay::read_outcome_document(&serialized)
        .expect("the writer's outcome reads back strictly");
    assert_eq!(
        read.items()[0]["record"]["warnings"],
        serde_json::json!([{"code": "cross-check-absent", "tool": "z3"}])
    );
    assert_eq!(read.items()[0], settled.items()[0]);
    let items_ptr = settled.items().as_ptr();
    let items = settled.take_items();
    assert_eq!(items_ptr, items.as_ptr());
    assert!(settled.items().is_empty());
    assert_eq!(read.items()[0], items[0]);
    for malformed in [
        serde_json::json!(42),
        serde_json::json!({}),
        serde_json::json!({"items": null}),
    ] {
        settled.document = malformed;
        assert!(matches!(
            settled.bind_run(b"{}"),
            Err(fsl_analyze::analyze::document::AnalyzeDocumentError::Fault)
        ));
    }

    let mut foreign_query = expected_query.clone();
    foreign_query.push(b' ');
    let rejected_outcome = SmtProofOutcome {
        basis: SmtProofBasis::BoundedComplete { depth: 3 },
        certificate: Some(fsl_replay::SmtProofCertificate::BoundedComplete {
            format: fsl_replay::ProofFormat::Alethe,
            unrolling: fsl_replay::RefutedQuery {
                query: foreign_query,
                proof: proof.into_bytes(),
            },
        }),
    };
    let rejected_evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Ok(&rejected_outcome),
        vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Refuted,
        })],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    let rejected = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        vec![rejected_evidence],
    )
    .expect("the rejected certificate remains the terminal cause");
    assert!(matches!(
        rejected.records[0].value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
            rule: fsl_replay::CertificateRule::QueryMismatch,
            at: fsl_replay::CertificateLocus::Query {
                part: fsl_replay::QueryPart::Unrolling,
            },
        })
    ));
    assert_eq!(
        rejected.records[0].cross_check(),
        Some(&fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Refuted,
        })
    );
    assert_item_round_trip(&rejected, 0);
    let serialized = settled_bytes(&rejected);
    let document: serde_json::Value =
        serde_json::from_slice(&serialized).expect("the serialized document parses");
    let item = &document["items"][0];
    assert_eq!(item["record"]["result"], "inconclusive");
    assert_eq!(item["record"]["cause"]["kind"], "certificate-rejected");
    assert_eq!(item["record"]["cause"]["rule"], "query-mismatch");
    assert_eq!(item["record"]["cause"]["at"], "unrolling");
    assert!(item["record"].get("cross_check").is_none());
    assert_eq!(
        item["notes"],
        serde_json::json!([{
            "code": "smt-cross-check-disagreement",
            "details": {
                "tool": "z3",
                "primary": "proved",
                "cross_check": "refuted",
            }
        }])
    );

    let agreement_evidence = fsl_analyze::model_check::smt::temporal_smt_outcome_evidence(
        &bound_request,
        Ok(&rejected_outcome),
        vec![fsl_replay::CrossCheckRun::Ran(fsl_replay::CrossCheck {
            tool: "z3".to_owned(),
            verdict: fsl_replay::CrossCheckVerdict::Proved,
        })],
        &CertificateCheckLimits::default(),
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    let agreement = crate::analyze_cli_support::settle_run_with_temporal_smt_outcomes_for_test(
        make_run(),
        &mut crate::analyze_cli_support::Fr290,
        &cancel,
        vec![agreement_evidence],
    )
    .expect("the certificate rejection remains terminal when solver verdicts agree");
    assert!(matches!(
        agreement.records[0].value(),
        TerminalValue::Inconclusive(fsl_replay::InconclusiveCause::CertificateRejected {
            rule: fsl_replay::CertificateRule::QueryMismatch,
            ..
        })
    ));
    assert!(agreement.items()[0].get("notes").is_none());
}
