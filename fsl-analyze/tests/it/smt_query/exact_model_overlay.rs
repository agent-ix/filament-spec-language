// SPDX-License-Identifier: AGPL-3.0-or-later
//! A document overlay can settle a bounded proof only for a legacy SMT item.

use filament_checked::model::capability::Capability;
use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    AnalyzeDocumentError, AnalyzeRun, ResolvedClaim, ResolvedItem, SubjectSelection,
    TemporalSmtOutcomeRefusal,
};
use fsl_analyze::analyze::{
    AnalyzeLimits, ClaimItem, DeadlineSupply, Engines, ItemForm, ItemOptions, SourceProvision,
    SubjectBinding, TemporalItem,
};
use fsl_analyze::model_check::smt::{temporal_smt_outcome_evidence, BoundSmtProofRequest};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CertificateCheckLimits, CertificateRequest, Certification, CheckItem, CheckedSubject,
    IncompleteCause, ModelCheckLimit, ProofBasis, SmtEncodingLimits, SmtProofBasis,
    SmtProofOutcome, SmtQueryKind, SubjectPackage, TerminalValue,
};
use fsl_route::{request::ExtentClassification, CandidateOutcome, ItemEvidence, Registry};
use ix_trace_rs::trace;

use crate::analyze_cli_support::{
    output_admission_for_limits, settle_run_with_temporal_smt_outcomes_for_test, Fr290,
};
use crate::counter::CounterStarts as _;

use super::exact_model_linked::decimal_counter_inputs;
use super::exact_model_parity::rational_state_inputs;
use super::{ModelDocuments, CONTRACT};

#[trace("FR-315-AC-68", "FR-290-AC-16", "FSpec-FR-837-AC-5")]
#[test]
fn exact_model_overlay_requires_legacy_preparation_even_when_en1_is_selected() {
    for family in [None, Some("a Decimal"), Some("a Rational")] {
        let (documents, initial) = match family {
            Some("a Decimal") => decimal_counter_inputs(),
            Some("a Rational") => rational_state_inputs(2),
            _ => {
                let mut documents = ModelDocuments::new(crate::counter::document(false));
                let initial = vec![documents.start("s0", &[("c", 0)])];
                (documents, initial)
            }
        };
        let formula = if family.is_some() {
            "always[0,2] holds(c.rate = c.rate and c.value <= 3)"
        } else {
            "always[0,2] holds(c.value <= 3 and true)"
        };
        let unit = crate::counter::unit_text(CONTRACT).replace(
            "filament.temporal.infinite-trace/v1",
            "filament.temporal.event-position.false-extension/v1",
        ) + &crate::counter::clause_text("Bounded", "", formula);
        let package = crate::counter::package_from_text(&documents.document, &unit);
        let clocks = crate::fill::tcb_01_event_position_selection(&package);
        let backend = BackendId::new("en-1");
        let index = RequestIndex::new(0);
        let engines = Engines::fsl().expect("the native manifests register");
        let mut registry = Registry::new();
        for descriptor in engines.registrations() {
            registry
                .register(descriptor.clone())
                .expect("unique backend");
        }
        let candidates = registry.candidates_for_evidence(
            Capability::TemporalSatisfaction,
            &ItemEvidence::Absent,
            Some(&backend),
        );
        let CandidateOutcome::Candidates(set) = &candidates else {
            panic!("EN-1 is registered")
        };
        let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        let binding = SubjectBinding {
            packages: &documents.packages,
            snapshots: &documents.snapshots,
            initial,
            universe_selectors: Vec::new(),
            universes: crate::counter::universe(&["c"]),
        };
        let item = |tight, encoding| {
            let mut temporal = TemporalItem {
                max_depth: Some(4),
                smt_encoding: Some(encoding),
                ..Default::default()
            };
            if tight {
                temporal.limits.limits.max_states = 1;
            }
            ClaimItem {
                request_index: index,
                claim: fsl_replay::node_occurrence(&package.checked().temporal_clauses()[0]),
                kind: Capability::TemporalSatisfaction,
                extent: ExtentClassification::Bounded,
                backend: Some(backend.clone()),
                candidates: set.candidates().to_vec(),
                options: ItemOptions {
                    required: true,
                    ..Default::default()
                },
                form: Some(ItemForm::Temporal(temporal)),
            }
        };
        let run = |tight, encoding| AnalyzeRun {
            source_observation: None,
            selections: &[],
            package: &package,
            binding: binding.clone(),
            provision: SourceProvision::single(package.checker_record().source(), unit.as_bytes())
                .with_temporal_selections(clocks.clone()),
            items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
                item: item(tight, encoding),
                claim_name: "Bounded".to_owned(),
                candidates: candidates.clone(),
                subject: SubjectSelection::default_over(&documents.snapshots),
                unrouted: false,
            }))],
            engines: &engines,
            limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
        };
        let cancel = Cancel::new();
        let overlay = |tight, encoding| {
            let item = item(tight, encoding);
            let root = limits.route_root(&cancel);
            let mut exec = root.exec();
            let bound = BoundSmtProofRequest::new(
                &item,
                backend.clone(),
                CertificateRequest {
                    subject: CheckedSubject {
                        package: SubjectPackage::Source {
                            package: &package,
                            read: None,
                        },
                        binding: binding.clone(),
                        limits: limits.subject,
                        proof_bounds: Vec::new(),
                        reference_budget: None,
                        expansions: Default::default(),
                    },
                    package_provision: Ok(None),
                    temporal_clock_selections: &clocks,
                    item: CheckItem::Clause { claim: &item.claim },
                    smt_encoding: encoding,
                },
                &exec,
            )
            .expect("the original subject binds")
            .expect("the original item binds");
            let proof = SmtProofOutcome {
                basis: SmtProofBasis::BoundedComplete { depth: 2 },
                certificate: None,
            };
            let evidence = temporal_smt_outcome_evidence(
                &bound,
                Ok(&proof),
                Vec::new(),
                &CertificateCheckLimits::default(),
                &mut output_admission_for_limits(&limits),
                &mut exec,
            )
            .expect("FR-127 accepts the bound proof shape without a certificate");
            settle_run_with_temporal_smt_outcomes_for_test(
                run(tight, encoding),
                &mut Fr290,
                &cancel,
                vec![evidence],
            )
        };
        let encoding = SmtEncodingLimits::default();
        let base = settle_run_with_temporal_smt_outcomes_for_test(
            run(false, encoding),
            &mut Fr290,
            &cancel,
            Vec::new(),
        )
        .expect("ordinary EN-1 admits the same model");
        assert!(
            matches!(base.records[0].value(), TerminalValue::Proved { .. }),
            "{family:?}: {:?}",
            base.records[0]
        );

        if let Some(expected) = family {
            match overlay(false, encoding) {
                Err(AnalyzeDocumentError::TemporalSmtOutcome(
                    TemporalSmtOutcomeRefusal::LegacyBoundedModel {
                        request_index,
                        refusal,
                    },
                )) => {
                    assert_eq!(request_index, index);
                    assert!(
                        matches!(&*refusal, fsl_replay::SmtEncodingRefusal::Refused(fsl_replay::Refusal::FieldSort { field, sort, .. }) if field == "rate" && *sort == expected),
                        "{family:?}: {refusal:?}"
                    );
                }
                Err(error) => panic!("{family:?}: wrong refusal: {error:?}"),
                Ok(settled) => panic!(
                    "{family:?}: exact evidence reached settlement: {:?}",
                    settled.records[0]
                ),
            }
        } else {
            let settled = overlay(false, encoding).expect("the legacy bounded overlay admits");
            assert!(matches!(
                settled.records[0].value(),
                TerminalValue::Proved {
                    basis: ProofBasis::BoundedComplete { depth: 2 },
                    certification: Certification::Uncertified,
                }
            ));
            let native = settle_run_with_temporal_smt_outcomes_for_test(
                run(true, encoding),
                &mut Fr290,
                &cancel,
                Vec::new(),
            )
            .expect("EN-1 settles its own state limit");
            let Some(IncompleteCause::Stopped { stop: native_stop }) =
                native.records[0].value().incomplete_cause()
            else {
                panic!(
                    "expected the original EN-1 state stop: {:?}",
                    native.records[0]
                );
            };
            assert_eq!(
                native_stop.setting,
                Some(ModelCheckLimit::MaxStates.setting())
            );
            assert_eq!(native_stop.bound, Some(1));
            let stopped = overlay(true, encoding).expect("the original native stop is retained");
            let Some(IncompleteCause::Stopped { stop: overlay_stop }) =
                stopped.records[0].value().incomplete_cause()
            else {
                panic!(
                    "expected the retained EN-1 state stop: {:?}",
                    stopped.records[0]
                );
            };
            assert_eq!(overlay_stop, native_stop);

            let original =
                crate::counter::subject(&package, &documents, binding.initial.clone(), &["c"]);
            let script = super::bytes(
                &original,
                package.checked().temporal_clauses()[0].clause(),
                SmtQueryKind::Unrolling { depth: 2 },
            )
            .expect("the legacy query gives an exact script byte count");
            let one_short = u64::try_from(script.len()).expect("fixture script length") - 1;
            let capped = overlay(
                false,
                SmtEncodingLimits {
                    max_script_bytes: one_short,
                    ..encoding
                },
            );
            let Err(AnalyzeDocumentError::Stopped { record, .. }) = capped else {
                panic!("one byte below the original script must stop in FR-315");
            };
            assert_eq!(record.setting, Some("smt_encoding.max_script_bytes"));
            assert_eq!(record.bound, Some(one_short));
            assert_eq!(
                record.needed,
                Some(fsl_foundation::stop_record::StopNeeded {
                    amount: filament_exact::Needed::Exact(one_short + 1),
                    unit: fsl_foundation::stop_record::StopUnit::Bytes,
                })
            );
        }
    }
}
