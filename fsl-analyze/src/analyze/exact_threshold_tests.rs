// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod threshold_tests {
    use super::*;
    use fsl_replay::{ProbabilityCertificateRejection, TerminalValue};
    use ix_trace_rs::trace;

    #[test]
    fn delay_key_document_failures_preserve_original_denial_cancel_and_allocator() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: exec.bounds().limits(),
        };
        let denied = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                bound: 37,
                actual: 41,
            })),
            subject,
            &exec,
        );
        assert!(matches!(
            denied,
            EngineReport::Refused(Refusal::Incomplete(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                value: 37,
                required: Some(ref required),
            })) if required == &filament_exact::Integer::from(41_u64)
        ));
        let cancelled = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline,
            ))),
            subject,
            &exec,
        );
        let EngineReport::Exact(cancelled) = cancelled else {
            panic!("a settled cancel");
        };
        let ExactReport::Settled(cancelled) = *cancelled else {
            panic!("a settled cancel");
        };
        assert!(matches!(
            cancelled.value().incomplete_cause(),
            Some(IncompleteCause::Cancelled {
                source: filament_exact::CancelCause::Deadline
            })
        ));
        let allocation = build_refusal(
            ProductRefusal::Document(Box::new(ProbabilityDocumentError::KeyEncoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: 19 },
            ))),
            subject,
            &exec,
        );
        assert!(matches!(
            allocation,
            EngineReport::Refused(Refusal::Allocation {
                requested: 19,
                location: None,
            })
        ));
    }

    /// New timed metadata members retain their native malformed-member locus
    /// through engine settlement, with no exact value or refutation token.
    #[trace("FSpec-FR-331-AC-46", "FR-338-AC-12", "FR-920-AC-7")]
    #[test]
    fn reset_metadata_rejections_retain_the_closed_native_member() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: request_limits.subject.emit.output_bytes,
            },
        );

        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: exec.bounds().limits(),
        };
        for (name, member) in [
            ("reading", fsl_replay::CertificateMember::Reading),
            ("anchors", fsl_replay::CertificateMember::Anchors),
            ("scope", fsl_replay::CertificateMember::Scope),
        ] {
            let report = checked_report(
                Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::Malformed,
                        at: ProbabilityCertificateLocus::Member(name),
                    },
                )),
                ExactProbabilityCertificate { values: Vec::new() },
                None,
                None,
                subject,
                &exec,
            );
            let EngineReport::Exact(report) = report else {
                panic!("{name} must retain a typed certificate rejection");
            };
            let (terminal, evidence, counterexample) = (*report)
                .settle(
                    RequestIndex::new(0),
                    BackendId::new("en-5"),
                    &mut output_owner,
                )
                .expect("the declared request owner admits the original terminal");
            let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
                terminal.value()
            else {
                panic!("{name}: the actual rejection remains inconclusive");
            };
            assert_eq!(*rule, CertificateRule::Malformed, "{name}");
            assert!(
                matches!(at.as_locus(), CertificateLocus::CertificateMember(actual) if *actual == member),
                "{name}"
            );
            assert!(terminal.exact_certificate_document().is_none());
            assert!(evidence.is_none() && counterexample.is_none());
        }
    }

    #[trace("TC-1197", "FR-201-AC-6", "FR-203-AC-3")]
    #[test]
    fn threshold_rejection_retains_its_rule_and_complete_product_key() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: request_limits.subject.emit.output_bytes,
            },
        );

        let key = fsl_replay::model_state_product_key(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .expect("the key encodes");
        let (terminal, evidence, counterexample) = ExactReport::Rejected {
            rule: CertificateRule::ThresholdMissed,
            at: CertificateLocus::ProbabilityProductState(key.clone()),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            terminal.value()
        else {
            panic!("the original product-key rejection remains inconclusive");
        };
        assert_eq!(*rule, CertificateRule::ThresholdMissed);
        let CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
            panic!("the rejection retains its complete original product state");
        };
        assert_eq!(actual.as_bytes(), key.as_bytes());
        assert!(evidence.is_none());
        assert!(counterexample.is_none());
    }
    #[trace("FSpec-FR-331-AC-87")]
    #[test]
    fn exact_certificate_retention_denial_preserves_the_original_rejection() {
        let mut request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        request_limits.subject.emit.output_bytes = 0;
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: request_limits.subject.emit.output_bytes,
            },
        );
        let key = fsl_replay::model_state_product_key(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .expect("the original complete key encodes");
        let original_bytes = key.as_bytes().as_ptr();
        let original_length = key.as_bytes().len();
        let result = ExactReport::Rejected {
            rule: CertificateRule::ThresholdMissed,
            at: CertificateLocus::ProbabilityProductState(key),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        );
        let Err(super::super::AnalyzeRefusal::CertificateRetention { rejection, failure }) = result
        else {
            panic!("zero output allowance must retain the original rejected source");
        };
        assert_eq!(rejection.rule, CertificateRule::ThresholdMissed);
        let CertificateLocus::ProbabilityProductState(returned) = rejection.at else {
            panic!("the complete original product key remains the rejection locus");
        };
        assert_eq!(returned.as_bytes().as_ptr(), original_bytes);
        assert_eq!(returned.as_bytes().len(), original_length);
        assert!(matches!(
            failure,
            fsl_foundation::budget::OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested,
            } if requested > 0
        ));
    }

    #[trace("FR-203-AC-11")]
    #[test]
    fn an_engine_proved_assertion_without_checker_acceptance_fails_invariant() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: request_limits.subject.emit.output_bytes,
            },
        );

        let check = ExactProbabilityCertificateCheck::Rejected(ProbabilityCertificateRejection {
            rule: ProbabilityCertificateRule::InequalityFails,
            at: ProbabilityCertificateLocus::Member("values"),
        });
        let (terminal, evidence, counterexample) = ExactReport::Proved {
            backend_basis: None,
            check,
            extremum: None,
            binding: None,
            evidence: None,
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        assert!(matches!(terminal.value(), TerminalValue::Failed));
        assert!(
            matches!(terminal.diagnostic(), Some(actual) if actual.code() == BROKEN.code() && actual.cause() == BROKEN.cause())
        );
        assert!(terminal.exact_certificate_document().is_none());
        assert!(evidence.is_none() && counterexample.is_none());
    }

    fn is_fault(report: &EngineReport) -> bool {
        matches!(report, EngineReport::Refused(Refusal::Failed(code)) if *code == BROKEN)
    }

    fn is_not_yet(report: &EngineReport) -> bool {
        matches!(report, EngineReport::Refused(Refusal::Unsupported(code)) if *code == NOT_YET)
    }

    #[trace("FR-281-AC-11")]
    #[test]
    fn not_yet_keeps_the_typed_reason_from_its_caller() {
        let reason = CatalogCode::new("unsupported_construct", "specific-unbuilt-form");
        let report = not_yet(reason);
        assert!(matches!(
            report,
            EngineReport::Refused(Refusal::Unsupported(found)) if found == reason
        ));
    }

    /// The witness classifier maps an absent value to the broken-invariant
    /// report. This unit test covers the helper directly, not a claim route.
    #[test]
    fn require_witness_rejects_none_as_a_broken_invariant() {
        let report = match require_witness::<()>(None) {
            Ok(()) => panic!("a missing witness cannot be accepted"),
            Err(report) => report,
        };
        assert!(is_fault(&report));
        assert!(!is_not_yet(&report));
    }

    /// QSL-2850 FR-281 "Engine refusals": a swallowed identity, binding or
    /// schedule error settles as its own outcome (a stopped expansion or a
    /// cancel is a limit, a graph the claim was never bound to is a fault),
    /// never as `not-yet-implemented`.
    #[trace("TC-763", "FR-281-AC-11", "FR-621-AC-37", "FR-621-AC-10")]
    #[test]
    fn swallowed_exact_errors_settle_as_their_own_outcome() {
        let root = crate::test_context::TestRoot::new();
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: exec.bounds().limits(),
        };
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let stop = fsl_eval::simulation::ExpansionStop {
            allocation_requested: None,
            cause: filament_semantic_value::catalog::CatalogCode::new(
                "resource_exhausted",
                "insufficient-next-charge",
            ),
            limit: Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates),
            kernel: None,
        };
        let stopped = document_failure(
            schedule_failure(fsl_replay::ProductActionError::Stopped(stop)),
            subject,
            &exec,
        );
        assert!(
            matches!(&stopped, EngineReport::Exact(report) if matches!(**report, ExactReport::Settled(_))),
            "a stopped expansion keeps its budget"
        );
        let mut accounting: accounting::Capture =
            fsl_replay::outcome::accounting::AccountingRecord::new(
                RequestIndex::new(17),
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
        accounting::limit(
            &mut accounting,
            ModelCheckLimit::MaxCandidates,
            subject.expansion.max_candidates,
        );
        accounting::stopped(&mut accounting, &stopped);
        assert_eq!(
            serde_json::to_value(accounting.expect("a genuine finite expansion stop"))
                .expect("accounting serializes"),
            serde_json::json!({
                "request_index": 17,
                "settled_by": "result",
                "limits": {"max_candidates": 1},
                "reached": ["max_candidates"]
            }),
        );
        for unwritable in [
            fsl_replay::ProductActionError::Schedule,
            fsl_replay::ProductActionError::Canonical,
        ] {
            assert!(is_fault(&document_failure(
                schedule_failure(unwritable),
                subject,
                &exec,
            )));
        }
        assert!(is_fault(&graph_failure_at_claim(
            ExactProbabilityGraphError::ClaimNotBound,
            &limits,
            subject,
            None,
            &exec,
        )));
        let cancelled = graph_failure_at_claim(
            ExactProbabilityGraphError::Cancelled(filament_exact::CancelCause::Requested),
            &limits,
            subject,
            None,
            &exec,
        );
        assert!(!is_not_yet(&cancelled) && !is_fault(&cancelled));
        assert!(matches!(
            graph_failure_at_claim(
                ExactProbabilityGraphError::RequiresBound,
                &limits,
                subject,
                None,
                &exec,
            ),
            EngineReport::Refused(Refusal::RequiresBound)
        ));
        assert!(is_fault(&document_failure(
            ProbabilityDocumentError::UndefinedPredicate(
                fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            ),
            subject,
            &exec,
        )));
    }

    #[trace("FR-203-AC-11")]
    #[test]
    fn an_inequality_rejection_settles_inconclusive_at_the_same_complete_key() {
        let request_limits =
            super::super::AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: request_limits.subject.emit.output_bytes,
            },
        );

        let key = fsl_replay::model_state_product_key(
            None,
            include_bytes!(
                "../../../tools/fsl-probability-check/tests/fixtures/link.model-key-0.json"
            ),
        )
        .unwrap();
        let (terminal, evidence, counterexample) = ExactReport::Rejected {
            rule: CertificateRule::InequalityFails,
            at: CertificateLocus::ProbabilityProductState(key.clone()),
        }
        .settle(
            RequestIndex::new(0),
            BackendId::new("en-5"),
            &mut output_owner,
        )
        .expect("the declared request owner admits the original terminal");
        let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
            terminal.value()
        else {
            panic!("the original product-key rejection remains inconclusive");
        };
        assert_eq!(*rule, CertificateRule::InequalityFails);
        let CertificateLocus::ProbabilityProductState(actual) = at.as_locus() else {
            panic!("the rejection retains its complete original product state");
        };
        assert_eq!(actual.as_bytes(), key.as_bytes());
        assert!(terminal.exact_certificate_document().is_none());
        assert!(evidence.is_none() && counterexample.is_none());
    }
}
