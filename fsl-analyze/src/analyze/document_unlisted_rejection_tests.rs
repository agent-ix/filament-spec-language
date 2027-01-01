// SPDX-License-Identifier: AGPL-3.0-or-later
#[cfg(test)]
mod unlisted_rejection_route_tests {
    use super::*;
    use fsl_replay::{CertificateLocus, CertificateRule, InconclusiveCause, QueryPart};
    use ix_trace_rs::trace;

    fn run_with_rejection(
        operation: fsl_replay::Operation,
        rule: CertificateRule,
        at: CertificateLocus,
    ) -> Result<SettledRun, AnalyzeDocumentError> {
        let limits = AnalyzeLimits::published(super::super::DeadlineSupply::Unbounded);
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let record = TerminalRecord::inconclusive(
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("backend"),
            InconclusiveCause::CertificateRejected {
                rule,
                at: fsl_replay::SharedCertificateLocus::try_new(at, exec.bounds(), exec.builder())
                    .expect("the fixture bounds admit the authored locus"),
            },
        );
        write_run(
            SettledParts {
                output_admission,
                recording_settlements: Vec::new(),
                shared_recording_outputs: BTreeMap::new(),
                records: vec![record],
                diagnostic_items: Vec::new(),
                counterexamples: Vec::new(),
                details: Vec::new(),
                diagnostics: Vec::new(),
                item_diagnostics: BTreeMap::new(),
                precomputed_outcomes: BTreeMap::new(),
                protocol_conformance: BTreeMap::new(),
                graphs: super::super::DocumentGraphs::default().into(),
            },
            BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            Vec::new(),
            std::iter::empty(),
            operation,
            &limits,
            None,
            None,
            Some(&exec),
        )
    }

    /// FR-338-AC-13: the analyze and prove FR-621 route must fault before it
    /// exposes an unlisted rejection's record, inconclusive exit code, or
    /// incomplete aggregate. A listed neighbor remains an ordinary
    /// inconclusive item, with matching record, exit code and aggregate.
    #[trace("TC-1197", "FR-338-AC-13")]
    #[test]
    fn analyze_and_prove_fault_instead_of_publishing_unlisted_rejection() {
        let query_base = || CertificateLocus::Query {
            part: QueryPart::Base,
        };
        for operation in [fsl_replay::Operation::Analyze, fsl_replay::Operation::Prove] {
            let fault = run_with_rejection(operation, CertificateRule::BadState, query_base());
            assert!(
                matches!(fault, Err(AnalyzeDocumentError::Fault)),
                "{operation:?} must propagate the internal fault before producing an FR-621 record, exit code or aggregate"
            );

            let mut listed =
                run_with_rejection(operation, CertificateRule::NotRefutation, query_base())
                    .expect("the listed neighbor remains a result");
            assert_eq!(listed.category, Category::Inconclusive);
            assert_eq!(listed.exit_code, Category::Inconclusive.exit_code());
            assert_eq!(listed.document["category"], "inconclusive");
            assert_eq!(listed.items()[0]["record"]["result"], "inconclusive");
            assert_eq!(listed.document["aggregate"]["status"], "incomplete");
            let item_storage = listed.document["items"].as_array().unwrap().as_ptr();
            assert_eq!(listed.items().as_ptr(), item_storage);
            let items = listed.take_items();
            assert_eq!(items.as_ptr(), item_storage);
            assert!(listed.items().is_empty());
            for malformed in [json!(42), json!({}), json!({"items": null})] {
                listed.document = malformed;
                assert!(matches!(
                    listed.bind_run(b"{}"),
                    Err(AnalyzeDocumentError::Fault)
                ));
            }
        }
    }
}
