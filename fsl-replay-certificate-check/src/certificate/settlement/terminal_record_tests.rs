// SPDX-License-Identifier: AGPL-3.0-or-later
//! Terminal records that carry a certificate rejection.

use fsl_replay_base::proof_result::tests::source;
use fsl_replay_base::proof_result::*;
use crate::{CertificateLocus, CertificateRule, ReplayLimits};
use filament_semantic_value::catalog::Category;
use fsl_foundation::RequestIndex;
use ix_trace_rs::trace;

#[trace("TC-522", "FR-127-AC-2", "FR-127-AC-9")]
#[test]
fn certificate_rejections_keep_every_rule_and_complete_typed_locus() {
    use crate::certificate::QueryPart;

    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 90,
            output_bytes: u64::try_from(90 * SharedCertificateLocus::fixture_retained_bytes())
                .expect("the ninety fixture points fit the budget"),
        },
    );
    for rule in [
        CertificateRule::InitialMissing,
        CertificateRule::SuccessorMissing,
        CertificateRule::BadState,
        CertificateRule::NotPartition,
        CertificateRule::BackwardEdge,
        CertificateRule::WitnessFails,
        CertificateRule::QueryMismatch,
        CertificateRule::ShapeMismatch,
        CertificateRule::ProofStepInvalid,
        CertificateRule::NotRefutation,
    ] {
        for part in [
            QueryPart::Unrolling,
            QueryPart::Base,
            QueryPart::Step { row: None },
        ] {
            for at in [
                CertificateLocus::Query { part },
                CertificateLocus::ProofStep { part, index: 0 },
                CertificateLocus::ProofStep {
                    part,
                    index: u64::MAX,
                },
            ] {
                let at = SharedCertificateLocus::try_new(at, &mut owner)
                    .expect("the same owner funds each fixture point");
                let original = at.clone();
                let cause = InconclusiveCause::CertificateRejected { rule, at };
                let input = source(vec![TerminalRecord::from_value(
                    RequestIndex::new(4),
                    TerminalValue::Inconclusive(cause),
                )]);
                let read = read_backend_provider_envelope(&input, ReplayLimits::default())
                    .expect("the complete typed certificate rejection admits");
                assert_eq!(read.len(), 1);
                assert_eq!(read[0].category(), Category::Inconclusive);
                assert!(std::ptr::eq(read[0].record(), &input.items[0]));
                let Some(ReportedInconclusiveCause::Cause(
                    InconclusiveCause::CertificateRejected {
                        rule: actual_rule,
                        at,
                    },
                )) = read[0].inconclusive_cause()
                else {
                    panic!("the complete rejection remains a typed certificate cause");
                };
                assert_eq!(*actual_rule, rule);
                assert!(std::ptr::eq(at.as_locus(), original.as_locus()));
                assert_eq!(
                    read[0].inconclusive_cause().unwrap().as_str(),
                    "certificate-rejected"
                );
            }
        }
    }
}
