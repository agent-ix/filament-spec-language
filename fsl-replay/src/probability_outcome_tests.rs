// SPDX-License-Identifier: AGPL-3.0-or-later
use fsl_replay_settle::settle::settlement::TerminalRecordSettlement;
use crate::probability_certificate::{mixed_initial_acceptance, ExactProbabilityCertificateCheck};
use ix_trace_rs::trace;

#[trace("FR-203-AC-12")]
#[test]
fn mixed_initial_settlement_requires_the_claim_extremum_to_match() {
    let accepted = mixed_initial_acceptance().expect("three quarters is a valid rational");
        let check = ExactProbabilityCertificateCheck::Accepted(accepted);
        assert!(crate::TerminalRecord::proved_by_exact_certificate(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-5"),
            &check,
            None,
            None
        )
        .is_some());
        assert!(crate::TerminalRecord::proved_by_exact_certificate(
            fsl_foundation::RequestIndex::new(0),
            fsl_foundation::BackendId::new("en-5"),
            &check,
            Some(crate::Extremum::Min),
            None
        )
        .is_none());
}
