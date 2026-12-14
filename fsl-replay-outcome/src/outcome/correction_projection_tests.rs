// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native correction ownership survives the public clause-item projection.

use super::*;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::progress::{ProgressClosure, ProgressCompleteness};
use fsl_replay_clause::spine::clause::{
    settle_correction, FiniteWindowPremises, FiniteWindowReport, FiniteWindowReportView,
};
use fsl_replay_spine::spine::evidence_ledger::{EvidenceKey, RunRelation};
use fsl_replay_spine::spine::{FiniteWindowAssessment, TemporalVerdict, TimestampedCover};

fn original(clause: &str) -> ClauseRunReport {
    let mut report = ClauseRunReport {
        binding: None,
        disposition: ClauseDisposition::Temporal(TemporalVerdict::Holds),
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        consequent_source_events: Default::default(),
        ledger: None,
        finite_window: Some(FiniteWindowReportView::Owned(FiniteWindowReport {
            basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
            support: Vec::new(),
            atom_regions: Default::default(),
            named_atom_region: None,
            premises: FiniteWindowPremises {
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
                assessment: FiniteWindowAssessment::Completed,
                completeness: ProgressCompleteness::Complete { through: 7 },
                watermark: 7,
                authoritative_origin: true,
                cover: TimestampedCover::Exact,
                unit: "ms".to_owned(),
            },
            identity: format!("input-{clause}"),
            late: None,
            admitted_late: Vec::new(),
            unmatched_admissions: Vec::new(),
            correction: None,
            key: EvidenceKey::new("package".to_owned(), clause.to_owned(), "requirement".to_owned(), 0),
        })),
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1_000_000,
        output_bytes: 1_000_000,
    });
    settle_correction(&mut report, RunRelation::Original, None, false, &mut owner)
        .expect("the native owner settles an original finite-window result");
    report
}

#[test]
fn clause_item_retains_native_correction_values() {
    let report = original("first");
    let native = report.finite_window.as_ref().unwrap().correction().unwrap();
    let item = OutcomeItem::from_clause_run(RequestIndex::new(0), "first", &report).unwrap();
    let wire = serde_json::to_value(item).unwrap();
    assert_eq!(wire["result_identity"], native.result_identity);
    assert_eq!(wire["input_identity"], native.input_identity);
    assert_eq!(wire["relation"], native.relation.wire());
    assert_eq!(wire["lineage"], native.lineage);
    assert_eq!(wire["evidence_ledger"], native.ledger);
}
