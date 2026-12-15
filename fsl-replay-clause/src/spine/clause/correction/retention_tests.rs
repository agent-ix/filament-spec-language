// SPDX-License-Identifier: AGPL-3.0-or-later
//! Both actual settlement boundaries fund the retained projection owner once.

use super::*;
use crate::spine::clause::{ClauseDisposition, FiniteWindowPremises, FiniteWindowReport};
use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
use fsl_replay_spine::spine::{
    FiniteWindowAssessment, TemporalVerdict, TimestampedCover, TimestampedWindow,
};
use ix_trace_rs::trace;

fn report(shared: bool) -> ClauseRunReport {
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
            identity: "input".to_owned(),
            late: None,
            admitted_late: Vec::new(),
            unmatched_admissions: Vec::new(),
            correction: None,
            key: EvidenceKey::new(
                "first".to_owned(),
                "Seen".to_owned(),
                "declaration".to_owned(),
                0,
            ),
        })),
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if shared {
        // A typed test fixture for the carried attribution arm. This internal
        // bridge is confined to owner tests; public repair uses printed bytes.
        use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt;
        let Some(FiniteWindowReportView::Owned(window)) = report.finite_window.take() else {
            unreachable!()
        };
        let evaluation = fsl_eval::temporal::WindowEvaluation {
            verdict: fsl_eval::temporal::WindowVerdict::Holds,
            undefined_atom: None,
            basis: fsl_eval::temporal::Basis::Unavailable,
            support: Vec::new(),
            premises: fsl_eval::temporal::Premises {
                scope: window.premises.scope,
                execution: window.premises.execution,
                assessment: fsl_eval::temporal::Assessment::Completed,
                completeness: window.premises.completeness,
                watermark: window.premises.watermark,
                lower_boundary: fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin,
                cover: fsl_eval::temporal::ClockCover::Exact,
                unit: window.premises.unit,
            },
            identity: fsl_eval::temporal::ResultIdentity(window.identity),
            visits: 0,
        };
        report.finite_window = Some(FiniteWindowReportView::Shared(
            crate::spine::clause::SharedFiniteWindowReport {
                evaluation:
                    fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluation::from_arc(
                        std::sync::Arc::new(evaluation),
                    ),
                atom_names: Default::default(),
                atom_regions: window.atom_regions,
                named_atom_region: window.named_atom_region,
                late: window.late,
                admitted_late: window.admitted_late,
                unmatched_admissions: window.unmatched_admissions,
                correction: None,
                key: window.key,
            },
        ));
    }
    report
}

fn selection() -> ClauseRunSelection {
    ClauseRunSelection::SampledTemporal {
        name: "Seen".to_owned(),
        ledger: None,
        trace: TraceInput::Timestamped {
            observations: Vec::new(),
            progress: ProgressAssertion {
                watermark: 7,
                completeness: ProgressCompleteness::Complete { through: 7 },
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
            },
            window: Box::new(TimestampedWindow {
                binding: None,
                authoritative_origin: true,
                cover: None,
                missing_valuations: Vec::new(),
                late: Default::default(),
            }),
        },
    }
}

fn seeded(work: u64, bytes: u64) -> OutputAdmission {
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: work,
        output_bytes: bytes,
    });
    owner.admit_work(7).unwrap();
    owner.admit_output_materialization(19).unwrap();
    owner
}

fn settle(
    run: bool,
    report: &mut ClauseRunReport,
    selection: &ClauseRunSelection,
    owner: &mut OutputAdmission,
) -> Result<(), NativeRunResultError> {
    if run {
        settle_run_correction(report, selection, owner)
    } else {
        settle_correction(report, RunRelation::Original, None, false, owner)
    }
}

fn boundary(run: bool, shared: bool) {
    let selection = selection();
    // Measure the native owner's work/storage before retention, independently
    // of either setter, while preserving previously consumed request resources.
    let unretained = report(shared);
    let mut native = seeded(1_000_000, 1_000_000);
    correction(
        unretained.finite_window.as_ref().unwrap(),
        &RunRelation::Original,
        None,
        false,
        &mut native,
    )
    .unwrap();
    let storage =
        u64::try_from(std::mem::size_of::<CorrectionRecord>() + 2 * std::mem::size_of::<usize>())
            .unwrap();
    let exact = native.output_bytes() + storage;
    let work = native.work_units();
    let mut complete = report(shared);
    let mut owner = seeded(work, exact);
    settle(run, &mut complete, &selection, &mut owner).unwrap();
    assert_eq!(
        owner.output_bytes(),
        exact,
        "one retention charge at the setter boundary"
    );
    assert_eq!(
        owner.work_units(),
        work,
        "the original work owner remains cumulative"
    );
    let retained = complete
        .finite_window
        .as_ref()
        .unwrap()
        .correction()
        .unwrap();
    let reused = run_correction(&complete, &selection, Some(&mut owner))
        .unwrap()
        .unwrap();
    assert!(matches!(reused, Cow::Borrowed(_)));
    assert!(std::ptr::eq(retained, reused.as_ref()));
    assert_eq!((owner.work_units(), owner.output_bytes()), (work, exact));
    let retained = retained as *const CorrectionRecord;
    settle_run_correction(&mut complete, &selection, &mut owner).unwrap();
    assert!(std::ptr::eq(
        retained,
        complete
            .finite_window
            .as_ref()
            .unwrap()
            .correction()
            .unwrap()
    ));
    assert_eq!((owner.work_units(), owner.output_bytes()), (work, exact));

    let mut incomplete = report(shared);
    let mut denied = seeded(work, exact - 1);
    let error = settle(run, &mut incomplete, &selection, &mut denied).unwrap_err();
    let NativeRunResultError::Witness(fsl_replay_base::result::CauseCodecError::OutputAdmission(
        failure,
    )) = error
    else {
        panic!("retention denial keeps its typed output admission failure");
    };
    assert_eq!(
        failure,
        OutputAdmissionFailure::OutputBytes {
            limit: exact - 1,
            consumed: native.output_bytes(),
            requested: storage,
        }
    );
    assert_eq!(
        (denied.work_units(), denied.output_bytes()),
        (work, native.output_bytes())
    );
    assert!(incomplete
        .finite_window
        .as_ref()
        .unwrap()
        .correction()
        .is_none());
}

#[test]
#[trace("FR-286-AC-46")]
fn direct_setter_funds_exact_retention_and_reuses_the_projected_owner() {
    for shared in [false, true] {
        boundary(false, shared);
    }
}

#[test]
#[trace("FR-286-AC-46")]
fn run_setter_funds_exact_retention_and_reuses_the_projected_owner() {
    for shared in [false, true] {
        boundary(true, shared);
    }
}
