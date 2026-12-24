// SPDX-License-Identifier: AGPL-3.0-or-later
//! Both settlement boundaries retain the correction under the route storage owner.

use filament_exact::{Needed, PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
use fsl_replay_base::test_support::FixtureContext;
use fsl_replay_spine::spine::{
    FiniteWindowAssessment, TemporalVerdict, TimestampedCover, TimestampedWindow,
};
use ix_trace_rs::trace;

use super::*;
use crate::spine::clause::{ClauseDisposition, FiniteWindowPremises, FiniteWindowReport};

fn report(shared: bool) -> ClauseRunReport {
    let mut report = ClauseRunReport {
        binding: None,
        disposition: ClauseDisposition::Temporal(TemporalVerdict::Holds),
        usage: Default::default(),
        basis: fsl_replay_base::proof_result::SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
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

fn settle(
    run: bool,
    report: &mut ClauseRunReport,
    selection: &ClauseRunSelection,
    wire: &WireLimits<'_>,
) -> Result<(), NativeRunResultError> {
    if run {
        settle_run_correction(report, selection, wire)
    } else {
        settle_correction(report, RunRelation::Original, None, false, wire)
    }
}

fn boundary(run: bool, shared: bool) {
    let selection = selection();
    let fixture = FixtureContext::new();
    let fixture_wire = WireLimits::new(fixture.bounds(), fixture.storage());
    // Measure the retained correction size independently of either setter.
    let unretained = report(shared);
    let record = correction(
        unretained.finite_window.as_ref().unwrap(),
        &RunRelation::Original,
        None,
        false,
        &fixture_wire,
    )
    .unwrap();
    let already_live = 19;
    let exact = record._storage.bytes() + already_live;
    let storage = StorageBudget::new(StorageClass::Retained, exact);
    let _existing = storage.reserve(already_live).unwrap();
    let wire = WireLimits::new(fixture.bounds(), &storage);
    let mut complete = report(shared);
    settle(run, &mut complete, &selection, &wire).unwrap();
    assert_eq!(storage.live(), exact, "the setter retains one correction");
    let retained = complete
        .finite_window
        .as_ref()
        .unwrap()
        .correction()
        .unwrap() as *const CorrectionRecord;
    assert!(run_correction(&complete, &selection, &wire)
        .unwrap()
        .is_none());
    assert_eq!(storage.live(), exact);
    settle_run_correction(&mut complete, &selection, &wire).unwrap();
    assert!(std::ptr::eq(
        retained,
        complete
            .finite_window
            .as_ref()
            .unwrap()
            .correction()
            .unwrap()
    ));
    assert_eq!(storage.live(), exact);
    drop(complete);
    assert_eq!(storage.live(), already_live);

    let mut incomplete = report(shared);
    let denied = StorageBudget::new(StorageClass::Retained, exact - 1);
    let _existing = denied.reserve(already_live).unwrap();
    let denied_wire = WireLimits::new(fixture.bounds(), &denied);
    let error = settle(run, &mut incomplete, &selection, &denied_wire).unwrap_err();
    let expected_stop = filament_exact::StopRecord::from_kernel(
        Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Retained,
            bound: exact - 1,
            requested: Needed::Exact(exact),
        }),
        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
    )
    .expect("retained storage exhaustion is a portable stop");
    assert!(matches!(
        error,
        NativeRunResultError::Stopped(record) if record == expected_stop
    ));
    assert_eq!(denied.live(), already_live);
    assert!(incomplete
        .finite_window
        .as_ref()
        .unwrap()
        .correction()
        .is_none());
}

#[test]
#[trace("FR-286-AC-46")]
fn direct_setter_retains_one_correction_and_reuses_it() {
    for shared in [false, true] {
        boundary(false, shared);
    }
}

#[test]
#[trace("FR-286-AC-46")]
fn run_setter_retains_one_correction_and_reuses_it() {
    for shared in [false, true] {
        boundary(true, shared);
    }
}
