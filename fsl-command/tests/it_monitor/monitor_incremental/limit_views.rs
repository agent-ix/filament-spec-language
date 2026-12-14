// SPDX-License-Identifier: AGPL-3.0-or-later
//! The same progress allowance reaches batch and settled-session monitoring.

use super::*;
use fsl_analyze::monitor::{monitor, MonitorRequest, MonitorTrace};
use fsl_foundation::Setting;

#[test]
#[trace("FR-255-AC-62", "FR-993-AC-3")]
fn the_shared_monitor_view_preserves_the_progress_position_bound() {
    let world = world();
    let cancel = Cancel::new();
    let mut limits = limits(DEFAULT_RETAINED_POSITIONS);
    limits.clause.covered_positions = 2;
    let snapshots = DocumentProvision::new();
    let trace = progressed_levels(&[1, 2, 3], 2);
    let batch = monitor(
        world.unit.package(),
        &MonitorRequest {
            clauses: clauses(&["Past"]),
            trace: MonitorTrace::Typed(&trace),
            snapshots: &snapshots,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits,
        &cancel,
    )
    .expect("the batch returns the original typed evaluation stop")
    .into_value();
    let spine::ClauseDisposition::Temporal(spine::TemporalVerdict::ProgressLimitReached(reached)) =
        &batch.records[0].report().disposition
    else {
        panic!("the batch must enforce the caller's progress bound: {batch:?}");
    };
    assert_eq!(reached.value, 2);
    assert_eq!(reached.setting, "progress.covered_positions");

    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["Past"]),
            kind: MonitorTraceKind::Progressed,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: Some(events_binding()),
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &limits,
        &cancel,
    )
    .expect("opens with the shared clause limits");
    session
        .step(sample(&text(1)), &cancel)
        .expect("first sample");
    let covered = session
        .assert_progress(progress(0), &cancel)
        .expect("covers one");
    assert_eq!(
        covered.statuses[0].1.record().verdict,
        MonitorVerdict::Violated,
        "the settled-clause progress path must be exercised"
    );
    session
        .step(sample(&text(2)), &cancel)
        .expect("second sample");
    session
        .assert_progress(progress(1), &cancel)
        .expect("covers two");
    session
        .step(sample(&text(3)), &cancel)
        .expect("third sample");
    let before = session.checkpoint().expect("checkpoint before denial");
    let StageFailure::Limit(reached) = session
        .assert_progress(progress(2), &cancel)
        .expect_err("a settled clause still obeys the shared progress allowance")
    else {
        panic!("covering the third sample must stop through the existing stage-limit carrier");
    };
    assert_eq!(reached.setting(), Setting::ProgressCoveredPositions);
    assert_eq!(reached.configured_bound(), 2);
    assert_eq!(reached.actual(), 3);
    assert_eq!(
        session.checkpoint().unwrap(),
        before,
        "denial rolls back the session"
    );
    let ledger = session
        .finish(&cancel)
        .expect("finish")
        .ledger
        .expect("held ledger");
    assert_eq!(
        ledger
            .entries()
            .flat_map(|(_, entry)| entry.covered())
            .filter(|position| position.fingerprint.is_some())
            .count(),
        2,
        "the denied sample adds no fingerprint"
    );
}
