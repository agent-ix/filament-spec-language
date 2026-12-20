// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact key-comparison events spend the original certificate checker's Work.

use super::super::super::{Halt, IncompleteCause, ModelCheckLimit, Work, ZoneCertificateVerdict};
use super::{same_key, spend, Stop};
use crate::certificate::exact_ops::LentRoute;
use filament_exact::{Cancel, CancelCause, NodeKey, PathSegment};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_replay_base::test_support::fixture_key;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

fn keys() -> (NodeKey, NodeKey) {
    let prefix = "TaskCheckerOriginalCommonPrefix".repeat(16);
    let mut nested = fixture_key("task-checker", vec![PathSegment::Text(prefix.clone())], 0);
    for depth in 0..8 {
        nested = fixture_key(
            "task-checker",
            vec![
                PathSegment::Text(format!("level-{depth}")),
                PathSegment::Node(nested),
            ],
            u64::try_from(depth).expect("fixture depth fits"),
        );
    }
    let key = |suffix| {
        fixture_key(
            "task-checker",
            vec![
                PathSegment::Text("claim".into()),
                PathSegment::Node(nested.clone()),
                PathSegment::Text(format!("{prefix}{suffix}")),
            ],
            9,
        )
    };
    (key("a"), key("z"))
}

fn fixture_eval(fixture: &FixtureContext) -> EvalContext<'_> {
    EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        StorageSettings {
            builder: "fixture.builder",
            pending: "fixture.pending",
        },
    )
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76")]
fn task_key_comparison_retains_original_checker_exact_bound_and_attempted_prefix() {
    let (left, right) = keys();
    for (right, equal) in [(&left, true), (&right, false)] {
        let fixture = FixtureContext::new();
        let mut eval = fixture_eval(&fixture);
        let route = LentRoute::new(&mut eval);
        let baseline = Work::new(u64::MAX, &route);
        spend(&baseline, 7).unwrap();
        assert_eq!(same_key(&baseline, &left, right).unwrap(), equal);
        let needed = baseline.used.get();
        assert_eq!(needed, 7);
        let exact = Work::new(needed, &route);
        spend(&exact, 7).unwrap();
        assert_eq!(same_key(&exact, &left, right).unwrap(), equal);
        assert_eq!(exact.used.get(), needed);

        let short = Work::new(needed - 1, &route);
        assert!(matches!(spend(&short, 7), Err(Stop::Work)));
        // The rejected visit is recorded before the work-bound check.
        assert_eq!(short.used.get(), needed);
        assert!(matches!(same_key(&short, &left, right), Err(Stop::Work)));
        assert!(matches!(
            short.stop::<()>(),
            Halt::Verdict(ZoneCertificateVerdict::Stopped(
                IncompleteCause::LimitReached {
                    limit: ModelCheckLimit::ZoneMaxCheckWork,
                    value,
                    required: None
                }
            )) if value == needed - 1
        ));
    }
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76")]
fn task_key_comparison_observes_original_cancellation() {
    let (left, right) = keys();
    let cancel = Cancel::new();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let mut eval = fixture_eval(&fixture);
    let route = LentRoute::new(&mut eval);
    let original = Work::new(u64::MAX, &route);
    cancel.cancel(CancelCause::Deadline);
    let result = same_key(&original, &left, &right);
    assert!(matches!(result, Err(Stop::Work)), "{result:?}");
    assert!(matches!(
        original.stop::<()>(),
        Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::Cancelled {
                source: CancelCause::Deadline
            }
        ))
    ));
}

#[test]
// QSL-4939: the old per-operation callback count is not exposed by route polling.
#[ignore = "QSL-4939: callback-count cancellation is not observable through bounded route polling"]
#[trace("FR-940-AC-67", "FR-940-AC-76")]
fn task_key_comparison_observes_deadline_inside_key_comparison_callback() {}
