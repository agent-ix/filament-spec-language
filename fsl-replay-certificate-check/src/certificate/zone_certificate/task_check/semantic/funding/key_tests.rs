// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact key-comparison polls preserve the caller's original Stop.

use super::super::super::{Halt, IncompleteCause, Work, ZoneCertificateVerdict};
use super::{same_key, Stop};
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
fn task_key_comparison_observes_original_cancellation() {
    let (left, right) = keys();
    let cancel = Cancel::new();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let mut eval = fixture_eval(&fixture);
    let route = LentRoute::new(&mut eval);
    let original = Work::new(&route);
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
