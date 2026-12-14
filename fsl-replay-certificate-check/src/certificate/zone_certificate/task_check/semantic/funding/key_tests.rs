// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact key-comparison events spend the original certificate checker's Work.

use super::super::super::{Halt, IncompleteCause, ModelCheckLimit, Work, ZoneCertificateVerdict};
use super::{same_key, spend, Stop};
use filament_exact::{Cancel, CancelCause, NodeKey, PathSegment};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicBool, AtomicU32, Ordering},
    Arc, OnceLock,
};

fn keys() -> (NodeKey, NodeKey) {
    let prefix = "TaskCheckerOriginalCommonPrefix".repeat(16);
    let mut nested =
        NodeKey::new("task-checker", vec![PathSegment::Text(prefix.clone())], 0).unwrap();
    for depth in 0..8 {
        nested = NodeKey::new(
            "task-checker",
            vec![
                PathSegment::Text(format!("level-{depth}")),
                PathSegment::Node(nested),
            ],
            depth,
        )
        .unwrap();
    }
    let key = |suffix| {
        NodeKey::new(
            "task-checker",
            vec![
                PathSegment::Text("claim".into()),
                PathSegment::Node(nested.clone()),
                PathSegment::Text(format!("{prefix}{suffix}")),
            ],
            9,
        )
        .unwrap()
    };
    (key("a"), key("z"))
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76")]
fn task_key_comparison_retains_original_checker_exact_bound_and_attempted_prefix() {
    let (left, right) = keys();
    for (right, equal) in [(&left, true), (&right, false)] {
        let cancel = Cancel::new();
        let baseline = Work::new(u64::MAX, &cancel);
        spend(&baseline, 7).unwrap();
        assert_eq!(same_key(&baseline, &left, right).unwrap(), equal);
        let needed = baseline.used.get();
        assert!(needed > 7);
        for bound in [needed, needed - 1] {
            let original = Work::new(bound, &cancel);
            spend(&original, 7).unwrap();
            let result = same_key(&original, &left, right);
            if bound == needed {
                assert_eq!(result.unwrap(), equal);
                assert_eq!(original.used.get(), needed);
            } else {
                assert!(matches!(result, Err(Stop::Work)), "{result:?}");
                // Work::charge records the attempted unit before its existing
                // limit check; that original counter policy is unchanged.
                assert_eq!(original.used.get(), bound + 1);
                assert!(
                    matches!(original.stop::<()>(), Halt::Verdict(ZoneCertificateVerdict::Stopped(
                    IncompleteCause::LimitReached { limit: ModelCheckLimit::ZoneMaxCheckWork, value, required: None }
                )) if value == bound)
                );
            }
            assert!(!original.cancelled.get());
        }
    }
}

#[test]
#[trace("FR-940-AC-67", "FR-940-AC-76")]
fn task_key_comparison_observes_original_deadline_inside_sdk_comparison() {
    let (left, right) = keys();
    let live = Cancel::new();
    let baseline = Work::new(u64::MAX, &live);
    spend(&baseline, 7).unwrap();
    let counting = live.count_charges();
    assert!(!same_key(&baseline, &left, &right).unwrap());
    let stop_at = live.charges() / 2;
    assert!(stop_at > 1);
    drop(counting);
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&slot);
    let armed = Arc::new(AtomicBool::new(false));
    let is_armed = Arc::clone(&armed);
    let observed = Arc::new(AtomicU32::new(0));
    let seen = Arc::clone(&observed);
    let cancel = Cancel::observing(move || {
        if is_armed.load(Ordering::Relaxed) && seen.fetch_add(1, Ordering::Relaxed) + 1 == stop_at {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    slot.set(cancel.clone()).unwrap();
    let original = Work::new(u64::MAX, &cancel);
    spend(&original, 7).unwrap();
    assert_eq!(original.used.get(), 7);
    armed.store(true, Ordering::Relaxed);
    let result = same_key(&original, &left, &right);
    assert!(matches!(result, Err(Stop::Work)), "{result:?}");
    assert_eq!(observed.load(Ordering::Relaxed), stop_at);
    assert!(original.used.get() > 7 && original.used.get() < baseline.used.get());
    assert!(original.cancelled.get());
    assert!(matches!(
        original.stop::<()>(),
        Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::Cancelled {
                source: CancelCause::Deadline
            }
        ))
    ));
}
