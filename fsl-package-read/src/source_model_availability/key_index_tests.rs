// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source availability keeps original canonical keys and native boundaries.
use super::*;
use crate::input_preparation::InputPreparationStop;
use filament_contract_model::CheckedTraversalBudgetError;
use filament_exact::{CancelCause, PathSegment};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicBool, AtomicUsize, Ordering},
    Arc, OnceLock,
};

fn original_key(name: &str) -> NodeKey {
    let owner = NodeKey::new("original", vec![PathSegment::Text("Object".into())], 0).unwrap();
    NodeKey::new(
        "original",
        vec![
            PathSegment::Text("claim".into()),
            PathSegment::Node(owner),
            PathSegment::Text(format!(
                "{}{name}",
                "SourceAvailabilityCommonPrefix".repeat(8)
            )),
        ],
        0,
    )
    .unwrap()
}

fn stopped(error: SourceModelInputReadError) -> InputPreparationStop {
    let SourceModelInputReadError::Preparation(original) = error else {
        panic!("original preparation failure")
    };
    original
        .stop()
        .expect("the original native stop remains typed")
}

fn populate(
    preparation: &mut InputPreparation<'_>,
) -> Result<Vec<(NodeKey, usize)>, SourceModelInputReadError> {
    let mut entries = Vec::new();
    for (name, value) in [("Z", 2), ("A", 0), ("M", 1)] {
        key_index::insert(&mut entries, original_key(name), value, preparation, 0)?;
    }
    key_index::insert(&mut entries, original_key("M"), 99, preparation, 0)?;
    assert_eq!(
        entries.iter().map(|(_, value)| *value).collect::<Vec<_>>(),
        [0, 99, 2]
    );
    let mut task_entries = Vec::new();
    for (ordinal, value) in [(2, 2), (0, 0), (1, 1), (1, 99)] {
        key_index::insert_task(
            &mut task_entries,
            original_key("M"),
            ordinal,
            value,
            preparation,
            0,
        )?;
    }
    assert_eq!(
        task_entries
            .iter()
            .map(|((_, ordinal), value)| (*ordinal, *value))
            .collect::<Vec<_>>(),
        [(0, 0), (1, 99), (2, 2)]
    );
    assert_eq!(
        key_index::task_key(&task_entries, &original_key("M"), 1, preparation)?,
        Ok(1)
    );
    assert!(key_index::task_key(&task_entries, &original_key("M"), 9, preparation)?.is_err());
    assert_eq!(
        key_index::key(&entries, &original_key("M"), preparation)?,
        Ok(1)
    );
    assert!(key_index::key(&entries, &original_key("ZZ"), preparation)?.is_err());
    Ok(entries)
}

fn boundary(
    work: u64,
    storage: u64,
    finish: bool,
) -> (NativeJoinBudget, Result<(), SourceModelInputReadError>) {
    let cancel = Cancel::new();
    let final_key = original_key("Final");
    let mut original = NativeJoinBudget::new(work, storage);
    let result = {
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus(0));
        preparation.work(7).unwrap();
        preparation.storage(3, 0).unwrap();
        populate(&mut preparation).unwrap();
        if finish {
            // An empty index owes exactly one initialized slot after its work.
            key_index::insert(&mut Vec::new(), final_key, 5, &mut preparation, 0)
        } else {
            Ok(())
        }
    };
    (original, result)
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_retains_canonical_ordinal_membership_and_exact_original_insert_boundary() {
    let (prefix, result) = boundary(u64::MAX, u64::MAX, false);
    result.unwrap();
    let (complete, result) = boundary(u64::MAX, u64::MAX, true);
    result.unwrap();
    assert_eq!(complete.consumed().work, prefix.consumed().work + 1);
    assert_eq!(complete.consumed().storage, prefix.consumed().storage + 1);
    for kind in [NativeJoinChargeKind::Work, NativeJoinChargeKind::Storage] {
        let required = match kind {
            NativeJoinChargeKind::Work => complete.consumed().work,
            NativeJoinChargeKind::Storage => complete.consumed().storage,
        };
        for bound in [required, required - 1] {
            let (work, storage) = match kind {
                NativeJoinChargeKind::Work => (bound, u64::MAX),
                NativeJoinChargeKind::Storage => (u64::MAX, bound),
            };
            let (original, result) = boundary(work, storage, true);
            if bound == required {
                result.unwrap();
                assert_eq!(original.consumed(), complete.consumed());
            } else {
                let InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
                    denied,
                    paid,
                    bound: actual,
                    ..
                }) = stopped(result.unwrap_err())
                else {
                    panic!("original exhausted native owner")
                };
                assert_eq!(actual, bound);
                assert_eq!(denied.kind, kind);
                assert_eq!(denied.amount, 1);
                assert_eq!(paid.storage, prefix.consumed().storage);
                assert_eq!(
                    paid.work,
                    prefix.consumed().work + u64::from(kind == NativeJoinChargeKind::Storage)
                );
                assert_eq!(paid, original.consumed());
                assert_eq!(original.first_unpaid(), Some(denied));
            }
        }
    }
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_observes_original_deadline_inside_canonical_lookup() {
    let query = original_key("ZZ");
    let active = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let flag = Arc::clone(&active);
    let count = Arc::clone(&polls);
    let counting = Cancel::observing(move || {
        if flag.load(Ordering::SeqCst) {
            count.fetch_add(1, Ordering::SeqCst);
        }
    });
    let mut full = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut preparation = InputPreparation::new(Some(&mut full), &counting, locus(0));
    let entries = populate(&mut preparation).unwrap();
    active.store(true, Ordering::SeqCst);
    assert!(key_index::key(&entries, &query, &mut preparation)
        .unwrap()
        .is_err());
    let checkpoints = polls.load(Ordering::SeqCst);
    assert!(checkpoints > 16);
    let stop_at = checkpoints / 2;
    let active = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let retained = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&retained);
    let flag = Arc::clone(&active);
    let count = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if flag.load(Ordering::SeqCst) && count.fetch_add(1, Ordering::SeqCst) + 1 == stop_at {
            weak.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    retained.set(cancel.clone()).unwrap();
    let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let result = {
        let mut preparation = InputPreparation::new(Some(&mut original), &cancel, locus(0));
        let entries = populate(&mut preparation).unwrap();
        active.store(true, Ordering::SeqCst);
        key_index::key(&entries, &query, &mut preparation)
    };
    let InputPreparationStop::Native(CheckedTraversalBudgetError::Cancelled {
        cause: CancelCause::Deadline,
        paid,
        ..
    }) = stopped(result.unwrap_err())
    else {
        panic!("original Deadline")
    };
    assert_eq!(paid, original.consumed());
    assert!(paid.work < full.consumed().work);
    assert_eq!(polls.load(Ordering::SeqCst), stop_at);
    assert!(original.first_unpaid().is_none());
}
