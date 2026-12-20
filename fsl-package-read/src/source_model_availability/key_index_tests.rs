// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source availability keeps original canonical keys and native boundaries.
use super::*;
use filament_exact::{CancelCause, PathSegment};
use ix_trace_rs::trace;

fn original_key(name: &str) -> NodeKey {
    let budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let (bounds, storage) = (budget.bounds(), budget.storage());
    let owner = NodeKey::construct(
        "original".into(),
        vec![PathSegment::Text("Object".into())],
        0,
        bounds,
        storage,
    )
    .unwrap();
    NodeKey::construct(
        "original".into(),
        vec![
            PathSegment::Text("claim".into()),
            PathSegment::Node(owner),
            PathSegment::Text(format!(
                "{}{name}",
                "SourceAvailabilityCommonPrefix".repeat(8)
            )),
        ],
        0,
        bounds,
        storage,
    )
    .unwrap()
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

/// Populate and optionally extend the index; returns the bytes the preparation holds.
fn boundary(
    original: &NativeJoinBudget,
    finish: bool,
) -> Result<u64, SourceModelInputReadError> {
    let mut preparation = InputPreparation::of(original, locus(0));
    preparation.work(7).unwrap();
    preparation.storage(3, 0).unwrap();
    populate(&mut preparation).unwrap();
    if finish {
        key_index::insert(&mut Vec::new(), original_key("Final"), 5, &mut preparation, 0)?;
    }
    Ok(preparation.into_held().map_or(0, |lease| lease.bytes()))
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_retains_canonical_ordinal_membership_and_bounds_its_held_bytes() {
    let unbounded = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let held = boundary(&unbounded, true).unwrap();
    assert_eq!(unbounded.storage().live(), 0, "the preparation released its bytes");
    assert!(held > 0, "the index holds the bytes it retains");
    let exact = NativeJoinBudget::new(u64::MAX, held);
    assert_eq!(boundary(&exact, true).unwrap(), held);
    assert_eq!(exact.storage().live(), 0);
    let short = NativeJoinBudget::new(u64::MAX, held - 1);
    let failure = boundary(&short, true).unwrap_err();
    assert!(
        matches!(
            failure,
            SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(
                filament_exact::Stop::Physical(_)
            ))
        ),
        "{failure:?}"
    );
    assert_eq!(short.storage().live(), 0, "a refused index retains nothing");
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_observes_original_deadline_inside_canonical_lookup() {
    let query = original_key("ZZ");
    let original = NativeJoinBudget::new(u64::MAX, u64::MAX);
    let mut preparation = InputPreparation::of(&original, locus(0));
    let entries = populate(&mut preparation).unwrap();
    original.bounds().cancel().cancel(CancelCause::Deadline);
    let failure = key_index::key(&entries, &query, &mut preparation).unwrap_err();
    assert!(
        matches!(
            failure,
            SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(
                filament_exact::Stop::Cancelled {
                    cause: CancelCause::Deadline
                }
            ))
        ),
        "{failure:?}"
    );
}
