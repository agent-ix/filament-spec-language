// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source availability keeps original canonical keys and native boundaries.
use super::*;
use filament_exact::{Cancel, CancelCause, PathSegment, StorageClass};
use ix_trace_rs::trace;

fn original_key(name: &str) -> NodeKey {
    let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
    let owner = NodeKey::construct(
        "original".into(),
        vec![PathSegment::Text("Object".into())],
        0,
        &bounds,
        &storage,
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
        &bounds,
        &storage,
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

/// Populate and extend the index and return the live bytes the preparation holds.
fn boundary(bounds: &Bounds, storage: &StorageBudget) -> Result<u64, SourceModelInputReadError> {
    let mut preparation = InputPreparation::new(bounds, storage, locus(0));
    populate(&mut preparation).unwrap();
    key_index::insert(
        &mut Vec::new(),
        original_key("Final"),
        5,
        &mut preparation,
        0,
    )?;
    Ok(preparation.into_held().map_or(0, |lease| lease.bytes()))
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_retains_canonical_ordinal_membership_and_bounds_its_held_bytes() {
    let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
    let held = boundary(&bounds, &storage).unwrap();
    assert_eq!(storage.live(), 0, "the preparation released its bytes");
    assert!(held > 0, "the index holds the bytes it retains");
    let exact = StorageBudget::new(StorageClass::Workspace, held);
    assert_eq!(boundary(&bounds, &exact).unwrap(), held);
    assert_eq!(exact.live(), 0);
    let short = StorageBudget::new(StorageClass::Workspace, held - 1);
    let failure = boundary(&bounds, &short).unwrap_err();
    assert!(
        matches!(
            failure,
            SourceModelInputReadError::Preparation(InputPreparationFailure::Stop(
                filament_exact::Stop::Physical(_)
            ))
        ),
        "{failure:?}"
    );
    assert_eq!(short.live(), 0, "a refused index retains nothing");
}

#[test]
#[trace("FR-940-AC-67")]
fn source_key_index_observes_original_deadline_inside_canonical_lookup() {
    let query = original_key("ZZ");
    let (bounds, storage) = crate::V2ReadLimits::fixture().execution_resources(&Cancel::new());
    let mut preparation = InputPreparation::new(&bounds, &storage, locus(0));
    let entries = populate(&mut preparation).unwrap();
    bounds.cancel().cancel(CancelCause::Deadline);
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
