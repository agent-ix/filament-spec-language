// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical source-availability indexes on their original preparation context.
use super::*;
use ix_trace_rs::implements;
use std::cmp::Ordering;

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn position<T>(
    entries: &[T],
    preparation: &mut InputPreparation<'_>,
    mut compare: impl FnMut(
        &T,
        &mut InputPreparation<'_>,
    ) -> Result<Ordering, SourceModelInputReadError>,
) -> Result<Result<usize, usize>, SourceModelInputReadError> {
    let (mut low, mut high) = (0, entries.len());
    while low < high {
        charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
        let middle = low + (high - low) / 2;
        match compare(&entries[middle], preparation)? {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => return Ok(Ok(middle)),
        }
    }
    Ok(Err(low))
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn key(
    entries: &[(NodeKey, usize)],
    wanted: &NodeKey,
    preparation: &mut InputPreparation<'_>,
) -> Result<Result<usize, usize>, SourceModelInputReadError> {
    position(entries, preparation, |(candidate, _), preparation| {
        fsl_package_base::wire_id::compare_node_keys_native(candidate, wanted, preparation)
            .map_err(|original| SourceModelInputReadError::Preparation(original.into()))
    })
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn task_key(
    entries: &[((NodeKey, u64), usize)],
    wanted: &NodeKey,
    ordinal: u64,
    preparation: &mut InputPreparation<'_>,
) -> Result<Result<usize, usize>, SourceModelInputReadError> {
    position(
        entries,
        preparation,
        |((candidate, occurrence), _), preparation| {
            let order =
                fsl_package_base::wire_id::compare_node_keys_native(candidate, wanted, preparation)
                    .map_err(|original| SourceModelInputReadError::Preparation(original.into()))?;
            if !order.is_eq() {
                return Ok(order);
            }
            charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
            Ok(occurrence.cmp(&ordinal))
        },
    )
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn insert(
    entries: &mut Vec<(NodeKey, usize)>,
    original: NodeKey,
    value: usize,
    preparation: &mut InputPreparation<'_>,
    row: usize,
) -> Result<(), SourceModelInputReadError> {
    match key(entries, &original, preparation)? {
        Ok(at) => {
            charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
            entries[at].1 = value;
        }
        Err(at) => {
            room(preparation, row, entries)?;
            charge(
                preparation,
                row,
                NativeJoinChargeKind::Work,
                (entries.len() - at) as u128,
            )?;
            entries.insert(at, (original, value));
        }
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn insert_task(
    entries: &mut Vec<((NodeKey, u64), usize)>,
    original: NodeKey,
    ordinal: u64,
    value: usize,
    preparation: &mut InputPreparation<'_>,
    row: usize,
) -> Result<(), SourceModelInputReadError> {
    match task_key(entries, &original, ordinal, preparation)? {
        Ok(at) => {
            charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
            entries[at].1 = value;
        }
        Err(at) => {
            room(preparation, row, entries)?;
            charge(
                preparation,
                row,
                NativeJoinChargeKind::Work,
                (entries.len() - at) as u128,
            )?;
            entries.insert(at, ((original, ordinal), value));
        }
    }
    Ok(())
}
