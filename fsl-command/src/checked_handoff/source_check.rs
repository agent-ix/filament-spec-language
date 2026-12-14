// SPDX-License-Identifier: AGPL-3.0-or-later
//! The comparison of an admitted package with the package its listed sources
//! compile to (FR-665-AC-7), through the typed values the strict reader
//! returns for both.

use filament_contract_model::{CheckedPackageV2, CheckedSourceMapEntry, CheckedSourceRef};

use ix_trace_rs::implements;

use super::Error;

/// The source of each region and of each temporal interval of one entry: the
/// facts of the entry that name a source, without the coordinates.
fn entry_sources(
    entry: &CheckedSourceMapEntry,
) -> (Vec<&CheckedSourceRef>, Vec<(u64, &CheckedSourceRef, &CheckedSourceRef)>) {
    (
        entry.regions.iter().map(|region| &region.source).collect(),
        entry
            .temporal_intervals
            .iter()
            .flatten()
            .map(|interval| {
                (
                    interval.source_ordinal,
                    &interval.operator_region.source,
                    &interval.region.source,
                )
            })
            .collect(),
    )
}

/// Compare the admitted package with the one the listed sources compile to:
/// the locked sources, then for each entry keyed by node, role and ordinal the
/// source of each region and interval. Region coordinates are not compared.
#[implements("FR-665-AC-7")]
pub(super) fn check_sources(
    admitted: &CheckedPackageV2,
    compiled: &CheckedPackageV2,
) -> Result<(), Error> {
    let (admitted_map, compiled_map) = (admitted.source_map(), compiled.source_map());
    let same = admitted.lock().sources == compiled.lock().sources
        && admitted_map.len() == compiled_map.len()
        && admitted_map.iter().zip(compiled_map).all(|(left, right)| {
            left.node_id == right.node_id
                && left.role == right.role
                && left.ordinal == right.ordinal
                && entry_sources(left) == entry_sources(right)
        });
    if same {
        Ok(())
    } else {
        Err(Error::SourceIdentityDiffers)
    }
}
