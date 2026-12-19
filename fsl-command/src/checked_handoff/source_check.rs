// SPDX-License-Identifier: AGPL-3.0-or-later
//! The comparison of an admitted package with the package its listed sources
//! compile to (FR-665-AC-7), through the typed values the strict reader
//! returns for both.

use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedNodeId, CheckedOccurrenceRole, CheckedPackage as IrCheckedPackage, CheckedSourceMapEntry, CheckedSourceRef,
};
use ix_trace_rs::implements;

use super::Error;

/// The sources an entry names: of each region in order, and of each temporal
/// interval with its source ordinal. Coordinates are left out.
type EntrySources<'a> = (
    Vec<&'a CheckedSourceRef>,
    Vec<(u64, &'a CheckedSourceRef, &'a CheckedSourceRef)>,
);

#[implements("FR-665-AC-7")]
fn entry_sources(entry: &CheckedSourceMapEntry) -> EntrySources<'_> {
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

/// Each entry's sources under its occurrence key, or `None` when a key repeats.
#[implements("FR-665-AC-7")]
fn by_occurrence(
    entries: &[CheckedSourceMapEntry],
) -> Option<BTreeMap<(&CheckedNodeId, &CheckedOccurrenceRole, u64), EntrySources<'_>>> {
    let mut map = BTreeMap::new();
    for entry in entries {
        let key = (&entry.node_id, &entry.role, entry.ordinal);
        if map.insert(key, entry_sources(entry)).is_some() {
            return None;
        }
    }
    Some(map)
}

/// Whether two packages' locked sources agree and every occurrence, by node,
/// role and ordinal, names the same sources in the same order.
#[implements("FR-665-AC-7")]
fn same_sources(
    admitted: (&[CheckedSourceRef], &[CheckedSourceMapEntry]),
    compiled: (&[CheckedSourceRef], &[CheckedSourceMapEntry]),
) -> bool {
    admitted.0 == compiled.0
        && match (by_occurrence(admitted.1), by_occurrence(compiled.1)) {
            (Some(left), Some(right)) => left == right,
            _ => false,
        }
}

/// Compare the admitted package with the one the listed sources compile to,
/// ignoring region coordinates only.
#[implements("FR-665-AC-7")]
pub(super) fn check_sources(
    admitted: &IrCheckedPackage,
    compiled: &IrCheckedPackage,
) -> Result<(), Error> {
    if same_sources(
        (&admitted.lock().sources, admitted.source_map()),
        (&compiled.lock().sources, compiled.source_map()),
    ) {
        Ok(())
    } else {
        Err(Error::SourceIdentityDiffers)
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::*;

    fn source(identity: &str) -> serde_json::Value {
        json!({"authority": "agent-ix", "identity": identity})
    }

    fn entry(name: &str, identity: &str, start: u64) -> serde_json::Value {
        json!({
            "node_id": {"package": "p", "path": [name], "ordinal": 0},
            "role": "declaration",
            "ordinal": 0,
            "regions": [{"source": source(identity), "start": start, "end": start + 3}]
        })
    }

    fn entries(values: &[serde_json::Value]) -> Vec<CheckedSourceMapEntry> {
        serde_json::from_value(json!(values)).expect("source map entries")
    }

    fn locked(identities: &[&str]) -> Vec<CheckedSourceRef> {
        serde_json::from_value(json!(identities
            .iter()
            .map(|i| source(i))
            .collect::<Vec<_>>()))
        .expect("locked sources")
    }

    fn agree(left: &[serde_json::Value], right: &[serde_json::Value]) -> bool {
        let lock = locked(&["a", "b"]);
        let (left, right) = (entries(left), entries(right));
        same_sources((&lock, &left), (&lock, &right))
    }

    /// A reordered map and moved coordinates agree; a changed assignment under
    /// the same keys, and a swap of two entries' sources, do not.
    #[trace("FR-665-AC-7")]
    #[test]
    fn occurrences_are_compared_by_key_and_source_not_position_or_coordinates() {
        let base = [entry("x", "a", 0), entry("y", "b", 10)];
        assert!(agree(&base, &base));
        assert!(agree(&base, &[base[1].clone(), base[0].clone()]));
        assert!(agree(&base, &[entry("x", "a", 4), entry("y", "b", 40)]));
        assert!(!agree(&base, &[entry("x", "b", 0), entry("y", "b", 10)]));
        assert!(!agree(&base, &[entry("x", "b", 0), entry("y", "a", 10)]));
        assert!(!agree(&base, &[base[0].clone()]));
        assert!(!agree(&base, &[base[0].clone(), base[0].clone()]));
    }
}
