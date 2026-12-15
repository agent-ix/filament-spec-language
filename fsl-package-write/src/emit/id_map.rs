// SPDX-License-Identifier: AGPL-3.0-or-later
//! A map keyed by checked node id whose build and lookups cost the ids' own
//! paths. An id names its operands' ids, so on a chain of nested operands one
//! id holds the whole chain below it: an ordered map over such ids walks down
//! the chain for every comparison, quadratic in the chain's depth. Here each
//! nested operand id is digested once, and a lookup compares only the ids
//! whose digest it shares.

use std::collections::HashMap;
use std::hash::{DefaultHasher, Hash, Hasher};

use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
use ix_trace_rs::implements;

/// Values by value-equal node id. A repeated id keeps the last value given
/// for it, as a map collected from the same entries would.
pub(in crate::emit) struct IdMap<'a, V> {
    entries: Vec<(&'a CheckedNodeId, V)>,
    /// Digests of the nested operand ids the keys hold, by address. The keys
    /// outlive the map, so no address here is reused while it is held.
    digests: HashMap<*const CheckedNodeId, u64>,
    /// Entry positions by key digest, in entry order.
    by_digest: HashMap<u64, Vec<usize>>,
}

impl<'a, V> FromIterator<(&'a CheckedNodeId, V)> for IdMap<'a, V> {
    fn from_iter<I: IntoIterator<Item = (&'a CheckedNodeId, V)>>(entries: I) -> Self {
        let entries: Vec<(&'a CheckedNodeId, V)> = entries.into_iter().collect();
        let mut digests = HashMap::new();
        let mut by_digest = HashMap::<u64, Vec<usize>>::with_capacity(entries.len());
        for (at, (id, _)) in entries.iter().enumerate() {
            let digest = digest(id, &mut digests, None);
            by_digest.entry(digest).or_default().push(at);
        }
        Self {
            entries,
            digests,
            by_digest,
        }
    }
}

impl<'a, V> IdMap<'a, V> {
    /// The value of the last entry whose key equals `id`.
    pub(in crate::emit) fn get(&self, id: &CheckedNodeId) -> Option<&V> {
        let mut probe = HashMap::new();
        let digest = digest(id, &mut probe, Some(&self.digests));
        self.by_digest
            .get(&digest)?
            .iter()
            .rev()
            .map(|&at| &self.entries[at])
            .find(|(key, _)| *key == id)
            .map(|(_, value)| value)
    }
}

impl<V: Copy + Ord> IdMap<'_, V> {
    /// Accumulate the minimum separately for each value-equal identity.
    /// The last matching entry then holds the minimum used by `get`.
    #[implements("FSpec-FR-322-AC-260")]
    pub(in crate::emit) fn with_minimum_values(mut self) -> Self {
        for positions in self.by_digest.values() {
            for (offset, &at) in positions.iter().enumerate() {
                let Some(&(key, _)) = self.entries.get(at) else {
                    continue;
                };
                let previous = positions.iter().take(offset).rev().find_map(|&previous| {
                    let &(candidate, value) = self.entries.get(previous)?;
                    (candidate == key).then_some(value)
                });
                if let (Some(previous), Some((_, value))) = (previous, self.entries.get_mut(at)) {
                    *value = (*value).min(previous);
                }
            }
        }
        self
    }
}

/// The digest of `id`: its package, path and ordinal, with each nested operand
/// id replaced by that id's digest. Digests in `known` or `memo` are reused and
/// new nested ones are added to `memo`. Iterative, so a deep operand chain does
/// not deepen the stack. Equal ids have equal digests; every match is still
/// confirmed by comparing the ids.
fn digest(
    id: &CheckedNodeId,
    memo: &mut HashMap<*const CheckedNodeId, u64>,
    known: Option<&HashMap<*const CheckedNodeId, u64>>,
) -> u64 {
    let held = |memo: &HashMap<*const CheckedNodeId, u64>, at: &CheckedNodeId| {
        let address = std::ptr::from_ref(at);
        known
            .and_then(|known| known.get(&address))
            .or_else(|| memo.get(&address))
            .copied()
    };
    // An id is expanded (its unknown operands pushed above it) and then
    // digested once every operand above it has been.
    let mut pending: Vec<(&CheckedNodeId, bool)> = vec![(id, false)];
    let mut root = 0;
    while let Some((at, expanded)) = pending.pop() {
        if !expanded {
            pending.push((at, true));
            for segment in &at.path {
                if let CheckedNodePathSegment::Node(node) = segment {
                    if held(memo, node).is_none() {
                        pending.push((node, false));
                    }
                }
            }
            continue;
        }
        let is_root = std::ptr::eq(at, id);
        if !is_root && held(memo, at).is_some() {
            continue;
        }
        let mut hasher = DefaultHasher::new();
        at.package.hash(&mut hasher);
        at.ordinal.hash(&mut hasher);
        at.path.len().hash(&mut hasher);
        for segment in &at.path {
            match segment {
                CheckedNodePathSegment::Name(name) => (0_u8, name).hash(&mut hasher),
                // Pushed above `at`, so already digested.
                CheckedNodePathSegment::Node(node) => {
                    (1_u8, held(memo, node).unwrap_or_default()).hash(&mut hasher);
                }
                CheckedNodePathSegment::Index(index) => (2_u8, index).hash(&mut hasher),
                CheckedNodePathSegment::Operand(slot) => (3_u8, slot).hash(&mut hasher),
                CheckedNodePathSegment::Dependency { package, node } => {
                    (4_u8, package, node).hash(&mut hasher);
                }
            }
        }
        let value = hasher.finish();
        if is_root {
            root = value;
        } else {
            memo.insert(std::ptr::from_ref(at), value);
        }
    }
    root
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-322-AC-260")]
    #[test]
    fn minimum_accumulation_separates_interleaved_equal_ids_in_one_bucket() {
        let ids = chain(4);
        let apart = chain(4);
        let again = chain(4);
        let mut map: IdMap<'_, (&str, u64, u64)> = [
            (&ids[4], ("a", 10, 11)),
            (&ids[3], ("a", 0, 1)),
            (&apart[4], ("a", 20, 21)),
            (&again[4], ("a", 30, 31)),
        ]
        .into_iter()
        .collect();
        let a_digest = digest(&ids[4], &mut HashMap::new(), None);
        // Force B into A's bucket without changing its real lookup bucket.
        // The real reducer must distinguish A, B, A', A'' by exact equality.
        map.by_digest.insert(a_digest, vec![0, 1, 2, 3]);
        let map = map.with_minimum_values();
        assert_eq!(map.get(&apart[4]), Some(&("a", 10, 11)));
        assert_eq!(map.get(&ids[3]), Some(&("a", 0, 1)));
        assert_eq!(map.entries[2].1, ("a", 10, 11));
        assert_eq!(map.entries[3].1, ("a", 10, 11));
        assert_eq!(map.entries[1].1, ("a", 0, 1));
    }

    fn leaf(name: &str, ordinal: u64) -> CheckedNodeId {
        CheckedNodeId {
            package: "p".into(),
            path: vec![CheckedNodePathSegment::Name(name.into())],
            ordinal,
        }
    }

    /// `depth` applications, each naming the previous one and a fresh leaf as
    /// operands, as a left-nested `x + x + ... + x` body does.
    fn chain(depth: usize) -> Vec<CheckedNodeId> {
        let mut ids = vec![leaf("x", 0)];
        for at in 1..=depth {
            let below = Arc::new(ids[ids.len() - 1].clone());
            ids.push(CheckedNodeId {
                package: "p".into(),
                path: vec![
                    CheckedNodePathSegment::Name("add".into()),
                    CheckedNodePathSegment::Node(below),
                    CheckedNodePathSegment::Node(Arc::new(leaf("x", u64::try_from(at).unwrap()))),
                ],
                ordinal: 0,
            });
        }
        ids
    }

    /// A lookup finds a value-equal id however it was built, a repeated id
    /// keeps its last value, and an id differing only below a nested operand
    /// misses.
    #[test]
    fn equal_ids_built_apart_resolve_and_a_repeat_keeps_its_last_value() {
        let ids = chain(4);
        let repeated = ids[2].clone();
        let map: IdMap<'_, usize> = ids
            .iter()
            .enumerate()
            .chain(std::iter::once((5, &repeated)))
            .map(|(at, id)| (id, at))
            .collect();
        let apart = chain(4);
        for at in [0, 1, 3, 4] {
            assert_eq!(map.get(&apart[at]), Some(&at));
        }
        assert_eq!(map.get(&apart[2]), Some(&5));
        let differs_at_the_bottom = chain_over(&leaf("x", 9), 4);
        assert_eq!(map.get(&differs_at_the_bottom), None);
    }

    fn chain_over(bottom: &CheckedNodeId, depth: usize) -> CheckedNodeId {
        let mut id = bottom.clone();
        for at in 1..=depth {
            id = CheckedNodeId {
                package: "p".into(),
                path: vec![
                    CheckedNodePathSegment::Name("add".into()),
                    CheckedNodePathSegment::Node(Arc::new(id)),
                    CheckedNodePathSegment::Node(Arc::new(leaf("x", u64::try_from(at).unwrap()))),
                ],
                ordinal: 0,
            };
        }
        id
    }

    /// Bytes allocated per id to index a nested chain and look every id up.
    fn bytes_per_id(depth: usize) -> u64 {
        let ids = chain(depth);
        let info = allocation_counter::measure(|| {
            let map: IdMap<'_, usize> = ids.iter().enumerate().map(|(at, id)| (id, at)).collect();
            for (at, id) in ids.iter().enumerate() {
                assert_eq!(map.get(id), Some(&at));
            }
        });
        info.bytes_total / (u64::try_from(depth).unwrap() + 1)
    }

    /// Indexing and looking up a chain of nested operand ids allocates a
    /// bounded number of bytes per id: doubling the chain does not raise it
    /// beyond 10%, which a comparison walking down the shared chain would.
    #[test]
    fn a_nested_chain_indexes_and_resolves_in_bytes_per_id_independent_of_depth() {
        let single = bytes_per_id(5_000);
        let double = bytes_per_id(10_000);
        assert!(single > 0, "the allocation counter observed the index");
        assert!(
            double * 10 <= single * 11,
            "bytes per id grow with the chain: {single} then {double}"
        );
    }
}
