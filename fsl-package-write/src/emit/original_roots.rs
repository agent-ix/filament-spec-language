// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reuse the writer's unchanged, original candidate-root identities.

use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::sync::Arc;

use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
use filament_exact::NodeKey;
use fsl_semantics::check::{SourceUseBudget, SourceUseLocus};
use ix_trace_rs::implements;

use super::{Candidate, EmitRefusal};
use crate::UseEmissionBudget;

#[derive(Clone, Copy)]
struct RootSeed<'a> {
    id: &'a CheckedNodeId,
    key: &'a NodeKey,
}

/// A package address locates a guarded producer fact, never a semantic rank.
/// None is a permanently ambiguous address and always takes the old reader.
pub(super) struct OriginalRoots<'a> {
    by_package: HashMap<usize, Option<RootSeed<'a>>>,
}

impl<'a> OriginalRoots<'a> {
    #[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    pub(super) fn new<'g>(
        order: &[&'a Candidate<'g>],
        budget: &mut UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        Self::build(
            order.len(),
            |index| {
                let candidate = order[index];
                // Use the final pair: an interned alias rekeys both fields.
                RootSeed {
                    id: &candidate.id,
                    key: &candidate.key,
                }
            },
            budget,
        )
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    fn build(
        count: usize,
        mut seed: impl FnMut(usize) -> RootSeed<'a>,
        budget: &mut UseEmissionBudget,
    ) -> Result<Self, EmitRefusal> {
        let locus = SourceUseLocus::Root(0);
        budget.visit(1, locus)?;
        count
            .checked_mul(std::mem::size_of::<(usize, Option<RootSeed<'a>>)>())
            .ok_or(fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus })?;
        let mut by_package = HashMap::new();
        by_package.try_reserve(count).map_err(|source| {
            fsl_package_base::EmitRefusal::UseLocationEntryAllocation {
                additional: count as u128,
                source,
                locus,
            }
        })?;
        for index in 0..count {
            budget.visit(1, locus)?;
            let seed = seed(index);
            budget.visit(1, locus)?;
            let address = Arc::as_ptr(&seed.id.package).cast::<()>() as usize;
            let entry = by_package.entry(address);
            budget.visit(1, locus)?;
            match entry {
                Entry::Vacant(entry) => {
                    entry.insert(Some(seed));
                }
                Entry::Occupied(mut entry) => {
                    entry.insert(None);
                }
            }
        }
        Ok(Self { by_package })
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    pub(super) fn key(
        &self,
        id: &CheckedNodeId,
        budget: &mut UseEmissionBudget,
        locus: SourceUseLocus,
    ) -> Result<Option<NodeKey>, EmitRefusal> {
        budget.visit(1, locus)?;
        let address = Arc::as_ptr(&id.package).cast::<()>() as usize;
        let Some(seed) = self.by_package.get(&address).copied().flatten() else {
            return Ok(None);
        };
        if !Self::same_header(seed.id, id, budget, locus)? {
            return Ok(None);
        }
        budget.visit(1, locus)?;
        Ok(Some(seed.key.clone()))
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    fn same_header(
        original: &CheckedNodeId,
        current: &CheckedNodeId,
        budget: &mut UseEmissionBudget,
        locus: SourceUseLocus,
    ) -> Result<bool, EmitRefusal> {
        budget.visit(1, locus)?;
        if !Arc::ptr_eq(&original.package, &current.package)
            || original.package.len() != current.package.len()
            || original.ordinal != current.ordinal
            || original.path.len() != current.path.len()
        {
            return Ok(false);
        }
        for (original, current) in original.path.iter().zip(&current.path) {
            budget.visit(1, locus)?;
            let same = match (original, current) {
                (CheckedNodePathSegment::Name(a), CheckedNodePathSegment::Name(b)) => {
                    Arc::ptr_eq(a, b) && a.len() == b.len()
                }
                (CheckedNodePathSegment::Node(a), CheckedNodePathSegment::Node(b)) => {
                    Arc::ptr_eq(a, b)
                }
                _ => false,
            };
            if !same {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire_id::{StructuralIds, StructuralKeys, WireIdError};
    use filament_exact::{Cancel, PathSegment};
    use ix_trace_rs::trace;

    fn key(package: &str, alias: &str, ordinal: u64) -> NodeKey {
        crate::emit::tests::node_key(package, vec![PathSegment::Text(alias.into())], ordinal)
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    fn original_roots_share_only_unchanged_complete_candidate_headers() {
        let (bounds, storage) = crate::emit::tests::execution();
        let child = key("child", "Value", 0);
        let original = crate::emit::tests::node_key(
            "one",
            vec![PathSegment::Text("Alias".into()), PathSegment::Node(child)],
            0,
        );
        let keys = [
            original,
            key("two", "Alias", 0),
            key("one", "Other", 0),
            key("one", "Alias", 1),
        ];
        let ids = StructuralIds::default();
        let encoded: Vec<_> = keys.iter().map(|key| ids.id(key)).collect();
        let cancel = Cancel::new();
        let mut budget = UseEmissionBudget::new(super::super::EmitLimits::fixture(), &cancel);
        let roots = OriginalRoots::build(
            keys.len(),
            |at| RootSeed {
                id: &encoded[at],
                key: &keys[at],
            },
            &mut budget,
        )
        .unwrap();
        let locus = SourceUseLocus::Root(0);
        for (id, key) in encoded.iter().zip(&keys) {
            for _ in 0..2 {
                let found = roots.key(&id.clone(), &mut budget, locus).unwrap().unwrap();
                assert_eq!(found, *key);
                assert!(
                    std::ptr::eq(found.package(), key.package()),
                    "the original root allocation is retained"
                );
            }
        }
        let original = &encoded[0];
        let mut changed = original.clone();
        changed.ordinal += 10;
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        let expected = crate::emit::tests::node_key("one", segments(keys[0].view()), 10);
        assert_eq!(
            StructuralKeys::default()
                .key(&changed, &bounds, &storage)
                .unwrap(),
            expected
        );
        changed = original.clone();
        changed.package = Arc::from(original.package.as_ref());
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        changed = original.clone();
        changed.path[0] = CheckedNodePathSegment::Name(Arc::from("Alias"));
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        assert_eq!(
            StructuralKeys::default()
                .key(&changed, &bounds, &storage)
                .unwrap(),
            keys[0]
        );
        changed = original.clone();
        changed.path.swap(0, 1);
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        changed = original.clone();
        let CheckedNodePathSegment::Node(operand) = &original.path[1] else {
            panic!("real encoded operand")
        };
        changed.path[1] = CheckedNodePathSegment::Node(Arc::new((**operand).clone()));
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        assert_eq!(
            StructuralKeys::default()
                .key(&changed, &bounds, &storage)
                .unwrap(),
            keys[0]
        );
        let unseeded = key("unknown", "Unseeded", 0);
        let unknown = ids.id(&unseeded);
        assert!(roots.key(&unknown, &mut budget, locus).unwrap().is_none());
        assert_eq!(
            StructuralKeys::default()
                .key(&unknown, &bounds, &storage)
                .unwrap(),
            unseeded
        );
        for (segment, expected) in [
            (
                CheckedNodePathSegment::Index(3),
                WireIdError::NoGraph { index: 3 },
            ),
            (
                CheckedNodePathSegment::Operand(4),
                WireIdError::OperandSlot { slot: 4 },
            ),
            (
                CheckedNodePathSegment::Dependency {
                    package: "dep".into(),
                    node: 5,
                },
                WireIdError::DependencyPosition {
                    package: "dep".into(),
                    node: 5,
                },
            ),
        ] {
            changed = original.clone();
            changed.path[0] = segment;
            assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
            assert_eq!(
                StructuralKeys::default()
                    .key(&changed, &bounds, &storage)
                    .unwrap_err(),
                expected
            );
        }
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-68")]
    fn original_roots_keep_duplicate_addresses_ambiguous_in_every_order() {
        let keys = [key("one", "A", 0), key("two", "B", 0)];
        let ids = StructuralIds::default();
        let encoded = [ids.id(&keys[0]), ids.id(&keys[1])];
        let cancel = Cancel::new();
        for order in [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]] {
            let mut budget = UseEmissionBudget::new(super::super::EmitLimits::fixture(), &cancel);
            let roots = OriginalRoots::build(
                order.len(),
                |at| RootSeed {
                    id: &encoded[order[at]],
                    key: &keys[order[at]],
                },
                &mut budget,
            )
            .unwrap();
            assert!(roots
                .key(&encoded[0], &mut budget, SourceUseLocus::Root(0))
                .unwrap()
                .is_none());
            let found = roots
                .key(&encoded[1], &mut budget, SourceUseLocus::Root(0))
                .unwrap()
                .unwrap();
            assert_eq!(found, keys[1]);
        }
    }

    #[test]
    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    fn original_roots_admit_setup_and_lookup_and_stop_on_a_cancelled_handle() {
        let key = key("one", "A", 0);
        let ids = StructuralIds::default();
        let id = ids.id(&key);
        let cancel = Cancel::new();
        let mut budget = UseEmissionBudget::new(super::super::EmitLimits::fixture(), &cancel);
        let roots =
            OriginalRoots::build(1, |_| RootSeed { id: &id, key: &key }, &mut budget).unwrap();
        assert_eq!(
            roots
                .key(&id, &mut budget, SourceUseLocus::Root(0))
                .unwrap()
                .unwrap(),
            key
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let stopped = |refusal: EmitRefusal| {
            matches!(
                refusal,
                EmitRefusal::Stopped(stop) if *stop == filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Deadline
                }
            )
        };
        assert!(stopped(
            roots
                .key(&id, &mut budget, SourceUseLocus::Root(0))
                .unwrap_err()
        ));
        let mut cancelled = UseEmissionBudget::new(super::super::EmitLimits::fixture(), &cancel);
        assert!(stopped(
            OriginalRoots::build(1, |_| RootSeed { id: &id, key: &key }, &mut cancelled)
                .err()
                .expect("a cancelled handle refuses the setup")
        ));
    }

    /// The owned direct path of `key`, rebuilt from its borrowed view.
    fn segments(key: filament_exact::NodeKeyView<'_>) -> Vec<filament_exact::PathSegment> {
        key.path()
            .map(|segment| match segment {
                filament_exact::PathSegmentView::Text(text) => {
                    filament_exact::PathSegment::Text(text.to_owned())
                }
                filament_exact::PathSegmentView::Node(operand) => {
                    filament_exact::PathSegment::Node(crate::emit::tests::node_key(
                        operand.package(),
                        segments(operand),
                        operand.ordinal(),
                    ))
                }
            })
            .collect()
    }
}
