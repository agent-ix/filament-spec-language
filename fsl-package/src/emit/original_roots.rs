// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reuse the writer's unchanged, original candidate-root identities.

use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::sync::Arc;

use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment, NativeJoinChargeKind};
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
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        count
            .checked_mul(std::mem::size_of::<(usize, Option<RootSeed<'a>>)>())
            .ok_or(fsl_package_base::EmitRefusal::UseLocationSizeOverflow { locus })?;
        budget.metadata_items(count, locus)?;
        let mut by_package = HashMap::new();
        by_package.try_reserve(count).map_err(|source| {
            fsl_package_base::EmitRefusal::UseLocationEntryAllocation {
                additional: count as u128,
                source,
                locus,
            }
        })?;
        for index in 0..count {
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            let seed = seed(index);
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            let address = Arc::as_ptr(&seed.id.package).cast::<()>() as usize;
            let entry = by_package.entry(address);
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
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
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        let address = Arc::as_ptr(&id.package).cast::<()>() as usize;
        let Some(seed) = self.by_package.get(&address).copied().flatten() else {
            return Ok(None);
        };
        if !Self::same_header(seed.id, id, budget, locus)? {
            return Ok(None);
        }
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        Ok(Some(seed.key.clone()))
    }

    #[implements("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    fn same_header(
        original: &CheckedNodeId,
        current: &CheckedNodeId,
        budget: &mut UseEmissionBudget,
        locus: SourceUseLocus,
    ) -> Result<bool, EmitRefusal> {
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        if !Arc::ptr_eq(&original.package, &current.package)
            || original.package.len() != current.package.len()
            || original.ordinal != current.ordinal
            || original.path.len() != current.path.len()
        {
            return Ok(false);
        }
        for (original, current) in original.path.iter().zip(&current.path) {
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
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
        NodeKey::new(package, vec![PathSegment::Text(alias.into())], ordinal).unwrap()
    }

    #[test]
    #[trace("FR-531-AC-65", "FR-531-AC-67", "FR-531-AC-68")]
    fn original_roots_share_only_unchanged_complete_candidate_headers() {
        let child = key("child", "Value", 0);
        let original = NodeKey::new(
            "one",
            vec![PathSegment::Text("Alias".into()), PathSegment::Node(child)],
            0,
        )
        .unwrap();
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
        let expected = NodeKey::new("one", keys[0].path(), 10).unwrap();
        assert_eq!(StructuralKeys::default().key(&changed).unwrap(), expected);
        changed = original.clone();
        changed.package = Arc::from(original.package.as_ref());
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        changed = original.clone();
        changed.path[0] = CheckedNodePathSegment::Name(Arc::from("Alias"));
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        assert_eq!(StructuralKeys::default().key(&changed).unwrap(), keys[0]);
        changed = original.clone();
        changed.path.swap(0, 1);
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        changed = original.clone();
        let CheckedNodePathSegment::Node(operand) = &original.path[1] else {
            panic!("real encoded operand")
        };
        changed.path[1] = CheckedNodePathSegment::Node(Arc::new((**operand).clone()));
        assert!(roots.key(&changed, &mut budget, locus).unwrap().is_none());
        assert_eq!(StructuralKeys::default().key(&changed).unwrap(), keys[0]);
        let unseeded = key("unknown", "Unseeded", 0);
        let unknown = ids.id(&unseeded);
        assert!(roots.key(&unknown, &mut budget, locus).unwrap().is_none());
        assert_eq!(StructuralKeys::default().key(&unknown).unwrap(), unseeded);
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
                StructuralKeys::default().key(&changed).unwrap_err(),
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
        let mut spent = None;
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
            if let Some(expected) = spent {
                assert_eq!(budget.consumed(), expected);
            }
            spent = Some(budget.consumed());
        }
    }

    #[test]
    #[trace("FR-531-AC-67", "FR-531-AC-68")]
    fn original_roots_admit_exact_setup_and_lookup_and_deny_short_allowances() {
        let key = key("one", "A", 0);
        let ids = StructuralIds::default();
        let id = ids.id(&key);
        let cancel = Cancel::new();
        let run = |limits| -> Result<_, EmitRefusal> {
            let mut budget = UseEmissionBudget::new(limits, &cancel);
            let roots = OriginalRoots::build(1, |_| RootSeed { id: &id, key: &key }, &mut budget)?;
            assert_eq!(
                roots
                    .key(&id, &mut budget, SourceUseLocus::Root(0))?
                    .unwrap(),
                key
            );
            Ok(budget.consumed())
        };
        let (work, storage) = run(super::super::EmitLimits::fixture()).unwrap();
        assert_eq!(
            run(super::super::EmitLimits::fixture().with_use_location_limits(work, storage))
                .unwrap(),
            (work, storage)
        );
        for (work, storage, kind) in [
            (work - 1, storage, NativeJoinChargeKind::Work),
            (work, storage - 1, NativeJoinChargeKind::Storage),
            (0, storage, NativeJoinChargeKind::Work),
            (work, 0, NativeJoinChargeKind::Storage),
        ] {
            let error =
                run(super::super::EmitLimits::fixture().with_use_location_limits(work, storage))
                    .unwrap_err();
            let (native, _) = error
                .native_use_charge()
                .expect("original native owner denial");
            assert_eq!(native.kind, kind);
            let fsl_package_base::EmitRefusal::UseLocationLimit { limit, .. } = error else {
                panic!("typed allowance refusal")
            };
            assert!(limit.actual() > u128::from(limit.configured_bound()));
        }
    }
}
