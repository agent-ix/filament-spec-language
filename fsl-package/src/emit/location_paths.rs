// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker locations' child-index paths, interned as one tree. A checker path
//! is as long as its position is deep, so a copy per position grows with the
//! square of the nesting depth; the tree holds each shared step once.

use std::collections::HashMap;

use filament_contract_model::{CheckedKeyOrdinal, NativeJoinChargeKind};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_semantics::check::{SourceUseBudget, SourceUseLocus, SourceUseRefusal};
use ix_trace_rs::implements;

use super::EmitRefusal;

struct Payment<'b> {
    budget: Option<&'b mut dyn SourceUseBudget<Error = EmitRefusal>>,
    locus: SourceUseLocus,
}

impl Payment<'_> {
    fn charge(&mut self, kind: NativeJoinChargeKind, amount: u128) -> Result<(), EmitRefusal> {
        if let Some(budget) = &mut self.budget {
            budget.charge(kind, amount, self.locus)?;
        }
        Ok(())
    }

    fn overflow(&self) -> EmitRefusal {
        super::source_use_refusal(SourceUseRefusal::SizeOverflow(self.locus))
    }

    fn reserve<T>(&mut self, values: &mut Vec<T>) -> Result<(), EmitRefusal> {
        if values.capacity() == 0 {
            self.charge(NativeJoinChargeKind::Storage, 1)?;
        }
        self.charge(NativeJoinChargeKind::Storage, 1)?;
        if self.budget.is_some() && values.len() == values.capacity() {
            let required = values.len().checked_add(1).ok_or_else(|| self.overflow())?;
            let capacity = values
                .capacity()
                .checked_mul(2)
                .unwrap_or(required)
                .max(required)
                .max(4);
            let requested = capacity
                .checked_mul(std::mem::size_of::<T>())
                .ok_or_else(|| self.overflow())?;
            values
                .try_reserve_exact(capacity - values.len())
                .map_err(|_| {
                    super::source_use_refusal(SourceUseRefusal::Allocation {
                        requested: requested as u128,
                        locus: self.locus,
                    })
                })?;
        }
        Ok(())
    }

    fn map_slot<K: Eq + std::hash::Hash, V>(
        &mut self,
        values: &mut HashMap<K, V>,
    ) -> Result<(), EmitRefusal> {
        if values.capacity() == 0 {
            self.charge(NativeJoinChargeKind::Storage, 1)?;
        }
        self.charge(NativeJoinChargeKind::Storage, 1)?;
        if self.budget.is_some() {
            values.try_reserve(1).map_err(|source| {
                super::source_use_refusal(SourceUseRefusal::EntryAllocation {
                    additional: 1,
                    source,
                    locus: self.locus,
                })
            })?;
        }
        Ok(())
    }
}

/// One step of the tree: the path `parent` extended by the child index `index`.
pub(super) struct Step {
    pub(super) parent: usize,
    pub(super) index: usize,
    /// Steps from the empty path to here, this one included.
    pub(super) depth: usize,
}

/// Interned paths, equal for equal index sequences whatever their origin and
/// however their links were built.
#[derive(Default)]
pub(super) struct Paths<'g> {
    addresses: HashMap<usize, usize>,
    // Keep memoized link addresses alive, including independently built paths.
    retained: Vec<RetainedLocation<'g>>,
    children: HashMap<(usize, usize), usize>,
    // Entry zero is the empty path; every step follows its parent.
    steps: Vec<Step>,
}

enum RetainedLocation<'g> {
    Owned { _location: Location },
    Borrowed { _location: &'g Location },
}

impl<'g> Paths<'g> {
    /// The least relative change from `previous` to `current`, computed over
    /// interned links without materializing either expanded path.
    pub(super) fn delta(
        &self,
        previous: usize,
        current: usize,
    ) -> Option<(u64, Vec<CheckedKeyOrdinal>)> {
        self.delta_paid(
            previous,
            current,
            Payment {
                budget: None,
                locus: SourceUseLocus::Root(0),
            },
        )
        .ok()
        .flatten()
    }

    #[implements("FR-531-AC-66", "FR-531-AC-68")]
    pub(super) fn delta_using(
        &self,
        previous: usize,
        current: usize,
        budget: &mut impl SourceUseBudget<Error = EmitRefusal>,
        locus: SourceUseLocus,
    ) -> Result<Option<(u64, Vec<CheckedKeyOrdinal>)>, EmitRefusal> {
        self.delta_paid(
            previous,
            current,
            Payment {
                budget: Some(budget),
                locus,
            },
        )
    }

    fn delta_paid(
        &self,
        mut previous: usize,
        mut current: usize,
        mut payment: Payment<'_>,
    ) -> Result<Option<(u64, Vec<CheckedKeyOrdinal>)>, EmitRefusal> {
        let mut up = 0_u64;
        let mut down = Vec::new();
        while previous != current {
            payment.charge(NativeJoinChargeKind::Work, 1)?;
            let (Some(left), Some(right)) = (self.step(previous), self.step(current)) else {
                return Ok(None);
            };
            if left.depth >= right.depth {
                previous = left.parent;
                up = up.checked_add(1).ok_or_else(|| payment.overflow())?;
            } else {
                let index = u64::try_from(right.index).map_err(|_| payment.overflow())?;
                payment.reserve(&mut down)?;
                down.push(if index <= super::protocol_locations::MAX_SAFE {
                    CheckedKeyOrdinal::Safe(index)
                } else {
                    let bytes = u128::from(index.ilog10()) + 1;
                    payment.charge(NativeJoinChargeKind::Work, bytes)?;
                    payment.charge(NativeJoinChargeKind::Storage, bytes)?;
                    CheckedKeyOrdinal::BeyondSafe(index.to_string().into())
                });
                current = right.parent;
            }
        }
        payment.charge(NativeJoinChargeKind::Work, down.len() as u128)?;
        down.reverse();
        Ok(Some((up, down)))
    }

    /// The id of `location`'s path. Costs the links no earlier call has seen.
    pub(super) fn intern(&mut self, location: &Location) -> usize {
        self.intern_paid(location, || RetainedLocation::Owned { _location: location.clone() }, Payment { budget: None, locus: SourceUseLocus::Root(0) }).expect("a retained live path has representable depth and legacy interning has no resource callback")
    }

    #[implements("FR-531-AC-66", "FR-531-AC-68")]
    pub(super) fn intern_using(
        &mut self,
        location: &'g Location,
        budget: &mut impl SourceUseBudget<Error = EmitRefusal>,
        locus: SourceUseLocus,
    ) -> Result<usize, EmitRefusal> {
        self.intern_paid(
            location,
            || RetainedLocation::Borrowed {
                _location: location,
            },
            Payment {
                budget: Some(budget),
                locus,
            },
        )
    }

    fn intern_paid(
        &mut self,
        location: &Location,
        retain: impl FnOnce() -> RetainedLocation<'g>,
        mut payment: Payment<'_>,
    ) -> Result<usize, EmitRefusal> {
        payment.charge(NativeJoinChargeKind::Work, 1)?;
        if self.steps.is_empty() {
            payment.reserve(&mut self.steps)?;
            self.steps.push(Step {
                parent: 0,
                index: 0,
                depth: 0,
            });
        }
        if let Some(address) = location.chain_address() {
            if let Some(known) = self.addresses.get(&address) {
                return Ok(*known);
            }
            payment.reserve(&mut self.retained)?;
            self.retained.push(retain());
        }
        let mut pending = Vec::new();
        let mut parent = 0;
        for (address, index) in location.ancestry() {
            payment.charge(NativeJoinChargeKind::Work, 1)?;
            if let Some(known) = self.addresses.get(&address) {
                parent = *known;
                break;
            }
            payment.reserve(&mut pending)?;
            pending.push((address, index));
        }
        for (address, index) in pending.into_iter().rev() {
            payment.charge(NativeJoinChargeKind::Work, 1)?;
            let child = if let Some(child) = self.children.get(&(parent, index)) {
                *child
            } else {
                let child = self.steps.len();
                let depth = self.steps[parent]
                    .depth
                    .checked_add(1)
                    .ok_or_else(|| payment.overflow())?;
                payment.reserve(&mut self.steps)?;
                payment.map_slot(&mut self.children)?;
                self.steps.push(Step {
                    parent,
                    index,
                    depth,
                });
                self.children.insert((parent, index), child);
                child
            };
            payment.map_slot(&mut self.addresses)?;
            self.addresses.insert(address, child);
            parent = child;
        }
        Ok(parent)
    }

    /// The last step of the path `id`.
    pub(super) fn step(&self, id: usize) -> Option<&Step> {
        self.steps.get(id)
    }

    /// Each interned path's place, by id, in the lexicographic order of the
    /// index sequences (a path before its extensions): the source order of the
    /// positions.
    pub(super) fn lexicographic_ranks(&self) -> Vec<usize> {
        let mut edges: Vec<(usize, usize, usize)> = self
            .steps
            .iter()
            .enumerate()
            .skip(1)
            .map(|(child, step)| (step.parent, step.index, child))
            .collect();
        edges.sort_unstable();
        let mut ranks = vec![0; self.steps.len()];
        let mut pending: Vec<usize> = (!self.steps.is_empty()).then_some(0).into_iter().collect();
        let mut next = 0;
        while let Some(at) = pending.pop() {
            ranks[at] = next;
            next += 1;
            let first = edges.partition_point(|edge| edge.0 < at);
            let end = edges.partition_point(|edge| edge.0 <= at);
            pending.extend(edges[first..end].iter().rev().map(|edge| edge.2));
        }
        ranks
    }
}

#[cfg(test)]
mod tests {
    use filament_semantic_value::location::ExpressionOwner;

    use super::*;

    fn at(path: &[usize]) -> Location {
        Location::at(ExpressionOwner::Expression, path)
    }

    /// Ranks order paths as their index sequences order: a prefix before its
    /// extensions and siblings by index, whatever order they were interned in.
    /// Equal paths built apart are one path.
    #[test]
    fn ranks_follow_the_index_sequences_and_equal_paths_share_an_id() {
        let mut paths = Paths::default();
        let ids: Vec<usize> = [
            &[1, 0][..],
            &[0, 2],
            &[],
            &[1],
            &[0],
            &[0, 2, 7],
            &[0, 10],
            &[1, 0],
        ]
        .into_iter()
        .map(|path| paths.intern(&at(path)))
        .collect();
        assert_eq!(ids[0], ids[7]);
        let ranks = paths.lexicographic_ranks();
        let ranked: Vec<usize> = ids.iter().map(|&id| ranks[id]).collect();
        // [] [0] [0,2] [0,2,7] [0,10] [1] [1,0]
        assert_eq!(ranked, [6, 2, 0, 5, 1, 3, 4, 6]);
    }

    /// A path shares its parent's steps: a chain interned at every position
    /// holds one step per level and the empty path.
    #[test]
    fn a_chain_interned_at_every_position_holds_one_step_per_level() {
        let mut paths = Paths::default();
        let mut location = at(&[]);
        for _ in 0..1_000 {
            location = location.child(1);
            paths.intern(&location);
        }
        assert_eq!(paths.lexicographic_ranks().len(), 1_001);
    }
}
