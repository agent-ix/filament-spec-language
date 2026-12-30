// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact membership only. Discovery order lives in the consumer's FIFO.

use super::{fault, stopped_refusal, ExpansionFailure, ModelCheckRefusal};
use filament_exact::{StorageBudget, StorageLease};
use fsl_eval_kernel::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;
use std::collections::hash_map::RandomState;

// The sole permanently live object's presence bit is always omitted, so
// even a full 64-bit row has at most 63 variable bits.
const EMPTY: u64 = u64::MAX;

// Both the early IR profile and FIFO use this decision. Sparse membership
// retains a compact key vector and the shared exact-handle index.
fn dense_words(bits: u32, max_states: usize) -> Option<usize> {
    let count = 1_u64.checked_shl(bits)?.div_ceil(64);
    (bits <= u32::BITS && count <= (max_states as u64).saturating_mul(2)).then_some(count as usize)
}

pub(in crate::model_check) fn membership_bytes(bits: u32, max_states: usize) -> Option<u64> {
    if let Some(words) = dense_words(bits, max_states) {
        return (words as u64).checked_mul(8);
    }
    let states = usize::try_from(1_u64.checked_shl(bits)?.min(max_states as u64)).ok()?;
    sparse_peak_bytes(states)
}

pub(super) struct ScalarSeen {
    bits: u32,
    words: Vec<u64>,
    lease: StorageLease,
    sparse: Option<Sparse>,
}

struct Sparse {
    budget: StorageBudget,
    keys: Vec<u64>,
    index: StateKeyIndex,
    lease: StorageLease,
}

fn sparse_retained_bytes(key_capacity: usize, index_capacity: usize) -> Option<usize> {
    key_capacity.checked_mul(size_of::<u64>())?.checked_add(
        StateKeyIndex::<RandomState>::resident_bytes_for_capacity(index_capacity).ok()?,
    )
}

// Growth replaces both compact arrays while their old allocation remains
// live. Compute each logarithmic capacity transition, not every state, and
// report the largest old-plus-new peak needed before reaching `states`.
fn sparse_peak_bytes(states: usize) -> Option<u64> {
    let mut key_capacity = 0_usize;
    let mut index_capacity = 0_usize;
    let mut indexed_states = 0_usize;
    let mut peak = 0_usize;

    while indexed_states < states {
        let next_len = if index_capacity == 0 {
            1
        } else {
            key_capacity.min(index_capacity / 2).checked_add(1)?
        };
        if next_len > states {
            break;
        }
        let next_key_capacity = if next_len > key_capacity {
            key_capacity.checked_mul(2)?.max(4).max(next_len)
        } else {
            key_capacity
        };
        let index = StateKeyIndex::<RandomState>::default();
        let next_index_capacity = index.planned_capacity_for(next_len).ok()?;
        let old_bytes = sparse_retained_bytes(key_capacity, index_capacity)?;
        let new_bytes = sparse_retained_bytes(next_key_capacity, next_index_capacity)?;
        peak = peak.max(old_bytes.checked_add(new_bytes)?);
        key_capacity = next_key_capacity;
        index_capacity = next_index_capacity;
        indexed_states = next_len;
    }

    u64::try_from(peak).ok()
}

fn allocate(
    budget: &StorageBudget,
    count: usize,
    fill: u64,
) -> Result<(Vec<u64>, StorageLease), ModelCheckRefusal> {
    let bytes = |n: usize| {
        n.checked_mul(size_of::<u64>())
            .ok_or_else(|| fault("native-scalar-seen-size-overflow"))
    };
    let requested = bytes(count)?;
    let mut lease = budget.reserve(requested as u64).map_err(stopped_refusal)?;
    let mut words = Vec::new();
    words.try_reserve_exact(count).map_err(|_| {
        ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(requested))
    })?;
    lease
        .resize(bytes(words.capacity())? as u64)
        .map_err(stopped_refusal)?;
    words.resize(count, fill);
    Ok((words, lease))
}

#[implements("FR-1070-AC-1")]
impl ScalarSeen {
    pub(super) fn new(
        bits: u32,
        max_states: usize,
        budget: &StorageBudget,
    ) -> Result<Self, ModelCheckRefusal> {
        if bits >= u64::BITS {
            return Err(fault("native-scalar-key-width-out-of-range"));
        }
        let dense = dense_words(bits, max_states);
        let (words, lease) = if let Some(count) = dense {
            allocate(budget, count, 0)?
        } else {
            allocate(budget, 0, EMPTY)?
        };
        let sparse = if dense.is_none() {
            let (_, sparse_lease) = allocate(budget, 0, EMPTY)?;
            Some(Sparse {
                budget: budget.clone(),
                keys: Vec::new(),
                index: StateKeyIndex::default(),
                lease: sparse_lease,
            })
        } else {
            None
        };
        Ok(Self {
            bits,
            words,
            lease,
            sparse,
        })
    }

    pub(super) fn fresh(&self, key: u64) -> Result<bool, ModelCheckRefusal> {
        if key >= 1_u64 << self.bits {
            return Err(fault("native-scalar-key-out-of-range"));
        }
        Ok(match &self.sparse {
            None => self.words[(key / 64) as usize] & (1 << (key % 64)) == 0,
            Some(table) => table.index.get(&key, |index| &table.keys[index]).is_none(),
        })
    }

    /// Called only for an admitted, fresh key after the search-bound checks.
    pub(super) fn mark(&mut self, key: u64) -> Result<(), ModelCheckRefusal> {
        if key >= 1_u64 << self.bits {
            return Err(fault("native-scalar-key-out-of-range"));
        }
        let Some(table) = &mut self.sparse else {
            self.words[(key / 64) as usize] |= 1 << (key % 64);
            return Ok(());
        };
        if table.index.contains_key(&key, |index| &table.keys[index]) {
            return Ok(());
        }
        let next_len = table
            .keys
            .len()
            .checked_add(1)
            .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?;
        let next_index_capacity = table
            .index
            .planned_capacity_for(1)
            .map_err(|_| fault("native-scalar-seen-size-overflow"))?;
        let needs_growth =
            next_len > table.keys.capacity() || next_index_capacity > table.index.capacity();
        if needs_growth {
            let next_key_capacity = if next_len > table.keys.capacity() {
                table
                    .keys
                    .capacity()
                    .checked_mul(2)
                    .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?
                    .max(4)
                    .max(next_len)
            } else {
                table.keys.capacity()
            };
            let key_bytes = next_key_capacity
                .checked_mul(size_of::<u64>())
                .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?;
            let index_bytes =
                StateKeyIndex::<RandomState>::resident_bytes_for_capacity(next_index_capacity)
                    .map_err(|_| fault("native-scalar-seen-size-overflow"))?;
            let requested = key_bytes
                .checked_add(index_bytes)
                .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?;
            // Admit the complete replacement before allocating. The current
            // lease stays live until the replacement is complete, accounting
            // for old and new arrays together during growth.
            let mut next_lease = table
                .budget
                .reserve(
                    u64::try_from(requested)
                        .map_err(|_| fault("native-scalar-seen-size-overflow"))?,
                )
                .map_err(stopped_refusal)?;
            let mut next_keys = Vec::new();
            next_keys
                .try_reserve_exact(next_key_capacity)
                .map_err(|_| {
                    ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(requested))
                })?;
            next_keys.extend_from_slice(&table.keys);
            next_lease
                .resize(
                    u64::try_from(
                        next_keys
                            .capacity()
                            .checked_mul(size_of::<u64>())
                            .and_then(|bytes| bytes.checked_add(index_bytes))
                            .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?,
                    )
                    .map_err(|_| fault("native-scalar-seen-size-overflow"))?,
                )
                .map_err(stopped_refusal)?;

            let mut next_index = StateKeyIndex::default();
            next_index.try_reserve(next_len).map_err(|_| {
                ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(requested))
            })?;
            for (index, old) in next_keys.iter().enumerate().take(table.keys.len()) {
                let inserted = next_index
                    .try_insert(old, index, |existing| &next_keys[existing])
                    .map_err(|_| {
                        ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(
                            requested,
                        ))
                    })?;
                debug_assert!(inserted);
            }
            next_keys.try_reserve(1).map_err(|_| {
                ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(requested))
            })?;
            next_keys.push(key);
            let inserted = next_index
                .try_insert(&key, next_len - 1, |index| &next_keys[index])
                .map_err(|_| {
                    ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(requested))
                })?;
            debug_assert!(inserted);
            let actual_bytes = next_keys
                .capacity()
                .checked_mul(size_of::<u64>())
                .and_then(|bytes| bytes.checked_add(next_index.resident_capacity_bytes()))
                .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?;
            next_lease
                .resize(
                    u64::try_from(actual_bytes)
                        .map_err(|_| fault("native-scalar-seen-size-overflow"))?,
                )
                .map_err(stopped_refusal)?;
            table.keys = next_keys;
            table.index = next_index;
            table.lease = next_lease;
        } else {
            let inserted = table
                .index
                .try_insert(&key, table.keys.len(), |index| &table.keys[index])
                .map_err(|_| {
                    ModelCheckRefusal::StateUnobservable(ExpansionFailure::allocation(0))
                })?;
            if inserted {
                table.keys.push(key);
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::StorageClass;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-1")]
    fn dense_padding_and_sparse_high_bits_are_checked() {
        let budget = StorageBudget::new(StorageClass::Builder, 1 << 20);
        let mut dense = ScalarSeen::new(5, 32, &budget).unwrap();
        assert!(dense.sparse.is_none());
        assert!(dense.fresh(32).is_err());
        assert!(dense.fresh(31).unwrap());
        dense.mark(31).unwrap();
        assert!(!dense.fresh(31).unwrap());
        let mut wide = ScalarSeen::new(63, 1024, &budget).unwrap();
        assert!(wide.fresh(1 << 63).is_err());
        for i in 0..512 {
            for key in [i, i | (1 << 62)] {
                assert!(wide.fresh(key).unwrap());
                wide.mark(key).unwrap();
            }
        }
        for i in 0..512 {
            assert!(!wide.fresh(i).unwrap());
            assert!(!wide.fresh(i | (1 << 62)).unwrap());
        }
        drop((wide, dense));
        assert_eq!(budget.live(), 0);
    }

    #[test]
    #[trace("FR-1070-AC-1")]
    fn sparse_growth_reserves_old_and_new_tables_together() {
        let old_bytes = 4 * size_of::<u64>()
            + StateKeyIndex::<RandomState>::resident_bytes_for_capacity(4).unwrap();
        let new_bytes = 4 * size_of::<u64>()
            + StateKeyIndex::<RandomState>::resident_bytes_for_capacity(8).unwrap();
        let budget = StorageBudget::new(StorageClass::Builder, (old_bytes + new_bytes - 1) as u64);
        let mut seen = ScalarSeen::new(32, 3, &budget).unwrap();
        assert_eq!(
            membership_bytes(32, 3),
            Some((old_bytes + new_bytes) as u64)
        );
        assert_eq!(
            membership_bytes(30, 10_000_000),
            Some((1_u64 << 24) * size_of::<u64>() as u64)
        );
        assert_eq!(membership_bytes(34, 3), membership_bytes(30, 3));
        assert!(
            membership_bytes(34, 10_000_000).unwrap() > membership_bytes(30, 10_000_000).unwrap()
        );
        assert_eq!(membership_bytes(64, 3), None);
        seen.mark(0).unwrap();
        seen.mark(1).unwrap();
        assert!(seen.mark(2).is_err());
        assert_eq!(budget.live(), old_bytes as u64);
        assert!(!seen.fresh(0).unwrap());
        assert!(!seen.fresh(1).unwrap());
        assert!(seen.fresh(2).unwrap());
    }
}
