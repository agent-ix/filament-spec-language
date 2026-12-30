// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact membership only. Discovery order lives in the consumer's FIFO.

use super::{fault, stopped_refusal, ExpansionFailure, ModelCheckRefusal};
use filament_exact::{StorageBudget, StorageLease};
use ix_trace_rs::implements;
use std::hash::{BuildHasher, RandomState};

// The sole permanently live object's presence bit is always omitted, so
// even a full 64-bit row has at most 63 variable bits.
const EMPTY: u64 = u64::MAX;

// Both the early IR profile and FIFO use this decision. Count the old
// half-sized table during sparse growth, even though its lease is temporary.
fn dense_words(bits: u32, max_states: usize) -> Option<usize> {
    let count = 1_u64.checked_shl(bits)?.div_ceil(64);
    (bits <= u32::BITS && count <= (max_states as u64).saturating_mul(2)).then_some(count as usize)
}

pub(in crate::model_check) fn membership_bytes(bits: u32, max_states: usize) -> Option<u64> {
    if let Some(words) = dense_words(bits, max_states) {
        return (words as u64).checked_mul(8);
    }
    let states = 1_u64.checked_shl(bits)?.min(max_states as u64);
    let slots = states.checked_mul(2)?.max(4).checked_next_power_of_two()?;
    slots.checked_mul(if slots == 4 { 8 } else { 12 })
}

pub(super) struct ScalarSeen {
    bits: u32,
    words: Vec<u64>,
    lease: StorageLease,
    sparse: Option<Sparse>,
}

struct Sparse {
    budget: StorageBudget,
    hash: RandomState,
    len: usize,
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
        let sparse = dense.is_none().then(|| Sparse {
            budget: budget.clone(),
            hash: RandomState::new(),
            len: 0,
        });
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
            Some(table) => {
                self.words.is_empty() || self.words[table.slot(&self.words, key)] == EMPTY
            }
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
        if table.len >= self.words.len() / 2 {
            let count = self
                .words
                .len()
                .checked_mul(2)
                .ok_or_else(|| fault("native-scalar-seen-size-overflow"))?
                .max(4);
            // Both arrays are live during rehash. A denied growth leaves
            // membership and the old lease intact.
            let (mut next, lease) = allocate(&table.budget, count, EMPTY)?;
            for &old in &self.words {
                if old != EMPTY {
                    let i = table.slot(&next, old);
                    next[i] = old;
                }
            }
            self.words = next;
            self.lease = lease;
        }
        let i = table.slot(&self.words, key);
        if self.words[i] == EMPTY {
            self.words[i] = key;
            table.len += 1;
        }
        Ok(())
    }
}

impl Sparse {
    fn slot(&self, words: &[u64], key: u64) -> usize {
        // Power-of-two capacity, at most half occupied. Never settle a
        // collision by hash alone or traverse slots to choose a winner.
        let mask = words.len() - 1;
        let mut i = self.hash.hash_one(key) as usize & mask;
        while words[i] != EMPTY && words[i] != key {
            i = (i + 1) & mask;
        }
        i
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
        let budget = StorageBudget::new(StorageClass::Builder, 64);
        let mut seen = ScalarSeen::new(32, 3, &budget).unwrap();
        assert_eq!(membership_bytes(32, 3), Some(96));
        assert_eq!(membership_bytes(34, 10_000_000), Some(402_653_184));
        assert_eq!(membership_bytes(30, 10_000_000), Some(134_217_728));
        assert_eq!(membership_bytes(64, 3), None);
        seen.mark(0).unwrap();
        seen.mark(1).unwrap();
        assert!(seen.mark(2).is_err());
        assert_eq!(budget.live(), 32);
        assert!(!seen.fresh(0).unwrap());
        assert!(!seen.fresh(1).unwrap());
        assert!(seen.fresh(2).unwrap());
    }
}
