// SPDX-License-Identifier: AGPL-3.0-or-later
//! Order the evaluator's original root payloads with the completed disk index.
//! Insertions append keys in declaration order. After the last lookup the
//! hash slots are free for one fixed-size file range per distinct root.

use super::{
    failure, inject, invalid_segment, slot_offset, verify_seen_files, SeenSet, SpillStorageError,
};
use ix_trace_rs::implements;
use std::cmp::Ordering;
use std::fs::File;
use std::os::unix::fs::FileExt;

type Result<T> = std::result::Result<T, SpillStorageError>;

#[cfg(feature = "test-support")]
thread_local! {
    static WORKSPACE_PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(feature = "test-support")]
pub(super) fn observe(bytes: usize) {
    WORKSPACE_PEAK.with(|peak| peak.set(peak.get().max(bytes)));
}

struct Order<'a> {
    keys: &'a File,
    index: &'a File,
    segment: u64,
}

impl SeenSet {
    /// Root ordering destroys the old hash layout. Reuse both files for
    /// the retained graph without holding another directory or open index.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn reset_root_index(&mut self) -> Result<()> {
        if let (Some(keys), Some(handles), Some(index)) = (
            &mut self.key_segment_writer,
            &mut self.handle_segment,
            &mut self.index_segment,
        ) {
            let segment = self.next_index_segment - 1;
            for (file, number) in [(keys, 0), (handles, 1), (&mut *index, segment)] {
                inject("seen-set", "write", Some(number))?;
                file.set_len(0)
                    .map_err(|error| failure("seen-set", "write", error, Some(number)))?;
            }
            super::prepare_seen_index(index, self.slots, segment)?;
            self.entries = 0;
        } else if self.key_segment.is_some()
            || self.handle_segment.is_some()
            || self.index_segment.is_some()
        {
            return Err(invalid_segment("seen-set", "verify"));
        } else {
            self.memory.clear();
        }
        Ok(())
    }

    /// Measure a live bounded root store, including the actual scratch path
    /// capacity and the larger of the sorting and resize workspaces.
    #[cfg(feature = "test-support")]
    pub fn root_storage_bytes(&self, scratch: &super::Scratch) -> u64 {
        assert_eq!(self.memory.capacity(), 0);
        assert!(self.key_segment.is_some() && self.index_segment.is_some());
        let resident = std::mem::size_of_val(self)
            + size_of::<Option<super::Scratch>>()
            + scratch.path.capacity();
        let temporary = WORKSPACE_PEAK.with(std::cell::Cell::take);
        (resident + temporary) as u64
    }

    /// Finish initial coalescing by ordering original evaluator payloads by
    /// canonical key. Reset the hash layout or close before any further use.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    pub fn order_roots<T>(&mut self, roots: &mut [(usize, T)]) -> Result<()> {
        self.order_payloads(roots, |item| Some(item.0), None)
    }

    /// Kernel payloads carry no ordinal. Transfer the sorted disk handles
    /// directly to the journal before the hash layout is reset.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    pub fn order_payloads<T>(
        &mut self,
        roots: &mut [T],
        ordinal: impl Fn(&T) -> Option<usize>,
        journal: Option<&mut super::Journal>,
    ) -> Result<()> {
        if !self.memory.is_empty() || self.entries != roots.len() as u64 {
            return Err(invalid_segment("seen-set", "verify"));
        }
        if roots.is_empty() || (roots.len() == 1 && journal.is_none()) {
            return Ok(());
        }
        let (Some(keys), Some(index)) = (&mut self.key_segment_writer, &mut self.index_segment)
        else {
            return Err(invalid_segment("seen-set", "verify"));
        };
        let segment = self.next_index_segment - 1;
        let order = Order {
            keys,
            index,
            segment,
        };
        let mut offset = 0;
        for (position, root) in roots.iter().enumerate() {
            let [len, first] = order.read_pair(keys, 0, offset)?;
            if ordinal(root).is_some_and(|expected| first != expected as u64) {
                return Err(invalid_segment("seen-set", "verify"));
            }
            let start = offset
                .checked_add(16)
                .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
            order.write(position, [start, len])?;
            offset = start
                .checked_add(len)
                .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
        }
        if keys
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, Some(0)))?
            .len()
            != offset
        {
            return Err(invalid_segment("seen-set", "verify"));
        }
        // Iterative heapsort uses neither a resident permutation nor a recursion stack.
        for parent in (0..roots.len() / 2).rev() {
            order.sift(roots, parent)?;
        }
        for last in (1..roots.len()).rev() {
            order.swap(roots, 0, last)?;
            order.sift(&mut roots[..last], 0)?;
        }
        if let Some(journal) = journal {
            for position in 0..roots.len() {
                let [start, len] = order.read(position)?;
                let header = start
                    .checked_sub(16)
                    .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
                let [stored_len, handle] = order.read_pair(keys, 0, header)?;
                if stored_len != len {
                    return Err(invalid_segment("seen-set", "verify"));
                }
                journal.append(&handle.to_le_bytes())?;
            }
        }
        inject("seen-set", "flush", Some(segment))?;
        index
            .sync_data()
            .map_err(|error| failure("seen-set", "flush", error, Some(segment)))?;
        verify_seen_files(keys, index, self.slots, segment)
    }
}

impl Order<'_> {
    fn read_pair(&self, file: &File, segment: u64, offset: u64) -> Result<[u64; 2]> {
        let mut bytes = [0; 16];
        inject("seen-set", "read", Some(segment))?;
        file.read_exact_at(&mut bytes, offset)
            .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
        Ok([
            u64::from_le_bytes(bytes[..8].try_into().expect("8 bytes")),
            u64::from_le_bytes(bytes[8..].try_into().expect("8 bytes")),
        ])
    }

    fn read(&self, at: usize) -> Result<[u64; 2]> {
        self.read_pair(self.index, self.segment, slot_offset(at as u64)?)
    }

    fn write(&self, at: usize, [start, len]: [u64; 2]) -> Result<()> {
        let mut bytes = [0; 16];
        bytes[..8].copy_from_slice(&start.to_le_bytes());
        bytes[8..].copy_from_slice(&len.to_le_bytes());
        inject("seen-set", "write", Some(self.segment))?;
        self.index
            .write_all_at(&bytes, slot_offset(at as u64)?)
            .map_err(|error| failure("seen-set", "write", error, Some(self.segment)))
    }

    #[implements("FR-126-AC-34")]
    fn less(&self, left: usize, right: usize) -> Result<bool> {
        let [a, a_len] = self.read(left)?;
        let [b, b_len] = self.read(right)?;
        let mut blocks = [[0; 32]; 2];
        #[cfg(feature = "test-support")]
        observe(
            std::mem::size_of_val(self)
                + 4 * std::mem::size_of_val(&a)
                + std::mem::size_of_val(&blocks),
        );
        let common = a_len.min(b_len);
        let mut at = 0;
        while at < common {
            let n = (common - at).min(32) as usize;
            for (block, start) in blocks.iter_mut().zip([a, b]) {
                let offset = start
                    .checked_add(at)
                    .ok_or_else(|| invalid_segment("seen-set", "verify"))?;
                inject("seen-set", "read", Some(0))?;
                self.keys
                    .read_exact_at(&mut block[..n], offset)
                    .map_err(|error| failure("seen-set", "read", error, Some(0)))?;
            }
            match blocks[0][..n].cmp(&blocks[1][..n]) {
                Ordering::Equal => at += n as u64,
                Ordering::Less => return Ok(true),
                Ordering::Greater => return Ok(false),
            }
        }
        Ok(a_len < b_len)
    }

    fn swap<T>(&self, roots: &mut [T], a: usize, b: usize) -> Result<()> {
        let left = self.read(a)?;
        self.write(a, self.read(b)?)?;
        self.write(b, left)?;
        roots.swap(a, b);
        Ok(())
    }

    fn sift<T>(&self, roots: &mut [T], mut parent: usize) -> Result<()> {
        while parent < roots.len() / 2 {
            let left = 2 * parent + 1;
            let right = left + 1;
            let child = if right < roots.len() && self.less(left, right)? {
                right
            } else {
                left
            };
            if !self.less(parent, child)? {
                break;
            }
            self.swap(roots, parent, child)?;
            parent = child;
        }
        Ok(())
    }
}
