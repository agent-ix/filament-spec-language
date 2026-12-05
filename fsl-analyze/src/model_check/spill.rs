// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private per-run storage for model-check frontier and seen-set spill files.

use ix_trace_rs::implements;
use std::collections::HashMap;
use std::collections::VecDeque;
use std::fs::{self, File, OpenOptions};
use std::io::{self, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::FileExt;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use fsl_eval::simulation::StateKey;

#[cfg(feature = "test-support")]
thread_local! {
    static NEXT_FAILURE: std::cell::RefCell<Option<(&'static str, &'static str)>> = const {
        std::cell::RefCell::new(None)
    };
}

static NEXT_SCRATCH_ID: AtomicU64 = AtomicU64::new(0);

/// A storage failure safe to include in a model-check refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("model-check spill {store} {operation} failed: {category} (segment {segment:?})")]
pub struct SpillStorageError {
    /// The frontier or seen set.
    pub store: &'static str,
    /// The failing storage operation.
    pub operation: &'static str,
    /// Stable, path-free category for the operating-system error.
    pub category: &'static str,
    /// The segment, when the operation targets one.
    pub segment: Option<u64>,
}

/// A private directory whose lifetime belongs to one model-check run.
#[derive(Debug)]
pub(crate) struct Scratch {
    path: PathBuf,
    store: &'static str,
    removed: bool,
}

/// Exact model keys retained by spill-mode nodes through stable file offsets.
#[derive(Debug)]
pub(crate) struct StateKeyStore {
    file: Arc<File>,
}

const STATE_KEY_SEGMENT: u64 = u64::MAX;

/// A breadth-first FIFO that moves its pending node handles to disk when its
/// explicit resident-memory ceiling is crossed.
#[derive(Debug)]
pub(crate) struct Frontier {
    memory: VecDeque<usize>,
    segment: Option<File>,
    read_offset: u64,
    pending: u64,
    written: u64,
    memory_ceiling_bytes: Option<u64>,
}

/// An exact or fingerprint identity index that moves its keys to disk when
/// its resident-memory ceiling is crossed.
#[derive(Debug)]
pub(crate) struct SeenSet {
    memory: HashMap<Vec<u8>, usize>,
    key_segment: Option<File>,
    index_segment: Option<File>,
    slots: u64,
    next_index_segment: u64,
    entries: u64,
    memory_bytes: u64,
}

const INITIAL_SEEN_SLOTS: u64 = 64;
const SEEN_SLOT_BYTES: u64 = 32;

impl SeenSet {
    /// Resident identity buffers retained before this set spills.
    pub(crate) fn resident_bytes(&self) -> u64 {
        self.memory_bytes
    }
    /// Create an in-memory set; it remains file-free until it spills.
    pub(crate) fn new() -> Self {
        Self {
            memory: HashMap::new(),
            key_segment: None,
            index_segment: None,
            slots: 0,
            next_index_segment: 2,
            entries: 0,
            memory_bytes: 0,
        }
    }

    /// Find an exact key or fingerprint in memory or through the disk index.
    #[implements("FR-126-AC-34")]
    pub(crate) fn get(&mut self, identity: &[u8]) -> Result<Option<usize>, SpillStorageError> {
        if let (Some(keys), Some(index)) = (&mut self.key_segment, &mut self.index_segment) {
            let hash = seen_hash(identity);
            let mut slot = hash % self.slots;
            for _ in 0..self.slots {
                let record = read_seen_slot(index, slot, self.next_index_segment - 1)?;
                let stored_hash = u64::from_le_bytes(record[..8].try_into().expect("8 bytes"));
                if stored_hash == 0 {
                    return Ok(None);
                }
                if stored_hash == hash {
                    let offset = u64::from_le_bytes(record[8..16].try_into().expect("8 bytes"));
                    let stored_index =
                        u64::from_le_bytes(record[16..24].try_into().expect("8 bytes"));
                    let len = u64::from_le_bytes(record[24..32].try_into().expect("8 bytes"));
                    if seen_key_matches(keys, offset, len, identity)? {
                        return usize::try_from(stored_index)
                            .map(Some)
                            .map_err(|_| invalid_segment("seen-set", "verify"));
                    }
                }
                slot = (slot + 1) % self.slots;
            }
            return Err(invalid_segment("seen-set", "verify"));
        }
        Ok(self.memory.get(identity).copied())
    }

    /// Store a new identity, spilling the set when its configured resident
    /// bytes would be exceeded.
    #[implements("FR-126-AC-34")]
    pub(crate) fn insert(
        &mut self,
        identity: &[u8],
        index: usize,
        memory_ceiling_bytes: Option<u64>,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        let extra = u64::try_from(identity.len())
            .unwrap_or(u64::MAX)
            .saturating_add(48);
        if self.key_segment.is_none()
            && memory_ceiling_bytes
                .is_some_and(|ceiling| self.memory_bytes.saturating_add(extra) > ceiling)
        {
            self.spill(scratch)?;
        }
        if self.key_segment.is_some() {
            self.ensure_index_capacity(scratch)?;
            self.insert_disk(identity, index)?;
            self.entries = self.entries.saturating_add(1);
        } else {
            self.memory.insert(identity.to_vec(), index);
            self.memory_bytes = self.memory_bytes.saturating_add(extra);
        }
        Ok(())
    }

    #[implements("FR-126-AC-34")]
    fn spill(&mut self, scratch: &mut Option<Scratch>) -> Result<(), SpillStorageError> {
        if scratch.is_none() {
            *scratch = Some(Scratch::create("seen-set")?);
        }
        let mut keys = scratch
            .as_ref()
            .expect("scratch is created above")
            .create_segment("seen-set", 0)?;
        let slots = INITIAL_SEEN_SLOTS.max(
            u64::try_from(self.memory.len())
                .unwrap_or(u64::MAX)
                .saturating_mul(2)
                .next_power_of_two(),
        );
        let mut index = scratch
            .as_ref()
            .expect("scratch is created above")
            .create_segment("seen-set", 1)?;
        prepare_seen_index(&mut index, slots, 1)?;
        let entries = u64::try_from(self.memory.len()).unwrap_or(u64::MAX);
        for (identity, value) in self.memory.drain() {
            let offset = append_seen_key(&mut keys, &identity, value)?;
            place_seen_index(
                &mut index,
                slots,
                1,
                seen_hash(&identity),
                offset,
                u64::try_from(value).map_err(|_| invalid_segment("seen-set", "verify"))?,
                u64::try_from(identity.len()).unwrap_or(u64::MAX),
            )?;
        }
        verify_seen_files(&mut keys, &mut index, slots, 1)?;
        self.memory_bytes = 0;
        self.entries = entries;
        self.slots = slots;
        self.next_index_segment = 2;
        self.key_segment = Some(keys);
        self.index_segment = Some(index);
        Ok(())
    }

    fn ensure_index_capacity(
        &mut self,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        if self.entries.saturating_add(1).saturating_mul(10) <= self.slots.saturating_mul(7) {
            return Ok(());
        }
        let new_slots = self.slots.saturating_mul(2).max(INITIAL_SEEN_SLOTS);
        let mut next = scratch
            .as_ref()
            .expect("a seen set segment has scratch storage")
            .create_segment("seen-set", self.next_index_segment)?;
        self.next_index_segment = self.next_index_segment.saturating_add(1);
        prepare_seen_index(&mut next, new_slots, self.next_index_segment - 1)?;
        let old = self.index_segment.as_mut().expect("index segment exists");
        let old_segment = self.next_index_segment - 2;
        for slot in 0..self.slots {
            let record = read_seen_slot(old, slot, old_segment)?;
            let hash = u64::from_le_bytes(record[..8].try_into().expect("8 bytes"));
            if hash != 0 {
                let offset = u64::from_le_bytes(record[8..16].try_into().expect("8 bytes"));
                let index = u64::from_le_bytes(record[16..24].try_into().expect("8 bytes"));
                let len = u64::from_le_bytes(record[24..32].try_into().expect("8 bytes"));
                place_seen_index(
                    &mut next,
                    new_slots,
                    self.next_index_segment - 1,
                    hash,
                    offset,
                    index,
                    len,
                )?;
            }
        }
        verify_seen_index(&mut next, new_slots, self.next_index_segment - 1)?;
        self.index_segment = Some(next);
        self.slots = new_slots;
        Ok(())
    }

    fn insert_disk(
        &mut self,
        identity: &[u8],
        index_value: usize,
    ) -> Result<(), SpillStorageError> {
        let keys = self.key_segment.as_mut().expect("key segment exists");
        let offset = append_seen_key(keys, identity, index_value)?;
        let index = self.index_segment.as_mut().expect("index segment exists");
        place_seen_index(
            index,
            self.slots,
            self.next_index_segment - 1,
            seen_hash(identity),
            offset,
            u64::try_from(index_value).map_err(|_| invalid_segment("seen-set", "verify"))?,
            u64::try_from(identity.len()).unwrap_or(u64::MAX),
        )?;
        inject("seen-set", "flush", Some(0))?;
        keys.flush()
            .and_then(|_| index.flush())
            .map_err(|error| failure("seen-set", "flush", error, Some(0)))?;
        verify_seen_files(keys, index, self.slots, self.next_index_segment - 1)
    }

    /// Flush and close the seen-set segment.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub(crate) fn close(&mut self) -> Result<(), SpillStorageError> {
        Scratch::close_segment("seen-set", &mut self.index_segment)?;
        Scratch::close_segment("seen-set", &mut self.key_segment)
    }
}

impl Frontier {
    /// Resident handles; spilled handles are held in the segment instead.
    pub(crate) fn resident_bytes(&self) -> u64 {
        u64::try_from(self.memory.len())
            .unwrap_or(u64::MAX)
            .saturating_mul(std::mem::size_of::<usize>() as u64)
    }
    /// Create an in-memory frontier; it remains file-free until it spills.
    pub(crate) fn new(memory_ceiling_bytes: Option<u64>) -> Self {
        Self {
            memory: VecDeque::new(),
            segment: None,
            read_offset: 0,
            pending: 0,
            written: 0,
            memory_ceiling_bytes,
        }
    }

    /// Append a handle, preserving insertion order across a spill.
    #[implements("FR-126-AC-34")]
    pub(crate) fn push_back(
        &mut self,
        handle: usize,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        let handle = u64::try_from(handle).map_err(|_| SpillStorageError {
            store: "frontier",
            operation: "verify",
            category: "handle_out_of_range",
            segment: Some(0),
        })?;
        if self.segment.is_none()
            && self.memory_ceiling_bytes.is_some_and(|ceiling| {
                self.memory
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<u64>())
                    > usize::try_from(ceiling).unwrap_or(usize::MAX)
            })
        {
            self.spill(scratch)?;
        }
        if let Some(segment) = &mut self.segment {
            inject("frontier", "write", Some(0))?;
            segment
                .seek(SeekFrom::End(0))
                .and_then(|_| segment.write_all(&handle.to_le_bytes()))
                .map_err(|error| failure("frontier", "write", error, Some(0)))?;
            inject("frontier", "flush", Some(0))?;
            segment
                .flush()
                .map_err(|error| failure("frontier", "flush", error, Some(0)))?;
            inject("frontier", "verify", Some(0))?;
            let expected = self.written.saturating_add(1).saturating_mul(8);
            if segment
                .metadata()
                .map_err(|error| failure("frontier", "verify", error, Some(0)))?
                .len()
                != expected
            {
                return Err(invalid_segment("frontier", "verify"));
            }
            self.written = self.written.saturating_add(1);
        } else {
            self.memory
                .push_back(usize::try_from(handle).map_err(|_| SpillStorageError {
                    store: "frontier",
                    operation: "verify",
                    category: "handle_out_of_range",
                    segment: Some(0),
                })?);
        }
        self.pending = self.pending.saturating_add(1);
        Ok(())
    }

    /// Take the oldest handle, restoring the exact breadth-first order.
    #[implements("FR-126-AC-34")]
    pub(crate) fn pop_front(&mut self) -> Result<Option<usize>, SpillStorageError> {
        if self.pending == 0 {
            return Ok(None);
        }
        let value = if let Some(segment) = &mut self.segment {
            inject("frontier", "read", Some(0))?;
            let mut bytes = [0; 8];
            segment
                .seek(SeekFrom::Start(self.read_offset))
                .and_then(|_| segment.read_exact(&mut bytes))
                .map_err(|error| failure("frontier", "read", error, Some(0)))?;
            self.read_offset = self.read_offset.saturating_add(8);
            usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| SpillStorageError {
                store: "frontier",
                operation: "verify",
                category: "handle_out_of_range",
                segment: Some(0),
            })?
        } else {
            self.memory
                .pop_front()
                .expect("pending memory handle exists")
        };
        self.pending -= 1;
        Ok(Some(value))
    }

    /// Read the next batch without consuming it. The caller consumes each
    /// handle with `pop_front` as its breadth-first result is committed.
    #[implements("FR-126-AC-34")]
    pub(crate) fn peek_front(&mut self, limit: usize) -> Result<Vec<usize>, SpillStorageError> {
        let count = usize::try_from(self.pending)
            .unwrap_or(usize::MAX)
            .min(limit);
        if let Some(segment) = &mut self.segment {
            inject("frontier", "read", Some(0))?;
            segment
                .seek(SeekFrom::Start(self.read_offset))
                .map_err(|error| failure("frontier", "read", error, Some(0)))?;
            let mut handles = Vec::with_capacity(count);
            for _ in 0..count {
                let mut bytes = [0; 8];
                segment
                    .read_exact(&mut bytes)
                    .map_err(|error| failure("frontier", "read", error, Some(0)))?;
                handles.push(usize::try_from(u64::from_le_bytes(bytes)).map_err(|_| {
                    SpillStorageError {
                        store: "frontier",
                        operation: "verify",
                        category: "handle_out_of_range",
                        segment: Some(0),
                    }
                })?);
            }
            Ok(handles)
        } else {
            Ok(self.memory.iter().take(count).copied().collect())
        }
    }

    /// Whether no unconsumed node handles remain.
    #[implements("FR-126-AC-34")]
    pub(crate) fn is_empty(&self) -> bool {
        self.pending == 0
    }

    /// Move the current frontier into a segment and release its resident
    /// handles before appending the crossing item.
    #[implements("FR-126-AC-34")]
    fn spill(&mut self, scratch: &mut Option<Scratch>) -> Result<(), SpillStorageError> {
        if scratch.is_none() {
            *scratch = Some(Scratch::create("frontier")?);
        }
        let mut segment = scratch
            .as_ref()
            .expect("scratch is created above")
            .create_segment("frontier", 0)?;
        for handle in self.memory.drain(..) {
            inject("frontier", "write", Some(0))?;
            let handle = u64::try_from(handle).map_err(|_| SpillStorageError {
                store: "frontier",
                operation: "verify",
                category: "handle_out_of_range",
                segment: Some(0),
            })?;
            segment
                .write_all(&handle.to_le_bytes())
                .map_err(|error| failure("frontier", "write", error, Some(0)))?;
        }
        inject("frontier", "flush", Some(0))?;
        segment
            .flush()
            .map_err(|error| failure("frontier", "flush", error, Some(0)))?;
        inject("frontier", "verify", Some(0))?;
        if segment
            .metadata()
            .map_err(|error| failure("frontier", "verify", error, Some(0)))?
            .len()
            != self.pending.saturating_mul(8)
        {
            return Err(invalid_segment("frontier", "verify"));
        }
        self.written = self.pending;
        self.segment = Some(segment);
        Ok(())
    }

    /// Flush and close the frontier segment.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub(crate) fn close(&mut self) -> Result<(), SpillStorageError> {
        Scratch::close_segment("frontier", &mut self.segment)
    }
}

impl Scratch {
    /// Create private scratch lazily, only after a run needs to spill.
    #[implements("FR-126-AC-34", "FR-126-AC-35", "NFR-139-AC-1")]
    pub(crate) fn create(store: &'static str) -> Result<Self, SpillStorageError> {
        inject(store, "create", None)?;
        let base = std::env::temp_dir();
        for _ in 0..32 {
            let nonce = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_or(0, |duration| duration.as_nanos());
            let id = NEXT_SCRATCH_ID.fetch_add(1, Ordering::Relaxed);
            let path = base.join(format!("fsl-model-check-{nonce:x}-{id:x}"));
            match fs::create_dir(&path) {
                Ok(()) => {
                    #[cfg(unix)]
                    if let Err(error) =
                        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
                    {
                        let _ = fs::remove_dir_all(&path);
                        return Err(failure(store, "create", error, None));
                    }
                    return Ok(Self {
                        path,
                        store,
                        removed: false,
                    });
                }
                Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
                Err(error) => return Err(failure(store, "create", error, None)),
            }
        }
        Err(SpillStorageError {
            store,
            operation: "create",
            category: "other",
            segment: None,
        })
    }

    /// Create one new segment file in this run's scratch directory.
    pub(crate) fn create_segment(
        &self,
        store: &'static str,
        segment: u64,
    ) -> Result<File, SpillStorageError> {
        inject(store, "create", Some(segment))?;
        let path = self.path.join(format!("{store}-{segment:016x}.bin"));
        OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .open(path)
            .map_err(|error| failure(store, "create", error, Some(segment)))
    }

    /// Create the exact-key spool inside the run's private scratch directory.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub(crate) fn create_state_key_store(&self) -> Result<StateKeyStore, SpillStorageError> {
        Ok(StateKeyStore {
            file: Arc::new(self.create_segment("seen-set", STATE_KEY_SEGMENT)?),
        })
    }

    /// Remove this run's scratch before returning its model-check result.
    #[implements("FR-126-AC-34")]
    pub(crate) fn remove(&mut self) -> Result<(), SpillStorageError> {
        inject(self.store, "remove", None)?;
        fs::remove_dir_all(&self.path)
            .map_err(|error| failure(self.store, "remove", error, None))?;
        self.removed = true;
        Ok(())
    }

    /// Flush and close a segment before deleting the run directory.
    pub(crate) fn close_segment(
        store: &'static str,
        segment: &mut Option<File>,
    ) -> Result<(), SpillStorageError> {
        let Some(file) = segment else {
            return Ok(());
        };
        inject(store, "close", Some(0))?;
        file.sync_all()
            .map_err(|error| failure(store, "close", error, Some(0)))?;
        *segment = None;
        Ok(())
    }
}

impl StateKeyStore {
    /// Append one canonical state key and return its stable byte range.
    #[implements("FR-126-AC-34")]
    pub(crate) fn append(&mut self, key: &[u8]) -> Result<(u64, u64), SpillStorageError> {
        inject("seen-set", "write", Some(STATE_KEY_SEGMENT))?;
        let offset = self
            .file
            .metadata()
            .map_err(|error| failure("seen-set", "verify", error, Some(STATE_KEY_SEGMENT)))?
            .len();
        let len = u64::try_from(key.len()).unwrap_or(u64::MAX);
        write_at_all(&self.file, &len.to_le_bytes(), offset)
            .and_then(|_| write_at_all(&self.file, key, offset.saturating_add(8)))
            .map_err(|error| failure("seen-set", "write", error, Some(STATE_KEY_SEGMENT)))?;
        Ok((offset.saturating_add(8), len))
    }

    /// Keep an exact certificate key as a range in the run's state-key spool.
    pub(crate) fn reference(&self, offset: u64, len: u64) -> Result<StateKey, SpillStorageError> {
        let len = usize::try_from(len).map_err(|_| invalid_segment("seen-set", "read"))?;
        StateKey::from_file_range(Arc::clone(&self.file), offset, len)
            .map_err(|error| failure("seen-set", "read", error, Some(STATE_KEY_SEGMENT)))
    }

    /// Read one canonical state key by its stable byte range.
    #[implements("FR-126-AC-34")]
    pub(crate) fn read(&self, offset: u64, len: u64) -> Result<Vec<u8>, SpillStorageError> {
        inject("seen-set", "read", Some(STATE_KEY_SEGMENT))?;
        let len = usize::try_from(len).map_err(|_| invalid_segment("seen-set", "read"))?;
        let mut bytes = vec![0; len];
        let mut read = 0;
        while read < bytes.len() {
            let at = offset.saturating_add(u64::try_from(read).unwrap_or(u64::MAX));
            let count = self
                .file
                .read_at(&mut bytes[read..], at)
                .map_err(|error| failure("seen-set", "read", error, Some(STATE_KEY_SEGMENT)))?;
            if count == 0 {
                return Err(invalid_segment("seen-set", "read"));
            }
            read = read.saturating_add(count);
        }
        Ok(bytes)
    }
}

fn write_at_all(file: &File, mut bytes: &[u8], mut offset: u64) -> io::Result<()> {
    while !bytes.is_empty() {
        let written = file.write_at(bytes, offset)?;
        if written == 0 {
            return Err(io::Error::new(
                io::ErrorKind::WriteZero,
                "state-key spool write made no progress",
            ));
        }
        bytes = &bytes[written..];
        offset = offset.saturating_add(u64::try_from(written).unwrap_or(u64::MAX));
    }
    Ok(())
}

impl Drop for Scratch {
    fn drop(&mut self) {
        if !self.removed {
            let _ = fs::remove_dir_all(&self.path);
        }
    }
}

fn seen_hash(identity: &[u8]) -> u64 {
    let hash = identity.iter().fold(0xcbf29ce484222325_u64, |hash, byte| {
        (hash ^ u64::from(*byte)).wrapping_mul(0x100000001b3)
    });
    hash.max(1)
}

fn prepare_seen_index(index: &mut File, slots: u64, segment: u64) -> Result<(), SpillStorageError> {
    inject("seen-set", "write", Some(segment))?;
    index
        .set_len(slots.saturating_mul(SEEN_SLOT_BYTES))
        .and_then(|_| index.seek(SeekFrom::Start(0)).map(|_| ()))
        .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
    inject("seen-set", "flush", Some(segment))?;
    index
        .flush()
        .map_err(|error| failure("seen-set", "flush", error, Some(segment)))?;
    verify_seen_index(index, slots, segment)
}

fn append_seen_key(
    keys: &mut File,
    identity: &[u8],
    value: usize,
) -> Result<u64, SpillStorageError> {
    let segment = 0;
    let offset = keys
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(segment)))?
        .len();
    let len = u64::try_from(identity.len()).unwrap_or(u64::MAX);
    let value = u64::try_from(value).map_err(|_| invalid_segment("seen-set", "write"))?;
    inject("seen-set", "write", Some(segment))?;
    keys.seek(SeekFrom::End(0))
        .and_then(|_| keys.write_all(&len.to_le_bytes()))
        .and_then(|_| keys.write_all(&value.to_le_bytes()))
        .and_then(|_| keys.write_all(identity))
        .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
    Ok(offset)
}

fn seen_key_matches(
    keys: &mut File,
    offset: u64,
    expected_len: u64,
    identity: &[u8],
) -> Result<bool, SpillStorageError> {
    let segment = 0;
    inject("seen-set", "read", Some(segment))?;
    let mut header = [0; 16];
    keys.seek(SeekFrom::Start(offset))
        .and_then(|_| keys.read_exact(&mut header))
        .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
    let stored_len = u64::from_le_bytes(header[..8].try_into().expect("8 bytes"));
    if stored_len != expected_len {
        return Err(invalid_segment("seen-set", "verify"));
    }
    if usize::try_from(stored_len).ok() != Some(identity.len()) {
        return Ok(false);
    }
    let mut buffer = [0; 4096];
    let mut compared = 0;
    while compared < identity.len() {
        let count = (identity.len() - compared).min(buffer.len());
        keys.read_exact(&mut buffer[..count])
            .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
        if buffer[..count] != identity[compared..compared + count] {
            return Ok(false);
        }
        compared += count;
    }
    Ok(true)
}

fn read_seen_slot(
    index: &mut File,
    slot: u64,
    segment: u64,
) -> Result<[u8; 32], SpillStorageError> {
    inject("seen-set", "read", Some(segment))?;
    let mut bytes = [0; 32];
    index
        .seek(SeekFrom::Start(slot.saturating_mul(SEEN_SLOT_BYTES)))
        .and_then(|_| index.read_exact(&mut bytes))
        .map_err(|error| failure("seen-set", "read", error, Some(segment)))?;
    Ok(bytes)
}

fn place_seen_index(
    index: &mut File,
    slots: u64,
    segment: u64,
    hash: u64,
    offset: u64,
    value: u64,
    len: u64,
) -> Result<(), SpillStorageError> {
    if slots == 0 || hash == 0 {
        return Err(invalid_segment("seen-set", "verify"));
    }
    let mut slot = hash % slots;
    let mut record = [0; 32];
    record[..8].copy_from_slice(&hash.to_le_bytes());
    record[8..16].copy_from_slice(&offset.to_le_bytes());
    record[16..24].copy_from_slice(&value.to_le_bytes());
    record[24..32].copy_from_slice(&len.to_le_bytes());
    for _ in 0..slots {
        let existing = read_seen_slot(index, slot, segment)?;
        if u64::from_le_bytes(existing[..8].try_into().expect("8 bytes")) == 0 {
            inject("seen-set", "write", Some(segment))?;
            index
                .seek(SeekFrom::Start(slot.saturating_mul(SEEN_SLOT_BYTES)))
                .and_then(|_| index.write_all(&record))
                .map_err(|error| failure("seen-set", "write", error, Some(segment)))?;
            return Ok(());
        }
        slot = (slot + 1) % slots;
    }
    Err(invalid_segment("seen-set", "verify"))
}

fn verify_seen_index(index: &mut File, slots: u64, segment: u64) -> Result<(), SpillStorageError> {
    inject("seen-set", "verify", Some(segment))?;
    if index
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(segment)))?
        .len()
        != slots.saturating_mul(SEEN_SLOT_BYTES)
    {
        return Err(invalid_segment("seen-set", "verify"));
    }
    Ok(())
}

fn verify_seen_files(
    keys: &mut File,
    index: &mut File,
    slots: u64,
    index_segment: u64,
) -> Result<(), SpillStorageError> {
    let len = keys
        .metadata()
        .map_err(|error| failure("seen-set", "verify", error, Some(0)))?
        .len();
    if len != 0 && len < 16 {
        return Err(invalid_segment("seen-set", "verify"));
    }
    verify_seen_index(index, slots, index_segment)
}

#[implements("FR-126-AC-35")]
fn failure(
    store: &'static str,
    operation: &'static str,
    error: io::Error,
    segment: Option<u64>,
) -> SpillStorageError {
    SpillStorageError {
        store,
        operation,
        category: match error.kind() {
            io::ErrorKind::PermissionDenied => "permission-denied",
            io::ErrorKind::InvalidData | io::ErrorKind::UnexpectedEof => "invalid-data",
            io::ErrorKind::StorageFull => "no-space",
            _ => "other",
        },
        segment,
    }
}

fn invalid_segment(store: &'static str, operation: &'static str) -> SpillStorageError {
    SpillStorageError {
        store,
        operation,
        category: "invalid-data",
        segment: Some(0),
    }
}

#[cfg(feature = "test-support")]
/// Inject one matching storage failure into the next EN-1 model-check run.
pub fn inject_failure_once(store: &'static str, operation: &'static str) {
    NEXT_FAILURE.with(|next| *next.borrow_mut() = Some((store, operation)));
}

fn inject(
    store: &'static str,
    operation: &'static str,
    segment: Option<u64>,
) -> Result<(), SpillStorageError> {
    #[cfg(feature = "test-support")]
    if NEXT_FAILURE.with(|next| {
        let mut next = next.borrow_mut();
        if *next == Some((store, operation)) {
            next.take().is_some()
        } else {
            false
        }
    }) {
        return Err(SpillStorageError {
            store,
            operation,
            category: "other",
            segment,
        });
    }
    let _ = (store, operation, segment);
    Ok(())
}

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt;
