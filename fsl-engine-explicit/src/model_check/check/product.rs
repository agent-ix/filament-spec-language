// SPDX-License-Identifier: AGPL-3.0-or-later
//! One composite identity at a time, streamed into a reusable file when
//! bounded. The exact state is already present in the original expansion.

use super::{fingerprint, BoundedState, FingerprintOptions, ProductKey};
use fsl_engine_kernel::model_check::spill::{Journal, Scratch, SeenSet, SpillStorageError};
use ix_trace_rs::implements;

/// The original, in-memory identity supplied by the evaluator. Compare
/// slices directly in root and successor ordering, without a second copy
/// or the file-transfer buffers used by general StateKey ordering.
pub(super) struct Original(pub(super) super::StateKey);

impl std::ops::Deref for Original {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

impl PartialEq for Original {
    fn eq(&self, other: &Self) -> bool {
        self.0.as_bytes() == other.0.as_bytes()
    }
}

impl Eq for Original {}

impl PartialOrd for Original {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Original {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.as_bytes().cmp(other.0.as_bytes())
    }
}

// The state's bytes are borrowed from the original candidate. Reserve the
// largest digest and the streaming writer in addition to the common stores.
pub(super) const WORKSPACE: u64 = (size_of::<Identity>() + 16) as u64;

#[derive(Default)]
pub(super) struct Identity {
    memory: Vec<u8>,
    disk: Option<Journal>,
}

impl Identity {
    #[implements("FR-126-AC-34")]
    fn append(&mut self, bytes: &[u8]) -> Result<(), SpillStorageError> {
        match &mut self.disk {
            Some(journal) => Journal::append(journal, bytes),
            None => {
                self.memory.extend_from_slice(bytes);
                Ok(())
            }
        }
    }

    fn number(&mut self, value: usize) -> Result<(), SpillStorageError> {
        self.append(&(value as u64).to_le_bytes())
    }

    #[implements("FR-126-AC-33", "FR-126-AC-34")]
    pub(super) fn lookup(
        &mut self,
        product: ProductKey<'_>,
        options: Option<FingerprintOptions>,
        ceiling: Option<u64>,
        scratch: &mut Option<Scratch>,
        seen: &mut SeenSet,
    ) -> Result<Option<usize>, SpillStorageError> {
        if let Some(journal) = &mut self.disk {
            if !Journal::is_empty(journal) {
                Journal::truncate(journal, 0)?;
            }
        } else if ceiling.is_some() {
            self.disk = Some(Journal::new(scratch)?);
        } else {
            self.memory.clear();
        }
        let (state, monitor, distance, canonical) = product;
        let digest = options.map(|fp| fingerprint(fp, state));
        let state = digest.as_deref().unwrap_or(state);
        self.append(b"FSL-product-key-v1")?;
        self.number(state.len())?;
        self.append(state)?;
        self.number(monitor.len())?;
        for state in monitor {
            self.number(state.index())?;
        }
        self.number(distance)?;
        self.number(canonical.len())?;
        for state in canonical {
            match state {
                BoundedState::Open { remaining } => {
                    self.append(&[0])?;
                    self.append(&remaining.to_le_bytes())?;
                }
                BoundedState::Idle => self.append(&[1])?,
                BoundedState::Accept => self.append(&[2])?,
                BoundedState::Reject => self.append(&[3])?,
            }
        }
        match &self.disk {
            Some(journal) => seen.get_range(journal, 0, journal.len()),
            None => seen.get(&self.memory),
        }
    }

    #[implements("FR-126-AC-34")]
    pub(super) fn insert(
        &self,
        handle: usize,
        seen: &mut SeenSet,
        scratch: &mut Option<Scratch>,
    ) -> Result<(), SpillStorageError> {
        match &self.disk {
            Some(journal) => seen.insert_range(journal, 0, journal.len(), handle, scratch),
            None => seen.insert(&self.memory, handle, None, scratch),
        }
    }

    pub(super) fn len(&self) -> u64 {
        self.disk
            .as_ref()
            .map_or(self.memory.len() as u64, Journal::len)
    }

    #[implements("FR-126-AC-35")]
    pub(super) fn close(&mut self) -> Result<(), SpillStorageError> {
        self.disk.as_mut().map_or(Ok(()), Journal::close)
    }
}
