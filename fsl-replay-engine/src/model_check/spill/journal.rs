// SPDX-License-Identifier: AGPL-3.0-or-later
//! A single private append-only frontier segment. During reconstruction its
//! temporary suffix holds the reverse stack and is truncated before append.

use super::{failure, inject, invalid_segment, Scratch, SpillStorageError};
use ix_trace_rs::implements;
use std::fs::File;
use std::os::unix::fs::FileExt;

const STORE: &str = "frontier";
const SEGMENT: u64 = 1;

/// An unbuffered parent journal; all references are checked file offsets.
#[derive(Debug)]
pub struct Journal {
    file: Option<File>,
    len: u64,
}

impl Journal {
    /// Create the journal at first admission in this run's directory.
    pub fn new(scratch: &mut Option<Scratch>) -> Result<Self, SpillStorageError> {
        let scratch = match scratch {
            Some(scratch) => scratch,
            empty => empty.insert(Scratch::create(STORE)?),
        };
        Ok(Self {
            file: Some(scratch.create_segment(STORE, SEGMENT)?),
            len: 0,
        })
    }

    /// Offset at which the next record begins.
    pub fn len(&self) -> u64 {
        self.len
    }

    /// Whether this journal has no bytes.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn file(&self) -> Result<&File, SpillStorageError> {
        self.file.as_ref().ok_or_else(Self::invalid)
    }

    /// The stable, path-free failure for a broken journal range.
    pub fn invalid() -> SpillStorageError {
        SpillStorageError {
            segment: Some(SEGMENT),
            ..invalid_segment(STORE, "verify")
        }
    }

    /// Validate a complete range before reading any part of it.
    pub(super) fn range(&self, offset: u64, len: u64) -> Result<(), SpillStorageError> {
        offset
            .checked_add(len)
            .filter(|end| *end <= self.len)
            .map(|_| ())
            .ok_or_else(Self::invalid)
    }

    /// Stream one borrowed chunk, retaining no copy.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn append(&mut self, bytes: &[u8]) -> Result<(), SpillStorageError> {
        let end = self
            .len
            .checked_add(bytes.len() as u64)
            .ok_or_else(Self::invalid)?;
        inject(STORE, "write", Some(SEGMENT))?;
        self.file()?
            .write_all_at(bytes, self.len)
            .map_err(|error| failure(STORE, "write", error, Some(SEGMENT)))?;
        self.len = end;
        Ok(())
    }

    /// Read into the caller's reserved transfer window.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    pub fn read_at(&self, offset: u64, bytes: &mut [u8]) -> Result<(), SpillStorageError> {
        self.range(offset, bytes.len() as u64)?;
        inject(STORE, "read", Some(SEGMENT))?;
        self.file()?
            .read_exact_at(bytes, offset)
            .map_err(|error| failure(STORE, "read", error, Some(SEGMENT)))
    }

    /// Compare one emitted identity chunk to the corresponding journal range.
    #[implements("FR-126-AC-34")]
    pub fn matches(&self, offset: u64, bytes: &[u8]) -> Result<bool, SpillStorageError> {
        self.range(offset, bytes.len() as u64)?;
        let mut block = [0; 32];
        let mut at = offset;
        for chunk in bytes.chunks(block.len()) {
            self.read_at(at, &mut block[..chunk.len()])?;
            if chunk != &block[..chunk.len()] {
                return Ok(false);
            }
            at += chunk.len() as u64;
        }
        Ok(true)
    }

    /// Discard a temporary suffix without extending the segment.
    pub fn truncate(&mut self, len: u64) -> Result<(), SpillStorageError> {
        self.range(0, len)?;
        inject(STORE, "write", Some(SEGMENT))?;
        self.file()?
            .set_len(len)
            .map_err(|error| failure(STORE, "write", error, Some(SEGMENT)))?;
        self.len = len;
        Ok(())
    }

    /// Verify and close the journal, preserving the first failure.
    #[implements("FR-126-AC-35")]
    pub fn close(&mut self) -> Result<(), SpillStorageError> {
        let Some(file) = self.file.as_ref() else {
            return Ok(());
        };
        let verified = (|| {
            inject(STORE, "flush", Some(SEGMENT))?;
            file.sync_data()
                .map_err(|error| failure(STORE, "flush", error, Some(SEGMENT)))?;
            inject(STORE, "verify", Some(SEGMENT))?;
            if file
                .metadata()
                .map_err(|error| failure(STORE, "verify", error, Some(SEGMENT)))?
                .len()
                != self.len
            {
                return Err(Self::invalid());
            }
            Ok(())
        })();
        verified.and(Scratch::close_segment_at(STORE, SEGMENT, &mut self.file))
    }
}
