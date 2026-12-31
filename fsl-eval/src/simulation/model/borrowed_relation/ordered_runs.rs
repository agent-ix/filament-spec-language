// SPDX-License-Identifier: AGPL-3.0-or-later
//! Temporary parent-order runs. Only file offsets move during the merge.

use std::cmp::Ordering;
use std::fs::File;
use std::io::{Read, Seek, SeekFrom, Write};
use std::ops::Range;
use std::os::unix::fs::FileExt;

use filament_exact::StorageLease;
use fsl_eval_kernel::exact_key_index::{ExactKeyAccessError, ExactKeyView};
use fsl_foundation::diagnostic::CatalogCode;
use ix_trace_rs::implements;

use super::{stop, EvalContext, ExpansionFailure, NativeRowOrdinal, BROKEN};

pub(super) const TILE_ROWS: usize = 64;
const WINDOW: usize = 256;
const HEADER: usize = 40;
const LEVELS: usize = usize::BITS as usize;

#[cfg(test)]
thread_local! {
    static RUNS_OPENED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static SCRATCH_DENIED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(super) fn take_opened_for_test() -> usize {
    RUNS_OPENED.replace(0)
}

#[cfg(test)]
pub(super) fn with_scratch_denied_for_test<T>(denied: bool, run: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            SCRATCH_DENIED.set(self.0);
        }
    }
    let _reset = Reset(SCRATCH_DENIED.replace(denied));
    run()
}

pub(super) struct OrderedRuns {
    records: File,
    end: u64,
    pending: Vec<u64>,
    levels: [Option<Run>; LEVELS],
    _workspace: StorageLease,
}

struct Record {
    occurrence: NativeRowOrdinal,
    transition: Range<u64>,
    post: Range<u64>,
    payload: Range<u64>,
}

struct Run {
    offsets: File,
    remaining: usize,
}

impl Run {
    fn next(&mut self) -> Result<Option<u64>, ExpansionFailure> {
        if self.remaining == 0 {
            return Ok(None);
        }
        let mut bytes = [0; 8];
        self.offsets.read_exact(&mut bytes).map_err(spill_failure)?;
        self.remaining -= 1;
        Ok(Some(u64::from_le_bytes(bytes)))
    }
}

impl OrderedRuns {
    pub(super) const WORKSPACE_BYTES: usize =
        std::mem::size_of::<Self>() + TILE_ROWS * std::mem::size_of::<u64>() + 2 * WINDOW;

    pub(super) fn new(eval: &EvalContext<'_>) -> Result<Option<Self>, ExpansionFailure> {
        #[cfg(test)]
        if SCRATCH_DENIED.get() {
            return Ok(None);
        }
        let Ok(records) = tempfile::tempfile() else {
            return Ok(None);
        };
        let workspace = eval
            .builder()
            .reserve(Self::WORKSPACE_BYTES as u64)
            .map_err(ExpansionFailure::from_stop)?;
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(TILE_ROWS)
            .map_err(|_| ExpansionFailure::allocation(TILE_ROWS * std::mem::size_of::<u64>()))?;
        #[cfg(test)]
        RUNS_OPENED.set(RUNS_OPENED.get() + 1);
        Ok(Some(Self {
            records,
            end: 0,
            pending,
            levels: std::array::from_fn(|_| None),
            _workspace: workspace,
        }))
    }

    /// Append the already-written projection and the producer's compact output.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn push(
        &mut self,
        occurrence: NativeRowOrdinal,
        transition: &[u8],
        post: &impl ExactKeyView,
        payload: &[&[u8]],
        eval: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let transition_len = u64::try_from(transition.len()).map_err(|_| stop(BROKEN))?;
        let post_len = post.exact_len().map_err(|_| stop(BROKEN))?;
        let payload_len = payload
            .iter()
            .try_fold(0_u64, |total, part| {
                total.checked_add(u64::try_from(part.len()).ok()?)
            })
            .ok_or_else(|| stop(BROKEN))?;
        let start = self.end;
        self.end = start
            .checked_add(HEADER as u64)
            .and_then(|end| end.checked_add(transition_len))
            .and_then(|end| end.checked_add(post_len))
            .and_then(|end| end.checked_add(payload_len))
            .ok_or_else(|| stop(BROKEN))?;
        let mut header = [0; HEADER];
        header[..16].copy_from_slice(&occurrence.0.to_le_bytes());
        header[16..24].copy_from_slice(&transition_len.to_le_bytes());
        header[24..32].copy_from_slice(&post_len.to_le_bytes());
        header[32..40].copy_from_slice(&payload_len.to_le_bytes());
        self.records.write_all(&header).map_err(spill_failure)?;
        self.records.write_all(transition).map_err(spill_failure)?;
        post.visit_chunks(&mut |chunk| {
            self.records
                .write_all(chunk)
                .map_err(|_| ExactKeyAccessError::Write)
        })
        .map_err(|_| spill_error())?;
        for part in payload {
            self.records.write_all(part).map_err(spill_failure)?;
        }

        let (mut left, mut right) = (0, self.pending.len());
        while left < right {
            let middle = left + (right - left) / 2;
            if compare(&self.records, start, self.pending[middle], eval)?.is_lt() {
                right = middle;
            } else {
                left = middle + 1;
            }
        }
        self.pending.insert(left, start);
        if self.pending.len() == TILE_ROWS {
            self.flush(eval)?;
        }
        Ok(())
    }

    fn flush(&mut self, eval: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        if self.pending.is_empty() {
            return Ok(());
        }
        let mut offsets = tempfile::tempfile().map_err(spill_failure)?;
        for offset in &self.pending {
            offsets
                .write_all(&offset.to_le_bytes())
                .map_err(spill_failure)?;
        }
        offsets.seek(SeekFrom::Start(0)).map_err(spill_failure)?;
        let mut run = Run {
            offsets,
            remaining: self.pending.len(),
        };
        self.pending.clear();
        for level in &mut self.levels {
            let Some(previous) = level.take() else {
                *level = Some(run);
                return Ok(());
            };
            run = merge(&self.records, previous, run, eval)?;
        }
        Err(stop(BROKEN))
    }

    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn publish<E: From<ExpansionFailure>>(
        mut self,
        eval: &mut EvalContext<'_>,
        mut emit: impl FnMut(NativeRowOrdinal, &[u8], &mut EvalContext<'_>) -> Result<(), E>,
    ) -> Result<(), E> {
        self.flush(eval)?;
        let mut levels = self.levels.into_iter().flatten();
        let Some(mut ordered) = levels.next() else {
            return Ok(());
        };
        for run in levels {
            ordered = merge(&self.records, ordered, run, eval)?;
        }
        while let Some(offset) = ordered.next()? {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let record = read_record(&self.records, offset)?;
            let bytes = record.payload.end - record.payload.start;
            let _lease = eval
                .builder()
                .reserve(bytes)
                .map_err(ExpansionFailure::from_stop)?;
            let payload = read_bytes(&self.records, record.payload)?;
            emit(record.occurrence, &payload, eval)?;
        }
        Ok(())
    }
}

fn merge(
    file: &File,
    mut left: Run,
    mut right: Run,
    eval: &EvalContext<'_>,
) -> Result<Run, ExpansionFailure> {
    let remaining = left
        .remaining
        .checked_add(right.remaining)
        .ok_or_else(|| stop(BROKEN))?;
    let mut offsets = tempfile::tempfile().map_err(spill_failure)?;
    let mut a = left.next()?;
    let mut b = right.next()?;
    while let (Some(first), Some(second)) = (a, b) {
        if compare(file, first, second, eval)?.is_gt() {
            offsets
                .write_all(&second.to_le_bytes())
                .map_err(spill_failure)?;
            b = right.next()?;
        } else {
            offsets
                .write_all(&first.to_le_bytes())
                .map_err(spill_failure)?;
            a = left.next()?;
        }
    }
    let (mut head, mut tail) = if a.is_some() { (a, left) } else { (b, right) };
    while let Some(offset) = head {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        offsets
            .write_all(&offset.to_le_bytes())
            .map_err(spill_failure)?;
        head = tail.next()?;
    }
    offsets.seek(SeekFrom::Start(0)).map_err(spill_failure)?;
    Ok(Run { offsets, remaining })
}

fn read_record(file: &File, offset: u64) -> Result<Record, ExpansionFailure> {
    let mut header = [0; HEADER];
    file.read_exact_at(&mut header, offset)
        .map_err(spill_failure)?;
    let occurrence = NativeRowOrdinal(u128::from_le_bytes(header[..16].try_into().unwrap()));
    let length = |bytes: &[u8]| u64::from_le_bytes(bytes.try_into().unwrap());
    let transition = range(
        offset
            .checked_add(HEADER as u64)
            .ok_or_else(|| stop(BROKEN))?,
        length(&header[16..24]),
    )?;
    let post = range(transition.end, length(&header[24..32]))?;
    let payload = range(post.end, length(&header[32..40]))?;
    Ok(Record {
        occurrence,
        transition,
        post,
        payload,
    })
}

fn range(start: u64, length: u64) -> Result<Range<u64>, ExpansionFailure> {
    Ok(start..start.checked_add(length).ok_or_else(|| stop(BROKEN))?)
}

fn read_bytes(file: &File, bytes: Range<u64>) -> Result<Vec<u8>, ExpansionFailure> {
    let length = usize::try_from(bytes.end - bytes.start).map_err(|_| stop(BROKEN))?;
    let mut buffer = Vec::new();
    buffer
        .try_reserve_exact(length)
        .map_err(|_| ExpansionFailure::allocation(length))?;
    buffer.resize(length, 0);
    file.read_exact_at(&mut buffer, bytes.start)
        .map_err(spill_failure)?;
    Ok(buffer)
}

fn compare(
    file: &File,
    left: u64,
    right: u64,
    eval: &EvalContext<'_>,
) -> Result<Ordering, ExpansionFailure> {
    let a = read_record(file, left)?;
    let b = read_record(file, right)?;
    let labels = compare_range(file, a.transition, b.transition, eval)?;
    if !labels.is_eq() {
        return Ok(labels);
    }
    Ok(compare_range(file, a.post, b.post, eval)?
        .then_with(|| a.occurrence.cmp(&b.occurrence))
        .then_with(|| left.cmp(&right)))
}

fn compare_range(
    file: &File,
    a: Range<u64>,
    b: Range<u64>,
    eval: &EvalContext<'_>,
) -> Result<Ordering, ExpansionFailure> {
    let a_len = a.end - a.start;
    let b_len = b.end - b.start;
    let common = a_len.min(b_len);
    let (mut left, mut right) = ([0; WINDOW], [0; WINDOW]);
    let mut offset = 0;
    while offset < common {
        eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        let count = (common - offset).min(WINDOW as u64) as usize;
        file.read_exact_at(&mut left[..count], a.start + offset)
            .map_err(spill_failure)?;
        file.read_exact_at(&mut right[..count], b.start + offset)
            .map_err(spill_failure)?;
        let order = left[..count].cmp(&right[..count]);
        if !order.is_eq() {
            return Ok(order);
        }
        offset += count as u64;
    }
    Ok(a_len.cmp(&b_len))
}

fn spill_failure(_: std::io::Error) -> ExpansionFailure {
    spill_error()
}

fn spill_error() -> ExpansionFailure {
    ExpansionFailure::fault(CatalogCode::new(
        "resource_exhausted",
        "candidate-order-run-storage",
    ))
}
