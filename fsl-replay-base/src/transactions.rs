// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reversible, capacity-checked edits to retained vectors.

use std::ops::Range;

#[cfg(feature = "test-support")]
use std::cell::Cell;

use ix_trace_rs::implements;

/// High-water capacities observed by one test-support thread.
///
/// These values profile transaction vectors, not allocator metadata or other
/// process allocations. Residual capacity is the sum of owned undo buffers at
/// a clause mark; scratch capacity is the largest sum of simultaneously live
/// sort/permutation scratch buffers at one reservation site.
#[cfg(feature = "test-support")]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct TransactionCapacityProfile {
    /// Sum of owned undo-vector capacities at the largest marked state,
    /// measured as `capacity * size_of::<undo row>()` (including nested undo
    /// row buffers where the journal can inspect their element type).
    pub residual_mark_capacity_bytes: u64,
    /// Current sum of live owned journal capacity, useful for verifying that
    /// completed calls release their residual marks.
    pub current_residual_mark_capacity_bytes: u64,
    /// Largest simultaneous capacity of explicitly profiled undo, sort and
    /// permutation scratch vectors, measured with the same formula.
    pub scratch_capacity_bytes: u64,
    /// High-water outer Vec storage for clause reference-only undo entries.
    pub reference_undo_outer_capacity_peak_bytes: u64,
    /// High-water owned authority/identity String buffers retained by clause
    /// reference-only undo entries.
    pub reference_undo_payload_capacity_peak_bytes: u64,
    /// High-water outer Vec storage for canonical timestamped identity rows.
    pub canonical_identity_cache_outer_capacity_peak_bytes: u64,
    /// High-water nested identity String buffers for canonical timestamped
    /// identity rows.
    pub canonical_identity_cache_payload_capacity_peak_bytes: u64,
}

#[cfg(feature = "test-support")]
thread_local! {
    static TRANSACTION_CAPACITY_PROFILE: Cell<TransactionCapacityProfile> =
        const { Cell::new(TransactionCapacityProfile {
            residual_mark_capacity_bytes: 0,
            current_residual_mark_capacity_bytes: 0,
            scratch_capacity_bytes: 0,
            reference_undo_outer_capacity_peak_bytes: 0,
            reference_undo_payload_capacity_peak_bytes: 0,
            canonical_identity_cache_outer_capacity_peak_bytes: 0,
            canonical_identity_cache_payload_capacity_peak_bytes: 0,
        }) };
    static TRANSACTION_CAPACITY_PROFILE_ENABLED: Cell<bool> = const { Cell::new(false) };
}

/// Reset transaction capacity profiling on the current test thread.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn reset_capacity_profile() {
    TRANSACTION_CAPACITY_PROFILE.with(|profile| profile.set(TransactionCapacityProfile::default()));
    TRANSACTION_CAPACITY_PROFILE_ENABLED.with(|enabled| enabled.set(true));
}

/// Disable capacity profiling without changing transaction behavior.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn disable_capacity_profile() {
    TRANSACTION_CAPACITY_PROFILE_ENABLED.with(|enabled| enabled.set(false));
}

/// Return the transaction capacity high-water profile for the current test
/// thread.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn capacity_profile() -> TransactionCapacityProfile {
    TRANSACTION_CAPACITY_PROFILE.with(Cell::get)
}

/// Whether capacity profiling is enabled on the current test thread.
#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn capacity_profile_enabled() -> bool {
    TRANSACTION_CAPACITY_PROFILE_ENABLED.with(Cell::get)
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn adjust_live_residual_mark_capacity(old_bytes: usize, new_bytes: usize) {
    if !TRANSACTION_CAPACITY_PROFILE_ENABLED.with(Cell::get) {
        return;
    }
    TRANSACTION_CAPACITY_PROFILE.with(|profile| {
        let mut current = profile.get();
        let live = if new_bytes >= old_bytes {
            current
                .current_residual_mark_capacity_bytes
                .checked_add(u64::try_from(new_bytes - old_bytes).unwrap_or(u64::MAX))
                .expect("profiled residual mark capacity does not overflow")
        } else {
            current
                .current_residual_mark_capacity_bytes
                .checked_sub(u64::try_from(old_bytes - new_bytes).unwrap_or(u64::MAX))
                .expect("profiled residual mark capacity is released exactly once")
        };
        current.current_residual_mark_capacity_bytes = live;
        current.residual_mark_capacity_bytes = current
            .residual_mark_capacity_bytes
            .max(current.current_residual_mark_capacity_bytes);
        profile.set(current);
    });
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn record_scratch_capacity(bytes: usize) {
    if !TRANSACTION_CAPACITY_PROFILE_ENABLED.with(Cell::get) {
        return;
    }
    TRANSACTION_CAPACITY_PROFILE.with(|profile| {
        let mut current = profile.get();
        current.scratch_capacity_bytes = current
            .scratch_capacity_bytes
            .max(u64::try_from(bytes).unwrap_or(u64::MAX));
        profile.set(current);
    });
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn record_reference_undo_capacity(outer_bytes: usize, payload_bytes: usize) {
    if !TRANSACTION_CAPACITY_PROFILE_ENABLED.with(Cell::get) {
        return;
    }
    TRANSACTION_CAPACITY_PROFILE.with(|profile| {
        let mut current = profile.get();
        current.reference_undo_outer_capacity_peak_bytes = current
            .reference_undo_outer_capacity_peak_bytes
            .max(u64::try_from(outer_bytes).unwrap_or(u64::MAX));
        current.reference_undo_payload_capacity_peak_bytes = current
            .reference_undo_payload_capacity_peak_bytes
            .max(u64::try_from(payload_bytes).unwrap_or(u64::MAX));
        profile.set(current);
    });
}

#[cfg(feature = "test-support")]
#[doc(hidden)]
pub fn record_canonical_identity_capacity(outer_bytes: usize, payload_bytes: usize) {
    if !TRANSACTION_CAPACITY_PROFILE_ENABLED.with(Cell::get) {
        return;
    }
    TRANSACTION_CAPACITY_PROFILE.with(|profile| {
        let mut current = profile.get();
        current.canonical_identity_cache_outer_capacity_peak_bytes = current
            .canonical_identity_cache_outer_capacity_peak_bytes
            .max(u64::try_from(outer_bytes).unwrap_or(u64::MAX));
        current.canonical_identity_cache_payload_capacity_peak_bytes = current
            .canonical_identity_cache_payload_capacity_peak_bytes
            .max(u64::try_from(payload_bytes).unwrap_or(u64::MAX));
        profile.set(current);
    });
}

/// Why a vector transaction edit could not be applied.
#[derive(Debug)]
pub enum JournalError {
    /// The operation could not reserve the storage it needed.
    Allocation {
        /// Minimum bytes required by the failed reservation.
        requested_bytes: usize,
        /// The allocator's original reservation failure.
        source: std::collections::TryReserveError,
    },
    /// A requested index or range was outside the current vector.
    InvalidRange,
}

/// Whether an append's reservation or its fallible row construction failed.
#[derive(Debug)]
pub enum JournalPushError<E> {
    /// Journal storage could not be reserved.
    Reservation(JournalError),
    /// The caller could not construct the row payload.
    Payload(E),
}

/// Reversible changes to one vector. Appends are represented by the original
/// length; edits to existing rows retain only the affected undo span.
///
/// Call [`Self::rollback`] before returning an operation refusal, or consume
/// the journal with [`Self::commit`] after the owner has committed its call.
/// Every mutating operation reserves journal and vector capacity before it
/// changes the vector.
#[implements("FR-643-AC-29")]
pub struct VecJournal<T> {
    original_len: usize,
    undo: Vec<Undo<T>>,
    #[cfg(feature = "test-support")]
    profiled_capacity_bytes: usize,
    #[cfg(feature = "test-support")]
    nested_undo_capacity_bytes: usize,
}

#[cfg(feature = "test-support")]
fn vector_capacity_bytes<T>(values: &Vec<T>) -> usize {
    values.capacity().saturating_mul(std::mem::size_of::<T>())
}

#[cfg(feature = "test-support")]
fn record_scratch_vectors(vectors: &[usize]) {
    record_scratch_capacity(vectors.iter().copied().fold(0_usize, usize::saturating_add));
}

enum Undo<T> {
    Inserted {
        at: usize,
    },
    Removed {
        at: usize,
        rows: Vec<T>,
    },
    Filtered {
        original_len: usize,
        rows: Vec<(usize, T)>,
    },
    FilteredInPlace {
        original_len: usize,
        rows: Vec<(usize, T)>,
        make_default: fn() -> T,
    },
    Replaced {
        at: usize,
        row: T,
    },
    Sorted {
        range: Range<usize>,
        swaps: Vec<(usize, usize)>,
    },
}

/// A stable permutation prepared without changing its vector. Its inverse
/// swaps and the journal slot have already been reserved.
pub struct PreparedVecPermutation {
    range: Range<usize>,
    swaps: Vec<(usize, usize)>,
}

impl PreparedVecPermutation {
    /// The admitted inverse swaps, relative to the prepared range.
    pub fn swaps(&self) -> &[(usize, usize)] {
        &self.swaps
    }

    /// Capacity retained by the prepared inverse swaps.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn scratch_capacity_bytes(&self) -> usize {
        vector_capacity_bytes(&self.swaps)
    }
}

fn reserve<T>(values: &mut Vec<T>, additional: usize) -> Result<(), JournalError> {
    let requested_bytes = values
        .len()
        .checked_add(additional)
        .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
        .unwrap_or(usize::MAX);
    values
        .try_reserve_exact(additional)
        .map_err(|source| JournalError::Allocation {
            requested_bytes,
            source,
        })
}

fn reserve_geometric<T>(values: &mut Vec<T>, additional: usize) -> Result<(), JournalError> {
    let requested_bytes = values
        .len()
        .checked_add(additional)
        .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
        .unwrap_or(usize::MAX);
    values
        .try_reserve(additional)
        .map_err(|source| JournalError::Allocation {
            requested_bytes,
            source,
        })
}

impl<T> VecJournal<T> {
    /// Start a transaction over `values` without copying its rows.
    pub fn new(values: &[T]) -> Self {
        Self {
            original_len: values.len(),
            undo: Vec::new(),
            #[cfg(feature = "test-support")]
            profiled_capacity_bytes: 0,
            #[cfg(feature = "test-support")]
            nested_undo_capacity_bytes: 0,
        }
    }

    /// Save a transaction savepoint. Edits after it can be reversed while
    /// preserving earlier appends and edits in the same transaction.
    #[implements("FR-643-AC-29")]
    pub fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    #[cfg(feature = "test-support")]
    fn update_capacity_profile(&mut self) {
        let current =
            vector_capacity_bytes(&self.undo).saturating_add(self.nested_undo_capacity_bytes);
        adjust_live_residual_mark_capacity(self.profiled_capacity_bytes, current);
        self.profiled_capacity_bytes = current;
    }

    #[cfg(feature = "test-support")]
    fn record_nested_undo_capacity(&mut self, bytes: usize) {
        self.nested_undo_capacity_bytes = self.nested_undo_capacity_bytes.saturating_add(bytes);
    }

    /// Capacity owned by this undo journal, including nested undo row
    /// buffers. The formula is the sum of vector capacities times their
    /// element sizes; allocator metadata and payload-owned allocations within
    /// `T` are excluded.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn capacity_bytes(&self) -> usize {
        vector_capacity_bytes(&self.undo).saturating_add(self.nested_undo_capacity_bytes)
    }

    /// Reserve journal entries before applying a multi-row mutation.
    #[implements("FR-643-AC-29")]
    pub fn reserve_edits(&mut self, additional: usize) -> Result<(), JournalError> {
        reserve(&mut self.undo, additional)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Append one row, recording only the transaction's original length.
    #[implements("FR-643-AC-29")]
    pub fn push(&mut self, values: &mut Vec<T>, row: T) -> Result<(), JournalError> {
        self.push_with(values, || Ok::<_, std::convert::Infallible>(row))
            .map_err(|error| match error {
                JournalPushError::Reservation(error) => error,
                JournalPushError::Payload(never) => match never {},
            })
    }

    /// Reserve append capacity before constructing its row payload.
    #[implements("FR-643-AC-29")]
    pub fn push_with<E, F>(
        &mut self,
        values: &mut Vec<T>,
        make_row: F,
    ) -> Result<(), JournalPushError<E>>
    where
        F: FnOnce() -> Result<T, E>,
    {
        self.reserve_append(values, 1)
            .map_err(JournalPushError::Reservation)?;
        values.push(make_row().map_err(JournalPushError::Payload)?);
        Ok(())
    }

    /// Insert one row while retaining only the inverse removal. Both vector
    /// and journal capacity are reserved before the insertion.
    #[implements("FR-643-AC-29")]
    pub fn insert(&mut self, values: &mut Vec<T>, at: usize, row: T) -> Result<(), JournalError> {
        if at > values.len() {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        reserve_geometric(values, 1)?;
        values.insert(at, row);
        self.undo.push(Undo::Inserted { at });
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    fn reserve_append(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), JournalError> {
        reserve_geometric(values, additional)
    }

    /// Replace one row, retaining its prior value for rollback.
    #[implements("FR-643-AC-29")]
    pub fn replace(&mut self, values: &mut [T], at: usize, row: T) -> Result<(), JournalError> {
        let current = values.get_mut(at).ok_or(JournalError::InvalidRange)?;
        reserve(&mut self.undo, 1)?;
        let old = std::mem::replace(current, row);
        self.undo.push(Undo::Replaced { at, row: old });
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Remove a range, keeping its values as the undo span.
    #[implements("FR-643-AC-29")]
    pub fn remove(&mut self, values: &mut Vec<T>, range: Range<usize>) -> Result<(), JournalError> {
        if range.start > range.end || range.end > values.len() {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        let mut rows = Vec::new();
        reserve(&mut rows, range.len())?;
        rows.extend(values.drain(range.clone()));
        self.undo.push(Undo::Removed {
            at: range.start,
            rows,
        });
        #[cfg(feature = "test-support")]
        {
            let bytes = undo_nested_capacity_bytes(self.undo.last().expect("just pushed undo row"));
            self.record_nested_undo_capacity(bytes);
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Retain rows in one failure-atomic pass, recording removed payloads by
    /// original index. This avoids repeated suffix shifts when many sparse
    /// rows are evicted from a slot table.
    #[implements("FR-643-AC-29")]
    pub fn retain<F>(&mut self, values: &mut Vec<T>, mut keep: F) -> Result<(), JournalError>
    where
        F: FnMut(&T) -> bool,
    {
        let original_len = values.len();
        let mut decisions = Vec::new();
        reserve(&mut decisions, original_len)?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[vector_capacity_bytes(&decisions)]);
        let mut removed_count = 0;
        for row in values.iter() {
            let retained = keep(row);
            decisions.push(retained);
            removed_count += usize::from(!retained);
        }
        if removed_count == 0 {
            #[cfg(feature = "test-support")]
            self.update_capacity_profile();
            return Ok(());
        }
        reserve(&mut self.undo, 1)?;
        let mut removed = Vec::new();
        reserve(&mut removed, removed_count)?;
        let mut retained = Vec::new();
        // Preserve the live vector's full capacity. Older journal spans may
        // need to put back more rows than this retention keeps, and rollback
        // must not need a new reservation.
        reserve(&mut retained, values.capacity())?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[
            vector_capacity_bytes(&decisions),
            vector_capacity_bytes(&removed),
            vector_capacity_bytes(&retained),
        ]);
        for (index, (row, retained_row)) in values.drain(..).zip(decisions).enumerate() {
            if retained_row {
                retained.push(row);
            } else {
                removed.push((index, row));
            }
        }
        debug_assert_eq!(removed.len(), removed_count);
        debug_assert!(retained.capacity() >= values.capacity());
        *values = retained;
        self.undo.push(Undo::Filtered {
            original_len,
            rows: removed,
        });
        #[cfg(feature = "test-support")]
        {
            let bytes = undo_nested_capacity_bytes(self.undo.last().expect("just pushed undo row"));
            self.record_nested_undo_capacity(bytes);
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Retain rows in place while recording the removed span for rollback.
    /// Unlike [`Self::retain`], this keeps the vector's existing capacity and
    /// does not allocate a replacement buffer. Removed rows and the undo
    /// record are reserved before any value is moved.
    #[implements("FR-643-AC-29")]
    pub fn retain_in_place<F>(
        &mut self,
        values: &mut Vec<T>,
        mut keep: F,
    ) -> Result<(), JournalError>
    where
        T: Default,
        F: FnMut(&T) -> bool,
    {
        let original_len = values.len();
        let mut decisions = Vec::new();
        reserve(&mut decisions, original_len)?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[vector_capacity_bytes(&decisions)]);
        let mut removed_count = 0;
        for row in values.iter() {
            let retained = keep(row);
            decisions.push(retained);
            removed_count += usize::from(!retained);
        }
        if removed_count == 0 {
            #[cfg(feature = "test-support")]
            self.update_capacity_profile();
            return Ok(());
        }
        reserve(&mut self.undo, 1)?;
        let mut removed = Vec::new();
        reserve(&mut removed, removed_count)?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[
            vector_capacity_bytes(&decisions),
            vector_capacity_bytes(&removed),
        ]);
        for (index, retained) in decisions.iter().copied().enumerate() {
            if !retained {
                removed.push((index, std::mem::take(&mut values[index])));
            }
        }
        let mut index = 0;
        values.retain(|_| {
            let retained = decisions[index];
            index += 1;
            retained
        });
        debug_assert_eq!(values.len().saturating_add(removed.len()), original_len);
        self.undo.push(Undo::FilteredInPlace {
            original_len,
            rows: removed,
            make_default: T::default,
        });
        #[cfg(feature = "test-support")]
        {
            let bytes = undo_nested_capacity_bytes(self.undo.last().expect("just pushed undo row"));
            self.record_nested_undo_capacity(bytes);
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Stable-sort a range without cloning rows or allocating sort scratch.
    /// The order index is a temporary scratch vector; the undo record retains
    /// only the swaps made by the permutation.
    #[implements("FR-643-AC-29")]
    pub fn sort_by<F>(
        &mut self,
        values: &mut [T],
        range: Range<usize>,
        compare: F,
    ) -> Result<(), JournalError>
    where
        F: FnMut(&T, &T) -> std::cmp::Ordering,
    {
        let prepared = self.prepare_sort_by(values, range, compare)?;
        self.apply_permutation(values, prepared);
        Ok(())
    }

    /// Reserve and calculate a stable permutation without changing `values`.
    /// Callers that coordinate multiple vectors can prepare every journal
    /// before applying any of them.
    #[implements("FR-643-AC-29")]
    pub fn prepare_sort_by<F>(
        &mut self,
        values: &[T],
        range: Range<usize>,
        mut compare: F,
    ) -> Result<PreparedVecPermutation, JournalError>
    where
        F: FnMut(&T, &T) -> std::cmp::Ordering,
    {
        if range.start > range.end || range.end > values.len() {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let length = range.len();
        let mut order = Vec::new();
        reserve(&mut order, length)?;
        order.extend(0..length);
        let mut inverse = Vec::new();
        reserve(&mut inverse, length)?;
        inverse.resize(length, 0);
        let mut swaps = Vec::new();
        reserve(&mut swaps, length)?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[
            vector_capacity_bytes(&order),
            vector_capacity_bytes(&inverse),
            vector_capacity_bytes(&swaps),
        ]);
        order.sort_unstable_by(|left, right| {
            compare(&values[range.start + *left], &values[range.start + *right])
                .then_with(|| left.cmp(right))
        });
        for (new_position, old_position) in order.into_iter().enumerate() {
            inverse[old_position] = new_position;
        }
        for at in 0..length {
            while inverse[at] != at {
                let other = inverse[at];
                inverse.swap(at, other);
                swaps.push((at, other));
            }
        }
        Ok(PreparedVecPermutation { range, swaps })
    }

    /// Prepare a permutation supplied by another vector's ordering pass.
    /// `order[new]` is the old absolute vector index within `range`; this
    /// avoids sorting the same rows twice when two vectors share their ordering.
    #[implements("FR-643-AC-29")]
    pub fn prepare_permutation(
        &mut self,
        values: &[T],
        range: Range<usize>,
        order: &[usize],
    ) -> Result<PreparedVecPermutation, JournalError> {
        self.prepare_permutation_with_scratch(values, range, order, 0)
    }

    /// Prepare a permutation while accounting for other explicitly owned
    /// scratch buffers that remain live across this call.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn prepare_permutation_with_external_scratch(
        &mut self,
        values: &[T],
        range: Range<usize>,
        order: &[usize],
        external_scratch_bytes: usize,
    ) -> Result<PreparedVecPermutation, JournalError> {
        self.prepare_permutation_with_scratch(values, range, order, external_scratch_bytes)
    }

    fn prepare_permutation_with_scratch(
        &mut self,
        values: &[T],
        range: Range<usize>,
        order: &[usize],
        external_scratch_bytes: usize,
    ) -> Result<PreparedVecPermutation, JournalError> {
        #[cfg(not(feature = "test-support"))]
        let _ = external_scratch_bytes;
        if range.start > range.end || range.end > values.len() || order.len() != range.len() {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let length = range.len();
        let mut inverse = Vec::new();
        reserve(&mut inverse, length)?;
        inverse.resize(length, usize::MAX);
        let mut swaps = Vec::new();
        reserve(&mut swaps, length)?;
        #[cfg(feature = "test-support")]
        record_scratch_capacity(
            external_scratch_bytes
                .saturating_add(vector_capacity_bytes(&inverse))
                .saturating_add(vector_capacity_bytes(&swaps)),
        );
        for (new, old) in order.iter().copied().enumerate() {
            let Some(old) = old.checked_sub(range.start) else {
                return Err(JournalError::InvalidRange);
            };
            let Some(slot) = inverse.get_mut(old) else {
                return Err(JournalError::InvalidRange);
            };
            if *slot != usize::MAX {
                return Err(JournalError::InvalidRange);
            }
            *slot = new;
        }
        if inverse.contains(&usize::MAX) {
            return Err(JournalError::InvalidRange);
        }
        for at in 0..length {
            while inverse[at] != at {
                let other = inverse[at];
                inverse.swap(at, other);
                swaps.push((at, other));
            }
        }
        Ok(PreparedVecPermutation { range, swaps })
    }

    /// Prepare moving one row within a range using only the adjacent swaps
    /// across the affected span.
    #[implements("FR-643-AC-29")]
    pub fn prepare_move_to(
        &mut self,
        values: &[T],
        range: Range<usize>,
        source: usize,
        destination: usize,
    ) -> Result<PreparedVecPermutation, JournalError> {
        if range.start > range.end
            || range.end > values.len()
            || source >= range.len()
            || destination >= range.len()
        {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let distance = source.abs_diff(destination);
        let mut swaps = Vec::new();
        reserve(&mut swaps, distance)?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[vector_capacity_bytes(&swaps)]);
        if source > destination {
            for left in (destination..source).rev() {
                swaps.push((left, left + 1));
            }
        } else {
            for left in source..destination {
                swaps.push((left, left + 1));
            }
        }
        Ok(PreparedVecPermutation { range, swaps })
    }

    /// Prepare an already computed swap sequence after reserving its rollback
    /// record and owned swap storage.
    #[implements("FR-643-AC-29")]
    pub fn prepare_swaps(
        &mut self,
        values: &[T],
        range: Range<usize>,
        swaps: &[(usize, usize)],
    ) -> Result<PreparedVecPermutation, JournalError> {
        if range.start > range.end
            || range.end > values.len()
            || swaps
                .iter()
                .any(|(left, right)| *left >= range.len() || *right >= range.len())
        {
            return Err(JournalError::InvalidRange);
        }
        reserve(&mut self.undo, 1)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let mut owned = Vec::new();
        reserve(&mut owned, swaps.len())?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[vector_capacity_bytes(&owned)]);
        owned.extend_from_slice(swaps);
        Ok(PreparedVecPermutation {
            range,
            swaps: owned,
        })
    }

    /// Apply a permutation whose scratch and undo capacity are already
    /// reserved. This operation cannot allocate or fail.
    #[implements("FR-643-AC-29")]
    pub fn apply_permutation(&mut self, values: &mut [T], prepared: PreparedVecPermutation) {
        for &(left, right) in &prepared.swaps {
            values.swap(prepared.range.start + left, prepared.range.start + right);
        }
        self.undo.push(Undo::Sorted {
            range: prepared.range,
            swaps: prepared.swaps,
        });
        #[cfg(feature = "test-support")]
        {
            let bytes = undo_nested_capacity_bytes(self.undo.last().expect("just pushed undo row"));
            self.record_nested_undo_capacity(bytes);
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
    }

    /// Stable-sort a range and remove a prefix as one failure-atomic edit.
    /// Every journal and scratch allocation is reserved before either edit.
    #[implements("FR-643-AC-29")]
    pub fn sort_then_remove_by<F>(
        &mut self,
        values: &mut Vec<T>,
        sort_range: Range<usize>,
        remove_range: Range<usize>,
        mut compare: F,
    ) -> Result<(), JournalError>
    where
        F: FnMut(&T, &T) -> std::cmp::Ordering,
    {
        if sort_range.start > sort_range.end
            || sort_range.end > values.len()
            || remove_range.start > remove_range.end
            || remove_range.end > values.len()
        {
            return Err(JournalError::InvalidRange);
        }
        let mut order = Vec::new();
        reserve(&mut order, values.len())?;
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[vector_capacity_bytes(&order)]);
        order.extend(0..values.len());
        order[sort_range.clone()].sort_unstable_by(|left, right| {
            compare(&values[*left], &values[*right]).then_with(|| left.cmp(right))
        });
        #[cfg(feature = "test-support")]
        let order_capacity_bytes = vector_capacity_bytes(&order);
        #[cfg(not(feature = "test-support"))]
        let order_capacity_bytes = 0;
        self.permute_then_remove_with_scratch(
            values,
            sort_range,
            &order,
            remove_range,
            order_capacity_bytes,
        )
    }

    /// Apply an already-computed new-position-to-old-position permutation to
    /// `sort_range`, then remove `remove_range`, recording both edits for
    /// rollback. `order` must describe the whole vector and leave every index
    /// in the sorted range within that range.
    #[implements("FR-643-AC-29")]
    pub fn permute_then_remove(
        &mut self,
        values: &mut Vec<T>,
        sort_range: Range<usize>,
        order: &[usize],
        remove_range: Range<usize>,
    ) -> Result<(), JournalError> {
        self.permute_then_remove_with_scratch(values, sort_range, order, remove_range, 0)
    }

    fn permute_then_remove_with_scratch(
        &mut self,
        values: &mut Vec<T>,
        sort_range: Range<usize>,
        order: &[usize],
        remove_range: Range<usize>,
        external_scratch_bytes: usize,
    ) -> Result<(), JournalError> {
        #[cfg(not(feature = "test-support"))]
        let _ = external_scratch_bytes;
        if sort_range.start > sort_range.end
            || sort_range.end > values.len()
            || order.len() != values.len()
            || remove_range.start > remove_range.end
            || remove_range.end > values.len()
        {
            return Err(JournalError::InvalidRange);
        }
        let sort_len = sort_range.len();
        let mut inverse = Vec::new();
        reserve(&mut inverse, sort_len)?;
        inverse.resize(sort_len, usize::MAX);
        let mut swaps = Vec::new();
        reserve(&mut swaps, sort_len)?;
        let mut removed = Vec::new();
        reserve(&mut removed, remove_range.len())?;
        reserve(&mut self.undo, 2)?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        #[cfg(feature = "test-support")]
        record_scratch_vectors(&[
            external_scratch_bytes,
            vector_capacity_bytes(&inverse),
            vector_capacity_bytes(&swaps),
            vector_capacity_bytes(&removed),
        ]);
        for (new_position, old_position) in order[sort_range.clone()].iter().copied().enumerate() {
            let Some(old_offset) = old_position.checked_sub(sort_range.start) else {
                return Err(JournalError::InvalidRange);
            };
            let Some(slot) = inverse.get_mut(old_offset) else {
                return Err(JournalError::InvalidRange);
            };
            if *slot != usize::MAX {
                return Err(JournalError::InvalidRange);
            }
            *slot = new_position;
        }
        for at in 0..sort_len {
            while inverse[at] != at {
                let other = inverse[at];
                values.swap(sort_range.start + at, sort_range.start + other);
                inverse.swap(at, other);
                swaps.push((at, other));
            }
        }
        self.undo.push(Undo::Sorted {
            range: sort_range,
            swaps,
        });
        removed.extend(values.drain(remove_range.clone()));
        self.undo.push(Undo::Removed {
            at: remove_range.start,
            rows: removed,
        });
        #[cfg(feature = "test-support")]
        {
            let sorted = undo_nested_capacity_bytes(&self.undo[self.undo.len().saturating_sub(2)]);
            let removed =
                undo_nested_capacity_bytes(self.undo.last().expect("just pushed undo row"));
            self.record_nested_undo_capacity(sorted.saturating_add(removed));
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Restore edits after `checkpoint` in reverse order, preserving earlier
    /// edits and the vector's current length.
    #[implements("FR-643-AC-29")]
    pub fn rollback_to(&mut self, values: &mut Vec<T>, checkpoint: usize) {
        for undo in self.undo.drain(checkpoint..).rev() {
            #[cfg(feature = "test-support")]
            {
                self.nested_undo_capacity_bytes = self
                    .nested_undo_capacity_bytes
                    .saturating_sub(undo_nested_capacity_bytes(&undo));
            }
            match undo {
                Undo::Removed { at, rows } => drop(values.splice(at..at, rows)),
                Undo::Filtered { original_len, rows } => {
                    for (at, row) in rows {
                        values.insert(at, row);
                    }
                    debug_assert_eq!(values.len(), original_len);
                }
                Undo::FilteredInPlace {
                    original_len,
                    rows,
                    make_default,
                } => {
                    let removed_count = rows.len();
                    debug_assert!(values.capacity() >= original_len);
                    values.resize_with(original_len, make_default);
                    let mut removed = rows.into_iter().rev().peekable();
                    let mut source = original_len.saturating_sub(removed_count);
                    for destination in (0..original_len).rev() {
                        if removed.peek().is_some_and(|(at, _)| *at == destination) {
                            let Some((_, row)) = removed.next() else {
                                unreachable!("peeked filtered row is present");
                            };
                            values[destination] = row;
                        } else {
                            source = source.saturating_sub(1);
                            if source != destination {
                                values[destination] =
                                    std::mem::replace(&mut values[source], make_default());
                            }
                        }
                    }
                    debug_assert!(removed.next().is_none());
                    debug_assert_eq!(values.len(), original_len);
                }
                Undo::Inserted { at } => {
                    values.remove(at);
                }
                Undo::Replaced { at, row } => {
                    let _ = std::mem::replace(&mut values[at], row);
                }
                Undo::Sorted { range, swaps } => {
                    for (left, right) in swaps.into_iter().rev() {
                        values.swap(range.start + left, range.start + right);
                    }
                }
            };
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
    }

    /// Restore every edit in reverse order and discard appended rows.
    #[implements("FR-643-AC-29")]
    pub fn rollback(&mut self, values: &mut Vec<T>) {
        self.rollback_to(values, 0);
        values.truncate(self.original_len);
    }

    /// Forget the undo spans after the surrounding operation commits.
    pub fn commit(self) {}
}

#[cfg(feature = "test-support")]
fn undo_nested_capacity_bytes<T>(undo: &Undo<T>) -> usize {
    match undo {
        Undo::Removed { rows, .. } => vector_capacity_bytes(rows),
        Undo::Filtered { rows, .. } | Undo::FilteredInPlace { rows, .. } => {
            vector_capacity_bytes(rows)
        }
        Undo::Sorted { swaps, .. } => vector_capacity_bytes(swaps),
        Undo::Inserted { .. } | Undo::Replaced { .. } => 0,
    }
}

#[cfg(feature = "test-support")]
impl<T> Drop for VecJournal<T> {
    fn drop(&mut self) {
        adjust_live_residual_mark_capacity(self.profiled_capacity_bytes, 0);
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{JournalError, JournalPushError, VecJournal};

    #[cfg(feature = "test-support")]
    #[test]
    fn capacity_profile_tracks_transfer_partial_rollback_and_drop() {
        use super::{capacity_profile, reset_capacity_profile};

        reset_capacity_profile();
        let mut first_values = vec![0_u64, 1, 2, 3];
        let mut second_values = vec![9_u64, 7, 8];
        let mut first = VecJournal::new(&first_values);
        let mut second = VecJournal::new(&second_values);

        first.remove(&mut first_values, 1..3).unwrap();
        let first_owned = first.capacity_bytes();
        assert!(first_owned > 0);

        let mark = second.checkpoint();
        let prepared = second
            .prepare_move_to(&second_values, 0..second_values.len(), 0, 2)
            .unwrap();
        let transferred_swap_capacity = prepared.scratch_capacity_bytes();
        second.apply_permutation(&mut second_values, prepared);
        let second_owned = second.capacity_bytes();
        assert!(
            second_owned > 0,
            "prepared swaps transfer to journal ownership"
        );
        assert!(capacity_profile().current_residual_mark_capacity_bytes as usize >= first_owned);
        let both_live = capacity_profile().current_residual_mark_capacity_bytes;

        second.rollback_to(&mut second_values, mark);
        assert_eq!(second_values, [9, 7, 8]);
        let after_partial_rollback = capacity_profile().current_residual_mark_capacity_bytes;
        assert!(
            after_partial_rollback < both_live,
            "undo payload capacity is released"
        );
        assert_eq!(
            second.capacity_bytes(),
            second_owned - transferred_swap_capacity,
            "partial rollback releases the transferred swap buffer but keeps outer journal capacity"
        );
        assert_eq!(
            after_partial_rollback,
            (first.capacity_bytes() + second.capacity_bytes()) as u64,
            "the empty journal still owns its outer undo-vector capacity"
        );
        drop(second);
        assert_eq!(
            capacity_profile().current_residual_mark_capacity_bytes as usize,
            first.capacity_bytes(),
            "dropping the second owner releases its outer undo-vector capacity"
        );

        first.rollback(&mut first_values);
        assert_eq!(first_values, [0, 1, 2, 3]);
        assert_eq!(
            capacity_profile().current_residual_mark_capacity_bytes as usize,
            first.capacity_bytes()
        );
        drop(first);
        assert_eq!(capacity_profile().current_residual_mark_capacity_bytes, 0);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn rollback_restores_appended_replaced_sorted_and_removed_rows() {
        let mut values = vec![4, 3, 2, 1];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 8).unwrap();
        journal.replace(&mut values, 1, 7).unwrap();
        journal.sort_by(&mut values, 0..4, Ord::cmp).unwrap();
        journal.remove(&mut values, 1..3).unwrap();
        assert_ne!(values, [4, 3, 2, 1]);
        journal.rollback(&mut values);
        assert_eq!(values, [4, 3, 2, 1]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn rollback_restores_sparse_retained_rows_at_their_original_indices() {
        let mut values = vec![(0_u64, "zero"), (1, "one"), (2, "two"), (3, "three")];
        let mut journal = VecJournal::new(&values);

        journal
            .retain(&mut values, |(slot, _)| *slot == 0 || *slot == 3)
            .expect("the sparse retention journal fits");
        assert_eq!(values, [(0, "zero"), (3, "three")]);

        journal.rollback(&mut values);
        assert_eq!(values, [(0, "zero"), (1, "one"), (2, "two"), (3, "three")]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn in_place_retention_reuses_capacity_and_rolls_back() {
        let mut values = Vec::with_capacity(4_096);
        values.extend((0..16_u64).map(|slot| (slot, Some(slot.to_string()))));
        let original = values.clone();
        let capacity = values.capacity();
        let mut journal = VecJournal::new(&values);

        journal
            .retain_in_place(&mut values, |(slot, _)| *slot % 2 == 0)
            .expect("in-place retention fits");
        assert_eq!(values.len(), 8);
        assert_eq!(values.capacity(), capacity);
        journal.rollback(&mut values);
        assert_eq!(values, original);
        assert_eq!(values.capacity(), capacity);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn timestamped_sort_then_remove_is_stable_and_reversible() {
        let mut values = vec![(0, 'a'), (2, 'b'), (1, 'c'), (1, 'd')];
        let mut journal = VecJournal::new(&values);
        journal
            .sort_then_remove_by(&mut values, 0..4, 0..1, |left, right| left.0.cmp(&right.0))
            .unwrap();
        assert_eq!(values, [(1, 'c'), (1, 'd'), (2, 'b')]);
        journal.rollback(&mut values);
        assert_eq!(values, [(0, 'a'), (2, 'b'), (1, 'c'), (1, 'd')]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn nontrivial_sort_order_is_stable_before_removal_and_rollback() {
        let original = vec![(2, 'a'), (0, 'b'), (1, 'c')];
        let mut values = original.clone();
        let mut journal = VecJournal::new(&values);

        journal
            .permute_then_remove(&mut values, 0..3, &[1, 2, 0], 0..1)
            .unwrap();
        assert_eq!(values, [(1, 'c'), (2, 'a')]);

        journal.rollback(&mut values);
        assert_eq!(values, original);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn suffix_permutation_leaves_fixed_prefix_untouched_and_reversible() {
        let original = vec![(9, 'p'), (2, 'a'), (0, 'b'), (1, 'c'), (3, 'd')];
        let mut values = original.clone();
        let mut journal = VecJournal::new(&values);

        journal
            .permute_then_remove(&mut values, 1..5, &[0, 2, 3, 1, 4], 1..3)
            .unwrap();
        assert_eq!(values, [(9, 'p'), (2, 'a'), (3, 'd')]);

        journal.rollback(&mut values);
        assert_eq!(values, original);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn adjacent_move_journals_only_its_affected_span() {
        let mut values: Vec<_> = (0..128).collect();
        let mut journal = VecJournal::new(&values);
        let prepared = journal
            .prepare_move_to(&values, 0..values.len(), 127, 126)
            .unwrap();
        assert_eq!(prepared.swaps(), &[(126, 127)]);
        journal.apply_permutation(&mut values, prepared);
        assert_eq!(values[126..], [127, 126]);
        journal.rollback(&mut values);
        assert_eq!(values, (0..128).collect::<Vec<_>>());
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn bounded_timestamp_disorder_moves_only_each_new_row_span() {
        let mut values = vec![0usize];
        let mut journal = VecJournal::new(&values);
        let arrivals = [2, 1, 4, 3];
        let mut moved_swaps = 0;
        for value in arrivals {
            journal.push(&mut values, value).unwrap();
            let source = values.len() - 1;
            let destination = values[..source].partition_point(|held| *held < value);
            if destination != source {
                let prepared = journal
                    .prepare_move_to(&values, 0..values.len(), source, destination)
                    .unwrap();
                moved_swaps += prepared.swaps().len();
                journal.apply_permutation(&mut values, prepared);
            }
        }
        assert_eq!(values, [0, 1, 2, 3, 4]);
        assert_eq!(moved_swaps, 2);
        journal.rollback(&mut values);
        assert_eq!(values, [0]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn commit_keeps_all_edits() {
        let mut values = vec![1, 2];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 3).unwrap();
        journal.remove(&mut values, 0..1).unwrap();
        journal.commit();
        assert_eq!(values, [2, 3]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn insertions_rollback_to_a_savepoint_without_reverting_prior_edits() {
        let mut values = vec![1, 3];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 5).unwrap();
        let checkpoint = journal.checkpoint();
        journal.insert(&mut values, 1, 2).unwrap();
        journal.insert(&mut values, 3, 4).unwrap();
        assert_eq!(values, [1, 2, 3, 4, 5]);

        journal.rollback_to(&mut values, checkpoint);
        assert_eq!(values, [1, 3, 5]);
        journal.rollback(&mut values);
        assert_eq!(values, [1, 3]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn failed_reservation_leaves_the_edit_unapplied_and_prior_edits_reversible() {
        let mut values = vec![1, 2];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 3).unwrap();

        let result = journal.reserve_append(&mut values, usize::MAX);
        assert!(matches!(result, Err(JournalError::Allocation { .. })));
        assert_eq!(values, [1, 2, 3]);

        journal.rollback(&mut values);
        assert_eq!(values, [1, 2]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn failed_row_construction_leaves_an_earlier_append_reversible() {
        let mut values = vec![1, 2];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 3).unwrap();

        let result = journal.push_with(&mut values, || Err(JournalError::InvalidRange));
        assert!(matches!(
            result,
            Err(JournalPushError::Payload(JournalError::InvalidRange))
        ));
        assert_eq!(values, [1, 2, 3]);

        journal.rollback(&mut values);
        assert_eq!(values, [1, 2]);
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn invalid_edit_range_leaves_an_earlier_journalled_edit_reversible() {
        let mut values = vec![1, 2];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 3).unwrap();

        assert!(matches!(
            journal.remove(&mut values, 2..4),
            Err(JournalError::InvalidRange)
        ));
        assert_eq!(values, [1, 2, 3]);

        journal.rollback(&mut values);
        assert_eq!(values, [1, 2]);
    }
}
