// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reversible, capacity-checked edits to retained vectors.

use std::ops::Range;

use ix_trace_rs::implements;
use ix_trace_rs::trace;

/// Why a vector transaction edit could not be applied.
#[derive(Debug)]
pub enum JournalError {
    /// The operation could not reserve the storage it needed.
    Allocation(std::collections::TryReserveError),
    /// A requested index or range was outside the current vector.
    InvalidRange,
}

impl From<std::collections::TryReserveError> for JournalError {
    fn from(error: std::collections::TryReserveError) -> Self {
        Self::Allocation(error)
    }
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
}

enum Undo<T> {
    Removed { at: usize, rows: Vec<T> },
    Replaced { at: usize, row: T },
    Sorted { range: Range<usize>, rows: Vec<T> },
}

impl<T> VecJournal<T> {
    /// Start a transaction over `values` without copying its rows.
    pub fn new(values: &[T]) -> Self {
        Self {
            original_len: values.len(),
            undo: Vec::new(),
        }
    }

    /// Append one row, recording only the transaction's original length.
    #[implements("FR-643-AC-29")]
    pub fn push(&mut self, values: &mut Vec<T>, row: T) -> Result<(), JournalError> {
        self.reserve_append(values, 1)?;
        values.push(row);
        Ok(())
    }

    fn reserve_append(
        &mut self,
        values: &mut Vec<T>,
        additional: usize,
    ) -> Result<(), JournalError> {
        values.try_reserve(additional)?;
        Ok(())
    }

    /// Replace one row, retaining its prior value for rollback.
    #[implements("FR-643-AC-29")]
    pub fn replace(&mut self, values: &mut [T], at: usize, row: T) -> Result<(), JournalError> {
        let current = values.get_mut(at).ok_or(JournalError::InvalidRange)?;
        self.undo.try_reserve(1)?;
        let old = std::mem::replace(current, row);
        self.undo.push(Undo::Replaced { at, row: old });
        Ok(())
    }

    /// Remove a range, keeping its values as the undo span.
    #[implements("FR-643-AC-29")]
    pub fn remove(&mut self, values: &mut Vec<T>, range: Range<usize>) -> Result<(), JournalError> {
        if range.start > range.end || range.end > values.len() {
            return Err(JournalError::InvalidRange);
        }
        self.undo.try_reserve(1)?;
        let mut rows = Vec::new();
        rows.try_reserve(range.len())?;
        rows.extend(values.drain(range.clone()));
        self.undo.push(Undo::Removed {
            at: range.start,
            rows,
        });
        Ok(())
    }

    /// Stable-sort a range while retaining only that range for rollback.
    #[implements("FR-643-AC-29")]
    pub fn sort_by<F>(
        &mut self,
        values: &mut [T],
        range: Range<usize>,
        compare: F,
    ) -> Result<(), JournalError>
    where
        T: Clone,
        F: FnMut(&T, &T) -> std::cmp::Ordering,
    {
        if range.start > range.end || range.end > values.len() {
            return Err(JournalError::InvalidRange);
        }
        self.undo.try_reserve(1)?;
        let mut rows = Vec::new();
        rows.try_reserve(range.len())?;
        rows.extend_from_slice(&values[range.clone()]);
        values[range.clone()].sort_by(compare);
        self.undo.push(Undo::Sorted { range, rows });
        Ok(())
    }

    /// Restore every edit in reverse order and discard appended rows.
    pub fn rollback(mut self, values: &mut Vec<T>) {
        for undo in self.undo.drain(..).rev() {
            match undo {
                Undo::Removed { at, rows } => drop(values.splice(at..at, rows)),
                Undo::Replaced { at, row } => {
                    let _ = std::mem::replace(&mut values[at], row);
                }
                Undo::Sorted { range, mut rows } => {
                    values[range].swap_with_slice(&mut rows);
                }
            };
        }
        values.truncate(self.original_len);
    }

    /// Forget the undo spans after the surrounding operation commits.
    pub fn commit(self) {}
}

#[cfg(test)]
mod tests {
    use super::VecJournal;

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
    fn failed_reservation_leaves_the_edit_unapplied_and_prior_edits_reversible() {
        let mut values = vec![1, 2];
        let mut journal = VecJournal::new(&values);
        journal.push(&mut values, 3).unwrap();

        let result = journal.reserve_append(&mut values, usize::MAX);
        assert!(matches!(result, Err(JournalError::Allocation(_))));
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
