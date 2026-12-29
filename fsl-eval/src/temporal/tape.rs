// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820: the letter tape of a carried clause state. Each admitted position
//! is read once, when it arrives, into its letter: the value of every atom
//! of the clause there, the `on each` guard and whether its captures are
//! fixed. A later evaluation reads the letter, never the position's value, so
//! the state holds a position by value only where a reading did not reduce to
//! a letter ([`TapeEntry::Held`]).

use crate::context::EvalContext;
use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_checked::model::temporal::{Activation, FormulaNode};
use filament_exact::{ObjectReference, StorageBox, Value};
use fsl_package_base::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use super::letters::{AtomReading, CaptureReading, LetterStop, TemporalLetters, UndefinedCause};
use super::observed::{ObservedLetters, ObservedPositions};
use super::window::InsufficientData;
use super::{TemporalPosition, TemporalTrace};

/// One atom's value in a letter: a truth value, or a window aggregate that
/// held fewer values than its `min_count` (ADR-024 WA-4).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TapeReading {
    /// The atom is true.
    True,
    /// The atom is false.
    False,
    /// The aggregate's window held too few values.
    Insufficient(InsufficientData),
}

impl TapeReading {
    /// The reading as the evaluator reads it.
    pub fn reading(self) -> AtomReading {
        match self {
            Self::True => AtomReading::True,
            Self::False => AtomReading::False,
            Self::Insufficient(data) => {
                AtomReading::Undefined(UndefinedCause::InsufficientData(data))
            }
        }
    }

    /// The reading of `reading`, when it is a letter: `None` for an undefined
    /// reading that is not a data shortfall, which the tape does not summarize.
    pub fn of(reading: &AtomReading) -> Option<Self> {
        match reading {
            AtomReading::True => Some(Self::True),
            AtomReading::False => Some(Self::False),
            AtomReading::Undefined(UndefinedCause::InsufficientData(data)) => {
                Some(Self::Insufficient(*data))
            }
            AtomReading::Undefined(_) => None,
        }
    }
}

/// The letter of one position: each atom's reading by formula node index, the
/// `on each` guard's truth (absent for an unguarded clause) and whether the
/// clause's captures were fixed there.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TapeLetter {
    atoms: Vec<(usize, TapeReading)>,
    activation: Option<bool>,
    captures: bool,
}

impl TapeLetter {
    /// A letter of `atoms` readings, by node index, with the guard's truth.
    pub fn new(atoms: Vec<(usize, TapeReading)>, activation: Option<bool>, captures: bool) -> Self {
        Self {
            atoms,
            activation,
            captures,
        }
    }

    /// Copy a letter while reporting allocation failure to the state
    /// transaction instead of invoking an infallible vector clone.
    #[implements("FR-643-AC-29")]
    pub fn try_clone(&self) -> Result<Self, TapeJournalError> {
        let requested_bytes = self
            .atoms
            .len()
            .saturating_mul(std::mem::size_of::<(usize, TapeReading)>());
        let mut atoms = Vec::new();
        atoms
            .try_reserve_exact(self.atoms.len())
            .map_err(|_| TapeJournalError::Allocation { requested_bytes })?;
        atoms.extend_from_slice(&self.atoms);
        Ok(Self {
            atoms,
            activation: self.activation,
            captures: self.captures,
        })
    }

    /// The reading of the atom at node `index`.
    pub fn atom(&self, index: usize) -> Option<TapeReading> {
        self.atoms
            .iter()
            .find(|(node, _)| *node == index)
            .map(|(_, reading)| *reading)
    }

    /// Every atom reading, by node index.
    pub fn atoms(&self) -> &[(usize, TapeReading)] {
        &self.atoms
    }

    /// The guard's truth, for a guarded clause.
    pub fn activation(&self) -> Option<bool> {
        self.activation
    }

    /// Whether the clause's captures were fixed at the position.
    pub fn captures(&self) -> bool {
        self.captures
    }
}

/// One position of a tape.
#[derive(Clone, Debug)]
pub enum TapeEntry {
    /// The position's letter, read at admission.
    Read(TapeLetter),
    /// The position held by value: some reading there did not reduce to a
    /// letter (an undefined atom, a refused condition or a failed read), so an
    /// evaluation reads the value again exactly as the batch run does.
    Held(StorageBox<Value>),
    /// A position held by value whose letter is also known: an aggregate clause's
    /// sample that a later window may still read, though no activation reads
    /// its own atoms any more (FR-820 "Summarized positions"). The letter
    /// stands for the position as an anchor; once no window reads the sample,
    /// the entry becomes [`TapeEntry::Read`] of the letter.
    Anchored(StorageBox<Value>, TapeLetter),
    /// A snapshot position held by value: the object environment its snapshot
    /// admitted, read again as the batch run reads it.
    Object(Box<ObjectEnvironment>),
    /// A snapshot environment retained in the clause's stable-slot table.
    /// The tape carries only its identity so appending it needs no allocation.
    ObjectSlot(u64),
}

/// FR-820: the letters of the positions a carried clause state has seen, in
/// trace order.
#[derive(Clone, Debug, Default)]
pub struct LetterTape {
    entries: Vec<TapeEntry>,
    base: usize,
    /// The number of entries held by value, kept as entries are pushed and
    /// dropped so reading it does not walk the tape.
    held: u64,
}

/// Read-only tape surface used by snapshot evaluation. A carried snapshot may
/// supply stable-slot cached letters without mutating its semantic tape.
pub trait TapeReadView: std::fmt::Debug {
    /// The semantic entry at an absolute tape position.
    #[implements("FR-643-AC-29")]
    fn entry(&self, position: u64) -> Option<&TapeEntry>;

    /// The first absolute position represented by this view.
    #[implements("FR-643-AC-29")]
    fn position_base(&self) -> usize;

    /// The number of represented entries.
    #[implements("FR-643-AC-29")]
    fn len(&self) -> usize;

    /// Whether the view represents no entries.
    #[implements("FR-643-AC-29")]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// A cached or semantic letter at a position.
    #[implements("FR-643-AC-29")]
    fn letter(&self, position: u64) -> Option<&TapeLetter> {
        match self.entry(position)? {
            TapeEntry::Read(letter) | TapeEntry::Anchored(_, letter) => Some(letter),
            TapeEntry::Held(_) | TapeEntry::Object(_) | TapeEntry::ObjectSlot(_) => None,
        }
    }

    /// A retained object environment at a position.
    #[implements("FR-643-AC-29")]
    fn object(&self, position: u64) -> Option<&ObjectEnvironment> {
        match self.entry(position)? {
            TapeEntry::Object(environment) => Some(&**environment),
            TapeEntry::Read(_)
            | TapeEntry::Held(_)
            | TapeEntry::Anchored(..)
            | TapeEntry::ObjectSlot(_) => None,
        }
    }
}

impl TapeReadView for LetterTape {
    #[implements("FR-643-AC-29")]
    fn entry(&self, position: u64) -> Option<&TapeEntry> {
        LetterTape::entry(self, position)
    }

    #[implements("FR-643-AC-29")]
    fn position_base(&self) -> usize {
        LetterTape::position_base(self)
    }

    #[implements("FR-643-AC-29")]
    fn len(&self) -> usize {
        LetterTape::len(self)
    }
}

/// Why a reversible tape edit could not reserve or validate its undo span.
#[derive(Debug)]
pub enum TapeJournalError {
    /// A journal or permutation buffer could not be reserved.
    Allocation { requested_bytes: usize },
    /// A requested tail or replacement position is outside the tape.
    InvalidRange,
}

enum TapeUndo {
    Sorted {
        from: usize,
        swaps: Vec<(usize, usize)>,
    },
    Replaced {
        at: usize,
        entry: TapeEntry,
    },
}

/// Reversible tape edits for one carried monitor transaction.
#[implements("FR-643-AC-29")]
pub struct TapeJournal {
    original_len: usize,
    undo: Vec<TapeUndo>,
    #[cfg(feature = "test-support")]
    profiled_capacity_bytes: usize,
    #[cfg(feature = "test-support")]
    nested_undo_capacity_bytes: usize,
}

/// A permutation whose scratch and undo capacity are reserved before it is
/// applied to a tape.
pub struct PreparedTapePermutation {
    from: usize,
    swaps: Vec<(usize, usize)>,
}

impl PreparedTapePermutation {
    /// Capacity retained by the prepared inverse swaps.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn scratch_capacity_bytes(&self) -> usize {
        self.swaps
            .capacity()
            .saturating_mul(std::mem::size_of::<(usize, usize)>())
    }
}

impl TapeJournal {
    /// Start a journal over the tape's current length.
    #[implements("FR-643-AC-29")]
    pub fn new(tape: &LetterTape) -> Self {
        Self {
            original_len: tape.entries.len(),
            undo: Vec::new(),
            #[cfg(feature = "test-support")]
            profiled_capacity_bytes: 0,
            #[cfg(feature = "test-support")]
            nested_undo_capacity_bytes: 0,
        }
    }

    /// Save a transaction savepoint.
    #[implements("FR-643-AC-29")]
    pub fn checkpoint(&self) -> usize {
        self.undo.len()
    }

    #[cfg(feature = "test-support")]
    fn update_capacity_profile(&mut self) {
        let current = self
            .undo
            .capacity()
            .saturating_mul(std::mem::size_of::<TapeUndo>())
            .saturating_add(self.nested_undo_capacity_bytes);
        super::test_support::adjust_live_residual_mark_capacity(
            self.profiled_capacity_bytes,
            current,
        );
        self.profiled_capacity_bytes = current;
    }

    /// Capacity owned by this tape journal, including retained inverse swaps.
    /// The profile uses `capacity * size_of::<T>()`; allocator metadata and
    /// allocations reachable through tape entries are excluded.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn capacity_bytes(&self) -> usize {
        self.undo
            .capacity()
            .saturating_mul(std::mem::size_of::<TapeUndo>())
            .saturating_add(self.nested_undo_capacity_bytes)
    }

    /// Reserve undo entries before a multi-position tape read starts.
    #[implements("FR-643-AC-29")]
    pub fn reserve_edits(&mut self, additional: usize) -> Result<(), TapeJournalError> {
        let requested_bytes = self
            .undo
            .len()
            .checked_add(additional)
            .and_then(|len| len.checked_mul(std::mem::size_of::<TapeUndo>()))
            .unwrap_or(usize::MAX);
        self.undo
            .try_reserve_exact(additional)
            .map_err(|_| TapeJournalError::Allocation { requested_bytes })?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Reserve space for appended tape entries before the surrounding state
    /// transaction changes any of its other positions.
    #[implements("FR-643-AC-29")]
    pub fn reserve_append(
        &mut self,
        tape: &mut LetterTape,
        additional: usize,
    ) -> Result<(), TapeJournalError> {
        let requested_bytes = tape
            .entries
            .len()
            .checked_add(additional)
            .and_then(|len| len.checked_mul(std::mem::size_of::<TapeEntry>()))
            .unwrap_or(usize::MAX);
        tape.entries
            .try_reserve(additional)
            .map_err(|_| TapeJournalError::Allocation { requested_bytes })
    }

    /// Test-support reservation path that exercises the same allocator error
    /// conversion as a real append reservation failure.
    #[cfg(feature = "test-support")]
    #[implements("FR-643-AC-29")]
    pub fn reserve_append_with_test_failure(
        &mut self,
        tape: &mut LetterTape,
        additional: usize,
        fail: bool,
    ) -> Result<(), TapeJournalError> {
        let requested_bytes = tape
            .entries
            .len()
            .checked_add(additional)
            .and_then(|len| len.checked_mul(std::mem::size_of::<TapeEntry>()))
            .unwrap_or(usize::MAX);
        tape.entries
            .try_reserve(if fail { usize::MAX } else { additional })
            .map_err(|_| TapeJournalError::Allocation { requested_bytes })
    }

    /// Prepare a stable tail permutation without changing the tape.
    /// `order[new]` is the old absolute trace position to move to that
    /// position.
    #[implements("FR-643-AC-29")]
    pub fn prepare_permutation(
        &mut self,
        tape: &LetterTape,
        from: usize,
        order: &[usize],
    ) -> Result<PreparedTapePermutation, TapeJournalError> {
        let Some(offset) = from.checked_sub(tape.base) else {
            return Err(TapeJournalError::InvalidRange);
        };
        let Some(tail) = tape.entries.get(offset..) else {
            return Err(TapeJournalError::InvalidRange);
        };
        if order.len() != tail.len() {
            return Err(TapeJournalError::InvalidRange);
        }
        let bytes = order
            .len()
            .checked_mul(std::mem::size_of::<usize>())
            .unwrap_or(usize::MAX);
        let mut inverse = Vec::new();
        inverse
            .try_reserve_exact(order.len())
            .map_err(|_| TapeJournalError::Allocation {
                requested_bytes: bytes,
            })?;
        inverse.resize(order.len(), usize::MAX);
        let swaps_bytes = order
            .len()
            .checked_mul(std::mem::size_of::<(usize, usize)>())
            .unwrap_or(usize::MAX);
        let mut swaps = Vec::new();
        swaps
            .try_reserve_exact(order.len())
            .map_err(|_| TapeJournalError::Allocation {
                requested_bytes: swaps_bytes,
            })?;
        #[cfg(feature = "test-support")]
        super::test_support::record_scratch_capacity(
            inverse
                .capacity()
                .saturating_mul(std::mem::size_of::<usize>())
                .saturating_add(
                    swaps
                        .capacity()
                        .saturating_mul(std::mem::size_of::<(usize, usize)>()),
                ),
        );
        self.undo
            .try_reserve(1)
            .map_err(|_| TapeJournalError::Allocation {
                requested_bytes: self
                    .undo
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<TapeUndo>()),
            })?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        for (new, old) in order.iter().copied().enumerate() {
            let Some(old) = old.checked_sub(from) else {
                return Err(TapeJournalError::InvalidRange);
            };
            let Some(slot) = inverse.get_mut(old) else {
                return Err(TapeJournalError::InvalidRange);
            };
            if *slot != usize::MAX {
                return Err(TapeJournalError::InvalidRange);
            }
            *slot = new;
        }
        if inverse.contains(&usize::MAX) {
            return Err(TapeJournalError::InvalidRange);
        }
        for at in 0..inverse.len() {
            while inverse[at] != at {
                let other = inverse[at];
                inverse.swap(at, other);
                swaps.push((at, other));
            }
        }
        Ok(PreparedTapePermutation {
            from: offset,
            swaps,
        })
    }

    /// Prepare the same inverse swaps admitted by another aligned vector.
    /// Reserves this journal's undo copy before either vector is mutated.
    #[implements("FR-643-AC-29")]
    pub fn prepare_swaps(
        &mut self,
        tape: &LetterTape,
        from: usize,
        length: usize,
        swaps: &[(usize, usize)],
    ) -> Result<PreparedTapePermutation, TapeJournalError> {
        self.prepare_swaps_with_scratch(tape, from, length, swaps, 0)
    }

    /// Prepare a tape permutation while accounting for other explicitly owned
    /// scratch buffers that remain live across this call.
    #[cfg(feature = "test-support")]
    #[doc(hidden)]
    pub fn prepare_swaps_with_external_scratch(
        &mut self,
        tape: &LetterTape,
        from: usize,
        length: usize,
        swaps: &[(usize, usize)],
        external_scratch_bytes: usize,
    ) -> Result<PreparedTapePermutation, TapeJournalError> {
        self.prepare_swaps_with_scratch(tape, from, length, swaps, external_scratch_bytes)
    }

    fn prepare_swaps_with_scratch(
        &mut self,
        tape: &LetterTape,
        from: usize,
        length: usize,
        swaps: &[(usize, usize)],
        external_scratch_bytes: usize,
    ) -> Result<PreparedTapePermutation, TapeJournalError> {
        let Some(offset) = from.checked_sub(tape.base) else {
            return Err(TapeJournalError::InvalidRange);
        };
        if offset.saturating_add(length) > tape.entries.len()
            || swaps
                .iter()
                .any(|(left, right)| *left >= length || *right >= length)
        {
            return Err(TapeJournalError::InvalidRange);
        }
        self.undo
            .try_reserve(1)
            .map_err(|_| TapeJournalError::Allocation {
                requested_bytes: self
                    .undo
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<TapeUndo>()),
            })?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let requested_bytes = swaps
            .len()
            .checked_mul(std::mem::size_of::<(usize, usize)>())
            .unwrap_or(usize::MAX);
        let mut copied = Vec::new();
        copied
            .try_reserve_exact(swaps.len())
            .map_err(|_| TapeJournalError::Allocation { requested_bytes })?;
        #[cfg(feature = "test-support")]
        super::test_support::record_scratch_capacity(
            external_scratch_bytes.saturating_add(
                copied
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(usize, usize)>()),
            ),
        );
        #[cfg(not(feature = "test-support"))]
        let _ = external_scratch_bytes;
        copied.extend_from_slice(swaps);
        Ok(PreparedTapePermutation {
            from: offset,
            swaps: copied,
        })
    }

    /// Apply a previously reserved tail permutation without allocating.
    #[implements("FR-643-AC-29")]
    pub fn apply_permutation(&mut self, tape: &mut LetterTape, prepared: PreparedTapePermutation) {
        for (left, right) in &prepared.swaps {
            tape.entries
                .swap(prepared.from + *left, prepared.from + *right);
        }
        self.undo.push(TapeUndo::Sorted {
            from: prepared.from,
            swaps: prepared.swaps,
        });
        #[cfg(feature = "test-support")]
        if let Some(TapeUndo::Sorted { swaps, .. }) = self.undo.last() {
            self.nested_undo_capacity_bytes = self.nested_undo_capacity_bytes.saturating_add(
                swaps
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(usize, usize)>()),
            );
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
    }

    /// Replace one entry, keeping the old entry for rollback.
    #[implements("FR-643-AC-29")]
    pub fn replace(
        &mut self,
        tape: &mut LetterTape,
        at: usize,
        entry: TapeEntry,
    ) -> Result<(), TapeJournalError> {
        if at < tape.base || at.saturating_sub(tape.base) >= tape.entries.len() {
            return Err(TapeJournalError::InvalidRange);
        }
        self.undo
            .try_reserve(1)
            .map_err(|_| TapeJournalError::Allocation {
                requested_bytes: self
                    .undo
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<TapeUndo>()),
            })?;
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        let old = tape
            .replace_and_return(at, entry)
            .ok_or(TapeJournalError::InvalidRange)?;
        self.undo.push(TapeUndo::Replaced { at, entry: old });
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
        Ok(())
    }

    /// Reverse edits after `checkpoint`, preserving earlier transaction edits.
    #[implements("FR-643-AC-29")]
    pub fn rollback_to(&mut self, tape: &mut LetterTape, checkpoint: usize) {
        for undo in self.undo.drain(checkpoint..).rev() {
            #[cfg(feature = "test-support")]
            if let TapeUndo::Sorted { swaps, .. } = &undo {
                self.nested_undo_capacity_bytes = self.nested_undo_capacity_bytes.saturating_sub(
                    swaps
                        .capacity()
                        .saturating_mul(std::mem::size_of::<(usize, usize)>()),
                );
            }
            match undo {
                TapeUndo::Sorted { from, swaps } => {
                    for (left, right) in swaps.into_iter().rev() {
                        tape.entries.swap(from + left, from + right);
                    }
                }
                TapeUndo::Replaced { at, entry } => {
                    let _ = tape.replace_and_return(at, entry);
                }
            }
        }
        #[cfg(feature = "test-support")]
        self.update_capacity_profile();
    }

    /// Restore the tape to its original length and undo every edit.
    #[implements("FR-643-AC-29")]
    pub fn rollback(&mut self, tape: &mut LetterTape) {
        self.rollback_to(tape, 0);
        tape.truncate(tape.base.saturating_add(self.original_len));
    }

    /// Discard undo spans after the surrounding operation commits.
    #[implements("FR-643-AC-29")]
    pub fn commit(self) {}
}

#[cfg(feature = "test-support")]
impl Drop for TapeJournal {
    fn drop(&mut self) {
        super::test_support::adjust_live_residual_mark_capacity(self.profiled_capacity_bytes, 0);
    }
}

impl LetterTape {
    /// An empty tape whose first recorded entry will have absolute index `base`.
    pub fn starting_at(base: usize) -> Self {
        Self {
            base,
            ..Self::default()
        }
    }

    /// The first retained entry's absolute index.
    pub fn position_base(&self) -> usize {
        self.base
    }

    /// Forget a committed prefix of the tape without changing later indices.
    pub fn forget_before(&mut self, first: usize) {
        let drop = first.saturating_sub(self.base).min(self.entries.len());
        let held = self
            .entries
            .drain(..drop)
            .filter(|entry| !matches!(entry, TapeEntry::Read(_)))
            .count();
        self.held = self
            .held
            .saturating_sub(u64::try_from(held).unwrap_or(u64::MAX));
        self.base = self.base.saturating_add(drop);
    }

    /// An empty tape.
    pub fn new() -> Self {
        Self::default()
    }

    /// Append the next position.
    pub fn push(&mut self, entry: TapeEntry) {
        if !matches!(entry, TapeEntry::Read(_)) {
            self.held = self.held.saturating_add(1);
        }
        self.entries.push(entry);
    }

    /// Keep the first `len` positions, undoing the advances after them.
    pub fn truncate(&mut self, len: usize) {
        let len = len.saturating_sub(self.base);
        while self.entries.len() > len {
            if let Some(
                TapeEntry::Held(_)
                | TapeEntry::Anchored(..)
                | TapeEntry::Object(_)
                | TapeEntry::ObjectSlot(_),
            ) = self.entries.pop()
            {
                self.held = self.held.saturating_sub(1);
            }
        }
    }

    /// The number of positions.
    pub fn len(&self) -> usize {
        self.base.saturating_add(self.entries.len())
    }

    /// Apply an already prepared in-range permutation without recording it.
    /// Provisional reads reverse the same swaps before their transaction
    /// returns to its insertion-order state.
    #[implements("FR-643-AC-29")]
    pub fn swap_positions(
        &mut self,
        from: usize,
        length: usize,
        swaps: &[(usize, usize)],
    ) -> Result<(), TapeJournalError> {
        let Some(offset) = from.checked_sub(self.base) else {
            return Err(TapeJournalError::InvalidRange);
        };
        if offset.saturating_add(length) > self.entries.len()
            || swaps
                .iter()
                .any(|(left, right)| *left >= length || *right >= length)
        {
            return Err(TapeJournalError::InvalidRange);
        }
        for &(left, right) in swaps {
            self.entries.swap(offset + left, offset + right);
        }
        Ok(())
    }

    /// Whether the tape has no position.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The entry at `index`.
    pub fn entry(&self, index: u64) -> Option<&TapeEntry> {
        usize::try_from(index)
            .ok()
            .and_then(|index| index.checked_sub(self.base))
            .and_then(|index| self.entries.get(index))
    }

    /// Every entry, in trace order.
    pub fn entries(&self) -> &[TapeEntry] {
        &self.entries
    }

    /// Put `entry` at `index` in place of the entry there (FR-820: a snapshot
    /// position read into its letter after it was held). An index past the
    /// tape changes nothing.
    pub fn replace(&mut self, index: usize, entry: TapeEntry) {
        let _ = self.replace_and_return(index, entry);
    }

    /// Replace `entry` and return the prior value, if present.
    fn replace_and_return(&mut self, index: usize, entry: TapeEntry) -> Option<TapeEntry> {
        let Some(slot) = index
            .checked_sub(self.base)
            .and_then(|index| self.entries.get_mut(index))
        else {
            return None;
        };
        let was_held = !matches!(slot, TapeEntry::Read(_));
        let held = !matches!(entry, TapeEntry::Read(_));
        let old = std::mem::replace(slot, entry);
        match (was_held, held) {
            (true, false) => self.held = self.held.saturating_sub(1),
            (false, true) => self.held = self.held.saturating_add(1),
            _ => {}
        }
        Some(old)
    }

    /// The number of positions held by value.
    pub fn held(&self) -> u64 {
        self.held
    }

    /// Put the positions from `from` in `order`, the tail's indices relative
    /// to `from` in their new order: a timestamped trace's positions take
    /// their canonical order once progress covers them (FR-501).
    pub fn reorder_tail(&mut self, from: usize, order: &[usize]) {
        let Some(tail) = self.entries.get(from..) else {
            return;
        };
        if order.len() != tail.len() {
            return;
        }
        let reordered: Vec<TapeEntry> = order
            .iter()
            .filter_map(|index| tail.get(*index).cloned())
            .collect();
        self.entries.truncate(from);
        self.entries.extend(reordered);
    }
}

/// FR-820: read the record sample `sample` into its letter for an evaluation
/// that reads samples through FR-330's observed letters (the infinite-trace
/// route, and FR-504's open-scope reading of a closed-trace clause): each
/// `holds` atom, the guard of a guarded clause and the captures of a captured
/// clause, each read once under `ctx`. A reading that does not reduce to a
/// letter (an undefined atom, a refused condition, a failed or stopped read)
/// keeps the sample by value. Window aggregates are not read here.
///
/// # Errors
///
/// The stop of the copy that holds a sample by value.
pub fn read_sample_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    sample: &Value,
    ctx: &mut EvalContext<'_>,
) -> Result<TapeEntry, LetterStop> {
    let samples = std::slice::from_ref(sample);
    match read_letter(package, clause, ObservedPositions::Samples(samples), ctx)? {
        Some(letter) => Ok(TapeEntry::Read(letter)),
        None => Ok(TapeEntry::Held(share_value(ctx, sample)?)),
    }
}

/// A copy of `value` shared under the storage owner of `ctx`, which a tape
/// holds and clones without copying again.
///
/// # Errors
///
/// The stop of the copy.
pub fn share_value(ctx: &EvalContext<'_>, value: &Value) -> Result<StorageBox<Value>, LetterStop> {
    let copy = super::letters::copy_value(ctx, value)?;
    StorageBox::admitted(copy, ctx.bounds(), ctx.builder())
        .map_err(|stop| LetterStop::of_kernel(ctx, stop))
}

/// FR-820: [`read_sample_letter`] for a snapshot position: the letter of the
/// object environment `environment` admitted, with the clause's `over`
/// parameter bound to `over`. A reading that does not reduce keeps the
/// environment ([`TapeEntry::Object`]).
pub fn read_object_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environment: ObjectEnvironment,
    over: &ObjectReference,
    ctx: &mut EvalContext<'_>,
) -> TapeEntry {
    match read_object_letter_view(package, clause, &environment, over, ctx) {
        Ok(Some(letter)) => TapeEntry::Read(letter),
        Ok(None) | Err(_) => TapeEntry::Object(Box::new(environment)),
    }
}

/// Read an object letter without taking ownership of or cloning the retained
/// environment. `None` leaves its existing `TapeEntry::Object` in place.
#[implements("FR-350-AC-35", "FR-643-AC-29")]
pub fn read_object_letter_view(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    environment: &ObjectEnvironment,
    over: &ObjectReference,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TapeLetter>, LetterStop> {
    read_letter(
        package,
        clause,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(environment),
            over,
        },
        ctx,
    )
}

#[cfg(test)]
mod journal_tests {
    use ix_trace_rs::trace;

    use super::{LetterTape, TapeEntry, TapeJournal, TapeLetter, TapeReading};

    fn letter(reading: TapeReading) -> TapeEntry {
        TapeEntry::Read(TapeLetter::new(vec![(0, reading)], None, false))
    }

    #[test]
    #[trace("FR-643-AC-29")]
    fn tape_permutation_and_replacement_rollback_restore_exact_letters() {
        let mut tape = LetterTape::new();
        tape.push(letter(TapeReading::True));
        tape.push(letter(TapeReading::False));
        let mut journal = TapeJournal::new(&tape);

        let prepared = journal
            .prepare_permutation(&tape, 0, &[1, 0])
            .expect("the admitted permutation fits the tape");
        journal.apply_permutation(&mut tape, prepared);
        journal
            .replace(&mut tape, 0, letter(TapeReading::True))
            .expect("the replacement has a reserved undo row");

        journal.rollback(&mut tape);
        assert!(matches!(
            tape.entry(0),
            Some(TapeEntry::Read(letter)) if letter.atom(0) == Some(TapeReading::True)
        ));
        assert!(matches!(
            tape.entry(1),
            Some(TapeEntry::Read(letter)) if letter.atom(0) == Some(TapeReading::False)
        ));
    }
}

/// The letter of the one position `positions` holds, or `None` when a reading
/// there does not reduce to one.
fn read_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<TapeLetter>, LetterStop> {
    let mut letters = ObservedLetters::over(
        package,
        clause,
        positions,
        TemporalTrace::Finite { len: 1 },
        ctx,
    );
    let at = TemporalPosition::new(0);
    if let Err(stop) = super::letters::enter_position(&mut letters, at, ctx) {
        return match stop {
            LetterStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                ..
            }) => Err(stop),
            _ => Ok(None),
        };
    }
    let checked = clause.clause();
    let formula = checked.formula();
    let mut atoms = Vec::new();
    let requested = formula
        .nodes()
        .len()
        .saturating_mul(std::mem::size_of::<(usize, TapeReading)>());
    atoms
        .try_reserve_exact(formula.nodes().len())
        .map_err(|_| {
            LetterStop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested,
            })
        })?;
    for (index, node) in formula.nodes().iter().enumerate() {
        match node {
            FormulaNode::Holds => {
                let Some(id) = formula.node_id(index) else {
                    return Ok(None);
                };
                let reading = match letters.atom(id, at, ctx) {
                    Ok(reading) => reading,
                    Err(LetterStop::Encoding(
                        allocation @ fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            ..
                        },
                    )) => return Err(LetterStop::Encoding(allocation)),
                    Err(_) => return Ok(None),
                };
                let Some(reading) = TapeReading::of(&reading) else {
                    return Ok(None);
                };
                atoms.push((index, reading));
            }
            FormulaNode::Aggregate => return Ok(None),
            _ => {}
        }
    }
    let activation = match checked.activation() {
        Activation::Each { guarded: true } => match letters.activation(at, ctx) {
            Ok(AtomReading::True) => Some(true),
            Ok(AtomReading::False) => Some(false),
            Err(LetterStop::Encoding(
                allocation @ fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. },
            )) => return Err(LetterStop::Encoding(allocation)),
            _ => return Ok(None),
        },
        _ => None,
    };
    let captures = if checked.captures().is_empty() {
        false
    } else {
        match letters.captures(at, ctx) {
            Ok(CaptureReading::Fixed) => true,
            Err(LetterStop::Encoding(
                allocation @ fsl_foundation::diagnostic::EncodingRefusal::Allocation { .. },
            )) => return Err(LetterStop::Encoding(allocation)),
            _ => return Ok(None),
        }
    };
    Ok(Some(TapeLetter::new(atoms, activation, captures)))
}
