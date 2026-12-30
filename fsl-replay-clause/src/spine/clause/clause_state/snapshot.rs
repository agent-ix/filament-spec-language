// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820: a carried clause state over snapshot positions (`over` names a
//! model object).
//!
//! Each snapshot is admitted once, when it arrives, and read into its letter
//! over the object `over` resolves to in the observation at position 0. A
//! position whose reading does not reduce keeps its object environment on the
//! tape. A `Finite` trace's report is the stream's outcome; a `Progressed` or
//! `Timestamped` trace's is FR-501's carried window over the tape. A
//! violation's decisive atom is found by the descent over the slice of the
//! tape it can read ([`ClauseStream::descent_floor`]), and its record reads
//! the snapshot at the atom's position, so the state keeps a snapshot's bytes
//! only where a decisive record can still read it: positions the stream may
//! still descend to with a `holds` atom that reads false, and positions held
//! as environments. Position 0's bytes are kept to resolve `over` again from
//! the state's bytes.

use filament_checked::model::temporal::{Activation, FormulaNode, FormulaNodeId, UnaryTemporal};
use fsl_eval::context::EvalContext;
use fsl_eval::temporal::{
    descend_positions, push_object, read_object_letter_view, read_object_stop, ClauseStream,
    DecisiveAtom, DescentSlice, LetterTape, ObservedRun, TapeEntry, TapeJournal, TapeLetter,
    TapeReadView, TapeReading,
};
use fsl_replay_spine::spine::trace_input::OverObject;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmissionFailure, DocumentProvision, DocumentRef, Provisions,
};
use ix_trace_rs::implements;

/// Stable-slot rows for snapshot payloads. The vector is keyed in ascending
/// slot order, so an undo journal restores removals by moving their payloads
/// back into the same allocation instead of reinserting into a tree.
#[derive(Debug)]
pub(super) struct SlotRows<T> {
    pub(super) rows: Vec<(u64, T)>,
}

impl<T> Default for SlotRows<T> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

/// Snapshot admission and its tape allocation, prepared before a marked
/// advance changes the state.
pub(super) struct PreparedSnapshot {
    retained: Vec<u8>,
    environment: Option<ObjectEnvironment>,
    pub(super) failure: Option<AdmissionFailure>,
    over: Option<Result<filament_exact::ObjectReference, OverMiss>>,
    pub(super) pending_failures: Vec<(u64, AdmissionFailure)>,
}

impl PreparedSnapshot {
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn position_failure(&self, current_slot: u64) -> Option<(u64, &AdmissionFailure)> {
        self.failure
            .as_ref()
            .map(|failure| (current_slot, failure))
            .or_else(|| {
                self.pending_failures
                    .first()
                    .map(|(slot, failure)| (*slot, failure))
            })
    }
}

impl<T> SlotRows<T> {
    #[implements("FR-643-AC-29")]
    fn index(&self, slot: u64) -> Result<usize, usize> {
        self.rows.binary_search_by_key(&slot, |(key, _)| *key)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn as_slice(&self) -> &[(u64, T)] {
        &self.rows
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn contains_key(&self, slot: &u64) -> bool {
        self.index(*slot).is_ok()
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn get(&self, slot: &u64) -> Option<&T> {
        self.index(*slot)
            .ok()
            .and_then(|index| self.rows.get(index))
            .map(|(_, row)| row)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn keys(&self) -> impl Iterator<Item = &u64> {
        self.rows.iter().map(|(slot, _)| slot)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert_direct(&mut self, slot: u64, value: T) {
        match self.index(slot) {
            Ok(index) => self.rows[index].1 = value,
            Err(index) => self.rows.insert(index, (slot, value)),
        }
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert_fallible(
        &mut self,
        slot: u64,
        value: T,
    ) -> Result<(), super::ClauseRefusal> {
        match self.index(slot) {
            Ok(index) => self.rows[index].1 = value,
            Err(index) => {
                let requested = self
                    .rows
                    .len()
                    .saturating_add(1)
                    .saturating_mul(std::mem::size_of::<(u64, T)>());
                self.rows
                    .try_reserve(1)
                    .map_err(|_| super::allocation_refusal(requested))?;
                self.rows.insert(index, (slot, value));
            }
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn reserve_one(&mut self) -> Result<(), super::ClauseRefusal> {
        let requested = self
            .rows
            .len()
            .saturating_add(1)
            .saturating_mul(std::mem::size_of::<(u64, T)>());
        self.rows
            .try_reserve(1)
            .map_err(|_| super::allocation_refusal(requested))
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn reserve_additional(
        &mut self,
        additional: usize,
    ) -> Result<(), super::ClauseRefusal> {
        let requested = self
            .rows
            .len()
            .saturating_add(additional)
            .saturating_mul(std::mem::size_of::<(u64, T)>());
        self.rows
            .try_reserve(additional)
            .map_err(|_| super::allocation_refusal(requested))
    }

    #[cfg(feature = "test-support")]
    #[implements("FR-643-AC-29")]
    pub(super) fn reserve_one_with_test_failure(
        &mut self,
        fail: bool,
    ) -> Result<(), super::ClauseRefusal> {
        let requested = self
            .rows
            .len()
            .saturating_add(1)
            .saturating_mul(std::mem::size_of::<(u64, T)>());
        self.rows
            .try_reserve(if fail { usize::MAX } else { 1 })
            .map_err(|_| super::allocation_refusal(requested))
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert(&mut self, slot: u64, value: T) -> Option<T> {
        match self.index(slot) {
            Ok(index) => Some(std::mem::replace(&mut self.rows[index].1, value)),
            Err(index) => {
                self.rows.insert(index, (slot, value));
                None
            }
        }
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove_direct(&mut self, slot: &u64) -> Option<T> {
        self.index(*slot)
            .ok()
            .map(|index| self.rows.remove(index).1)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove(&mut self, slot: &u64) -> Option<T> {
        self.remove_direct(slot)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, T)>,
        slot: u64,
        value: T,
    ) -> Result<(), super::ClauseRefusal> {
        match self.index(slot) {
            Ok(index) => journal
                .replace(&mut self.rows, index, (slot, value))
                .map_err(super::journal_refusal),
            Err(index) => journal
                .insert(&mut self.rows, index, (slot, value))
                .map_err(super::journal_refusal),
        }
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, T)>,
        slot: &u64,
    ) -> Result<(), super::ClauseRefusal> {
        if let Ok(index) = self.index(*slot) {
            journal
                .remove(&mut self.rows, index..index + 1)
                .map_err(super::journal_refusal)?;
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn retain_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, T)>,
        mut keep: impl FnMut(&u64, &T) -> bool,
    ) -> Result<(), super::ClauseRefusal> {
        journal
            .retain(&mut self.rows, |(slot, value)| keep(slot, value))
            .map_err(super::journal_refusal)
    }
}

/// Snapshot byte rows use stable slots with tombstones. Removing one expired
/// payload drops its bytes immediately without shifting the retained window;
/// occasional journaled compaction bounds dead-slot storage amortized over
/// many appends.
#[derive(Debug, Default)]
pub(super) struct ByteRows {
    rows: Vec<(u64, Option<Vec<u8>>)>,
    live: usize,
    tombstones: usize,
}

impl ByteRows {
    #[implements("FR-643-AC-29")]
    fn index(&self, slot: u64) -> Result<usize, usize> {
        self.rows.binary_search_by_key(&slot, |(key, _)| *key)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn len(&self) -> usize {
        self.live
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn counts(&self) -> (usize, usize) {
        (self.live, self.tombstones)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn is_empty(&self) -> bool {
        self.live == 0
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn as_slice(&self) -> &[(u64, Option<Vec<u8>>)] {
        &self.rows
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn entries(&self) -> impl Iterator<Item = (u64, &Vec<u8>)> {
        self.rows
            .iter()
            .filter_map(|(slot, bytes)| bytes.as_ref().map(|bytes| (*slot, bytes)))
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn keys(&self) -> impl Iterator<Item = &u64> {
        self.rows
            .iter()
            .filter_map(|(slot, bytes)| bytes.as_ref().map(|_| slot))
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn contains_key(&self, slot: &u64) -> bool {
        self.get(slot).is_some()
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn get(&self, slot: &u64) -> Option<&Vec<u8>> {
        self.index(*slot)
            .ok()
            .and_then(|index| self.rows.get(index))
            .and_then(|(_, bytes)| bytes.as_ref())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn reserve_one(&mut self) -> Result<(), super::ClauseRefusal> {
        let requested = self
            .rows
            .len()
            .saturating_add(1)
            .saturating_mul(std::mem::size_of::<(u64, Option<Vec<u8>>)>());
        self.rows
            .try_reserve(1)
            .map_err(|_| super::allocation_refusal(requested))
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert_fallible(
        &mut self,
        slot: u64,
        bytes: Vec<u8>,
    ) -> Result<(), super::ClauseRefusal> {
        match self.index(slot) {
            Ok(index) => {
                if self.rows[index].1.is_none() {
                    self.live = self.live.saturating_add(1);
                    self.tombstones = self.tombstones.saturating_sub(1);
                }
                self.rows[index].1 = Some(bytes);
            }
            Err(index) => {
                self.reserve_one()?;
                self.rows.insert(index, (slot, Some(bytes)));
                self.live = self.live.saturating_add(1);
            }
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn insert_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        slot: u64,
        bytes: Vec<u8>,
    ) -> Result<(), super::ClauseRefusal> {
        match self.index(slot) {
            Ok(index) => {
                let was_tombstone = self.rows[index].1.is_none();
                journal
                    .replace(&mut self.rows, index, (slot, Some(bytes)))
                    .map_err(super::journal_refusal)?;
                if was_tombstone {
                    self.live = self.live.saturating_add(1);
                    self.tombstones = self.tombstones.saturating_sub(1);
                }
            }
            Err(index) => {
                journal
                    .insert(&mut self.rows, index, (slot, Some(bytes)))
                    .map_err(super::journal_refusal)?;
                self.live = self.live.saturating_add(1);
            }
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove(&mut self, slot: &u64) -> Option<Vec<u8>> {
        let index = self.index(*slot).ok()?;
        let bytes = self.rows.get_mut(index)?.1.take()?;
        self.live = self.live.saturating_sub(1);
        self.tombstones = self.tombstones.saturating_add(1);
        self.compact_unjournaled_if_needed();
        Some(bytes)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        slot: &u64,
    ) -> Result<(), super::ClauseRefusal> {
        let Ok(index) = self.index(*slot) else {
            return Ok(());
        };
        if self.rows[index].1.is_none() {
            return Ok(());
        }
        journal
            .replace(&mut self.rows, index, (*slot, None))
            .map_err(super::journal_refusal)?;
        self.live = self.live.saturating_sub(1);
        self.tombstones = self.tombstones.saturating_add(1);
        self.compact_journaled_if_needed(journal)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn remove_slots_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        slots: &[u64],
    ) -> Result<(), super::ClauseRefusal> {
        for slot in slots.iter().rev() {
            self.remove_journaled(journal, slot)?;
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn retain_journaled(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        mut keep: impl FnMut(&u64, &Vec<u8>) -> bool,
    ) -> Result<(), super::ClauseRefusal> {
        let mut live = 0;
        journal
            .retain_in_place(&mut self.rows, |(slot, bytes)| {
                let retained = bytes.as_ref().is_some_and(|bytes| keep(slot, bytes));
                live += usize::from(retained);
                retained
            })
            .map_err(super::journal_refusal)?;
        self.live = live;
        self.tombstones = self.rows.len().saturating_sub(live);
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn rollback(
        &mut self,
        mut journal: fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        counts: (usize, usize),
    ) {
        journal.rollback(&mut self.rows);
        (self.live, self.tombstones) = counts;
    }

    #[implements("FR-643-AC-29")]
    fn compact_journaled_if_needed(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
    ) -> Result<(), super::ClauseRefusal> {
        if self.tombstones < 64 || self.tombstones.saturating_mul(8) < self.rows.len() {
            return Ok(());
        }
        journal
            .retain_in_place(&mut self.rows, |(_, bytes)| bytes.is_some())
            .map_err(super::journal_refusal)?;
        self.tombstones = 0;
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    fn compact_unjournaled_if_needed(&mut self) {
        if self.tombstones >= 64 && self.tombstones.saturating_mul(8) >= self.rows.len() {
            self.rows.retain(|(_, bytes)| bytes.is_some());
            self.tombstones = 0;
        }
    }
}

#[implements("FR-643-AC-29")]
fn fallible_copy_bytes(bytes: &[u8]) -> Result<Vec<u8>, super::ClauseRefusal> {
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(bytes.len())
        .map_err(|_| super::allocation_refusal(bytes.len()))?;
    copied.extend_from_slice(bytes);
    Ok(copied)
}

#[implements("FR-643-AC-29")]
fn fallible_clone_letter(letter: &TapeLetter) -> Result<TapeLetter, super::ClauseRefusal> {
    letter.try_clone().map_err(super::tape_journal_refusal)
}

#[implements("FR-643-AC-29")]
fn provisional_read_start(from: u64, watermark: Option<u64>, preserve: bool) -> u64 {
    if preserve {
        watermark.map_or(from, |held| from.max(held))
    } else {
        from
    }
}

#[implements("FR-350-AC-35", "FR-643-AC-29")]
fn snapshot_prune_ranges(
    previous: Option<(Option<u64>, Option<Option<u64>>)>,
    policy: (Option<u64>, Option<Option<u64>>),
    identity_base: u64,
    cursor: usize,
    total: usize,
) -> ([(usize, usize); 2], usize) {
    let mut ranges = [(0, 0); 2];
    let mut count = 0;
    let full_scan = match previous {
        None => true,
        Some((_, previous_found)) if previous_found != policy.1 => true,
        Some((previous_floor, _)) => match (previous_floor, policy.0) {
            (Some(old), Some(new)) if new < old => true,
            (Some(_), None) => true,
            (None, Some(new)) if policy.1.is_none() => {
                let end = usize::try_from(new.saturating_sub(identity_base))
                    .unwrap_or(usize::MAX)
                    .min(cursor)
                    .min(total);
                if end > 0 {
                    ranges[count] = (0, end);
                    count += 1;
                }
                false
            }
            (Some(old), Some(new)) if new > old && policy.1.is_none() => {
                let start = usize::try_from(old.saturating_sub(identity_base))
                    .unwrap_or(usize::MAX)
                    .min(cursor)
                    .min(total);
                let end = usize::try_from(new.saturating_sub(identity_base))
                    .unwrap_or(usize::MAX)
                    .min(cursor)
                    .min(total);
                if end > start {
                    ranges[count] = (start, end);
                    count += 1;
                }
                false
            }
            _ => false,
        },
    };
    if full_scan {
        return ([(0, total), (0, 0)], 1);
    }
    let suffix = cursor.min(total);
    if suffix < total {
        ranges[count] = (suffix, total);
        count += 1;
    }
    (ranges, count)
}

pub(super) use super::super::temporal::OverMiss;
use super::super::temporal::{
    complete_population_over_failure, decisive_over, resolve_over, streamed_sample_report,
    with_decisive_by, SnapshotTape,
};
use super::super::{
    ClauseDisposition, ClauseRunReport, ClauseRunUsage, CompiledRun, ConsequentEventRefusal,
    ConsequentSourceEvents, TemporalVerdict,
};
use super::{refusal, ClauseRefusal, ClauseState, ClauseTraceKind};
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_spine::spine::trace_input::TraceInput;

/// What a snapshot state read of its positions besides the tape.
#[derive(Debug, Default)]
pub(super) struct SnapshotRead {
    /// The object `over` resolves to at position 0, once position 0 is read.
    pub(super) over: Option<Result<filament_exact::ObjectReference, OverMiss>>,
    /// The positions whose admission failed, by position: the first is the
    /// report. A trace that is not `Timestamped` admits nothing after it.
    pub(super) failed: SlotRows<AdmissionFailure>,
    /// The snapshot bytes the state keeps, by position.
    pub(super) bytes: ByteRows,
    /// Admitted environments retained by stable slot.
    pub(super) environments: SlotRows<ObjectEnvironment>,
    /// Derived provisional letters keyed by their stable source slot.
    pub(super) provisional_reads: SlotRows<ProvisionalSnapshotRead>,
    /// First logical position not yet covered by the provisional read cache.
    pub(super) provisional_read_watermark: Option<u64>,
    /// The position at which the stream's reading stopped.
    pub(super) stop: Option<u64>,
}

#[derive(Clone, Debug)]
pub(super) struct ProvisionalSnapshotRead {
    pub(super) letter: Option<TapeLetter>,
}

#[derive(Debug)]
struct SnapshotReadView<'a> {
    tape: &'a LetterTape,
    seen: &'a [super::Seen],
    identity_base: u64,
    reads: &'a SlotRows<ProvisionalSnapshotRead>,
    environments: &'a SlotRows<ObjectEnvironment>,
    pending_from: usize,
    pending_order: &'a [usize],
    ordered: bool,
}

impl SnapshotReadView<'_> {
    fn source_index(&self, position: u64) -> Option<usize> {
        let offset = usize::try_from(position.checked_sub(self.identity_base)?).ok()?;
        if self.ordered && offset >= self.pending_from {
            self.pending_order.get(offset - self.pending_from).copied()
        } else {
            Some(offset)
        }
    }
}

impl TapeReadView for SnapshotReadView<'_> {
    #[implements("FR-643-AC-29")]
    fn entry(&self, position: u64) -> Option<&TapeEntry> {
        let source = self.source_index(position)?;
        self.tape.entry(
            self.identity_base
                .saturating_add(u64::try_from(source).unwrap_or(u64::MAX)),
        )
    }

    #[implements("FR-643-AC-29")]
    fn position_base(&self) -> usize {
        self.tape.position_base()
    }

    #[implements("FR-643-AC-29")]
    fn len(&self) -> usize {
        self.tape.len()
    }

    #[implements("FR-643-AC-29")]
    fn letter(&self, position: u64) -> Option<&TapeLetter> {
        let Some(source) = self.source_index(position) else {
            return TapeReadView::letter(self.tape, position);
        };
        let Some(seen) = self.seen.get(source) else {
            return TapeReadView::letter(self.tape, position);
        };
        let slot = seen.slot;
        match self.reads.get(&slot) {
            Some(read) => read.letter.as_ref(),
            None => TapeReadView::letter(
                self.tape,
                self.identity_base
                    .saturating_add(u64::try_from(source).unwrap_or(u64::MAX)),
            ),
        }
    }

    #[implements("FR-643-AC-29")]
    fn object(&self, position: u64) -> Option<&ObjectEnvironment> {
        let source = self.source_index(position)?;
        let seen = self.seen.get(source)?;
        let source_position = self
            .identity_base
            .saturating_add(u64::try_from(source).unwrap_or(u64::MAX));
        match self.tape.entry(source_position)? {
            TapeEntry::ObjectSlot(slot) if *slot == seen.slot => self.environments.get(slot),
            TapeEntry::Object(environment) => Some(&**environment),
            TapeEntry::Read(_) | TapeEntry::Held(_) | TapeEntry::Anchored(..) => None,
            TapeEntry::ObjectSlot(_) => None,
        }
    }
}

impl SnapshotRead {
    /// The number of positions whose snapshot the state holds.
    pub(super) fn retained(&self) -> u64 {
        u64::try_from(self.bytes.len()).unwrap_or(u64::MAX)
    }
}

/// An `over` resolution whose universe admission stopped is the call's
/// refusal, never a missed `over`.
fn carried_over(
    ctx: &EvalContext<'_>,
    resolved: Result<filament_exact::ObjectReference, OverMiss>,
) -> Result<Result<filament_exact::ObjectReference, OverMiss>, ClauseRefusal> {
    match resolved {
        Err(OverMiss::Universe(AdmissionFailure::Stopped(stop))) => {
            Err(super::refusal::stopped(ctx, stop))
        }
        Err(OverMiss::Universe(AdmissionFailure::Recorded(record))) => {
            Err(ClauseRefusal::Stopped(record))
        }
        other => Ok(other),
    }
}

/// A population failure of `over` whose admission stopped is the call's
/// refusal, never a failed position.
fn carried_failure(
    ctx: &EvalContext<'_>,
    failure: Option<AdmissionFailure>,
) -> Result<Option<AdmissionFailure>, ClauseRefusal> {
    match failure {
        Some(AdmissionFailure::Stopped(stop)) => Err(super::refusal::stopped(ctx, stop)),
        Some(AdmissionFailure::Recorded(record)) => Err(ClauseRefusal::Stopped(record)),
        other => Ok(other),
    }
}

/// Whether `entry` is a letter with a `holds` atom that reads false there: a
/// decisive atom reads false at its position.
fn reads_false(entry: Option<&TapeEntry>) -> bool {
    match entry {
        Some(TapeEntry::Read(letter)) => letter
            .atoms()
            .iter()
            .any(|(_, reading)| *reading == TapeReading::False),
        Some(
            TapeEntry::Held(_)
            | TapeEntry::Anchored(..)
            | TapeEntry::Object(_)
            | TapeEntry::ObjectSlot(_),
        )
        | None => false,
    }
}

impl<'a> ClauseState<'a> {
    /// An unbounded origin always over one present-position atom needs only
    /// the snapshot at its first false operand for a decisive record.
    pub(super) fn snapshot_origin_atom(&self) -> Option<FormulaNodeId> {
        let clause = self.node.clause();
        if !matches!(clause.activation(), Activation::Origin) {
            return None;
        }
        let formula = clause.formula();
        let FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            operand,
            interval: None,
        } = formula.nodes().get(formula.root().index())?
        else {
            return None;
        };
        matches!(
            formula.nodes().get(operand.index()),
            Some(FormulaNode::Holds)
        )
        .then_some(*operand)
    }

    /// The compiled run the state's own reads go through.
    pub(super) fn compiled<'b>(
        &'b self,
        provision: &'b DocumentProvision,
        bounds: &'b filament_exact::Bounds,
    ) -> CompiledRun<'b> {
        CompiledRun {
            ordinary_temporal: false,
            bounds,
            consequent_limits: None,
            packages: self.open.packages,
            model_limits: self.open.limits.model,
            provisions: Provisions {
                snapshots: provision,
                invocations: provision,
            },
            observation_limits: self.open.limits.observation,
            package: self.package,
            package_name: fsl_package::emitted_package_name(self.package).unwrap_or_default(),
            sources: self.open.sources,
            progress_capacity: self.open.limits.covered_positions,
            emit: fsl_replay_spine::spine::PackageEmissionLimits::default().emit(),
        }
    }

    /// FR-106: admit snapshot `bytes` directly. A
    /// stop of the call is its refusal, never a failed admission.
    pub(super) fn admit_snapshot(
        &self,
        bytes: &[u8],
        ctx: &EvalContext<'_>,
    ) -> Result<Result<ObjectEnvironment, AdmissionFailure>, ClauseRefusal> {
        let graph = self.package.checker_record();
        match fsl_semantics::model::observation::admit_trace_snapshot_bytes(
            graph.model_inputs(),
            graph.scope().types(),
            self.open.packages,
            self.open.limits.model,
            bytes,
            self.open.limits.observation,
            &self.named_populations,
            ctx.bounds(),
            ctx.builder(),
        ) {
            Ok((environment, _)) => Ok(Ok(environment)),
            Err(AdmissionFailure::Stopped(stop)) => Err(super::refusal::stopped(ctx, stop)),
            Err(AdmissionFailure::Recorded(record)) => Err(ClauseRefusal::Stopped(record)),
            Err(failure) => Ok(Err(failure)),
        }
    }

    /// Admit and allocate a snapshot tape entry before the caller appends its
    /// seen row or pending-order index.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn prepare_snapshot(
        &self,
        bytes: &[u8],
        ctx: &EvalContext<'_>,
        position: &super::AdmittedPosition<'_>,
        origin_override: bool,
        pending_scan_from: Option<usize>,
    ) -> Result<PreparedSnapshot, ClauseRefusal> {
        let retained = fallible_copy_bytes(bytes)?;
        match self.admit_snapshot(bytes, ctx)? {
            Ok(environment) => {
                let mut failure = None;
                let mut resolved_over = None;
                let mut pending_failures = Vec::new();
                let provision = DocumentProvision::new();
                let compiled = self.compiled(&provision, ctx.bounds());
                if (self.objects.over.is_none() && self.seen.is_empty()) || origin_override {
                    let resolved = match self.open.over.as_ref() {
                        Some(over) => resolve_over(
                            &compiled,
                            &self.node.clause().over().1,
                            over,
                            Some(&environment),
                            ctx,
                        ),
                        None => Err(OverMiss::Missing),
                    };
                    let resolved = carried_over(ctx, resolved)?;
                    resolved_over = Some(resolved);
                } else if let Some(Ok(over)) = self.objects.over.as_ref() {
                    failure = carried_failure(
                        ctx,
                        complete_population_over_failure(
                            &compiled,
                            &self.node.clause().over().1,
                            self.open
                                .over
                                .as_ref()
                                .ok_or_else(|| refusal::fault("snapshot-over-has-checked-name"))?,
                            &environment,
                            ctx,
                        ),
                    )?;
                    let _ = over;
                }
                // Resolve every affected retained environment while this
                // slot is still in the monitor's preparation pass. A later
                // read must not construct a refusal after an earlier clause
                // in the same monitor transaction has already advanced.
                if let (Some(over), Some(over_name), Some(scan_from)) = (
                    resolved_over
                        .as_ref()
                        .or(self.objects.over.as_ref())
                        .and_then(|resolved| resolved.as_ref().ok()),
                    self.open.over.as_ref(),
                    pending_scan_from,
                ) {
                    let from = self
                        .evaluated
                        .map_or(0, |(evaluated, _)| evaluated)
                        .min(self.seen.len());
                    let pending_count = self.seen.len().saturating_sub(scan_from);
                    pending_failures
                        .try_reserve_exact(pending_count)
                        .map_err(|_| {
                            super::allocation_refusal(
                                pending_count
                                    .saturating_mul(std::mem::size_of::<(u64, AdmissionFailure)>()),
                            )
                        })?;
                    let scan_rank = scan_from.saturating_sub(from);
                    if self.pending_order.len() == self.seen.len().saturating_sub(from) {
                        for offset in self.pending_order.iter().skip(scan_rank).copied() {
                            self.preflight_complete_population(
                                offset,
                                &compiled,
                                over_name,
                                ctx,
                                &mut pending_failures,
                            )?;
                        }
                    } else {
                        for (offset, seen) in self.seen.iter().enumerate().skip(from) {
                            if !super::position_precedes_seen(position, seen) {
                                continue;
                            }
                            self.preflight_complete_population(
                                offset,
                                &compiled,
                                over_name,
                                ctx,
                                &mut pending_failures,
                            )?;
                        }
                    }
                    let _ = over;
                }
                Ok(PreparedSnapshot {
                    retained,
                    environment: Some(environment),
                    failure,
                    over: resolved_over,
                    pending_failures,
                })
            }
            Err(failure) => Ok(PreparedSnapshot {
                retained,
                environment: None,
                failure: Some(failure),
                over: None,
                pending_failures: Vec::new(),
            }),
        }
    }

    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    fn preflight_complete_population(
        &self,
        offset: usize,
        compiled: &super::super::CompiledRun<'_>,
        over_name: &OverObject,
        ctx: &EvalContext<'_>,
        pending_failures: &mut Vec<(u64, AdmissionFailure)>,
    ) -> Result<(), ClauseRefusal> {
        let Some(seen) = self.seen.get(offset) else {
            return Err(refusal::fault("preflight-offset-is-a-seen-position"));
        };
        let position = self
            .identity_base
            .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
        let environment = match self.tape.entry(position) {
            Some(TapeEntry::Object(environment)) => Some(&**environment),
            Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
            _ => None,
        };
        let Some(environment) = environment else {
            return Ok(());
        };
        if let Some(failure) = carried_failure(
            ctx,
            complete_population_over_failure(
                compiled,
                &self.node.clause().over().1,
                over_name,
                environment,
                ctx,
            ),
        )? {
            pending_failures.push((seen.slot, failure));
        }
        Ok(())
    }

    #[implements("FR-643-AC-29")]
    fn environment_slots_in_tape_range(
        &self,
        start: usize,
        end: usize,
    ) -> Result<Vec<u64>, ClauseRefusal> {
        let length = end.saturating_sub(start).min(self.tape.len());
        let mut slots = Vec::new();
        slots.try_reserve_exact(length).map_err(|_| {
            super::allocation_refusal(length.saturating_mul(std::mem::size_of::<u64>()))
        })?;
        for position in start..end.min(self.tape.len()) {
            if let Some(TapeEntry::ObjectSlot(slot)) =
                self.tape.entry(u64::try_from(position).unwrap_or(u64::MAX))
            {
                slots.push(*slot);
            }
        }
        slots.sort_unstable();
        slots.dedup();
        Ok(slots)
    }

    #[implements("FR-643-AC-29")]
    fn remove_environment_slots(
        &mut self,
        journal: &mut fsl_replay_base::transactions::VecJournal<(u64, ObjectEnvironment)>,
        slots: &[u64],
    ) -> Result<(), ClauseRefusal> {
        self.objects
            .environments
            .retain_journaled(journal, |slot, _| slots.binary_search(slot).is_err())
    }

    /// FR-820: admit the snapshot at `index` once and put it on the tape as
    /// its environment; [`Self::read_pending`] reads it into its letter.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn push_snapshot(
        &mut self,
        index: u64,
        prepared: PreparedSnapshot,
        bytes_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        failed_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, AdmissionFailure)>,
        environment_journal: &mut fsl_replay_base::transactions::VecJournal<(
            u64,
            ObjectEnvironment,
        )>,
    ) -> Result<(), ClauseRefusal> {
        let PreparedSnapshot {
            retained,
            environment,
            failure,
            over,
            pending_failures,
        } = prepared;
        let timestamped = self.open.kind == ClauseTraceKind::Timestamped;
        if !timestamped && !self.objects.failed.is_empty() {
            return Ok(());
        }
        if let Some(over) = over {
            self.objects.over = Some(over);
        }
        let slot = self.position_slot(index);
        self.objects
            .bytes
            .insert_journaled(bytes_journal, slot, retained)?;
        if let Some(failure) = failure {
            self.objects
                .failed
                .insert_journaled(failed_journal, slot, failure)?;
        }
        for (slot, failure) in pending_failures {
            self.objects
                .failed
                .insert_journaled(failed_journal, slot, failure)?;
        }
        let entry = if let Some(environment) = environment {
            self.objects
                .environments
                .insert_journaled(environment_journal, slot, environment)?;
            TapeEntry::ObjectSlot(slot)
        } else {
            TapeEntry::Read(fsl_eval::temporal::TapeLetter::default())
        };
        self.tape.push(entry);
        Ok(())
    }

    /// FR-820: read the snapshot positions from `from` on, which the tape
    /// holds as environments in trace order, into their letters and the
    /// stream, resolving `over` at position 0, and drop the bytes no decisive
    /// record can read any more.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn read_pending(
        &mut self,
        from: u64,
        ctx: &mut EvalContext<'_>,
        tape_journal: &mut TapeJournal,
        bytes_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        failed_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, AdmissionFailure)>,
        environment_journal: &mut fsl_replay_base::transactions::VecJournal<(
            u64,
            ObjectEnvironment,
        )>,
        preserve_read_cache: bool,
    ) -> Result<(), ClauseRefusal> {
        let admission_failure_at = self.first_failed_position();
        let len = u64::try_from(self.tape.len()).unwrap_or(u64::MAX);
        let end = admission_failure_at.map_or(len, |position| position.min(len));
        let index = provisional_read_start(
            from,
            self.objects.provisional_read_watermark,
            preserve_read_cache && self.stream.is_none(),
        );
        let first = usize::try_from(index).unwrap_or(self.tape.len());
        if preserve_read_cache {
            self.objects.failed.reserve_one()?;
            failed_journal
                .reserve_edits(1)
                .map_err(super::journal_refusal)?;
        } else {
            let possible_replacements = self.tape.len().saturating_sub(first).saturating_add(2);
            tape_journal
                .reserve_edits(possible_replacements)
                .map_err(super::tape_journal_refusal)?;
            bytes_journal
                .reserve_edits(2)
                .map_err(super::journal_refusal)?;
            failed_journal
                .reserve_edits(2)
                .map_err(super::journal_refusal)?;
        }
        if index == 0 && index < end && self.objects.over.is_none() {
            let origin = self.provisional_source_position(0);
            let environment = match self.tape.entry(origin) {
                Some(TapeEntry::Object(environment)) => Some(&**environment),
                Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
                _ => None,
            };
            let provision = DocumentProvision::new();
            let resolved = match self.open.over.as_ref() {
                Some(over) => carried_over(
                    ctx,
                    resolve_over(
                        &self.compiled(&provision, ctx.bounds()),
                        &self.node.clause().over().1,
                        over,
                        environment,
                        ctx,
                    ),
                )?,
                None => Err(OverMiss::Missing),
            };
            self.objects.over = Some(resolved);
        }
        if index < end {
            let Some(position) = usize::try_from(index).ok() else {
                return Ok(());
            };
            let Some(Ok(over)) = self.objects.over.as_ref() else {
                if preserve_read_cache {
                    return Ok(());
                }
                // `over` did not resolve: nothing is read. Keep position 0
                // and any later FR-106 failure so its refusal remains first.
                let origin_slot = self.position_slot(0);
                let failure_slot = admission_failure_at.map(|at| self.position_slot(at));
                self.objects
                    .bytes
                    .retain_journaled(bytes_journal, |slot, _| {
                        *slot == origin_slot || Some(*slot) == failure_slot
                    })?;
                let environment_slots = self.environment_slots_in_tape_range(
                    position,
                    usize::try_from(len).unwrap_or(usize::MAX),
                )?;
                self.remove_environment_slots(environment_journal, &environment_slots)?;
                for at in position..usize::try_from(len).unwrap_or(usize::MAX) {
                    tape_journal
                        .replace(
                            &mut self.tape,
                            at,
                            TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                        )
                        .map_err(super::tape_journal_refusal)?;
                }
                if let Some(first) = admission_failure_at {
                    self.retain_failed_position(
                        first,
                        tape_journal,
                        bytes_journal,
                        failed_journal,
                        environment_journal,
                        preserve_read_cache,
                    )?;
                }
                return Ok(());
            };
            // Build every object letter before changing the stream, tape or
            // snapshot rows. A later allocation stop cannot strand a partial
            // read transaction.
            let requested = usize::try_from(end.saturating_sub(index))
                .unwrap_or(usize::MAX)
                .saturating_mul(std::mem::size_of::<(usize, u64, Option<TapeLetter>)>());
            let mut entries = Vec::new();
            let mut cache_additions = Vec::new();
            entries
                .try_reserve_exact(usize::try_from(end.saturating_sub(index)).unwrap_or(usize::MAX))
                .map_err(|_| super::allocation_refusal(requested))?;
            cache_additions
                .try_reserve_exact(usize::try_from(end.saturating_sub(index)).unwrap_or(usize::MAX))
                .map_err(|_| super::allocation_refusal(requested))?;
            let mut new_failure = None;
            for candidate in index..end {
                let Some(candidate_position) = usize::try_from(candidate).ok() else {
                    return Ok(());
                };
                let source_position = self.provisional_source_position(candidate);
                let slot = self.position_slot(source_position);
                if let Some(cached) = self.objects.provisional_reads.get(&slot) {
                    if !preserve_read_cache || self.stream.is_some() {
                        let letter = cached
                            .letter
                            .as_ref()
                            .map(fallible_clone_letter)
                            .transpose()?;
                        entries.push((candidate_position, source_position, letter));
                    }
                    continue;
                }
                let (environment, preflighted) = match self.tape.entry(source_position) {
                    Some(TapeEntry::Object(environment)) => (Some(&**environment), false),
                    Some(TapeEntry::ObjectSlot(slot)) => {
                        (self.objects.environments.get(slot), true)
                    }
                    _ => (None, false),
                };
                let Some(environment) = environment else {
                    continue;
                };
                if candidate > 0 && !preflighted {
                    if let Some(over_name) = self.open.over.as_ref() {
                        let provision = DocumentProvision::new();
                        let failure = carried_failure(
                            ctx,
                            complete_population_over_failure(
                                &self.compiled(&provision, ctx.bounds()),
                                &self.node.clause().over().1,
                                over_name,
                                environment,
                                ctx,
                            ),
                        )?;
                        if let Some(failure) = failure {
                            new_failure = Some((candidate, failure));
                            break;
                        }
                    }
                }
                let entry = if candidate == 0 && self.timed_origin_captures() {
                    None
                } else {
                    read_object_letter_view(self.package, self.node, environment, over, ctx)
                        .map_err(refusal::letter)?
                };
                let cached_letter = entry.as_ref().map(fallible_clone_letter).transpose()?;
                cache_additions.push((
                    slot,
                    ProvisionalSnapshotRead {
                        letter: cached_letter,
                    },
                ));
                if !preserve_read_cache || self.stream.is_some() {
                    entries.push((candidate_position, source_position, entry));
                }
            }
            let mut replaced_environment_slots = Vec::new();
            replaced_environment_slots
                .try_reserve_exact(entries.len())
                .map_err(|_| {
                    super::allocation_refusal(
                        entries.len().saturating_mul(std::mem::size_of::<u64>()),
                    )
                })?;
            for (_, source_position, entry) in &entries {
                if entry.is_some() {
                    if let Some(TapeEntry::ObjectSlot(slot)) = self.tape.entry(*source_position) {
                        replaced_environment_slots.push(*slot);
                    }
                }
            }
            replaced_environment_slots.sort_unstable();
            replaced_environment_slots.dedup();
            for (slot, cached) in cache_additions {
                self.objects
                    .provisional_reads
                    .insert_fallible(slot, cached)?;
            }
            for (at, source_position, entry) in entries {
                let environment = match self.tape.entry(source_position) {
                    Some(TapeEntry::Object(environment)) => Some(&**environment),
                    Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
                    _ => None,
                };
                let Some(environment) = environment else {
                    continue;
                };
                if let Some(stream) = self.stream.as_mut() {
                    // A stop of the call is its refusal: the state is unchanged.
                    let read =
                        push_object(self.package, self.node, stream, (environment, over), ctx)
                            .map_err(refusal::stream)?;
                    if stream.tracks_breaches() {
                        self.fresh_undefined.clone_from(&read.undefined);
                    }
                    if !read.is_empty() && self.objects.stop.is_none() {
                        self.objects.stop = Some(u64::try_from(at).unwrap_or(u64::MAX));
                    }
                }
                if !preserve_read_cache {
                    if let Some(letter) = entry {
                        tape_journal
                            .replace(&mut self.tape, at, TapeEntry::Read(letter))
                            .map_err(super::tape_journal_refusal)?;
                    }
                }
            }
            if !preserve_read_cache && !replaced_environment_slots.is_empty() {
                self.remove_environment_slots(environment_journal, &replaced_environment_slots)?;
            }
            if let Some((failed_at, failure)) = new_failure {
                let slot = self.position_slot(self.provisional_source_position(failed_at));
                self.objects
                    .failed
                    .insert_journaled(failed_journal, slot, failure)?;
                self.objects.provisional_read_watermark = Some(failed_at);
                if !preserve_read_cache {
                    let at = usize::try_from(failed_at)
                        .map_err(|_| super::refusal::fault("failed-position-fits-usize"))?;
                    tape_journal
                        .replace(
                            &mut self.tape,
                            at,
                            TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                        )
                        .map_err(super::tape_journal_refusal)?;
                    self.objects
                        .environments
                        .remove_journaled(environment_journal, &slot)?;
                    self.retain_failed_position(
                        failed_at,
                        tape_journal,
                        bytes_journal,
                        failed_journal,
                        environment_journal,
                        preserve_read_cache,
                    )?;
                }
                return Ok(());
            }
            self.objects.provisional_read_watermark = Some(end);
        }
        if let Some(first) = admission_failure_at {
            if preserve_read_cache {
                self.objects.provisional_read_watermark = Some(first);
                return Ok(());
            }
            self.retain_failed_position(
                first,
                tape_journal,
                bytes_journal,
                failed_journal,
                environment_journal,
                preserve_read_cache,
            )?;
            self.objects.provisional_read_watermark = Some(first);
            return Ok(());
        }
        if !preserve_read_cache {
            self.drop_unread_bytes(bytes_journal)?;
        }
        Ok(())
    }

    /// FR-820: retain only the first refusal's bytes and replace later
    /// unread environments with empty letters so the checkpoint can restore.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    fn retain_failed_position(
        &mut self,
        first: u64,
        tape_journal: &mut TapeJournal,
        bytes_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
        failed_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, AdmissionFailure)>,
        environment_journal: &mut fsl_replay_base::transactions::VecJournal<(
            u64,
            ObjectEnvironment,
        )>,
        preserve_read_cache: bool,
    ) -> Result<(), ClauseRefusal> {
        let first_slot = self.position_slot(first);
        let origin_slot = self.position_slot(0);
        if !preserve_read_cache {
            self.objects
                .failed
                .retain_journaled(failed_journal, |slot, _| *slot == first_slot)?;
            self.objects
                .bytes
                .retain_journaled(bytes_journal, |slot, _| {
                    *slot == first_slot || *slot == origin_slot
                })?;
        }
        let Some(start) = usize::try_from(first.saturating_add(1)).ok() else {
            return Ok(());
        };
        let environment_slots = self.environment_slots_in_tape_range(start, self.tape.len())?;
        self.remove_environment_slots(environment_journal, &environment_slots)?;
        for position in start..self.tape.len() {
            if matches!(
                self.tape.entry(u64::try_from(position).unwrap_or(u64::MAX)),
                Some(TapeEntry::Object(_) | TapeEntry::ObjectSlot(_))
            ) {
                tape_journal
                    .replace(
                        &mut self.tape,
                        position,
                        TapeEntry::Read(fsl_eval::temporal::TapeLetter::default()),
                    )
                    .map_err(super::tape_journal_refusal)?;
            }
        }
        Ok(())
    }

    /// The first position a decisive descent can still read: the stream's
    /// floor, position 0 without a stream, and none for a `Timestamped`
    /// trace, which carries no decisive record (FR-330).
    fn descent_floor(&self) -> Option<u64> {
        if self.open.kind == ClauseTraceKind::Timestamped {
            return None;
        }
        Some(self.stream.as_ref().map_or(0, ClauseStream::descent_floor))
    }

    /// Keep the bytes of position 0, of positions held as environments, and
    /// of positions from the descent floor on whose letter reads a `holds`
    /// atom false.
    /// Once the decisive atom of the activation violated for good is found and
    /// no earlier activation is open, only its position is read again.
    #[implements("FR-350-AC-35", "FR-643-AC-29")]
    pub(super) fn drop_unread_bytes(
        &mut self,
        bytes_journal: &mut fsl_replay_base::transactions::VecJournal<(u64, Option<Vec<u8>>)>,
    ) -> Result<(), ClauseRefusal> {
        let floor = self.descent_floor();
        let found = match (self.stream.as_ref(), *self.snapshot_cache.borrow()) {
            (Some(stream), Some((at, atom)))
                if stream.violated() == Some(at) && !stream.has_open() =>
            {
                Some(atom.map(|atom| atom.position.index()))
            }
            _ => None,
        };
        let total = self
            .streamed_identities
            .len()
            .saturating_add(self.seen.len());
        let policy = (floor, found);
        let (ranges, range_count) = snapshot_prune_ranges(
            self.snapshot_prune_policy,
            policy,
            self.identity_base,
            self.snapshot_prune_cursor,
            total,
        );
        let mut remove_slots = Vec::new();
        let candidates = ranges
            .iter()
            .take(range_count)
            .map(|(start, end)| end.saturating_sub(*start))
            .sum();
        remove_slots.try_reserve_exact(candidates).map_err(|_| {
            super::allocation_refusal(candidates.saturating_mul(std::mem::size_of::<u64>()))
        })?;
        let streamed = self.streamed_identities.len();
        for (start, end) in ranges.iter().take(range_count).copied() {
            for offset in start..end {
                let Some(seen) = self
                    .streamed_identities
                    .get(offset)
                    .or_else(|| self.seen.get(offset.saturating_sub(streamed)))
                else {
                    continue;
                };
                let position = self
                    .identity_base
                    .saturating_add(u64::try_from(offset).unwrap_or(u64::MAX));
                let entry = self.tape.entry(position);
                let readable = match found {
                    Some(decisive) => decisive == Some(position),
                    None => floor.is_some_and(|floor| position >= floor && reads_false(entry)),
                };
                if position != 0
                    && !matches!(entry, Some(TapeEntry::Object(_) | TapeEntry::ObjectSlot(_)))
                    && !readable
                {
                    remove_slots.push(seen.slot);
                }
            }
        }
        remove_slots.sort_unstable();
        if !remove_slots.is_empty() {
            self.objects
                .bytes
                .remove_slots_journaled(bytes_journal, &remove_slots)?;
        }
        self.snapshot_prune_cursor = total;
        self.snapshot_prune_policy = Some(policy);
        Ok(())
    }

    /// FR-330's decisive descent from the violated activation `at` over a
    /// trace of `len` positions, the first silent at `silent_from`. The atom
    /// of an activation violated for good is kept, so it is found once.
    fn descend(
        &self,
        at: u64,
        len: u64,
        silent_from: Option<u64>,
        tape: &dyn TapeReadView,
        ctx: &mut EvalContext<'_>,
    ) -> Option<ObservedRun> {
        let Some(Ok(over)) = self.objects.over.as_ref() else {
            return None;
        };
        let for_good = self.stream.as_ref().and_then(ClauseStream::violated) == Some(at);
        if let Some((found_at, atom)) = self.snapshot_cache.borrow().as_ref() {
            if *found_at == at && for_good {
                return Some(ObservedRun {
                    inactive: false,
                    result: Ok(fsl_eval::temporal::TemporalOutcome::Violated {
                        at: fsl_eval::temporal::TemporalPosition::new(at),
                    }),
                    stopped: None,
                    undefined: None,
                    decisive: Some(Ok(*atom)),
                    captures: Vec::new(),
                });
            }
        }
        let from = self
            .descent_floor()
            .unwrap_or(0)
            .min(at)
            .max(self.identity_base);
        if at < from {
            return None;
        }
        let run = descend_positions(
            self.package,
            self.node,
            DescentSlice { tape, over, from },
            (len, at, silent_from),
            ctx,
        )?;
        if let (true, Some(Ok(atom))) = (for_good, run.decisive.as_ref()) {
            self.snapshot_cache.replace(Some((at, *atom)));
        }
        Some(run)
    }

    /// The decisive record of `atom`, read over the snapshot at its position.
    fn record(
        &self,
        run: &CompiledRun<'_>,
        atom: DecisiveAtom,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<fsl_replay_base::result::TemporalDecisive>, Box<ClauseDisposition>> {
        let failure = |invariant: &'static str| {
            Box::new(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new("temporal", invariant),
            ))
        };
        let position = atom.position.index();
        let seen = self.position_count();
        // A silent sample and an aggregate atom have no `holds` observation.
        if position >= seen
            || !matches!(
                self.node.clause().formula().nodes().get(atom.atom.index()),
                Some(FormulaNode::Holds)
            )
        {
            return Ok(None);
        }
        let Some(Ok(over)) = self.objects.over.as_ref() else {
            return Err(failure("decisive-snapshot-resolves-over"));
        };
        let source_position = self.provisional_source_position(position);
        let source_slot = self.position_slot(source_position);
        let document = source_position
            .checked_sub(self.identity_base)
            .and_then(|index| usize::try_from(index).ok())
            .and_then(|at| self.seen.get(at))
            .map(|seen| seen.reference.clone())
            .ok_or_else(|| failure("decisive-position-has-a-document"))?;
        let admitted;
        let objects = match self.tape.entry(source_position) {
            Some(TapeEntry::Object(environment)) => &**environment,
            Some(TapeEntry::ObjectSlot(slot)) => self
                .objects
                .environments
                .get(slot)
                .ok_or_else(|| failure("decisive-position-has-an-environment"))?,
            _ => {
                let bytes = self
                    .objects
                    .bytes
                    .get(&source_slot)
                    .ok_or_else(|| failure("decisive-position-has-an-environment"))?;
                // A stop while admitting it again is the run's outcome.
                admitted = match self.admit_snapshot(bytes, ctx) {
                    Ok(Ok(admitted)) => admitted,
                    Ok(Err(_)) => return Err(failure("decisive-snapshot-admits-again")),
                    Err(ClauseRefusal::Stopped(record)) => {
                        return Err(Box::new(ClauseDisposition::Temporal(
                            TemporalVerdict::Incomplete(Box::new(record)),
                        )))
                    }
                    Err(_) => {
                        return Err(failure("decisive-snapshot-admission-stops-with-a-record"))
                    }
                };
                &admitted
            }
        };
        decisive_over(
            run,
            self.node,
            atom,
            over,
            &[],
            objects,
            filament_semantic_value::value_path::ObservationIdentity {
                authority: document.authority,
                identity: document.identity,
            },
            ctx,
        )
    }

    /// The tape input of a snapshot state's run, handed to `body`.
    #[implements("FR-350-AC-35")]
    pub(super) fn with_snapshot_tape<T>(&self, body: impl FnOnce(SnapshotTape<'_>) -> T) -> T {
        let view = self.snapshot_read_view();
        let missing = OverMiss::Missing;
        let descend = |at: u64, len: u64, silent: Option<u64>, ctx: &mut EvalContext<'_>| {
            self.descend(at, len, silent, &view, ctx)
        };
        let record = |run: &CompiledRun<'_>, atom: DecisiveAtom, ctx: &mut EvalContext<'_>| {
            self.record(run, atom, ctx)
        };
        let failure_at = self.first_failed_position();
        let failure = failure_at.and_then(|at| {
            let source = self.provisional_source_position(at);
            self.objects.failed.get(&self.position_slot(source))
        });
        body(SnapshotTape {
            tape: &view,
            failure,
            failure_at,
            over: match self.objects.over.as_ref() {
                Some(Ok(over)) => Ok(over),
                Some(Err(miss)) => Err(miss),
                None => Err(&missing),
            },
            descend: &descend,
            record: &record,
        })
    }

    /// FR-330's report of a `Finite` snapshot trace from the stream's
    /// outcome: the first failed admission, then a `over` that did not
    /// resolve, then the stream's verdict with its counterexample and, for a
    /// violation, its decisive record.
    #[implements("FR-350-AC-35")]
    pub(super) fn snapshot_finite_report(&mut self, ctx: &mut EvalContext<'_>) -> ClauseRunReport {
        let finish = |disposition: ClauseDisposition| ClauseRunReport {
            binding: None,
            basis: match &disposition {
                ClauseDisposition::Temporal(verdict) => verdict.basis(),
                _ => SettlementBasis::Unavailable,
            },
            consequent_source_events: if disposition.truth().is_some() {
                ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
            } else {
                ConsequentSourceEvents::Unavailable
            },
            disposition,
            usage: ClauseRunUsage::default(),
            ..super::pending_report()
        };
        if let Some(at) = self.first_failed_position() {
            let Some(failure) = self.objects.failed.get(&self.position_slot(at)) else {
                return finish(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "clause-state",
                        "snapshot-failure-has-a-stable-slot",
                    ),
                ));
            };
            let mut report = finish(ClauseDisposition::Admit(failure.clone()));
            report.refused_at = Some(at);
            return report;
        }
        let over = match (self.objects.over.as_ref(), self.open.over.as_ref()) {
            (Some(Ok(over)), _) => over,
            (Some(Err(miss)), Some(object)) => return finish(miss.disposition(object)),
            (None, _) | (Some(Err(_)), None) => {
                return finish(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "clause-state",
                        "snapshot-state-resolves-over",
                    ),
                ));
            }
        };
        // The slot owns the deciding report; reading the next snapshot can
        // still refuse admission or emit new breach statuses.
        if self.stream_following {
            return finish(ClauseDisposition::Temporal(TemporalVerdict::Pending));
        }
        let result = match &mut self.stream {
            Some(stream) => stream.outcome(ctx),
            None => Err(fsl_eval::temporal::TemporalRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "clause-state",
                    "snapshot-state-has-its-stream",
                ),
            )),
        };
        let read = if let Some(at) = self.objects.stop {
            let environment = match self.tape.entry(at) {
                Some(TapeEntry::Object(environment)) => Some(&**environment),
                Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
                _ => None,
            };
            environment.map_or_else(fsl_eval::temporal::SampleStop::default, |environment| {
                read_object_stop(self.package, self.node, (environment, over), at, ctx)
            })
        } else {
            fsl_eval::temporal::SampleStop::default()
        };
        let inactive = self.stream.as_ref().is_some_and(ClauseStream::inactive)
            && matches!(
                result,
                Ok(fsl_eval::temporal::TemporalOutcomeView::Owned(
                    fsl_eval::temporal::TemporalOutcome::Holds
                ))
            );
        let monitor =
            self.monitor_prefix(read.undefined.as_ref().map(|value| value.position.index()));
        let observed = ObservedRun {
            inactive,
            result,
            stopped: read.stopped,
            undefined: read.undefined,
            decisive: None,
            captures: Vec::new(),
        };
        let mut report = streamed_sample_report(
            self.package,
            self.open.sources,
            self.node,
            observed,
            ClauseRunUsage::default(),
            ctx,
            monitor,
            || {
                TraceInput::Finite(
                    self.retained_evidence(0)
                        .map(|p| p.reference.clone())
                        .collect(),
                )
            },
        );
        if let ClauseDisposition::Temporal(TemporalVerdict::Violated { at }) = report.disposition {
            let search = if let Some(atom) = self
                .snapshot_origin_atom()
                .filter(|_| self.identity_base > 0)
            {
                (self.identity_base..self.position_count())
                    .find(|position| match self.tape.entry(*position) {
                        Some(TapeEntry::Read(letter)) => {
                            letter.atom(atom.index()) == Some(TapeReading::False)
                        }
                        _ => false,
                    })
                    .map(|position| {
                        Ok(Some(DecisiveAtom {
                            atom,
                            position: fsl_eval::temporal::TemporalPosition::new(position),
                        }))
                    })
            } else {
                self.with_snapshot_read_view(|view| {
                    self.descend(at, self.position_count(), None, view, ctx)
                        .and_then(|run| run.decisive)
                })
            };
            let provision = DocumentProvision::new();
            let run = self.compiled(&provision, ctx.bounds());
            let (disposition, counterexample, decisive) = with_decisive_by(
                search,
                report.disposition,
                report.counterexample.take(),
                |atom, ctx| self.record(&run, atom, ctx),
                ctx,
            );
            let mut decided = finish(disposition);
            decided.counterexample = counterexample;
            decided.decisive = decisive;
            decided.refused_at = report.refused_at;
            report = decided;
        }
        report
    }
}

impl ClauseState<'_> {
    /// Validate retained snapshot letters against complete-population claims
    /// before a timed checkpoint can return without running `restore_snapshot`.
    #[implements("FR-643-AC-29")]
    pub(super) fn validate_retained_snapshot_reads(
        &mut self,
        from: usize,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, ClauseRefusal> {
        let (Some(Ok(_)), Some(over_name)) = (self.objects.over.as_ref(), self.open.over.as_ref())
        else {
            return Ok(false);
        };
        let mut found_failure = false;
        for source in 0..from.min(self.seen.len()) {
            let Some(seen) = self.seen.get(source) else {
                return Err(ClauseRefusal::StateMismatch);
            };
            if self.objects.failed.contains_key(&seen.slot) {
                continue;
            }
            let position = self
                .identity_base
                .saturating_add(u64::try_from(source).unwrap_or(u64::MAX));
            if !matches!(self.tape.entry(position), Some(TapeEntry::Read(_))) {
                continue;
            }
            let Some(bytes) = self.objects.bytes.get(&seen.slot) else {
                continue;
            };
            let Ok(environment) = self.admit_snapshot(bytes, ctx)? else {
                continue;
            };
            let provision = DocumentProvision::new();
            if let Some(failure) = carried_failure(
                ctx,
                complete_population_over_failure(
                    &self.compiled(&provision, ctx.bounds()),
                    &self.node.clause().over().1,
                    over_name,
                    &environment,
                    ctx,
                ),
            )? {
                self.objects.failed.insert_fallible(seen.slot, failure)?;
                found_failure = true;
            }
        }
        Ok(found_failure)
    }

    #[implements("FR-643-AC-29")]
    pub(super) fn with_snapshot_read_view<T>(
        &self,
        body: impl FnOnce(&dyn TapeReadView) -> T,
    ) -> T {
        let view = self.snapshot_read_view();
        body(&view)
    }

    #[implements("FR-643-AC-29")]
    fn snapshot_read_view(&self) -> SnapshotReadView<'_> {
        SnapshotReadView {
            tape: &self.tape,
            seen: &self.seen,
            identity_base: self.identity_base,
            reads: &self.objects.provisional_reads,
            environments: &self.objects.environments,
            pending_from: self.evaluated.map_or(0, |(seen, _)| seen),
            pending_order: &self.pending_order,
            ordered: self.snapshot_order_view,
        }
    }

    fn provisional_source_position(&self, logical: u64) -> u64 {
        let Some(offset) = logical
            .checked_sub(self.identity_base)
            .and_then(|offset| usize::try_from(offset).ok())
        else {
            return logical;
        };
        let from = self.evaluated.map_or(0, |(seen, _)| seen);
        if self.snapshot_order_view && offset >= from {
            return self
                .pending_order
                .get(offset - from)
                .copied()
                .and_then(|source| self.identity_base.checked_add(u64::try_from(source).ok()?))
                .unwrap_or(logical);
        }
        logical
    }

    /// Read back position `index` of a snapshot state's bytes: its letter, or
    /// its environment admitted again from the snapshot the bytes hold.
    #[implements("FR-350-AC-35")]
    pub(super) fn restore_snapshot_position(
        &mut self,
        index: u64,
        document: Option<String>,
        letter: &serde_json::Value,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        let mut admitted = match document {
            Some(text) => {
                let bytes = text.into_bytes();
                let admitted = self.admit_snapshot(&bytes, ctx)?;
                let slot = self.position_slot(index);
                self.objects.bytes.insert_fallible(slot, bytes)?;
                Some(admitted)
            }
            None => None,
        };
        let failure =
            if let Some(environment) = admitted.as_ref().and_then(|result| result.as_ref().ok()) {
                if index == 0 && self.open.kind != ClauseTraceKind::Timestamped {
                    if let Some(over) = self.open.over.as_ref() {
                        let provision = DocumentProvision::new();
                        self.objects.over = Some(carried_over(
                            ctx,
                            resolve_over(
                                &self.compiled(&provision, ctx.bounds()),
                                &self.node.clause().over().1,
                                over,
                                Some(environment),
                                ctx,
                            ),
                        )?);
                    }
                    None
                } else {
                    None
                }
            } else {
                None
            };
        if let Some(failure) = failure {
            admitted = Some(Err(failure));
        }
        let entry = match (letter, admitted) {
            (serde_json::Value::Null, Some(Ok(environment))) => {
                let slot = self.position_slot(index);
                self.objects
                    .environments
                    .insert_fallible(slot, environment)?;
                TapeEntry::ObjectSlot(slot)
            }
            (serde_json::Value::Null, _) => return Err(mismatch()),
            (letter, admitted) => {
                if let Some(Err(failure)) = admitted {
                    let slot = self.position_slot(index);
                    self.objects.failed.insert_fallible(slot, failure)?;
                }
                TapeEntry::Read(super::letter_of(letter).ok_or_else(mismatch)?)
            }
        };
        let mut tape_journal = TapeJournal::new(&self.tape);
        tape_journal
            .reserve_append(&mut self.tape, 1)
            .map_err(super::tape_journal_refusal)?;
        self.tape.push(entry);
        Ok(())
    }

    /// Read back what a snapshot state's bytes carry besides its positions:
    /// `over`, resolved again at position 0, the stream and the position at
    /// which its reading stopped, read again; and a `Finite` trace's report.
    pub(super) fn restore_snapshot(
        &mut self,
        carried: &str,
        stop: Option<u64>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ClauseRefusal> {
        let mismatch = || ClauseRefusal::StateMismatch;
        if self.open.kind == ClauseTraceKind::Timestamped {
            let from = self
                .evaluated
                .map_or(0, |(seen, _)| seen)
                .min(self.seen.len());
            let pending = self.seen.len().saturating_sub(from);
            if self.pending_order.len() != pending {
                if !self.pending_order.is_empty() {
                    return Err(refusal::fault("pending-order-index-matches-tail"));
                }
                self.pending_order.try_reserve_exact(pending).map_err(|_| {
                    super::allocation_refusal(pending.saturating_mul(std::mem::size_of::<usize>()))
                })?;
                self.pending_order.extend(from..self.seen.len());
                self.pending_order.sort_unstable_by(|left, right| {
                    super::canonical_order(&self.seen[*left], &self.seen[*right])
                        .then_with(|| left.cmp(right))
                });
            }
            self.pending_identity = self
                .pending_order
                .iter()
                .enumerate()
                .all(|(offset, source)| *source == from.saturating_add(offset));
            self.pending_requires_full_normalization = !self.pending_identity;
            self.pending_swaps_dirty = !self.pending_identity;
            self.snapshot_order_view = true;
            // A checkpoint with an evicted identity prefix carries the
            // original `over` binding separately. Its first retained row is
            // not the trace origin, so keep that checked binding. With the
            // full history present, resolve again from canonical rank zero.
            if self.identity_base == 0 && self.evaluated.is_none_or(|(seen, _)| seen == 0) {
                self.objects.over = None;
            }
        }
        let origin_is_in_committed_prefix =
            self.identity_base > 0 || self.evaluated.is_some_and(|(seen, _)| seen > 0);
        let over_is_carried_across_prefix = self.open.kind == ClauseTraceKind::Timestamped
            && origin_is_in_committed_prefix
            && self.objects.over.is_some();
        if self.objects.failed.is_empty() && !over_is_carried_across_prefix {
            let readmitted;
            let source_index = if self.snapshot_order_view
                && self.identity_base == 0
                && self.evaluated.is_none_or(|(seen, _)| seen == 0)
            {
                self.pending_order.first().copied().unwrap_or(0)
            } else {
                0
            };
            let origin = self
                .identity_base
                .saturating_add(u64::try_from(source_index).unwrap_or(u64::MAX));
            let first = self.seen.get(source_index);
            let environment = match self.tape.entry(origin) {
                Some(TapeEntry::Object(environment)) => Some(&**environment),
                Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
                _ => match (
                    first,
                    first
                        .map(|seen| self.objects.bytes.get(&seen.slot))
                        .flatten(),
                ) {
                    (Some(first), Some(bytes)) => {
                        readmitted = self.admit_snapshot(bytes, ctx)?.map_err(|_| mismatch())?;
                        Some(&readmitted)
                    }
                    _ => None,
                },
            };
            if let (Some(environment), Some(over)) = (environment, self.open.over.as_ref()) {
                let provision = DocumentProvision::new();
                let resolved = resolve_over(
                    &self.compiled(&provision, ctx.bounds()),
                    &self.node.clause().over().1,
                    over,
                    Some(environment),
                    ctx,
                );
                self.objects.over = Some(carried_over(ctx, resolved)?);
            }
        }
        if let (Some(Ok(_)), Some(over_name)) =
            (self.objects.over.as_ref(), self.open.over.as_ref())
        {
            let from = self
                .evaluated
                .map_or(0, |(seen, _)| seen)
                .min(self.seen.len());
            for source in 0..from {
                let Some(seen) = self.seen.get(source) else {
                    return Err(mismatch());
                };
                if self.objects.failed.contains_key(&seen.slot) {
                    continue;
                }
                let position = self
                    .identity_base
                    .saturating_add(u64::try_from(source).unwrap_or(u64::MAX));
                if !matches!(self.tape.entry(position), Some(TapeEntry::Read(_))) {
                    continue;
                }
                let Some(bytes) = self.objects.bytes.get(&seen.slot) else {
                    continue;
                };
                let Ok(environment) = self.admit_snapshot(bytes, ctx)? else {
                    continue;
                };
                let provision = DocumentProvision::new();
                if let Some(failure) = carried_failure(
                    ctx,
                    complete_population_over_failure(
                        &self.compiled(&provision, ctx.bounds()),
                        &self.node.clause().over().1,
                        over_name,
                        &environment,
                        ctx,
                    ),
                )? {
                    self.objects.failed.insert_fallible(seen.slot, failure)?;
                }
            }
            let pending_len = self.seen.len().saturating_sub(from);
            let has_canonical_index =
                self.snapshot_order_view && self.pending_order.len() == pending_len;
            for rank in 0..pending_len {
                let source = if has_canonical_index {
                    self.pending_order[rank]
                } else {
                    from.saturating_add(rank)
                };
                let Some(seen) = self.seen.get(source) else {
                    return Err(mismatch());
                };
                if self.objects.failed.contains_key(&seen.slot) {
                    continue;
                }
                let position = self
                    .identity_base
                    .saturating_add(u64::try_from(source).unwrap_or(u64::MAX));
                let Some(TapeEntry::ObjectSlot(slot)) = self.tape.entry(position) else {
                    continue;
                };
                let Some(environment) = self.objects.environments.get(slot) else {
                    return Err(mismatch());
                };
                let provision = DocumentProvision::new();
                if let Some(failure) = carried_failure(
                    ctx,
                    complete_population_over_failure(
                        &self.compiled(&provision, ctx.bounds()),
                        &self.node.clause().over().1,
                        over_name,
                        environment,
                        ctx,
                    ),
                )? {
                    self.objects.failed.insert_fallible(seen.slot, failure)?;
                }
            }
        }
        if self.stream.is_some() {
            let mut stream = ClauseStream::from_state(self.node.clause(), carried.as_bytes(), ctx)
                .map_err(refusal::stream)?
                .ok_or_else(mismatch)?;
            if let (Some(at), Some(Ok(over))) = (stop, self.objects.over.as_ref()) {
                let environment = match self.tape.entry(at) {
                    Some(TapeEntry::Object(environment)) => Some(&**environment),
                    Some(TapeEntry::ObjectSlot(slot)) => self.objects.environments.get(slot),
                    _ => None,
                };
                if let Some(environment) = environment {
                    let read =
                        read_object_stop(self.package, self.node, (environment, over), at, ctx);
                    let refused = match &read.stopped {
                        Some(fsl_eval::temporal::HoldsStop::Refused { at, .. }) => Some(*at),
                        _ => None,
                    };
                    stream.restore_stop(
                        read.undefined
                            .map(|first| fsl_eval::temporal::UndefinedEvaluation {
                                at: first.position,
                                cause: first.cause,
                            }),
                        refused,
                    );
                }
            }
            self.stream = Some(stream);
        }
        self.objects.stop = stop;
        Ok(())
    }
}

#[cfg(test)]
mod journal_tests {
    use super::*;
    use fsl_eval::temporal::TapeReading;
    use ix_trace_rs::trace;

    /// FR-643-AC-29: snapshot bytes and admission failures roll back by
    /// moving their stable-slot rows, with their exact payloads intact.
    #[trace("FR-643-AC-29")]
    #[test]
    fn snapshot_slot_journals_restore_bytes_and_failures() {
        let mut bytes = ByteRows::default();
        bytes.insert_fallible(2, vec![0, 2, 9]).unwrap();
        bytes.insert_fallible(7, vec![7, 1, 4]).unwrap();
        let mut failures = SlotRows::default();
        failures.insert_direct(
            7,
            AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "snapshot-test",
                "preserved-failure",
            )),
        );
        let original_bytes = bytes
            .entries()
            .map(|(slot, payload)| (slot, payload.clone()))
            .collect::<Vec<_>>();
        let original_counts = bytes.counts();
        let original_failures = failures
            .as_slice()
            .iter()
            .map(|(slot, failure)| (*slot, failure.clone()))
            .collect::<Vec<_>>();
        let mut environments = SlotRows::default();
        environments.insert_direct(7, ObjectEnvironment::default());
        let original_environment_slots = environments.keys().copied().collect::<Vec<_>>();
        let mut bytes_journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());
        let mut failures_journal =
            fsl_replay_base::transactions::VecJournal::new(failures.as_slice());
        let mut environments_journal =
            fsl_replay_base::transactions::VecJournal::new(environments.as_slice());

        bytes
            .remove_journaled(&mut bytes_journal, &2)
            .expect("byte removal is journaled");
        bytes
            .insert_journaled(&mut bytes_journal, 5, vec![5, 5, 5])
            .expect("byte insertion is journaled");
        failures
            .remove_journaled(&mut failures_journal, &7)
            .expect("failure removal is journaled");
        failures
            .insert_journaled(
                &mut failures_journal,
                8,
                AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "snapshot-test",
                    "temporary-failure",
                )),
            )
            .expect("failure insertion is journaled");
        environments
            .remove_journaled(&mut environments_journal, &7)
            .expect("environment removal is journaled");
        environments
            .insert_journaled(&mut environments_journal, 8, ObjectEnvironment::default())
            .expect("environment insertion is journaled");

        bytes.rollback(bytes_journal, original_counts);
        failures_journal.rollback(&mut failures.rows);
        environments_journal.rollback(&mut environments.rows);
        assert_eq!(
            bytes
                .entries()
                .map(|(slot, payload)| (slot, payload.clone()))
                .collect::<Vec<_>>(),
            original_bytes
        );
        assert_eq!(failures.as_slice(), original_failures.as_slice());
        assert_eq!(
            environments.keys().copied().collect::<Vec<_>>(),
            original_environment_slots
        );
    }

    /// FR-643-AC-29: sparse byte eviction removes only named stable slots and
    /// its journal restores their exact ordered table contents.
    #[trace("FR-643-AC-29")]
    #[test]
    fn sparse_snapshot_byte_eviction_avoids_table_retain_and_rolls_back() {
        let mut bytes = ByteRows::default();
        for slot in [1, 3, 8, 13, 21] {
            bytes
                .insert_fallible(slot, vec![u8::try_from(slot).unwrap_or_default()])
                .unwrap();
        }
        let original = bytes
            .entries()
            .map(|(slot, payload)| (slot, payload.clone()))
            .collect::<Vec<_>>();
        let original_counts = bytes.counts();
        let mut journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());

        bytes
            .remove_slots_journaled(&mut journal, &[3, 13])
            .expect("only the selected slots are removed");
        assert_eq!(bytes.keys().copied().collect::<Vec<_>>(), [1, 8, 21]);

        bytes.rollback(journal, original_counts);
        assert_eq!(
            bytes
                .entries()
                .map(|(slot, payload)| (slot, payload.clone()))
                .collect::<Vec<_>>(),
            original
        );
    }

    /// FR-643-AC-29: a moving descent floor revisits only the crossed range
    /// and newly appended suffix while matching a full-prune oracle.
    #[trace("FR-643-AC-29")]
    #[test]
    fn moving_snapshot_floor_prunes_bounded_ranges_with_full_scan_parity() {
        let total = 10_001;
        let cursor = 10_000;
        let previous = Some((Some(0), None));
        let policy = (Some(7), None);
        let (ranges, count) = snapshot_prune_ranges(previous, policy, 0, cursor, total);
        let visited = ranges
            .iter()
            .take(count)
            .map(|(start, end)| end.saturating_sub(*start))
            .sum::<usize>();
        assert_eq!(visited, 8, "seven crossed rows and one new row");

        let mut incremental = vec![true; total];
        for (start, end) in ranges.iter().take(count).copied() {
            for position in start..end {
                if position != 0 && position < 7 {
                    incremental[position] = false;
                }
            }
        }
        let full_scan = (0..total)
            .map(|position| position == 0 || position >= 7)
            .collect::<Vec<_>>();
        assert_eq!(incremental, full_scan);
    }

    /// FR-643-AC-29: one expired snapshot byte payload per append is a
    /// tombstone write; periodic compaction is amortized and retained bytes
    /// match the moving-window oracle.
    #[trace("FR-643-AC-29")]
    #[test]
    fn moving_snapshot_byte_window_has_amortized_removal_and_parity() {
        const WINDOW: u64 = 256;
        const APPENDS: u64 = 10_000;
        let mut bytes = ByteRows::default();
        let mut compaction_work = 0usize;

        for slot in 0..APPENDS {
            let mut journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());
            bytes
                .insert_journaled(&mut journal, slot, slot.to_le_bytes().to_vec())
                .expect("new snapshot bytes append");
            if slot >= WINDOW {
                let before_remove = bytes.rows.len();
                bytes
                    .remove_journaled(&mut journal, &(slot - WINDOW))
                    .expect("one expired payload becomes a tombstone");
                if bytes.rows.len() < before_remove {
                    compaction_work = compaction_work.saturating_add(before_remove);
                }
            }
            journal.commit();

            assert!(
                bytes.rows.len() <= usize::try_from(WINDOW).unwrap_or(usize::MAX) + 64,
                "tombstones are compacted before storage grows without bound"
            );
            if slot % 127 == 0 || slot + 1 == APPENDS {
                let first = slot.saturating_add(1).saturating_sub(WINDOW);
                let expected = (first..=slot)
                    .map(|held| (held, held.to_le_bytes().to_vec()))
                    .collect::<Vec<_>>();
                let actual = bytes
                    .entries()
                    .map(|(held, payload)| (held, payload.clone()))
                    .collect::<Vec<_>>();
                assert_eq!(actual, expected);
            }
        }

        assert!(
            compaction_work <= usize::try_from(APPENDS).unwrap_or(usize::MAX) * 8,
            "periodic compaction work stays bounded by a constant per append"
        );
    }

    /// FR-643-AC-29: rolling back an amortized byte-row compaction restores
    /// both live payloads and tombstone accounting exactly.
    #[trace("FR-643-AC-29")]
    #[test]
    fn snapshot_byte_compaction_rollback_restores_payloads() {
        let mut bytes = ByteRows::default();
        for slot in 0..300_u64 {
            bytes
                .insert_fallible(slot, slot.to_le_bytes().to_vec())
                .expect("populate byte window");
        }
        let original = bytes
            .entries()
            .map(|(slot, payload)| (slot, payload.clone()))
            .collect::<Vec<_>>();
        let original_counts = bytes.counts();
        let mut journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());

        for slot in 0..64_u64 {
            bytes
                .remove_journaled(&mut journal, &slot)
                .expect("expiry is journaled");
        }
        assert!(bytes.rows.len() < 300, "threshold compacts tombstones");
        assert_eq!(bytes.len(), 236);

        bytes.rollback(journal, original_counts);
        assert_eq!(bytes.len(), 300);
        assert_eq!(
            bytes
                .entries()
                .map(|(slot, payload)| (slot, payload.clone()))
                .collect::<Vec<_>>(),
            original
        );
    }

    /// FR-643-AC-29: shrinking from a large byte window to a small steady
    /// window does not reserve replacement buffers at the historical capacity.
    #[trace("FR-643-AC-29")]
    #[test]
    fn snapshot_byte_compaction_scales_after_large_to_small_window() {
        const LARGE: u64 = 4_096;
        const SMALL: u64 = 256;
        const STEADY_APPENDS: u64 = 4_096;
        let mut bytes = ByteRows::default();
        for slot in 0..LARGE {
            bytes
                .insert_fallible(slot, slot.to_le_bytes().to_vec())
                .expect("populate the large window");
        }
        let historical_capacity = bytes.rows.capacity();
        let backing = bytes.rows.as_ptr();
        let mut compacted_rows = 0usize;

        for expired in 0..LARGE - SMALL {
            let mut journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());
            let before = bytes.rows.len();
            bytes
                .remove_journaled(&mut journal, &expired)
                .expect("large-window expiry");
            if bytes.rows.len() < before {
                compacted_rows = compacted_rows.saturating_add(before);
                assert_eq!(
                    bytes.rows.as_ptr(),
                    backing,
                    "compaction retains the original backing allocation"
                );
            }
            journal.commit();
        }
        assert_eq!(bytes.len(), usize::try_from(SMALL).unwrap_or(usize::MAX));

        for offset in 0..STEADY_APPENDS {
            let slot = LARGE.saturating_add(offset);
            let mut journal = fsl_replay_base::transactions::VecJournal::new(bytes.as_slice());
            bytes
                .insert_journaled(&mut journal, slot, slot.to_le_bytes().to_vec())
                .expect("small-window append");
            let before = bytes.rows.len();
            bytes
                .remove_journaled(&mut journal, &(slot - SMALL))
                .expect("one small-window expiry");
            if bytes.rows.len() < before {
                compacted_rows = compacted_rows.saturating_add(before);
                assert_eq!(
                    bytes.rows.as_ptr(),
                    backing,
                    "steady-state compaction retains the original allocation"
                );
            }
            journal.commit();
        }

        assert_eq!(bytes.rows.capacity(), historical_capacity);
        assert!(bytes.rows.len() <= usize::try_from(SMALL).unwrap_or(usize::MAX) + 64);
        assert!(
            compacted_rows <= usize::try_from(LARGE + STEADY_APPENDS).unwrap_or(usize::MAX) * 8,
            "large-to-small compaction work is amortized across expiries"
        );
        let first = LARGE.saturating_add(STEADY_APPENDS).saturating_sub(SMALL);
        let expected = (first..LARGE + STEADY_APPENDS)
            .map(|slot| (slot, slot.to_le_bytes().to_vec()))
            .collect::<Vec<_>>();
        let actual = bytes
            .entries()
            .map(|(slot, payload)| (slot, payload.clone()))
            .collect::<Vec<_>>();
        assert_eq!(actual, expected);
    }

    /// FR-643-AC-29: a timestamp reorder changes the logical slot view while
    /// cached letters remain attached to their stable source identities.
    #[trace("FR-643-AC-29")]
    #[test]
    fn provisional_snapshot_tape_overlay_follows_stable_slots_after_reorder() {
        let mut tape = LetterTape::new();
        tape.push(TapeEntry::Object(Box::default()));
        tape.push(TapeEntry::Object(Box::default()));
        let seen = vec![
            super::super::Seen {
                slot: 17,
                fingerprint: None,
                reference: DocumentRef {
                    authority: "snapshot".to_owned(),
                    identity: "late".to_owned(),
                },
                stamp: 20,
                order_key: None,
                absent: Vec::new(),
            },
            super::super::Seen {
                slot: 9,
                fingerprint: None,
                reference: DocumentRef {
                    authority: "snapshot".to_owned(),
                    identity: "early".to_owned(),
                },
                stamp: 10,
                order_key: None,
                absent: Vec::new(),
            },
        ];
        let mut reads = SlotRows::default();
        let environments = SlotRows::default();
        reads.insert_direct(
            17,
            ProvisionalSnapshotRead {
                letter: Some(TapeLetter::new(vec![(0, TapeReading::True)], None, false)),
            },
        );
        reads.insert_direct(
            9,
            ProvisionalSnapshotRead {
                letter: Some(TapeLetter::new(vec![(0, TapeReading::False)], None, false)),
            },
        );
        let view = SnapshotReadView {
            tape: &tape,
            seen: &seen,
            identity_base: 0,
            reads: &reads,
            environments: &environments,
            pending_from: 0,
            pending_order: &[1, 0],
            ordered: true,
        };

        assert_eq!(
            view.letter(0).and_then(|letter| letter.atom(0)),
            Some(TapeReading::False)
        );
        assert_eq!(
            view.letter(1).and_then(|letter| letter.atom(0)),
            Some(TapeReading::True)
        );
        assert!(matches!(tape.entry(0), Some(TapeEntry::Object(_))));

        let resumed = SnapshotReadView {
            tape: &tape,
            seen: &seen,
            identity_base: 0,
            reads: &SlotRows::default(),
            environments: &environments,
            pending_from: 0,
            pending_order: &[1, 0],
            ordered: true,
        };
        assert!(resumed.letter(0).is_none());
        assert!(resumed.object(0).is_some());
    }

    /// FR-643-AC-29: each monotone snapshot append starts at the prior cache
    /// end; a late reorder resets the read to the affected pending prefix.
    #[trace("FR-643-AC-29")]
    #[test]
    fn provisional_snapshot_read_watermark_grows_by_one_and_resets_on_reorder() {
        let mut watermark = None;
        for end in 0_u64..200 {
            let start = provisional_read_start(0, watermark, true);
            assert_eq!(start, end);
            watermark = Some(end + 1);
        }
        assert_eq!(provisional_read_start(0, watermark, true), 200);
        assert_eq!(provisional_read_start(0, Some(17), true), 17);
        assert_eq!(provisional_read_start(0, Some(0), true), 0);
    }
}
