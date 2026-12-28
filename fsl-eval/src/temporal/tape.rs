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
            if let Some(TapeEntry::Held(_) | TapeEntry::Anchored(..) | TapeEntry::Object(_)) =
                self.entries.pop()
            {
                self.held = self.held.saturating_sub(1);
            }
        }
    }

    /// The number of positions.
    pub fn len(&self) -> usize {
        self.base.saturating_add(self.entries.len())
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
        let Some(slot) = index
            .checked_sub(self.base)
            .and_then(|index| self.entries.get_mut(index))
        else {
            return;
        };
        let was_held = !matches!(slot, TapeEntry::Read(_));
        let held = !matches!(entry, TapeEntry::Read(_));
        *slot = entry;
        match (was_held, held) {
            (true, false) => self.held = self.held.saturating_sub(1),
            (false, true) => self.held = self.held.saturating_add(1),
            _ => {}
        }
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
    match read_letter(package, clause, ObservedPositions::Samples(samples), ctx) {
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
    let read = read_letter(
        package,
        clause,
        ObservedPositions::Objects {
            environments: std::slice::from_ref(&environment),
            over,
        },
        ctx,
    );
    match read {
        Some(letter) => TapeEntry::Read(letter),
        None => TapeEntry::Object(Box::new(environment)),
    }
}

/// The letter of the one position `positions` holds, or `None` when a reading
/// there does not reduce to one.
fn read_letter(
    package: &CheckedPackage,
    clause: &CheckedTemporalClauseNode,
    positions: ObservedPositions<'_>,
    ctx: &mut EvalContext<'_>,
) -> Option<TapeLetter> {
    let mut letters = ObservedLetters::over(
        package,
        clause,
        positions,
        TemporalTrace::Finite { len: 1 },
        ctx,
    );
    let at = TemporalPosition::new(0);
    super::letters::enter_position(&mut letters, at, ctx).ok()?;
    let checked = clause.clause();
    let formula = checked.formula();
    let mut atoms = Vec::new();
    for (index, node) in formula.nodes().iter().enumerate() {
        match node {
            FormulaNode::Holds => {
                let id = formula.node_id(index)?;
                let reading = letters.atom(id, at, ctx).ok()?;
                atoms.push((index, TapeReading::of(&reading)?));
            }
            FormulaNode::Aggregate => return None,
            _ => {}
        }
    }
    let activation = match checked.activation() {
        Activation::Each { guarded: true } => match letters.activation(at, ctx) {
            Ok(AtomReading::True) => Some(true),
            Ok(AtomReading::False) => Some(false),
            _ => return None,
        },
        _ => None,
    };
    let captures = if checked.captures().is_empty() {
        false
    } else {
        match letters.captures(at, ctx) {
            Ok(CaptureReading::Fixed) => true,
            _ => return None,
        }
    };
    Some(TapeLetter::new(atoms, activation, captures))
}
