// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact restoration for bounded pending-delivery searches. Handles are
//! offsets into one append-only file. Only the temporary reverse stack is
//! truncated, and only after the ordered path has been checked.

use super::{PendingFinishError, SpillStorageError};
use filament_exact::Cancel;
use fsl_engine_kernel::model_check::spill::{Frontier, Journal, Scratch, SeenSet};
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolState, ProtocolSystem, ProtocolTransition,
};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use fsl_replay::ModelStep;
use ix_trace_rs::implements;

const HEADER: u64 = 6 * 8;

// Two checked headers can coexist when verifying a parent, plus the
// variable-length record cursor, stack top, and 128-bit fingerprint.
pub(super) const WORKSPACE: u64 =
    (size_of::<Option<Journal>>() + 2 * size_of::<Record>() + 4 * size_of::<u64>() + 16) as u64;

struct Record {
    root: u64,
    depth: u64,
    parent: u64,
    ordinal: u64,
    transition: u64,
    key: u64,
}

fn word(journal: &Journal, at: u64) -> Result<u64, SpillStorageError> {
    let mut bytes = [0; 8];
    journal.read_at(at, &mut bytes)?;
    Ok(u64::from_le_bytes(bytes))
}

fn index(value: u64) -> Result<usize, SpillStorageError> {
    // A journal word must round-trip through the host handle width. Never
    // follow a truncated offset or select a truncated successor ordinal.
    let handle = value as usize;
    if handle as u64 != value {
        return Err(Journal::invalid());
    }
    Ok(handle)
}

impl Record {
    /// The end bound excludes the reverse stack and any child being followed.
    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    fn read(journal: &Journal, at: u64, end: u64) -> Result<Self, SpillStorageError> {
        let body = at
            .checked_add(HEADER)
            .filter(|body| *body <= end)
            .ok_or_else(Journal::invalid)?;
        let record = Self {
            root: word(journal, at)?,
            depth: word(journal, at + 8)?,
            parent: word(journal, at + 16)?,
            ordinal: word(journal, at + 24)?,
            transition: word(journal, at + 32)?,
            key: word(journal, at + 40)?,
        };
        // Depth zero identifies a root. Its link is its own offset, whereas
        // every non-root link must name a strictly earlier record.
        let valid_parent = if record.depth == 0 {
            record.parent == at && record.transition == 0 && record.ordinal == 0
        } else {
            record.parent < at && record.transition > 0
        };
        if !valid_parent
            || body
                .checked_add(record.transition)
                .and_then(|start| start.checked_add(record.key))
                .is_none_or(|last| last > end)
        {
            return Err(Journal::invalid());
        }
        Ok(record)
    }

    #[implements("FR-126-AC-34")]
    fn check_key(&self, journal: &Journal, at: u64, bytes: &[u8]) -> Result<(), SpillStorageError> {
        if self.key != bytes.len() as u64
            || !journal.matches(at + HEADER + self.transition, bytes)?
        {
            return Err(Journal::invalid());
        }
        Ok(())
    }
}

pub(super) struct Bounded {
    pub(super) frontier: Frontier,
    seen: SeenSet,
    journal: Option<Journal>,
    scratch: Option<Scratch>,
    ceiling: u64,
}

impl Bounded {
    #[implements("FR-126-AC-34")]
    pub(super) fn new(ceiling: u64) -> Self {
        Self {
            frontier: Frontier::new(Some(ceiling)),
            seen: SeenSet::new(),
            journal: None,
            scratch: None,
            ceiling,
        }
    }

    /// The identity may be a fingerprint. The original key and the transition
    /// ordering bytes are always retained exactly, under the same handle.
    #[implements("FR-126-AC-33", "FR-126-AC-34", "FR-896-AC-15")]
    pub(super) fn discover(
        &mut self,
        identity: &[u8],
        key: &[u8],
        root: usize,
        incoming: Option<(usize, usize, &[u8])>,
    ) -> Result<(), SpillStorageError> {
        if self.seen.get(identity)?.is_some() {
            return Ok(());
        }
        let journal = match &mut self.journal {
            Some(journal) => journal,
            slot => slot.insert(Journal::new(&mut self.scratch)?),
        };
        let at = journal.len();
        let handle = index(at)?;
        let (parent, depth, ordinal, transition) = match incoming {
            None => (at, 0, 0, &[][..]),
            Some((parent, ordinal, transition)) => {
                let previous = Record::read(journal, parent as u64, at)?;
                if previous.root != root as u64 {
                    return Err(Journal::invalid());
                }
                let depth = previous.depth.checked_add(1).ok_or_else(Journal::invalid)?;
                (parent as u64, depth, ordinal as u64, transition)
            }
        };
        for field in [
            root as u64,
            depth,
            parent,
            ordinal,
            transition.len() as u64,
            key.len() as u64,
        ] {
            Journal::append(journal, &field.to_le_bytes())?;
        }
        Journal::append(journal, transition)?;
        Journal::append(journal, key)?;
        self.seen
            .insert(identity, handle, Some(self.ceiling), &mut self.scratch)?;
        self.frontier.push_back(handle, &mut self.scratch)
    }

    /// Replay only the saved ordinals. These local expansions neither invoke
    /// the scripted search hook nor contribute to original search counters.
    #[implements("FR-126-AC-34", "FR-126-AC-35", "FR-896-AC-14")]
    pub(super) fn restore<M: MemoryModel>(
        &mut self,
        system: &ProtocolSystem<'_, M>,
        handle: usize,
        cancel: &Cancel,
        mut prefix: Option<&mut Vec<ModelStep<ProtocolTransition>>>,
    ) -> Result<Option<(usize, ProtocolState<M>)>, PendingFinishError> {
        let journal = self.journal.as_mut().ok_or_else(Journal::invalid)?;
        let end = journal.len();
        let mut at = handle as u64;
        let mut record = Record::read(journal, at, end)?;
        while record.depth != 0 {
            if cancel.poll() && cancel.cause().is_some() {
                return Ok(None);
            }
            Journal::append(journal, &at.to_le_bytes())?;
            let parent = Record::read(journal, record.parent, at)?;
            if parent.root != record.root || parent.depth != record.depth - 1 {
                return Err(Journal::invalid().into());
            }
            at = record.parent;
            record = parent;
        }
        let root = index(record.root)?;
        let mut initial = system.initial_iter();
        let mut remaining = root;
        let mut state = loop {
            if cancel.poll() && cancel.cause().is_some() {
                return Ok(None);
            }
            let next = initial
                .next()
                .ok_or_else(Journal::invalid)?
                .map_err(|error| PendingFinishError::Initial(Box::new(error)))?;
            if remaining == 0 {
                break next;
            }
            remaining -= 1;
        };
        drop(initial);
        let (key, _) = system.state_key(&state).map_err(PendingFinishError::Key)?;
        record.check_key(journal, at, &key)?;
        drop(key);
        let mut top = journal.len();
        while top > end {
            if cancel.poll() && cancel.cause().is_some() {
                return Ok(None);
            }
            top -= 8;
            let child = word(journal, top)?;
            let next = Record::read(journal, child, end)?;
            if next.parent != at
                || next.root != root as u64
                || next.depth.checked_sub(1) != Some(record.depth)
            {
                return Err(Journal::invalid().into());
            }
            let (expansion, _) = system
                .successors_with_transition_keys(&state)
                .map_err(PendingFinishError::Expansion)?;
            let ((encoded, transition), successor) = expansion
                .successors
                .into_iter()
                .nth(index(next.ordinal)?)
                .ok_or_else(Journal::invalid)?;
            if next.transition != encoded.len() as u64
                || !journal.matches(child + HEADER, &encoded)?
            {
                return Err(Journal::invalid().into());
            }
            let (key, post_state) = system
                .state_key(&successor)
                .map_err(PendingFinishError::Key)?;
            next.check_key(journal, child, &key)?;
            if let Some(steps) = prefix.as_deref_mut() {
                steps.push(ModelStep {
                    transition,
                    post_state,
                    delay: None,
                });
            }
            state = successor;
            at = child;
            record = next;
        }
        if at != handle as u64 {
            return Err(Journal::invalid().into());
        }
        if journal.len() != end {
            Journal::truncate(journal, end)?;
        }
        Ok(Some((root, state)))
    }

    #[implements("FR-126-AC-35")]
    pub(super) fn close(&mut self) -> Result<(), SpillStorageError> {
        let mut first = self.frontier.close().and(self.seen.close());
        if let Some(journal) = &mut self.journal {
            first = first.and(journal.close());
        }
        if let Some(scratch) = &mut self.scratch {
            first = first.and(scratch.remove());
        }
        first
    }
}
