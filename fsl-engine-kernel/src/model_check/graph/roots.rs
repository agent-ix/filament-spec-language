// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical root admission. Keep original payloads and their ordering
//! handles, never a resident key or fingerprint array when bounded.

use super::*;
use crate::model_check::spill::Journal;

#[cfg(all(test, feature = "test-support"))]
thread_local! {
    static PEAK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub(super) enum Seeded {
    Done(SeenSet, Option<Scratch>),
    Stopped(Outcome),
}

enum Keys {
    Memory(Vec<(Vec<u8>, Option<Vec<u8>>)>),
    // Records contain length, optional fixed-width digest, and key.
    Disk(Option<Journal>),
}

pub(super) struct Seeds {
    ceiling: Option<u64>,
    known: SeenSet,
    scratch: Option<Scratch>,
    keys: Keys,
}

impl Seeds {
    pub(super) fn new(ceiling: Option<u64>) -> Self {
        Self {
            ceiling,
            known: SeenSet::new(),
            scratch: None,
            keys: if ceiling.is_some() {
                Keys::Disk(None)
            } else {
                Keys::Memory(Vec::new())
            },
        }
    }

    #[cfg(all(test, feature = "test-support"))]
    fn measure(&self, transient: usize) {
        if let (Some(scratch), Keys::Disk(Some(journal))) = (&self.scratch, &self.keys) {
            let fixed =
                std::mem::size_of_val(self) - size_of::<SeenSet>() - size_of::<Option<Scratch>>();
            let bytes = self.known.root_storage_bytes(scratch) + (fixed + transient) as u64;
            assert!(!journal.is_empty());
            PEAK.with(|peak| peak.set(peak.get().max(bytes)));
        }
    }

    /// The first declaration owns the witness. Every declaration has already
    /// been keyed and counted, including a duplicate which is dropped here.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    fn stage<T>(
        &mut self,
        roots: &mut Vec<(usize, Option<T>)>,
        state: T,
        key: Vec<u8>,
        digest: Option<Vec<u8>>,
    ) -> Result<(), SpillStorageError> {
        #[cfg(all(test, feature = "test-support"))]
        let transient = std::mem::size_of_val(&digest)
            + digest.as_ref().map_or(0, Vec::capacity)
            + size_of::<u64>();
        if self.known.get(&key)?.is_some() {
            #[cfg(all(test, feature = "test-support"))]
            self.measure(transient);
            return Ok(());
        }
        let handle = match &mut self.keys {
            Keys::Memory(keys) => {
                let handle = keys.len();
                self.known.insert(&key, handle, None, &mut self.scratch)?;
                keys.push((key, digest));
                handle
            }
            Keys::Disk(file) => {
                let journal = match file {
                    Some(journal) => journal,
                    None => file.insert(Journal::new(&mut self.scratch)?),
                };
                let offset = journal.len();
                let handle = offset as usize;
                if handle as u64 != offset {
                    return Err(Journal::invalid());
                }
                self.known
                    .insert(&key, handle, self.ceiling, &mut self.scratch)?;
                journal.append(&(key.len() as u64).to_le_bytes())?;
                if let Some(bytes) = digest {
                    journal.append(&bytes)?;
                }
                journal.append(&key)?;
                handle
            }
        };
        roots.push((handle, Some(state)));
        #[cfg(all(test, feature = "test-support"))]
        self.measure(transient);
        Ok(())
    }

    /// Equal digests keep the first canonical root, not the earliest
    /// declaration of any of the colliding keys.
    #[implements("FR-126-AC-33", "FR-126-AC-34")]
    fn order<T>(
        &mut self,
        roots: &mut Vec<(usize, Option<T>)>,
        width: usize,
    ) -> Result<(), SpillStorageError> {
        match &self.keys {
            Keys::Memory(keys) => roots.sort_unstable_by(|a, b| keys[a.0].0.cmp(&keys[b.0].0)),
            Keys::Disk(_) => self.known.order_roots(roots)?,
        }
        #[cfg(all(test, feature = "test-support"))]
        self.measure(0);
        self.known.reset_root_index()?;
        if width != 0 {
            let mut distinct = 0;
            for candidate in 0..roots.len() {
                let mut buffer = [0; 16];
                let digest = self.keys.digest(roots[candidate].0, &mut buffer[..width])?;
                if self.known.get(digest)?.is_none() {
                    self.known
                        .insert(digest, distinct, self.ceiling, &mut self.scratch)?;
                    roots.swap(distinct, candidate);
                    distinct += 1;
                }
                #[cfg(all(test, feature = "test-support"))]
                self.measure(std::mem::size_of_val(&buffer));
            }
            roots.truncate(distinct);
        }
        Ok(())
    }

    #[allow(
        clippy::too_many_arguments,
        reason = "reuse the enclosing graph policies and admission hooks"
    )]
    #[implements("FR-126-AC-26", "FR-126-AC-33", "FR-126-AC-34", "FR-621-AC-37")]
    pub(super) fn admit<S: RetainedTransitionSystem>(
        &mut self,
        system: &S,
        group: &SymmetryGroup,
        identity: IdentityLimits,
        options: Option<FingerprintOptions>,
        key: impl Fn(&S::State) -> Result<Vec<u8>, filament_canonical::Error>,
        accounting: &mut Option<&mut Result<ItemAccounting, AccountingError>>,
        graph: &mut RetainedGraph<S::State, S::TransitionId, S::Finding, S::Reconstruction>,
        max_states: usize,
        mut admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
    ) -> Result<Option<Outcome>, RetainError> {
        let mut roots = Vec::new();
        for initial in system.initial_iter() {
            let state = initial.map_err(|error| RetainError::Initial(error.into()))?;
            let state = match canonical(system, group, state, identity) {
                Ok((state, _)) => state,
                Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
                Err(ModelKeyExpansionError::Expansion(stop)) => {
                    return Ok(Some(Outcome::Stopped {
                        stats: graph.stats(0),
                        frontier: Vec::new(),
                        cause: stop.cause,
                    }))
                }
            };
            let bytes = key(&state)?;
            let digest = options.map(|fp| fingerprint(fp, &bytes));
            if let Some(fp) = options {
                graph.fingerprint_key_inputs = graph.fingerprint_key_inputs.saturating_add(1);
                if let Some(accounting) = accounting.as_deref_mut() {
                    crate::analyze::accounting::update(accounting, |record| {
                        record.add_fingerprint_key_inputs(fp.bits.get(), &fp.seed.bytes(), 1)
                    });
                }
            }
            self.stage(&mut roots, state, bytes, digest)?;
        }
        let width = options.map_or(0, |fp| fp.bits.byte_len());
        self.order(&mut roots, width)?;
        for (handle, payload) in roots.iter_mut().take(max_states) {
            let state = payload.take().expect("each root admitted once");
            let len = self.keys.length(*handle, width)?;
            if let Err(cause) = admit(&state, len) {
                return Ok(Some(Outcome::Stopped {
                    stats: graph.stats(0),
                    frontier: self.keys.frontier(roots, graph, width)?,
                    cause,
                }));
            }
            let reconstruction = system.reconstruction_with_identity(&state, identity)?;
            let (exact, digest) = if width == 0 {
                let bytes = self.keys.take_key(*handle, width)?;
                self.known
                    .insert(&bytes, graph.initial.len(), self.ceiling, &mut self.scratch)?;
                (Some(bytes), None)
            } else {
                let mut buffer = [0; 16];
                (
                    None,
                    Some(self.keys.digest(*handle, &mut buffer[..width])?.to_vec()),
                )
            };
            let id = graph.insert(state, reconstruction, exact, digest, 0, None);
            graph.initial.push(id);
            #[cfg(all(test, feature = "test-support"))]
            self.measure(width.max(size_of::<u64>()));
        }
        if roots.len() > max_states {
            return Ok(Some(Outcome::Bounded {
                stats: graph.stats(0),
                frontier: self.keys.frontier(roots, graph, width)?,
                limit: Limit::States(max_states),
            }));
        }
        Ok(None)
    }

    #[implements("FR-126-AC-35")]
    pub(super) fn finish(
        mut self,
        result: Result<Option<Outcome>, RetainError>,
    ) -> Result<Seeded, RetainError> {
        let close = match &mut self.keys {
            Keys::Disk(Some(file)) => file.close(),
            _ => Ok(()),
        };
        if matches!(result, Ok(None)) && close.is_ok() {
            return Ok(Seeded::Done(self.known, self.scratch));
        }
        let cleanup = close
            .and(self.known.close())
            .and(self.scratch.as_mut().map_or(Ok(()), Scratch::remove));
        if !matches!(result, Err(RetainError::SpillStorage(_))) {
            cleanup?;
        }
        Ok(Seeded::Stopped(
            result?.expect("successful search transferred its stores"),
        ))
    }
}

impl Keys {
    #[implements("FR-126-AC-35")]
    fn length(&self, handle: usize, width: usize) -> Result<usize, SpillStorageError> {
        match self {
            Self::Memory(keys) => Ok(keys[handle].0.len()),
            Self::Disk(file) => {
                let mut bytes = [0; 8];
                let journal = file.as_ref().ok_or_else(Journal::invalid)?;
                journal.read_at(handle as u64, &mut bytes)?;
                let len = u64::from_le_bytes(bytes);
                if len > isize::MAX as u64
                    || (handle as u64)
                        .checked_add(8 + width as u64)
                        .and_then(|start| start.checked_add(len))
                        .is_none_or(|end| end > journal.len())
                {
                    return Err(Journal::invalid());
                }
                Ok(len as usize)
            }
        }
    }

    fn digest<'a>(
        &'a self,
        handle: usize,
        buffer: &'a mut [u8],
    ) -> Result<&'a [u8], SpillStorageError> {
        match self {
            Self::Memory(keys) => keys[handle].1.as_deref().ok_or_else(Journal::invalid),
            Self::Disk(file) => {
                file.as_ref().ok_or_else(Journal::invalid)?.read_at(
                    (handle as u64)
                        .checked_add(8)
                        .ok_or_else(Journal::invalid)?,
                    buffer,
                )?;
                Ok(buffer)
            }
        }
    }

    /// Materialize only final evidence, never an intermediate key buffer.
    #[implements("FR-126-AC-34")]
    fn take_key(&mut self, handle: usize, width: usize) -> Result<Vec<u8>, SpillStorageError> {
        let len = self.length(handle, width)?;
        match self {
            Self::Memory(keys) => Ok(std::mem::take(&mut keys[handle].0)),
            Self::Disk(file) => {
                let journal = file.as_ref().ok_or_else(Journal::invalid)?;
                let start = (handle as u64)
                    .checked_add(8 + width as u64)
                    .ok_or_else(Journal::invalid)?;
                let mut bytes = vec![0; len];
                journal.read_at(start, &mut bytes)?;
                Ok(bytes)
            }
        }
    }

    #[implements("FR-126-AC-34")]
    fn frontier<S, T, F, R>(
        &mut self,
        roots: Vec<(usize, Option<S>)>,
        graph: &RetainedGraph<S, T, F, R>,
        width: usize,
    ) -> Result<Vec<StateKey>, SpillStorageError> {
        roots
            .into_iter()
            .enumerate()
            .map(|(i, (handle, _))| {
                let key = if width == 0 && i < graph.initial.len() {
                    graph
                        .identity(graph.initial[i])
                        .expect("retained exact key")
                        .to_vec()
                } else {
                    self.take_key(handle, width)?
                };
                Ok(StateKey::from_canonical_bytes(key))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests;
