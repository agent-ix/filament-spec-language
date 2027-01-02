// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical root admission. Only evaluator payloads stay resident when
//! bounded. Their records and sorted offsets live in the same journal.

use super::*;
use fsl_replay_base::model_check::spill::Journal;
use crate::model_check::store::{ExactStoreError, TypedRootDiscovery};

/// Admit the canonical model-root prefix through C2. Product equality is
/// checked only at publication and all branches from one source use its
/// shared ordinal.
#[implements("FR-126-AC-33", "FR-1097-AC-8", "FR-1097-AC-11")]
#[allow(clippy::too_many_arguments, reason = "use the same root admission policies as the retained traversal")]
pub(super) fn admit_typed<S: RetainedTransitionSystem>(
    system: &S,
    group: &SymmetryGroup,
    identity: IdentityLimits,
    key: impl Fn(&S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    typed: &dyn RetainedTypedIdentity<S>,
    fingerprint_options: Option<FingerprintOptions>,
    accounting: &mut Option<&mut Result<ItemAccounting, AccountingError>>,
    graph: &mut RetainedGraph<S::State, S::TransitionId, S::Finding, S::Reconstruction>,
    store: &mut GraphIdentityStore,
    max_states: usize,
    mut admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
    failure: &mut Option<ExpansionFailure>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Outcome>, RetainError> {
    let mut initial = system.initial_iter();
    let mut roots = Vec::new();
    while let Some(state) = initial.next_with(ctx) {
        let state = state.map_err(|error| RetainError::Initial(error.into()))?;
        let (mut state, _) = match canonical(system, group, state, identity, ctx) {
            Ok(value) => value,
            Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
            Err(ModelKeyExpansionError::Expansion(stop)) => {
                let cause = stop.catalog_code();
                *failure = Some(stop);
                return Ok(Some(Outcome::Stopped { stats: graph.stats(0), frontier: Vec::new(), cause }));
            }
        };
        let order = key(&state)?;
        if let Some(options) = fingerprint_options {
            typed.prepare_inexact(&mut state, options)?;
            record_fingerprint_input(&mut graph.fingerprint_key_inputs, accounting, options);
        }
        let entry = (order, typed.root_source(&state), state);
        roots.try_reserve(1).map_err(|_| StoreError::allocation(std::mem::size_of_val(&entry)))?;
        roots.push(entry);
    }
    roots.sort_by(|(left_key, left_source, _), (right_key, right_source, _)| {
        left_key.cmp(right_key).then_with(|| left_source.cmp(right_source))
    });
    let graph = std::cell::RefCell::new(graph);
    let mut previous = None;
    let mut roots = roots.into_iter();
    let cancel = ctx.bounds().cancel().clone();
    while let Some((label, source, state)) = roots.next() {
        let ordinal = match previous {
            Some((previous, ordinal)) if previous == source => ordinal,
            _ => store.begin_root_batch()?,
        };
        previous = Some((source, ordinal));
        let result = store.discover_root_branch_prepared_by_fingerprint(
            ordinal,
            typed.fingerprint(&state),
            |id| {
                let graph = graph.borrow();
                let retained = graph.state(id).ok_or_else(|| {
                    RetainedPreparationError::Storage(StoreError::new(StoreErrorCode::UnknownId))
                })?;
                Ok::<_, RetainedPreparationError>(typed.matches(&state, &retained.reconstruction))
            },
            |_| Ok(PreparedRetainedPayload(None)),
            |_, _| {
                admit(&state, label.len())
                    .map_err(|cause| ExactStoreError::Projection(RetainedPreparationError::Admission(cause)))?;
                let reconstruction = system.reconstruction_with_identity(&state, identity, ctx)
                    .map_err(|error| ExactStoreError::Projection(RetainedPreparationError::Reconstruction(error)))?;
                let mut graph = graph.borrow_mut();
                graph.reserve_materialized_position(true)?;
                Ok(PreparedRetainedPayload(Some(reconstruction)))
            },
            || {
                if cancel.poll() && cancel.cause().is_some() {
                    Err(ExactStoreError::Projection(RetainedPreparationError::Cancelled))
                } else {
                    Ok(())
                }
            },
        );
        match result {
            Ok(TypedRootDiscovery::Existing(_)) => {}
            Ok(TypedRootDiscovery::New(id, _, Some(reconstruction))) => {
                graph.borrow_mut().insert_product_at(id, state, reconstruction, 0, true);
            }
            Ok(TypedRootDiscovery::New(_, _, None)) => {
                return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
            }
            Err(error) => {
                let frontier = || std::iter::once(label).chain(roots.map(|(label, _, _)| label))
                    .map(StateKey::from_canonical_bytes).collect();
                let stats = graph.borrow().stats(0);
                match error {
                    ExactStoreError::Store(error) if error.code == StoreErrorCode::Bound => {
                        return Ok(Some(Outcome::Bounded { stats, frontier: frontier(), limit: Limit::States(max_states) }));
                    }
                    ExactStoreError::Store(error) => return Err(error.into()),
                    ExactStoreError::Projection(error) => match error {
                        RetainedPreparationError::Cancelled => {
                            return Ok(Some(Outcome::Cancelled {
                                stats,
                                frontier: frontier(),
                                cause: CatalogCode::new("cancelled", "caller-cancelled"),
                            }));
                        }
                        RetainedPreparationError::Admission(cause) => {
                            return Ok(Some(Outcome::Stopped { stats, frontier: frontier(), cause }));
                        }
                        RetainedPreparationError::Reconstruction(ReconstructionError::Stopped(stop)) => {
                            let cause = stop.catalog_code();
                            *failure = Some(stop);
                            return Ok(Some(Outcome::Stopped { stats, frontier: frontier(), cause }));
                        }
                        RetainedPreparationError::Reconstruction(ReconstructionError::Encoding(error))
                        | RetainedPreparationError::Key(error) => return Err(error.into()),
                        RetainedPreparationError::Storage(error) => return Err(error.into()),
                    },
                }
            }
        }
    }
    Ok(None)
}

#[cfg(all(test, feature = "test-support"))]
thread_local! {
    static PEAK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

pub(super) enum Seeded {
    Done(SeenSet, Option<Scratch>),
    Stopped(Outcome, SeenSet, Option<Scratch>),
}

enum Keys {
    Memory(Vec<(Vec<u8>, Option<Vec<u8>>)>),
    // Records contain length, optional fixed-width digest, and key.
    Disk {
        file: Option<Journal>,
        records_end: u64,
        ordered: u64,
    },
}

pub(super) struct Seeds {
    ceiling: Option<u64>,
    known: SeenSet,
    scratch: Option<Scratch>,
    keys: Keys,
}

impl Seeds {
    pub(super) fn new(ceiling: Option<u64>) -> Self {
        Self::with_seen_set(ceiling, SeenSet::new())
    }

    pub(super) fn with_seen_set(ceiling: Option<u64>, known: SeenSet) -> Self {
        Self {
            ceiling,
            known,
            scratch: None,
            keys: if ceiling.is_some() {
                Keys::Disk {
                    file: None,
                    records_end: 0,
                    ordered: 0,
                }
            } else {
                Keys::Memory(Vec::new())
            },
        }
    }

    #[cfg(all(test, feature = "test-support"))]
    fn measure(&self, transient: usize) {
        if let (
            Some(scratch),
            Keys::Disk {
                file: Some(journal),
                ..
            },
        ) = (&self.scratch, &self.keys)
        {
            let fixed =
                std::mem::size_of_val(self) - size_of::<SeenSet>() - size_of::<Option<Scratch>>();
            // The payload vector has no index fields. Count its fixed header
            // alongside both journal cursors and the unbuffered file.
            let bytes = self.known.root_storage_bytes(scratch)
                + (fixed + transient + size_of::<Vec<()>>()) as u64;
            assert!(!journal.is_empty());
            PEAK.with(|peak| peak.set(peak.get().max(bytes)));
        }
    }

    /// The first declaration owns the witness. Every declaration has already
    /// been keyed and counted, including a duplicate which is dropped here.
    #[implements("FR-126-AC-26", "FR-126-AC-34", "FR-126-AC-35")]
    fn stage<T>(
        &mut self,
        roots: &mut Vec<T>,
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
        match &mut self.keys {
            Keys::Memory(keys) => {
                let handle = keys.len();
                self.known.insert(&key, handle, None, &mut self.scratch)?;
                keys.push((key, digest));
            }
            Keys::Disk { file, .. } => {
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
            }
        };
        roots.push(state);
        #[cfg(all(test, feature = "test-support"))]
        self.measure(transient);
        Ok(())
    }

    /// Equal digests keep the first canonical root, not the earliest
    /// declaration of any of the colliding keys.
    #[implements("FR-126-AC-33", "FR-126-AC-34")]
    fn order<T>(&mut self, roots: &mut Vec<T>, width: usize) -> Result<(), SpillStorageError> {
        if roots.is_empty() {
            return Ok(());
        }
        let compacted = match &mut self.keys {
            Keys::Memory(keys) => {
                let mut paired: Vec<_> = keys.drain(..).zip(roots.drain(..)).collect();
                paired.sort_unstable_by(|((a, _), _), ((b, _), _)| a.cmp(b));
                for (key, state) in paired {
                    keys.push(key);
                    roots.push(state);
                }
                0
            }
            Keys::Disk {
                file,
                records_end,
                ordered,
            } => {
                let journal = file.as_mut().ok_or_else(Journal::invalid)?;
                *records_end = journal.len();
                *ordered = *records_end;
                self.known.order_payloads(roots, |_| None, Some(journal))?;
                journal.len()
            }
        };
        #[cfg(all(test, feature = "test-support"))]
        {
            self.measure(size_of::<[u64; 2]>());
            self.keys.assert_disk_offsets(roots.len());
        }
        self.known.reset_root_index()?;
        if width != 0 {
            let mut distinct = 0;
            for candidate in 0..roots.len() {
                let mut buffer = [0; 16];
                let handle = self.keys.handle(candidate)?;
                let digest = self.keys.digest(handle, &mut buffer[..width])?;
                if self.known.get(digest)?.is_none() {
                    self.known
                        .insert(digest, distinct, self.ceiling, &mut self.scratch)?;
                    roots.swap(distinct, candidate);
                    match &mut self.keys {
                        Keys::Memory(keys) => keys.swap(distinct, candidate),
                        Keys::Disk { file, .. } => file
                            .as_mut()
                            .ok_or_else(Journal::invalid)?
                            .append(&(handle as u64).to_le_bytes())?,
                    }
                    distinct += 1;
                }
                #[cfg(all(test, feature = "test-support"))]
                self.measure(std::mem::size_of_val(&buffer) + size_of::<[u64; 3]>());
            }
            roots.truncate(distinct);
            match &mut self.keys {
                Keys::Memory(keys) => keys.truncate(distinct),
                Keys::Disk { ordered, .. } => *ordered = compacted,
            }
            #[cfg(all(test, feature = "test-support"))]
            self.keys.assert_disk_offsets(roots.len());
        }
        // Root traversal publishes the selected identity for each admitted
        // state. Neither staged keys nor temporary fingerprints are retained.
        self.known.reset_root_index()?;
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
        failure: &mut Option<ExpansionFailure>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Outcome>, RetainError> {
        let mut roots = Vec::new();
        let mut initials = system.initial_iter();
        while let Some(initial) = initials.next_with(ctx) {
            let state = initial.map_err(|error| RetainError::Initial(error.into()))?;
            let state = match canonical(system, group, state, identity, ctx) {
                Ok((state, _)) => state,
                Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
                Err(ModelKeyExpansionError::Expansion(stop)) => {
                    let cause = stop.catalog_code();
                    *failure = Some(stop);
                    return Ok(Some(Outcome::Stopped {
                        stats: graph.stats(0),
                        frontier: Vec::new(),
                        cause,
                    }));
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
        let count = roots.len();
        for (position, state) in roots.into_iter().take(max_states).enumerate() {
            let handle = self.keys.handle(position)?;
            let len = self.keys.length(handle, width)?;
            if let Err(cause) = admit(&state, len) {
                return Ok(Some(Outcome::Stopped {
                    stats: graph.stats(0),
                    frontier: self.keys.frontier(count, graph, width)?,
                    cause,
                }));
            }
            let reconstruction = match system.reconstruction_with_identity(&state, identity, ctx) {
                Ok(reconstruction) => reconstruction,
                Err(ReconstructionError::Stopped(stop)) => {
                    let cause = stop.catalog_code();
                    *failure = Some(stop);
                    return Ok(Some(Outcome::Stopped {
                        stats: graph.stats(0),
                        frontier: self.keys.frontier(count, graph, width)?,
                        cause,
                    }));
                }
                Err(ReconstructionError::Encoding(error)) => return Err(error.into()),
            };
            if width == 0 {
                let bytes = self.keys.read_key(handle, width)?;
                self.known
                    .insert(&bytes, graph.initial.len(), self.ceiling, &mut self.scratch)?;
            } else {
                let mut buffer = [0; 16];
                let digest = self.keys.digest(handle, &mut buffer[..width])?;
                self.known
                    .insert(digest, graph.initial.len(), self.ceiling, &mut self.scratch)?;
            }
            let id = graph.insert(state, reconstruction, 0);
            graph.initial.push(id);
            #[cfg(all(test, feature = "test-support"))]
            self.measure(width.max(size_of::<u64>()));
        }
        if count > max_states {
            return Ok(Some(Outcome::Bounded {
                stats: graph.stats(0),
                frontier: self.keys.frontier(count, graph, width)?,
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
            Keys::Disk {
                file: Some(file), ..
            } => file.close(),
            _ => Ok(()),
        };
        match (result, close) {
            (Ok(None), Ok(())) => Ok(Seeded::Done(self.known, self.scratch)),
            (Ok(Some(outcome)), Ok(())) => Ok(Seeded::Stopped(outcome, self.known, self.scratch)),
            (Err(error), close) => {
                let preserve_spill_failure = matches!(&error, RetainError::SpillStorage(_));
                let cleanup = close
                    .and(self.known.close())
                    .and(self.scratch.as_mut().map_or(Ok(()), Scratch::remove));
                if !preserve_spill_failure {
                    cleanup?;
                }
                Err(error)
            }
            (Ok(_), Err(error)) => {
                self.known.close()?;
                self.scratch.as_mut().map_or(Ok(()), Scratch::remove)?;
                Err(error.into())
            }
        }
    }
}

impl Keys {
    #[cfg(all(test, feature = "test-support"))]
    fn assert_disk_offsets(&self, count: usize) {
        if let Self::Disk { file, ordered, .. } = self {
            assert_eq!(file.as_ref().unwrap().len() - ordered, count as u64 * 8);
        }
    }

    #[implements("FR-126-AC-34", "FR-126-AC-35")]
    fn handle(&self, position: usize) -> Result<usize, SpillStorageError> {
        match self {
            Self::Memory(_) => Ok(position),
            Self::Disk {
                file,
                records_end,
                ordered,
            } => {
                let at = (position as u64)
                    .checked_mul(8)
                    .and_then(|offset| ordered.checked_add(offset))
                    .ok_or_else(Journal::invalid)?;
                let mut bytes = [0; 8];
                file.as_ref()
                    .ok_or_else(Journal::invalid)?
                    .read_at(at, &mut bytes)?;
                let offset = u64::from_le_bytes(bytes);
                if offset >= *records_end || offset > usize::MAX as u64 {
                    return Err(Journal::invalid());
                }
                Ok(offset as usize)
            }
        }
    }

    #[implements("FR-126-AC-35")]
    fn length(&self, handle: usize, width: usize) -> Result<usize, SpillStorageError> {
        match self {
            Self::Memory(keys) => Ok(keys[handle].0.len()),
            Self::Disk {
                file, records_end, ..
            } => {
                let mut bytes = [0; 8];
                let journal = file.as_ref().ok_or_else(Journal::invalid)?;
                journal.read_at(handle as u64, &mut bytes)?;
                let len = u64::from_le_bytes(bytes);
                if len > isize::MAX as u64
                    || (handle as u64)
                        .checked_add(8 + width as u64)
                        .and_then(|start| start.checked_add(len))
                        .is_none_or(|end| end > *records_end)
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
            Self::Disk { file, .. } => {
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

    /// Read one ordered seed key while the discovery store retains its own copy.
    #[implements("FR-126-AC-34")]
    fn read_key(&mut self, handle: usize, width: usize) -> Result<Vec<u8>, SpillStorageError> {
        let len = self.length(handle, width)?;
        match self {
            Self::Memory(keys) => {
                let mut bytes = Vec::new();
                bytes.try_reserve(len).map_err(|_| SpillStorageError {
                    store: "roots",
                    operation: "reserve",
                    category: "allocation",
                    segment: None,
                    requested_bytes: u64::try_from(len).ok(),
                })?;
                bytes.extend_from_slice(&keys[handle].0);
                Ok(bytes)
            }
            Self::Disk { file, .. } => {
                let journal = file.as_ref().ok_or_else(Journal::invalid)?;
                let start = (handle as u64)
                    .checked_add(8 + width as u64)
                    .ok_or_else(Journal::invalid)?;
                let mut bytes = Vec::new();
                bytes.try_reserve(len).map_err(|_| SpillStorageError {
                    store: "roots",
                    operation: "reserve",
                    category: "allocation",
                    segment: Some(0),
                    requested_bytes: u64::try_from(len).ok(),
                })?;
                bytes.resize(len, 0);
                journal.read_at(start, &mut bytes)?;
                Ok(bytes)
            }
        }
    }

    #[implements("FR-126-AC-34")]
    fn frontier<S, T, F, R>(
        &mut self,
        count: usize,
        graph: &RetainedGraph<S, T, F, R>,
        width: usize,
    ) -> Result<Vec<StateKey>, SpillStorageError> {
        (0..count)
            .map(|i| {
                let key = self.read_key(self.handle(i)?, width)?;
                Ok(StateKey::from_canonical_bytes(key))
            })
            .collect()
    }
}

#[cfg(test)]
mod tests;
