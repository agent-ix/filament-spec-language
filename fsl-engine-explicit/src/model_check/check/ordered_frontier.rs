// SPDX-License-Identifier: AGPL-3.0-or-later
//! FIFO publication over the shared discovery store (FR-1097-AC-8, FR-126-AC-26).

use std::borrow::Borrow;
use std::collections::{TryReserveError, VecDeque};
use std::hash::Hash;

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, StateStore, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::simulation::runtime_contract::StepRef;
use fsl_eval_kernel::row_view::RowRef;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;
use thiserror::Error;

use super::widen;

/// One published state awaiting expansion at its first discovery depth.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PendingState {
    pub(super) id: StoreProductStateId,
    pub(super) depth: usize,
}

/// Why ordered publication could not admit a candidate.
#[derive(Debug, Error)]
pub(super) enum FrontierError {
    #[error(transparent)]
    Store(#[from] StoreError),
    #[error("the maximum number of discovered states was reached")]
    Stopped(StopRecord),
    #[error("could not reserve a pending state: {0}")]
    QueueAllocation(#[from] TryReserveError),
    #[error("the initial stream is already complete")]
    RootsClosed,
    #[error("the initial stream must complete before parent expansion")]
    RootsOpen,
    #[error("the previous parent has not completed")]
    ParentActive,
    #[error("the supplied parent is not the active visit")]
    WrongParent,
}

/// One serial frontier. A depth boundary is kept once per level rather than
/// in each queued state. Roots are admitted before entering the first level.
pub(super) struct OrderedFrontier<K> {
    store: ExactStateStore<K>,
    pending: VecDeque<StoreProductStateId>,
    depth: usize,
    remaining: usize,
    roots_complete: bool,
    active: Option<PendingState>,
}

impl<K: Borrow<[u8]> + Eq + Hash> OrderedFrontier<K> {
    #[cfg(test)]
    pub(super) fn new(max_states: usize) -> Self {
        Self::with_store(ExactStateStore::new(max_states))
    }

    pub(super) fn for_relation(
        max_states: usize,
        relation: fsl_eval::simulation::runtime_contract::BorrowedRelationKey,
    ) -> Self {
        Self::with_store(ExactStateStore::for_relation(max_states, relation))
    }

    fn with_store(store: ExactStateStore<K>) -> Self {
        Self {
            store,
            pending: VecDeque::new(),
            depth: 0,
            remaining: 0,
            roots_complete: false,
            active: None,
        }
    }

    /// Consume one projected root from the original ordered root stream.
    #[implements("FR-126-AC-26")]
    pub(super) fn admit_root(
        &mut self,
        bytes: &[u8],
        retain: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, FrontierError> {
        if self.roots_complete {
            return Err(FrontierError::RootsClosed);
        }
        self.reserve_if_new(bytes)?;
        let result = self.store.discover_root(bytes, retain);
        let insertion = self.publish(result);
        if matches!(&insertion, Ok(Insertion::New(_))) {
            self.remaining += 1;
        }
        insertion
    }

    /// The source root stream is exhausted. All distinct roots are queued at
    /// depth zero before the first parent can expand.
    #[implements("FR-126-AC-26")]
    pub(super) fn finish_roots(&mut self) {
        self.roots_complete = true;
    }

    /// Admit a checked step from a state previously removed from this frontier.
    #[implements("FR-1097-AC-8", "FR-126-AC-26")]
    pub(super) fn admit_step(
        &mut self,
        parent: PendingState,
        parent_row: RowRef<'_>,
        step: StepRef<'_>,
        retain: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, FrontierError> {
        if self.active != Some(parent) {
            return Err(FrontierError::WrongParent);
        }
        self.reserve_if_new(step.post_state().bytes())?;
        let result = self
            .store
            .discover_step(parent.id, parent_row, step, retain);
        self.publish(result)
    }

    fn reserve_if_new(&mut self, key: &[u8]) -> Result<(), FrontierError> {
        // Publication must leave enough room to enqueue without allocation.
        // A duplicate must not be refused just because the queue is full.
        if self.pending.len() == self.pending.capacity()
            && self.store.len() < self.store.max_states()
            && self.store.lookup(key)?.is_none()
        {
            self.pending.try_reserve(1)?;
        }
        Ok(())
    }

    fn publish(
        &mut self,
        result: Result<Insertion, StoreError>,
    ) -> Result<Insertion, FrontierError> {
        let insertion = result.map_err(|error| match error.code {
            StoreErrorCode::Bound => FrontierError::Stopped(
                ModelCheckLimit::MaxStates.stop_record(widen(self.store.max_states()), None),
            ),
            _ => FrontierError::Store(error),
        })?;
        if let Insertion::New(id) = insertion {
            self.pending.push_back(id);
        }
        Ok(insertion)
    }

    /// Issue the next parent only after the original root stream and the
    /// preceding parent visit have completed.
    #[implements("FR-1097-AC-9")]
    pub(super) fn begin_parent(&mut self) -> Result<Option<PendingState>, FrontierError> {
        if !self.roots_complete {
            return Err(FrontierError::RootsOpen);
        }
        if self.active.is_some() {
            return Err(FrontierError::ParentActive);
        }
        if self.remaining == 0 && !self.pending.is_empty() {
            self.remaining = self.pending.len();
            self.depth += 1;
        }
        let Some(id) = self.pending.pop_front() else {
            return Ok(None);
        };
        self.remaining -= 1;
        let parent = PendingState {
            id,
            depth: self.depth,
        };
        self.active = Some(parent);
        Ok(Some(parent))
    }

    /// Complete the current parent after its producer finishes normally.
    #[implements("FR-1097-AC-9")]
    pub(super) fn finish_parent(&mut self, parent: PendingState) -> Result<(), FrontierError> {
        if self.active != Some(parent) {
            return Err(FrontierError::WrongParent);
        }
        self.active = None;
        Ok(())
    }

    pub(super) fn discovered(&self) -> usize {
        self.store.len()
    }

    pub(super) fn pending_occupancy(&self) -> (usize, usize) {
        (self.pending.len(), self.pending.capacity())
    }

    pub(super) fn store(&self) -> &ExactStateStore<K> {
        &self.store
    }

    /// Transfer retained history without keeping the pending queue alive.
    pub(super) fn into_store(self) -> ExactStateStore<K> {
        self.store
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::runtime_contract::RootOrdinal;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-26")]
    fn roots_keep_first_ordinal_and_failed_retention_does_not_queue() {
        let mut frontier = OrderedFrontier::<Box<[u8]>>::new(2);
        let Insertion::New(first) = frontier
            .admit_root(b"a", || Ok(Box::from(&b"a"[..])))
            .unwrap()
        else {
            panic!("first root must publish");
        };
        assert_eq!(
            frontier
                .admit_root(b"a", || panic!("duplicate root is borrowed"))
                .unwrap(),
            Insertion::Existing(first)
        );
        let failed = StoreError::new(StoreErrorCode::Allocation);
        assert!(matches!(
            frontier.admit_root(b"b", || Err(failed)),
            Err(FrontierError::Store(error)) if error == failed
        ));
        let Insertion::New(second) = frontier
            .admit_root(b"b", || Ok(Box::from(&b"b"[..])))
            .unwrap()
        else {
            panic!("second distinct root must publish");
        };
        assert_eq!(
            frontier
                .store()
                .with_predecessor(second, |p| p.root_ordinal())
                .unwrap(),
            Some(RootOrdinal(2))
        );
        assert!(matches!(
            frontier.begin_parent(),
            Err(FrontierError::RootsOpen)
        ));
        frontier.finish_roots();
        assert!(matches!(
            frontier.admit_root(b"a", || panic!("root admission is closed")),
            Err(FrontierError::RootsClosed)
        ));
        let first = PendingState {
            id: first,
            depth: 0,
        };
        let second = PendingState {
            id: second,
            depth: 0,
        };
        assert_eq!(frontier.begin_parent().unwrap(), Some(first));
        assert!(matches!(
            frontier.begin_parent(),
            Err(FrontierError::ParentActive)
        ));
        assert!(matches!(
            frontier.finish_parent(second),
            Err(FrontierError::WrongParent)
        ));
        frontier.finish_parent(first).unwrap();
        assert_eq!(frontier.begin_parent().unwrap(), Some(second));
        frontier.finish_parent(second).unwrap();
        assert_eq!(frontier.begin_parent().unwrap(), None);
    }
}
