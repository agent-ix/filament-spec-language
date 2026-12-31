// SPDX-License-Identifier: AGPL-3.0-or-later
//! FIFO positions in the shared discovery store (FR-1097-AC-8, FR-126-AC-26).

use fsl_engine_kernel::model_check::runtime_contract::{StoreError, StoreProductStateId};
use ix_trace_rs::implements;

/// One published state awaiting expansion at its first discovery depth.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PendingState {
    pub(super) id: StoreProductStateId,
    pub(super) depth: usize,
}

/// Cursor over the C2 publication order. The store owns every ID and
/// predecessor. Only the current level boundary is tracked here.
#[derive(Default)]
pub(super) struct OrderedFrontier {
    next: usize,
    depth: usize,
    level_end: usize,
}

impl OrderedFrontier {
    pub(super) fn after_roots(count: usize) -> Self {
        Self {
            level_end: count,
            ..Self::default()
        }
    }

    #[implements("FR-126-AC-26")]
    pub(super) fn next_parent(
        &mut self,
        count: usize,
        id_at: impl FnOnce(usize) -> Result<StoreProductStateId, StoreError>,
    ) -> Result<Option<PendingState>, StoreError> {
        if self.next == count {
            return Ok(None);
        }
        let id = id_at(self.next)?;
        if self.next == self.level_end {
            self.level_end = count;
            self.depth += 1;
        }
        self.next += 1;
        Ok(Some(PendingState {
            id,
            depth: self.depth,
        }))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::runtime_contract::{Insertion, RootOrdinal, StateStore};
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-26")]
    fn roots_keep_first_ordinal_and_failed_retention_does_not_queue() {
        let mut store = ExactStateStore::<[u8; 1]>::new(2);
        let Insertion::New(first) = store.discover_root(b"a".as_slice(), || Ok(*b"a")).unwrap()
        else {
            panic!("first root must publish");
        };
        assert_eq!(
            store
                .discover_root(b"a".as_slice(), || panic!("duplicate root is borrowed"))
                .unwrap(),
            Insertion::Existing(first)
        );
        let failed = StoreError::allocation(1);
        assert_eq!(
            store.discover_root(b"b".as_slice(), || Err(failed)),
            Err(failed)
        );
        let Insertion::New(second) = store.discover_root(b"b".as_slice(), || Ok(*b"b")).unwrap()
        else {
            panic!("second distinct root must publish");
        };
        assert_eq!(
            StateStore::with_predecessor(&store, second, |p| p.root_ordinal()).unwrap(),
            Some(RootOrdinal(2))
        );
        let mut frontier = OrderedFrontier::after_roots(store.len());
        let mut next = || {
            frontier
                .next_parent(store.len(), |index| store.id_at(index))
                .unwrap()
        };
        assert_eq!(
            next(),
            Some(PendingState {
                id: first,
                depth: 0
            })
        );
        assert_eq!(
            next(),
            Some(PendingState {
                id: second,
                depth: 0
            })
        );
        assert_eq!(next(), None);
    }
}
