// SPDX-License-Identifier: AGPL-3.0-or-later
//! FIFO positions in the shared discovery store (FR-1097-AC-8, FR-126-AC-26).

use fsl_engine_kernel::model_check::runtime_contract::{
    DiscoveryFrontier, StoreError, StoreProductStateId,
};
use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;

/// Producer operations driven by the shared ordered C2 frontier.
pub trait OrderedProducer {
    /// The producer's run-local C2 queue.
    type Frontier: DiscoveryFrontier;
    /// Failure reported by the producer or its C2 store.
    type Error;

    /// Admit the complete root prefix. A false result ends discovery.
    fn admit_roots(&mut self, eval: &mut EvalContext<'_>) -> Result<bool, Self::Error>;
    /// Access the same C2 queue used for publication.
    fn frontier(&mut self) -> &mut Self::Frontier;
    /// Publish one parent in order. Return true only when the FIFO may advance.
    fn publish_parent(
        &mut self,
        parent: StoreProductStateId,
        eval: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Error>;
    /// Map a frontier error into the producer's error type.
    fn store_error(error: StoreError) -> Self::Error;
}

/// Admit the complete root prefix, then direct publication from the shared C2
/// queue. Only a completed parent advances that queue.
///
/// # Errors
/// Propagates failures from the producer or its C2 frontier.
#[implements("FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
pub fn explore<P: OrderedProducer>(
    producer: &mut P,
    eval: &mut EvalContext<'_>,
) -> Result<(), P::Error> {
    if !producer.admit_roots(eval)? {
        return Ok(());
    }
    while let Some(parent) = producer.frontier().next_parent().map_err(P::store_error)? {
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::OrderedParent(parent.index()),
        );
        if !producer.publish_parent(parent, eval)? {
            break;
        }
        producer
            .frontier()
            .finish_parent(parent)
            .map_err(P::store_error)?;
    }
    Ok(())
}

/// One published state awaiting expansion at its first discovery depth.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct PendingState {
    pub(super) id: StoreProductStateId,
    pub(super) depth: usize,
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
        store.start_queue(None);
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
        assert_eq!(store.next_parent().unwrap(), Some(first));
        assert!(store.finish_parent(second).is_err());
        assert_eq!(store.next_parent().unwrap(), Some(first));
        store.finish_parent(first).unwrap();
        assert_eq!(store.next_parent().unwrap(), Some(second));
        store.finish_parent(second).unwrap();
        assert_eq!(store.next_parent().unwrap(), None);
    }
}
