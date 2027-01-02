// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generic FIFO driver for ordinary breadth-first product discovery.

use ix_trace_rs::implements;

/// A C2 owner that exposes its existing queue to the shared ordered driver.
pub trait DiscoveryFrontier {
    /// Owner-scoped identity of one queued product position.
    type Id: Copy;
    /// Error returned by the C2 queue owner.
    type Error;

    /// First unfinished parent in discovery order.
    fn next_parent(&mut self) -> Result<Option<Self::Id>, Self::Error>;
    /// Commit a completed parent only after its findings are settled.
    fn finish_parent(&mut self, parent: Self::Id) -> Result<(), Self::Error>;
}

/// Consumer logic driven by the single shared C2 FIFO.
pub trait OrderedProducer<Eval> {
    /// The same C2 frontier used for root and successor publication.
    type Frontier: DiscoveryFrontier;
    /// Failure reported by the producer or its C2 store.
    type Error;

    /// Admit the complete root prefix. A false result ends discovery.
    fn admit_roots(&mut self, eval: &mut Eval) -> Result<bool, Self::Error>;
    /// Access the same C2 queue used for publication.
    fn frontier(&mut self) -> &mut Self::Frontier;
    /// Publish one parent in order. Return true only when the FIFO may advance.
    fn publish_parent(
        &mut self,
        parent: <Self::Frontier as DiscoveryFrontier>::Id,
        eval: &mut Eval,
    ) -> Result<bool, Self::Error>;
    /// Map a C2 frontier error into the producer's error type.
    fn store_error(error: <Self::Frontier as DiscoveryFrontier>::Error) -> Self::Error;
}

/// Admit the complete root prefix, then drive publication from the shared C2
/// queue. Only a completed parent advances that queue.
///
/// # Errors
/// Propagates failures from the producer or its C2 frontier.
#[implements("FR-1097-AC-26", "FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
pub fn explore<P, Eval>(producer: &mut P, eval: &mut Eval) -> Result<(), P::Error>
where
    P: OrderedProducer<Eval>,
{
    if !producer.admit_roots(eval)? {
        return Ok(());
    }
    while let Some(parent) = producer.frontier().next_parent().map_err(P::store_error)? {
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

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::collections::VecDeque;

    #[derive(Default)]
    struct TestFrontier(VecDeque<u8>);

    impl DiscoveryFrontier for TestFrontier {
        type Id = u8;
        type Error = ();

        fn next_parent(&mut self) -> Result<Option<Self::Id>, Self::Error> {
            Ok(self.0.front().copied())
        }

        fn finish_parent(&mut self, parent: Self::Id) -> Result<(), Self::Error> {
            if self.0.pop_front() == Some(parent) {
                Ok(())
            } else {
                Err(())
            }
        }
    }

    #[derive(Default)]
    struct TestProducer {
        frontier: TestFrontier,
        expanded: Vec<u8>,
    }

    impl OrderedProducer<()> for TestProducer {
        type Frontier = TestFrontier;
        type Error = ();

        fn admit_roots(&mut self, _: &mut ()) -> Result<bool, Self::Error> {
            self.frontier.0.extend([3, 1, 2]);
            Ok(true)
        }

        fn frontier(&mut self) -> &mut Self::Frontier {
            &mut self.frontier
        }

        fn publish_parent(&mut self, parent: u8, _: &mut ()) -> Result<bool, Self::Error> {
            self.expanded.push(parent);
            Ok(true)
        }

        fn store_error(_: <Self::Frontier as DiscoveryFrontier>::Error) -> Self::Error {}
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-26", "FR-126-AC-26")]
    fn shared_runner_finishes_each_admitted_parent_in_fifo_order() {
        let mut producer = TestProducer::default();
        explore(&mut producer, &mut ()).unwrap();
        assert_eq!(producer.expanded, [3, 1, 2]);
        assert!(producer.frontier.0.is_empty());
    }
}
