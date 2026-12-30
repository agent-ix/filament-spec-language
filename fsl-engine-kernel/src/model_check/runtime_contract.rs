// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared exact discovery and row-product interfaces (FR-1097-AC-8, -11).

use std::borrow::Borrow;
use std::hash::Hash;

use fsl_eval::simulation::model::native_ir::NativeRank;
use fsl_eval::simulation::model::{ModelRowId, NativeCandidateOriginDelta};
use fsl_eval::simulation::runtime_contract::{ActionOccurrence, ObservationContext, StepRef};
use fsl_eval::simulation::Permutation;
use ix_trace_rs::implements;
use thiserror::Error;

use super::graph::ProductStateId;

/// Stable root position used to select a first predecessor.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RootOrdinal(pub u64);

/// Stable identity of the first transition that discovered a product state.
#[derive(Clone, Debug)]
pub enum Predecessor {
    /// The state was admitted as an initial root.
    Root(RootOrdinal),
    /// The state was admitted from one canonical parent candidate.
    Step {
        /// Parent product state.
        parent: ProductStateId,
        /// Candidate occurrence in canonical enumeration order.
        occurrence: ActionOccurrence,
        /// Selected choice within that occurrence.
        choice: NativeRank,
        /// Canonical origin delta retained for witness reconstruction.
        origin_delta: Option<std::sync::Arc<NativeCandidateOriginDelta>>,
        /// Optional symmetry permutation applied to the edge.
        permutation: Option<Permutation>,
    },
}

/// Outcome of an exact insertion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Insertion {
    /// A new state and its first predecessor were published atomically.
    New(ProductStateId),
    /// The exact state already existed; its predecessor was left unchanged.
    Existing(ProductStateId),
}

/// Stable code for one discovery-store failure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StoreErrorCode {
    /// A store buffer could not be grown.
    Allocation,
    /// The configured retained-state bound was reached.
    Bound,
    /// The next stable identifier cannot be represented.
    IdOverflow,
    /// A spill-backed read failed.
    Read,
    /// The requested product state identifier does not exist.
    UnknownId,
}

/// Typed discovery-store failure envelope.
#[derive(Clone, Copy, Debug, Error, Eq, PartialEq)]
#[error("discovery store failure: {code:?}")]
pub struct StoreError {
    /// Stable failure classification.
    pub code: StoreErrorCode,
}

impl StoreError {
    /// Construct a typed store failure.
    #[must_use]
    pub const fn new(code: StoreErrorCode) -> Self {
        Self { code }
    }
}

/// Exact discovery storage contract, including fallible spill-aware borrows.
///
/// Implementations use a digest only to shortlist candidates; complete exact
/// key equality decides identity. Insertions publish one immutable first
/// predecessor, duplicate keys keep that predecessor, and visits use stable
/// discovery order independent of the membership index.
pub trait StateStore<K> {
    /// Find a state by borrowing its complete exact key.
    #[implements("FR-1097-AC-8")]
    fn lookup<Q>(&self, key: &Q) -> Result<Option<ProductStateId>, StoreError>
    where
        K: Borrow<Q>,
        Q: Eq + Hash + ?Sized;

    /// Publish a new state and first predecessor, or retain the existing one.
    #[implements("FR-1097-AC-8")]
    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError>;

    /// Borrow a retained key for one visitor, including spill storage.
    #[implements("FR-1097-AC-8")]
    fn with_key<R>(&self, id: ProductStateId, visit: impl FnOnce(&K) -> R)
        -> Result<R, StoreError>;

    /// Borrow the immutable first predecessor for one visitor.
    #[implements("FR-1097-AC-8")]
    fn with_predecessor<R>(
        &self,
        id: ProductStateId,
        visit: impl FnOnce(&Predecessor) -> R,
    ) -> Result<R, StoreError>;

    /// Visit keys and predecessors in stable discovery order.
    #[implements("FR-1097-AC-8")]
    fn visit(
        &self,
        visit: impl FnMut(ProductStateId, &K, &Predecessor) -> Result<(), StoreError>,
    ) -> Result<(), StoreError>;
}

/// Worker-owned scratch for advancing one property product.
#[derive(Debug, Default)]
pub struct ProductScratch {
    bytes: Vec<u8>,
}

impl ProductScratch {
    /// Borrow the product's temporary encoding buffer.
    #[must_use]
    pub fn bytes(&mut self) -> &mut Vec<u8> {
        &mut self.bytes
    }
}

/// A state identity combining a retained model row and property state.
pub type Position<P> = super::product::ProductState<ModelRowId, P>;

/// Receives ordered property states, including a successful zero-state result.
pub trait ProductPositionSink<P, E> {
    /// Publish one property state in canonical product order.
    #[implements("FR-1097-AC-11")]
    fn emit(&mut self, state: P) -> Result<(), E>;
}

/// Property product that advances from the actual borrowed model step.
pub trait RowProduct: Send + Sync {
    /// Complete property state included in product identity.
    type State: Eq + Hash + Send + Sync;
    /// Typed failure that preserves the consumer's semantic outcome.
    type Error: std::error::Error + Send + Sync + 'static;

    /// Emit zero or more initial property states for a borrowed root.
    #[implements("FR-1097-AC-11")]
    fn initial<S: ProductPositionSink<Self::State, Self::Error>>(
        &self,
        root: fsl_eval::simulation::runtime_contract::Observation<'_>,
        context: &ObservationContext<'_>,
        scratch: &mut ProductScratch,
        sink: &mut S,
    ) -> Result<(), Self::Error>;

    /// Advance and emit zero or more successor property states in order.
    #[implements("FR-1097-AC-11")]
    fn advance<S: ProductPositionSink<Self::State, Self::Error>>(
        &self,
        state: &Self::State,
        step: StepRef<'_>,
        context: &ObservationContext<'_>,
        scratch: &mut ProductScratch,
        sink: &mut S,
    ) -> Result<(), Self::Error>;
}

#[cfg(test)]
mod compile_controls {
    use super::*;
    use std::marker::PhantomData;

    struct Store<K>(PhantomData<K>);

    impl<K> StateStore<K> for Store<K> {
        fn lookup<Q>(&self, _key: &Q) -> Result<Option<ProductStateId>, StoreError>
        where
            K: Borrow<Q>,
            Q: Eq + Hash + ?Sized,
        {
            Ok(None)
        }

        fn insert(&mut self, _key: K, _predecessor: Predecessor) -> Result<Insertion, StoreError> {
            Err(StoreError::new(StoreErrorCode::Bound))
        }

        fn with_key<R>(
            &self,
            _id: ProductStateId,
            _visit: impl FnOnce(&K) -> R,
        ) -> Result<R, StoreError> {
            Err(StoreError::new(StoreErrorCode::UnknownId))
        }

        fn with_predecessor<R>(
            &self,
            _id: ProductStateId,
            _visit: impl FnOnce(&Predecessor) -> R,
        ) -> Result<R, StoreError> {
            Err(StoreError::new(StoreErrorCode::UnknownId))
        }

        fn visit(
            &self,
            _visit: impl FnMut(ProductStateId, &K, &Predecessor) -> Result<(), StoreError>,
        ) -> Result<(), StoreError> {
            Ok(())
        }
    }

    macro_rules! specialist {
        ($name:ident, $state:ty) => {
            struct $name;
            impl RowProduct for $name {
                type State = $state;
                type Error = std::convert::Infallible;

                fn initial<S: ProductPositionSink<Self::State, Self::Error>>(
                    &self,
                    _root: fsl_eval::simulation::runtime_contract::Observation<'_>,
                    _context: &ObservationContext<'_>,
                    _scratch: &mut ProductScratch,
                    _sink: &mut S,
                ) -> Result<(), Self::Error> {
                    Ok(())
                }

                fn advance<S: ProductPositionSink<Self::State, Self::Error>>(
                    &self,
                    _state: &Self::State,
                    _step: StepRef<'_>,
                    _context: &ObservationContext<'_>,
                    _scratch: &mut ProductScratch,
                    _sink: &mut S,
                ) -> Result<(), Self::Error> {
                    Ok(())
                }
            }
        };
    }

    specialist!(TemporalProduct, (u64, Vec<u8>, u32));
    specialist!(HyperProduct, (Vec<ModelRowId>, Vec<u32>, Vec<u8>));
    specialist!(RefinementProduct, (ModelRowId, ModelRowId, Vec<u8>));
    specialist!(ProbabilityProduct, (u64, u32, Vec<u8>));
    specialist!(TimedProduct, (u64, Vec<u8>, Vec<u32>));
    specialist!(ZoneProduct, (u64, Vec<u8>, Vec<u32>));
    specialist!(HybridProduct, (u64, Vec<u8>, Vec<u32>));
    specialist!(ProofProduct, (u64, Vec<u8>));
    specialist!(ProtocolProduct, (u64, Vec<u8>, Vec<u32>));
    specialist!(SamplingProduct, (u64, Vec<u8>));
    specialist!(PlanningProduct, (u64, Vec<u8>, Vec<u32>));
    specialist!(SymbolicProduct, (u64, Vec<u8>));

    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn assert_specialist_contracts() {
        fn store_accepted<S: StateStore<Vec<u8>>>() {}
        store_accepted::<Store<Vec<u8>>>();
        fn accepted<P: RowProduct>() {}
        accepted::<TemporalProduct>();
        accepted::<HyperProduct>();
        accepted::<RefinementProduct>();
        accepted::<ProbabilityProduct>();
        accepted::<TimedProduct>();
        accepted::<ZoneProduct>();
        accepted::<HybridProduct>();
        accepted::<ProofProduct>();
        accepted::<ProtocolProduct>();
        accepted::<SamplingProduct>();
        accepted::<PlanningProduct>();
        accepted::<SymbolicProduct>();
    }
}
