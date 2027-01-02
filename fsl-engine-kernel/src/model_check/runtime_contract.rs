// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared exact discovery and row-product interfaces (FR-1097-AC-8, -11).

use super::store::{ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView};
use std::hash::Hash;

use fsl_eval::simulation::model::native_ir::NativeRank;
use fsl_eval::simulation::model::{ModelRowId, NativeCandidateOriginDelta};
use fsl_eval::simulation::runtime_contract::{ActionOccurrence, ObservationContext, StepRef};
use fsl_eval::simulation::Permutation;
use fsl_eval_kernel::exact_key_index::ExactKeyStorageFailure;
use ix_trace_rs::implements;
use thiserror::Error;

/// Execution paths observed from the route that actually ran.
///
/// This value records dispatch evidence. It must be supplied by the producer
/// that observed execution and must not be inferred from the selected backend.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExecutedRouteClass {
    /// Every observed operation used general execution.
    General,
    /// Every observed operation used compiled execution.
    Compiled,
    /// The observed execution used both general and compiled paths.
    Mixed,
}

pub use fsl_eval::temporal::{CompleteLoopObservation, ZeroCountProtocolAdmission};

/// Opaque handle issued by one state store.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StoreProductStateId {
    owner: u64,
    index: usize,
}

static NEXT_STORE_OWNER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);

pub(super) fn next_store_owner() -> u64 {
    NEXT_STORE_OWNER.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
}

impl StoreProductStateId {
    pub(super) const fn new(owner: u64, index: usize) -> Self {
        Self { owner, index }
    }

    pub(super) const fn owner(self) -> u64 {
        self.owner
    }

    /// Zero-based position within the owning store.
    pub const fn index(self) -> usize {
        self.index
    }
}

/// Stable root position used to select a first predecessor.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RootOrdinal(pub u64);

/// Stable identity of the first transition that discovered a product state.
/// Its fields are private: the discovery owner creates roots and steps whose
/// parent is checked against the same store before publication.
#[derive(Debug)]
pub struct Predecessor {
    pub(super) owner: u64,
    pub(super) record: PredecessorRecord,
    pub(super) details: Option<PredecessorDetails>,
}

#[derive(Clone, Debug)]
pub(super) enum PredecessorRecord {
    Root(RootOrdinal),
    GeneralStep {
        parent: usize,
        occurrence: fsl_eval::simulation::runtime_contract::RetainedGeneralOccurrence,
    },
    Step {
        parent: usize,
        /// Index into the producer's typed action sidecar. The exact action
        /// remains owned by the consumer; C2 retains its first-action link.
        action: Option<usize>,
    },
    RetainedStep {
        parent: usize,
        occurrence: usize,
        choice: Option<u128>,
    },
}

#[derive(Clone, Debug)]
pub(super) struct PredecessorDetails {
    pub occurrence: ActionOccurrence,
    pub choice: NativeRank,
    pub origin_delta: Option<std::sync::Arc<NativeCandidateOriginDelta>>,
    pub permutation: Option<Permutation>,
}

impl Predecessor {
    pub(crate) fn owner(&self) -> u64 {
        self.owner
    }
    pub(super) fn record(&self) -> &PredecessorRecord {
        &self.record
    }
}

/// Borrowed view of a compact first-predecessor record and its optional sparse sidecar.
#[derive(Clone, Copy, Debug)]
pub struct PredecessorView<'a> {
    pub(super) owner: u64,
    pub(super) record: &'a PredecessorRecord,
    pub(super) details: Option<&'a PredecessorDetails>,
}

impl PredecessorView<'_> {
    /// Parent state in this same store for a non-root state.
    pub fn parent(&self) -> Option<StoreProductStateId> {
        match self.record {
            PredecessorRecord::Root(_) => None,
            PredecessorRecord::GeneralStep { parent, .. }
            | PredecessorRecord::Step { parent, .. }
            | PredecessorRecord::RetainedStep { parent, .. } => {
                Some(StoreProductStateId::new(self.owner, *parent))
            }
        }
    }

    /// Root stream position when this state was an initial state.
    pub fn root_ordinal(&self) -> Option<RootOrdinal> {
        match self.record {
            PredecessorRecord::Root(ordinal) => Some(*ordinal),
            PredecessorRecord::GeneralStep { .. }
            | PredecessorRecord::Step { .. }
            | PredecessorRecord::RetainedStep { .. } => None,
        }
    }

    /// Index of the consumer-owned typed action sidecar for the first
    /// discovering step, when that producer retains an action identity.
    pub fn action_index(&self) -> Option<usize> {
        match self.record {
            PredecessorRecord::Step { action, .. } => *action,
            PredecessorRecord::Root(_)
            | PredecessorRecord::GeneralStep { .. }
            | PredecessorRecord::RetainedStep { .. } => None,
        }
    }

    /// Compact first-discovery edge, with exceptional witness data borrowed
    /// from the store's separate sidecar.
    pub fn step(&self) -> Option<PredecessorStep<'_>> {
        let (parent, occurrence, choice, details) = match self.record {
            PredecessorRecord::Root(_) => return None,
            PredecessorRecord::GeneralStep { parent, occurrence } => {
                (*parent, occurrence.occurrence(), NativeRank::Absent, None)
            }
            PredecessorRecord::Step { parent, .. } => {
                let details = self.details?;
                (*parent, details.occurrence, details.choice, Some(details))
            }
            PredecessorRecord::RetainedStep { .. } => return None,
        };
        Some(PredecessorStep {
            parent: StoreProductStateId::new(self.owner, parent),
            occurrence,
            choice,
            origin_delta: details.and_then(|details| details.origin_delta.as_deref()),
            permutation: details.and_then(|details| details.permutation.as_ref()),
        })
    }

    /// Generic retained-graph first predecessor, keyed to one ordered
    /// expansion occurrence and its optional selected choice.
    pub fn retained_step(&self) -> Option<RetainedPredecessorStep> {
        let PredecessorRecord::RetainedStep {
            parent,
            occurrence,
            choice,
        } = self.record
        else {
            return None;
        };
        Some(RetainedPredecessorStep {
            parent: StoreProductStateId::new(self.owner, *parent),
            occurrence: *occurrence,
            choice: *choice,
        })
    }
}

/// Compact generic retained-graph first-predecessor data.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RetainedPredecessorStep {
    /// Already-published parent in the same store.
    pub parent: StoreProductStateId,
    /// Exact position in the producer's ordered expansion.
    pub occurrence: usize,
    /// Explicitly absent unless the producer selected a choice.
    pub choice: Option<u128>,
}

/// Borrowed description of a state’s first-discovery edge.
#[derive(Clone, Copy, Debug)]
pub struct PredecessorStep<'a> {
    /// Already-published parent in the same discovery store.
    pub parent: StoreProductStateId,
    /// Canonical action occurrence.
    pub occurrence: ActionOccurrence,
    /// Selected choice within the action occurrence.
    pub choice: NativeRank,
    /// Exceptional origin evidence, when this transition supplied it.
    pub origin_delta: Option<&'a NativeCandidateOriginDelta>,
    /// Exceptional symmetry mapping, when one was applied.
    pub permutation: Option<&'a Permutation>,
}

/// Outcome of an exact insertion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Insertion {
    /// A new state and its first predecessor were published atomically.
    New(StoreProductStateId),
    /// The exact state already existed; its predecessor was left unchanged.
    Existing(StoreProductStateId),
}

/// Result of checked discovery from one producer-issued successful step.
#[derive(Debug)]
pub enum CheckedStepDiscovery<T> {
    /// The exact projected successor was already published by this store.
    Existing(StoreProductStateId),
    /// The exact projected successor and its first predecessor were published.
    New(StoreProductStateId, T),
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
    /// A spill-backed retained-key write failed.
    Write,
    /// A lazy key builder returned a key different from its borrowed probe.
    KeyMismatch,
    /// The requested product state identifier does not exist.
    UnknownId,
    /// Publication was cancelled after staging and before its visible commit.
    Cancelled,
}

/// Typed discovery-store failure envelope.
#[derive(Clone, Copy, Debug, Error, Eq, PartialEq)]
#[error("discovery store failure: {code:?}")]
pub struct StoreError {
    /// Stable failure classification.
    pub code: StoreErrorCode,
    /// Minimum additional bytes requested when allocation failed, if known.
    pub requested_bytes: Option<usize>,
    /// Original spill store and operation when the backend returned a structured failure.
    pub storage: Option<ExactKeyStorageFailure>,
}

impl StoreError {
    /// Construct a typed store failure.
    #[must_use]
    pub const fn new(code: StoreErrorCode) -> Self {
        Self {
            code,
            requested_bytes: None,
            storage: None,
        }
    }

    /// Construct an allocation failure with its known minimum request.
    #[must_use]
    pub const fn allocation(requested_bytes: usize) -> Self {
        Self {
            code: StoreErrorCode::Allocation,
            requested_bytes: Some(requested_bytes),
            storage: None,
        }
    }

    /// Preserve one exact backend storage cause through the C2 boundary.
    #[must_use]
    pub fn storage(failure: ExactKeyStorageFailure) -> Self {
        let code = if matches!(failure.operation, "write" | "flush" | "close") {
            StoreErrorCode::Write
        } else if failure.category == "allocation" {
            StoreErrorCode::Allocation
        } else {
            StoreErrorCode::Read
        };
        Self {
            code,
            requested_bytes: if failure.category == "allocation" {
                failure
                    .requested_bytes
                    .map(|bytes| usize::try_from(bytes).unwrap_or(usize::MAX))
            } else {
                None
            },
            storage: Some(failure),
        }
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
    fn lookup<Q>(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError>
    where
        Q: ExactKeyFingerprint + ExactKeyView + ?Sized;

    /// Publish a new state and first predecessor, or retain the existing one.
    #[implements("FR-1097-AC-8")]
    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError>;

    /// Visit retained key bytes through bounded backend loans, including spill storage.
    #[implements("FR-1097-AC-8")]
    fn visit_key(
        &self,
        id: StoreProductStateId,
        visit: impl FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    ) -> Result<(), StoreError>;

    /// Borrow the immutable first predecessor for one visitor.
    #[implements("FR-1097-AC-8")]
    fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError>;

    /// Visit first predecessors in stable discovery order.
    #[implements("FR-1097-AC-8")]
    fn visit(
        &self,
        visit: impl FnMut(StoreProductStateId, &PredecessorView<'_>) -> Result<(), StoreError>,
    ) -> Result<(), StoreError>;
}

/// Exact discovery from a borrowed candidate. Retention runs once on a miss,
/// under the same store owner as lookup and publication.
pub trait CandidateDiscovery<K, Q: ExactKeyFingerprint + ExactKeyView + ?Sized>:
    StateStore<K>
{
    /// Reject a foreign parent or an inconsistent retained key before publication.
    #[implements("FR-1097-AC-8")]
    fn discover(
        &mut self,
        key: &Q,
        retain: impl FnOnce() -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError>;

    /// Use the same exact index for a complete borrowed query. Only a model-only
    /// store may use NativeKeyProjection directly. Products include their residual.
    #[implements("FR-1097-AC-8")]
    fn lookup_projection(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError>;

    /// Discover one producer-issued successful step against a streamed exact store.
    /// The parent and candidate projection checks run before retention; duplicates
    /// preserve the original first predecessor.
    #[implements("FR-1097-AC-8")]
    fn discover_checked_step<ParentKey, T>(
        &mut self,
        parent: StoreProductStateId,
        parent_key: &ParentKey,
        candidate: &Q,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: StepRef<'_>,
        parent_names_row: impl FnOnce(
            &ParentKey,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, StoreError>,
        candidate_names_row: impl FnOnce(
            &Q,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, StoreError>,
        retain: impl FnOnce(&Self, StoreProductStateId) -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, StoreError>
    where
        K: ExactKeyFingerprint + ExactKeyView,
        ParentKey: ExactKeyView + ?Sized;
}

/// Ordered edge retention is optional for products that only need discovery.
pub trait OrderedEdges<E> {
    /// Both endpoints must have been published by this store. Preserve duplicates.
    fn append_edge(
        &mut self,
        source: StoreProductStateId,
        target: StoreProductStateId,
        edge: E,
    ) -> Result<(), StoreError>;
    /// Visit in the original edge order, including self-loops.
    fn visit_outgoing(
        &self,
        source: StoreProductStateId,
        visit: impl FnMut(StoreProductStateId, &E) -> Result<(), StoreError>,
    ) -> Result<(), StoreError>;
}

/// Worker-owned scratch for advancing one property product.
pub use fsl_eval::simulation::runtime_contract::ExpansionScratch as ProductScratch;

/// A state identity combining a retained model row and property state.
pub type Position<P, Rows = ModelRowId> = super::product::ProductState<Rows, P>;

/// Receives ordered initial positions and their separate product payloads.
pub trait ProductPositionSink<P, Payload, E> {
    /// Offer one initial state with its payload in canonical product order.
    #[implements("FR-1097-AC-11")]
    fn emit(&mut self, state: P, payload: Payload) -> Result<(), E>;
}

impl<P, Payload, E, F: FnMut(P, Payload) -> Result<(), E>> ProductPositionSink<P, Payload, E>
    for F
{
    fn emit(&mut self, state: P, payload: Payload) -> Result<(), E> {
        self(state, payload)
    }
}

/// Successor edges have a separate payload from the deduplicated position.
pub trait ProductEdgeSink<P, Edge, Error> {
    /// Publish one ordered successor with its product-specific edge.
    fn emit(&mut self, state: P, edge: Edge) -> Result<(), Error>;
}

/// Synthetic edge data emitted only after the raw parent expansion completes.
pub enum ProductStutter<E> {
    /// Infinite repetition at a terminal position.
    Terminal(E),
    /// The requested stutter closure of a nonterminal position.
    Closure(E),
}

impl<P, Edge, Error, F: FnMut(P, Edge) -> Result<(), Error>> ProductEdgeSink<P, Edge, Error> for F {
    fn emit(&mut self, state: P, edge: Edge) -> Result<(), Error> {
        self(state, edge)
    }
}

/// Property product that advances from the actual borrowed model step.
pub trait RowProduct: Send + Sync {
    /// Complete property state included in product identity. Equality must
    /// distinguish every difference that can affect a later product branch.
    type State: Eq + Hash + Send + Sync;
    /// Product-specific root and edge payload, excluded from state identity.
    type Edge;
    /// Product-owned metadata for the current semantic visit, such as its
    /// position, progress, activation, and closure.
    type Visit<'a>
    where
        Self: 'a;
    /// Checked C4 reader and its evaluation loan for the current callback.
    type Reader<'a, 'bounds>
    where
        Self: 'a,
        'bounds: 'a;
    /// Raw enabled identities gathered before any property branch is filtered.
    type Enabled: Default;
    /// A terminal or acceptance reading for this property.
    type Reading;
    /// Ordered, owner-validated steps issued by this prepared product.
    type Steps<'a>: AsRef<[StepRef<'a>]>
    where
        Self: 'a;
    /// Typed failure that preserves the consumer's semantic outcome.
    type Error: std::error::Error + Send + Sync + 'static;

    /// Emit zero or more initial property states and their payloads for a borrowed root.
    #[implements("FR-1097-AC-11")]
    fn initial<S, E>(
        &self,
        context: &ObservationContext<'_>,
        visit: &Self::Visit<'_>,
        reader: &mut Self::Reader<'_, '_>,
        scratch: &mut ProductScratch<'_>,
        sink: &mut S,
    ) -> Result<(), E>
    where
        S: ProductPositionSink<Self::State, Self::Edge, E>,
        E: From<Self::Error>;

    /// Classify a live position against its bound observation.
    fn classify(
        &self,
        state: &Self::State,
        context: &ObservationContext<'_>,
        visit: &Self::Visit<'_>,
        reader: &mut Self::Reader<'_, '_>,
    ) -> Result<Self::Reading, Self::Error>;

    /// Record a successful action before product branching. A producer
    /// self-loop and an action with zero property successors both count.
    fn record_enabled(
        &self,
        step: StepRef<'_>,
        enabled: &mut Self::Enabled,
    ) -> Result<(), Self::Error>;

    /// Complete raw enabledness before product-specific deadlock or stutter handling.
    fn finish_parent<S, E>(
        &self,
        state: &Self::State,
        reading: &Self::Reading,
        visit: &Self::Visit<'_>,
        summary: &fsl_eval::simulation::runtime_contract::ExpansionSummary,
        enabled: &Self::Enabled,
        sink: &mut S,
    ) -> Result<(), E>
    where
        S: ProductEdgeSink<Self::State, ProductStutter<Self::Edge>, E>,
        E: From<Self::Error>;

    /// Advance and emit zero or more successor property states in order.
    #[implements("FR-1097-AC-11")]
    #[allow(
        clippy::too_many_arguments,
        reason = "the row, product visit, and checked reader carry independent inputs"
    )]
    fn advance<S, E>(
        &self,
        state: &Self::State,
        steps: Self::Steps<'_>,
        context: &ObservationContext<'_>,
        visit: &Self::Visit<'_>,
        reader: &mut Self::Reader<'_, '_>,
        scratch: &mut ProductScratch<'_>,
        sink: &mut S,
    ) -> Result<(), E>
    where
        S: ProductEdgeSink<Self::State, Self::Edge, E>,
        E: From<Self::Error>;
}

#[cfg(test)]
mod compile_controls {
    use super::*;
    use std::marker::PhantomData;

    struct Store<K>(PhantomData<K>);

    impl<K> StateStore<K> for Store<K> {
        fn lookup<Q>(&self, _key: &Q) -> Result<Option<StoreProductStateId>, StoreError>
        where
            Q: ExactKeyFingerprint + ExactKeyView + ?Sized,
        {
            Ok(None)
        }

        fn insert(&mut self, _key: K, _predecessor: Predecessor) -> Result<Insertion, StoreError> {
            Err(StoreError::new(StoreErrorCode::Bound))
        }

        fn visit_key(
            &self,
            _id: StoreProductStateId,
            _visit: impl FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        ) -> Result<(), StoreError> {
            Err(StoreError::new(StoreErrorCode::UnknownId))
        }

        fn with_predecessor<R>(
            &self,
            _id: StoreProductStateId,
            _visit: impl FnOnce(&PredecessorView<'_>) -> R,
        ) -> Result<R, StoreError> {
            Err(StoreError::new(StoreErrorCode::UnknownId))
        }

        fn visit(
            &self,
            _visit: impl FnMut(StoreProductStateId, &PredecessorView<'_>) -> Result<(), StoreError>,
        ) -> Result<(), StoreError> {
            Ok(())
        }
    }

    macro_rules! specialist {
        ($name:ident, $state:ty) => {
            struct $name;
            impl RowProduct for $name {
                type State = $state;
                type Edge = ();
                type Visit<'a> = &'a [u64];
                type Reader<'a, 'bounds>
                    = ()
                where
                    'bounds: 'a;
                type Enabled = ();
                type Reading = ();
                type Steps<'a> = &'a [StepRef<'a>];
                fn classify(
                    &self,
                    _: &Self::State,
                    _: &ObservationContext<'_>,
                    _: &Self::Visit<'_>,
                    _: &mut (),
                ) -> Result<(), Self::Error> {
                    Ok(())
                }
                fn record_enabled(
                    &self,
                    _: StepRef<'_>,
                    _: &mut Self::Enabled,
                ) -> Result<(), Self::Error> {
                    Ok(())
                }
                fn finish_parent<S, E>(
                    &self,
                    _: &Self::State,
                    _: &Self::Reading,
                    _: &Self::Visit<'_>,
                    _: &fsl_eval::simulation::runtime_contract::ExpansionSummary,
                    _: &Self::Enabled,
                    _: &mut S,
                ) -> Result<(), E>
                where
                    S: ProductEdgeSink<Self::State, ProductStutter<Self::Edge>, E>,
                    E: From<Self::Error>,
                {
                    Ok(())
                }
                type Error = std::convert::Infallible;

                fn initial<S, E>(
                    &self,
                    _context: &ObservationContext<'_>,
                    _visit: &Self::Visit<'_>,
                    _reader: &mut (),
                    _scratch: &mut ProductScratch<'_>,
                    _sink: &mut S,
                ) -> Result<(), E>
                where
                    S: ProductPositionSink<Self::State, Self::Edge, E>,
                    E: From<Self::Error>,
                {
                    Ok(())
                }

                fn advance<S, E>(
                    &self,
                    _state: &Self::State,
                    _steps: Self::Steps<'_>,
                    _context: &ObservationContext<'_>,
                    _visit: &Self::Visit<'_>,
                    _reader: &mut (),
                    _scratch: &mut ProductScratch<'_>,
                    _sink: &mut S,
                ) -> Result<(), E>
                where
                    S: ProductEdgeSink<Self::State, Self::Edge, E>,
                    E: From<Self::Error>,
                {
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

        fn checked_loop_contract<'a, Request, Edge>(
            loop_observation: CompleteLoopObservation<'a, Request, Edge>,
        ) {
            let _request: &'a Request = loop_observation.original_request();
            let _ordered_edges: &'a [Edge] = loop_observation.ordered_edges();
            if let Some(admission) = loop_observation.protocol_admission() {
                let _request: &'a Request = admission.original_request();
                let _ordered_edges: &'a [Edge] = admission.ordered_edges();
            }
        }
        let _ = checked_loop_contract::<(), ()>;
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct RefinementRemainder {
        candidates: Vec<u8>,
        history: Vec<u8>,
        mapping_identity: u8,
        protocol_configuration: Option<u8>,
    }

    #[test]
    #[trace("FR-1097-AC-21", "FR-142-AC-10")]
    fn qsl5086_refinement_position_identity_keeps_canonical_candidate_set() {
        let base = Position {
            model: vec![1],
            property: RefinementRemainder {
                candidates: vec![4, 7],
                history: vec![2],
                mapping_identity: 3,
                protocol_configuration: Some(5),
            },
        };

        assert_eq!(base, base.clone(), "complete identities deduplicate");

        let mut changed = base.clone();
        changed.property.history[0] = 9;
        assert_ne!(base, changed, "history is future-relevant product state");

        let mut changed = base.clone();
        changed.property.mapping_identity = 8;
        assert_ne!(base, changed, "mapping identity is part of the product");

        let mut changed = base.clone();
        changed.property.candidates[1] = 8;
        assert_ne!(base, changed, "hidden candidate keys are identity");

        let mut permuted = base.clone();
        permuted.property.candidates.reverse();
        permuted.property.candidates.sort_unstable();
        assert_eq!(base, permuted, "canonical candidate set order is stable");

        let mut changed = base.clone();
        changed.property.protocol_configuration = None;
        assert_ne!(base, changed, "enabled protocol configuration is retained");
    }
}
