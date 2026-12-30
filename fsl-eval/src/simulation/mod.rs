// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101 (implementing FSpec FR-181): finite exploration and seeded
//! sampling of a caller-supplied transition system, in canonical order, with
//! typed state keys and the pinned `filament.simulation.sampler/v1` generator.
//!
//! This module is the exploration engine only. It knows nothing about FSL's
//! own models, formal semantics or admitted packages: a caller implements
//! `TransitionSystem` over whatever state it has, and the engine walks it --
//! exhaustively by deterministic breadth-first search (`explore_request`,
//! producing an `Outcome`), or by seeded sampling over the same successor
//! relation (`sample_request`, producing a `Trace`). `replay` re-runs a
//! `Trace` against a `TransitionSystem`, independently of the engine.
//!
//! `explore_request`, `explore_request_parallel`, `sample_request` and
//! `sample_request_observed` are the only public entries that explore or sample.
//! `explore`, `sample` and
//! `Sampler` are `pub(crate)`, so no caller skips the requires-bound check or
//! the sampler's `GeneratorMismatch` check. `weighted_choice` is the generator's one
//! selection function (FR-188): it reads draws at a choice point and runs no
//! transition system. `sample_probabilistic` samples a probabilistic model
//! under a workload (FR-188), over FR-187's step structure.

pub mod bounds;
mod choice;
mod discovery;
mod expansion;
mod explore;
mod footprint;
mod frontier;
mod key;
pub mod runtime_contract;
pub use key::{IdentityMap, IdentitySet, StateKeyMap, StateKeySet};
pub mod model;
pub use model::native_ir::{
    NativeCandidateBatchError, NativeCandidateBindingError, NativeCandidateBindingProjectionError,
    NativeCandidatePhase, NativeCandidatePhaseDisposition, NativeCandidatePhaseObserver,
    NativeCandidatePhaseOutcome, NativeCandidatePhaseReply, NativeCandidatePhaseStop,
    NativeCandidatePhaseVerifier, NativeCandidateRange, NativeCandidateResult, NativeCandidateStep,
    NativeCandidateValue, NativeCandidateValueError, NativeCandidateVerifierBinding,
    NativeCandidateVerifierError, NativeCandidateWrite, NativeClause, NativeClausePhase,
    NativeCreateField, NativeCreateVariant, NativeExpression, NativeExpressionNode,
    NativeFieldLayout, NativeFiniteCode, NativeFiniteValue, NativeFrameAction,
    NativeFrameCandidateIdentityOrder, NativeFrameObject, NativeFrameValueIdentity,
    NativeInitialStates, NativeInvariantOutcome, NativeIrExportError, NativeIrNodeIdentity,
    NativeIrUnsupported, NativeLiteral, NativeModelIr, NativeObjectIdentity, NativeObjectLayout,
    NativeObservation, NativeOperation, NativeOperationIdentityOrder, NativeOptionalValue,
    NativePackedBitOrder, NativePackedByteOrder, NativePackedFieldCode,
    NativePackedLayoutProjectionError, NativePackedLayoutView, NativePackedLayoutViewError,
    NativePackedObjectRow, NativePackedParentRow, NativePackedRowError, NativePackedRowShape,
    NativePackedVariantRow, NativePackedWordOrder, NativeParameter, NativeParameterIdentityOrder,
    NativeParentOrdinal, NativeParentRange, NativeParentRangeError, NativePostconditionBatch,
    NativePostconditionIdentity, NativePostconditionVisitor, NativePreconditionIdentity,
    NativePreparedCandidateBatch, NativePreparedCandidateRow, NativeRank,
    NativeReceiverIdentityOrder, NativeReferenceIdentity, NativeRowOrdinal, NativeSourceLocus,
    NativeStateLayout, NativeSuccessorDuplicatePolicy, NativeSuccessorIdentityOrder,
    NativeValueDomain, NativeVariantLayout,
};
pub use model::{
    ModelRowArena, ModelRowError, ModelRowId, NativeAdoptionError, NativeCandidateAdvance,
    NativeCandidateAdvanceAllowance, NativeCandidateCursor, NativeCandidateId,
    NativeCandidateMeter, NativeCandidateOriginDelta, NativeCandidateOriginDeltaPage,
    NativeCandidateOriginDeltaPageError, NativeCandidateOriginWrite, NativeExpansionCandidate,
    NativeExpansionCandidateDisposition, NativeExpansionCursor, NativeExpansionError,
    NativeExpansionOrdinal, NativeExpansionPage, NativeExpansionPageEvent,
    NativeExpansionPageState, NativeExpansionPageVisitor, NativeExpansionParent,
    NativeExpansionProviderStop, NativeExpansionRangeError, NativeExpansionRangeSession,
    NativeExpansionRangeStop, NativeExpansionRangeSummary, NativeExpansionSession,
    NativeExpansionSessionPage, NativeExpansionSessionStart, NativeExpansionStop,
    NativeExpansionVisitor, NativeKernelCompileError, NativeKernelCompiler,
    NativeKernelPreparationCapability, NativeKernelPreparationMeter,
    NativeKernelPreparationStopped, NativeKernelProviderFailure, NativeKeyProjection,
    NativeModelPreparationError, NativeParentFindings, NativeParentPreflight,
    NativeParentPreflightResult, NativePostKeyOutcome, NativeScalarAction, NativeScalarPlan,
    NativeCompletedStoredParent, NativeCompletedSuccessorError, NativeStoredParentCollect,
    NativeStoredParentCollectError,
    NativeStoredParentRange, NativeStoredParentRangeBuildError, NativeStoredParentRow,
    NativeStoredParentSession, NativeStoredParentSessionPage, NativeStoredParentSessionStart,
    NativeStoredParentStartError, NativeSuccessorKernel, NativeTransitionDescriptor,
    NativeTransitionKeyError, NativeTransitionKeyOutcome,
};
mod not_simulated;
mod order;
mod parallel;
pub mod protocol;
mod reduction;
mod sample;
mod sampled;
#[cfg(test)]
pub(crate) use sampled::world as test_world;
mod subject;
#[cfg(feature = "test-support")]
mod test_probe;
#[cfg(feature = "test-support")]
use test_probe::sampled_model_runs_are_uncached;
#[cfg(feature = "test-support")]
pub use test_probe::{
    observe_explorer_retention, with_seen_set_probe, with_uncached_sampled_model_runs, Packing,
    RetentionCounts, SeenSetProbe,
};
#[cfg(any(test, feature = "test-support"))]
pub mod test_route;
mod trace;

pub use choice::{weighted_choice, ChoicePoint, TotalAboveDrawRange, Weights, WeightsRefusal};
pub use discovery::{
    enumerate_request, sampled_coverage, Coverage, Discovered, Enumeration, EnumerationBounds,
    EnumerationEnd, EnumerationRequest, FrontierPosition,
};
pub use expansion::{kernel_stop, Expansion, ExpansionFailure, ExpansionLimit, StateFindings};
pub use explore::{
    cancelled_stop, explore_request, Exploration, ExplorationLimits, InitialStream, Outcome,
    PackedPayload, Plain, Stats, TransitionSystem,
};
pub use footprint::{any_affects, independent, Footprint, Location};
pub use frontier::{Frontier, Limit};
pub use key::{StateKey, StateKeyError};
pub use not_simulated::{
    ClockReferenceDomain, ConflictingIdentity, NotSimulated, RequiresBound, Root, BOUND_POSITIONS,
};
pub use parallel::{
    explore_request_parallel, CheckedParallelSubject, ParallelAction, ParallelDeclaredStop,
    ParallelDescription, ParallelRule, ParallelSubjectRefusal, ParallelWorkspace,
};
pub use reduction::{
    ConstraintValue, OfferedReductions, Permutation, SymmetryClass, SymmetryGroup,
};
pub use sample::{
    sample_request, sample_request_observed, sample_request_until, ObservedSample,
    ObserverDecision, SampleExpansion, SampleObservation, SamplePrefix, SampleRequest,
    SampleSuccessorRef, SampleSuccessors,
};
pub use sampled::{
    draw_timed_delay, replay_record, replay_timed_record, sample_probabilistic, ChoiceSource, Draw, DrawError, DrawValue,
    ProbabilisticSampler, SampleEnd, SampleStop, SampledBehaviour, SampledDisagreement,
    SampledPosition, SampledRecord, SampledReplay, SampledReplayRefusal, SampledStep, StepAt,
    TimedDelayDraw, TimedDelayRefusal, TimedRecord, TimedReplay,
};
pub use subject::{
    Bounded, ConstraintError, Cut, InitialStateRefusal, SubjectSystem, SubjectTransition,
    TransitionNumbering,
};
pub use trace::{
    replay, replay_with, ReplayError, ReplayWithError, SampleProvenance, SimulationTraceStep,
    StopReason, Trace,
};
