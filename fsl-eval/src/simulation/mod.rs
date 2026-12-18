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
//! `explore_request`, `sample_request` and `sample_request_observed` are the
//! only public entries that explore or sample: `explore`, `sample` and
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
pub use key::{IdentityMap, IdentitySet, StateKeyMap, StateKeySet};
pub mod model;
mod not_simulated;
mod order;
pub mod protocol;
mod reduction;
mod sample;
mod sampled;
#[cfg(test)]
pub(crate) use sampled::world as test_world;
mod subject;
mod trace;

/// Search behavior selected by the run's negotiated accounting contract.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum SearchPolicy {
    V1,
    Successor,
}

pub use choice::{weighted_choice, ChoicePoint, TotalAboveDrawRange, Weights, WeightsRefusal};
pub use discovery::{
    enumerate_request, sampled_coverage, Coverage, Discovered, Enumeration, EnumerationBounds,
    EnumerationEnd, EnumerationRequest, FrontierPosition,
};
pub use expansion::{Expansion, ExpansionLimit, ExpansionStop, StateFindings};
pub use explore::{
    explore_request, Exploration, ExplorationLimits, Outcome, PackedPayload, Stats,
    TransitionSystem, CANCELLED_STOP,
};
pub use footprint::{any_affects, independent, Footprint, Location};
pub use frontier::{Frontier, Limit};
pub use key::StateKey;
pub use not_simulated::{
    ClockReferenceDomain, ConflictingIdentity, NotSimulated, RequiresBound, Root, BOUND_POSITIONS,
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
    draw_timed_delay, replay_record, replay_timed_record, sample_probabilistic, Draw, DrawValue,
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
