// SPDX-License-Identifier: AGPL-3.0-or-later
//! The certificate checkers' resource and key refusals that envelopes
//! wrap; the checkers that raise them are `certificate`.

use filament_exact::{CancelCause, Incomplete};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::ModelKeyError;

/// Resource failure preserves its native cause without a checking judgement.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum CheckerResourceRefusal {
    /// The original cumulative meter denied its next charge.
    #[error("checker accounting stopped: {0:?}")]
    Accounting(Box<Incomplete>),
    /// The original invocation cancellation cause.
    #[error("checker cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// FR-286's common stop record: the checker's byte owner reached
    /// `storage.checker_bytes`, or its context observed a deadline or cancel.
    #[error("checker stopped: {0:?}")]
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    /// The model identity primitive refused its bounded operation.
    #[error("checker identity stopped: {0}")]
    Identity(ModelKeyError),
    /// The allocator refused storage after its resource admission.
    #[error("checker allocation refused")]
    Allocation,
    /// A representation size cannot fit the platform's index type.
    #[error("checker size overflow")]
    SizeOverflow,
    /// The meter must poll the supplied original cancellation handle.
    #[error("checker requires its original meter cancellation handle")]
    CancellationHandle,
    /// An internal resource contract failed.
    #[error("checker resource fault: {0:?}")]
    Fault(InternalFault),
}

/// Why a scheduler control is not a canonical product key.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskProductKeyRefusal {
    /// A job or change names a task outside the arrival list.
    #[error("a live job names task {task}, outside the task set")]
    UnknownTask {
        /// The named task.
        task: usize,
    },
    /// A task's ranks are not `0..n` without repeats.
    #[error("task {task}'s live-job ranks are not 0..n")]
    RankNotDense {
        /// The task.
        task: usize,
    },
    /// Two live jobs of one task share a slot.
    #[error("task {task} has two live jobs in slot {slot}")]
    SlotShared {
        /// The task.
        task: usize,
        /// The shared slot.
        slot: u64,
    },
    /// More than one job is running.
    #[error("more than one job is running")]
    MultipleRunning,
    /// The queue is not exactly the ready jobs, each once.
    #[error("the ready queue is not the set of ready jobs")]
    QueueMismatch,
    /// A pending change names no live job.
    #[error("a pending budget change names no live job")]
    DanglingChange,
    /// Two pending changes name one job.
    #[error("two pending budget changes name one job")]
    DuplicateChange,
    /// A source transition has no canonical spelling.
    #[error("a source transition has no canonical identity")]
    Transition,
}

/// Why the exact Bellman-check core could not check a graph.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExactProbabilityGraphError {
    /// The original native construction failed physically.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The caller cancelled the check, retaining its original cause.
    Cancelled(CancelCause),
    /// A listed successor has no state in the checker graph.
    MissingSuccessor,
    /// The graph's edge count exceeds the representable in-memory state count.
    TooManyEdges,
    /// The graph is cyclic; cyclic certificates require the later
    /// unbounded-certificate checking path.
    Cycle,
    /// The checker-side model expansion was undecided or refused.
    ExpansionRefused,
    /// The checker-side graph exceeded its configured state bound.
    LimitReached,
    /// The checker-side graph exceeded its configured edge bound.
    EdgeLimitReached,
    /// The model API exposed a draw that was not a single-state probability.
    UnsupportedDraw,
    /// A digital key contains an invalid or inconsistent timed component.
    InvalidDigitalKey,
    /// The model has no single initial state; this slice checks exactly one.
    UnsupportedInitial,
    /// `claim_binding` over a subject with an empty `initial` list: the
    /// instancing outcome, not an unsupported binding (FR-201 "Instancing
    /// outcomes").
    NoInitialState,
    /// `claim_binding` over a subject with an initial state and no admitted
    /// instance: the instancing outcome, not an unsupported binding.
    NoInstance,
    /// Records of the subject type one key as two object types:
    /// `invalid_runtime_input/conflicting-identity`, a refusal.
    ConflictingIdentity,
    /// The subject's `over` universe is unbounded: the claim requires a bound.
    RequiresBound,
    /// Classifying the subject's extent reached its node-count stage limit.
    ExtentLimit,
    /// The bounded-claim monitor reached its state limit
    /// (`max_automaton_states`).
    AutomatonStateLimit {
        /// The limit that was reached.
        limit: u64,
    },
    /// The claim's `over` parameter has not exactly one instance in the
    /// subject; this slice checks one binding.
    UnsupportedBinding,
    /// No unique checked claim has the requested complete obligation identity.
    ClaimNotBound,
    /// A checked claim's occurrence ordinal exceeds O-09's `u32` field.
    ClaimIdentity(fsl_package_base::ObligationIdentityError),
    /// The bound claim is not an unbounded `eventually` reachability claim,
    /// the only form this bounded slice checks.
    UnsupportedClaimForm,
}
