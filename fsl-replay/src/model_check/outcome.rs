// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-126 Outputs (ADR-018 LA-3, LA-5): what an EN-1 run returns, which
//! FR-127's settlement map settles.

use crate::model_check::counterexample::TemporalCounterexample;
use crate::model_check::limits::ReachedLimit;
use crate::proof_result::proof_certificate::ProofCertificate;
use crate::proof_result::{
    AppliedReduction, IncompleteCause, InconclusiveCause, InstanceBound, MemoryBound,
    SymmetryBrokenCause,
};
use filament_checked::key::DeclarationKey;
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::TimedVacuity;
use fsl_eval::simulation::protocol::WeakAccessShape;
use fsl_eval::simulation::SubjectTransition;
use fsl_foundation::ReductionKind;
use ix_trace_rs::implements;

/// The counts of one run, whatever ended it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[implements("FR-126-AC-26")]
pub struct RunStats {
    /// Model initial states generated in this run (test-support attribution).
    #[cfg(feature = "test-support")]
    pub generated_model_initial_states: u64,
    /// Protocol initial states constructed in this run (test-support attribution).
    #[cfg(feature = "test-support")]
    pub constructed_protocol_initial_states: u64,
    /// Distinct product states created.
    pub product_states: u64,
    /// Product edges explored.
    pub product_edges: u64,
    /// The product edges among them that are a terminal state's stutter
    /// step, which takes no model transition.
    pub stutter_edges: u64,
    /// Distinct automaton states materialized.
    pub automaton_states: u64,
    /// The greatest depth of a created product state.
    pub depth: u64,
    /// The distinct model states whose expansion cut a store at the memory
    /// bound (ADR-025 MB-3); 0 for a subject with no memory bound.
    pub bound_limited: u64,
    /// The distinct model states where a send was cut by the per-channel
    /// `max_messages` bound (FR-225-AC-6).
    pub message_bound_limited: u64,
    /// The distinct model states left with an `activate` step unexpanded at
    /// `max_live_instances` (ADR-027 AE-4); 0 for a subject with no instance
    /// bound.
    pub instance_limited: u64,
}

/// Why a run decided nothing (ADR-018 V-6).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UndecidedCause {
    /// A contract conjunction was refused during an expansion, with no
    /// clause false and none undefined, so the successor relation is not
    /// exactly known.
    UndecidedSuccessor,
    /// The subject has no initial state (ADR-016 EX-10).
    NoInitialState,
    /// The item has zero instances (FR-125).
    NoInstance,
    /// ADR-023 HV-4: a hyper item's `match` block was refused or incomplete
    /// at a reachable joint step (FR-176).
    MatchUndetermined,
    /// ADR-023 HM-7: a hyper item's non-empty `μ_U` is matched by no fair
    /// tuple of universal behaviours (FR-176).
    VacuousMatch,
    /// FR-240 "Vacuity" on EN-1's digital-clock route (FR-243): under the
    /// clause's fairness the subject admits no fair time-divergent behaviour
    /// and reaches no quiescent state, so no proof settles.
    NoAdmittedBehaviour,
    /// ADR-027 AE-4: the run completed with no counterexample and at least
    /// one instance-limited state.
    InstanceBoundReached {
        /// The bound, by the request member that raises it, and its value.
        bound: InstanceBound,
        /// The instance-limited states.
        states: u64,
    },
}

impl UndecidedCause {
    /// The V-6 cause the run's settlement states (FR-127, FR-182).
    pub(super) fn inconclusive(self) -> InconclusiveCause {
        match self {
            Self::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
            Self::NoInitialState => InconclusiveCause::NoInitialState,
            Self::NoInstance => InconclusiveCause::NoInstance,
            Self::MatchUndetermined => InconclusiveCause::MatchUndetermined,
            Self::VacuousMatch => InconclusiveCause::VacuousMatch,
            Self::NoAdmittedBehaviour => InconclusiveCause::NoAdmittedBehaviour,
            Self::InstanceBoundReached { bound, states } => {
                InconclusiveCause::InstanceBoundReached { bound, states }
            }
        }
    }
}

/// The timed outcome layer's classification as an EN-1 run states it.
impl From<TimedVacuity> for UndecidedCause {
    fn from(vacuity: TimedVacuity) -> Self {
        match vacuity {
            TimedVacuity::NoInitialState => Self::NoInitialState,
            TimedVacuity::NoInstance => Self::NoInstance,
            TimedVacuity::NoAdmittedBehaviour => Self::NoAdmittedBehaviour,
        }
    }
}

/// Why a run under reductions settles `inconclusive` (ADR-021 RV-2 to
/// RV-4, FR-160) or `unsupported` (RV-6).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReductionCause {
    /// A selected reduction's preservation-table row reads "no"; settled in
    /// the pre-check, with no state explored.
    NotPreserving {
        /// The first refused reduction.
        reduction: ReductionKind,
        /// The claim's property form.
        form: PropertyForm,
    },
    /// The initial states are not closed under a symmetry declaration's
    /// group; settled in the pre-check, with no state explored.
    SymmetryBroken {
        /// The declaration's population.
        population: DeclarationKey,
        /// Why.
        cause: SymmetryBrokenCause,
    },
    /// ADR-018 V-8: a selected reduction the system does not offer; settled
    /// `unsupported` in the pre-check, with no state explored.
    Unsupported {
        /// The first selected reduction not offered.
        reduction: ReductionKind,
    },
    /// The run completed with no counterexample and stored boundary states
    /// of its state constraint.
    ConstraintReached {
        /// The boundary states stored.
        boundary_states: u64,
    },
    /// A partial-order run completed to its search horizon with no
    /// counterexample (ADR-021 RV-5).
    Horizon {
        /// The search horizon.
        max_depth: u64,
    },
}

/// Why a run over a subject with a weak `parallel` settles by its memory
/// model (ADR-025 MV-1, MB-4).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MemoryCause {
    /// V-8: the pre-check found an access shape that is not one access, or
    /// a weak `parallel` whose join is not `all`; no state was explored.
    WeakAccessShape(Box<WeakAccessShape>),
    /// V-6: the run completed with no counterexample and at least one
    /// bound-limited state.
    BoundReached {
        /// The bound.
        bound: MemoryBound,
        /// The bound-limited states.
        states: u64,
    },
    /// FR-225: the per-channel protocol message bound cut a send before the
    /// channel's overflow policy could be explored (FR-636).
    ChannelBoundReached {
        /// The per-channel bound.
        bound: MemoryBound,
        /// The states where a send was cut.
        states: u64,
    },
}

/// One EN-1 run's outcome (FR-126 Outputs).
#[derive(Debug)]
pub enum ModelCheckOutcome<T: SubjectTransition = ModelTransition> {
    /// Every reachable product state was examined and none is bad (V-1),
    /// with a closure, component or SMT proof certificate that the core
    /// checks before the proof settles (ADR-018 PC-3, PC-6).
    Holds {
        /// The explored product states.
        certificate: ProofCertificate,
        /// The run's counts.
        stats: RunStats,
    },
    /// Every reachable product state of the reduced product was examined
    /// and none is bad (ADR-021 RV-1). With no reduction listed, only a
    /// state constraint was applied and the run reached no boundary state,
    /// or it is a refinement's liveness half (FR-143), which has no
    /// reduction. No core checker covers the reduced graph or the liveness
    /// half, so it carries no certificate.
    HoldsReduced {
        /// The applied reductions, in the order symmetry, partial-order.
        reductions: Vec<AppliedReduction>,
        /// The run's counts.
        stats: RunStats,
    },
    /// FR-126-AC-33: an inexact fingerprint search completed without finding
    /// decisive evidence. It carries neither a proof basis nor a certificate.
    FingerprintComplete {
        /// The selected fingerprint width, in bits.
        fingerprint_bits: u8,
        /// The exact 32-byte HMAC seed.
        fingerprint_seed: [u8; 32],
        /// Every canonical-key input occurrence, including repeats.
        fingerprint_key_inputs: u64,
        /// The completed search's counts.
        stats: RunStats,
    },
    /// A run under reductions settled `inconclusive` (ADR-021 RV-2 to RV-4)
    /// or `unsupported` (RV-6).
    Reduction {
        /// Why.
        cause: ReductionCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// A run over a subject with a weak `parallel` settled by its memory
    /// model (ADR-025 MV-1, MB-4).
    Memory {
        /// Why.
        cause: MemoryCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// V-8: a compensation template's recovery predicate reads its recovery
    /// binder, whose recovery view no rule derives from a model state
    /// (ADR-027 ST-12); settled `unsupported` in the pre-check, with no
    /// state explored.
    RecoveryView {
        /// The template, by its qualified name.
        predicate: String,
        /// The run's counts.
        stats: RunStats,
    },
    /// The canonical counterexample, to be replayed before it counts (V-4).
    Violated {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample<T>>,
        /// The run's counts.
        stats: RunStats,
    },
    /// A protocol liveness lasso exists only after omitting memory-origin
    /// fairness constraints. This diagnostic carries no replayable witness.
    RefutedIgnoringConstraints {
        /// The run's counts.
        stats: RunStats,
    },
    /// The run completed its search horizon with no counterexample (V-5).
    BoundReached {
        /// The horizon `max_depth`.
        depth: u64,
        /// The run's counts.
        stats: RunStats,
    },
    /// The run decided nothing (V-6).
    Undecided {
        /// Why.
        cause: UndecidedCause,
        /// The run's counts.
        stats: RunStats,
    },
    /// A run budget or cancellation stopped the run before it completed its
    /// method (V-7).
    Stopped {
        /// `ResourceExhausted` for a limit, `Cancelled` for a cancellation.
        cause: IncompleteCause,
        /// The limit reached; `None` for a cancellation.
        limit: Option<ReachedLimit>,
        /// The run's counts.
        stats: RunStats,
    },
    /// A stopped run whose original cause is already retained by the
    /// request owner for sharing with sibling graph instances.
    StoppedShared {
        /// The original cause in request-admitted shared storage.
        cause: std::sync::Arc<IncompleteCause>,
        /// The limit reached; `None` for cancellation or an unnamed stop.
        limit: Option<ReachedLimit>,
        /// The run's counts.
        stats: RunStats,
    },
}

impl<T: SubjectTransition> ModelCheckOutcome<T> {
    /// The run's counts.
    #[implements("FR-126-AC-26")]
    pub fn stats(&self) -> RunStats {
        match self {
            Self::Holds { stats, .. }
            | Self::HoldsReduced { stats, .. }
            | Self::FingerprintComplete { stats, .. }
            | Self::Reduction { stats, .. }
            | Self::Memory { stats, .. }
            | Self::RecoveryView { stats, .. }
            | Self::Violated { stats, .. }
            | Self::RefutedIgnoringConstraints { stats }
            | Self::BoundReached { stats, .. }
            | Self::Undecided { stats, .. }
            | Self::Stopped { stats, .. }
            | Self::StoppedShared { stats, .. } => *stats,
        }
    }

    /// The same outcome carrying `stats`: a binding's outcome is settled
    /// before the run's totals are known.
    #[implements("FR-126-AC-26")]
    #[must_use]
    pub fn with_stats(mut self, stats: RunStats) -> Self {
        match &mut self {
            Self::Holds { stats: slot, .. }
            | Self::HoldsReduced { stats: slot, .. }
            | Self::FingerprintComplete { stats: slot, .. }
            | Self::Reduction { stats: slot, .. }
            | Self::Memory { stats: slot, .. }
            | Self::RecoveryView { stats: slot, .. }
            | Self::Violated { stats: slot, .. }
            | Self::RefutedIgnoringConstraints { stats: slot }
            | Self::BoundReached { stats: slot, .. }
            | Self::Undecided { stats: slot, .. }
            | Self::Stopped { stats: slot, .. }
            | Self::StoppedShared { stats: slot, .. } => *slot = stats,
        }
        self
    }
}
