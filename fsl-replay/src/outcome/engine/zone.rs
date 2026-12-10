// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-6 outcomes and refusal data consumed by replay-side settlement.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelKeyError, TimedStop, TimedVacuity};
use fsl_eval::simulation::{ExpansionStop, RequiresBound};
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::{Code, ReductionKind};
use fsl_semantics::family::ClassifyFailure;

use crate::{
    AppliedReduction, CertificateRejection, NonZeno, SymmetryBrokenCause, SymmetryRefusal,
    TemporalCounterexample, Undetermined, ZoneCertificate,
};
use fsl_eval::automaton::AutomatonError;
use fsl_route::deadlock::ItemObligation;

/// A reduction cause EN-6's pre-check settles, with no state explored
/// (FR-159, FSpec FR-430).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ZoneReduction {
    /// ADR-018 V-8: a selected reduction EN-6 does not apply.
    Unsupported {
        /// The reduction.
        reduction: ReductionKind,
    },
    /// FR-151: the initial states are not closed under a declaration's group.
    SymmetryBroken {
        /// The declaration's population.
        population: DeclarationKey,
        /// Why.
        cause: SymmetryBrokenCause,
    },
}

/// The budget a run reached, with its setting.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ZoneCheckLimit {
    /// `max_symbolic_states`.
    MaxSymbolicStates(u64),
    /// `max_symbolic_transitions`.
    MaxSymbolicTransitions(u64),
    /// `max_automaton_states`.
    MaxAutomatonStates(u64),
    /// `max_zone_bytes`.
    MaxZoneBytes(u64),
    /// The timed subject's `max_clocks` bound.
    MaxClocks(u64),
}

/// Why a run stopped with no verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ZoneStop {
    /// A budget was reached.
    LimitReached(ZoneCheckLimit),
    /// The caller's `Cancel` handle was cancelled.
    Cancelled,
}

/// Why a completed run decided nothing.
#[derive(Clone, Debug)]
pub enum ZoneUndecided {
    /// The subject has no initial state.
    NoInitialState,
    /// The claim's `over` type admits no key.
    NoInstance,
    /// An expansion or a timed member's reading had no value.
    UndecidedSuccessor(TimedStop),
    /// No initial symbolic state has a time-divergent behaviour.
    NoAdmittedBehaviour,
    /// A violation has no concretisation ending at a time-divergent valuation.
    LassoNotConcretized,
    /// Deadlocked valuations occur only after a delay.
    DeadlockAfterDelay,
    /// An admitted behaviour read a window aggregate short of data.
    InsufficientData(ModelInstance),
}

/// The run's counts.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ZoneStats {
    /// Stored symbolic states.
    pub symbolic_states: u64,
    /// Stored states in FR-240 divergence searches.
    pub divergence_states: u64,
    /// Retained edges, real and covering.
    pub retained_edges: u64,
    /// Claim-automaton states.
    pub automaton_states: u64,
    /// Bytes of stored zones.
    pub zone_bytes: u64,
}

/// FR-239's outcome.
#[derive(Clone, Debug)]
pub enum ZoneCheckOutcome<S> {
    /// No admitted violation is reachable, and an initial state has a time-divergent behaviour.
    Holds {
        /// FR-244's certificate, built from the retained graph.
        certificate: Box<ZoneCertificate<ItemObligation<S>>>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// A proof in a symmetry-reduced graph, which the core does not check.
    HoldsReduced {
        /// The applied symmetry, one entry per instance checked.
        reductions: Vec<AppliedReduction>,
        /// The runs' counts together.
        stats: ZoneStats,
    },
    /// A reduction cause settled before any state was explored.
    Reduction {
        /// The cause.
        cause: ZoneReduction,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The first admitted violation, concretised with exact delays.
    Violated {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample>,
        /// FR-235's liveness-product premise.
        non_zeno: Option<NonZeno>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run decided nothing.
    Undecided {
        /// Why.
        cause: ZoneUndecided,
        /// `Refuted` when a liveness-product item has no admitted behavior.
        non_zeno: Option<NonZeno>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run stopped.
    Stopped {
        /// Why.
        cause: ZoneStop,
        /// The run's counts.
        stats: ZoneStats,
    },
}

/// Why EN-6 does not take the request.
#[derive(Debug, thiserror::Error)]
pub enum ZoneCheckRefusal {
    /// Replay materialization stopped with its original native output or reservation refusal.
    #[error(transparent)]
    ReplayMaterialization(Box<crate::ReplayRefusal>),
    /// The original native constructor stopped before a value existed.
    #[error("native construction stopped: {0:?}")]
    NativeConstruction(ExpansionStop),
    /// A checked source key could not be constructed.
    #[error("zone certificate source key refused ({code:?}): {original:?}")]
    SourceKey {
        /// The complete original source key refusal.
        original: ModelKeyError,
        /// The canonical checker code obtained before moving the source.
        code: Code,
    },
    /// The request owner refused retaining the original rejected certificate locus.
    #[error("zone certificate rejection retention refused: {failure:?}")]
    CertificateRetention {
        /// The original rule and typed locus, returned unchanged on admission denial.
        rejection: CertificateRejection,
        /// The cumulative request owner's original denial.
        failure: OutputAdmissionFailure,
    },
    /// A state-graph-only exploration stopped before its graph was complete.
    #[error("the zone graph exploration stopped: {0:?}")]
    Stopped(ZoneStop),
    /// The clause is of no profile EN-6 reads.
    #[error("the clause is of no form EN-6 decides")]
    UnsupportedForm,
    /// The subject has an unbounded population root and requires a proof bound.
    #[error("the subject has an unbounded domain and requires a proof bound")]
    RequiresBound(RequiresBound),
    /// The subject's extent could not be classified.
    #[error("the subject's extent could not be classified: {0:?}")]
    Extent(Box<ClassifyFailure>),
    /// An atom's evaluation could not give a reading.
    #[error("the atom's evaluation stopped: {0}")]
    Atom(String),
    /// The request's obligation is not its item's.
    #[error("the request's obligation is not its item’s")]
    ObligationMismatch,
    /// The clause's negation automaton could not be built.
    #[error("the clause's automaton could not be built: {0}")]
    Automaton(AutomatonError),
    /// The refinement checker has not mapped carried clock places.
    #[error("the refinement checker does not map carried clock places")]
    CarriedClocks,
    /// The alive hidden candidates apply different clock carries or resets.
    #[error("the refinement checker does not decide differing hidden clock blocks")]
    HiddenCandidateClockBlocks,
    /// The liveness half is unsupported under a concrete tick source.
    #[error("the refinement checker does not decide tick-source liveness")]
    TimedAbstractLivenessTickSource,
    /// A symmetry declaration does not admit the subject.
    #[error(transparent)]
    Symmetry(SymmetryRefusal),
    /// An invariant of the engine broke.
    #[error("the zone engine broke an invariant: {0}")]
    Fault(&'static str),
}

impl From<ExpansionStop> for ZoneCheckRefusal {
    fn from(stop: ExpansionStop) -> Self {
        Self::NativeConstruction(stop)
    }
}

impl From<TimedVacuity> for ZoneUndecided {
    fn from(vacuity: TimedVacuity) -> Self {
        match vacuity {
            TimedVacuity::NoInitialState => Self::NoInitialState,
            TimedVacuity::NoInstance => Self::NoInstance,
            TimedVacuity::NoAdmittedBehaviour => Self::NoAdmittedBehaviour,
        }
    }
}

impl From<fsl_eval::automaton::WindowRefusal> for ZoneCheckRefusal {
    fn from(refusal: fsl_eval::automaton::WindowRefusal) -> Self {
        match refusal {
            fsl_eval::automaton::WindowRefusal::UnsupportedForm
            | fsl_eval::automaton::WindowRefusal::NestedWindow => Self::UnsupportedForm,
            fsl_eval::automaton::WindowRefusal::FormulaNode
            | fsl_eval::automaton::WindowRefusal::Broken(_) => Self::Fault("window-formula"),
        }
    }
}

/// Why the safety half of a timed refinement decided nothing.
#[derive(Debug)]
pub enum TimedRefinementUndecided {
    /// The zone search decided nothing.
    Zone(ZoneUndecided),
    /// A mapping row or step-row argument was refused or incomplete.
    Undetermined(Undetermined),
}

/// Why the safety half stopped with no verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimedRefinementStop {
    /// An EN-6 budget or the caller's cancellation.
    Zone(ZoneStop),
    /// A run budget of `check_initial` or `check_step`.
    Step(crate::ReachedLimit),
}

/// The safety half of a timed refinement.
#[derive(Debug)]
pub enum TimedSafetyOutcome<S> {
    /// Every reachable product state passed.
    Holds {
        /// FR-244's certificate in its refinement form.
        certificate: Box<ZoneCertificate<ItemObligation<S>>>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The first failing initial state or admitted edge.
    Violated {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run decided nothing.
    Undecided {
        /// Why.
        cause: TimedRefinementUndecided,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run stopped.
    Stopped {
        /// Why.
        cause: TimedRefinementStop,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// An internal evaluator fault.
    Fault {
        /// The fault.
        fault: filament_semantic_value::catalog::InternalFault,
        /// The run's counts.
        stats: ZoneStats,
    },
}

/// A timed refinement outcome.
#[derive(Debug)]
pub struct TimedRefinementOutcome<S> {
    /// The safety half.
    pub safety: TimedSafetyOutcome<S>,
    /// The liveness half when the safety half holds.
    pub liveness: Option<TimedLivenessHalf>,
}

/// The liveness half of a timed refinement.
#[derive(Debug)]
pub enum TimedLivenessHalf {
    /// The second phase ran on the symbolic product.
    Checked(TimedLivenessOutcome),
    /// The liveness half is not decided for this subject.
    Refused(ZoneCheckRefusal),
}

/// The second phase's outcome over a timed concrete subject.
#[derive(Debug)]
pub enum TimedLivenessOutcome {
    /// Every time-divergent fair behaviour satisfies the abstract property.
    Holds {
        /// The run's counts.
        stats: ZoneStats,
    },
    /// A timed lasso violates the abstract property.
    Violated {
        /// The counterexample.
        counterexample: Box<TemporalCounterexample>,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run decided nothing.
    Undecided {
        /// Why.
        cause: TimedRefinementUndecided,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// The run stopped.
    Stopped {
        /// Why.
        cause: TimedRefinementStop,
        /// The run's counts.
        stats: ZoneStats,
    },
    /// An internal evaluator fault.
    Fault {
        /// The fault.
        fault: filament_semantic_value::catalog::InternalFault,
        /// The run's counts.
        stats: ZoneStats,
    },
}
