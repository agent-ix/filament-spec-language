// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-6 outcomes and refusal data consumed by replay-side settlement.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{ModelKeyError, TimedStop, TimedVacuity};
use fsl_eval::simulation::{ExpansionStop, RequiresBound};
use fsl_foundation::budget::OutputAdmissionFailure;
use fsl_foundation::{Code, ReductionKind};
use fsl_semantics::family::ClassifyFailure;

pub use super::zone_data::{
    TimedRefinementStop, ZoneCheckLimit, ZoneReduction, ZoneStats, ZoneStop, ZoneUndecided,
};
use crate::certificate::zone_certificate::vocabulary::StoredZoneCertificate;
use crate::{
    AppliedReduction, CertificateRejection, NonZeno, SymmetryBrokenCause, SymmetryRefusal,
    TemporalCounterexample, Undetermined,
};
use fsl_eval::automaton::AutomatonError;
use fsl_route::deadlock::ItemObligation;

/// FR-239's outcome.
#[derive(Clone, Debug)]
pub enum ZoneCheckOutcome<S> {
    /// No admitted violation is reachable, and an initial state has a time-divergent behaviour.
    Holds {
        /// FR-244's certificate, built from the retained graph.
        certificate: Box<StoredZoneCertificate<ItemObligation<S>>>,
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

/// The safety half of a timed refinement.
#[derive(Debug)]
pub enum TimedSafetyOutcome<S> {
    /// Every reachable product state passed.
    Holds {
        /// FR-244's certificate in its refinement form.
        certificate: Box<StoredZoneCertificate<ItemObligation<S>>>,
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
