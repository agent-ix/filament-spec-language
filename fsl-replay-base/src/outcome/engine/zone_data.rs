// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zone-engine outcome data that names only base types.

use filament_checked::key::DeclarationKey;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{TimedStop, TimedVacuity};
use fsl_foundation::ReductionKind;

use crate::proof_result::SymmetryBrokenCause;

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
    /// `max_check_work` for the liveness product.
    MaxCheckWork(u64),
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

impl From<TimedVacuity> for ZoneUndecided {
    fn from(vacuity: TimedVacuity) -> Self {
        match vacuity {
            TimedVacuity::NoInitialState => Self::NoInitialState,
            TimedVacuity::NoInstance => Self::NoInstance,
            TimedVacuity::NoAdmittedBehaviour => Self::NoAdmittedBehaviour,
        }
    }
}

/// Why the safety half stopped with no verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimedRefinementStop {
    /// An EN-6 budget or the caller's cancellation.
    Zone(ZoneStop),
    /// A run budget of `check_initial` or `check_step`.
    Step(crate::result::terminal_data::ReachedLimit),
}
