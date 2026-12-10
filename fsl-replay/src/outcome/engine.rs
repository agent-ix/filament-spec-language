// SPDX-License-Identifier: AGPL-3.0-or-later
//! Engine outcome data read by replay-side settlement maps.

use crate::contract_check::{ContractCheckUnsupported, ContractForm, ReproducedContractViolation};
use crate::value_check::{ClaimForm, ReproducedViolation};
use filament_exact::{CancelCause, Incomplete, ScalarLimits};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::diagnostic::LimitExceeded;

/// The FR-286 spelling of a reproduced operation-contract counterexample.
pub type ContractWire = Result<serde_json::Value, crate::CounterexampleWireError>;

pub mod zone;
pub use zone::{
    TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome, TimedRefinementStop,
    TimedRefinementUndecided, TimedSafetyOutcome, ZoneCheckLimit, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneReduction, ZoneStats, ZoneStop, ZoneUndecided,
};

/// Why a value-validity engine evaluation stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stop {
    /// A setting's configured bound was exceeded.
    Limit(LimitExceeded),
    /// A scalar accounting counter was denied.
    Meter(Incomplete),
    /// The caller cancelled, or its deadline ended the run.
    Cancelled(CancelCause),
}

/// The value-validity engine's settlement input.
#[derive(Debug)]
pub enum ValueOutcome {
    /// Every assignment established the goal.
    Proved { cases: u64 },
    /// Native replay reproduced a violation.
    Refuted(Box<ReproducedViolation>),
    /// Replay did not reproduce the candidate violation.
    ReplayParity,
    /// No assignment was decisive.
    Vacuous,
    /// The arm established neither a proof nor a violation.
    Undecided,
    /// The configured case limit was reached.
    MaxCases(u64),
    /// Evaluation stopped.
    Stopped(Stop),
    /// The requested form is outside the value engine's supported profile.
    Unsupported {
        /// The claim form.
        form: ClaimForm,
        /// Why the form is unsupported.
        reason: crate::ValueCheckUnsupported,
    },
}

/// The operation-contract engine's settlement input.
#[derive(Debug)]
pub enum ContractOutcome {
    /// Every checked case held.
    Proved { cases: u64 },
    /// Native replay reproduced a violation.
    Refuted(Box<ReproducedContractViolation>, Box<ContractWire>),
    /// Replay did not reproduce the candidate violation.
    ReplayParity,
    /// No case satisfied the premises.
    Vacuous,
    /// The arm established neither a proof nor a violation.
    Undecided,
    /// The case budget was reached before enumeration completed.
    MaxCases(u64),
    /// The caller cancelled or its deadline ended the run.
    Cancelled(CancelCause),
    /// Evaluation stopped under its meter or candidate limit.
    Stopped {
        /// The stop.
        stop: ExpansionStop,
        /// The evaluation meter limits.
        meter: ScalarLimits,
        /// The per-expansion candidate bound.
        max_candidates: u64,
    },
    /// The requested form is outside the contract engine's supported profile.
    Unsupported {
        /// The contract form.
        form: ContractForm,
        /// Why the form is unsupported.
        reason: ContractCheckUnsupported,
    },
    /// A counterexample crosses model boundaries.
    CrossModelState {
        /// The contract form.
        form: ContractForm,
        /// The model identities involved.
        models: Vec<String>,
    },
}
