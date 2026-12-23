// SPDX-License-Identifier: AGPL-3.0-or-later
//! Base-owned outcome frames read by replay-side settlement maps.

pub mod zone;
pub mod zone_data;

/// The settlement frame for value-validity outcomes.
///
/// Producer-specific refusal, stop and form data are parameters so this
/// base type does not depend on any producer's payload types.
#[derive(Debug)]
pub enum ValueOutcome<Refutation, StopReason, Form, Unsupported> {
    /// Every assignment established the goal.
    Proved {
        /// Number of assignments that established the goal.
        cases: u64,
    },
    /// Native replay reproduced a violation.
    Refuted(Refutation),
    /// Replay did not reproduce the candidate violation.
    ReplayParity,
    /// No assignment was decisive.
    Vacuous,
    /// The arm established neither a proof nor a violation.
    Undecided,
    /// The configured case limit was reached.
    MaxCases(u64),
    /// Evaluation stopped.
    Stopped(StopReason),
    /// The requested form is outside the value engine's supported profile.
    Unsupported {
        /// The claim form.
        form: Form,
        /// Why the form is unsupported.
        reason: Unsupported,
    },
}

/// The settlement frame for operation-contract outcomes.
///
/// Producer-specific refusal, replay, cancellation and meter data are
/// parameters so this base type does not depend on producer payloads.
#[derive(Debug)]
pub enum ContractOutcome<Refutation, Wire, Form, Unsupported, Cancelled, StopReason, StepCount> {
    /// Every checked case held.
    Proved {
        /// Number of checked cases that held.
        cases: u64,
    },
    /// Native replay reproduced a violation.
    Refuted(Refutation, Wire),
    /// Replay did not reproduce the candidate violation.
    ReplayParity,
    /// The admitted counterexample has no supported native replay reading.
    ReplayRefused,
    /// No case satisfied the premises.
    Vacuous,
    /// The arm established neither a proof nor a violation.
    Undecided,
    /// The case budget was reached before enumeration completed.
    MaxCases(u64),
    /// The caller cancelled or its deadline ended the run.
    Cancelled(Cancelled),
    /// Evaluation stopped under its meter or candidate limit.
    Stopped {
        /// The stop.
        stop: StopReason,
        /// The evaluation meter limits.
        meter: StepCount,
        /// The per-expansion candidate bound.
        max_candidates: u64,
    },
    /// The requested form is outside the contract engine's supported profile.
    Unsupported {
        /// The contract form.
        form: Form,
        /// Why the form is unsupported.
        reason: Unsupported,
    },
    /// A counterexample crosses model boundaries.
    CrossModelState {
        /// The contract form.
        form: Form,
        /// The model identities involved.
        models: Vec<String>,
    },
}
