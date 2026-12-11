// SPDX-License-Identifier: AGPL-3.0-or-later
//! The admitted protocol system's memory-model variant (ADR-039 rank 0). The
//! abstract transition system that executes it stays in the parent module.

use fsl_eval::simulation::protocol::{ProtocolSystem, Ra, Sc, Tso};
use fsl_foundation::budget::Budget;

use crate::model_check::limits::ReachedLimit;

/// The admitted protocol system's selected memory model.
pub enum ProtocolSystemKind<'a> {
    /// Sequential consistency.
    Sc(ProtocolSystem<'a, Sc>),
    /// Total store order.
    Tso(ProtocolSystem<'a, Tso>),
    /// Release-acquire.
    Ra(ProtocolSystem<'a, Ra>),
}

/// Why a replay charge was not made.
#[derive(Debug)]
pub enum ReplayStop {
    /// A limit of the replay's allowance was reached.
    Limit(ReachedLimit),
    /// The run was cancelled; it decides nothing.
    Cancelled,
    /// The byte charge could not be accounted (an internal fault).
    Fault,
}

/// The total protocol-closure allowance of one replay, and what its checks
/// have used so far: transitions, and the bytes its stored closure paths
/// retain (`analysis.retained_bytes`). A system nobody bounded runs under the
/// published defaults of `model_check.max_transitions` and
/// `analysis.retained_bytes` (FR-255), so a direct caller of
/// `check_protocol_initial` and `check_protocol_step` is limited too.
#[derive(Debug)]
pub struct ReplayTransitions {
    /// The original transition ceiling.
    pub max: std::cell::Cell<u64>,
    /// Transitions already charged to this ledger.
    pub consumed: std::cell::Cell<u64>,
    /// The original retained-byte ledger.
    pub retained: std::cell::RefCell<Budget>,
}
