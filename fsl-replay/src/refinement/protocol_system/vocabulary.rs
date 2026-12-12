// SPDX-License-Identifier: AGPL-3.0-or-later
//! The admitted protocol system's memory-model variant (ADR-039 rank 0). The
//! abstract transition system that executes it stays in the parent module.

use fsl_eval::simulation::protocol::{ProtocolSystem, Ra, Sc, Tso};
use fsl_foundation::budget::Budget;
use ix_trace_rs::implements;

use crate::refinement::vocabulary::RequiredTemporalFairness;

use crate::model_check::limits::ReachedLimit;

/// The abstract protocol transition system used by refinement.
pub struct AbstractProtocolSystem<'a> {
    /// The admitted concrete protocol execution variant.
    pub inner: ProtocolSystemKind<'a>,
    /// The admitted operation fairness rows and their source identities.
    pub required_temporal_fairness: Vec<RequiredTemporalFairness>,
    /// The original transition and retained-byte ledgers.
    pub replay_transitions: ReplayTransitions,
    /// The protocol the fairness set is rebuilt for.
    pub protocol: String,
    /// The resolved memory that governs the protocol's `parallel`s.
    pub memory: fsl_eval::simulation::protocol::ResolvedMemory,
}

impl AbstractProtocolSystem<'_> {
    /// Return the declared name of this protocol system.
    #[implements("FR-630-AC-13")]
    pub fn protocol_name(&self) -> &str {
        &self.protocol
    }

    /// The checked fairness rows with each row's exact clause identity.
    pub fn required_temporal_fairness(&self) -> &[RequiredTemporalFairness] {
        &self.required_temporal_fairness
    }
}

/// The original transition and retained-byte allowance of one replay.
#[derive(Debug)]
pub struct ReplayTransitions {
    /// The original transition ceiling.
    pub max: std::cell::Cell<u64>,
    /// Transitions already charged to this ledger.
    pub consumed: std::cell::Cell<u64>,
    /// The original retained-byte ledger.
    pub retained: std::cell::RefCell<Budget>,
}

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
