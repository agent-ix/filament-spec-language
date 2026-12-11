// SPDX-License-Identifier: AGPL-3.0-or-later
//! The admitted protocol system's memory-model variant (ADR-039 rank 0). The
//! abstract transition system that executes it stays in the parent module.

use fsl_eval::simulation::protocol::{ProtocolSystem, Ra, Sc, Tso};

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
