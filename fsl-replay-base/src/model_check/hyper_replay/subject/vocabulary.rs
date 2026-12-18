// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain request data shared by the hyper replay facade and engine callers.

use filament_exact::{Cancel, ScalarLimits};
use crate::budget::Budget;

use crate::certificate::subject::CheckedProductSubject;

/// The checked owner and native per-alias bindings of one hyper claim.
/// Alias order and semantic readers are reconstructed from `claim`.
pub struct HyperReplayRequest<'p, 'r> {
    /// Original checked owner, claim occurrence and per-alias inputs.
    pub subject: CheckedProductSubject<'p>,
    /// The selected native parameter names and universe keys, in declaration order.
    pub instance: Vec<(String, String)>,
    /// Original per-expression accounting limits.
    pub meter: ScalarLimits,
    /// Original witness-set bound.
    pub max_witness_set: u64,
    /// The caller's effective identity limits.
    pub identity: filament_semantic_value::identity_limits::IdentityLimits,
    /// Original reachable-state bound for closed execution replay.
    pub max_states: u64,
    /// Original invocation cancellation handle.
    pub cancel: &'r Cancel,
    /// The originating item's retained-working-state R ledger, when available.
    pub retained: Option<&'r Budget>,
}
