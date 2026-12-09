// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-296: running a function call on a caller-supplied execution backend.
//!
//! `fsl_replay::spine`'s public surface names no `fsl_eval` path
//! (FR-100-AC-8), so the one request member that takes `fsl_eval`'s backend
//! types lives here, beside the spine rather than in it.

use fsl_eval::execution::{PrepareLimits, SuppliedBackends};

/// The execution backends a caller supplies to [`crate::spine::run`]
/// (FR-296), and the `prepare` limits the chosen backend's `prepare` runs
/// under (FR-279, FR-294).
#[derive(Clone, Copy)]
pub struct ExecutionSupply<'a> {
    /// The supplied backends.
    pub backends: &'a SuppliedBackends<'a>,
    /// The `prepare` limits.
    pub prepare: &'a PrepareLimits,
}
