// SPDX-License-Identifier: AGPL-3.0-or-later
//! Route roots: where a replay, check or call builds the execution context.
//!
//! A route root takes the request's value limits and the caller's cancellation
//! handle, builds the immutable [`Bounds`] once, and borrows an [`Exec`] over
//! them. Nested work receives that `&Exec`; nothing below a route root builds
//! its own context. The handle must already carry the caller's deadline
//! (rule R5): a root never disables it.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use fsl_foundation::exec::{Exec, StorageOwner};

/// The default live byte bound of a route's builder storage.
pub const DEFAULT_BUILDER_BYTES: u64 = 256 * 1024 * 1024;

/// The setting a builder storage stop of a route names.
pub const BUILDER_BYTES_SETTING: &str = "storage.builder_bytes";

/// The bounds of one route: the request's value limits over the caller's
/// cancellation handle.
#[must_use]
pub fn route_bounds(limits: ValueLimits, cancel: &Cancel) -> Bounds {
    Bounds::new(limits, cancel.clone())
}

/// The context of one route, over `bounds`, with its own builder storage.
#[must_use]
pub fn route_exec(bounds: &Bounds) -> Exec<'_> {
    Exec::route_root(
        bounds,
        StorageOwner::new(
            StorageBudget::new(StorageClass::Builder, DEFAULT_BUILDER_BYTES),
            BUILDER_BYTES_SETTING,
        ),
    )
}

/// The `storage.*` settings a route's evaluator storage owners name.
pub const STORAGE_SETTINGS: fsl_eval::context::StorageSettings =
    fsl_eval::context::ROUTE_STORAGE_SETTINGS;

/// The evaluator context of one route, over `bounds`, with builder and
/// pending storage of the request's `storage` limits: a route root takes
/// its storage limits from the caller, never from a local default.
#[must_use]
pub fn route_ctx(
    bounds: &Bounds,
    storage: filament_eval::StorageLimits,
) -> fsl_eval::context::EvalContext<'_> {
    fsl_eval::context::EvalContext::route_root(bounds, storage, STORAGE_SETTINGS)
}

/// The evaluator context of one route over the caller's existing storage
/// ledger. The builder and pending paths share `storage`; no new budget is
/// created at this boundary. `cancel` must be the handle used to construct
/// `bounds`; the context observes the handle held by `bounds`.
#[must_use]
pub fn route_ctx_with_owner<'b>(
    bounds: &'b Bounds,
    storage: StorageBudget,
    _cancel: &Cancel,
) -> fsl_eval::context::EvalContext<'b> {
    fsl_eval::context::EvalContext::route_root_with_owner(bounds, storage)
}

/// Finite value limits that fit every fixture, for tests that build values.
#[cfg(any(test, feature = "test-support"))]
#[must_use]
pub fn test_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 16,
        scale_expansion: 1 << 16,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 10,
        value_occurrences: 1 << 20,
    }
}

/// The bounds of a test route that is never cancelled.
#[cfg(any(test, feature = "test-support"))]
#[must_use]
pub fn test_bounds() -> Bounds {
    route_bounds(test_limits(), &Cancel::new())
}
