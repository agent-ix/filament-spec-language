// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route root the simulation unit tests walk under: generous value limits
//! over a never-cancelled handle, and the context built over them.
//!
//! Other crates' tests reach [`with_ctx`] through the `test-support` feature,
//! which only dev-dependencies and other `test-support` features enable.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, ValueLimits};

use crate::context::{EvalContext, StorageSettings};

/// The `storage.*` settings the test route's owners name.
pub(crate) const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// Generous value limits for fixtures that are not about a limit.
pub(crate) const fn limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
    }
}

/// Bounds over [`limits`] with a handle nothing cancels.
pub(crate) fn bounds() -> Bounds {
    Bounds::new(limits(), Cancel::new())
}

/// The two storage owners' byte bounds of the test route.
pub(crate) const fn storage() -> StorageLimits {
    StorageLimits {
        pending_bytes: 64 * 1024 * 1024,
        builder_bytes: 64 * 1024 * 1024,
    }
}

/// A route-root context over `bounds`.
pub(crate) fn root(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(bounds, storage(), SETTINGS)
}

/// Run `body` under a fresh route-root context over [`bounds`]: generous
/// value and storage limits, never cancelled.
pub fn with_ctx<R>(body: impl FnOnce(&mut EvalContext<'_>) -> R) -> R {
    let bounds = bounds();
    let mut ctx = root(&bounds);
    body(&mut ctx)
}
