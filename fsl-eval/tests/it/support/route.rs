// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route root an integration test evaluates under: generous value limits
//! over a handle nothing cancels, the two storage owners' byte bounds, and
//! the small bounds a refusal-outcome test stops against.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, CancelCause, StorageBudget, StorageClass, ValueLimits};
use fsl_eval::context::{EvalContext, StorageSettings};

/// The `storage.*` settings a storage stop of a test route names.
pub(crate) const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// Value limits wide enough for every fixture that is not about a limit.
pub(crate) const LIMITS: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 20,
    scale_expansion: 1 << 20,
    text_input_bytes: 1 << 24,
    text_scalars: 1 << 24,
    normalized_scalars: 1 << 24,
    unit_edges: 1 << 16,
    value_occurrences: 1 << 24,
};

/// The byte bound of each of the test route's storage owners.
pub(crate) const STORAGE_BYTES: u64 = 256 << 20;

/// Bounds over [`LIMITS`] with a handle nothing cancels.
pub(crate) fn bounds() -> Bounds {
    Bounds::new(LIMITS, Cancel::new())
}

/// Bounds over `limits` with a handle nothing cancels.
pub(crate) fn bounds_of(limits: ValueLimits) -> Bounds {
    Bounds::new(limits, Cancel::new())
}

/// Bounds over [`LIMITS`] whose handle was cancelled with `cause` before
/// any work starts.
pub(crate) fn cancelled(cause: CancelCause) -> Bounds {
    let cancel = Cancel::new();
    cancel.cancel(cause);
    Bounds::new(LIMITS, cancel)
}

/// Both storage owners of the test route at [`STORAGE_BYTES`].
pub(crate) const fn storage() -> StorageLimits {
    StorageLimits {
        pending_bytes: STORAGE_BYTES,
        builder_bytes: STORAGE_BYTES,
    }
}

/// A builder owner of `bytes`, for a kernel operation outside a route or a
/// refusal-outcome test against a small bound.
pub(crate) fn builder(bytes: u64) -> StorageBudget {
    StorageBudget::new(StorageClass::Builder, bytes)
}

/// A route-root context over `bounds` and the test route's storage.
pub(crate) fn root(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(bounds, storage(), SETTINGS)
}

/// A route-root context over `bounds` whose two owners hold `bytes` each.
pub(crate) fn root_with_storage(bounds: &Bounds, bytes: u64) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: bytes,
            builder_bytes: bytes,
        },
        SETTINGS,
    )
}

/// Run `body` under a fresh route-root context over [`bounds`].
pub(crate) fn with_ctx<R>(body: impl FnOnce(&mut EvalContext<'_>) -> R) -> R {
    let bounds = bounds();
    let mut ctx = root(&bounds);
    body(&mut ctx)
}
