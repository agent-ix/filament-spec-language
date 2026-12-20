// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route root a benchmark evaluates under: ample value limits over a
//! handle nothing cancels, and the byte bound of the route's storage owners.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, Stop, StorageBudget, StorageClass, Value, ValueLimits};
use fsl_eval::context::{EvalContext, StorageSettings};

/// The `storage.*` settings a storage stop of a benchmark route names.
const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// The byte bound of each of the benchmark route's storage owners.
const STORAGE_BYTES: u64 = 1 << 30;

/// Bounds over `limits` with a handle nothing cancels.
#[must_use]
pub fn bounds(limits: ValueLimits) -> Bounds {
    Bounds::new(limits, Cancel::new())
}

/// A builder owner for constructing fixtures outside a route.
#[must_use]
pub fn builder() -> StorageBudget {
    StorageBudget::new(StorageClass::Builder, STORAGE_BYTES)
}

/// A route-root context over `bounds` and the benchmark route's storage.
#[must_use]
pub fn root(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: STORAGE_BYTES,
            builder_bytes: STORAGE_BYTES,
        },
        SETTINGS,
    )
}

/// An owned copy of `values`, admitted under `bounds` and `storage`.
///
/// # Errors
///
/// The stop of a copy that reached its bounds or storage.
pub fn copy_values(
    values: &[Value],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    values
        .iter()
        .map(|value| value.checked_copy(bounds, storage))
        .collect()
}
