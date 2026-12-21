// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route context the zone unit tests run under.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use fsl_foundation::exec::StorageOwner;

/// Value bounds that no test model reaches, over `cancel`.
pub(crate) fn bounds(cancel: Cancel) -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 12,
            scale_expansion: 1 << 12,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        },
        cancel,
    )
}

/// A retained-byte owner no test model fills.
pub(crate) fn owner() -> StorageOwner {
    StorageOwner::new(
        StorageBudget::new(StorageClass::Retained, 1 << 30),
        "analysis.retained_bytes",
    )
}

/// Exact arithmetic under the test bounds and a storage no test model fills.
pub(crate) fn numbers() -> crate::numbers::Numbers<'static> {
    static CONTEXT: std::sync::OnceLock<(Bounds, StorageBudget)> = std::sync::OnceLock::new();
    let (bounds, storage) = CONTEXT.get_or_init(|| {
        (
            bounds(Cancel::new()),
            StorageBudget::new(StorageClass::Retained, 1 << 30),
        )
    });
    crate::numbers::Numbers::under(bounds, storage)
}

/// A route-root evaluation context over `bounds`.
pub(crate) fn context(bounds: &Bounds) -> fsl_eval::context::EvalContext<'_> {
    fsl_eval::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}
