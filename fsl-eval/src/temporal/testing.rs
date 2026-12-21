// SPDX-License-Identifier: AGPL-3.0-or-later
//! Execution contexts for the temporal unit tests.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, ValueLimits};

use crate::context::{EvalContext, StorageSettings};

/// The `storage.*` settings a storage stop in a temporal test names.
const SETTINGS: StorageSettings = StorageSettings {
    builder: "storage.builder_bytes",
    pending: "storage.pending_bytes",
};

/// Value limits wide enough for every temporal fixture.
pub(crate) const fn value_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 1 << 16,
        decimal_digits: 1 << 12,
        scale_expansion: 1 << 12,
        text_input_bytes: 1 << 20,
        text_scalars: 1 << 20,
        normalized_scalars: 1 << 20,
        unit_edges: 1 << 10,
        value_occurrences: 1 << 24,
    }
}

/// Bounds wide enough for every temporal fixture, never cancelled.
pub(crate) fn bounds() -> Bounds {
    Bounds::new(value_limits(), Cancel::new())
}

/// Run `body` under the context of one test route over `bounds`.
pub(crate) fn with_context<R>(bounds: &Bounds, body: impl FnOnce(&mut EvalContext<'_>) -> R) -> R {
    let mut ctx = EvalContext::route_root(
        bounds,
        StorageLimits {
            pending_bytes: 64 << 20,
            builder_bytes: 64 << 20,
        },
        SETTINGS,
    );
    body(&mut ctx)
}
