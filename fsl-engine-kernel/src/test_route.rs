// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route root the unit tests of this crate run under: generous value
//! limits over a handle nothing cancels, and the context built over them.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, ValueLimits};
use fsl_eval::context::{EvalContext, StorageSettings};

/// Value limits no test model reaches.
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

/// A route-root context over `bounds`.
pub(crate) fn root(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(
        bounds,
        StorageLimits::default(),
        StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}
