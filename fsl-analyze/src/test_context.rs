// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution context tests run a route under.

use filament_exact::{Bounds, Cancel, ValueLimits};
use fsl_eval::context::EvalContext;

/// Finite value limits generous enough for every ordinary fixture.
#[must_use]
pub const fn value_limits() -> ValueLimits {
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

/// The owned bounds of a test route.
pub struct TestRoot {
    bounds: Bounds,
}

impl TestRoot {
    /// Generous limits, never cancelled.
    #[must_use]
    pub fn new() -> Self {
        Self::with_cancel(&Cancel::new())
    }

    /// Generous limits observing `cancel`.
    #[must_use]
    pub fn with_cancel(cancel: &Cancel) -> Self {
        Self::with_limits(value_limits(), cancel)
    }

    /// The given value limits observing `cancel`.
    #[must_use]
    pub fn with_limits(limits: ValueLimits, cancel: &Cancel) -> Self {
        Self {
            bounds: fsl_replay_spine::route::route_bounds(limits, cancel),
        }
    }

    /// The context a route under test borrows.
    #[must_use]
    pub fn exec(&self) -> EvalContext<'_> {
        fsl_replay_spine::route::route_ctx(&self.bounds, filament_eval::StorageLimits::default())
    }
}

impl Default for TestRoot {
    fn default() -> Self {
        Self::new()
    }
}
