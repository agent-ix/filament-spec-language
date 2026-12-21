// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route root an integration test runs a route under: generous value
//! limits over a cancellation handle, and the evaluator context built over
//! them.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, ValueLimits};
use fsl_eval::context::EvalContext;
use fsl_replay_base::test_support::prelude::FixtureContext;

/// The byte bound of each storage owner of a test route.
pub(crate) const STORAGE_BYTES: u64 = 256 << 20;

/// Finite value limits generous enough for every ordinary fixture.
pub(crate) const fn value_limits() -> ValueLimits {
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

/// The two storage owners of a test route at [`STORAGE_BYTES`].
pub(crate) const fn storage() -> StorageLimits {
    StorageLimits {
        pending_bytes: STORAGE_BYTES,
        builder_bytes: STORAGE_BYTES,
    }
}

/// The owned bounds of a test route; each [`TestRoot::exec`] is a fresh
/// route-root context over them.
pub(crate) struct TestRoot {
    fixture: FixtureContext,
}

impl TestRoot {
    /// Generous limits, never cancelled.
    pub(crate) fn new() -> Self {
        Self {
            fixture: FixtureContext::new(),
        }
    }

    /// Generous limits observing `cancel`.
    pub(crate) fn with_cancel(cancel: &Cancel) -> Self {
        Self {
            fixture: FixtureContext::new().with_cancel(cancel.clone()),
        }
    }

    /// The given value limits observing `cancel`.
    pub(crate) fn with_limits(limits: ValueLimits, cancel: &Cancel) -> Self {
        Self {
            fixture: FixtureContext::new()
                .with_limits(limits)
                .with_cancel(cancel.clone()),
        }
    }

    /// The bounds a route under test shares.
    pub(crate) fn bounds(&self) -> &Bounds {
        self.fixture.bounds()
    }

    /// A fresh route-root context over the bounds, with both storage owners
    /// at [`STORAGE_BYTES`].
    pub(crate) fn exec(&self) -> EvalContext<'_> {
        fsl_replay_spine::route::route_ctx(self.fixture.bounds(), storage())
    }
}
