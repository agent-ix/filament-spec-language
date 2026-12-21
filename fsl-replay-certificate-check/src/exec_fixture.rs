// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only route roots: finite value limits, a live byte owner and the
//! caller's cancellation handle, the way a production route root builds them.

use filament_eval::StorageLimits;
use filament_exact::{Bounds, Cancel, Integer, Rational, StorageBudget, StorageClass, ValueLimits};
use fsl_eval::context::{EvalContext, StorageSettings};
use fsl_foundation::exec::{Exec, StorageOwner};

/// Finite value limits generous enough for every fixture in this crate.
pub(crate) const LIMITS: ValueLimits = ValueLimits {
    integer_bits: 1 << 20,
    decimal_digits: 1 << 16,
    scale_expansion: 1 << 16,
    text_input_bytes: 1 << 20,
    text_scalars: 1 << 20,
    normalized_scalars: 1 << 20,
    unit_edges: 1 << 10,
    value_occurrences: 1 << 20,
};

/// Retained bytes a fixture root allows unless a test names its own.
pub(crate) const RETAINED_BYTES: u64 = 1 << 30;

/// The setting a fixture root's storage stop names.
pub(crate) const RETAINED_SETTING: &str = "storage.retained_bytes";

/// The owner of one test route's bounds. [`Root::exec`] borrows it.
pub(crate) struct Root {
    bounds: Bounds,
    retained_bytes: u64,
}

impl Root {
    /// A root with the default fixture limits and its own handle.
    pub(crate) fn new() -> Self {
        Self::with_cancel(&Cancel::new())
    }

    /// A root that observes `cancel`.
    pub(crate) fn with_cancel(cancel: &Cancel) -> Self {
        Self::with_limits(LIMITS, cancel)
    }

    /// A root with explicit value limits that observes `cancel`.
    pub(crate) fn with_limits(limits: ValueLimits, cancel: &Cancel) -> Self {
        Self {
            bounds: Bounds::new(limits, cancel.clone()),
            retained_bytes: RETAINED_BYTES,
        }
    }

    /// The same root with a smaller or larger retained-byte bound.
    pub(crate) fn with_retained_bytes(mut self, bytes: u64) -> Self {
        self.retained_bytes = bytes;
        self
    }

    /// The route's execution context.
    pub(crate) fn exec(&self) -> Exec<'_> {
        let budget = StorageBudget::new(StorageClass::Retained, self.retained_bytes);
        Exec::route_root(&self.bounds, StorageOwner::new(budget, RETAINED_SETTING))
    }

    /// The evaluator context for a fixture route, with storage owned under
    /// the same retained-byte allowance as its route root.
    pub(crate) fn ctx(&self) -> EvalContext<'_> {
        EvalContext::route_root(
            &self.bounds,
            StorageLimits {
                pending_bytes: self.retained_bytes,
                builder_bytes: self.retained_bytes,
            },
            StorageSettings {
                builder: RETAINED_SETTING,
                pending: RETAINED_SETTING,
            },
        )
    }
}

/// An integer admitted under a fresh test route's value and storage limits.
pub(crate) fn fixture_integer(value: i64) -> Integer {
    let root = Root::new();
    let ctx = root.ctx();
    crate::certificate::exact_ops::copy_integer(&Integer::from(value), &ctx)
        .expect("fixture integer fits its bounded route")
}

/// A rational admitted under a fresh test route's value and storage limits.
pub(crate) fn fixture_rational(numerator: i64, denominator: i64) -> Rational {
    let root = Root::new();
    let ctx = root.ctx();
    crate::certificate::exact_ops::ratio(
        &Integer::from(numerator),
        &Integer::from(denominator),
        &ctx,
    )
    .expect("fixture rational fits its bounded route")
}

/// An integer copy admitted under a fresh test route's value and storage limits.
pub(crate) fn copy_integer(value: &Integer) -> Integer {
    let root = Root::new();
    let ctx = root.ctx();
    crate::certificate::exact_ops::copy_integer(value, &ctx)
        .expect("fixture integer copy fits its bounded route")
}

/// A rational copy admitted under a fresh test route's value and storage limits.
pub(crate) fn copy_rational(value: &Rational) -> Rational {
    let root = Root::new();
    let ctx = root.ctx();
    crate::certificate::exact_ops::copy_rational(value, &ctx)
        .expect("fixture rational copy fits its bounded route")
}
