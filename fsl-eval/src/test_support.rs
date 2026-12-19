// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared, finite value limits for evaluator unit tests.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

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

/// Generous value limits and a one-mebibyte builder owner, never cancelled,
/// for fixtures that construct kernel values outside a route.
pub(crate) fn context() -> (Bounds, StorageBudget) {
    (
        Bounds::new(value_limits(), Cancel::new()),
        StorageBudget::new(StorageClass::Builder, 1 << 20),
    )
}

/// Count physical allocation/reallocation requests through the installed failure allocator.
/// The observer owns no allocator and leaves failure injection unchanged.
pub(crate) fn count_allocations(run: impl FnOnce()) -> u64 {
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            let _ = fsv_failing_allocator::end_counting();
        }
    }
    fsv_failing_allocator::begin_counting();
    let scope = Scope;
    run();
    let count = fsv_failing_allocator::end_counting();
    drop(scope);
    u64::try_from(count).expect("physical allocation request count fits u64")
}
