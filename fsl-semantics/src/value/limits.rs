// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared scalar limits for callers that do not impose a scalar bound.

/// One `u64::MAX`-in-every-field scalar limit for an unbounded caller.
pub(crate) const SCALAR_LIMITS_UNLIMITED: filament_exact::ScalarLimits =
    filament_exact::ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    };
