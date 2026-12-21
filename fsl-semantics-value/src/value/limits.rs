// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared value limits for callers that do not impose a value bound.

/// One `u64::MAX`-in-every-field value limit for an unbounded caller.
pub const VALUE_LIMITS_UNLIMITED: filament_exact::ValueLimits = filament_exact::ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};
