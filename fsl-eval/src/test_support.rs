// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared, finite scalar limits for evaluator unit tests.

use filament_exact::ScalarLimits;

pub(crate) const fn scalar_limits() -> ScalarLimits {
    ScalarLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
        work_units: 10_000_000,
        result_units: 10_000_000,
        projection_bytes: 67_108_864,
    }
}
