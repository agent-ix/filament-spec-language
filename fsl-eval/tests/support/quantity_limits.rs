// SPDX-License-Identifier: AGPL-3.0-or-later
//! The unbounded scalar limits of the quantity tests. The qualification binary
//! loads this file as `crate::quantity_literals`; the binary that holds the
//! quantity literal tests (`it/quantity_literals.rs`) re-exports it.

use filament_exact::ScalarLimits;

pub(crate) const UNLIMITED: ScalarLimits = ScalarLimits {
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
