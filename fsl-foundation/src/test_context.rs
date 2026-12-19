// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bounds and storage owner this crate's tests construct values under.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

/// Generous value limits and a one-mebibyte builder owner, never cancelled.
pub(crate) fn context() -> (Bounds, StorageBudget) {
    let bounds = Bounds::new(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        },
        Cancel::new(),
    );
    (bounds, StorageBudget::new(StorageClass::Builder, 1 << 24))
}
