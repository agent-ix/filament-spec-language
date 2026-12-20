// SPDX-License-Identifier: AGPL-3.0-or-later
//! The route context the zone unit tests run under.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};
use fsl_foundation::exec::StorageOwner;

/// Value bounds that no test model reaches, over `cancel`.
pub(crate) fn bounds(cancel: Cancel) -> Bounds {
    Bounds::new(
        ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 12,
            scale_expansion: 1 << 12,
            text_input_bytes: 1 << 20,
            text_scalars: 1 << 20,
            normalized_scalars: 1 << 20,
            unit_edges: 1 << 10,
            value_occurrences: 1 << 20,
        },
        cancel,
    )
}

/// A retained-byte owner no test model fills.
pub(crate) fn owner() -> StorageOwner {
    StorageOwner::new(
        StorageBudget::new(StorageClass::Retained, 1 << 30),
        "analysis.retained_bytes",
    )
}
