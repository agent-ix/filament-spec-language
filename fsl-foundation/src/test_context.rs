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

use alloc::string::String;
use alloc::vec::Vec;
use filament_exact::{Location, NodeKey, Origin, PathSegment, Role, Stop};

/// A node key under the test limits, the way the removed unbounded `new` built it.
pub(crate) fn node_key(
    package: &str,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, Stop> {
    let (bounds, storage) = context();
    NodeKey::construct(String::from(package), path, ordinal, &bounds, &storage)
}

/// An occurrence origin under the test limits.
pub(crate) fn origin(role: &str, ordinal: u64) -> Origin {
    let (bounds, storage) = context();
    let role = Role::construct(String::from(role), &bounds, &storage).expect("test role");
    Origin::construct(role, ordinal, &bounds, &storage).expect("test origin")
}

/// A location under the test limits.
pub(crate) fn location(node: NodeKey, origin: Origin) -> Location {
    let (bounds, storage) = context();
    Location::construct(node, origin, &bounds, &storage).expect("test location")
}
