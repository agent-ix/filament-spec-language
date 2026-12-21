// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bounds and storage owner tests construct kernel values under: generous
//! limits, a one-mebibyte builder owner, never cancelled.

use filament_exact::{
    Bounds, Cancel, Identifier, NodeKey, PathSegment, Stop, StorageBudget, StorageClass,
    ValueLimits,
};

/// Generous value limits and a builder owner, never cancelled.
#[must_use]
pub fn context() -> (Bounds, StorageBudget) {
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

/// A node key under the test limits.
///
/// # Errors
///
/// The kernel [`Stop`] when the key cannot be built.
pub fn node_key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> Result<NodeKey, Stop> {
    let (bounds, storage) = context();
    NodeKey::construct(package.to_owned(), path, ordinal, &bounds, &storage)
}

/// A one-text-segment node key under the test limits.
///
/// # Panics
///
/// When the key cannot be built under the test limits.
#[must_use]
pub fn simple_key(package: &str, name: &str) -> NodeKey {
    node_key(package, vec![PathSegment::Text(name.to_owned())], 0).expect("a test node key")
}

/// A lexical identifier under the test limits.
///
/// # Panics
///
/// When `name` is not an identifier.
#[must_use]
pub fn identifier(name: &str) -> Identifier {
    let (bounds, storage) = context();
    Identifier::construct(name.to_owned(), &bounds, &storage).expect("a test identifier")
}
