// SPDX-License-Identifier: AGPL-3.0-or-later
//! Caller-owned resources for reference conversion.
//!
//! Reference traversal is bounded by the caller's cancellation and storage
//! reservations. It does not charge model work counters for bytes compared or
//! copied.

/// The route resources one reference conversion runs under.
#[derive(Clone, Copy)]
pub struct ReferenceResources<'a> {
    /// The route's value bounds and cancellation.
    pub bounds: &'a filament_exact::Bounds,
    /// The storage owner every retained byte is reserved from.
    pub storage: &'a filament_exact::StorageBudget,
}

impl<'a> ReferenceResources<'a> {
    /// Resources bounded by caller bounds and storage.
    #[must_use]
    pub const fn new(
        bounds: &'a filament_exact::Bounds,
        storage: &'a filament_exact::StorageBudget,
    ) -> Self {
        Self { bounds, storage }
    }
}
