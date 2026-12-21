// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source-use budget state retained by `CheckedPackage`.

#[cfg(feature = "std")]
use alloc::sync::Arc;
#[cfg(feature = "std")]
use std::sync::Mutex;

/// Caller-owned source-use budget state retained by the checked package.
///
/// Budget preparation and charging are operations of `fsl-package-write`.
#[cfg(feature = "std")]
#[doc(hidden)]
pub struct UseEmissionBudgetState {
    /// Value bounds and cancellation shared with the source checker.
    pub bounds: filament_exact::Bounds,
    /// The emission's live storage owner.
    pub storage: filament_exact::StorageBudget,
    /// The emission setting recorded when selecting this operation.
    pub use_location_storage: u64,
    /// Identity of the graph prepared under this state.
    pub prepared_graph: Option<fsl_semantics::check::SourceUseIdentity>,
    /// State shared by a retained source-use grant.
    pub retention_grant: Option<Arc<Mutex<UseEmissionBudgetState>>>,
}

/// The identity of a source operation, without access to its mutable state.
#[cfg(feature = "std")]
#[doc(hidden)]
pub struct SourceUseOwnerIdentity(Arc<Mutex<UseEmissionBudgetState>>);

#[cfg(feature = "std")]
impl SourceUseOwnerIdentity {
    /// Keep the operation live through the ownership check at link.
    pub fn of(owner: &Arc<Mutex<UseEmissionBudgetState>>) -> Self {
        Self(Arc::clone(owner))
    }

    /// Check that the package retained the original source operation.
    pub fn matches(&self, owner: &Arc<Mutex<UseEmissionBudgetState>>) -> bool {
        Arc::ptr_eq(&self.0, owner)
    }
}
