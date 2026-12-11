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
    /// Admitted native work and storage.
    pub ledger: filament_contract_model::NativeJoinBudget,
    /// Cancellation identity shared with the source checker.
    pub cancel: filament_exact::Cancel,
    /// First refused source-use locus.
    pub first_denial: Option<fsl_semantics::check::SourceUseLocus>,
    /// Identity of the graph prepared under this state.
    pub prepared_graph: Option<fsl_semantics::check::SourceUseIdentity>,
    /// State shared by a retained source-use grant.
    pub retention_grant: Option<Arc<Mutex<UseEmissionBudgetState>>>,
}
