// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a global structure was not built (ADR-039 rank 0). The package reader
//! that builds it stays in the parent module.

use filament_contract_model::CheckedNodeId;
use filament_exact::CancelCause;
use fsl_package_read::protocol_view::ViewRefusal;

use crate::protocol_analysis::vocabulary::RunLimit;

/// Why a structure was not built.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum StructureError {
    /// A protocol read refused.
    #[error(transparent)]
    View(#[from] ViewRefusal),
    /// A node the view named is not in the package.
    #[error("the package holds no node {0:?}")]
    UnknownNode(CheckedNodeId),
    /// A run limit stopped the build.
    #[error("the structure build reached {} = {}", .0.limit.as_str(), .0.value)]
    Limit(RunLimit),
    /// The caller cancelled while a covering edge was charged.
    #[error("the structure build was cancelled: {0:?}")]
    Cancelled(CancelCause),
}
