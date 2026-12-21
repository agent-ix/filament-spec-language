// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: the evaluation entry over a checked package read from its bytes
//! alone. [`BarePackage`] implements [`crate::value::CheckedPackageEvaluation`]
//! for the protocol-slot call (FR-533) and gives
//! [`crate::temporal::evidence::EvidencePackage`] its `from_package` constructor.

pub use crate::value::bare_evaluate_selected_protocol_slot as evaluate_selected_protocol_slot;
pub use crate::value::evaluate_bare_expression;
pub use crate::value::{bare_evaluate_frame as evaluate_frame, PackageOperations};
pub use fsl_package_read::equality_file::ReadEqualityRows;
pub use fsl_package_read::{
    BarePackage, BareSelectionFailure, BareSlot, BareSupply, ReadIdentityRows,
};
