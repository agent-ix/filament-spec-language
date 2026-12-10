// SPDX-License-Identifier: AGPL-3.0-or-later
//! The result value of a refused call site. The envelope types carry the
//! refusal's code, not [`CallSiteRefusal`], so the conversion belongs to the
//! rank that owns the refusal (ADR-039 criterion 2).

use ix_trace_rs::implements;

use crate::call_site::CallSiteRefusal;
use crate::proof_result::{DeclineCode, ProofRefusalCause, TerminalValue};

/// FR-121's call-site-refusal row, for a refusal before any backend run: the
/// obligation's own input is refused, so a non-fault refusal settles
/// `Declined` with cause `InvalidInput` and the refusal's own code
/// ([`CallSiteRefusal::code`]); [`CallSiteRefusal::Fault`] settles
/// [`TerminalValue::Failed`], so a defect stays a tool failure.
impl From<&CallSiteRefusal> for TerminalValue {
    #[implements("FR-121-AC-17")]
    fn from(refusal: &CallSiteRefusal) -> Self {
        match refusal {
            CallSiteRefusal::Fault(_) => Self::Failed,
            CallSiteRefusal::Compile { .. }
            | CallSiteRefusal::ModelIntake { .. }
            | CallSiteRefusal::DependencyInput(_)
            | CallSiteRefusal::Import { .. }
            | CallSiteRefusal::Dependency { .. }
            | CallSiteRefusal::UnknownFunction { .. }
            | CallSiteRefusal::UnknownOperation { .. }
            | CallSiteRefusal::NotAnOperationOwner { .. }
            | CallSiteRefusal::AmbiguousOperation { .. }
            | CallSiteRefusal::UnknownClause { .. }
            | CallSiteRefusal::UnknownField { .. }
            | CallSiteRefusal::UnknownPopulation { .. }
            | CallSiteRefusal::UnknownImport { .. }
            | CallSiteRefusal::UnknownImportedFunction { .. }
            | CallSiteRefusal::NotImportable { .. } => Self::Declined {
                cause: ProofRefusalCause::InvalidInput,
                code: DeclineCode::Fsl(refusal.code()),
            },
        }
    }
}
