// SPDX-License-Identifier: AGPL-3.0-or-later
//! The [`AdmissionFailure`] constructors of model simulation.

use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionFailure;

use super::record;

/// Builds a refused admission from its typed record.
pub(super) fn refused(
    code: Code,
    cause: &'static str,
    fields: &[(&'static str, String)],
) -> AdmissionFailure {
    AdmissionFailure::Refused(Box::new(record(code, cause, fields)))
}

/// Builds an admission fault for model simulation.
pub(in crate::simulation) fn fault(invariant: &'static str) -> AdmissionFailure {
    AdmissionFailure::Fault(crate::fault::identity("model-simulation", invariant))
}
