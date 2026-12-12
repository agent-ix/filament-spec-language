// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-201's layer-6 certificate checker over an FR-098 replay request.

use crate::{ExactProbabilityCertificateCheck, ProbabilitySourceError};

/// The result of checking a probability certificate for an admitted request.
///
/// This is the same result type as the checker core, including the typed
/// `NoInitialState` and `NoInstance` outcomes.
pub type CertificateCheck = ExactProbabilityCertificateCheck;

/// Source recompile, subject admission, or certificate checking refused.
#[derive(Debug, thiserror::Error)]
pub enum ProbabilityCertificateWireError {
    /// Source recompile, subject admission, or certificate checking refused.
    #[error(transparent)]
    Check(#[from] ProbabilitySourceError),
}
