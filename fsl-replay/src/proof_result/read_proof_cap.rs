// SPDX-License-Identifier: AGPL-3.0-or-later
//! Byte-read certification policy over the original admitted proof source.

use std::sync::Arc;

use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use ix_trace_rs::implements;

use super::{Certification, ProofBasis, TerminalRecord, TerminalValue};

#[cfg(test)]
mod tests;

/// An original proof source with a separate effective certification ceiling.
/// Cloning shares only its already admitted handle and fixed scalar metadata.
#[derive(Clone, Debug)]
pub struct RetainedProofView {
    original: Arc<TerminalValue>,
    certification: Certification,
}

impl RetainedProofView {
    /// Borrow the original native proof, including its certified provenance.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn original_value(&self) -> &TerminalValue {
        self.original.native_value()
    }

    /// Borrow the unchanged original proof basis.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn basis(&self) -> &ProofBasis {
        self.original
            .proof_basis()
            .expect("the source was checked as a proof")
    }

    /// The effective certification after request-byte admission.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn certification(&self) -> Certification {
        self.certification
    }

    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(crate) fn source(&self) -> &Arc<TerminalValue> {
        &self.original
    }

    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(super) fn into_parts(self) -> (Arc<TerminalValue>, Certification) {
        (self.original, self.certification)
    }
}

impl TerminalValue {
    /// Borrow a proof's original basis and its effective certification through
    /// either source sharing or the checked request-byte certification view.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn proof_view(&self) -> Option<(&ProofBasis, Certification)> {
        match self.native_value() {
            Self::Proved {
                basis,
                certification,
            } => Some((basis, *certification)),
            Self::ProofView(view) => Some((view.basis(), view.certification())),
            _ => None,
        }
    }

    /// The original admitted proof source used by the canonical basis writer.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(crate) fn proof_source(&self) -> Option<&Arc<TerminalValue>> {
        match self {
            Self::Shared(source) if self.proof_view().is_some() => Some(source),
            Self::ProofView(view) => Some(view.source()),
            _ => None,
        }
    }

    /// Cap a certified proof read from bytes without copying its native basis.
    /// An existing admitted source handle moves unchanged. An owned proof's
    /// original source is retained only after this actual owner admits it.
    /// Other certifications and non-proofs are unchanged; no verdict changes.
    ///
    /// # Errors
    /// Returns the exact original value and request-owner denial before any
    /// allocation or source move if owned-source retention is refused.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn try_cap_certification_from_bytes(
        self,
        owner: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        if self.certification() != Some(Certification::Certified) {
            return Ok(self);
        }
        let original = match self {
            Self::Shared(original) => original,
            original => {
                if let Err(failure) = owner.admit_output_materialization(Self::retention_bytes()) {
                    return Err((original, failure));
                }
                Arc::new(original)
            }
        };
        Ok(Self::ProofView(RetainedProofView {
            original,
            certification: Certification::Uncertified,
        }))
    }
}

impl<D> TerminalRecord<D> {
    /// Cap only byte-read proof certification while preserving all original
    /// record metadata, diagnostics, warnings, and the proof source itself.
    ///
    /// # Errors
    /// Returns the original complete record and actual owner denial before
    /// allocating storage for a previously unshared proof source.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn try_cap_certification_from_bytes(
        self,
        owner: &mut OutputAdmission,
    ) -> Result<Self, (Self, OutputAdmissionFailure)> {
        match self.value.try_cap_certification_from_bytes(owner) {
            Ok(value) => Ok(Self { value, ..self }),
            Err((value, failure)) => Err((Self { value, ..self }, failure)),
        }
    }
}
