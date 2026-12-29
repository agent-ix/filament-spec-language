// SPDX-License-Identifier: AGPL-3.0-or-later
//! Byte-read certification policy over the original admitted proof source.

use ix_trace_rs::implements;

use super::{Certification, ProofBasis, SharedOutput, TerminalValue};

#[cfg(any(test, feature = "test-support"))]
pub mod tests;

/// An original proof source with a separate effective certification ceiling.
/// Cloning shares only its already admitted handle and fixed scalar metadata.
#[derive(Clone, Debug)]
pub struct RetainedProofView {
    original: SharedOutput<TerminalValue>,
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

    test_support_public!(pub(crate),
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    fn source(&self) -> &SharedOutput<TerminalValue> {
        &self.original
    }
    );

    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(super) fn into_parts(self) -> (SharedOutput<TerminalValue>, Certification) {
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
            Self::CheckedStationary {
                settlement:
                    super::StationarySettlement::Proved {
                        basis,
                        certification,
                    },
                ..
            } => Some((basis.as_ref(), *certification)),
            _ => None,
        }
    }

    /// The original admitted proof source used by the canonical basis writer.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub(crate) fn proof_source(&self) -> Option<&SharedOutput<TerminalValue>> {
        match self {
            Self::Shared(source) if self.proof_view().is_some() => Some(source),
            Self::ProofView(view) => Some(view.source()),
            _ => None,
        }
    }

    /// Cap a certified proof read from bytes without copying its native basis.
    /// An owned proof moves its basis inline and changes only its scalar.
    /// A shared proof moves the existing admitted handle into a checked view.
    /// Neither path allocates or needs admission. Other certifications and
    /// non-proofs are unchanged; no verdict changes.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn cap_certification_from_bytes(self) -> Self {
        if self.certification() != Some(Certification::Certified) {
            return self;
        }
        match self {
            Self::Proved { basis, .. } => Self::Proved {
                basis,
                certification: Certification::Uncertified,
            },
            Self::CheckedStationary {
                computed,
                settlement: super::StationarySettlement::Proved { basis, .. },
            } => Self::CheckedStationary {
                computed,
                settlement: super::StationarySettlement::Proved {
                    basis,
                    certification: Certification::Uncertified,
                },
            },
            Self::Shared(original) => Self::ProofView(RetainedProofView {
                original,
                certification: Certification::Uncertified,
            }),
            _ => unreachable!("a checked certified proof is owned or shared"),
        }
    }
}

impl<A, D> super::TerminalStorage<A, D> {
    /// Cap only byte-read proof certification while preserving all original
    /// record metadata, diagnostics, warnings, and the proof source itself.
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8", "FR-1030-AC-13")]
    pub fn cap_certification_from_bytes(self) -> Self {
        Self {
            value: self.value.cap_certification_from_bytes(),
            transfer_context: self.transfer_context.map(|mut context| {
                context.cap_from_bytes();
                context
            }),
            ..self
        }
    }
}
