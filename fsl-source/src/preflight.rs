// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-030: distinguish input ceilings, profile skew and foreign Quire context.

use super::{SemanticContext, Source, SourceReadLimits, SourceSelection, CONTRACT_VERSION};
use fsl_foundation::Code;
use ix_trace_rs::implements;

/// Failure before invoking Quire, with a typed discriminator and actual context.
#[derive(Debug, Eq, PartialEq, thiserror::Error, serde::Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
#[non_exhaustive]
pub enum PreflightFailure {
    /// Original document exceeds the selected byte ceiling.
    #[error("Quire source has {actual} bytes; maximum {maximum}")]
    SourceBytes {
        /// Original source bytes.
        actual: usize,
        /// The caller's ceiling, used as given.
        maximum: usize,
    },
    /// Original line count cannot be admitted under the selected ceiling.
    #[error("Quire source line count {actual:?} exceeds maximum {maximum}")]
    SourceLines {
        /// Actual final line, or absence if the source index cannot locate EOF.
        actual: Option<usize>,
        /// The caller's ceiling, used as given.
        maximum: usize,
    },
    /// The context selects a different Quire contract version.
    #[error("Quire contract version {actual} differs from {expected}")]
    ContractVersion {
        /// Context-supplied version.
        actual: String,
        /// Consumer-selected version.
        expected: &'static str,
    },
    /// Context identity is absent or belongs to another document.
    #[error("Quire source identity {actual:?} differs from {expected}")]
    SourceIdentity {
        /// Context-supplied label, including explicit absence.
        actual: Option<String>,
        /// Selected original document label.
        expected: String,
    },
    /// Context path belongs to another selected document.
    #[error("Quire path {actual} differs from {expected}")]
    SourcePath {
        /// Context-supplied path.
        actual: String,
        /// Selected source path.
        expected: String,
    },
    /// Context package differs from the authored clause owner.
    #[error("Quire package {actual} differs from {expected}")]
    Package {
        /// Context-supplied package.
        actual: String,
        /// Authored clause package.
        expected: String,
    },
}

impl PreflightFailure {
    /// Existing stable native code; the variant identifies the precise refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::SourceBytes { .. } | Self::SourceLines { .. } => Code::ResourceExhausted,
            Self::ContractVersion { .. } => Code::UnknownProfile,
            Self::SourceIdentity { .. } | Self::SourcePath { .. } | Self::Package { .. } => {
                Code::InvalidModelBinding
            }
        }
    }
}

/// FR-030: the original document's byte and line limits, checked before any
/// extraction, each failing with its typed cause and the actual and
/// configured values. Clause extraction and native-fence extraction share it.
#[implements("FR-030-AC-5", "FR-662-AC-4")]
pub(super) fn original_limits(
    original: &Source,
    limits: SourceReadLimits,
) -> Result<(), Box<PreflightFailure>> {
    let actual = original.text().len();
    let maximum = limits.source_bytes;
    if actual > maximum {
        return Err(Box::new(PreflightFailure::SourceBytes { actual, maximum }));
    }
    let actual = original
        .position(original.text().len())
        .map(|position| position.line);
    let maximum = limits.lines;
    if actual.is_none_or(|actual| actual > maximum) {
        return Err(Box::new(PreflightFailure::SourceLines { actual, maximum }));
    }
    Ok(())
}

#[ix_trace_rs::string_edge]
pub(super) fn check(
    original: &Source,
    context: &SemanticContext,
    selection: &SourceSelection,
    limits: SourceReadLimits,
) -> Result<(), Box<PreflightFailure>> {
    original_limits(original, limits)?;
    if context.module.contract_version != CONTRACT_VERSION {
        return Err(Box::new(PreflightFailure::ContractVersion {
            actual: context.module.contract_version.clone(),
            expected: CONTRACT_VERSION,
        }));
    }
    if context.source_identity.as_deref() != Some(original.identity().identity.as_str()) {
        return Err(Box::new(PreflightFailure::SourceIdentity {
            actual: context.source_identity.clone(),
            expected: original.identity().identity.clone(),
        }));
    }
    if context.path != original.path() {
        return Err(Box::new(PreflightFailure::SourcePath {
            actual: context.path.clone(),
            expected: original.path().into(),
        }));
    }
    if context.identity_package() != selection.package {
        return Err(Box::new(PreflightFailure::Package {
            actual: context.identity_package().into(),
            expected: selection.package.clone(),
        }));
    }
    Ok(())
}
