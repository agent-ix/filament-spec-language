// SPDX-License-Identifier: AGPL-3.0-or-later
//! Link inputs and refusals exchanged by the compiler and the package writer.

use alloc::{boxed::Box, string::String, sync::Arc, vec::Vec};
use crate::{CheckedPackage, EmitRefusal, ResolvedDependency};
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

/// One import the E4 link step binds (ADR-011 §4 dependency binding): the
/// library identity `L` an `import "L"` names and the dependency's checked
/// package compiled from its source.
#[derive(Clone, Debug)]
pub struct Import {
    /// Library identity `L` (ADR-015 D-3).
    pub identity: LibraryName,
    /// The dependency's checked package, compiled from source through S1 to
    /// S4 (ADR-015 D-1).
    pub package: Arc<CheckedPackage>,
}

/// Why the E4 link step built no package (ADR-011 §2.3: no partial output).
#[derive(Debug, thiserror::Error)]
pub enum LinkRefusal {
    /// The supplied preparation belongs to another original source check.
    #[error("source linking requires its original prepared source-use owner")]
    SourceUseOwnerRequired,
    /// The original owner could not retain its source capture grant.
    #[error("source capture grant could not be retained: {0}")]
    SourceCapture(EmitRefusal),
    /// An import names a different library than the emitted package declares.
    #[error("import {expected} resolves to package {actual}")]
    IdentityMismatch {
        /// The imported library name.
        expected: LibraryName,
        /// The package's own manifest name.
        actual: Box<str>,
    },
    /// FR-307 diamond rule: two paths select one identity with different bytes.
    #[error(
        "invalid_package/conflicting-definition: {} and {} select {identity} differently",
        display_path(&.selections[0].path(.identity)),
        display_path(&.selections[1].path(.identity))
    )]
    ConflictingDefinition {
        /// The library identity.
        identity: LibraryName,
        /// The earlier selection and its path, then the conflicting one.
        selections: Box<[ResolvedDependency; 2]>,
    },
    /// A dependency's complete v2 bytes could not be emitted.
    #[error("the dependency {identity} does not emit a complete package{}", dependency_limit(.refusal.as_deref()))]
    DependencyEmission {
        /// The library identity.
        identity: LibraryName,
        /// The emitter's refusal, or `None` when the emission omits nodes.
        refusal: Option<Box<EmitRefusal>>,
    },
}

#[implements("FR-255-AC-50", "FSpec-FR-461-AC-1")]
fn dependency_limit(refusal: Option<&EmitRefusal>) -> String {
    match refusal {
        Some(denial)
            if denial.limit().is_some()
                || matches!(denial, EmitRefusal::AccountingPolicyMismatch { .. }) =>
        {
            format!(": {denial}")
        }
        _ => String::new(),
    }
}

impl LinkRefusal {
    /// The catalog code.
    pub fn code(&self) -> fsl_foundation::Code {
        use fsl_foundation::Code;
        match self {
            Self::SourceUseOwnerRequired => Code::RuntimeInvariant,
            Self::SourceCapture(refusal) => refusal.code(),
            Self::ConflictingDefinition { .. } | Self::IdentityMismatch { .. } => {
                Code::InvalidPackage
            }
            Self::DependencyEmission {
                refusal: Some(refusal),
                ..
            } => refusal.code(),
            Self::DependencyEmission { refusal: None, .. } => Code::UnsupportedProjection,
        }
    }

    /// The catalog cause, where the catalog names one.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::SourceUseOwnerRequired => None,
            Self::SourceCapture(refusal) => refusal.cause(),
            Self::ConflictingDefinition { .. } => Some("conflicting-definition"),
            Self::DependencyEmission {
                refusal: Some(refusal),
                ..
            } if matches!(
                refusal.as_ref(),
                EmitRefusal::AccountingPolicyMismatch { .. }
            ) =>
            {
                refusal.cause()
            }
            Self::IdentityMismatch { .. } | Self::DependencyEmission { .. } => None,
        }
    }
}

fn display_path(path: &[LibraryName]) -> String {
    path.iter()
        .map(LibraryName::as_str)
        .collect::<Vec<_>>()
        .join(" -> ")
}
