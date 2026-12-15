// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed failures shared by qualification library callers and the CLI wrapper.

use std::{fmt, io, path::PathBuf};

use ix_trace_rs::implements;

/// A stable cause for a qualification refusal.
#[implements("FR-353-AC-5", "FR-353-AC-6")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QualificationCause {
    /// The default qualification scope resolved to no capabilities.
    EmptyScope,
    /// Native analysis was selected without its production Driver host.
    MissingAnalysisHost,
    /// The named I11 fixture requires its actual isolated integration caller.
    MissingI11Caller,
}

impl fmt::Display for QualificationCause {
    #[implements("FR-353-AC-5", "FR-353-AC-6", "FR-1061-AC-6")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyScope => f.write_str("empty-scope"),
            Self::MissingAnalysisHost => f.write_str("missing-analysis-host"),
            Self::MissingI11Caller => f.write_str("missing-i11-caller"),
        }
    }
}

/// The resolved input location associated with a qualification refusal.
#[implements("FR-353-AC-5", "FR-353-AC-6")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QualificationLocus {
    /// The capability set selected by the qualification scope resolver.
    ResolvedScope,
    /// The production native-analysis operation required by the selected run.
    AnalysisHost,
    /// The isolated integration caller required by the named I11 fixture.
    I11Caller,
}

impl fmt::Display for QualificationLocus {
    #[implements("FR-353-AC-5", "FR-353-AC-6", "FR-1061-AC-6")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ResolvedScope => f.write_str("resolved-scope"),
            Self::AnalysisHost => f.write_str("analysis-host"),
            Self::I11Caller => f.write_str("i11-caller"),
        }
    }
}

/// Stable failure category, independent of message prose.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Code {
    /// A command-line usage refusal.
    Usage,
    /// The qualification gate refused before a verdict.
    Qualification,
    /// A filesystem read/write failure.
    Io,
}

/// A qualification error with stable category and exit-code semantics.
#[derive(Debug, thiserror::Error)]
pub enum Error {
    /// A command-line invocation was malformed.
    #[error("usage: {0}")]
    Usage(&'static str),
    /// The original caller stopped the qualification request.
    #[error("qualify: cancelled ({})", match .0 {
        fsl_replay::CancelCause::Requested => "requested",
        fsl_replay::CancelCause::Deadline => "deadline",
    })]
    Cancelled(fsl_replay::CancelCause),
    /// A corpus preflight or invocation refused before any vector ran.
    #[error("qualify: {0}")]
    QualificationRefusal(String),
    /// The resolved default scope contains no capabilities.
    #[error("qualify: {cause} at {locus}")]
    QualificationScopeRefusal {
        /// The stable reason the scope was refused.
        cause: QualificationCause,
        /// The resolved input location to which the refusal applies.
        locus: QualificationLocus,
    },
    /// A selected native analysis operation or I11 fixture has no required host.
    #[error("qualify: {cause} at {locus}")]
    QualificationHostRefusal {
        /// The stable reason qualification cannot execute.
        cause: QualificationCause,
        /// The missing production operation.
        locus: QualificationLocus,
    },
    /// A qualification input could not be read or written.
    #[error("qualify: {path}: {source}")]
    Io {
        /// The input or output path.
        path: PathBuf,
        /// The underlying I/O failure.
        #[source]
        source: io::Error,
    },
}

impl Error {
    /// Build a typed I/O failure.
    pub fn io(path: impl Into<PathBuf>, source: io::Error) -> Self {
        Self::Io {
            path: path.into(),
            source,
        }
    }

    /// This error's stable failure category.
    #[implements("FR-353-AC-5", "FR-353-AC-6")]
    #[implements("FR-350-AC-85", "FR-350-AC-86")]
    pub fn code(&self) -> Code {
        match self {
            Self::Usage(_) => Code::Usage,
            Self::Cancelled(_)
            | Self::QualificationRefusal(_)
            | Self::QualificationScopeRefusal { .. }
            | Self::QualificationHostRefusal { .. } => Code::Qualification,
            Self::Io { .. } => Code::Io,
        }
    }

    /// Distinguish usage/environment failure from a qualification finding.
    #[implements("FR-353-AC-6")]
    pub fn exit_code(&self) -> u8 {
        match self.code() {
            Code::Usage | Code::Io => 2,
            Code::Qualification => 2,
        }
    }
}

/// The product crate's own result alias.
pub type Result<T> = std::result::Result<T, Error>;
