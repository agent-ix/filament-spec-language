// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-059/FR-060: diagnostics for the architecture-lint CLI.
use std::{fmt, io, path::Path};

/// The error classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Code {
    /// Invalid command-line input.
    Usage,
    /// Invalid authoritative layering policy.
    LayeringPolicy,
    /// A filesystem or process operation failed.
    Io,
    /// Cargo could not resolve the supplied workspace.
    CargoMetadata,
    /// Cargo metadata did not have the expected shape.
    InvalidMetadata,
    /// FR-060 T12-G's scan (`#[cfg(test)]` exclusion, token
    /// matching, enclosing-function resolution) could not parse or tokenize
    /// a source file as Rust.
    SourceParse,
    /// A recursion candidate is unclassified or its allowance is invalid.
    RecursionScan,
    /// The workspace size inventory is over limit or its baseline is invalid.
    SizeRatchet,
    /// Production panic and unchecked-operation counts exceed their baseline.
    PanicRatchet,
    /// The checked-input boundary has one or more source violations.
    CheckedInput,
    /// Canonical type ownership has one or more source violations.
    CanonicalTypes,
    /// The string-error scan could not be completed.
    StringErrors,
    /// The read-error scan could not be completed.
    ReadErrors,
    /// Production source repeats a `*Limits` type name.
    DuplicateLimits,
}

impl Code {
    /// Stable diagnostic code.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Usage => "usage",
            Self::LayeringPolicy => "layering-policy",
            Self::Io => "io",
            Self::CargoMetadata => "cargo-metadata-failed",
            Self::InvalidMetadata => "invalid-metadata",
            Self::SourceParse => "source-parse-failed",
            Self::RecursionScan => "recursion-scan",
            Self::SizeRatchet => "size-ratchet",
            Self::PanicRatchet => "panic-ratchet",
            Self::CheckedInput => "checked-input",
            Self::CanonicalTypes => "canonical-types",
            Self::StringErrors => "string-errors",
            Self::ReadErrors => "read-errors",
            Self::DuplicateLimits => "duplicate-limits",
        }
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A classified architecture-check failure.
#[derive(Debug, thiserror::Error)]
#[error("{code}: {message}")]
pub struct Error {
    /// Machine-readable failure category.
    pub code: Code,
    message: Box<str>,
}

impl Error {
    /// Construct a diagnostic with its stable category.
    pub fn new(code: Code, message: impl Into<Box<str>>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }

    /// Add the affected path to an I/O failure.
    pub fn io(path: &Path, source: io::Error) -> Self {
        Self::new(Code::Io, format!("{source} ({})", path.display()))
    }

    /// Add the affected file to a Rust parsing failure.
    pub fn source_parse(path: &Path, source: impl fmt::Display) -> Self {
        Self::new(Code::SourceParse, format!("{source} ({})", path.display()))
    }

    /// Distinguish usage/environment failure from a reported architecture
    /// violation. `run` decides the violation exit code (1) itself; this
    /// covers only the errors that stop the tool before it can report.
    pub fn exit_code(&self) -> u8 {
        match self.code {
            Code::RecursionScan
            | Code::SizeRatchet
            | Code::PanicRatchet
            | Code::CheckedInput
            | Code::CanonicalTypes
            | Code::DuplicateLimits => 1,
            Code::Usage | Code::LayeringPolicy | Code::StringErrors | Code::ReadErrors => 2,
            Code::Io | Code::CargoMetadata | Code::InvalidMetadata | Code::SourceParse => 3,
        }
    }
}

/// Result of an architecture check.
pub type Result<T> = std::result::Result<T, Error>;
