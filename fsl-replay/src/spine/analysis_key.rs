// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a stored protocol-analysis key did not read (FSpec FR-352): the refusal
//! the native result reader carries and `protocol_analysis` raises.

/// The refusal of a key with an absent member: `invalid_runtime_input` with
/// cause `missing-member`, naming the member (FR-572, PA-13).
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid_runtime_input/missing-member: the analysis key carries no `{member}`")]
pub struct MissingMember {
    /// The absent key member; a nested member is named by its path, such as
    /// `channels[0].delivery`.
    pub member: String,
}

impl MissingMember {
    /// A refusal naming `member`.
    #[must_use]
    pub fn new(member: impl Into<String>) -> Self {
        Self {
            member: member.into(),
        }
    }

    /// The catalog code of the refusal.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        "invalid_runtime_input"
    }

    /// The catalog cause of the refusal.
    #[must_use]
    pub const fn cause(&self) -> &'static str {
        "missing-member"
    }
}

/// Why a stored key did not read.
#[derive(Debug, thiserror::Error)]
pub enum KeyReadError {
    /// A member is absent.
    #[error(transparent)]
    Missing(#[from] MissingMember),
    /// A member is present in a shape the key does not admit, or is a member
    /// the key kind does not have.
    #[error("the analysis key does not read: {0}")]
    Malformed(#[from] serde_json::Error),
    /// The `kind` is present but names neither a projection nor a
    /// realizability key.
    #[error("the analysis key kind `{0}` is neither projection nor realizability")]
    UnknownKind(String),
}

impl KeyReadError {
    /// The catalog code of the refusal.
    #[must_use]
    pub const fn code(&self) -> &'static str {
        "invalid_runtime_input"
    }

    /// The catalog cause of the refusal.
    #[must_use]
    pub const fn cause(&self) -> &'static str {
        match self {
            Self::Missing(_) => "missing-member",
            Self::Malformed(_) | Self::UnknownKind(_) => "invalid-value",
        }
    }
}
