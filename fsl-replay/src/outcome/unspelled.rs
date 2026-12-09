// SPDX-License-Identifier: AGPL-3.0-or-later
//! The refusal to spell a sampled witness.

/// The first member of a sampled witness that has no FSpec FR-410 spelling,
/// so the witness is not in its verdict's `witnesses`.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("no FR-410 spelling at {at:?}")]
pub struct UnspelledMember {
    /// The RFC 6901 pointer to the member, rooted at the witness object;
    /// empty for a witness nothing spelled.
    pub at: String,
}

impl UnspelledMember {
    /// The member at `at`.
    pub(super) fn new(at: impl Into<String>) -> Self {
        Self { at: at.into() }
    }

    /// The same member, as the document holding it under `prefix` points at
    /// it.
    pub(super) fn under(self, prefix: &str) -> Self {
        Self::new(format!("{prefix}{}", self.at))
    }
}
