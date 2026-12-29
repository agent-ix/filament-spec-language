// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request policy for independent checking and evidence construction.

/// The evidence work a request authorizes.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum EvidenceMode {
    /// Decide the requested result without building or checking evidence.
    #[default]
    Off,
    /// Build evidence and independently check it where the route supports it.
    Checked,
}

impl EvidenceMode {
    /// Whether the caller opted into independent checking and evidence.
    #[must_use]
    pub const fn is_checked(self) -> bool {
        matches!(self, Self::Checked)
    }
}
