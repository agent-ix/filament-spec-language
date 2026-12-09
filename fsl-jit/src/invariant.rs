// SPDX-License-Identifier: AGPL-3.0-or-later
//! The backend invariants a run can find broken.

/// A backend invariant broke while the frame's values or calls were kept.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
pub(crate) enum JitInvariant {
    /// Jit-value-handle-overflow.
    ValueHandleOverflow,
    /// Jit-frame-depth-does-not-underflow.
    FrameDepthUnderflow,
    /// Jit-live-occurrences-do-not-underflow.
    LiveOccurrencesUnderflow,
    /// Jit-call-frame-index.
    CallFrameIndex,
}

impl JitInvariant {
    /// The failure's message.
    #[must_use]
    pub(crate) const fn invariant(self) -> &'static str {
        match self {
            Self::ValueHandleOverflow => "jit-value-handle-overflow",
            Self::FrameDepthUnderflow => "jit-frame-depth-does-not-underflow",
            Self::LiveOccurrencesUnderflow => "jit-live-occurrences-do-not-underflow",
            Self::CallFrameIndex => "jit-call-frame-index",
        }
    }
}
