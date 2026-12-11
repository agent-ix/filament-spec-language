// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared written content for token sequences whose identity ignores source
//! location and trivia (FR-498).

use alloc::boxed::Box;
use alloc::vec::Vec;
use ix_trace_rs::implements;

/// The exact spellings of significant tokens in source order, with no span,
/// trivia or parse position. Its order is a total order on written content.
/// filament:canonical
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SignificantContent(Vec<Box<[u8]>>);

impl SignificantContent {
    /// Capture the supplied token spellings as location-independent content.
    #[implements("FR-498-AC-2")]
    pub fn from_tokens<'a>(tokens: impl IntoIterator<Item = &'a [u8]>) -> Self {
        Self(tokens.into_iter().map(Box::from).collect())
    }

    /// The significant token spellings, in source order.
    pub fn tokens(&self) -> impl ExactSizeIterator<Item = &[u8]> {
        self.0.iter().map(|spelling| &**spelling)
    }
}
