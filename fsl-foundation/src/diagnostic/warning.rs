// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared native load-buffering warning, below evaluation and replay.

use ix_trace_rs::implements;

/// One validated load-buffering pair, with the originating transition type.
///
/// These are the original transition identities. This carrier changes no
/// identity and performs no classification. Other producers' warnings cannot
/// enter the load-buffering completion stream through this type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LoadBufferingWarning<Transition> {
    /// A branch of a `parallel` resolved to `ra` has a relaxed or non-atomic
    /// load followed by a store to another shared location, with no acquire
    /// between them (FR-226).
    LoadBufferingShape {
        /// The load's actual transition identity.
        load: Transition,
        /// The store's actual transition identity.
        store: Transition,
    },
}

impl<Transition> LoadBufferingWarning<Transition> {
    /// The catalog code of this producer's warning.
    pub const LOAD_BUFFERING_SHAPE: &'static str = "memory.load-buffering-shape";

    /// This warning's original diagnostic code.
    #[implements("FR-226-AC-6", "FSpec-FR-331-AC-82")]
    pub fn code(&self) -> &'static str {
        match self {
            Self::LoadBufferingShape { .. } => Self::LOAD_BUFFERING_SHAPE,
        }
    }
}
