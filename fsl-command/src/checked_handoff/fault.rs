// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared malformed-input construction for checked-handoff readers.

use super::corpus::{Expected, ReaderRefusal};
use super::inventory::InventoryReadError;

/// Builds an inventory refusal while retaining the decoder's diagnostic text.
pub(super) fn inventory_malformed(what: impl std::fmt::Display) -> InventoryReadError {
    InventoryReadError::Malformed(what.to_string())
}

/// Builds a corpus row for an expected malformed-wire refusal.
pub(super) fn corpus_malformed(pointer: String) -> Expected {
    Expected::Reader(ReaderRefusal {
        code: "malformed_wire".to_owned(),
        cause: None,
        pointer,
    })
}
