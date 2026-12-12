// SPDX-License-Identifier: AGPL-3.0-or-later
//! The neutral witness-family payload contract.

use std::fmt;

/// FR-070's extension point (FR-070-AC-5): a family attaches its own typed
/// payload by implementing this trait, never by writing into a
/// `String`-keyed map. The common envelope carries `P: FamilyPayload` as a
/// generic parameter and never inspects it.
pub trait FamilyPayload: Clone + fmt::Debug {
    /// The payload's own measured encoded size, counted against the
    /// envelope's reader bound (FR-070-AC-7): by default its inline size; a
    /// payload holding variable-length content measures that content too.
    fn measured_bytes(&self) -> usize {
        std::mem::size_of_val(self)
    }
}
