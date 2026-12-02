// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain-data snapshot of a shared semantic incomplete cause.

use alloc::{collections::BTreeMap, string::String};

/// Shared code, catalog fields, and occurrence identity retained by FSL.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SemanticIncomplete {
    /// The shared catalog code.
    pub code: String,
    /// The shared catalog cause.
    pub cause: String,
    /// The shared catalog-defined cause fields.
    pub fields: Option<BTreeMap<String, String>>,
    /// The source occurrence index, when the cause exposes one.
    pub occurrence_index: Option<usize>,
}
