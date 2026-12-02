// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain-data snapshot of a shared semantic incomplete cause.

use alloc::{collections::BTreeMap, string::String};

use crate::diagnostic::CatalogCode;

/// Shared code, catalog fields, and occurrence identity retained by FSL.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct SemanticIncomplete {
    /// The shared catalog code and cause pair.
    pub code: CatalogCode,
    /// The shared catalog-defined cause fields.
    pub fields: Option<BTreeMap<&'static str, String>>,
    /// The source occurrence index, when the cause exposes one.
    pub occurrence_index: Option<usize>,
}
