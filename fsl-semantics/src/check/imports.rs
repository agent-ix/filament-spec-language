// SPDX-License-Identifier: AGPL-3.0-or-later
//! E3's name index over one imported package's [`ImportView`] (FR-087-AC-4,
//! Behavior "`ImportView` never resolves a name"; ADR-013 R-06).
//!
//! `library` exposes a verified dependency's exports only as
//! `(name, NodeKey)` entries. The checker owns
//! name resolution (scoping, visibility, ambiguity), so it builds its own
//! index from those entries here and resolves a name against it. `library`
//! has no function that takes a name and returns a node id
//! (`tests/it/import_view_names.rs`).

use std::collections::BTreeMap;

use filament_exact::NodeKey;

use fsl_semantics_library::library::ImportView;

use super::refusal::CheckCause;

/// One imported package's exports, indexed by exported name.
///
/// Each name maps to one node. `library` admits a package only if its
/// identity preimage declares each name at most once (it refuses
/// `ambiguous-name` as a malformed preimage), so a view never carries two
/// entries with one name.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ImportedNames<'a>(BTreeMap<&'a str, &'a NodeKey>);

impl<'a> ImportedNames<'a> {
    /// The name index of `view`'s entries.
    pub(crate) fn of(view: &'a ImportView) -> Self {
        Self(view.exports().collect())
    }

    /// The node `name` resolves to among the imported package's exports,
    /// or `missing_declaration` / `missing-name` when it exports no
    /// declaration of that name.
    pub(crate) fn resolve(&self, name: &str) -> Result<NodeKey, CheckCause> {
        self.0
            .get(name)
            .map(|node| (*node).clone())
            .ok_or_else(|| CheckCause::MissingName(name.to_owned()))
    }
}
