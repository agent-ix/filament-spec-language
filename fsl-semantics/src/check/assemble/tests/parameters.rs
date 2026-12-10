// SPDX-License-Identifier: AGPL-3.0-or-later
//! Readers of a checked graph's parameter and clause types.

use super::*;

/// The object type `function`'s first parameter names, in `checked`.
pub(super) fn first_parameter(
    checked: &crate::check::SourceCheckedGraph,
    function: &str,
) -> ValueType {
    checked
        .checked()
        .functions()
        .callable(function)
        .unwrap_or_else(|| panic!("{function} is checked"))
        .parameters()[0]
        .1
        .clone()
}

/// The object type the invariant `clause` is over, in `checked`.
pub(super) fn clause_context(
    checked: &crate::check::SourceCheckedGraph,
    clause: &str,
) -> ValueType {
    ValueType::Reference(
        checked
            .checked()
            .state_clauses()
            .iter()
            .find(|checked| checked.name() == clause)
            .unwrap_or_else(|| panic!("{clause} is checked"))
            .context()
            .clone(),
    )
}
