// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer selection metadata retained by the writer.

use ix_trace_rs::implements;

use super::{CheckedSemanticNodeV2, Emission};

/// Derive producer membership again after every final carry/rekey. These
/// flags avoid allocating structural comparisons in the budgeted adapter;
/// they do not replace the subsequent native validation of the rows.
pub(super) fn with_identity_row_selection(
    mut emission: Emission,
    nodes: &[CheckedSemanticNodeV2],
) -> Emission {
    let declarations = emission
        .selected_exact_declaration_rows()
        .iter()
        .enumerate()
        .filter_map(|(index, row)| {
            nodes
                .iter()
                .any(|node| {
                    fsl_semantics::model::intake::selected_exact_declaration_row_matches_node(
                        row, node,
                    )
                })
                .then_some(index)
        })
        .collect();
    let fields = emission
        .selected_exact_field_rows()
        .iter()
        .enumerate()
        .filter_map(|(index, row)| {
            nodes
                .iter()
                .any(|node| {
                    fsl_semantics::model::intake::selected_exact_field_row_matches_node(row, node)
                })
                .then_some(index)
        })
        .collect();
    fsl_package_base::internal::set_emission_identity_selection(
        &mut emission,
        declarations,
        fields,
    );
    emission
}

// These aliases keep existing unit tests concise while production readers call the reader modules.
#[cfg(test)]
pub(crate) use crate::read::identity_rows::{
    copy_source_record, copy_source_union, identity_input_rows, identity_output_rows, identity_rows,
};
