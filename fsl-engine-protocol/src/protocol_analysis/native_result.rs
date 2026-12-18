// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side binding checks for native protocol requests.

use filament_contract_model::{CheckedNodeId, CheckedPackage as IrCheckedPackage, ProtocolForm};
use ix_trace_rs::implements;

/// Compare the complete selected declaration without rebuilding a qualified name.
#[implements("FR-289-AC-3")]
pub(super) fn definition_matches(
    package: &IrCheckedPackage,
    protocol: &CheckedNodeId,
    definition: Option<&str>,
) -> bool {
    let Some((authority, name)) = definition
        .and_then(|value| value.strip_prefix("ix://"))
        .and_then(|value| value.rsplit_once('/'))
    else {
        return false;
    };
    authority == protocol.package.as_ref()
        && package.resolved_graph().nodes.iter().any(|node| {
            &node.node_id == protocol
                && node.semantic_form.as_ref() == ProtocolForm::ProtocolClause.as_wire()
                && node.declaration.as_ref().is_some_and(|declaration| {
                    declaration
                        .qualified_name
                        .iter()
                        .map(AsRef::<str>::as_ref)
                        .eq(name.split("::"))
                })
        })
}
