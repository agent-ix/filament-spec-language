// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side binding checks for native protocol requests.

use filament_contract_model::{CheckedNodeId, CheckedNodeOwner, CheckedPackageV2, ProtocolForm};
use ix_trace_rs::implements;

/// Whether a definition key's `authority` names an owner of `protocol`: its own
/// package, or the authority of a selected domain package (FR-571).
fn owns(package: &CheckedPackageV2, protocol: &CheckedNodeId, authority: &str) -> bool {
    authority == protocol.package.as_ref()
        || package.resolved_graph().nodes.iter().any(|node| {
            matches!(
                &node.owner,
                Some(CheckedNodeOwner::ModelRoot { identity })
                    if identity.split('/').next() == Some(authority)
            )
        })
}

/// Compare the complete selected declaration without rebuilding a qualified name.
#[implements("FR-289-AC-3")]
pub(super) fn definition_matches(
    package: &CheckedPackageV2,
    protocol: &CheckedNodeId,
    definition: Option<&str>,
) -> bool {
    let Some((authority, name)) = definition
        .and_then(|value| value.strip_prefix("ix://"))
        .and_then(|value| value.rsplit_once('/'))
    else {
        return false;
    };
    owns(package, protocol, authority)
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
