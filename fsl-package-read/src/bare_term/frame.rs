// SPDX-License-Identifier: AGPL-3.0-or-later
//! Join a checked operation anchor to its admitted model declaration.

use filament_checked::key::DeclarationKey;
use filament_contract_model::{CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedTerm};
use ix_trace_rs::implements;

use super::{anchor_member, fault, BarePackage, ImportedClauseFailure};
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::compare_node_ids_native;

impl BarePackage<'_> {
    /// Find the checked frame of the resolved operation's declaring model node.
    ///
    /// # Errors
    /// The original preparation stop or a malformed admitted anchor.
    #[implements("FR-1039-AC-19")]
    pub fn operation_frame_node(
        &self,
        declaring: &DeclarationKey,
        operation: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<&CheckedNodeId>, ImportedClauseFailure> {
        self.witness()?;
        for node in &self.package().resolved_graph().nodes {
            preparation.work(1)?;
            if !matches!(node.body, CheckedTerm::OperationAnchorBody(_)) {
                continue;
            }
            let anchor = self.operation_anchor_ref(
                &node.node_id,
                preparation.bounds(),
                preparation.storage_owner(),
            )?;
            let Some((context, name)) = anchor else {
                continue;
            };
            preparation.work((operation.len().min(name.len()) as u128) + 1)?;
            if name != operation {
                continue;
            }
            if let Some((package, original)) = self.model_context_owner(context, preparation)? {
                preparation.work(
                    (package.len().min(declaring.package.len()) as u128)
                        + (original.len().min(declaring.node.len()) as u128)
                        + 1,
                )?;
                if package == declaring.package && original == declaring.node {
                    if !matches!(
                        self.package().node_kind(context),
                        Some(CheckedNodeKind::Model(_))
                    ) {
                        return Err(fault("operation-anchor-has-model-context").into());
                    }
                    return anchor_member(&node.body, "frame")
                        .and_then(crate::protocol_view::reference)
                        .map(Some)
                        .ok_or_else(|| fault("operation-anchor-has-frame").into());
                }
            }
        }
        Ok(None)
    }

    /// The original model declaration that owns the anchor's context node.
    #[implements("FR-1039-AC-19", "FR-940-AC-85")]
    pub(super) fn model_context_owner(
        &self,
        context: &CheckedNodeId,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<(&str, &str)>, ImportedClauseFailure> {
        for node in &self.package().resolved_graph().nodes {
            preparation.work(1)?;
            if compare_node_ids_native(&node.node_id, context, preparation)
                .map_err(InputPreparationFailure::from)?
                .is_eq()
            {
                return Ok(match &node.owner {
                    Some(CheckedNodeOwner::Model { identity, node }) => Some((identity, node)),
                    _ => None,
                });
            }
        }
        Ok(None)
    }
}
