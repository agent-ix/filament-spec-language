// SPDX-License-Identifier: AGPL-3.0-or-later
//! Join a checked operation anchor to its admitted model declaration.

use filament_checked::key::DeclarationKey;
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedNodeOwner, CheckedTerm, ModelForm,
};
use filament_exact::Identifier;
use fsl_semantics::model::intake::type_identity_segment;
use ix_trace_rs::implements;

use super::{anchor_member, fault, BarePackage, ImportedClauseFailure};
use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::wire_id::compare_node_ids_native;

impl BarePackage<'_> {
    /// Recognize a process's own checked frame before preparing unrelated clause bodies.
    ///
    /// # Errors
    /// The original native input preparation stop.
    #[implements("FR-1039-AC-19")]
    pub fn has_direct_process_frame(
        &self,
        model: &str,
        context: &Identifier,
        operation: &Identifier,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, InputPreparationFailure> {
        let nodes = &self.package().resolved_graph().nodes;
        let mut selected = None;
        for node in nodes {
            preparation.work(1)?;
            let Some(CheckedNodeOwner::Model {
                identity,
                node: original,
            }) = &node.owner
            else {
                continue;
            };
            if self.package().node_kind(&node.node_id)
                != Some(CheckedNodeKind::Model(ModelForm::Process))
            {
                continue;
            }
            preparation.work((identity.len().min(model.len()) as u128) + 1)?;
            if identity.as_ref() != model {
                continue;
            }
            preparation.work((original.len() as u128) + 1)?;
            if type_identity_segment(model, original) == Some(context.as_str()) {
                selected = Some(&node.node_id);
                break;
            }
        }
        let Some(selected) = selected else {
            return Ok(false);
        };
        for node in nodes {
            preparation.work(1)?;
            if !matches!(node.body, CheckedTerm::OperationAnchorBody(_)) {
                continue;
            }
            let Some((context, name)) = self.operation_anchor_ref(&node.node_id) else {
                continue;
            };
            preparation.work((name.len().min(operation.as_str().len()) as u128) + 1)?;
            if name == operation.as_str()
                && compare_node_ids_native(context, selected, preparation)?.is_eq()
            {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Find the checked frame and its declaring model form for a resolved operation.
    ///
    /// # Errors
    /// The original preparation stop or a malformed admitted anchor.
    #[implements("FR-1039-AC-19")]
    pub fn operation_frame_node(
        &self,
        declaring: &DeclarationKey,
        operation: &str,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<(&CheckedNodeId, ModelForm)>, ImportedClauseFailure> {
        self.witness()?;
        for node in &self.package().resolved_graph().nodes {
            preparation.work(1)?;
            if !matches!(node.body, CheckedTerm::OperationAnchorBody(_)) {
                continue;
            }
            let Some((context, name)) = self.operation_anchor_ref(&node.node_id) else {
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
                    let Some(CheckedNodeKind::Model(form)) = self.package().node_kind(context)
                    else {
                        return Err(fault("operation-anchor-has-model-context").into());
                    };
                    return anchor_member(&node.body, "frame")
                        .and_then(crate::protocol_view::reference)
                        .map(|frame| Some((frame, form)))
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
