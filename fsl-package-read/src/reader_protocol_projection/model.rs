// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted model operations retain the receiver, member and declaring owner.

use super::*;
use filament_checked::key::DeclarationKey;
use filament_checked::node::EndSide;
use filament_contract_model::{
    CheckedApplicationOperation, CheckedNodeOwner, CheckedOperationMember as Member,
    SelectedExactIdentity,
};
use filament_exact::EffectiveId;
use operation::Model;

mod dispatch;
pub(super) use dispatch::{Dispatch, DispatchRefusal};
mod population;
pub(super) use population::PopulationBound;

impl<'index, 'wire> ReaderBuilder<'index, 'wire> {
    #[implements("FR-390-AC-41", "FR-531-AC-64", "FR-531-AC-65")]
    pub(super) fn model_field(
        &self,
        field_declaration: &CheckedNodeId,
        field_name: &str,
    ) -> Result<(EffectiveId, bool), BuildError> {
        Ok(match self.preparation {
            Some(caller) => {
                let fields = caller
                    .object_fields(self.admitted(), field_declaration)
                    .map_err(|_| BuildError::Preparation)?;
                let mut selected_field = None;
                for field in fields.fields() {
                    if self.same_text(field.name(), field_name)? {
                        selected_field = Some(field);
                        break;
                    }
                }
                let field =
                    selected_field.ok_or_else(|| fault("reader-field-member-is-admitted"))?;
                let declaring = caller
                    .structural_key(self.admitted(), field.declaring_node_id())
                    .map_err(|_| BuildError::Preparation)?
                    .ok_or_else(|| fault("reader-field-declaration-is-admitted"))?;
                let types = self.types();
                let owner = match types.selected(declaring) {
                    Some(filament_contract_model::SelectedExactIdentity::Object(owner)) => {
                        self.copy_effective(owner)?
                    }
                    _ => {
                        caller.check().map_err(|_| BuildError::Preparation)?;
                        return Err(fault("reader-field-declaration-is-admitted").into());
                    }
                };
                let optional = match field.member_type() {
                    Some(reader) => matches!(
                        caller
                            .member_type(reader)
                            .map_err(|_| BuildError::Preparation)?,
                        filament_contract_model::CheckedMemberTypeView::Option(_)
                    ),
                    None => false,
                };
                (owner, optional)
            }
            None => {
                let fields = self
                    .admitted()
                    .model_object_fields(field_declaration)
                    .map_err(|_| fault("reader-field-declaration-is-admitted"))?;
                let field = fields
                    .field(field_name)
                    .ok_or_else(|| fault("reader-field-member-is-admitted"))?;
                let declaring = self
                    .admitted()
                    .structural_key(field.declaring_node_id())
                    .ok_or_else(|| fault("reader-field-declaration-is-admitted"))?;
                let owner = match self
                    .index
                    .identities
                    .declaration_rows()
                    .find(|row| row.structural_node == *declaring)
                    .map(|row| &row.exact_identity)
                {
                    Some(filament_contract_model::SelectedExactIdentity::Object(owner)) => {
                        owner.clone()
                    }
                    None if self.index.print => print_effective_id(&self.index.key(declaring)?),
                    _ => return Err(fault("reader-field-declaration-is-admitted").into()),
                };
                (
                    owner,
                    matches!(
                        field.member_type(),
                        Some(filament_contract_model::CheckedMemberType::Option(_))
                    ),
                )
            }
        })
    }

    #[implements("FR-390-AC-41", "FR-940-AC-86")]
    pub(super) fn model_operation(
        &mut self,
        id: &CheckedNodeId,
        kind: Model,
        operation: &CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let member = operation
            .read()
            .map_err(|_| fault("reader-model-operation-is-admitted"))?
            .member
            .ok_or_else(|| fault("reader-model-operation-has-member"))?;
        // lower_local writes a reference binder at its declared type and
        // an upcast application at the use type. The source evaluator reads
        // one slot with no intervening conversion or second charge.
        if matches!(kind, Model::ReferenceUpcast) {
            let (Member::TypeArgument { .. }, [CheckedTerm::Reference { target }]) =
                (member, arguments)
            else {
                return Err(fault("reader-upcast-has-binder").into());
            };
            let slot = locals
                .get(0, target, self.preparation)
                .map_err(|_| BuildError::Preparation)?
                .ok_or_else(|| fault("reader-upcast-binder-is-in-scope"))?;
            return Ok((NodeKind::Local(*slot), Vec::new()));
        }

        let children = self.project_arguments(id, Some(arguments), context, locals)?;
        let kind = match (kind, member, children.as_slice()) {
            (Model::History, Member::History { declaration, name }, [reference]) => {
                NodeKind::History {
                    reference: *reference,
                    object_type: self.model_object_identity(declaration)?,
                    field: self.copy_text(name)?,
                }
            }
            (
                Model::ReachesField,
                Member::Field {
                    declaration, name, ..
                },
                [source, target],
            ) => {
                let (owner, _) = self.model_field(declaration, name)?;
                NodeKind::Reaches {
                    source: *source,
                    target: *target,
                    edge: FieldRef::new(owner, self.copy_text(name)?),
                }
            }
            (
                Model::Navigate | Model::Reaches,
                Member::RelationshipEnd {
                    declaration, name, ..
                },
                operands,
            ) => self.relationship(id, declaration, name, operands)?,
            (Model::DispatchCall, Member::Operation { name, .. }, [receiver, arguments @ ..]) => {
                self.dispatch_node(id, name, *receiver, arguments)?
            }
            _ => return Err(fault("reader-model-member-and-arity-are-admitted").into()),
        };
        Ok((kind, children))
    }

    #[implements("FR-390-AC-41")]
    fn model_object_identity(&self, id: &CheckedNodeId) -> Result<EffectiveId, BuildError> {
        let types = self.types();
        let owner = types
            .source_identity(id)
            .or_else(|| match types.selected(id) {
                Some(SelectedExactIdentity::Object(owner)) => Some(owner),
                _ => None,
            });
        if let Some(caller) = self.preparation {
            caller.check().map_err(|_| BuildError::Preparation)?;
        }
        self.copy_effective(owner.ok_or_else(|| fault("reader-model-object-is-admitted"))?)
    }

    #[implements("FR-390-AC-41")]
    fn relationship(
        &self,
        id: &CheckedNodeId,
        declaration: &CheckedNodeId,
        name: &str,
        operands: &[usize],
    ) -> Result<NodeKind<usize, CheckedLiteral>, BuildError> {
        let Some(CheckedNodeOwner::Model { identity, node }) = &self.node(declaration)?.owner
        else {
            return Err(fault("reader-relationship-has-model-owner").into());
        };
        let relationship = DeclarationKey {
            package: self.copy_text(identity)?,
            node: self.copy_text(node)?,
        };
        let role = self.copy_text(name)?;
        self.work(1)?;
        let end = self
            .admitted()
            .relationship_end_flags(id)
            .map_err(|_| fault("reader-relationship-has-admitted-end"))?;
        let near = if end.forward {
            EndSide::Source
        } else {
            EndSide::Target
        };
        match operands {
            [reference] => Ok(NodeKind::Navigate {
                reference: *reference,
                relationship,
                role,
                near,
                unique: end.unique,
            }),
            [source, target] => Ok(NodeKind::ReachesEnd {
                source: *source,
                target: *target,
                relationship,
                role,
                near,
                // The anonymous domain has no source label. Its actual declaration
                // and maximum live on the projection, as for a field-edge walk.
                population: None,
            }),
            _ => Err(fault("reader-relationship-has-admitted-operands").into()),
        }
    }
}
