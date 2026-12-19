// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read a record field or model attribute from its admitted declaration.

use super::{
    fault, operation, print_effective_id, projection_reference, reference_target, BuildError,
    Context, NodeMap, ReaderBuilder, UnsupportedReason,
};
use filament_checked::node::{CheckedLiteral, NodeKind, RecordField};
use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedTerm, CompositeTypeForm, ModelForm,
};
use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::declaration::FieldRef;
use ix_trace_rs::implements;

impl<'index, 'wire> ReaderBuilder<'index, 'wire> {
    /// `record.project`: a field of a record value, or an attribute of a
    /// model object read through `model.deref` (FR-107's charged read).
    #[implements("FR-531-AC-64", "FR-531-AC-65")]
    #[implements("FR-752-AC-26")]
    #[implements("FR-390-AC-18", "FR-1012-AC-18")]
    pub(super) fn projection(
        &mut self,
        id: &CheckedNodeId,
        operation: &filament_contract_model::CheckedApplicationOperation,
        arguments: &[CheckedTerm],
        context: Context,
        locals: &NodeMap<usize>,
    ) -> Result<(NodeKind<usize, CheckedLiteral>, Vec<usize>), BuildError> {
        let operand_term = arguments
            .first()
            .ok_or_else(|| fault("reader-record-projection-has-operand"))?;
        let operand_id = reference_target(operand_term)
            .ok_or_else(|| fault("reader-record-projection-has-operand"))?;
        let admitted_operation = operation
            .read()
            .map_err(|_| fault("reader-record-projection-has-admitted-field"))?;
        let Some(filament_contract_model::CheckedOperationMember::Field {
            declaration: field_declaration,
            name: field_name,
            read_form,
            population: _population,
        }) = admitted_operation.member
        else {
            return Err(fault("reader-record-projection-has-admitted-field").into());
        };
        let index = self.index;
        let mut types = index.types();
        types.set_preparation(self.preparation);
        if let Some(owner) = types.source_identity(field_declaration) {
            let declarations = self
                .index
                .source_object_declarations
                .ok_or_else(|| fault("reader-source-object-field-has-declarations"))?;
            let mut selected_declaration = None;
            for declaration in declarations {
                self.work(1)?;
                let equal = match self.preparation {
                    Some(caller) => caller
                        .effective_equal(declaration.key_ref(), owner)
                        .map_err(BuildError::from)?,
                    None => declaration.key_ref() == owner,
                };
                if equal {
                    selected_declaration = Some(declaration);
                    break;
                }
            }
            let declaration = selected_declaration
                .ok_or_else(|| fault("reader-source-object-owner-has-declaration"))?;
            let mut selected_field = None;
            for field in declaration.attributes() {
                if self.same_text(field.name(), field_name)? {
                    selected_field = Some(field);
                    break;
                }
            }
            let field =
                selected_field.ok_or_else(|| fault("reader-source-object-field-is-direct"))?;
            let operand = self.node(operand_id)?;
            let use_deref = matches!(&operand.body, CheckedTerm::Application { operation, .. } if operation::is_dereference(operation));
            let explicit_deref = matches!(
                read_form,
                Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
            ) && matches!(
                &operand.body,
                CheckedTerm::Application { operation, .. }
                    if operation::is_dereference(operation)
            );
            let reference = projection_reference(operand_term, operand)?;
            let child = self.project_argument(id, reference, context, locals)?;
            if explicit_deref && context == Context::Root {
                let absorbed = self.copy_id(operand_id)?;
                if let Some(node) = self.nodes.get_mut(child) {
                    node.absorbed = Some(absorbed);
                }
            } else if context == Context::Root && use_deref {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.use_absorbed = Some(operand_id.clone());
                }
            }
            return Ok((
                NodeKind::Attribute {
                    reference: child,
                    field: FieldRef::new(self.copy_effective(owner)?, self.copy_text(field_name)?),
                    optional: field.presence() == filament_exact::Presence::Optional,
                    derefed: matches!(
                        read_form,
                        Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
                    ),
                },
                self.copy_indices(&[child])?,
            ));
        }
        let types = self.types();
        let selected = types.selected(field_declaration);
        if let Some(caller) = self.preparation {
            caller.check().map_err(BuildError::from)?;
        }
        let object_owner = match selected {
            Some(filament_contract_model::SelectedExactIdentity::Object(owner)) => {
                Some(self.copy_effective(owner)?)
            }
            None if self.index.print
                && self
                    .admitted()
                    .model_object_fields(field_declaration)
                    .is_ok() =>
            {
                Some(print_effective_id(
                    &self.index.key(field_declaration)?,
                    self.index.bounds,
                    self.index.storage,
                )?)
            }
            _ => None,
        };
        if object_owner.is_some() {
            // A model attribute reads the reference under its `model.deref`.
            let operand = self.node(operand_id)?;
            let use_deref = matches!(&operand.body, CheckedTerm::Application { operation, .. } if operation::is_dereference(operation));
            let explicit_deref = matches!(
                read_form,
                Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
            ) && matches!(
                &operand.body,
                CheckedTerm::Application { operation, .. }
                    if operation::is_dereference(operation)
            );
            let reference = projection_reference(operand_term, operand)?;
            let (owner, optional) = self.model_field(field_declaration, field_name)?;
            let child = self.project_argument(id, reference, context, locals)?;
            // The explicit `deref` stays a position of the slot's walk (FR-383)
            // with its own row, held by the reference it reads.
            if explicit_deref && context == Context::Root {
                let absorbed = self.copy_id(operand_id)?;
                if let Some(node) = self.nodes.get_mut(child) {
                    node.absorbed = Some(absorbed);
                }
            } else if context == Context::Root && use_deref {
                if let Some(node) = self.nodes.get_mut(child) {
                    node.use_absorbed = Some(operand_id.clone());
                }
            }
            return Ok((
                NodeKind::Attribute {
                    reference: child,
                    field: FieldRef::new(owner, self.copy_text(field_name)?),
                    optional,
                    derefed: matches!(
                        read_form,
                        Some(filament_contract_model::CheckedFieldReadForm::ExplicitDeref)
                    ),
                },
                self.copy_indices(&[child])?,
            ));
        }
        let operand_type = self.value_type(operand_id)?;
        let ValueType::Composite(record_key) = &operand_type else {
            return Err(fault("reader-record-projection-operand-has-composite-type").into());
        };
        let record_key = match self.map_funding() {
            Some(caller) => caller.copy_key(record_key).map_err(BuildError::from)?,
            None => record_key.clone(),
        };
        let selected_record = match selected {
            Some(filament_contract_model::SelectedExactIdentity::Record(key)) => Some(key),
            _ => None,
        };
        let matches_selected = match selected_record {
            Some(selected) => self.same_key(selected, &record_key)?,
            None => false,
        };
        let source_presence = if !matches_selected {
            // A source record, such as the isolated plan state record, can
            // have a distinct Exact type key and admitted declaration node.
            let declaration_key = self.key(field_declaration)?;
            let declaration = self
                .lookup_node(field_declaration)?
                .ok_or_else(|| fault("reader-record-field-node-is-admitted"))?;
            let record_form = matches!(
                self.node_kind(&declaration.node_id)?,
                Some(
                    CheckedNodeKind::Model(ModelForm::RecordValueType)
                        | CheckedNodeKind::CompositeType(CompositeTypeForm::Record)
                )
            );
            if !record_form {
                return Err(fault("reader-record-field-exact-type-matches-operand").into());
            }
            if self.same_key(&declaration_key, &record_key)? {
                None
            } else {
                Some(self.source_record_presence(id, field_declaration, &record_key, field_name)?)
            }
        } else {
            None
        };
        // Selected model records retain field presence independently from
        // member-type projection, so nested option and collection types do not
        // require projecting the record's complete Exact type.
        let selected_presence = match selected_record {
            None => None,
            Some(record) => {
                let record_id = self
                    .id_for_key(record)?
                    .ok_or_else(|| fault("reader-selected-record-has-admitted-node"))?;
                let optional = match self.map_funding() {
                    Some(caller) => {
                        let fields = caller
                            .record_fields(self.admitted(), record_id)
                            .map_err(BuildError::from)?;
                        let mut optional = None;
                        for field in fields.fields() {
                            if self.same_text(field.name(), field_name)? {
                                optional = Some(field.optional());
                                break;
                            }
                        }
                        optional.ok_or_else(|| fault("reader-selected-record-field-is-admitted"))?
                    }
                    None => self
                        .admitted()
                        .model_record_fields(record_id)
                        .map_err(|_| fault("reader-selected-record-fields-are-admitted"))?
                        .field(field_name)
                        .ok_or_else(|| fault("reader-selected-record-field-is-admitted"))?
                        .optional(),
                };
                Some(if optional {
                    filament_exact::Presence::Optional
                } else {
                    filament_exact::Presence::Required
                })
            }
        };
        let presence = match selected_presence.or(source_presence) {
            Some(presence) => presence,
            None => {
                let mut from_view = None;
                let types = self.types();
                for source in [operand_id, field_declaration] {
                    self.work(1)?;
                    let Some(Ok(projection)) = types.projection(source) else {
                        continue;
                    };
                    let Some(view) = projection.record_view() else {
                        continue;
                    };
                    if !self.same_key(view.record_key(), &record_key)? {
                        continue;
                    }
                    for field in view.fields() {
                        if self.same_text(field.name(), field_name)? {
                            from_view = Some(field.presence());
                            break;
                        }
                    }
                    if from_view.is_some() {
                        break;
                    }
                }
                if let Some(caller) = self.preparation {
                    caller.check().map_err(BuildError::from)?;
                }
                // Preserve the original eager evaluation of the declaration
                // fallback, including its native invariant failure.
                let declared = self.declared_member_presence(&record_key, field_name)?;
                match from_view.or(declared) {
                    Some(presence) => presence,
                    None => {
                        return Err(BuildError::Unsupported {
                            reason: UnsupportedReason::MissingTypeRepresentation,
                            node: self.copy_id(id)?,
                        });
                    }
                }
            }
        };
        let optional = presence == filament_exact::Presence::Optional;
        let child = self.project_argument(id, operand_term, context, locals)?;
        Ok((
            NodeKind::Field {
                operand: child,
                field: RecordField::new(record_key, self.copy_text(field_name)?),
                optional,
            },
            self.copy_indices(&[child])?,
        ))
    }

    #[implements("FR-390-AC-18", "FR-1012-AC-18")]
    fn source_record_presence(
        &self,
        use_node: &CheckedNodeId,
        declaration: &CheckedNodeId,
        record: &NodeKey,
        field: &str,
    ) -> Result<filament_exact::Presence, BuildError> {
        for row in self.index.identities.source_record_rows() {
            self.work(1)?;
            let same = match self.preparation {
                Some(caller) => caller
                    .compare_ids(&row.structural_node, declaration)
                    .map_err(BuildError::from)?
                    .is_eq(),
                None => match self.index.native {
                    Some(native) => native
                        .compare_ids(&row.structural_node, declaration)
                        .map_err(BuildError::from)?
                        .is_eq(),
                    None => row.structural_node == *declaration,
                },
            };
            if !same || !self.same_key(&row.record_key, record)? {
                continue;
            }
            for member in &row.members {
                self.work(1)?;
                if self.same_text(&member.admitted_name, field)? {
                    return if member.value_type.is_some() {
                        Ok(member.presence)
                    } else {
                        Err(BuildError::Unsupported {
                            reason: UnsupportedReason::MissingTypeRepresentation,
                            node: self.copy_id(use_node)?,
                        })
                    };
                }
            }
            break;
        }
        Err(fault("reader-record-field-exact-type-matches-operand").into())
    }

    /// The presence of record member `field` as the admitted record
    /// declaration `record` declares it.
    #[implements("FR-226-AC-13")]
    #[implements("FR-752-AC-26")]
    fn declared_member_presence(
        &self,
        record: &NodeKey,
        field: &str,
    ) -> Result<Option<filament_exact::Presence>, BuildError> {
        let id = self
            .id_for_key(record)?
            .ok_or_else(|| fault("reader-record-declaration-is-admitted"))?;
        let declaration = self
            .lookup_node(id)?
            .ok_or_else(|| fault("reader-record-declaration-is-admitted"))?;
        if self.node_kind(&declaration.node_id)?
            != Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Record))
        {
            return Ok(None);
        }
        let CheckedTerm::Aggregate { members, .. } = &declaration.body else {
            return Err(fault("reader-record-declaration-has-members").into());
        };
        let mut target = None;
        for member in members {
            self.work(1)?;
            if let CheckedTerm::Binding { name, value, .. } = member {
                use filament_contract_model::CheckedBindingNameKind as Kind;
                let named = match name.kind() {
                    Kind::Parameters => "parameters",
                    Kind::Body => "body",
                    Kind::Optional => "optional",
                    Kind::Clause => "clause",
                    Kind::Other(name) => name,
                };
                if self.same_text(named, field)? {
                    if let Some(reference) = reference_target(value) {
                        target = Some(reference);
                        break;
                    }
                }
            }
        }
        let member_type = match target {
            Some(target) => self.lookup_node(target)?,
            None => None,
        }
        .ok_or_else(|| fault("reader-record-field-member-is-admitted"))?;
        Ok(Some(
            if self.node_kind(&member_type.node_id)?
                == Some(CheckedNodeKind::CompositeType(CompositeTypeForm::Option))
            {
                filament_exact::Presence::Optional
            } else {
                filament_exact::Presence::Required
            },
        ))
    }
}
