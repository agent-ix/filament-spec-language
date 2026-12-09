// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: account producer inputs and every owned identity-row output.

use filament_contract_model::{
    NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource, SelectedExactDeclarationRow,
    SelectedExactFieldRow, SelectedExactIdentities, SelectedExactIdentity, SelectedSourceObjectRow,
    SelectedSourceOperationRow, SelectedSourceRecordRow, SelectedSourceUnionRow,
};
use filament_exact::{EffectiveId, MemberId, MemberOwner, PathSegmentView};

use crate::native_row as charge;
use crate::{IdentityFileRefusal, NativeRowError, ReadIdentityRows};

use super::{CheckedSemanticNodeV2, CompleteEmission};

#[derive(Clone, Debug, Default)]
pub(super) struct IdentityRowSelection {
    pub(super) declarations: Vec<usize>,
    pub(super) fields: Vec<usize>,
}

impl CompleteEmission {
    /// Derive producer membership again after every final carry/rekey. These
    /// flags avoid allocating structural comparisons in the budgeted adapter;
    /// they do not replace the subsequent native validation of the rows.
    pub(super) fn with_identity_row_selection(mut self, nodes: &[CheckedSemanticNodeV2]) -> Self {
        self.identity_row_selection.declarations =
            self.selected_exact_declaration_rows
                .iter()
                .enumerate()
                .filter_map(|(index, row)| {
                    nodes.iter().any(|node| {
                fsl_semantics::model::intake::selected_exact_declaration_row_matches_node(row, node)
            }).then_some(index)
                })
                .collect();
        self.identity_row_selection.fields = self
            .selected_exact_field_rows
            .iter()
            .enumerate()
            .filter_map(|(index, row)| {
                nodes
                    .iter()
                    .any(|node| {
                        fsl_semantics::model::intake::selected_exact_field_row_matches_node(
                            row, node,
                        )
                    })
                    .then_some(index)
            })
            .collect();
        self
    }

    pub(super) fn materialize_identity_rows(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        budget: &mut NativeJoinBudget,
    ) -> Result<ReadIdentityRows, IdentityFileRefusal> {
        let (declarations, fields) = self.identity_input_rows(budget)?;
        let joined =
            SelectedExactIdentities::from_stage_rows(package, declarations, fields, budget)
                .map_err(|error| match budget.first_unpaid() {
                    Some(denied) => {
                        IdentityFileRefusal::Rows(NativeRowError::exhausted(denied, budget))
                    }
                    None => IdentityFileRefusal::Native(Box::new(error)),
                })?;
        self.identity_output_rows(package, &joined, budget)
    }

    pub(super) fn identity_input_rows(
        &self,
        budget: &mut NativeJoinBudget,
    ) -> Result<(Vec<SelectedExactDeclarationRow>, Vec<SelectedExactFieldRow>), IdentityFileRefusal>
    {
        let locus = charge::start(budget, "identity_rows")?;
        // The native reader peeks at its owned input iterator. Build that
        // input only after accounting for each producer-owned copy.
        charge::items(
            budget,
            locus,
            self.identity_row_selection.declarations.len(),
        )?;
        let mut declarations = Vec::with_capacity(self.identity_row_selection.declarations.len());
        for &index in &self.identity_row_selection.declarations {
            let row = &self.selected_exact_declaration_rows[index];
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(index),
                form: "identity_declaration_input",
            };
            charge::work(budget, locus, 1)?;
            declaration(budget, locus, row)?;
            declarations.push(row.clone());
        }
        charge::items(budget, locus, self.identity_row_selection.fields.len())?;
        let mut fields = Vec::with_capacity(self.identity_row_selection.fields.len());
        for &index in &self.identity_row_selection.fields {
            let row = &self.selected_exact_field_rows[index];
            let locus = adapter_locus(index, "identity_field_input");
            charge::work(budget, locus, 1)?;
            field(budget, locus, row)?;
            fields.push(row.clone());
        }
        Ok((declarations, fields))
    }

    pub(super) fn identity_output_rows(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        joined: &SelectedExactIdentities,
        budget: &mut NativeJoinBudget,
    ) -> Result<ReadIdentityRows, IdentityFileRefusal> {
        let locus = package_locus("identity_declaration_output");
        let count = joined.declaration_rows().count();
        charge::items(budget, locus, count)?;
        let mut declarations = Vec::with_capacity(count);
        for (index, row) in joined.declaration_rows().enumerate() {
            let locus = NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(index),
                form: "identity_declaration_output",
            };
            charge::work(budget, locus, 1)?;
            declaration(budget, locus, row)?;
            declarations.push(row.clone());
        }
        let locus = package_locus("identity_field_output");
        charge::items(budget, locus, joined.field_rows().len())?;
        let mut fields = Vec::with_capacity(joined.field_rows().len());
        for (index, row) in joined.field_rows().iter().enumerate() {
            let locus = adapter_locus(index, "identity_field_output");
            charge::work(budget, locus, 1)?;
            field(budget, locus, row)?;
            fields.push(row.clone());
        }
        let locus = package_locus("identity_record_output");
        charge::items(budget, locus, self.selected_source_record_rows.len())?;
        let mut records = Vec::with_capacity(self.selected_source_record_rows.len());
        for (index, row) in self.selected_source_record_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_record_output");
            records.push(copy_source_record(row, budget, locus)?);
        }
        let locus = package_locus("identity_tuple_output");
        charge::items(budget, locus, self.selected_source_tuple_rows.len())?;
        let mut tuples = Vec::with_capacity(self.selected_source_tuple_rows.len());
        for (index, row) in self.selected_source_tuple_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_tuple_output");
            charge::work(budget, locus, 1)?;
            charge::node(budget, locus, &row.structural_node)?;
            charge::text(budget, locus, &row.source_authority)?;
            charge::text(budget, locus, &row.source_identity)?;
            charge::texts(budget, locus, &row.qualified_declaration)?;
            charge::items(budget, locus, row.positions.len())?;
            for position in &row.positions {
                charge::work(budget, locus, 1)?;
                if let Some(node) = &position.type_node {
                    charge::node(budget, locus, node)?;
                }
                if let Some(value_type) = &position.value_type {
                    charge::value_type(budget, locus, value_type)?;
                }
                if let Some(rendering) = &position.member_type {
                    charge::text(budget, locus, rendering)?;
                }
                charge::items(budget, locus, position.collections.len())?;
                for layer in &position.collections {
                    charge::text(budget, locus, &layer.kind)?;
                    charge::text(budget, locus, &layer.minimum)?;
                    charge::text(budget, locus, &layer.maximum)?;
                }
            }
            tuples.push(row.clone());
        }
        let locus = package_locus("identity_union_output");
        charge::items(budget, locus, self.selected_source_union_rows.len())?;
        let mut unions = Vec::with_capacity(self.selected_source_union_rows.len());
        for (index, row) in self.selected_source_union_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_union_output");
            unions.push(copy_source_union(row, budget, locus)?);
        }
        let locus = package_locus("identity_object_output");
        charge::items(budget, locus, self.selected_source_object_rows.len())?;
        let mut objects = Vec::with_capacity(self.selected_source_object_rows.len());
        let mut source_object_member_facts =
            Vec::with_capacity(self.source_object_member_facts.len());
        charge::items(budget, locus, self.source_object_member_facts.len())?;
        for (index, facts) in self.source_object_member_facts.iter().enumerate() {
            let locus = adapter_locus(index, "identity_object_member_output");
            charge::items(budget, locus, facts.len())?;
            source_object_member_facts.push(
                facts
                    .iter()
                    .map(|fact| {
                        charge::work(budget, locus, 1)?;
                        charge::text(budget, locus, &fact.original_member_identity)?;
                        charge::text(budget, locus, &fact.admitted_name)?;
                        if let Some(value_type) = &fact.value_type {
                            charge::value_type(budget, locus, value_type)?;
                        }
                        Ok(fact.clone())
                    })
                    .collect::<Result<Vec<_>, NativeRowError>>()?,
            );
        }
        let mut source_object_operations = Vec::with_capacity(self.source_object_operations.len());
        charge::items(budget, locus, self.source_object_operations.len())?;
        for (index, own) in self.source_object_operations.iter().enumerate() {
            let locus = adapter_locus(index, "identity_object_operation_output");
            charge::items(budget, locus, own.len())?;
            source_object_operations.push(
                own.iter()
                    .map(|operation| {
                        charge::work(budget, locus, 1)?;
                        charge::text(budget, locus, &operation.identity)?;
                        Ok(operation.clone())
                    })
                    .collect::<Result<Vec<_>, NativeRowError>>()?,
            );
        }
        for (index, row) in self.selected_source_object_rows.iter().enumerate() {
            objects.push(copy_source_object(
                row,
                budget,
                adapter_locus(index, "identity_object_output"),
            )?);
        }
        let locus = package_locus("identity_operation_output");
        charge::items(budget, locus, self.selected_source_operation_rows.len())?;
        let mut operations = Vec::with_capacity(self.selected_source_operation_rows.len());
        for (index, row) in self.selected_source_operation_rows.iter().enumerate() {
            operations.push(copy_source_operation(
                row,
                budget,
                adapter_locus(index, "identity_operation_output"),
            )?);
        }
        charge::text(
            budget,
            package_locus("identity_package_output"),
            package.name(),
        )?;
        let locus = package_locus("identity_model_enum_output");
        charge::items(
            budget,
            locus,
            self.selected_model_enum_declaration_rows.len(),
        )?;
        for (index, row) in self.selected_model_enum_declaration_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_model_enum_declaration_output");
            charge::work(budget, locus, 1)?;
            charge::node(budget, locus, &row.structural_node)?;
            charge::text(budget, locus, &row.selected_document)?;
            charge::text(budget, locus, &row.original_identity)?;
        }
        charge::items(budget, locus, self.selected_model_enum_member_rows.len())?;
        for (index, row) in self.selected_model_enum_member_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_model_enum_member_output");
            charge::work(budget, locus, 1)?;
            charge::node(budget, locus, &row.structural_node)?;
            charge::node(budget, locus, &row.declaration_node)?;
            charge::text(budget, locus, &row.selected_document)?;
            charge::text(budget, locus, &row.enum_original_identity)?;
            charge::text(budget, locus, &row.member_original_identity)?;
            charge::text(budget, locus, &row.case)?;
        }
        let model_enum_shapes = self.selected_ir_model_enum_shape_rows(budget)?;
        let locus = package_locus("identity_model_union_output");
        charge::items(budget, locus, self.selected_model_union_rows.len())?;
        for (index, row) in self.selected_model_union_rows.iter().enumerate() {
            model_union(
                budget,
                adapter_locus(index, "identity_model_union_output"),
                row,
            )?;
        }
        let locus = package_locus("identity_model_tuple_output");
        charge::items(budget, locus, self.selected_tuple_declaration_rows.len())?;
        for (index, row) in self.selected_tuple_declaration_rows.iter().enumerate() {
            let locus = adapter_locus(index, "identity_model_tuple_output");
            charge::work(budget, locus, 1)?;
            charge::node(budget, locus, &row.structural_node)?;
            charge::text(budget, locus, &row.selected_document)?;
            charge::text(budget, locus, &row.original_identity)?;
            let mut pending = vec![row.node_key.view()];
            while let Some(view) = pending.pop() {
                charge::work(budget, locus, 1)?;
                charge::text(budget, locus, view.package())?;
                for segment in view.path() {
                    charge::work(budget, locus, 1)?;
                    match segment {
                        PathSegmentView::Text(text) => charge::text(budget, locus, text)?,
                        PathSegmentView::Node(node) => pending.push(node),
                    }
                }
            }
        }
        let model_tuples = self.selected_tuple_declaration_rows.clone();
        Ok(ReadIdentityRows::of_rows_with_source_rows(
            package,
            declarations,
            fields,
            records,
            unions,
            objects,
            operations,
            source_object_member_facts,
            source_object_operations,
        )
        .with_source_tuples(tuples)
        .with_source_enums(self.selected_source_enum_rows(budget)?)
        .with_model_enums(
            self.selected_model_enum_declaration_rows.clone(),
            self.selected_model_enum_member_rows.clone(),
            model_enum_shapes,
        )
        .with_model_tuples(model_tuples)
        .with_model_unions(self.selected_model_union_rows.clone()))
    }
}

fn copy_source_object(
    row: &SelectedSourceObjectRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceObjectRow, NativeRowError> {
    charge::work(budget, locus, 1)?;
    charge::node(budget, locus, &row.structural_node)?;
    charge::text(budget, locus, &row.source_authority)?;
    charge::text(budget, locus, &row.source_identity)?;
    charge::items(budget, locus, row.supertypes.len())?;
    for node in &row.supertypes {
        charge::node(budget, locus, node)?;
    }
    charge::texts(budget, locus, &row.identity_fields)?;
    charge::items(budget, locus, row.members.len())?;
    for member in row.members.iter().chain(
        row.operations
            .iter()
            .flat_map(|operation| &operation.parameters),
    ) {
        charge::work(budget, locus, 1)?;
        charge::text(budget, locus, &member.name)?;
        if let Some(node) = &member.type_node {
            charge::node(budget, locus, node)?;
        }
        if let Some(rendering) = &member.member_type {
            charge::text(budget, locus, rendering)?;
        }
        charge::items(budget, locus, member.collections.len())?;
    }
    charge::items(budget, locus, row.populations.len())?;
    for population in &row.populations {
        charge::work(budget, locus, 1)?;
        charge::text(budget, locus, &population.name)?;
    }
    Ok(row.clone())
}

fn copy_source_operation(
    row: &SelectedSourceOperationRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceOperationRow, NativeRowError> {
    charge::work(budget, locus, 1)?;
    charge::text(budget, locus, &row.source_authority)?;
    charge::text(budget, locus, &row.source_identity)?;
    charge::node(budget, locus, &row.anchor_id)?;
    charge::node(budget, locus, &row.structural_node)?;
    Ok(row.clone())
}

/// Convert one authentic retained record after all of its copies are paid.
pub(super) fn copy_source_record(
    row: &super::SelectedSourceRecordRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceRecordRow, NativeRowError> {
    charge::work(budget, locus, 1)?;
    charge::node(budget, locus, &row.structural_node)?;
    charge::text(budget, locus, &row.source_authority)?;
    charge::text(budget, locus, &row.source_identity)?;
    charge::texts(budget, locus, &row.qualified_declaration)?;
    charge::items(budget, locus, row.members.len())?;
    for member in &row.members {
        let locus = NativeJoinLocus {
            source: locus.source,
            form: "identity_record_member_output",
        };
        charge::work(budget, locus, 1)?;
        charge::text(budget, locus, &member.original_member_identity)?;
        charge::text(budget, locus, &member.admitted_name)?;
        if let Some(node) = &member.type_node {
            charge::node(budget, locus, node)?;
        }
        if let Some(value_type) = &member.value_type {
            charge::value_type(budget, locus, value_type)?;
        }
        if let Some(rendering) = &member.member_type {
            charge::text(budget, locus, rendering)?;
        }
        charge::items(budget, locus, member.collections.len())?;
    }
    Ok(SelectedSourceRecordRow {
        structural_node: row.structural_node.clone(),
        source_authority: row.source_authority.clone(),
        source_identity: row.source_identity.clone(),
        qualified_declaration: row.qualified_declaration.clone(),
        record_key: row.record_key.clone(),
        members: row
            .members
            .iter()
            .map(
                |member| filament_contract_model::SelectedSourceRecordMemberRow {
                    original_member_identity: member.original_member_identity.clone(),
                    admitted_name: member.admitted_name.clone(),
                    presence: member.presence,
                    type_node: member.type_node.clone(),
                    value_type: member.value_type.clone(),
                    member_type: member.member_type.clone(),
                    collections: member.collections.clone(),
                },
            )
            .collect(),
    })
}

/// Copy one authentic retained union only after charging its full owned payload.
pub(super) fn copy_source_union(
    row: &SelectedSourceUnionRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceUnionRow, NativeRowError> {
    charge::work(budget, locus, 1)?;
    union(budget, locus, row)?;
    Ok(row.clone())
}

fn adapter_locus(index: usize, form: &'static str) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(index),
        form,
    }
}

fn package_locus(form: &'static str) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::Package,
        form,
    }
}

fn effective(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    value: &EffectiveId,
) -> Result<(), NativeRowError> {
    charge::items(budget, locus, value.owner_chain().len())?;
    for original in value.owner_chain() {
        charge::text(budget, locus, original.package())?;
        charge::text(budget, locus, original.node())?;
    }
    Ok(())
}

fn member(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    value: &MemberId,
) -> Result<(), NativeRowError> {
    charge::text(budget, locus, value.member())?;
    match value.owner() {
        MemberOwner::Node(_) => Ok(()),
        MemberOwner::Effective(value) => effective(budget, locus, value),
    }
}

fn declaration(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    row: &SelectedExactDeclarationRow,
) -> Result<(), NativeRowError> {
    charge::node(budget, locus, &row.structural_node)?;
    charge::text(budget, locus, &row.selected_document)?;
    charge::text(budget, locus, &row.original_identity)?;
    match &row.exact_identity {
        SelectedExactIdentity::Object(value) => effective(budget, locus, value),
        SelectedExactIdentity::DeclaredUnit(value) => charge::unit(budget, locus, value),
        SelectedExactIdentity::Record(_) | SelectedExactIdentity::Union(_) => Ok(()),
    }
}

fn field(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    row: &SelectedExactFieldRow,
) -> Result<(), NativeRowError> {
    charge::node(budget, locus, &row.record_node)?;
    charge::text(budget, locus, &row.selected_document)?;
    charge::text(budget, locus, &row.record_original_identity)?;
    charge::text(budget, locus, &row.field_original_identity)?;
    member(budget, locus, &row.member_id)
}

fn union(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    row: &SelectedSourceUnionRow,
) -> Result<(), NativeRowError> {
    charge::node(budget, locus, &row.structural_node)?;
    charge::text(budget, locus, &row.source_authority)?;
    charge::text(budget, locus, &row.source_identity)?;
    charge::texts(budget, locus, &row.qualified_declaration)?;
    charge::items(budget, locus, row.members.len())?;
    for member in &row.members {
        let locus = NativeJoinLocus {
            source: locus.source,
            form: "identity_union_member_output",
        };
        charge::work(budget, locus, 1)?;
        charge::text(budget, locus, member.member.identifier())?;
        charge::text(budget, locus, member.member.variant().case())?;
        charge::items(budget, locus, member.payload_nodes.len())?;
        for node in &member.payload_nodes {
            charge::node(budget, locus, node)?;
        }
        charge::items(budget, locus, member.payload.len())?;
        for value in &member.payload {
            charge::value_type(budget, locus, value)?;
        }
        charge::items(budget, locus, member.clock_payload.len())?;
        for entry in &member.clock_payload {
            charge::text(budget, locus, &entry.member_type)?;
            charge::items(budget, locus, entry.collections.len())?;
        }
    }
    Ok(())
}

/// Charges the producer-owned copy of one model union row: its node, its
/// document, and each case's name, original identity, sealed member and
/// payload.
fn model_union(
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    row: &filament_contract_model::SelectedModelUnionRow,
) -> Result<(), NativeRowError> {
    use filament_contract_model::SelectedModelUnionPayload as Payload;

    charge::node(budget, locus, &row.structural_node)?;
    charge::text(budget, locus, &row.selected_document)?;
    charge::items(budget, locus, row.cases.len())?;
    for case in &row.cases {
        let locus = NativeJoinLocus {
            source: locus.source,
            form: "identity_model_union_case_output",
        };
        charge::work(budget, locus, 1)?;
        charge::text(budget, locus, &case.name)?;
        charge::text(budget, locus, case.original_case.package())?;
        charge::text(budget, locus, case.original_case.node())?;
        charge::text(budget, locus, case.member.identifier())?;
        match &case.payload {
            Payload::None => {}
            Payload::Clock { payload_type } => charge::text(budget, locus, payload_type)?,
            Payload::Data {
                node,
                original_type,
            } => {
                charge::node(budget, locus, node)?;
                charge::value_type(budget, locus, original_type)?;
            }
        }
    }
    Ok(())
}
