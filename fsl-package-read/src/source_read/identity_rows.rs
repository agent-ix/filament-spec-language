// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: derive reader identity rows from the producer emission.

use filament_contract_model::{
    ExactTypeProjectionBoundedError, NativeJoinLocus, NativeJoinLocusSource, SelectedExactDeclarationRow,
    SelectedExactFieldRow, SelectedExactIdentities, SelectedExactIdentity, SelectedSourceObjectRow,
    SelectedSourceOperationRow, SelectedSourceRecordRow, SelectedSourceUnionRow,
};
use filament_exact::{Bounds, EffectiveId, MemberId, MemberOwner, PathSegmentView, StorageBudget};
use fsl_package_base::{Emission, SelectedSourceRecordRow as PackageSourceRecordRow};
use ix_trace_rs::implements;

use crate::native_row::{self as charge, NativeLedger};
use crate::{IdentityFileRefusal, NativeRowError, ReadIdentityRows};

macro_rules! test_support_api {
    ($(#[$meta:meta])* fn $name:ident $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$meta])*
        pub fn $name $($item)*
        #[cfg(not(feature = "test-support"))]
        $(#[$meta])*
        pub(crate) fn $name $($item)*
    };
}

/// Derive reader identity rows from one emission and its admitted package.
#[implements("FR-531-AC-21")]
pub fn identity_rows(
    emission: &Emission,
    package: &filament_contract_model::CheckedPackageV2,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ReadIdentityRows, IdentityFileRefusal> {
    // Keep the producer rows reserved across the IR join.
    let mut ledger = NativeLedger::new(bounds, storage)
        .map_err(crate::row_ledger::stopped("identity_rows"))?;
    let (declarations, fields) = identity_input_rows(emission, &mut ledger)?;
    let joined =
        SelectedExactIdentities::from_stage_rows_bounded(package, declarations, fields, bounds, storage)
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(error) => IdentityFileRefusal::Native(Box::new(error)),
                ExactTypeProjectionBoundedError::Stopped(stop) =>
                    crate::row_ledger::stopped("identity_rows")(stop).into(),
            })?;
    identity_output_rows(emission, package, &joined, &mut ledger)
}

test_support_api! {
fn identity_input_rows(
    emission: &Emission,
    budget: &mut NativeLedger<'_>,
) -> Result<(Vec<SelectedExactDeclarationRow>, Vec<SelectedExactFieldRow>), IdentityFileRefusal> {
    let (declaration_indexes, field_indexes) =
        fsl_package_base::internal::emission_identity_selection(emission);
    let locus = charge::start(budget, "identity_rows")?;
    // The native reader peeks at its owned input iterator. Build that
    // input only after accounting for each producer-owned copy.
    charge::items(budget, locus, declaration_indexes.len())?;
    let mut declarations = Vec::with_capacity(declaration_indexes.len());
    for &index in declaration_indexes {
        let row = &emission.selected_exact_declaration_rows()[index];
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "identity_declaration_input",
        };
        charge::poll(budget, locus)?;
        declaration(budget, locus, row)?;
        declarations.push(row.clone());
    }
    charge::items(budget, locus, field_indexes.len())?;
    let mut fields = Vec::with_capacity(field_indexes.len());
    for &index in field_indexes {
        let row = &emission.selected_exact_field_rows()[index];
        let locus = adapter_locus(index, "identity_field_input");
        charge::poll(budget, locus)?;
        field(budget, locus, row)?;
        fields.push(row.clone());
    }
    Ok((declarations, fields))
}
}

test_support_api! {
#[implements("FR-531-AC-84")]
fn identity_output_rows(
    emission: &Emission,
    package: &filament_contract_model::CheckedPackageV2,
    joined: &SelectedExactIdentities,
    budget: &mut NativeLedger<'_>,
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
        charge::poll(budget, locus)?;
        declaration(budget, locus, row)?;
        declarations.push(row.clone());
    }
    let locus = package_locus("identity_field_output");
    charge::items(budget, locus, joined.field_rows().len())?;
    let mut fields = Vec::with_capacity(joined.field_rows().len());
    for (index, row) in joined.field_rows().iter().enumerate() {
        let locus = adapter_locus(index, "identity_field_output");
        charge::poll(budget, locus)?;
        field(budget, locus, row)?;
        fields.push(row.clone());
    }
    let locus = package_locus("identity_record_output");
    charge::items(budget, locus, emission.selected_source_record_rows().len())?;
    let mut records = Vec::with_capacity(emission.selected_source_record_rows().len());
    for (index, row) in emission.selected_source_record_rows().iter().enumerate() {
        let locus = adapter_locus(index, "identity_record_output");
        records.push(copy_source_record(row, budget, locus)?);
    }
    let locus = package_locus("identity_tuple_output");
    charge::items(budget, locus, emission.selected_source_tuple_rows().len())?;
    let mut tuples = Vec::with_capacity(emission.selected_source_tuple_rows().len());
    for (index, row) in emission.selected_source_tuple_rows().iter().enumerate() {
        let locus = adapter_locus(index, "identity_tuple_output");
        charge::poll(budget, locus)?;
        charge::node(budget, locus, &row.structural_node)?;
        charge::text(budget, locus, &row.source_authority)?;
        charge::text(budget, locus, &row.source_identity)?;
        charge::texts(budget, locus, &row.qualified_declaration)?;
        charge::items(budget, locus, row.positions.len())?;
        for position in &row.positions {
            charge::poll(budget, locus)?;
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
    charge::items(budget, locus, emission.selected_source_union_rows().len())?;
    let mut unions = Vec::with_capacity(emission.selected_source_union_rows().len());
    for (index, row) in emission.selected_source_union_rows().iter().enumerate() {
        let locus = adapter_locus(index, "identity_union_output");
        unions.push(copy_source_union(row, budget, locus)?);
    }
    let locus = package_locus("identity_object_output");
    charge::items(budget, locus, emission.selected_source_object_rows().len())?;
    let mut objects = Vec::with_capacity(emission.selected_source_object_rows().len());
    let mut source_object_member_facts =
        Vec::with_capacity(emission.source_object_member_facts().len());
    charge::items(budget, locus, emission.source_object_member_facts().len())?;
    for (index, facts) in emission.source_object_member_facts().iter().enumerate() {
        let locus = adapter_locus(index, "identity_object_member_output");
        charge::items(budget, locus, facts.len())?;
        source_object_member_facts.push(
            facts
                .iter()
                .map(|fact| {
                    charge::poll(budget, locus)?;
                    let (original_member_identity, admitted_name, _, value_type) =
                        fsl_package_base::internal::source_object_member_facts(fact);
                    charge::text(budget, locus, original_member_identity)?;
                    charge::text(budget, locus, admitted_name)?;
                    if let Some(value_type) = value_type {
                        charge::value_type(budget, locus, value_type)?;
                    }
                    Ok(fact.clone())
                })
                .collect::<Result<Vec<_>, NativeRowError>>()?,
        );
    }
    let mut source_object_operations =
        Vec::with_capacity(emission.source_object_operations().len());
    charge::items(budget, locus, emission.source_object_operations().len())?;
    for (index, own) in emission.source_object_operations().iter().enumerate() {
        let locus = adapter_locus(index, "identity_object_operation_output");
        charge::items(budget, locus, own.len())?;
        source_object_operations.push(
            own.iter()
                .map(|operation| {
                    charge::poll(budget, locus)?;
                    let (identity, _) =
                        fsl_package_base::internal::source_object_operation_facts(operation);
                    charge::text(budget, locus, identity)?;
                    Ok(operation.clone())
                })
                .collect::<Result<Vec<_>, NativeRowError>>()?,
        );
    }
    for (index, row) in emission.selected_source_object_rows().iter().enumerate() {
        objects.push(copy_source_object(
            row,
            budget,
            adapter_locus(index, "identity_object_output"),
        )?);
    }
    let locus = package_locus("identity_operation_output");
    charge::items(
        budget,
        locus,
        emission.selected_source_operation_rows().len(),
    )?;
    let mut operations = Vec::with_capacity(emission.selected_source_operation_rows().len());
    for (index, row) in emission.selected_source_operation_rows().iter().enumerate() {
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
        emission.selected_model_enum_declaration_rows().len(),
    )?;
    for (index, row) in emission
        .selected_model_enum_declaration_rows()
        .iter()
        .enumerate()
    {
        let locus = adapter_locus(index, "identity_model_enum_declaration_output");
        charge::poll(budget, locus)?;
        charge::node(budget, locus, &row.structural_node)?;
        charge::text(budget, locus, &row.selected_document)?;
        charge::text(budget, locus, &row.original_identity)?;
    }
    charge::items(
        budget,
        locus,
        emission.selected_model_enum_member_rows().len(),
    )?;
    for (index, row) in emission
        .selected_model_enum_member_rows()
        .iter()
        .enumerate()
    {
        let locus = adapter_locus(index, "identity_model_enum_member_output");
        charge::poll(budget, locus)?;
        charge::node(budget, locus, &row.structural_node)?;
        charge::node(budget, locus, &row.declaration_node)?;
        charge::text(budget, locus, &row.selected_document)?;
        charge::text(budget, locus, &row.enum_original_identity)?;
        charge::text(budget, locus, &row.member_original_identity)?;
        charge::text(budget, locus, &row.case)?;
    }
    let model_enum_shapes =
        crate::source_read::selected_rows::selected_ir_model_enum_shape_rows(emission, budget)?;
    let locus = package_locus("identity_model_union_output");
    charge::items(budget, locus, emission.selected_model_union_rows().len())?;
    for (index, row) in emission.selected_model_union_rows().iter().enumerate() {
        model_union(
            budget,
            adapter_locus(index, "identity_model_union_output"),
            row,
        )?;
    }
    let locus = package_locus("identity_model_tuple_output");
    charge::items(
        budget,
        locus,
        emission.selected_tuple_declaration_rows().len(),
    )?;
    for (index, row) in emission
        .selected_tuple_declaration_rows()
        .iter()
        .enumerate()
    {
        let locus = adapter_locus(index, "identity_model_tuple_output");
        charge::poll(budget, locus)?;
        charge::node(budget, locus, &row.structural_node)?;
        charge::text(budget, locus, &row.selected_document)?;
        charge::text(budget, locus, &row.original_identity)?;
        let mut pending = vec![row.node_key.view()];
        while let Some(view) = pending.pop() {
            charge::poll(budget, locus)?;
            charge::text(budget, locus, view.package())?;
            for segment in view.path() {
                charge::poll(budget, locus)?;
                match segment {
                    PathSegmentView::Text(text) => charge::text(budget, locus, text)?,
                    PathSegmentView::Node(node) => pending.push(node),
                }
            }
        }
    }
    let model_tuples = emission.selected_tuple_declaration_rows().to_vec();
    ReadIdentityRows::of_rows_with_source_rows(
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
    .with_source_enums(crate::source_read::selected_rows::selected_source_enum_rows(
        emission, budget,
    )?)
    .with_model_enums(
        emission.selected_model_enum_declaration_rows().to_vec(),
        emission.selected_model_enum_member_rows().to_vec(),
        model_enum_shapes,
    )
    .with_model_tuples(model_tuples)
    .with_model_unions(emission.selected_model_union_rows().to_vec())
    .with_model_aliases(fsl_package_base::internal::emission_model_aliases(emission), budget)
}
}

fn copy_source_object(
    row: &SelectedSourceObjectRow,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceObjectRow, NativeRowError> {
    charge::poll(budget, locus)?;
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
            .flat_map(|operation| {
                operation.parameters.iter().chain(operation.result.iter().flatten())
            }),
    ) {
        charge::poll(budget, locus)?;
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
        charge::poll(budget, locus)?;
        charge::text(budget, locus, &population.name)?;
    }
    Ok(row.clone())
}

fn copy_source_operation(
    row: &SelectedSourceOperationRow,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceOperationRow, NativeRowError> {
    charge::poll(budget, locus)?;
    charge::text(budget, locus, &row.source_authority)?;
    charge::text(budget, locus, &row.source_identity)?;
    charge::node(budget, locus, &row.anchor_id)?;
    charge::node(budget, locus, &row.structural_node)?;
    Ok(row.clone())
}

test_support_api! {
/// Convert one authentic retained record after all of its copies are paid.
fn copy_source_record(
    row: &PackageSourceRecordRow,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceRecordRow, NativeRowError> {
    let (
        structural_node,
        source_authority,
        source_identity,
        qualified_declaration,
        record_key,
        members,
    ) = fsl_package_base::internal::source_record_fields(row);
    charge::poll(budget, locus)?;
    charge::node(budget, locus, structural_node)?;
    charge::text(budget, locus, source_authority)?;
    charge::text(budget, locus, source_identity)?;
    charge::texts(budget, locus, qualified_declaration)?;
    charge::items(budget, locus, members.len())?;
    for member in members {
        let locus = NativeJoinLocus {
            source: locus.source,
            form: "identity_record_member_output",
        };
        charge::poll(budget, locus)?;
        let (
            original_member_identity,
            admitted_name,
            _,
            type_node,
            value_type,
            member_type,
            collections,
        ) = fsl_package_base::internal::source_record_member_fields(member);
        charge::text(budget, locus, original_member_identity)?;
        charge::text(budget, locus, admitted_name)?;
        if let Some(node) = type_node {
            charge::node(budget, locus, node)?;
        }
        if let Some(value_type) = value_type {
            charge::value_type(budget, locus, value_type)?;
        }
        if let Some(rendering) = member_type {
            charge::text(budget, locus, rendering)?;
        }
        charge::items(budget, locus, collections.len())?;
    }
    let copied_members = members
        .iter()
        .map(|member| {
            let (
                original_member_identity,
                admitted_name,
                presence,
                type_node,
                _,
                member_type,
                collections,
            ) = fsl_package_base::internal::source_record_member_fields(member);
            filament_contract_model::SelectedSourceRecordMemberRow {
                original_member_identity: original_member_identity.into(),
                admitted_name: admitted_name.into(),
                presence,
                type_node: type_node.cloned(),
                // The IR row shares its value type; no value is copied.
                value_type: member.value_type.clone(),
                member_type: member_type.map(Into::into),
                collections: collections.to_vec(),
            }
        })
        .collect();
    Ok(SelectedSourceRecordRow {
        structural_node: structural_node.clone(),
        source_authority: source_authority.into(),
        source_identity: source_identity.into(),
        qualified_declaration: qualified_declaration.to_vec(),
        record_key: record_key.clone(),
        members: copied_members,
    })
}
}

test_support_api! {
/// Copy one authentic retained union only after charging its full owned payload.
fn copy_source_union(
    row: &SelectedSourceUnionRow,
    budget: &mut NativeLedger<'_>,
    locus: NativeJoinLocus,
) -> Result<SelectedSourceUnionRow, NativeRowError> {
    charge::poll(budget, locus)?;
    union(budget, locus, row)?;
    Ok(row.clone())
}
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
    budget: &mut NativeLedger<'_>,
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
    budget: &mut NativeLedger<'_>,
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
    budget: &mut NativeLedger<'_>,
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
    budget: &mut NativeLedger<'_>,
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
    budget: &mut NativeLedger<'_>,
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
        charge::poll(budget, locus)?;
        charge::text(budget, locus, member.member.identifier())?;
        charge::text(budget, locus, member.member.variant().case())?;
        charge::items(budget, locus, member.payload_nodes.len())?;
        for node in &member.payload_nodes {
            charge::node(budget, locus, node)?;
        }
        charge::items(budget, locus, member.payload.len())?;
        for value in member.payload.iter() {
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
    budget: &mut NativeLedger<'_>,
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
        charge::poll(budget, locus)?;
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
