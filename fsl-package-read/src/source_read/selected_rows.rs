#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-531: accounted selected-monitor row materialization from one emission.

use filament_contract_model::{
    NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource, SelectedSourceEnumRow,
};

use crate::native_row as charge;
use crate::NativeRowError;

use fsl_package_base::{Emission, SelectedSourceCollectionRow};

pub fn selected_source_enum_rows(
    emission: &Emission,
    budget: &mut NativeJoinBudget,
) -> Result<Vec<SelectedSourceEnumRow>, NativeRowError> {
    // Materialize complete source enum rows in canonical variant order under
    // the caller's shared native allowance.
    //
    // Every owned row and payload is precharged before copying. These are
    // original producer claims; IR's subsequent join establishes admission.
    //
    // # Errors
    //
    // A compact [`NativeRowError`] on an unpaid charge or an incomplete case
    // population. A preceding denial is preserved without resuming over it.
    let locus = charge::start(budget, "selected_source_enum_rows")?;
    charge::items(
        budget,
        locus,
        emission.selected_enum_declaration_rows().len(),
    )?;
    let mut expected_members = 0_u128;
    for (index, declaration) in emission.selected_enum_declaration_rows().iter().enumerate() {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "source_enum_declaration_row",
        };
        charge::work(budget, locus, 1)?;
        expected_members =
            expected_members.saturating_add(declaration.shape.variants().count() as u128);
    }
    if expected_members != emission.selected_enum_member_rows().len() as u128 {
        return Err(NativeRowError::incomplete_enum(locus));
    }
    for (index, declaration) in emission.selected_enum_declaration_rows().iter().enumerate() {
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "source_enum_declaration_row",
        };
        charge::enum_declaration(budget, locus, declaration)?;
        let variants = declaration.shape.variants().count();
        charge::items(budget, locus, variants)?;
        // Account for the borrowed population scan and the repeated scan
        // during materialization. VariantId comparisons use Exact's core,
        // avoiding CheckedNodeId comparison's temporary task allocation.
        charge::work(
            budget,
            locus,
            (emission.selected_enum_member_rows().len() as u128)
                .saturating_mul((variants as u128).saturating_add(1))
                .saturating_mul(2),
        )?;
        let population = emission
            .selected_enum_member_rows()
            .iter()
            .filter(|member| member.variant.owner() == &declaration.node_key)
            .count();
        if population != variants {
            return Err(NativeRowError::incomplete_enum(locus));
        }
        for variant in declaration.shape.variants() {
            let mut matching = emission
                .selected_enum_member_rows()
                .iter()
                .enumerate()
                .filter(|(_, member)| &member.variant == variant);
            let Some((member_index, member)) = matching.next() else {
                return Err(NativeRowError::incomplete_enum(locus));
            };
            if matching.next().is_some() {
                return Err(NativeRowError::incomplete_enum(locus));
            }
            charge::enum_member(
                budget,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::AdapterRow(member_index),
                    form: "source_enum_member_row",
                },
                member,
            )?;
        }
    }

    let mut rows = Vec::with_capacity(emission.selected_enum_declaration_rows().len());
    for declaration in emission.selected_enum_declaration_rows() {
        let mut members = Vec::with_capacity(declaration.shape.variants().count());
        for variant in declaration.shape.variants() {
            let member = emission
                .selected_enum_member_rows()
                .iter()
                .find(|member| &member.variant == variant)
                .expect("preflight found exactly one original member per variant");
            members.push(member.clone());
        }
        rows.push(SelectedSourceEnumRow {
            declaration: declaration.clone(),
            members,
        });
    }
    Ok(rows)
}

pub fn selected_ir_model_enum_shape_rows(
    emission: &Emission,
    budget: &mut NativeJoinBudget,
) -> Result<Vec<filament_contract_model::SelectedModelEnumShapeRow>, NativeRowError> {
    // Convert model enum shape rows to IR's native selected-monitor row type,
    // preserving complete original shapes, cases and identities.
    //
    // # Errors
    //
    // A compact [`NativeRowError`] before an allocation whose charge cannot
    // be admitted by the caller's shared budget.
    let locus = charge::start(budget, "selected_model_enum_shape_rows")?;
    charge::items(
        budget,
        locus,
        emission.selected_model_enum_shape_rows().len(),
    )?;
    for (index, row) in emission.selected_model_enum_shape_rows().iter().enumerate() {
        let (structural_node, _, selected_document, original_identity, shape, cases) =
            fsl_package_base::internal::model_enum_shape_fields(row);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(index),
            form: "model_enum_shape_row",
        };
        charge::node(budget, locus, structural_node)?;
        charge::text(budget, locus, selected_document)?;
        charge::text(budget, locus, original_identity)?;
        charge::enum_shape(budget, locus, shape)?;
        charge::items(budget, locus, cases.len())?;
        for case in cases {
            let (case_name, structural_node, _, member_original_identity, variant) =
                fsl_package_base::internal::model_enum_shape_case_fields(case);
            charge::node(budget, locus, structural_node)?;
            charge::text(budget, locus, case_name)?;
            charge::text(budget, locus, member_original_identity)?;
            charge::text(budget, locus, variant.case())?;
        }
    }
    let mut rows = Vec::with_capacity(emission.selected_model_enum_shape_rows().len());
    for row in emission.selected_model_enum_shape_rows() {
        let (structural_node, node_key, selected_document, original_identity, shape, cases) =
            fsl_package_base::internal::model_enum_shape_fields(row);
        rows.push(filament_contract_model::SelectedModelEnumShapeRow {
            structural_node: structural_node.clone(),
            node_key: node_key.clone(),
            selected_document: selected_document.into(),
            original_identity: original_identity.into(),
            shape: shape.clone(),
            cases: cases
                .iter()
                .map(|case| {
                    let (case_name, structural_node, member_key, member_identity, variant) =
                        fsl_package_base::internal::model_enum_shape_case_fields(case);
                    filament_contract_model::SelectedModelEnumShapeCaseRow {
                        case: case_name.into(),
                        structural_node: structural_node.clone(),
                        member_key: member_key.clone(),
                        member_original_identity: member_identity.into(),
                        variant: variant.clone(),
                    }
                })
                .collect(),
        });
    }
    Ok(rows)
}

pub fn selected_source_collection_row_to_ir(
    row: &SelectedSourceCollectionRow,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<filament_contract_model::SelectedSourceCollectionRow, NativeRowError> {
    // Convert this already-selected collection row to IR's native row type.
    // Other retained collections in the emission are neither inspected nor
    // materialized. A map retains its original key before its value node.
    // `locus` identifies this row in the caller's retained selection.
    //
    // # Errors
    //
    // A compact [`NativeRowError`] on an unpaid charge.
    charge::start(budget, locus.form)?;
    charge::work(budget, locus, 1)?;
    let (structural_node, base_node, key_node, element_node, value_type) =
        fsl_package_base::internal::source_collection_fields(row);
    charge::node(budget, locus, structural_node)?;
    charge::node(budget, locus, base_node)?;
    if let Some(key) = key_node {
        charge::node(budget, locus, key)?;
    }
    charge::node(budget, locus, element_node)?;
    charge::value_type(budget, locus, value_type)?;
    Ok(filament_contract_model::SelectedSourceCollectionRow {
        structural_node: structural_node.clone(),
        base_node: base_node.clone(),
        key_node: key_node.cloned(),
        element_node: element_node.clone(),
        value_type: value_type.clone(),
    })
}
