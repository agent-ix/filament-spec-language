// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]

//! FR-531: accounted selected-monitor row materialization from one emission.

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource, SelectedSourceEnumRow};

use crate::native_row::{self as charge, NativeLedger};
use crate::NativeRowError;

use fsl_package_base::Emission;

pub fn selected_source_enum_rows(
    emission: &Emission,
    budget: &mut NativeLedger<'_>,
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
        charge::poll(budget, locus)?;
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
        // Poll inside the borrowed population scan. VariantId comparisons
        // use Exact's core without allocating temporary comparison tasks.
        let mut population = 0;
        for member in emission.selected_enum_member_rows() {
            charge::poll(budget, locus)?;
            if member.variant.owner() == &declaration.node_key {
                population += 1;
            }
        }
        if population != variants {
            return Err(NativeRowError::incomplete_enum(locus));
        }
        for variant in declaration.shape.variants() {
            let mut matching = None;
            for (member_index, member) in emission.selected_enum_member_rows().iter().enumerate() {
                charge::poll(budget, locus)?;
                if &member.variant == variant {
                    if matching.is_some() {
                        return Err(NativeRowError::incomplete_enum(locus));
                    }
                    matching = Some((member_index, member));
                }
            }
            let Some((member_index, member)) = matching else {
                return Err(NativeRowError::incomplete_enum(locus));
            };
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
            let mut matching = None;
            for member in emission.selected_enum_member_rows() {
                charge::poll(budget, locus)?;
                if &member.variant == variant {
                    matching = Some(member);
                    break;
                }
            }
            let member = matching
                .ok_or_else(|| NativeRowError::incomplete_enum(locus))?;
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
    budget: &mut NativeLedger<'_>,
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
