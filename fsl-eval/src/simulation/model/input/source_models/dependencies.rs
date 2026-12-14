// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fund every original reference occurrence before computing source availability.

use super::*;
use filament_contract_model::{CheckedNodeComparisonError, CheckedReferenceTraversalError};
use fsl_package_base::wire_id::{WireGraph, WireGraphPreparationError};
use std::collections::HashMap;

struct Traversal<'a, 'b>(&'a mut InputPreparation<'b>);
impl CheckedTraversalBudget for Traversal<'_, '_> {
    type Error = PendingPackageForm;
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn charge(&mut self, event: CheckedTraversalCharge) -> Result<(), Self::Error> {
        self.0
            .charge(event)
            .map_err(|stop| PendingPackageForm::Preparation(stop.into()))
    }
}

struct Positions<'a, 'package> {
    package: &'a BarePackage<'package>,
    // SDK-returned borrowed canonical-key addresses are only a technical row
    // index. They never determine equality, identity, custody or availability.
    rows: HashMap<*const CheckedNodeId, usize>,
}
impl Positions<'_, '_> {
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn find(
        &self,
        target: &CheckedNodeId,
        preparation: &mut InputPreparation<'_>,
        row: usize,
    ) -> Result<Option<usize>, PendingPackageForm> {
        let key = self
            .package
            .package()
            .structural_key_with_budget(target, preparation, locus(row))
            .map_err(|error| match error {
                CheckedNodeComparisonError::Budget(stop) => {
                    PendingPackageForm::Preparation(stop.into())
                }
                CheckedNodeComparisonError::Allocation { requested, source } => {
                    PendingPackageForm::Preparation(InputPreparationFailure::Graph(
                        fsl_package_base::wire_id::NativeWireGraphError::NativeAllocation {
                            requested,
                            source,
                        },
                    ))
                }
            })?;
        charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
        Ok(key.and_then(|key| self.rows.get(&(key as *const CheckedNodeId)).copied()))
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn edge(
    positions: &Positions<'_, '_>,
    reverse: &mut [Vec<usize>],
    source: usize,
    target: &CheckedNodeId,
    preparation: &mut InputPreparation<'_>,
) -> Result<(), PendingPackageForm> {
    // Do not deduplicate: each repeated reference is an original traversal and
    // retained edge, even when the later fixed-point visit has seen its target.
    charge(preparation, source, NativeJoinChargeKind::Work, 1)?;
    if let Some(target) = positions.find(target, preparation, source)? {
        room(preparation, source, &mut reverse[target])?;
        reverse[target].push(source);
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn indices<'a, 'package>(
    package: &'a BarePackage<'package>,
    preparation: &mut InputPreparation<'_>,
) -> Result<(Positions<'a, 'package>, Vec<Vec<usize>>), PendingPackageForm> {
    let mut rows = HashMap::new();
    let mut reverse = Vec::new();
    for row in 0..package.package().resolved_graph().nodes.len() {
        charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
        room(preparation, row, &mut reverse)?;
        reverse.push(Vec::new());
        let Some(key) = package.package().structural_key_at(row) else {
            continue;
        };
        charge(preparation, row, NativeJoinChargeKind::Storage, 1)?;
        preparation
            .charge(CheckedTraversalCharge::AllocationReservation {
                bytes: std::mem::size_of::<(*const CheckedNodeId, usize)>(),
                locus: locus(row),
            })
            .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
        rows.try_reserve(1).map_err(|error| {
            PendingPackageForm::Preparation(InputPreparationFailure::Codec(
                WireGraphPreparationError::Allocation(error),
            ))
        })?;
        rows.insert(key as *const CheckedNodeId, row);
    }
    Ok((Positions { package, rows }, reverse))
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn graph_edges(
    positions: &Positions<'_, '_>,
    reverse: &mut [Vec<usize>],
    preparation: &mut InputPreparation<'_>,
) -> Result<(), PendingPackageForm> {
    for (row, node) in positions
        .package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .enumerate()
    {
        let mut traversal = Traversal(preparation);
        node.body
            .visit_reference_targets_with_budget(&mut traversal, locus(row), |target, owner| {
                edge(positions, reverse, row, target, owner.0)
            })
            .map_err(|error| match error {
                CheckedReferenceTraversalError::Budget(original) => original,
                CheckedReferenceTraversalError::Allocation { requested } => {
                    PendingPackageForm::Preparation(InputPreparationFailure::Codec(
                        WireGraphPreparationError::References(
                            CheckedReferenceTraversalError::Allocation { requested },
                        ),
                    ))
                }
            })?;
        edge(positions, reverse, row, &node.semantic_type, preparation)?;
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn unit_edges(
    positions: &Positions<'_, '_>,
    reverse: &mut [Vec<usize>],
    units: &[(String, Vec<CheckedNodeId>)],
    preparation: &mut InputPreparation<'_>,
) -> Result<(), PendingPackageForm> {
    for (row, (_, declarations)) in units.iter().enumerate() {
        charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
        let Some(first) = declarations.first() else {
            continue;
        };
        let Some(first_row) = positions.find(first, preparation, row)? else {
            continue;
        };
        for declaration in declarations.iter().skip(1) {
            charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
            if let Some(other) = positions.find(declaration, preparation, row)? {
                room(preparation, row, &mut reverse[first_row])?;
                reverse[first_row].push(other);
                room(preparation, row, &mut reverse[other])?;
                reverse[other].push(first_row);
            }
        }
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn affected(
    models: &[UnavailableModel],
    positions: &Positions<'_, '_>,
    reverse: &[Vec<usize>],
    preparation: &mut InputPreparation<'_>,
) -> Result<Vec<Option<usize>>, PendingPackageForm> {
    let mut affected = Vec::new();
    let mut pending = Vec::new();
    for row in 0..reverse.len() {
        room(preparation, row, &mut affected)?;
        affected.push(None);
    }
    for (index, model) in models.iter().enumerate() {
        for declaration in &model.declarations {
            if let Some(row) = positions.find(declaration, preparation, index)? {
                if affected[row].is_none() {
                    room(preparation, row, &mut pending)?;
                    pending.push(row);
                    affected[row] = Some(index);
                }
            }
        }
    }
    let mut cursor = 0;
    while cursor < pending.len() {
        let row = pending[cursor];
        charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
        cursor += 1;
        for &dependent in &reverse[row] {
            charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
            if affected[dependent].is_none() {
                room(preparation, row, &mut pending)?;
                pending.push(dependent);
                affected[dependent] = affected[row];
            }
        }
    }
    Ok(affected)
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn task_edge(
    output: &mut UnavailableSourceModels,
    positions: &Positions<'_, '_>,
    affected: &[Option<usize>],
    preparation: &mut InputPreparation<'_>,
    row: usize,
    claim: &filament_contract_model::CheckedSchedulabilityClaimRef<'_>,
    declaring: &CheckedNodeId,
) -> Result<(), PendingPackageForm> {
    charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
    let Some(index) = positions
        .find(declaring, preparation, row)?
        .and_then(|position| affected[position])
    else {
        return Ok(());
    };
    let key = (
        copy_id(preparation, row, claim.declaration())?,
        claim.occurrence().ordinal,
    );
    // Prepay the complete borrowed comparison schedule of the retained
    // map before insertion; native identity comparison stays unchanged.
    for (other, _) in output.task_dependents.keys() {
        for _ in 0..2 {
            fsl_package_base::wire_id::compare_node_ids_native(
                other,
                claim.declaration(),
                preparation,
            )
            .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        }
    }
    charge(preparation, row, NativeJoinChargeKind::Storage, 1)?;
    output.task_dependents.entry(key).or_insert(index);

    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn task_edges(
    output: &mut UnavailableSourceModels,
    positions: &Positions<'_, '_>,
    affected: &[Option<usize>],
    preparation: &mut InputPreparation<'_>,
) -> Result<(), PendingPackageForm> {
    for (row, claim) in positions
        .package
        .package()
        .schedulability_claims()
        .enumerate()
    {
        for binding in claim.release_bindings() {
            task_edge(
                output,
                positions,
                affected,
                preparation,
                row,
                &claim,
                binding.operation_declaring_identity(),
            )?;
        }
        for binding in claim.mode_switch_bindings() {
            task_edge(
                output,
                positions,
                affected,
                preparation,
                row,
                &claim,
                binding.operation_declaring_identity(),
            )?;
        }
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn read(
    output: &mut UnavailableSourceModels,
    package: &BarePackage<'_>,
    units: &[(String, Vec<CheckedNodeId>)],
    preparation: &mut InputPreparation<'_>,
    supplied_keys: Option<&WireGraph>,
) -> Result<(), PendingPackageForm> {
    let (positions, mut reverse) = indices(package, preparation)?;
    graph_edges(&positions, &mut reverse, preparation)?;
    unit_edges(&positions, &mut reverse, units, preparation)?;
    let affected = affected(&output.models, &positions, &reverse, preparation)?;
    let graph = package.package().resolved_graph();
    let owned_keys;
    let keys = if let Some(keys) = supplied_keys {
        keys
    } else {
        owned_keys = WireGraph::try_with_operand_rows_native(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            preparation,
        )
        .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        &owned_keys
    };
    for (row, index) in affected.iter().enumerate() {
        charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
        let Some(index) = index else { continue };
        let node = &graph.nodes[row].node_id;
        let key = keys
            .try_key_native(node, preparation)
            .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        charge(preparation, row, NativeJoinChargeKind::Storage, 2)?;
        for original in output.dependents.keys() {
            for _ in 0..2 {
                fsl_package_base::wire_id::compare_node_ids_native(original, node, preparation)
                    .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
            }
        }
        fsl_package_base::wire_id::admit_node_key_comparisons_native(
            &key,
            output.keys.len(),
            preparation,
        )
        .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        output
            .dependents
            .insert(copy_id(preparation, row, node)?, *index);
        output.keys.insert(key, *index);
    }
    task_edges(output, &positions, &affected, preparation)?;
    for (row, ((node, ordinal), index)) in output.task_dependents.iter().enumerate() {
        let key = keys
            .try_key_native(node, preparation)
            .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        charge(preparation, row, NativeJoinChargeKind::Storage, 1)?;
        fsl_package_base::wire_id::admit_node_key_comparisons_native(
            &key,
            output.task_keys.len(),
            preparation,
        )
        .map_err(|error| PendingPackageForm::Preparation(error.into()))?;
        output.task_keys.insert((key, *ordinal), *index);
    }
    Ok(())
}

#[cfg(test)]
mod tests;
