// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source-model availability beside the shared admitted input.

use std::collections::BTreeMap;

use filament_contract_model::{
    CheckedNodeId, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, NodeKey};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_read::source_model_read::{SourceModel, SourceModelFault};
use fsl_package_read::BarePackage;
use fsl_semantics::source::PackageProbabilistic;
use ix_trace_rs::implements;

use super::PendingPackageForm;

struct UnavailableModel {
    identity: String,
    declarations: Vec<CheckedNodeId>,
    fault: SourceModelFault,
}

#[derive(Default)]
pub(super) struct UnavailableSourceModels {
    models: Vec<UnavailableModel>,
    dependents: BTreeMap<CheckedNodeId, usize>,
    task_dependents: BTreeMap<(CheckedNodeId, u64), usize>,
    keys: BTreeMap<NodeKey, usize>,
    task_keys: BTreeMap<(NodeKey, u64), usize>,
}

mod dependencies;

use filament_contract_model::{
    CheckedTraversalBudget, CheckedTraversalCharge, CheckedTraversalFootprint,
};
use fsl_package_base::internal::native_row;
use fsl_package_read::input_preparation::{InputPreparation, InputPreparationFailure};

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn locus(row: usize) -> NativeJoinLocus {
    NativeJoinLocus {
        source: NativeJoinLocusSource::AdapterRow(row),
        form: "source-model-dependencies",
    }
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn charge(
    preparation: &mut InputPreparation<'_>,
    row: usize,
    kind: NativeJoinChargeKind,
    amount: u128,
) -> Result<(), PendingPackageForm> {
    let event = match kind {
        NativeJoinChargeKind::Work => CheckedTraversalCharge::Work {
            units: amount,
            locus: locus(row),
        },
        NativeJoinChargeKind::Storage => CheckedTraversalCharge::Storage {
            footprint: CheckedTraversalFootprint {
                logical_units: amount,
                owned_bytes: 0,
            },
            locus: locus(row),
        },
    };
    preparation
        .charge(event)
        .map_err(|stop| PendingPackageForm::Preparation(stop.into()))
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn room<T>(
    preparation: &mut InputPreparation<'_>,
    row: usize,
    values: &mut Vec<T>,
) -> Result<(), PendingPackageForm> {
    charge(preparation, row, NativeJoinChargeKind::Work, 1)?;
    charge(preparation, row, NativeJoinChargeKind::Storage, 1)?;
    if values.len() == values.capacity() {
        let additional = values.len().max(1);
        let requested = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
            .ok_or_else(|| {
                PendingPackageForm::Preparation(InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow,
                ))
            })?;
        charge(
            preparation,
            row,
            NativeJoinChargeKind::Work,
            values.len() as u128,
        )?;
        preparation
            .charge(CheckedTraversalCharge::AllocationReservation {
                bytes: requested,
                locus: locus(row),
            })
            .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
        values.try_reserve_exact(additional).map_err(|error| {
            PendingPackageForm::Preparation(InputPreparationFailure::Codec(
                fsl_package_base::wire_id::WireGraphPreparationError::Allocation(error),
            ))
        })?;
    }
    Ok(())
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn copy_text(
    preparation: &mut InputPreparation<'_>,
    row: usize,
    value: &str,
) -> Result<String, PendingPackageForm> {
    native_row::text(preparation, locus(row), value)
        .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
    let mut output = String::new();
    preparation
        .charge(CheckedTraversalCharge::AllocationReservation {
            bytes: value.len(),
            locus: locus(row),
        })
        .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
    output.try_reserve_exact(value.len()).map_err(|error| {
        PendingPackageForm::Preparation(InputPreparationFailure::Codec(
            fsl_package_base::wire_id::WireGraphPreparationError::Allocation(error),
        ))
    })?;
    output.push_str(value);
    Ok(output)
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn copy_id(
    preparation: &mut InputPreparation<'_>,
    row: usize,
    value: &CheckedNodeId,
) -> Result<CheckedNodeId, PendingPackageForm> {
    native_row::node(preparation, locus(row), value)
        .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
    charge(preparation, row, NativeJoinChargeKind::Work, 0)?;
    let output = value.clone();
    charge(preparation, row, NativeJoinChargeKind::Work, 0)?;
    Ok(output)
}

// Prepay the complete borrowed key stream before the existing native equality.
// This visits every nested segment under the original cancellation source.
#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn fund_key_comparison(
    preparation: &mut InputPreparation<'_>,
    key: &NodeKey,
) -> Result<(), PendingPackageForm> {
    fsl_package_base::wire_id::admit_node_key_comparisons_native(key, 1, preparation)
        .map_err(|original| PendingPackageForm::Preparation(original.into()))
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn retain_rows<T>(
    rows: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
    mut keep: impl FnMut(&T, &mut InputPreparation<'_>) -> Result<bool, PendingPackageForm>,
) -> Result<(), PendingPackageForm> {
    charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
    let mut retained = Vec::new();
    for row in std::mem::take(rows) {
        charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
        if keep(&row, preparation)? {
            room(preparation, 0, &mut retained)?;
            retained.push(row);
        }
    }
    *rows = retained;
    Ok(())
}

impl UnavailableSourceModels {
    #[implements("FR-940-AC-77")]
    pub(super) fn read(
        package: &BarePackage<'_>,
        source_objects: bool,
        retain_unavailable: bool,
        budget: Option<&mut NativeJoinBudget>,
        cancel: &Cancel,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<(SourceModel, Self), PendingPackageForm> {
        let mut available = SourceModel::default();
        let mut unavailable = Self::default();
        if !source_objects {
            return Ok((available, unavailable));
        }
        let mut budget = budget;
        let groups = package
            .source_model_inputs_with_native_budget(budget.as_deref_mut(), cancel, keys)
            .map_err(|failure| match failure {
                fsl_package_read::source_model_read::SourceModelInputReadError::Source(
                    original,
                ) => PendingPackageForm::SourceModel(original),
                fsl_package_read::source_model_read::SourceModelInputReadError::Preparation(
                    original,
                ) => PendingPackageForm::Preparation(original),
            })?;
        let mut preparation = InputPreparation::new(budget, cancel, locus(0));
        let mut units = Vec::new();
        for (row, group) in groups.into_iter().enumerate() {
            charge(&mut preparation, row, NativeJoinChargeKind::Work, 1)?;
            let mut declarations = Vec::new();
            for declaration in &group.declarations {
                charge(&mut preparation, row, NativeJoinChargeKind::Work, 1)?;
                room(&mut preparation, row, &mut declarations)?;
                declarations.push(copy_id(&mut preparation, row, declaration)?);
            }
            room(&mut preparation, row, &mut units)?;
            units.push((
                copy_text(&mut preparation, row, &group.identity)?,
                declarations,
            ));
            let input = match group.input {
                Ok(model) if retain_unavailable && !model.unread.is_empty() => {
                    let unread = &model.unread[0];
                    native_row::text_length(
                        &mut preparation,
                        locus(row),
                        unread
                            .object
                            .len()
                            .saturating_add(2)
                            .saturating_add(unread.operation.len()),
                    )
                    .map_err(|stop| PendingPackageForm::Preparation(stop.into()))?;
                    charge(&mut preparation, row, NativeJoinChargeKind::Work, 0)?;
                    Err(SourceModelFault::UnreadParameter {
                        operation: format!("{}::{}", unread.object, unread.operation),
                        parameter: copy_text(&mut preparation, row, &unread.parameter)?,
                        node: copy_id(&mut preparation, row, &unread.node)?,
                    })
                }
                other => other,
            };
            match input {
                Ok(model) => {
                    for package in model.packages {
                        room(&mut preparation, row, &mut available.packages)?;
                        available.packages.push(package);
                    }
                    for unread in model.unread {
                        room(&mut preparation, row, &mut available.unread)?;
                        available.unread.push(unread);
                    }
                }
                Err(fault) if !retain_unavailable => {
                    return Err(PendingPackageForm::SourceModel(fault))
                }
                Err(fault) => {
                    room(&mut preparation, row, &mut unavailable.models)?;
                    unavailable.models.push(UnavailableModel {
                        identity: group.identity,
                        declarations: group.declarations,
                        fault,
                    });
                }
            }
        }
        if unavailable.models.is_empty() {
            return Ok((available, unavailable));
        }
        unavailable.read_dependencies(package, &units, &mut preparation, keys)?;
        let mut unavailable_identities = Vec::new();
        for (row, (identity, declarations)) in units.iter().enumerate() {
            let mut depends = false;
            for declaration in declarations {
                charge(&mut preparation, row, NativeJoinChargeKind::Work, 1)?;
                for candidate in unavailable.dependents.keys() {
                    let equal = fsl_package_base::wire_id::compare_node_ids_native(
                        candidate,
                        declaration,
                        &mut preparation,
                    )
                    .map_err(|error| PendingPackageForm::Preparation(error.into()))?
                    .is_eq();
                    if equal {
                        depends = true;
                        break;
                    }
                }
                if depends {
                    break;
                }
            }
            if depends {
                room(&mut preparation, row, &mut unavailable_identities)?;
                unavailable_identities.push(identity.as_str());
            }
        }
        let mut retained = Vec::new();
        for (row, package) in available.packages.into_iter().enumerate() {
            charge(&mut preparation, row, NativeJoinChargeKind::Work, 1)?;
            let mut denied = false;
            for identity in &unavailable_identities {
                charge(
                    &mut preparation,
                    row,
                    NativeJoinChargeKind::Work,
                    package
                        .model_selection
                        .identity
                        .len()
                        .saturating_add(identity.len())
                        .saturating_add(1) as u128,
                )?;
                if package.model_selection.identity == *identity {
                    denied = true;
                    break;
                }
            }
            if !denied {
                room(&mut preparation, row, &mut retained)?;
                retained.push(package);
            }
        }
        available.packages = retained;
        Ok((available, unavailable))
    }

    #[implements("FR-940-AC-77")]
    fn read_dependencies(
        &mut self,
        package: &BarePackage<'_>,
        units: &[(String, Vec<CheckedNodeId>)],
        preparation: &mut InputPreparation<'_>,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<(), PendingPackageForm> {
        dependencies::read(self, package, units, preparation, keys)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn contains_funded(
        &self,
        key: &NodeKey,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, PendingPackageForm> {
        charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
        for original in self.keys.keys() {
            fund_key_comparison(preparation, original)?;
            fund_key_comparison(preparation, key)?;
            charge(preparation, 0, NativeJoinChargeKind::Work, 0)?;
            let equal = original == key;
            charge(preparation, 0, NativeJoinChargeKind::Work, 0)?;
            if equal {
                return Ok(true);
            }
        }
        Ok(false)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub(super) fn retain_available(
        &self,
        nodes: &mut PackageProbabilistic,
        budget: Option<&mut NativeJoinBudget>,
        cancel: &Cancel,
    ) -> Result<(), PendingPackageForm> {
        let mut preparation = InputPreparation::new(budget, cancel, locus(0));
        charge(&mut preparation, 0, NativeJoinChargeKind::Work, 1)?;
        if self.models.is_empty() {
            return Ok(());
        }
        retain_rows(
            &mut nodes.random_parameters,
            &mut preparation,
            |row, preparation| {
                self.contains_funded(&row.declaring, preparation)
                    .map(|denied| !denied)
            },
        )?;
        retain_rows(
            &mut nodes.workloads,
            &mut preparation,
            |row, preparation| {
                if self.contains_funded(&row.model, preparation)? {
                    return Ok(false);
                }
                for weight in &row.weights {
                    charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
                    if self.contains_funded(&weight.declaring, preparation)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            },
        )?;
        retain_rows(&mut nodes.delays, &mut preparation, |row, preparation| {
            self.contains_funded(&row.declaring, preparation)
                .map(|denied| !denied)
        })?;
        retain_rows(&mut nodes.rewards, &mut preparation, |row, preparation| {
            self.contains_funded(&row.declaring, preparation)
                .map(|denied| !denied)
        })?;
        Ok(())
    }

    #[implements("FR-940-AC-76", "FR-940-AC-77", "FR-940-AC-67")]
    pub(super) fn task_refusal(
        &self,
        declaration: &CheckedNodeId,
        ordinal: u64,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<(&str, &SourceModelFault)>, PendingPackageForm> {
        charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
        let mut selected = None;
        for ((candidate, occurrence), index) in &self.task_dependents {
            charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
            if *occurrence != ordinal {
                continue;
            }
            if fsl_package_base::wire_id::compare_node_ids_native(
                candidate,
                declaration,
                preparation,
            )
            .map_err(|failure| PendingPackageForm::Preparation(failure.into()))?
            .is_eq()
            {
                selected = Some(*index);
                break;
            }
        }
        if selected.is_none() {
            for (candidate, index) in &self.dependents {
                charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
                if fsl_package_base::wire_id::compare_node_ids_native(
                    candidate,
                    declaration,
                    preparation,
                )
                .map_err(|failure| PendingPackageForm::Preparation(failure.into()))?
                .is_eq()
                {
                    selected = Some(*index);
                    break;
                }
            }
        }
        let Some(index) = selected else {
            return Ok(None);
        };
        charge(preparation, 0, NativeJoinChargeKind::Work, 1)?;
        Ok(self
            .models
            .get(index)
            .map(|model| (model.identity.as_str(), &model.fault)))
    }

    #[implements("FR-940-AC-76", "FR-940-AC-77")]
    pub(super) fn occurrence_refusal(
        &self,
        occurrence: &OccurrenceKey,
    ) -> Option<(&str, &SourceModelFault)> {
        let index = self
            .task_keys
            .get(&(occurrence.node().clone(), occurrence.origin().ordinal()))
            .or_else(|| self.keys.get(occurrence.node()))?;
        let model = self.models.get(*index)?;
        Some((&model.identity, &model.fault))
    }
}

#[cfg(test)]
mod task_lookup_tests;
