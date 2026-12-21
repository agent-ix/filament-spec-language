// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source-model availability beside the shared admitted input.

use std::collections::BTreeMap;

use crate::source_model_read::{SourceModel, SourceModelFault};
use crate::BarePackage;
use filament_contract_model::{
    CheckedNodeId, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::NodeKey;
use filament_exact::{Bounds, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::source::PackageProbabilistic;
use ix_trace_rs::implements;

use crate::source_model_read::SourceModelInputReadError;

struct UnavailableModel {
    identity: String,
    declarations: Vec<CheckedNodeId>,
    fault: SourceModelFault,
}

/// Original source faults and their funded dependents, bound to one admitted package.
pub struct UnavailableSourceModels<'p> {
    package: &'p BarePackage<'p>,
    timed_nodes: Vec<crate::TimedModelNodes>,
    models: Vec<UnavailableModel>,
    dependents: BTreeMap<CheckedNodeId, usize>,
    task_dependents: BTreeMap<(CheckedNodeId, u64), usize>,
    keys: Vec<(NodeKey, usize)>,
    task_keys: Vec<((NodeKey, u64), usize)>,
}

mod dependencies;
mod key_index;
mod timed;

use crate::input_preparation::{InputPreparation, InputPreparationFailure};
use crate::native_row::NativeChargeKind;
use fsl_package_base::internal::native_row;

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
    kind: NativeChargeKind,
    amount: u128,
) -> Result<(), SourceModelInputReadError> {
    let _ = row;
    match kind {
        NativeChargeKind::Work => preparation.work(amount),
        NativeChargeKind::Storage => preparation.storage(amount, 0),
    }
    .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn room<T>(
    preparation: &mut InputPreparation<'_>,
    row: usize,
    values: &mut Vec<T>,
) -> Result<(), SourceModelInputReadError> {
    charge(preparation, row, NativeChargeKind::Work, 1)?;
    charge(preparation, row, NativeChargeKind::Storage, 1)?;
    if values.len() == values.capacity() {
        let additional = values.len().max(1);
        let requested = values
            .len()
            .checked_add(additional)
            .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
            .ok_or_else(|| {
                SourceModelInputReadError::Preparation(InputPreparationFailure::Codec(
                    fsl_package_base::wire_id::WireGraphPreparationError::SizeOverflow,
                ))
            })?;
        charge(
            preparation,
            row,
            NativeChargeKind::Work,
            values.len() as u128,
        )?;
        preparation
            .storage(0, requested as u128)
            .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
        values.try_reserve_exact(additional).map_err(|error| {
            SourceModelInputReadError::Preparation(InputPreparationFailure::Codec(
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
) -> Result<String, SourceModelInputReadError> {
    native_row::text(preparation, locus(row), value)
        .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
    let mut output = String::new();
    preparation
        .storage(0, value.len() as u128)
        .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
    output.try_reserve_exact(value.len()).map_err(|error| {
        SourceModelInputReadError::Preparation(InputPreparationFailure::Codec(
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
) -> Result<CheckedNodeId, SourceModelInputReadError> {
    native_row::node(preparation, locus(row), value)
        .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
    charge(preparation, row, NativeChargeKind::Work, 0)?;
    let output = value.clone();
    charge(preparation, row, NativeChargeKind::Work, 0)?;
    Ok(output)
}

#[implements("FR-940-AC-67", "FR-940-AC-77")]
fn retain_rows<T>(
    rows: &mut Vec<T>,
    preparation: &mut InputPreparation<'_>,
    mut keep: impl FnMut(&T, &mut InputPreparation<'_>) -> Result<bool, SourceModelInputReadError>,
) -> Result<(), SourceModelInputReadError> {
    charge(preparation, 0, NativeChargeKind::Work, 1)?;
    let mut retained = Vec::new();
    for row in std::mem::take(rows) {
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        if keep(&row, preparation)? {
            room(preparation, 0, &mut retained)?;
            retained.push(row);
        }
    }
    *rows = retained;
    Ok(())
}

impl<'p> UnavailableSourceModels<'p> {
    /// Read source models with direct bounds and storage ownership, retaining
    /// unavailable dependents when the caller asks for item settlement data.
    pub fn read_bounded(
        package: &'p BarePackage<'p>,
        source_objects: bool,
        retain_unavailable: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<(SourceModel, Self), SourceModelInputReadError> {
        let mut available = SourceModel::default();
        let mut unavailable = Self {
            package,
            timed_nodes: Vec::new(),
            models: Vec::new(),
            dependents: BTreeMap::new(),
            task_dependents: BTreeMap::new(),
            keys: Vec::new(),
            task_keys: Vec::new(),
        };
        if !source_objects {
            return Ok((available, unavailable));
        }
        let groups = package.source_model_inputs(bounds, storage)?;
        let mut preparation = InputPreparation::new(bounds, storage, locus(0));
        let mut units = Vec::new();
        for (row, group) in groups.into_iter().enumerate() {
            charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
            let mut declarations = Vec::new();
            for declaration in &group.declarations {
                charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
                room(&mut preparation, row, &mut declarations)?;
                declarations.push(copy_id(&mut preparation, row, declaration)?);
            }
            room(&mut preparation, row, &mut units)?;
            units.push((copy_text(&mut preparation, row, &group.identity)?, declarations));
            let input = match group.input {
                Ok(model) if retain_unavailable && !model.unread.is_empty() => {
                    let unread = &model.unread[0];
                    native_row::text_length(
                        &mut preparation,
                        locus(row),
                        unread.object.len().saturating_add(2).saturating_add(unread.operation.len()),
                    )
                    .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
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
                    for source in model.packages {
                        room(&mut preparation, row, &mut available.packages)?;
                        available.packages.push(source);
                    }
                    for unread in model.unread {
                        room(&mut preparation, row, &mut available.unread)?;
                        available.unread.push(unread);
                    }
                }
                Err(fault) if !retain_unavailable => {
                    return Err(SourceModelInputReadError::Source(fault))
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
                charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
                for candidate in unavailable.dependents.keys() {
                    if fsl_package_base::wire_id::compare_node_ids_native(
                        candidate,
                        declaration,
                        &mut preparation,
                    )
                    .map_err(|error| SourceModelInputReadError::Preparation(error.into()))?
                    .is_eq()
                    {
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
        for (row, source) in available.packages.into_iter().enumerate() {
            charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
            let mut denied = false;
            for identity in &unavailable_identities {
                charge(&mut preparation, row, NativeChargeKind::Work, source.model_selection.identity.len().saturating_add(identity.len()).saturating_add(1) as u128)?;
                if source.model_selection.identity == *identity {
                    denied = true;
                    break;
                }
            }
            if !denied {
                room(&mut preparation, row, &mut retained)?;
                retained.push(source);
            }
        }
        available.packages = retained;
        Ok((available, unavailable))
    }

    /// Read source availability from this package's authenticated source rows.
    #[implements("FR-940-AC-77")]
    pub fn read(
        package: &'p BarePackage<'p>,
        source_objects: bool,
        retain_unavailable: bool,
        budget: &mut NativeJoinBudget,
        keys: Option<&fsl_package_base::wire_id::WireGraph>,
    ) -> Result<(SourceModel, Self), SourceModelInputReadError> {
        let mut available = SourceModel::default();
        let mut unavailable = Self {
            package,
            timed_nodes: Vec::new(),
            models: Vec::new(),
            dependents: BTreeMap::new(),
            task_dependents: BTreeMap::new(),
            keys: Vec::new(),
            task_keys: Vec::new(),
        };
        if !source_objects {
            return Ok((available, unavailable));
        }
        let groups = package.source_model_inputs_with_native_budget(budget, keys)?;
        let mut preparation = InputPreparation::of(budget, locus(0));
        let mut units = Vec::new();
        for (row, group) in groups.into_iter().enumerate() {
            charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
            let mut declarations = Vec::new();
            for declaration in &group.declarations {
                charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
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
                    .map_err(|stop| SourceModelInputReadError::Preparation(stop.into()))?;
                    charge(&mut preparation, row, NativeChargeKind::Work, 0)?;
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
                    return Err(SourceModelInputReadError::Source(fault))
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
                charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
                for candidate in unavailable.dependents.keys() {
                    let equal = fsl_package_base::wire_id::compare_node_ids_native(
                        candidate,
                        declaration,
                        &mut preparation,
                    )
                    .map_err(|error| SourceModelInputReadError::Preparation(error.into()))?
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
            charge(&mut preparation, row, NativeChargeKind::Work, 1)?;
            let mut denied = false;
            for identity in &unavailable_identities {
                charge(
                    &mut preparation,
                    row,
                    NativeChargeKind::Work,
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
    ) -> Result<(), SourceModelInputReadError> {
        dependencies::read(self, package, units, preparation, keys)
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn contains_funded(
        &self,
        key: &NodeKey,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, SourceModelInputReadError> {
        self.unavailable_model(key, preparation)
            .map(|model| model.is_some())
    }

    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    fn unavailable_model(
        &self,
        key: &NodeKey,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<&UnavailableModel>, SourceModelInputReadError> {
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        let Ok(at) = key_index::key(&self.keys, key, preparation)? else {
            return Ok(None);
        };
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        Ok(self.models.get(self.keys[at].1))
    }

    /// Retain probabilistic rows whose original source dependencies remain available.
    #[implements("FR-940-AC-67", "FR-940-AC-77")]
    pub fn retain_available(
        &self,
        nodes: &mut PackageProbabilistic,
        budget: &NativeJoinBudget,
    ) -> Result<(), SourceModelInputReadError> {
        let mut preparation = InputPreparation::of(budget, locus(0));
        charge(&mut preparation, 0, NativeChargeKind::Work, 1)?;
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
                    charge(preparation, 0, NativeChargeKind::Work, 1)?;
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

    /// Bounded counterpart of [`Self::retain_available`].
    pub fn retain_available_bounded(
        &self,
        nodes: &mut PackageProbabilistic,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), SourceModelInputReadError> {
        let mut preparation = InputPreparation::new(bounds, storage, locus(0));
        charge(&mut preparation, 0, NativeChargeKind::Work, 1)?;
        if self.models.is_empty() {
            return Ok(());
        }
        retain_rows(
            &mut nodes.random_parameters,
            &mut preparation,
            |row, preparation| self.contains_funded(&row.declaring, preparation).map(|denied| !denied),
        )?;
        retain_rows(
            &mut nodes.workloads,
            &mut preparation,
            |row, preparation| {
                if self.contains_funded(&row.model, preparation)? {
                    return Ok(false);
                }
                for weight in &row.weights {
                    charge(preparation, 0, NativeChargeKind::Work, 1)?;
                    if self.contains_funded(&weight.declaring, preparation)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            },
        )?;
        retain_rows(&mut nodes.delays, &mut preparation, |row, preparation| {
            self.contains_funded(&row.declaring, preparation).map(|denied| !denied)
        })?;
        retain_rows(&mut nodes.rewards, &mut preparation, |row, preparation| {
            self.contains_funded(&row.declaring, preparation).map(|denied| !denied)
        })?;
        Ok(())
    }

    /// Borrow the one original source fault of this exact admitted task occurrence.
    #[implements("FR-940-AC-76", "FR-940-AC-77", "FR-940-AC-67")]
    pub fn task_refusal(
        &self,
        declaration: &CheckedNodeId,
        ordinal: u64,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<(&str, &SourceModelFault)>, SourceModelInputReadError> {
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        let mut selected = None;
        for ((candidate, occurrence), index) in &self.task_dependents {
            charge(preparation, 0, NativeChargeKind::Work, 1)?;
            if *occurrence != ordinal {
                continue;
            }
            if fsl_package_base::wire_id::compare_node_ids_native(
                candidate,
                declaration,
                preparation,
            )
            .map_err(|failure| SourceModelInputReadError::Preparation(failure.into()))?
            .is_eq()
            {
                selected = Some(*index);
                break;
            }
        }
        if selected.is_none() {
            for (candidate, index) in &self.dependents {
                charge(preparation, 0, NativeChargeKind::Work, 1)?;
                if fsl_package_base::wire_id::compare_node_ids_native(
                    candidate,
                    declaration,
                    preparation,
                )
                .map_err(|failure| SourceModelInputReadError::Preparation(failure.into()))?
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
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        Ok(self
            .models
            .get(index)
            .map(|model| (model.identity.as_str(), &model.fault)))
    }

    /// Borrow the existing original source fault for this canonical occurrence.
    #[implements("FR-940-AC-76", "FR-940-AC-77", "FR-940-AC-67")]
    pub fn occurrence_refusal(
        &self,
        occurrence: &OccurrenceKey,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<Option<(&str, &SourceModelFault)>, SourceModelInputReadError> {
        if self.models.is_empty() {
            return Ok(None);
        }
        let exact = key_index::task_key(
            &self.task_keys,
            occurrence.node(),
            occurrence.origin().ordinal(),
            preparation,
        )?;
        let index = match exact {
            Ok(at) => self.task_keys[at].1,
            Err(_) => match key_index::key(&self.keys, occurrence.node(), preparation)? {
                Ok(at) => self.keys[at].1,
                Err(_) => return Ok(None),
            },
        };
        charge(preparation, 0, NativeChargeKind::Work, 1)?;
        let Some(model) = self.models.get(index) else {
            return Ok(None);
        };
        charge(preparation, 0, NativeChargeKind::Storage, 2)?;
        Ok(Some((&model.identity, &model.fault)))
    }
}

#[cfg(test)]
mod key_index_tests;
