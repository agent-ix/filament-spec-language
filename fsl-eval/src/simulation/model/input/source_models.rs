// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original source-model availability beside the shared admitted input.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_contract_model::{
    CheckedNodeId, NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause, NodeKey};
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

#[implements("FR-940-AC-77")]
fn cancelled(cancel: &Cancel) -> Result<(), PendingPackageForm> {
    cancel.poll();
    if let Some(cause) = cancel.cause() {
        return Err(PendingPackageForm::Model(
            fsl_semantics::model::observation::AdmissionFailure::Incomplete(Box::new(
                fsl_semantics::model::observation::AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "cancelled",
                        match cause {
                            CancelCause::Requested => "requested",
                            CancelCause::Deadline => "deadline",
                        },
                    ),
                    fields: BTreeMap::new(),
                    path: Vec::new(),
                    kernel: None,
                },
            )),
        ));
    }
    Ok(())
}

#[implements("FR-940-AC-77")]
fn charge(
    budget: &mut Option<&mut NativeJoinBudget>,
    row: usize,
    kind: NativeJoinChargeKind,
    amount: u128,
) -> Result<(), PendingPackageForm> {
    let Some(budget) = budget.as_deref_mut() else {
        return Ok(());
    };
    budget
        .accounted_charge(
            kind,
            amount,
            NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(row),
                form: "source-model-dependencies",
            },
        )
        .map_err(|denied| {
            PendingPackageForm::World(fsl_package_read::BareSelectionFailure::NativeJoin(
                fsl_package_base::NativeJoinFailure::Rows(
                    fsl_package_base::NativeRowError::exhausted(denied, budget),
                )
                .with_budget(budget),
            ))
        })
}

impl UnavailableSourceModels {
    #[implements("FR-940-AC-77")]
    pub(super) fn read(
        package: &BarePackage<'_>,
        source_objects: bool,
        retain_unavailable: bool,
        mut budget: Option<&mut NativeJoinBudget>,
        cancel: &Cancel,
    ) -> Result<(SourceModel, Self), PendingPackageForm> {
        let mut available = SourceModel::default();
        let mut unavailable = Self::default();
        if !source_objects {
            return Ok((available, unavailable));
        }
        cancelled(cancel)?;
        let mut units = Vec::new();
        for group in package
            .source_model_inputs()
            .map_err(PendingPackageForm::SourceModel)?
        {
            cancelled(cancel)?;
            units.push((group.identity.clone(), group.declarations.clone()));
            let input = group.input.and_then(|model| {
                let unread = retain_unavailable.then(|| model.unread.first()).flatten();
                if let Some(unread) = unread {
                    return Err(SourceModelFault::UnreadParameter {
                        operation: format!("{}::{}", unread.object, unread.operation),
                        parameter: unread.parameter.clone(),
                        node: unread.node.clone(),
                    });
                }
                Ok(model)
            });
            match input {
                Ok(model) => {
                    available.packages.extend(model.packages);
                    available.unread.extend(model.unread);
                }
                Err(fault) if !retain_unavailable => {
                    return Err(PendingPackageForm::SourceModel(fault))
                }
                Err(fault) => unavailable.models.push(UnavailableModel {
                    identity: group.identity,
                    declarations: group.declarations,
                    fault,
                }),
            }
        }
        if unavailable.models.is_empty() {
            return Ok((available, unavailable));
        }
        unavailable.read_dependencies(package, &units, &mut budget, cancel)?;
        let mut unavailable_identities = BTreeSet::new();
        for (row, (identity, declarations)) in units.iter().enumerate() {
            charge(
                &mut budget,
                row,
                NativeJoinChargeKind::Work,
                declarations.len() as u128,
            )?;
            if declarations
                .iter()
                .any(|node| unavailable.dependents.contains_key(node))
            {
                charge(&mut budget, row, NativeJoinChargeKind::Storage, 1)?;
                unavailable_identities.insert(identity.as_str());
            }
        }
        available.packages.retain(|package| {
            !unavailable_identities.contains(package.model_selection.identity.as_str())
        });
        Ok((available, unavailable))
    }

    #[implements("FR-940-AC-77")]
    fn read_dependencies(
        &mut self,
        package: &BarePackage<'_>,
        units: &[(String, Vec<CheckedNodeId>)],
        budget: &mut Option<&mut NativeJoinBudget>,
        cancel: &Cancel,
    ) -> Result<(), PendingPackageForm> {
        if self.models.is_empty() {
            return Ok(());
        }
        let mut reverse: BTreeMap<CheckedNodeId, Vec<CheckedNodeId>> = BTreeMap::new();
        for (row, node) in package.package().resolved_graph().nodes.iter().enumerate() {
            cancelled(cancel)?;
            let references = node
                .body
                .reference_targets()
                .into_iter()
                .chain(std::iter::once(&node.semantic_type))
                .collect::<BTreeSet<_>>();
            charge(
                budget,
                row,
                NativeJoinChargeKind::Work,
                references.len() as u128 + 1,
            )?;
            charge(
                budget,
                row,
                NativeJoinChargeKind::Storage,
                references.len() as u128,
            )?;
            for target in references {
                reverse
                    .entry(target.clone())
                    .or_default()
                    .push(node.node_id.clone());
            }
        }
        // A source unit is one model: a dependency of one of its object
        // declarations makes that same whole model unavailable.
        for (row, (_, declarations)) in units.iter().enumerate() {
            let Some(first) = declarations.first() else {
                continue;
            };
            for declaration in declarations.iter().skip(1) {
                cancelled(cancel)?;
                charge(budget, row, NativeJoinChargeKind::Work, 2)?;
                charge(budget, row, NativeJoinChargeKind::Storage, 2)?;
                reverse
                    .entry(first.clone())
                    .or_default()
                    .push(declaration.clone());
                reverse
                    .entry(declaration.clone())
                    .or_default()
                    .push(first.clone());
            }
        }
        let mut pending = VecDeque::new();
        for (index, model) in self.models.iter().enumerate() {
            for declaration in &model.declarations {
                if !self.dependents.contains_key(declaration) {
                    charge(budget, index, NativeJoinChargeKind::Storage, 1)?;
                    self.dependents.insert(declaration.clone(), index);
                    pending.push_back((declaration.clone(), index));
                }
            }
        }
        while let Some((node, index)) = pending.pop_front() {
            cancelled(cancel)?;
            for dependent in reverse.get(&node).into_iter().flatten() {
                charge(budget, index, NativeJoinChargeKind::Work, 1)?;
                if !self.dependents.contains_key(dependent) {
                    charge(budget, index, NativeJoinChargeKind::Storage, 1)?;
                    self.dependents.insert(dependent.clone(), index);
                    pending.push_back((dependent.clone(), index));
                }
            }
        }
        for (row, claim) in package.package().schedulability_claims().enumerate() {
            for declaring in claim
                .release_bindings()
                .map(|binding| binding.operation_declaring_identity().clone())
                .chain(
                    claim
                        .mode_switch_bindings()
                        .map(|binding| binding.operation_declaring_identity().clone()),
                )
            {
                cancelled(cancel)?;
                charge(budget, row, NativeJoinChargeKind::Work, 1)?;
                if let Some(index) = self.dependents.get(&declaring) {
                    let key = (claim.declaration().clone(), claim.occurrence().ordinal);
                    if !self.task_dependents.contains_key(&key) {
                        charge(budget, row, NativeJoinChargeKind::Storage, 1)?;
                        self.task_dependents.insert(key, *index);
                    }
                }
            }
        }
        let key = |node: &CheckedNodeId| {
            package.node_key(node).ok_or_else(|| {
                PendingPackageForm::ProbabilisticNodes(
                    fsl_package_read::probabilistic_read::ProbabilisticReadFault(
                        "source-model-dependency-has-a-structural-key",
                    ),
                )
            })
        };
        for (row, (node, index)) in self.dependents.iter().enumerate() {
            cancelled(cancel)?;
            charge(budget, row, NativeJoinChargeKind::Storage, 1)?;
            self.keys.insert(key(node)?, *index);
        }
        for (row, ((node, ordinal), index)) in self.task_dependents.iter().enumerate() {
            cancelled(cancel)?;
            charge(budget, row, NativeJoinChargeKind::Storage, 1)?;
            self.task_keys.insert((key(node)?, *ordinal), *index);
        }
        Ok(())
    }

    #[implements("FR-940-AC-77")]
    fn contains(&self, key: &NodeKey) -> bool {
        self.keys.contains_key(key)
    }

    #[implements("FR-940-AC-77")]
    pub(super) fn retain_available(&self, nodes: &mut PackageProbabilistic) {
        nodes
            .random_parameters
            .retain(|row| !self.contains(&row.declaring));
        nodes.workloads.retain(|row| {
            !self.contains(&row.model)
                && row
                    .weights
                    .iter()
                    .all(|weight| !self.contains(&weight.declaring))
        });
        nodes.delays.retain(|row| !self.contains(&row.declaring));
        nodes.rewards.retain(|row| !self.contains(&row.declaring));
    }

    #[implements("FR-940-AC-76", "FR-940-AC-77")]
    pub(super) fn task_refusal(
        &self,
        declaration: &CheckedNodeId,
        ordinal: u64,
    ) -> Option<(&str, &SourceModelFault)> {
        let index = self
            .task_dependents
            .get(&(declaration.clone(), ordinal))
            .or_else(|| self.dependents.get(declaration))?;
        let model = self.models.get(*index)?;
        Some((&model.identity, &model.fault))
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
