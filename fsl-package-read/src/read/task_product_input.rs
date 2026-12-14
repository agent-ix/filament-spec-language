// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted schedulability premises for the existing task-product evaluator.

use filament_checked::model::operation::OperationTable;
use filament_checked::model::task::CheckedTaskSets;
use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource,
};
use fsl_semantics::model::state::StateModel;
use fsl_semantics::source::{
    package_probabilistic_operation, package_schedule_claim, package_task_mode_switch,
    package_task_release, package_task_set, package_task_sets, PackageProbabilisticRefusal,
    PackageTaskRefusal,
};
use ix_trace_rs::implements;

use crate::BarePackage;

/// A task premise that cannot be joined to the selected admitted model.
#[derive(Debug, thiserror::Error)]
pub enum TaskInputRefusal {
    /// A carried task time or priority does not fit the native representation.
    #[error(transparent)]
    Task(#[from] PackageTaskRefusal),
    /// The selected model does not declare the supplied operation.
    #[error(transparent)]
    Operation(#[from] PackageProbabilisticRefusal),
    /// An authenticated row cannot be joined to its retained identity.
    #[error("the admitted task input is missing {0}")]
    Missing(&'static str),
    /// An operation belongs to another selected model identity.
    #[error("the task binding and operation select different models")]
    ModelIdentity,
    /// The caller's original cumulative native allowance was exhausted.
    #[error("the task input exhausted its original native allowance: {0:?}")]
    Native(fsl_package_base::NativeJoinFailure),
    /// The caller's cancellation stopped input preparation.
    #[error("task input preparation was cancelled: {0:?}")]
    Cancelled(filament_exact::CancelCause),
}

#[implements("FR-940-AC-76")]
fn charge(
    budget: &mut Option<&mut NativeJoinBudget>,
    row: usize,
    kind: NativeJoinChargeKind,
    amount: u128,
) -> Result<(), TaskInputRefusal> {
    let Some(budget) = budget.as_deref_mut() else {
        return Ok(());
    };
    budget
        .accounted_charge(
            kind,
            amount,
            NativeJoinLocus {
                source: NativeJoinLocusSource::AdapterRow(row),
                form: "task-product-input",
            },
        )
        .map_err(|denied| {
            TaskInputRefusal::Native(
                fsl_package_base::NativeJoinFailure::Rows(
                    fsl_package_base::NativeRowError::exhausted(denied, budget),
                )
                .with_budget(budget),
            )
        })
}

impl BarePackage<'_> {
    /// Join admitted task and operation identities without compiling source.
    ///
    /// # Errors
    /// Retains the task, operation, missing identity, cancellation or original
    /// native-budget refusal that prevents constructing the selected input.
    #[implements("FR-940-AC-76")]
    pub fn task_product_input(
        &self,
        model: &StateModel,
        operations: &OperationTable,
        budget: Option<&mut NativeJoinBudget>,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<CheckedTaskSets>, TaskInputRefusal> {
        self.task_product_input_selected(model, operations, None, budget, cancel)
    }

    /// Join the explicitly available admitted claim occurrences.
    ///
    /// # Errors
    /// Preserves the same typed joins, original allowance and cancellation as
    /// [`Self::task_product_input`]. Unselected claims are not reconstructed.
    #[implements("FR-940-AC-76", "FR-940-AC-77")]
    pub fn task_product_input_for_claims(
        &self,
        model: &StateModel,
        operations: &OperationTable,
        claims: &std::collections::BTreeSet<(filament_contract_model::CheckedNodeId, u64)>,
        budget: Option<&mut NativeJoinBudget>,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<CheckedTaskSets>, TaskInputRefusal> {
        self.task_product_input_selected(model, operations, Some(claims), budget, cancel)
    }

    #[implements("FR-940-AC-76", "FR-940-AC-77")]
    fn task_product_input_selected(
        &self,
        model: &StateModel,
        operations: &OperationTable,
        selected: Option<
            &std::collections::BTreeSet<(filament_contract_model::CheckedNodeId, u64)>,
        >,
        mut budget: Option<&mut NativeJoinBudget>,
        cancel: &filament_exact::Cancel,
    ) -> Result<Vec<CheckedTaskSets>, TaskInputRefusal> {
        let mut inputs = Vec::new();
        let names = self.package().claim_names().unwrap_or_default();
        for (row, claim) in self.package().schedulability_claims().enumerate() {
            if selected.is_some_and(|selected| {
                !selected.contains(&(claim.declaration().clone(), claim.occurrence().ordinal))
            }) {
                continue;
            }
            let mut sets = Vec::new();
            let mut claims = Vec::new();
            let mut releases = Vec::new();
            let mut switches = Vec::new();
            if let Some(cause) = cancel.cause() {
                return Err(TaskInputRefusal::Cancelled(cause));
            }
            charge(&mut budget, row, NativeJoinChargeKind::Work, 1)?;
            let name = names
                .iter()
                .find(|name| {
                    name.declaration == *claim.declaration()
                        && name.occurrence == *claim.occurrence()
                })
                .ok_or(TaskInputRefusal::Missing("claim-name"))?;
            let node = self
                .node_key(claim.declaration())
                .ok_or(TaskInputRefusal::Missing("claim-identity"))?;
            {
                charge(
                    &mut budget,
                    row,
                    NativeJoinChargeKind::Work,
                    claim.tasks().len() as u128,
                )?;
                charge(
                    &mut budget,
                    row,
                    NativeJoinChargeKind::Storage,
                    (claim.tasks().len() + 1) as u128,
                )?;
                let first = claim
                    .tasks()
                    .next()
                    .ok_or(TaskInputRefusal::Missing("task"))?;
                let time = first.deadline();
                let unit_node = self
                    .package()
                    .resolved_graph()
                    .nodes
                    .iter()
                    .find(|node| node.node_id == *time.type_id)
                    .ok_or(TaskInputRefusal::Missing("task-time-unit"))?;
                let unit = unit_node
                    .declaration
                    .as_ref()
                    .map(|declaration| declaration.qualified_name.join("::"));
                let dimension = self
                    .node_key(&unit_node.semantic_type)
                    .ok_or(TaskInputRefusal::Missing("task-time-dimension"))?;
                sets.push(package_task_set(
                    claim,
                    unit,
                    self.node_key(time.type_id),
                    Some(dimension),
                )?);
            }
            charge(&mut budget, row, NativeJoinChargeKind::Storage, 1)?;
            claims.push(package_schedule_claim(name.name.to_string(), claim, node)?);
            for binding in claim.release_bindings() {
                charge(&mut budget, row, NativeJoinChargeKind::Work, 1)?;
                let declaring = self
                    .node_key(binding.operation_declaring_identity())
                    .ok_or(TaskInputRefusal::Missing("release-operation-identity"))?;
                let operation = package_probabilistic_operation(
                    model,
                    operations,
                    &declaring,
                    binding.operation_member(),
                )?;
                if operation.key().package != binding.selected_model_identity() {
                    return Err(TaskInputRefusal::ModelIdentity);
                }
                let release = package_task_release(claim, binding, operation);
                if !releases.contains(&release) {
                    charge(&mut budget, row, NativeJoinChargeKind::Storage, 1)?;
                    releases.push(release);
                }
            }
            for binding in claim.mode_switch_bindings() {
                charge(&mut budget, row, NativeJoinChargeKind::Work, 1)?;
                let declaring = self
                    .node_key(binding.operation_declaring_identity())
                    .ok_or(TaskInputRefusal::Missing("mode-operation-identity"))?;
                let operation = package_probabilistic_operation(
                    model,
                    operations,
                    &declaring,
                    binding.operation_member(),
                )?;
                if operation.key().package != binding.selected_model_identity() {
                    return Err(TaskInputRefusal::ModelIdentity);
                }
                let switch = package_task_mode_switch(claim, operation);
                if !switches.contains(&switch) {
                    charge(&mut budget, row, NativeJoinChargeKind::Storage, 1)?;
                    switches.push(switch);
                }
            }
            inputs.push(package_task_sets(sets, claims, releases, switches));
        }
        Ok(inputs)
    }
}
