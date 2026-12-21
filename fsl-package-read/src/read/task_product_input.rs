// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted schedulability premises for the existing task-product evaluator.

use filament_checked::model::operation::OperationTable;
use filament_checked::model::task::CheckedTaskSets;
use crate::native_row::NativeChargeKind;
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Bounds, StorageBudget};
use fsl_semantics::model::state::StateModel;
use fsl_semantics::source::{
    package_declared_task_operation, package_task_mode_switch, package_task_release,
    package_task_sets, PackageProbabilisticRefusal, PackageTaskRefusal,
};
use ix_trace_rs::implements;

use crate::input_preparation::{InputPreparation, InputPreparationStop};
use crate::BarePackage;
use filament_contract_model::{CheckedNodeId, CheckedSchedulabilityClaimRef};
use fsl_package_base::wire_id::{compare_node_ids_native, NativeWireGraphError, WireGraph};

mod decode;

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
    /// The unchanged original native preparation stop.
    #[error("task input preparation stopped: {0:?}")]
    Preparation(InputPreparationStop),
    /// The canonical admitted structural codec refused.
    #[error(transparent)]
    Graph(NativeWireGraphError<InputPreparationStop>),
    /// The original literal or scalar constructor refused preparation.
    #[error(transparent)]
    Codec(fsl_package_base::wire_id::WireGraphPreparationError),
}

impl TaskInputRefusal {
    /// Take an original stop while retaining non-stop task refusals.
    pub fn into_stop(self) -> Result<filament_exact::Stop, Self> {
        match self {
            Self::Native(failure) => match failure.into_stop() {
                Ok(stop) => Ok(stop),
                Err(failure) => Err(Self::Native(failure)),
            },
            Self::Cancelled(cause) => Ok(filament_exact::Stop::Cancelled { cause }),
            Self::Preparation(stop)
            | Self::Graph(NativeWireGraphError::Funding(stop))
            | Self::Codec(fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop))
            | Self::Graph(NativeWireGraphError::Preparation(
                fsl_package_base::wire_id::WireGraphPreparationError::Stopped(stop),
            )) => Ok(stop),
            other => Err(other),
        }
    }
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn graph_failure(error: NativeWireGraphError<InputPreparationStop>) -> TaskInputRefusal {
    match error {
        NativeWireGraphError::Funding(original) => TaskInputRefusal::Preparation(original),
        original => TaskInputRefusal::Graph(original),
    }
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn fund(
    context: &mut InputPreparation<'_>,
    kind: NativeChargeKind,
    amount: u128,
) -> Result<(), TaskInputRefusal> {
    match kind {
        NativeChargeKind::Work => context.work(amount)?,
        NativeChargeKind::Storage => context.storage(amount, 0)?,
    }
    Ok(())
}

impl From<InputPreparationStop> for TaskInputRefusal {
    fn from(stop: InputPreparationStop) -> Self {
        Self::Preparation(stop)
    }
}

/// Successful existing native task values and occurrence-local conversion faults.
pub type TaskProductInputs<'a> = (
    Vec<CheckedTaskSets>,
    Vec<((&'a CheckedNodeId, u64), TaskInputRefusal)>,
    Vec<(&'a CheckedNodeId, u64)>,
);

impl BarePackage<'_> {
    /// Read the supplied authenticated occurrences, keeping conversion faults local.
    ///
    /// # Errors
    /// Shared structural admission, the original native allowance and observing
    /// cancellation preserve their whole-request stop.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    #[cfg(feature = "test-support")]
    pub fn task_product_inputs_for_occurrences<'a>(
        &'a self,
        model: &StateModel,
        operations: &OperationTable,
        selected: &[(&CheckedNodeId, u64)],
        budget: &NativeJoinBudget,
    ) -> Result<TaskProductInputs<'a>, TaskInputRefusal> {
        let mut context = InputPreparation::of(
            budget,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "task-product-input",
            },
        );
        if selected.is_empty() {
            return Ok((Vec::new(), Vec::new(), Vec::new()));
        }
        let graph = self.package().resolved_graph();
        let keys = WireGraph::try_with_operand_rows_native(
            graph.nodes.iter().map(|node| &node.node_id),
            &graph.operand_rows,
            &mut context,
        )
        .map_err(graph_failure)?;
        self.task_product_inputs_with_context(model, operations, selected, &keys, &mut context)
    }

    /// Read selected task premises through the input owner's existing canonical keys.
    ///
    /// # Errors
    /// Preserves original global admission stops and occurrence-local conversion faults.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    pub fn task_product_inputs_with_keys<'a>(
        &'a self,
        model: &StateModel,
        operations: &OperationTable,
        selected: &[(&CheckedNodeId, u64)],
        keys: &WireGraph,
        budget: &NativeJoinBudget,
    ) -> Result<TaskProductInputs<'a>, TaskInputRefusal> {
        let mut context = InputPreparation::of(
            budget,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "task-product-input",
            },
        );
        self.task_product_inputs_with_context(model, operations, selected, keys, &mut context)
    }

    /// Read selected task premises with the caller's direct bounds and
    /// storage owner. Kernel stops remain `TaskInputRefusal` values.
    pub fn task_product_inputs_with_keys_bounded<'a>(
        &'a self,
        model: &StateModel,
        operations: &OperationTable,
        selected: &[(&CheckedNodeId, u64)],
        keys: &WireGraph,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<TaskProductInputs<'a>, TaskInputRefusal> {
        let mut context = InputPreparation::new(
            bounds,
            storage,
            NativeJoinLocus {
                source: NativeJoinLocusSource::Package,
                form: "task-product-input",
            },
        );
        self.task_product_inputs_with_context(model, operations, selected, keys, &mut context)
    }

    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    fn task_product_inputs_with_context<'a>(
        &'a self,
        model: &StateModel,
        operations: &OperationTable,
        selected: &[(&CheckedNodeId, u64)],
        keys: &WireGraph,
        context: &mut InputPreparation<'_>,
    ) -> Result<TaskProductInputs<'a>, TaskInputRefusal> {
        let mut inputs = Vec::new();
        let mut failures = Vec::new();
        let mut identities = Vec::new();
        if selected.is_empty() {
            return Ok((inputs, failures, identities));
        }
        for claim in self.package().schedulability_claims() {
            context.work(1)?;
            let mut wanted = false;
            for (node, ordinal) in selected {
                context.work(1)?;
                if *ordinal == claim.occurrence().ordinal
                    && compare_node_ids_native(node, claim.declaration(), context)
                        .map_err(graph_failure)?
                        .is_eq()
                {
                    wanted = true;
                    break;
                }
            }
            if !wanted {
                continue;
            }
            let node = keys
                .try_key_native(claim.declaration(), context)
                .map_err(graph_failure)?;
            let result = self.task_product_claim(model, operations, claim, node, keys, context);
            match result {
                Ok(input) => {
                    context.storage(1, 0)?;
                    inputs.push(input);
                    context.storage(1, 0)?;
                    identities.push((claim.declaration(), claim.occurrence().ordinal));
                }
                Err(
                    stop @ (TaskInputRefusal::Preparation(_)
                    | TaskInputRefusal::Native(_)
                    | TaskInputRefusal::Cancelled(_)
                    | TaskInputRefusal::Graph(_)
                    | TaskInputRefusal::Codec(_)),
                ) => return Err(stop),
                Err(local) => {
                    context.storage(1, 0)?;
                    failures.push(((claim.declaration(), claim.occurrence().ordinal), local));
                }
            }
        }
        Ok((inputs, failures, identities))
    }

    /// Join explicitly available admitted claims using the same native reader.
    ///
    /// # Errors
    /// Returns the original global stop or first requested conversion refusal.
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    #[cfg(feature = "test-support")]
    pub fn task_product_input_for_claims(
        &self,
        model: &StateModel,
        operations: &OperationTable,
        selected: &std::collections::BTreeSet<(CheckedNodeId, u64)>,
        budget: &NativeJoinBudget,
    ) -> Result<Vec<CheckedTaskSets>, TaskInputRefusal> {
        let mut selection = Vec::new();
        {
            let mut context = InputPreparation::of(
                budget,
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "task-product-selection",
                },
            );
            for (node, ordinal) in selected {
                context.work(1)?;
                context.storage(1, 0)?;
                selection.push((node, *ordinal));
            }
        }
        let (inputs, failures, _) = self
            .task_product_inputs_for_occurrences(model, operations, &selection, budget)?;
        match failures.into_iter().next() {
            Some((_, failure)) => Err(failure),
            None => Ok(inputs),
        }
    }

    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    fn task_product_claim(
        &self,
        model: &StateModel,
        operations: &OperationTable,
        claim: CheckedSchedulabilityClaimRef<'_>,
        node: filament_exact::NodeKey,
        keys: &WireGraph,
        context: &mut InputPreparation<'_>,
    ) -> Result<CheckedTaskSets, TaskInputRefusal> {
        let mut name = None;
        for candidate in self.package().claim_names().unwrap_or_default() {
            context.work(1)?;
            if candidate.occurrence == *claim.occurrence()
                && compare_node_ids_native(&candidate.declaration, claim.declaration(), context)
                    .map_err(graph_failure)?
                    .is_eq()
            {
                name = Some(candidate);
                break;
            }
        }
        let name = name.ok_or(TaskInputRefusal::Missing("claim-name"))?;
        let time_type = decode::time_type(claim, &mut TaskFunding(context))?;
        let mut unit_node = None;
        for candidate in &self.package().resolved_graph().nodes {
            context.work(1)?;
            if compare_node_ids_native(&candidate.node_id, time_type, context)
                .map_err(graph_failure)?
                .is_eq()
            {
                unit_node = Some(candidate);
                break;
            }
        }
        let unit_node = unit_node.ok_or(TaskInputRefusal::Missing("task-time-unit"))?;
        let unit = if let Some(declaration) = &unit_node.declaration {
            for part in &declaration.qualified_name {
                context.work(1 + part.len() as u128)?;
                context.storage(1 + part.len() as u128, part.len() as u128)?;
            }
            let separators = 2 * declaration.qualified_name.len().saturating_sub(1) as u128;
            context.work(separators)?;
            context.storage(separators, separators)?;
            Some(declaration.qualified_name.join("::"))
        } else {
            None
        };
        let dimension = keys
            .try_key_native(&unit_node.semantic_type, context)
            .map_err(graph_failure)?;
        let unit_node = keys
            .try_key_native(time_type, context)
            .map_err(graph_failure)?;
        let set = decode::task_set(
            claim,
            unit,
            Some(unit_node),
            Some(dimension),
            &mut TaskFunding(context),
        )?;
        context.work(1 + name.name.len() as u128)?;
        context.storage(1 + name.name.len() as u128, name.name.len() as u128)?;
        let checked_claim = decode::schedule_claim(
            name.name.to_string(),
            claim,
            node,
            &mut TaskFunding(context),
        )?;
        let mut releases: Vec<filament_checked::model::task::CheckedRelease> = Vec::new();
        for binding in claim.release_bindings() {
            context.work(1)?;
            let operation = bound_operation(
                model,
                operations,
                keys,
                (
                    binding.operation_declaring_identity(),
                    binding.operation_member(),
                    binding.selected_model_identity(),
                ),
                context,
            )?;
            context.storage(
                1 + claim.task_set().len() as u128 + binding.task_name().len() as u128,
                0,
            )?;
            let release = package_task_release(claim.task_set(), binding.task_name(), operation);
            let mut duplicate = false;
            for earlier in &releases {
                context.work(
                    1 + earlier.task_set().len() as u128
                        + release.task_set().len() as u128
                        + earlier.task().len() as u128
                        + release.task().len() as u128,
                )?;
                operation_comparison(context, earlier.operation())?;
                operation_comparison(context, release.operation())?;
                if earlier == &release {
                    duplicate = true;
                    break;
                }
            }
            if !duplicate {
                context.storage(1, 0)?;
                releases.push(release);
            }
        }
        let mut switches: Vec<filament_checked::model::task::CheckedModeSwitch> = Vec::new();
        for binding in claim.mode_switch_bindings() {
            context.work(1)?;
            let operation = bound_operation(
                model,
                operations,
                keys,
                (
                    binding.operation_declaring_identity(),
                    binding.operation_member(),
                    binding.selected_model_identity(),
                ),
                context,
            )?;
            context.storage(1 + claim.task_set().len() as u128, 0)?;
            let switch = package_task_mode_switch(claim.task_set(), operation);
            let mut duplicate = false;
            for earlier in &switches {
                context
                    .work(1 + earlier.task_set().len() as u128 + switch.task_set().len() as u128)?;
                operation_comparison(context, earlier.operation())?;
                operation_comparison(context, switch.operation())?;
                if earlier == &switch {
                    duplicate = true;
                    break;
                }
            }
            if !duplicate {
                context.storage(1, 0)?;
                switches.push(switch);
            }
        }
        context.storage(2, 0)?;
        Ok(package_task_sets(
            vec![set],
            vec![checked_claim],
            releases,
            switches,
        ))
    }
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn bound_operation(
    model: &StateModel,
    operations: &OperationTable,
    keys: &WireGraph,
    binding: (&CheckedNodeId, &str, &str),
    context: &mut InputPreparation<'_>,
) -> Result<filament_checked::model::task::ProbabilisticOperation, TaskInputRefusal> {
    let (declaring, member, selected_model) = binding;
    let declaring = keys
        .try_key_native(declaring, context)
        .map_err(graph_failure)?;
    let operation = package_declared_task_operation(
        model,
        operations,
        &declaring,
        member,
        context.bounds(),
        context.storage_owner(),
        &mut |units| -> Result<(), TaskInputRefusal> { Ok(context.work(units)?) },
    )?;
    context.work(1 + operation.key().package.len() as u128 + selected_model.len() as u128)?;
    if operation.key().package != selected_model {
        return Err(TaskInputRefusal::ModelIdentity);
    }
    Ok(operation)
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn operation_comparison(
    context: &mut InputPreparation<'_>,
    operation: &filament_checked::model::task::ProbabilisticOperation,
) -> Result<(), TaskInputRefusal> {
    context.work(
        1 + operation.model().len() as u128
            + operation.name().len() as u128
            + operation.key().package.len() as u128
            + operation.key().node.len() as u128,
    )?;
    let mut chain = operation.declaring().owner_chain().iter();
    loop {
        context.work(1)?;
        let Some(owner) = chain.next() else {
            break;
        };
        context.work(owner.package().len() as u128 + owner.node().len() as u128)?;
    }
    if let Some(key) = operation.declaring_key() {
        context.work(1 + key.package.len() as u128 + key.node.len() as u128)?;
    }
    Ok(())
}

struct TaskFunding<'a, 'b>(&'a mut InputPreparation<'b>);
impl TaskFunding<'_, '_> {
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    fn charge(&mut self, kind: NativeChargeKind, amount: u128) -> Result<(), TaskInputRefusal> {
        fund(self.0, kind, amount)
    }
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    fn literal<'a>(
        &mut self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<filament_contract_model::CheckedLiteralRead<'a>>, TaskInputRefusal> {
        term.literal_read(self.0.bounds(), self.0.storage_owner())
            .map_err(TaskInputRefusal::Preparation)
    }
    #[implements("FR-940-AC-76", "FR-940-AC-67")]
    fn rational(
        &mut self,
        read: filament_contract_model::CheckedLiteralRead<'_>,
    ) -> Result<filament_exact::Rational, TaskInputRefusal> {
        use filament_contract_model::CheckedLiteralValue;
        let (numerator, denominator) = match read.value {
            CheckedLiteralValue::Integer(value) => {
                self.0.work(1)?;
                (value, filament_exact::Integer::one())
            }
            CheckedLiteralValue::Rational {
                numerator,
                denominator,
            } => (numerator, denominator),
            _ => return Err(PackageTaskRefusal::Time.into()),
        };
        self.0
            .rational(&numerator, &denominator)
            .map_err(|error| match error {
                crate::input_preparation::InputPreparationFailure::Stop(original) => {
                    TaskInputRefusal::Preparation(original)
                }
                crate::input_preparation::InputPreparationFailure::Graph(original) => {
                    TaskInputRefusal::Graph(original)
                }
                crate::input_preparation::InputPreparationFailure::Codec(original) => {
                    TaskInputRefusal::Codec(original)
                }
            })?
            .ok_or_else(|| PackageTaskRefusal::Time.into())
    }
}
