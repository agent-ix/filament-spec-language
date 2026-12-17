// SPDX-License-Identifier: AGPL-3.0-or-later
//! Argument projection for operation-contract counterexamples.

use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Value};
use fsl_engine_kernel::model_check::refinement_kernel::{
    map::lift_value,
    read::step_target,
    step::{evaluate_arguments, step_row},
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay_base::refinement::read::vocabulary::{MappingTarget as StepTarget, RefinementRead};
use fsl_replay_base::refinement::step::vocabulary::{ConcreteStep, RefinementPosition};
use ix_trace_rs::implements;

/// FSpec FR-485 "Counterexample": the abstract operation's arguments of the
/// step row that maps `step`, in the abstract operation's parameter order,
/// as the row's argument expressions take them at the concrete pre-state. A
/// `_` argument is recorded and never quantified over: it takes the first
/// value of its parameter's domain over the objects of the abstract
/// pre-state. When that pre-state is empty because the first concrete state
/// does not map, its objects are lifted by key through the refinement object
/// row selected by the parameter's declared type. `None` when the row applies
/// no abstract operation or an argument has no value.
#[implements("FSpec-FR-485-AC-21")]
pub(super) fn abstract_step_arguments(
    refinement: &dyn RefinementRead,
    (concrete_system, abstract_system): (&ModelSystem<'_>, &ModelSystem<'_>),
    pre: &RefinementPosition,
    step: &ConcreteStep<'_>,
) -> Option<(DeclarationKey, Vec<Value>)> {
    let transition = step.transition?;
    let row = step_row(refinement, transition)?;
    let StepTarget::Abstract { operation, .. } = step_target(row) else {
        return None;
    };
    let resolved = concrete_system
        .resolve_step(&pre.concrete, transition.applied_application()?, step.post)
        .ok()??;
    let (arguments, _) = evaluate_arguments(
        refinement,
        (concrete_system, abstract_system),
        pre,
        step,
        (row, &resolved),
    )
    .ok()?;
    let arguments = arguments?;
    let parameters = abstract_system.operation_parameter_types(operation)?;
    let abstract_objects: Vec<ObjectReference> = pre
        .abstract_states
        .first()
        .into_iter()
        .flat_map(|state| {
            state
                .populations
                .values()
                .flat_map(|objects| objects.iter())
        })
        .filter_map(|(key, object)| {
            abstract_system
                .object_reference(&object.type_identity, key)
                .ok()
        })
        .collect();
    let values = arguments
        .supplied
        .into_iter()
        .zip(parameters)
        .map(|(supplied, declared)| match supplied {
            Some(value) => Some(value),
            None => {
                let objects: Vec<ObjectReference> = if pre.abstract_states.is_empty() {
                    pre.concrete
                        .populations
                        .values()
                        .flat_map(|objects| objects.iter())
                        .filter_map(|(key, object)| {
                            let concrete = concrete_system
                                .object_reference(&object.type_identity, key)
                                .ok()?;
                            match lift_value(
                                refinement,
                                concrete_system,
                                abstract_system,
                                Some(&declared),
                                Value::Reference(concrete),
                            )
                            .ok()?
                            {
                                Value::Reference(abstracted) => Some(abstracted),
                                _ => None,
                            }
                        })
                        .collect()
                } else {
                    abstract_objects.clone()
                };
                abstract_system
                    .domain_values(&declared, &objects)
                    .ok()?
                    .into_iter()
                    .next()
            }
        })
        .collect::<Option<Vec<_>>>()?;
    Some((operation.clone(), values))
}
