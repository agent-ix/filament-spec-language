// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-138 "Layer 5" (ADR-020 AX-1, AX-3): the history values of a concrete
//! behaviour.
//!
//! A history field belongs to the refinement: it never enters the concrete
//! package, its clauses or its successor relation, and an update never
//! removes a step. [`initial_history`] gives every object of a type with a
//! history row the row's initial literal. [`step_history`] evaluates the
//! updates of a step's operation through the one clause evaluator over the
//! pre-state and post-state observations, each with a fresh meter, and writes
//! the receiver's fields only; every other value is kept, an object the step
//! creates takes the initial literal, and an object it deletes loses its
//! values. The values are a function of the concrete prefix.
//!
//! An update that reads a history field outside `pre(..)` reads the value the
//! pre-state holds: the post-state's value is what the update computes.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{ObjectReference, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, ResolvedStep, RowReading};
use fsl_replay_base::refinement::read::vocabulary::RefinementRead;
use fsl_semantics::model::state::ModelState;

use super::map::{
    object_of, EvalFailure, MappingFailure, MappingRowRef, MappingUndetermined, ObjectKey,
    Outcomes, BROKEN_INVARIANT,
};

pub(super) use fsl_replay_base::refinement::history::vocabulary::HistoryValues;

/// Materialize the named history values for the model state.
pub fn history_environment(
    history: &HistoryValues,
    system: &ModelSystem<'_>,
    state: &ModelState,
) -> Result<BTreeMap<(ObjectReference, String), Value>, filament_semantic_value::catalog::CatalogCode>
{
    history
        .entries
        .iter()
        .map(|((object, field), value)| {
            let held = state
                .populations
                .get(&object.population)
                .and_then(|objects| objects.get(object.key.as_str()))
                .ok_or(BROKEN_INVARIANT)?;
            let reference = system
                .object_reference(&held.type_identity, &object.key)
                .map_err(|_| BROKEN_INVARIANT)?;
            Ok(((reference, field.clone()), value.clone()))
        })
        .collect()
}

/// The history values `state` starts with: every object of a type with a
/// history row holds the row's initial literal.
#[implements("FR-138-AC-3")]
pub fn initial_history(
    refinement: &dyn RefinementRead,
    concrete_system: &ModelSystem<'_>,
    state: &ModelState,
) -> HistoryValues {
    let empty = HistoryValues {
        entries: BTreeMap::new(),
    };
    carried(refinement, concrete_system, &empty, state)
}

/// The values of `state`'s objects: those `kept` holds, and the initial
/// literal for an object it does not know. An object `state` lacks loses its
/// values.
fn carried(
    refinement: &dyn RefinementRead,
    system: &ModelSystem<'_>,
    kept: &HistoryValues,
    state: &ModelState,
) -> HistoryValues {
    let mut entries = BTreeMap::new();
    for row in refinement.history_rows() {
        for (population, objects) in &state.populations {
            for (key, object) in objects.iter() {
                if !system.type_conforms(&object.type_identity, row.object_type()) {
                    continue;
                }
                let at = ObjectKey {
                    population: population.clone(),
                    key: key.to_string(),
                };
                let value = kept
                    .entries
                    .get(&(at.clone(), row.field().to_owned()))
                    .cloned()
                    .unwrap_or_else(|| row.initial().clone());
                entries.insert((at.clone(), row.field().to_owned()), value);
            }
        }
    }
    HistoryValues { entries }
}

type Advanced = (HistoryValues, Outcomes);

pub(super) enum AdvanceAdmissionError {
    Mapping(MappingFailure),
    Admission(crate::model_check::refinement_kernel::step::StepVerdict),
}

impl From<MappingFailure> for AdvanceAdmissionError {
    fn from(value: MappingFailure) -> Self {
        Self::Mapping(value)
    }
}

/// Whether some history row has an update for the operation `transition`
/// applies, which is when a step must be resolved to its receiver and
/// arguments.
pub(super) fn has_update(
    refinement: &dyn RefinementRead,
    transition: &ModelTransition,
) -> Result<bool, filament_semantic_value::catalog::CatalogCode> {
    for row in refinement.history_rows() {
        if row.update(transition.operation())?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The history at `post` after the step `step` (a transition with the
/// receiver and arguments it applied) took the concrete state `pre` to it,
/// or only the carried values for the terminal stutter step (`None`).
///
/// # Errors
///
/// [`MappingFailure::Fault`] at once for an internal fault. An update that is
/// undefined, refused or incomplete is in [`Advanced::outcomes`], not an
/// error: the step stays a step of the behaviour (AX-3).
#[allow(
    clippy::result_large_err,
    reason = "FR-140 fixes mapping outcomes, and admission preserves their typed verdict"
)]
#[implements("FR-138-AC-8", "FR-138-AC-10")]
pub(super) fn advance_with_admission(
    refinement: &dyn RefinementRead,
    system: &ModelSystem<'_>,
    history: &HistoryValues,
    (pre, post): (&ModelState, &ModelSimState),
    step: Option<(&ModelTransition, &ResolvedStep)>,
    admit_work: &mut dyn FnMut() -> Result<
        (),
        crate::model_check::refinement_kernel::step::StepVerdict,
    >,
) -> Result<Advanced, AdvanceAdmissionError> {
    let mut values = carried(refinement, system, history, post.state());
    let mut outcomes = Outcomes::default();
    let mut failed: BTreeSet<(ObjectKey, String)> = BTreeSet::new();
    let Some((transition, resolved)) = step else {
        return Ok((values, outcomes));
    };
    let Some(receiver) = object_of(system, post.state(), &resolved.receiver) else {
        // The step deleted its receiver, so there is no field to write.
        return Ok((values, outcomes));
    };
    let Some(receiver_type) = post
        .state()
        .populations
        .get(&receiver.population)
        .and_then(|objects| objects.get(receiver.key.as_str()))
        .map(|object| object.type_identity.clone())
    else {
        return Err(MappingFailure::Fault(BROKEN_INVARIANT).into());
    };
    let fault = |stop: fsl_eval::simulation::ExpansionStop| MappingFailure::Fault(stop.cause);
    let observed_pre = system
        .observe_with_history(
            pre,
            history_environment(history, system, pre).map_err(MappingFailure::Fault)?,
        )
        .map_err(fault)?;
    let observed_post = system
        .observe_with_history(
            post.state(),
            history_environment(&values, system, post.state()).map_err(MappingFailure::Fault)?,
        )
        .map_err(fault)?;
    let mut bindings = vec![Value::Reference(resolved.receiver.clone())];
    bindings.extend(resolved.arguments.iter().cloned());
    // Every update reads the values the step started from; the writes land
    // together.
    let mut written = Vec::new();
    for row in refinement.history_rows() {
        if !system.type_conforms(&receiver_type, row.object_type()) {
            continue;
        }
        let Some(update) = row
            .update(transition.operation())
            .map_err(MappingFailure::Fault)?
        else {
            continue;
        };
        admit_work().map_err(AdvanceAdmissionError::Admission)?;
        let at = MappingRowRef::History {
            object_type: row.object_type().clone(),
            field: row.field().to_owned(),
            operation: update.operation().clone(),
        };
        let reading = update
            .read(system, (&observed_pre, &observed_post), &bindings)
            .map_err(fault)?;
        match reading {
            RowReading::Value(value) => {
                if row.declared().admits(&value) {
                    written.push((row.field(), value));
                } else {
                    failed.insert((receiver.clone(), row.field().to_owned()));
                    outcomes.record(MappingFailure::Undetermined(MappingUndetermined {
                        row: at,
                        object: Some(receiver.clone()),
                        cause: EvalFailure::OutOfType,
                    }));
                }
            }
            RowReading::Undefined(cause) => {
                failed.insert((receiver.clone(), row.field().to_owned()));
                outcomes.record(MappingFailure::Undefined {
                    row: at,
                    object: Some(receiver.clone()),
                    cause: Box::new(cause),
                });
            }
            RowReading::Undetermined(outcome) => {
                failed.insert((receiver.clone(), row.field().to_owned()));
                outcomes.record(MappingFailure::Undetermined(MappingUndetermined {
                    row: at,
                    object: Some(receiver.clone()),
                    cause: EvalFailure::Evaluation(Box::new(outcome)),
                }));
            }
        }
    }
    for (field, value) in written {
        values
            .entries
            .insert((receiver.clone(), field.to_owned()), value);
    }
    for entry in &failed {
        values.entries.remove(entry);
    }
    Ok((values, outcomes))
}
