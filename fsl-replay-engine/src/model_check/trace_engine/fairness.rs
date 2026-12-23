// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer closure and fairness of a reconstructed model loop.

use super::prefix::{expand, Position};
use super::{fault, refused};
use crate::execute::ReplayRefusal;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessGranularity};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::fairness::{
    check_loop, Constraint, EdgeLabel, Identity, LassoFairness, LoopStep, Strength,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ExpansionFailure, SubjectSystem};
use fsl_replay_base::model_check::counterexample::{Lasso, TemporalCounterexample};
use fsl_replay_certificate_check::model_check::replay::ModelTraceRefusal;
use std::collections::BTreeMap;

pub(super) fn close_loop<S: SubjectSystem>(
    system: &S,
    positions: &[Position<S::State>],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let steps = positions
        .len()
        .checked_sub(1)
        .ok_or_else(|| fault("a-position-exists"))?;
    let open = || {
        refused(ModelTraceRefusal::LoopOpen {
            entry: lasso.entry,
            steps,
        })
    };
    if lasso.terminal_stutter {
        if lasso.entry != steps {
            return Err(open());
        }
        let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
        // An expansion that stops is not a terminal state.
        let terminal =
            matches!(expand(system, &last.state, ctx)?, Ok(e) if e.successors.is_empty());
        return if terminal {
            Ok(())
        } else {
            Err(refused(ModelTraceRefusal::StutterNotTerminal {
                position: steps,
            }))
        };
    }
    let entry = positions.get(lasso.entry).ok_or_else(open)?;
    let last = positions.last().ok_or_else(|| fault("a-position-exists"))?;
    if lasso.entry >= steps
        || system
            .loop_state_key(&entry.state, ctx)
            .map_err(|error| super::key_refusal(ctx, error, "a-loop-key-encodes"))?
            != system
                .loop_state_key(&last.state, ctx)
                .map_err(|error| super::key_refusal(ctx, error, "a-loop-key-encodes"))?
    {
        return Err(open());
    }
    Ok(())
}

pub(super) struct LoopState<T = ModelTransition> {
    pub(super) enabled: Vec<T>,
    /// The identity the step takes.
    pub(super) taken: Option<T>,
}

/// A lasso's loop steps with their enabled identities.
pub(super) type LoopStates<T> = Vec<LoopState<T>>;

#[allow(
    clippy::type_complexity,
    reason = "the loop states or the stop of an expansion, or a refusal"
)]
pub(super) fn loop_states_stopped<S: SubjectSystem>(
    system: &S,
    payload: &TemporalCounterexample<S::TransitionId>,
    positions: &[Position<S::State>],
    lasso: &Lasso,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<LoopStates<S::TransitionId>, ExpansionFailure>, ReplayRefusal> {
    let mut states = Vec::new();
    if lasso.terminal_stutter {
        return Ok(Ok(states));
    }
    for (position, step) in positions.iter().zip(&payload.prefix).skip(lasso.entry) {
        super::checkpoint(ctx)?;
        let expanded = expand(system, &position.state, ctx);
        super::checkpoint(ctx)?;
        let expansion = match expanded? {
            Ok(expansion) => expansion,
            Err(stop) => return Ok(Err(stop)),
        };
        states.push(LoopState {
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: Some(step.transition.clone()),
        });
    }
    Ok(Ok(states))
}

pub(super) fn unfair_constraint(
    system: &ModelSystem<'_>,
    states: &[LoopState],
    lasso: &Lasso,
    fairness: &[FairnessConstraint],
    ctx: &mut EvalContext<'_>,
) -> Result<Option<FairnessConstraint>, ReplayRefusal> {
    let mut numbered: BTreeMap<ModelTransition, Identity> = BTreeMap::new();
    let mut number = |transition: &ModelTransition| {
        let next = u64::try_from(numbered.len()).unwrap_or(u64::MAX);
        *numbered
            .entry(transition.clone())
            .or_insert_with(|| Identity::new(next))
    };
    let mut steps = Vec::new();
    if lasso.terminal_stutter {
        steps.push(LoopStep::new([], EdgeLabel::Stutter));
    }
    for state in states {
        super::checkpoint(ctx)?;
        let mut enabled = Vec::with_capacity(state.enabled.len());
        for transition in &state.enabled {
            super::checkpoint(ctx)?;
            enabled.push(number(transition));
        }
        let label = match &state.taken {
            Some(taken) => {
                super::checkpoint(ctx)?;
                EdgeLabel::Transition(number(taken))
            }
            None => EdgeLabel::Stutter,
        };
        steps.push(LoopStep::new(enabled, label));
    }
    // The constraints, each remembering the authored constraint it came from.
    let mut constraints = Vec::new();
    let mut authored = Vec::new();
    for constraint in fairness {
        super::checkpoint(ctx)?;
        let strength = Strength::from(constraint.kind());
        let operation = constraint.operation();
        let text = system
            .operation_text(operation.declaring_type(), operation.name())
            .ok_or_else(|| fault("a-recompiled-fairness-names-a-declared-operation"))?;
        let mut covered = Vec::new();
        for (transition, identity) in &numbered {
            super::checkpoint(ctx)?;
            if transition.operation() == text {
                covered.push(*identity);
            }
        }
        match constraint.granularity() {
            FairnessGranularity::Whole => {
                constraints.push(Constraint::new(strength, covered));
                authored.push(constraint);
            }
            FairnessGranularity::Each => {
                for identity in covered {
                    super::checkpoint(ctx)?;
                    constraints.push(Constraint::new(strength, [identity]));
                    authored.push(constraint);
                }
            }
        }
    }
    let checked = check_loop(&steps, &constraints);
    super::checkpoint(ctx)?;
    match checked {
        Ok(LassoFairness::Fair) => Ok(None),
        Ok(LassoFairness::Unfair { constraint }) => authored
            .get(constraint)
            .map(|constraint| Some((*constraint).clone()))
            .ok_or_else(|| fault("an-unfair-constraint-is-one-of-the-set")),
        Err(_) => Err(fault("a-lasso-loop-has-a-step")),
    }
}
