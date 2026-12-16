// SPDX-License-Identifier: AGPL-3.0-or-later
//! Re-execute a refinement's concrete subject under its selected alphabet.

use super::{
    fault, refused, ModelTraceRefusal, Position, RefinementRead, ReplayRefusal,
    TemporalCounterexample,
};
use crate::certificate::refinement_fairness::protocol_authored_fairness_set;
use crate::model_check::replay::{
    close_loop, replay_prefix, unfair_member, LoopState, PROTOCOL_STEPS,
};
use crate::refinement::protocol_system::{vocabulary::AbstractProtocolSystem, ProtocolSystemKind};
use crate::refinement::ProtocolCandidate;
use fsl_eval::simulation::protocol::{
    MemoryModel, ProtocolState, ProtocolSystem, ProtocolTransition,
};
use fsl_eval::simulation::SubjectTransition;
use fsl_replay_base::certificate::simulation::vocabulary::{ConcreteFairness, ConcreteTransition};
use fsl_replay_base::model_check::counterexample::ModelStep;
use ix_trace_rs::implements;

fn project<S: SubjectTransition, T: SubjectTransition>(
    trace: &TemporalCounterexample<S>,
    transition: impl Fn(&S) -> Result<T, ReplayRefusal>,
    fairness: impl Fn(&S::Fairness) -> Result<T::Fairness, ReplayRefusal>,
) -> Result<TemporalCounterexample<T>, ReplayRefusal> {
    Ok(TemporalCounterexample {
        initial_state: trace.initial_state,
        prefix: trace
            .prefix
            .iter()
            .map(|step| {
                Ok(ModelStep {
                    transition: transition(&step.transition)?,
                    post_state: step.post_state.clone(),
                    delay: step.delay.clone(),
                })
            })
            .collect::<Result<Vec<_>, ReplayRefusal>>()?,
        over_binding: trace.over_binding.clone(),
        fairness: trace
            .fairness
            .iter()
            .map(fairness)
            .collect::<Result<Vec<_>, _>>()?,
        kind: trace.kind.clone(),
        lasso: trace.lasso.clone(),
        blocked: trace.blocked.clone(),
        refinement: trace.refinement.clone(),
        final_delay: trace.final_delay.clone(),
        closure_stutters: trace.closure_stutters.clone(),
    })
}

/// A timed prefix has already been re-executed by the model stepper.
/// Its model transitions now enter the shared refinement step relation.
#[implements("FR-145-AC-9")]
pub(super) fn timed_trace(
    trace: &TemporalCounterexample,
) -> Result<TemporalCounterexample<ConcreteTransition>, ReplayRefusal> {
    project(
        trace,
        |step| Ok(ConcreteTransition::Model(step.clone())),
        |member| Ok(ConcreteFairness::Model(member.clone())),
    )
}

pub(super) fn model_trace(
    trace: &TemporalCounterexample<ConcreteTransition>,
) -> Result<TemporalCounterexample, ReplayRefusal> {
    let mismatch = || {
        refused(ModelTraceRefusal::TraceAlphabet {
            required: "model",
            supplied: "protocol",
        })
    };
    project(
        trace,
        |step| match step {
            ConcreteTransition::Model(step) => Ok(step.clone()),
            ConcreteTransition::Protocol(_) => Err(mismatch()),
        },
        |member| match member {
            ConcreteFairness::Model(member) => Ok(member.clone()),
            ConcreteFairness::Protocol(_) => Err(mismatch()),
        },
    )
}

pub(super) struct ConcretePrefix {
    pub(super) positions: Vec<Position>,
    pub(super) candidates: Vec<ProtocolCandidate>,
}

#[implements("FR-145-AC-1", "FR-143-AC-5", "FR-141-AC-18")]
pub(super) fn replay_protocol(
    refinement: &dyn RefinementRead,
    owner: &AbstractProtocolSystem<'_>,
    trace: &TemporalCounterexample<ConcreteTransition>,
) -> Result<Option<ConcretePrefix>, ReplayRefusal> {
    let mismatch = || {
        refused(ModelTraceRefusal::TraceAlphabet {
            required: "protocol",
            supplied: "model",
        })
    };
    let trace = project(
        trace,
        |step| match step {
            ConcreteTransition::Protocol(step) => Ok(step.as_ref().clone()),
            ConcreteTransition::Model(_) => Err(mismatch()),
        },
        |member| match member {
            ConcreteFairness::Protocol(member) => Ok(member.clone()),
            ConcreteFairness::Model(_) => Err(mismatch()),
        },
    )?;
    crate::model_check::replay::send_records_in_place(&trace)?;
    let fairness = protocol_authored_fairness_set(
        owner,
        &refinement
            .concrete_operation_fairness()
            .cloned()
            .collect::<Vec<_>>(),
    )
    .map_err(|_| fault("concrete-protocol-fairness-resolves"))?;
    let replayed = match &owner.inner {
        ProtocolSystemKind::Sc(system) => reexecute_protocol(system, &trace, ProtocolCandidate::Sc),
        ProtocolSystemKind::Tso(system) => {
            reexecute_protocol(system, &trace, ProtocolCandidate::Tso)
        }
        ProtocolSystemKind::Ra(system) => reexecute_protocol(system, &trace, ProtocolCandidate::Ra),
    }?;
    if trace.fairness != fairness {
        return Err(refused(ModelTraceRefusal::ProtocolFairnessSet {
            payload: trace.fairness,
            recompiled: fairness,
        }));
    }
    Ok(replayed)
}

#[implements("FR-145-AC-1", "FR-143-AC-5", "FR-141-AC-18")]
fn reexecute_protocol<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    trace: &TemporalCounterexample<ProtocolTransition>,
    wrap: fn(ProtocolState<M>) -> ProtocolCandidate,
) -> Result<Option<ConcretePrefix>, ReplayRefusal> {
    let Some((prefix, _)) = replay_prefix(system, trace, &PROTOCOL_STEPS)? else {
        return Ok(None);
    };
    if let Some(lasso) = trace.lasso.as_ref() {
        // The concrete model can return to the same value while the protocol
        // still owes a delivery. That is product drift, distinct from a loop
        // whose two model endpoints differ.
        if !lasso.terminal_stutter {
            if let (Some(entry), Some(last)) = (prefix.get(lasso.entry), prefix.last()) {
                if entry.state_key != last.state_key {
                    let model_key = |state: &ProtocolState<M>| {
                        system
                            .model()
                            .state_key_of(state.model().state())
                            .map(|(bytes, _)| bytes)
                            .map_err(|_| fault("concrete-model-state-encodes"))
                    };
                    if model_key(&entry.state)? == model_key(&last.state)? {
                        return Err(refused(ModelTraceRefusal::LoopDrifts {
                            entry: lasso.entry,
                        }));
                    }
                }
            }
        }
        close_loop(system, &prefix, lasso.clone())?;
    }
    let (positions, candidates) = prefix
        .into_iter()
        .map(|position| {
            let model = Position {
                state: position.state.model().clone(),
                state_key: position.state_key,
            };
            (model, wrap(position.state))
        })
        .unzip();
    Ok(Some(ConcretePrefix {
        positions,
        candidates,
    }))
}

/// Liveness reads the already admitted concrete alphabet and fairness set
/// only after FR-148's safety product has excluded observable divergence.
#[implements("FR-145-AC-11")]
pub(super) fn check_fairness(
    owner: &AbstractProtocolSystem<'_>,
    trace: &TemporalCounterexample<ConcreteTransition>,
    trail: &[super::RefinementPosition],
    lasso: &super::Lasso,
) -> Result<super::Found, ReplayRefusal> {
    let mut states = Vec::with_capacity(trail.len());
    for (position, (source, step)) in trail
        .iter()
        .zip(trace.prefix.iter().skip(lasso.entry))
        .enumerate()
    {
        let candidate = source
            .concrete_protocol
            .as_ref()
            .ok_or_else(|| fault("protocol-loop-has-a-candidate"))?;
        let ConcreteTransition::Protocol(taken) = &step.transition else {
            return Err(fault("protocol-loop-has-a-protocol-step"));
        };
        let expansion = match super::protocol_successors(owner, candidate) {
            Ok(expansion) => expansion,
            Err(stop) => return super::expansion_stop(owner, stop),
        };
        states.push(LoopState {
            position,
            enabled: expansion
                .successors
                .into_iter()
                .map(|(transition, _)| transition)
                .collect(),
            taken: Some(taken.as_ref().clone()),
        });
    }
    let fairness = trace
        .fairness
        .iter()
        .map(|member| match member {
            ConcreteFairness::Protocol(member) => Ok(member.clone()),
            ConcreteFairness::Model(_) => Err(fault("protocol-loop-has-protocol-fairness")),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let unfair = match &owner.inner {
        ProtocolSystemKind::Sc(system) => unfair_member(system, &states, lasso.clone(), &fairness),
        ProtocolSystemKind::Tso(system) => unfair_member(system, &states, lasso.clone(), &fairness),
        ProtocolSystemKind::Ra(system) => unfair_member(system, &states, lasso.clone(), &fairness),
    }?;
    if let Some(constraint) = unfair {
        return Err(refused(ModelTraceRefusal::UnfairProtocolLasso {
            constraint: Box::new(constraint),
        }));
    }
    Ok(super::Found::Nothing)
}

type RelationExpansion = fsl_eval::simulation::Expansion<
    ConcreteTransition,
    (
        fsl_eval::simulation::model::ModelSimState,
        Option<ProtocolCandidate>,
    ),
    super::ModelFinding,
>;

#[implements("FR-145-AC-10")]
pub(super) fn relation_successors(
    systems: &super::RefinementSystems<'_>,
    position: &super::RefinementPosition,
    model: &fsl_eval::simulation::model::ModelSimState,
) -> Result<RelationExpansion, fsl_eval::simulation::ExpansionStop> {
    use fsl_eval::simulation::{Expansion, TransitionSystem};
    if let (Some(owner), Some(state)) = (&systems.concrete_protocol, &position.concrete_protocol) {
        let expansion = super::protocol_successors(owner, state)?;
        let successors = expansion
            .successors
            .into_iter()
            .map(|(transition, post)| {
                let model = match &post {
                    ProtocolCandidate::Sc(state) => state.model(),
                    ProtocolCandidate::Tso(state) => state.model(),
                    ProtocolCandidate::Ra(state) => state.model(),
                };
                (
                    ConcreteTransition::Protocol(Box::new(transition)),
                    (model.clone(), Some(post)),
                )
            })
            .collect();
        Ok(Expansion {
            successors,
            findings: expansion.findings,
        })
    } else {
        let expansion = systems.concrete.successors(model)?;
        let successors = expansion
            .successors
            .into_iter()
            .map(|(step, post)| (ConcreteTransition::Model(step), (post, None)))
            .collect();
        Ok(Expansion {
            successors,
            findings: expansion.findings,
        })
    }
}
