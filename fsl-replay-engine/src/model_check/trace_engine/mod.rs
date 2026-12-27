// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer evaluation of supplied model and protocol behaviours (FR-330, FR-931, FR-941).
//! Reconstruction and letter projection are independent of certificate replay.
//! The temporal evaluator remains the recorded S-6 shared service.

use crate::execute::ReplayRefusal;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::ValueType;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ClaimInstances, ClauseLetters, ModelSystem, NoClaimInstances};
use fsl_eval::simulation::protocol::{MemoryModel, ProtocolSystem, ProtocolTransition};
use fsl_eval::simulation::SubjectSystem;
use fsl_eval::temporal::{evaluate_with_enabledness, LetterStop, TemporalOutcome, TemporalTrace};
use fsl_replay_base::model_check::counterexample::{TemporalCounterexample, UndefinedSite};
use fsl_replay_certificate_check::model_check::replay::{
    BehaviourValuationEnd, BehaviourValuations, ClosureRule, ModelTraceEnd, ModelTraceRefusal,
    ModelTraceRun, ProtocolTraceEnd, ProtocolTraceRun,
};
use ix_trace_rs::implements;

mod fairness;
pub(crate) mod letters;
pub(crate) mod prefix;
use fairness::{close_loop, loop_states_stopped, unfair_constraint};
use letters::{replayed_letters, ReplayedLetters};
use prefix::{expand, replay_prefix_stopped, Position, MODEL_STEPS, PROTOCOL_STEPS};

/// Reconstruct a supplied model behaviour, validate its binding and fair loop,
/// and evaluate its clause under the route's context.
///
/// # Errors
/// Returns a replay refusal for an invalid behaviour or an internal evaluation fault.
#[implements(
    "FR-125-AC-9",
    "FR-330-AC-16",
    "FR-330-AC-19",
    "FR-330-AC-20",
    "FR-330-AC-21",
    "FR-531-AC-65",
    "FR-531-AC-66",
    "FR-531-AC-69",
    "FR-276-AC-7"
)]
pub fn evaluate_model_trace(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    clause: &CheckedTemporalClause,
    letters: &ClauseLetters<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTraceEnd, ReplayRefusal> {
    evaluate_model_trace_under(system, payload, clause, letters, ctx, None)
}

/// Admit and evaluate the same model behaviour while retaining one checked
/// activation from the native evaluator.
#[implements("FR-1075-AC-3")]
pub fn evaluate_model_trace_at_activation(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    clause: &CheckedTemporalClause,
    letters: &ClauseLetters<'_, '_>,
    ctx: &mut EvalContext<'_>,
    at: fsl_eval::temporal::TemporalPosition,
) -> Result<ModelTraceEnd, ReplayRefusal> {
    evaluate_model_trace_under(system, payload, clause, letters, ctx, Some(at))
}

fn evaluate_model_trace_under(
    system: &ModelSystem<'_>,
    payload: &TemporalCounterexample,
    clause: &CheckedTemporalClause,
    letters: &ClauseLetters<'_, '_>,
    ctx: &mut EvalContext<'_>,
    activation_at: Option<fsl_eval::temporal::TemporalPosition>,
) -> Result<ModelTraceEnd, ReplayRefusal> {
    checkpoint(ctx)?;
    // FR-330's admit reads the closed native alphabet: no item selects
    // `stutter_closure` here, so a listed closure step is refused at its
    // `/transition/type` before any step runs (FSpec FR-364).
    refuse_closure_alphabet(payload)?;
    admitted_over(system, clause, payload.over_binding.as_ref(), ctx)?;
    let positions = match replay_prefix_stopped(
        system,
        payload,
        &MODEL_STEPS,
        prefix::model_initial,
        None,
        ctx,
    )? {
        Ok(positions) => positions,
        Err(stop) => return Ok(ModelTraceEnd::Stopped(stop)),
    };
    let trace = match payload.lasso.as_ref() {
        Some(lasso) => {
            if lasso.terminal_stutter {
                // `close_loop` reads a stopped expansion as a non-terminal
                // state; the stop is the run's own outcome.
                if let Some(last) = positions.last() {
                    checkpoint(ctx)?;
                    let expanded = expand(system, &last.state, ctx);
                    checkpoint(ctx)?;
                    if let Err(stop) = expanded? {
                        return Ok(ModelTraceEnd::Stopped(stop));
                    }
                }
            }
            let closed = close_loop(system, &positions, lasso, ctx);
            checkpoint(ctx)?;
            closed?;
            let states = match loop_states_stopped(system, payload, &positions, lasso, ctx)? {
                Ok(states) => states,
                Err(stop) => return Ok(ModelTraceEnd::Stopped(stop)),
            };
            if let Some(constraint) =
                unfair_constraint(system, &states, lasso, clause.fairness(), ctx)?
            {
                return Err(ReplayRefusal::UnfairLasso { constraint });
            }
            let letters = replayed_letters(system, payload, &positions, letters)?;
            letters.trace_of(lasso, false, positions.len())
        }
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    let mut replayed = replayed_letters(system, payload, &positions, letters)?;
    checkpoint(ctx)?;
    let (outcome, decisive, activation) = match activation_at {
        Some(at) => {
            let (outcome, decisive, activation) =
                fsl_eval::temporal::evaluate_with_enabledness_at_activation(
                    clause, trace, at, &mut replayed, ctx,
                );
            (outcome, decisive, Some(activation))
        }
        None => {
            let (outcome, decisive) = fsl_eval::temporal::evaluate_with_enabledness_decisive(
                clause, trace, &mut replayed, ctx,
            );
            (outcome, decisive, None)
        }
    };
    checkpoint(ctx)?;
    let observation = match (&decisive, payload.over_binding.as_ref()) {
        (Some(Ok(Some(atom))), Some(instance)) => {
            let state = usize::try_from(atom.position.index())
                .ok()
                .and_then(|index| positions.get(replayed.replayed_index(index)))
                .ok_or_else(|| fault("the-decisive-position-is-replayed"))?;
            letters
                .decisive_observation(instance, &system.atom_state(&state.state), ctx)
                .map_err(|stop| match stop {
                    fsl_eval::model_subject::AtomStop::Stopped(stop) => {
                        ReplayRefusal::Stopped(Box::new(stop))
                    }
                    _ => fault("the-decisive-state-is-observed"),
                })?
        }
        _ => None,
    };
    let bound_over = payload
        .over_binding
        .as_ref()
        .map(|instance| {
            letters
                .instance_reference(instance, ctx)
                .map_err(|stop| ReplayRefusal::Stopped(Box::new(stop)))?
                .ok_or_else(|| fault("the-replayed-clause-binding-is-readable"))
        })
        .transpose()?;
    let terminal_state = positions
        .last()
        .ok_or_else(|| fault("a-replayed-final-state-exists"))?
        .state_key
        .clone();
    let undefined = match replayed.undefined.take() {
        Some((position, locus)) => undefined_site(payload, &positions, position, locus, ctx)?,
        None => None,
    };
    Ok(ModelTraceEnd::Evaluated(Box::new(ModelTraceRun {
        bound_over,
        terminal_state,
        call_failure: letters.take_call_failure(),
        use_failure: letters.take_use_failure(),
        outcome,
        activation,
        decisive,
        observation,
        positions: positions.len(),
        undefined,
    })))
}

/// The steps to an undefined evaluation, and its site.
type UndefinedPrefix<T> = (
    Vec<fsl_replay_base::model_check::counterexample::ModelStep<T>>,
    UndefinedSite,
);

/// The steps to an undefined evaluation and its site, copied under the
/// route's bounds; a stop of the copy is carried.
fn undefined_site<T: fsl_eval::simulation::SubjectTransition + Clone, S>(
    payload: &TemporalCounterexample<T>,
    positions: &[Position<S>],
    position: u64,
    locus: fsl_replay_base::model_check::counterexample::UndefinedLocus,
    ctx: &EvalContext<'_>,
) -> Result<Option<UndefinedPrefix<T>>, ReplayRefusal> {
    let Some(at) = usize::try_from(position).ok() else {
        return Ok(None);
    };
    let (Some(at_position), Some(steps)) = (positions.get(at), payload.prefix.get(..at)) else {
        return Ok(None);
    };
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(steps.len())
        .map_err(|_| fault("the-undefined-prefix-is-reserved"))?;
    for step in steps {
        checkpoint(ctx)?;
        copied.push(
            step.copy_within(ctx.bounds(), ctx.builder())
                .map_err(|stop| {
                    fsl_replay_certificate_check::model_check::replay::stop_refusal(ctx, stop)
                })?,
        );
    }
    Ok(Some((
        copied,
        UndefinedSite {
            position,
            state_key: at_position.state_key.clone(),
            locus,
            transition: None,
            time: None,
        },
    )))
}

/// Poll the route's deadline and cancellation; a stop is carried.
fn checkpoint(ctx: &EvalContext<'_>) -> Result<(), ReplayRefusal> {
    ctx.poll().map_err(ReplayRefusal::Stopped)
}

/// A state key that did not encode: a kernel stop is carried as the route's
/// stop, an encoding refusal breaks the named invariant.
fn key_refusal(
    ctx: &EvalContext<'_>,
    error: fsl_eval::simulation::StateKeyError,
    invariant: &'static str,
) -> ReplayRefusal {
    match error {
        fsl_eval::simulation::StateKeyError::Stopped(stop) => {
            ReplayRefusal::Stopped(Box::new(stop))
        }
        fsl_eval::simulation::StateKeyError::NotAStop(_) => fault(invariant),
        fsl_eval::simulation::StateKeyError::Encoding(_) => fault(invariant),
    }
}

/// Read all bounded behaviours in instance order, retaining completed valuations
/// when a value limit, cancellation or expansion stops the enumeration.
///
/// # Errors
/// Returns a replay refusal when a behaviour cannot be simulated or evaluated.
#[implements("FR-931-AC-4", "FR-931-AC-6")]
pub fn behaviour_valuations(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    letters: &dyn ModelLetters,
    instances: &[ModelInstance],
    max_steps: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<BehaviourValuations, ReplayRefusal> {
    let mut traces = Vec::new();
    for instance in instances {
        let end = fsl_eval::simulation::model::model_behaviours(
            system,
            max_steps,
            ctx,
            |states, transitions, ctx| {
                let mut positions = Vec::with_capacity(states.len());
                for state in states {
                    if let Err(stop) = ctx.poll() {
                        return std::ops::ControlFlow::Break(
                            fsl_eval::temporal::ValuationStop::Letter(LetterStop::Incomplete(stop)),
                        );
                    }
                    positions.push(Position {
                        state: state.state.clone(),
                        state_key: state.key.clone(),
                    });
                }
                let mut prefix = Vec::with_capacity(transitions.len());
                for (transition, post) in transitions.iter().zip(states.iter().skip(1)) {
                    if let Err(stop) = ctx.poll() {
                        return std::ops::ControlFlow::Break(
                            fsl_eval::temporal::ValuationStop::Letter(LetterStop::Incomplete(stop)),
                        );
                    }
                    prefix.push(fsl_replay_base::model_check::counterexample::ModelStep {
                        transition: transition.clone(),
                        post_state: post.key.clone(),
                        delay: None,
                    });
                }
                let mut replayed = ReplayedLetters {
                    system,
                    letters,
                    instance,
                    positions: &positions,
                    prefix: &prefix,
                    loop_edge_counts: false,
                    // A model subject has no protocol step to read.
                    reads_steps: false,
                    stutter_position: false,
                    undefined: None,
                };
                let trace = TemporalTrace::Finite {
                    len: position_of(positions.len()),
                };
                match fsl_eval::temporal::letters_valuation(clause, &mut replayed, trace, ctx) {
                    Ok(mut valuation) => {
                        // A value limit or cancellation inside the
                        // evaluator is an `Incomplete` activation, not a
                        // verdict: the stop ends the enumeration there.
                        let mut stopped = None;
                        for (_, outcome) in &mut valuation.activations {
                            if let Err(stop) = ctx.bounds().poll() {
                                let record = fsl_foundation::stop_record::StopRecord::from_kernel(
                                    stop,
                                    "model.trace",
                                )
                                .expect("poll stops are portable records");
                                stopped = Some(LetterStop::NativeConstruction(Box::new(
                                    fsl_eval::simulation::model::ClauseOutcome::KernelStopped(
                                        record,
                                    ),
                                )));
                                break;
                            }
                            let current = std::mem::replace(outcome, TemporalOutcome::Holds);
                            match current {
                                TemporalOutcome::Incomplete(incomplete) => {
                                    stopped = Some(LetterStop::Incomplete(incomplete));
                                    break;
                                }
                                TemporalOutcome::FamilyIncomplete(cause) => {
                                    stopped = Some(LetterStop::FamilyIncomplete(cause));
                                    break;
                                }
                                other => *outcome = other,
                            }
                        }
                        match stopped {
                            Some(stop) => std::ops::ControlFlow::Break(
                                fsl_eval::temporal::ValuationStop::Letter(stop),
                            ),
                            None => {
                                traces.push(valuation.into());
                                std::ops::ControlFlow::Continue(())
                            }
                        }
                    }
                    Err(stop) => std::ops::ControlFlow::Break(stop),
                }
            },
        )
        .map_err(|failure| match failure {
            fsl_eval::simulation::NotSimulated::Stopped(stop) => {
                ReplayRefusal::Stopped(Box::new(stop))
            }
            fsl_eval::simulation::NotSimulated::Extent(
                fsl_semantics::family::ClassifyFailure::Stopped(stop),
            ) => fsl_replay_certificate_check::model_check::replay::stop_refusal(ctx, stop),
            _ => fault("behaviour-enumeration-is-simulated"),
        })?;
        match end {
            fsl_eval::simulation::model::BehavioursEnd::Exhausted => {}
            fsl_eval::simulation::model::BehavioursEnd::Broken(
                fsl_eval::temporal::ValuationStop::Letter(LetterStop::Incomplete(stop)),
            ) => {
                return Ok(BehaviourValuations {
                    traces,
                    end: BehaviourValuationEnd::Halted(stop),
                })
            }
            fsl_eval::simulation::model::BehavioursEnd::Stopped(stop) => {
                return Ok(BehaviourValuations {
                    traces,
                    end: BehaviourValuationEnd::Stopped(stop),
                })
            }
            fsl_eval::simulation::model::BehavioursEnd::Broken(
                fsl_eval::temporal::ValuationStop::Refused(
                    refusal @ fsl_eval::temporal::TemporalRefusal::PopulationRefused { .. },
                ),
            ) => return Err(ReplayRefusal::ObservedTemporalRefusal(refusal)),
            // A bound or cancellation reached while building a letter or a
            // value ends the enumeration as any other stop does, keeping the
            // completed valuations and the stop's own record.
            fsl_eval::simulation::model::BehavioursEnd::Broken(
                fsl_eval::temporal::ValuationStop::Refused(
                    fsl_eval::temporal::TemporalRefusal::NativeConstruction(outcome),
                )
                | fsl_eval::temporal::ValuationStop::Letter(
                    fsl_eval::temporal::LetterStop::NativeConstruction(outcome),
                ),
            ) => match *outcome {
                fsl_eval::simulation::model::ClauseOutcome::KernelStopped(stop) => {
                    return Ok(BehaviourValuations {
                        traces,
                        end: BehaviourValuationEnd::Halted(Box::new(stop)),
                    })
                }
                _ => return Err(fault("behaviour-valuation-reads-every-atom-and-activation")),
            },
            fsl_eval::simulation::model::BehavioursEnd::Broken(_) => {
                return Err(fault("behaviour-valuation-reads-every-atom-and-activation"))
            }
        }
    }
    Ok(BehaviourValuations {
        traces,
        end: BehaviourValuationEnd::Complete,
    })
}

/// Reconstruct a supplied finite protocol behaviour and evaluate its clause,
/// counting only the protocol transitions that contribute temporal distance.
///
/// # Errors
/// Returns an outer instancing or accounting error, or an inner replay
/// refusal for invalid binding, steps, or a supplied loop.
#[implements("FR-941-AC-4", "FR-941-AC-16", "FR-255-AC-69")]
pub fn evaluate_protocol_trace<M: MemoryModel>(
    system: &ProtocolSystem<'_, M>,
    payload: &TemporalCounterexample<ProtocolTransition>,
    clause: &CheckedTemporalClause,
    letters: &ClauseLetters<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<ProtocolTraceEnd, ReplayRefusal>, PolicyStateError> {
    if let Err(error) = refuse_closure_alphabet(payload) {
        return Ok(Err(error));
    }
    if payload.lasso.is_some() {
        return Ok(Err(fault("a-finite-behaviour-has-no-loop")));
    }
    let over = &clause.over().1;
    if let (Some(binding), ValueType::Reference(_)) = (payload.over_binding.as_ref(), over) {
        if !fsl_eval::simulation::model::ModelSystem::finite_replay_contains(
            system.model(),
            over,
            binding,
            ctx,
        )? {
            return Ok(Err(refused(ModelTraceRefusal::OverBinding)));
        }
    }
    // The reconstruction lease lives until the clause is evaluated.
    let mut storage = match prefix::protocol_storage(ctx.builder()) {
        Ok(storage) => storage,
        Err(stop) => return protocol_stop(stop),
    };
    let replay = replay_prefix_stopped(
        system,
        payload,
        &PROTOCOL_STEPS,
        prefix::protocol_initial,
        Some(&mut storage),
        ctx,
    );
    if let Some(stop) = system.model().finite_replay_stop() {
        return protocol_stop(prefix::ProtocolStop::Stopped(stop.clone()));
    }
    let positions = match replay {
        Err(refusal) => return Ok(Err(refusal)),
        Ok(Ok(positions)) => positions,
        Ok(Err(stop)) => return protocol_stop(stop),
    };
    let trace = TemporalTrace::Finite {
        len: position_of(positions.len()),
    };
    let mut replayed = match replayed_letters(system, payload, &positions, letters) {
        Ok(replayed) => replayed,
        Err(refusal) => return Ok(Err(refusal)),
    };
    let outcome = evaluate_with_enabledness(clause, trace, &mut replayed, ctx);
    drop(storage);
    Ok(Ok(ProtocolTraceEnd::Evaluated(Box::new(
        ProtocolTraceRun {
            outcome,
            undefined: replayed.undefined.take(),
            positions: positions.len(),
        },
    ))))
}

fn admitted_over(
    system: &ModelSystem<'_>,
    clause: &CheckedTemporalClause,
    binding: Option<&ModelInstance>,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    let over = &clause.over().1;
    let (Some(binding), ValueType::Reference(_)) = (binding, over) else {
        return Ok(());
    };
    let instances = claim_instances_for_replay(system, over, ctx)?;
    if instances.as_slice().contains(binding) {
        return Ok(());
    }
    Err(refused(ModelTraceRefusal::OverBinding))
}

/// The non-empty instance set a recorded replay binding must name.
///
/// An empty claim cannot validate a recorded object binding. Preserve the
/// engine's simulation refusal; report empty instancing as an invalid binding.
fn claim_instances_for_replay(
    system: &ModelSystem<'_>,
    over: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<ClaimInstances, ReplayRefusal> {
    system
        .claim_instances(over, ctx.bounds(), ctx.builder())
        .map_err(|refusal| match refusal {
            NoClaimInstances::NotSimulated(refusal) => ReplayRefusal::not_simulated(refusal),
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                refused(ModelTraceRefusal::OverBinding)
            }
        })
}

/// The end of a protocol replay a reconstruction stop gives: an expansion
/// stop settles the run, a value, storage or cancellation stop is carried.
fn protocol_stop(
    stop: prefix::ProtocolStop,
) -> Result<Result<ProtocolTraceEnd, ReplayRefusal>, PolicyStateError> {
    match stop {
        prefix::ProtocolStop::Expansion(stop) => Ok(Ok(ProtocolTraceEnd::Stopped(stop))),
        prefix::ProtocolStop::Stopped(stop) => Err(PolicyStateError::Stopped(stop)),
        prefix::ProtocolStop::Kernel(stop) => {
            match fsl_eval::simulation::ExpansionFailure::from_stop(stop) {
                fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                    Err(PolicyStateError::Stopped(record))
                }
                failure => Ok(Ok(ProtocolTraceEnd::Stopped(failure))),
            }
        }
    }
}

fn refused(refusal: ModelTraceRefusal) -> ReplayRefusal {
    ReplayRefusal::ModelTrace(Box::new(refusal))
}

fn fault(invariant: &'static str) -> ReplayRefusal {
    ReplayRefusal::Fault(InternalFault::new("replay-model-trace", invariant))
}

fn position_of(index: usize) -> u64 {
    u64::try_from(index).unwrap_or(u64::MAX)
}

fn refuse_closure_alphabet<T: fsl_eval::simulation::SubjectTransition>(
    payload: &TemporalCounterexample<T>,
) -> Result<(), ReplayRefusal> {
    if let Some(step) = payload.closure_stutters.first() {
        return Err(refused(ModelTraceRefusal::ClosureStutter {
            pointer: format!("{}/transition/type", step.site.pointer()),
            rule: ClosureRule::Alphabet,
        }));
    }
    Ok(())
}
