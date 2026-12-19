// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer evaluation of supplied model and protocol behaviours (FR-330, FR-931, FR-941).
//! Reconstruction and letter projection are independent of certificate replay.
//! The temporal evaluator remains the recorded S-6 shared service.

use crate::execute::ReplayRefusal;
use filament_checked::model::temporal::CheckedTemporalClause;
use filament_exact::{Meter, ScalarLimits, ValueType};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::model_subject::{ModelInstance, ModelLetters};
use fsl_eval::simulation::model::plan_ledger::PlanLedger;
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
/// and evaluate its clause with the supplied accounting limits.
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
    limits: ScalarLimits,
    cancel: &filament_exact::Cancel,
) -> Result<ModelTraceEnd, ReplayRefusal> {
    cancellation_checkpoint(Some(cancel))?;
    // FR-330's admit reads the closed native alphabet: no item selects
    // `stutter_closure` here, so a listed closure step is refused at its
    // `/transition/type` before any step runs (FSpec FR-364).
    refuse_closure_alphabet(payload)?;
    admitted_over(system, clause, payload.over_binding.as_ref())?;
    let positions = match replay_prefix_stopped(
        system, payload, &MODEL_STEPS, prefix::model_initial, None, Some(cancel),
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
                    cancellation_checkpoint(Some(cancel))?;
                    let expanded = expand(system, &last.state);
                    cancellation_checkpoint(Some(cancel))?;
                    if let Err(stop) = expanded? {
                        return Ok(ModelTraceEnd::Stopped(stop));
                    }
                }
            }
            let closed = close_loop(system, &positions, lasso.clone());
            cancellation_checkpoint(Some(cancel))?;
            closed?;
            let states = match loop_states_stopped(
                system, payload, &positions, lasso.clone(), cancel,
            )? {
                Ok(states) => states,
                Err(stop) => return Ok(ModelTraceEnd::Stopped(stop)),
            };
            if let Some(constraint) =
                unfair_constraint(system, &states, lasso.clone(), clause.fairness(), cancel)?
            {
                return Err(ReplayRefusal::UnfairLasso { constraint });
            }
            let letters = replayed_letters(system, payload, &positions, letters)?;
            letters.trace_of(lasso.clone(), false, positions.len())
        }
        None => TemporalTrace::Finite {
            len: position_of(positions.len()),
        },
    };
    let mut replayed = replayed_letters(system, payload, &positions, letters)?;
    cancellation_checkpoint(Some(cancel))?;
    let mut meter = Meter::new(limits).with_cancel(cancel.clone());
    let (outcome, decisive) = fsl_eval::temporal::evaluate_with_enabledness_decisive(
        clause,
        trace,
        &mut replayed,
        &mut meter,
    );
    if let Some(cause) = cancel.tripped() {
        return Err(ReplayRefusal::Cancelled(cause));
    }
    let observation = match (&decisive, payload.over_binding.as_ref()) {
        (Some(Ok(Some(atom))), Some(instance)) => {
            let state = usize::try_from(atom.position.index())
                .ok()
                .and_then(|index| positions.get(replayed.replayed_index(index)))
                .ok_or_else(|| fault("the-decisive-position-is-replayed"))?;
            letters
                .decisive_observation(instance, &system.atom_state(&state.state))
                .map_err(|_| fault("the-decisive-state-is-observed"))?
        }
        _ => None,
    };
    let bound_over = payload
        .over_binding
        .as_ref()
        .map(|instance| {
            letters
                .instance_reference(instance)
                .ok_or_else(|| fault("the-replayed-clause-binding-is-readable"))
        })
        .transpose()?;
    let terminal_state = positions
        .last()
        .ok_or_else(|| fault("a-replayed-final-state-exists"))?
        .state_key
        .clone();
    let undefined = replayed.undefined.take().and_then(|(position, locus)| {
        let at = usize::try_from(position).ok()?;
        let site = UndefinedSite {
            position,
            state_key: positions.get(at)?.state_key.clone(),
            locus,
            transition: None,
            time: None,
        };
        Some((payload.prefix.get(..at)?.to_vec(), site))
    });
    Ok(ModelTraceEnd::Evaluated(Box::new(ModelTraceRun {
        bound_over,
        terminal_state,
        call_failure: letters.take_call_failure(),
        use_failure: letters.take_use_failure(),
        outcome,
        decisive,
        observation,
        positions: positions.len(),
        undefined,
        meter,
    })))
}

fn cancellation_checkpoint(cancel: Option<&filament_exact::Cancel>) -> Result<(), ReplayRefusal> {
    match cancel.and_then(filament_exact::Cancel::cause) {
        Some(cause) => Err(ReplayRefusal::Cancelled(cause)),
        None => Ok(()),
    }
}

/// Read all bounded behaviours in instance order, retaining completed valuations
/// when the shared enumeration/evaluation meter or an expansion stops.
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
    limits: ScalarLimits,
) -> Result<BehaviourValuations, ReplayRefusal> {
    let mut meter = Meter::new(limits);
    let mut traces = Vec::new();
    for instance in instances {
        let end = fsl_eval::simulation::model::model_behaviours(
            system,
            max_steps,
            &mut meter,
            |states, transitions, meter| {
                let positions: Vec<Position> = states
                    .iter()
                    .map(|state| Position {
                        state: state.state.clone(),
                        state_key: state.key.clone(),
                    })
                    .collect();
                let prefix: Vec<fsl_replay_base::model_check::counterexample::ModelStep> =
                    transitions
                        .iter()
                        .zip(states.iter().skip(1))
                        .map(|(transition, post)| {
                            fsl_replay_base::model_check::counterexample::ModelStep {
                                transition: transition.clone(),
                                post_state: post.key.clone(),
                                delay: None,
                            }
                        })
                        .collect();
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
                match fsl_eval::temporal::letters_valuation(clause, &mut replayed, trace, meter) {
                    Ok(mut valuation) => {
                        // A meter stop inside the evaluator is an
                        // `Incomplete` activation, not a verdict: the
                        // work budget ended the enumeration there.
                        let stopped = valuation.activations.iter_mut().find_map(|(_, outcome)| {
                            let current = std::mem::replace(outcome, TemporalOutcome::Holds);
                            match current {
                                TemporalOutcome::Incomplete(incomplete) => {
                                    Some(LetterStop::Incomplete(incomplete))
                                }
                                TemporalOutcome::FamilyIncomplete(cause) => {
                                    Some(LetterStop::FamilyIncomplete(cause))
                                }
                                other => {
                                    *outcome = other;
                                    None
                                }
                            }
                        });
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
        .map_err(|_| fault("behaviour-enumeration-is-simulated"))?;
        match end {
            fsl_eval::simulation::model::BehavioursEnd::Exhausted => {}
            fsl_eval::simulation::model::BehavioursEnd::Meter(incomplete)
            | fsl_eval::simulation::model::BehavioursEnd::Broken(
                fsl_eval::temporal::ValuationStop::Letter(LetterStop::Incomplete(incomplete)),
            ) => {
                return Ok(BehaviourValuations {
                    traces,
                    end: BehaviourValuationEnd::Meter(incomplete),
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
    ledger: &PlanLedger,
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
            ledger,
        )? {
            return Ok(Err(refused(ModelTraceRefusal::OverBinding)));
        }
    }
    let replay = replay_prefix_stopped(
        system,
        payload,
        &PROTOCOL_STEPS,
        prefix::protocol_initial,
        Some(prefix::protocol_storage(ledger)),
        None,
    );
    if let Some(stop) = system.model().finite_replay_stop() {
        if let Some(cause) = ledger
            .meter()
            .cancel()
            .and_then(filament_exact::Cancel::cause)
        {
            return Err(PolicyStateError::Cancelled(cause));
        }
        return Err(PolicyStateError::Accounting(stop.clone()));
    }
    let positions = match replay {
        Err(refusal) => return Ok(Err(refusal)),
        Ok(Ok(positions)) => positions,
        Ok(Err(prefix::ProtocolStop::Reconstruction(stop))) => return Err(stop),
        Ok(Err(prefix::ProtocolStop::Expansion(stop))) => {
            return Ok(Ok(ProtocolTraceEnd::Stopped(stop)))
        }
        Ok(Err(prefix::ProtocolStop::Accounting(stop))) => {
            if let Some(cause) = ledger
                .meter()
                .cancel()
                .and_then(filament_exact::Cancel::cause)
            {
                return Err(PolicyStateError::Cancelled(cause));
            }
            return Err(PolicyStateError::Accounting(stop));
        }
    };
    let trace = TemporalTrace::Finite {
        len: position_of(positions.len()),
    };
    let mut replayed = match replayed_letters(system, payload, &positions, letters) {
        Ok(replayed) => replayed,
        Err(refusal) => return Ok(Err(refusal)),
    };
    // Reconstruction above can acquire the model ledger. Only the temporal
    // kernel and concrete ClauseLetters borrow it here. Atom, activation
    // and capture reads take this same mutable meter, and package occurrence
    // checks borrow the separate native-join budget.
    let outcome = evaluate_with_enabledness(clause, trace, &mut replayed, &mut ledger.meter());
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
) -> Result<(), ReplayRefusal> {
    let over = &clause.over().1;
    let (Some(binding), ValueType::Reference(_)) = (binding, over) else {
        return Ok(());
    };
    let instances = claim_instances_for_replay(system, over)?;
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
) -> Result<ClaimInstances, ReplayRefusal> {
    system
        .claim_instances(over)
        .map_err(|refusal| match refusal {
            NoClaimInstances::NotSimulated(refusal) => {
                refused(ModelTraceRefusal::NotSimulated(Box::new(refusal)))
            }
            NoClaimInstances::NoInitialState | NoClaimInstances::NoInstance => {
                refused(ModelTraceRefusal::OverBinding)
            }
        })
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
