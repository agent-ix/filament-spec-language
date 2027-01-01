// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent replay of a timed path ending at its first undefined read.

use super::*;
use filament_checked::model::probabilistic::Event;
use filament_semantic_value::bound::TimedInterval;
use fsl_eval::simulation::model::{TimedState, TimedSystem};

#[implements("FR-202-AC-24", "FR-202-AC-25", "FR-202-AC-26")]
#[allow(clippy::too_many_arguments)]
fn replay_first_undefined_race(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    current: &TimedState,
    binding: Option<&filament_exact::ObjectReference>,
    steps: &[ProbabilityWitnessStep],
    exact_limits: &ExactProbLimits,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, ProbabilityWitnessError> {
    let unknown = || {
        ProbabilityWitnessError::Build(Box::new(crate::ExactProbBuildIssue::RegionNotBuilt(
            fsl_eval::simulation::model::RegionCause::DelayWeightedFraction,
        )))
    };
    let mut fire_elapsed = meter.integer(0)?;
    let mut selected = None;
    for (position, step) in steps.iter().enumerate() {
        bounded::visit(meter, cancel)?;
        fire_elapsed = bounded::arithmetic(
            filament_exact::RationalArithmetic::Add(&fire_elapsed, &step.elapsed),
            meter,
            cancel,
        )?;
        check_bits(&fire_elapsed, exact_limits.max_rational_bits)?;
        if let Some(action) = step.action.as_ref() {
            if selected.is_some() || position + 1 != steps.len() {
                return Err(unknown());
            }
            selected = Some(action);
        } else if !matches!(
            step.choice,
            ProductAction::UnitDelay | ProductAction::PostState(_)
        ) {
            return Err(unknown());
        }
    }
    let selected = selected.ok_or_else(unknown)?;
    super::super::document::first_free_undefined_race(
        timed,
        claim,
        current,
        binding,
        &fire_elapsed,
        selected,
        limits,
        cancel,
        meter,
        storage,
    )
    .map_err(ProbabilityWitnessError::from)
}

pub(super) fn is_timed_key(key: &ProbabilityProductKey) -> bool {
    serde_json::from_slice::<serde_json::Value>(key.as_bytes())
        .ok()
        .and_then(|root| root.get(4)?.get(1)?.get(0)?.as_str().map(str::to_owned))
        .is_some_and(|tag| matches!(tag.as_str(), "digital" | "region" | "boundary-region"))
}

/// Replays a digital timed undefined path without consulting its probability
/// threshold. The path itself must have positive probability and end at the
/// exact pre-read state and clock valuation it reports.
#[implements("FR-202-AC-24", "FR-202-AC-25", "FR-202-AC-26")]
#[ix_trace_rs::string_edge]
pub(super) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilityUndefinedWitness,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let evidence = &witness.path;
    let [path] = evidence.paths.as_slice() else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if limits.max_witness_paths == 0 {
        return Err(ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
            value: 0,
        });
    }
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        if super::super::document::is_window_claim(claim) {
            // The window route keys its own monitor, accumulator and window clock:
            // the checker's rebuilt graph, not the untimed measure replay, vouches
            // for them.
            return Ok(
                match super::super::document::replay_window_undefined(
                    system,
                    claim,
                    witness,
                    limits,
                    cancel,
                    Some(meter),
                )? {
                    Some(mass) => ProbabilityWitnessReplay::Reproduced(Box::new(
                        ReproducedProbabilityWitness {
                            evidence: super::copy_evidence(evidence, system, meter)?,
                            mass: Some(mass),
                            undefined: Some(Box::new(super::copy_undefined(
                                witness, system, meter,
                            )?)),
                        },
                    )),
                    None => ProbabilityWitnessReplay::Parity,
                },
            );
        }
        let Ok(timed) = crate::probability_certificate::timed_subject(system, claim, meter)? else {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
        };
        let mut storage = 0;
        let workload = claim_workload(system, claim)?;
        let binding = super::claim_binding_with_meter(system, claim, meter)?;
        if binding.as_ref().map(|binding| &binding.reference) != evidence.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let activation = activation_instance(system, claim, evidence.instance.as_ref(), meter)?;
        let deterministic = deterministic_scheduler_rows(&evidence.scheduler)?;
        let scheduler = step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        let initial = timed.initial(&meter.ctx()).map_err(|stop| expansion(stop, meter))?;
        let [current] = initial.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        let model_initials = system.try_initial(&mut meter.ctx_mut())?;
        let [model_initial] = model_initials.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        let monitor = initial_monitor(claim, witness)?;
        let elapsed_quantile = elapsed_quantile_predicates(claim);
        let mut elapsed_phase = elapsed_quantile.map(|_| String::from("inactive"));
        let mut measure_started_at = None;
        if let Some((from, until, _)) = elapsed_quantile {
            if let Some((from, until)) = elapsed_truths(
                system,
                current.discrete(),
                from,
                until,
                binding.as_ref().map(|binding| &binding.reference),
                cancel,
                meter,
            )? {
                update_elapsed_phase(
                    elapsed_phase
                        .as_mut()
                        .ok_or(ProbabilityWitnessError::Refused)?,
                    &mut measure_started_at,
                    &from,
                    &until,
                    &meter.integer(0)?,
                    meter,
                )?;
            }
        } else {
            measure_started_at = measure_phase(&evidence.initial_key)
                .filter(|phase| *phase != "inactive")
                .map(|_| meter.integer(0))
                .transpose()?;
        }
        if !same_model_state(system, model_initial, &evidence.initial, meter)?
            || !same_model_state(system, current.discrete(), &evidence.initial, meter)?
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        if fsl_semantics::check::claim_bounded_measure(claim) && elapsed_quantile.is_none() {
            match replay_measure_control(system, claim, witness, limits, cancel, meter)? {
                ProbabilityWitnessReplay::Reproduced(_) => {}
                replay => {
                    return Ok(replay);
                }
            }
        }
        let mut guard = activation_reading(
            system,
            claim,
            activation,
            binding.as_ref().map(|binding| &binding.reference),
            current.discrete(),
            cancel,
            meter,
        )?;
        let mut activated = matches!(guard, PredicateReading::True);
        if !key_matches_timed_state(
            system,
            claim,
            activation.map(|reference| (reference, activated)),
            &evidence.initial_key,
            current,
            TimedWitnessPosition {
                tail: crate::DigitalTail::Running,
                monitor: elapsed_measure_monitor(elapsed_phase.as_deref())
                    .or_else(|| monitor.clone()),
                elapsed: meter.integer(0)?,
                measure_started_at: measure_started_at.as_ref(),
            },
            meter,
        )? {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        if path.steps.iter().any(|step| step.action.is_none()) {
            // The concrete time law alone does not prove a complete original
            // race: another original proposal can have a mandatory earlier window.
            // This first-race bridge uses the independent full Plan law and never
            // selects a completion from a future random draw or physical post.
            if !replay_first_undefined_race(
                &timed,
                claim,
                current,
                binding.as_ref().map(|binding| &binding.reference),
                &path.steps,
                limits,
                ProbabilityDocumentLimits::for_exact(limits),
                cancel,
                meter,
                &mut storage,
            )? {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
        }
        let mut current = current.clone();
        let monitor_phase = String::from("pending");
        let mut mass = meter.integer(1)?;
        let mut edges: usize = 0;
        let mut elapsed_total = meter.integer(0)?;
        let mut current_tail = crate::DigitalTail::Running;
        let mut seen_product = BTreeSet::new();
        let mut used = BTreeSet::new();
        bounded::admit_state(
            &evidence.initial_key,
            &mut seen_product,
            &mut storage,
            limits,
        )?;
        for (position, supplied) in path.steps.iter().enumerate() {
            bounded::visit(meter, cancel)?;
            // An undefined activation guard read is a stop locus (FR-875-AC-9): a
            // run does not continue past it.
            if matches!(guard, PredicateReading::Undefined { .. }) {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            let source_key = if position == 0 {
                &evidence.initial_key
            } else {
                &path.steps[position - 1].post_key
            };
            let timed_tie = validate_tied_step(system, source_key, &supplied.post_key, supplied)?;
            bounded::admit_state(source_key, &mut seen_product, &mut storage, limits)?;
            if workload.is_none() {
                match scheduler.get(source_key) {
                    Some(choice) if *choice == &supplied.choice => {}
                    Some(_) => return Err(ProbabilityWitnessError::Refused),
                    None if !timed_tie
                        && unique_deterministic_due_winner(
                            system,
                            &timed,
                            &current,
                            supplied,
                            &supplied.elapsed,
                            cancel,
                            meter,
                        )? => {}
                    None => return Err(ProbabilityWitnessError::Refused),
                }
            }
            if matches!(claim.scheduler(), ProbScheduler::Every) && !used.insert(source_key.clone())
            {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            let actual_source = position == 0
                || path.steps.get(position - 1).is_some_and(|previous| {
                    previous.action.is_some()
                        || matches!(previous.choice, ProductAction::IdleObserve)
                });
            // Claim predicates are read only once the instance has activated.
            if actual_source
                && activated
                && !source_claim_undecided(
                    &timed,
                    claim,
                    &current,
                    witness,
                    binding.as_ref().map(|binding| &binding.reference),
                    &Elapsed {
                        total: &elapsed_total,
                        measure_phase: elapsed_phase.as_deref(),
                    },
                    Checking { cancel, meter },
                )?
            {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            let delayed = timed
                .delay(&current, &supplied.elapsed, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop(stop, meter))?
                .ok_or_else(|| ProbabilityWitnessError::Refused)?;
            elapsed_total = bounded::arithmetic(
                filament_exact::RationalArithmetic::Add(&elapsed_total, &supplied.elapsed),
                meter,
                cancel,
            )?;
            check_bits(&elapsed_total, limits.max_rational_bits)?;
            if let (Some(phase), Some((_, _, window))) = (elapsed_phase.as_mut(), elapsed_quantile)
            {
                if let (true, Some(started)) = (phase == "active", measure_started_at.as_ref()) {
                    if meter.gt(&meter.sub(&elapsed_total, started)?, window)? {
                        *phase = String::from("censored");
                    }
                }
            }
            let without_operation = super::super::document::timed_prefix_without_operation(
                system,
                claim,
                current_tail,
                supplied,
            );
            let probability = if let Some(tail) = without_operation {
                if !same_model_state(system, delayed.discrete(), &supplied.post, meter)? {
                    return Err(ProbabilityWitnessError::Refused);
                }
                edges = edges
                    .checked_add(1)
                    .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
                if edges > limits.model.limits.max_transitions {
                    return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
                }
                current = delayed;
                current_tail = tail;
                meter.integer(1)?
            } else {
                let mut untimed_step = super::copy_step(supplied, system, meter)?;
                untimed_step.elapsed = meter.integer(0)?;
                let replayed = step::replay(
                    system,
                    delayed.discrete(),
                    workload,
                    &untimed_step,
                    limits,
                    meter,
                    &mut storage,
                    &mut edges,
                    cancel,
                    if timed_tie {
                        step::ActionRefusal::TimedDueEpisode
                    } else {
                        step::ActionRefusal::UnsupportedDraw
                    },
                    |_, _, _, _| Ok(Some(())),
                );
                let (probability, post, ()) = replayed?;
                if !crate::probability_certificate::positive(&probability)
                    || !same_model_state(system, &post, &supplied.post, meter)?
                {
                    return Err(ProbabilityWitnessError::Refused);
                }
                let transition = supplied
                    .transition
                    .as_ref()
                    .ok_or_else(|| ProbabilityWitnessError::Refused)?;
                let candidates = timed
                    .steps(&delayed, &mut meter.ctx_mut())
                    .map_err(|stop| timed_stop(stop, meter))?;
                let mut reached = None;
                for (guarded, next) in candidates {
                    if guarded.transition() == transition
                        && same_model_state(system, guarded.post(), &post, meter)?
                    {
                        if reached.is_some() {
                            return Err(ProbabilityWitnessError::Refused);
                        }
                        reached = Some(next);
                    }
                }
                current = reached.ok_or_else(|| ProbabilityWitnessError::Refused)?;
                current_tail = crate::DigitalTail::Running;
                probability
            };
            if !activated {
                guard = activation_reading(
                    system,
                    claim,
                    activation,
                    binding.as_ref().map(|binding| &binding.reference),
                    current.discrete(),
                    cancel,
                    meter,
                )?;
                activated = matches!(guard, PredicateReading::True);
            }
            bounded::admit_state(&supplied.post_key, &mut seen_product, &mut storage, limits)?;
            if matches!(claim.scheduler(), ProbScheduler::Every)
                && used.contains(&supplied.post_key)
            {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            if let Some((from, until, _)) = elapsed_quantile {
                if let Some((from, until)) = elapsed_truths(
                    system,
                    current.discrete(),
                    from,
                    until,
                    binding.as_ref().map(|binding| &binding.reference),
                    cancel,
                    meter,
                )? {
                    update_elapsed_phase(
                        elapsed_phase
                            .as_mut()
                            .ok_or(ProbabilityWitnessError::Refused)?,
                        &mut measure_started_at,
                        &from,
                        &until,
                        &elapsed_total,
                        meter,
                    )?;
                }
            }
            if !key_matches_timed_state(
                system,
                claim,
                activation.map(|reference| (reference, activated)),
                &supplied.post_key,
                &current,
                TimedWitnessPosition {
                    tail: current_tail,
                    monitor: elapsed_measure_monitor(elapsed_phase.as_deref())
                        .or_else(|| monitor.clone())
                        .map(|mut value| {
                            if elapsed_quantile.is_none() {
                                if let Some(phase) =
                                    value.as_array_mut().and_then(|parts| parts.get_mut(2))
                                {
                                    *phase = serde_json::Value::String(monitor_phase.clone());
                                }
                            }
                            value
                        }),
                    elapsed: meter.copy(&elapsed_total)?,
                    measure_started_at: measure_started_at.as_ref(),
                },
                meter,
            )? {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            mass = bounded::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&mass, &probability),
                meter,
                cancel,
            )?;
            check_bits(&mass, limits.max_rational_bits)?;
        }
        let expected_position = u64::try_from(path.steps.len()).unwrap_or(u64::MAX);
        let (raw, state_key) = system
            .state_key(
                current.discrete(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(crate::probability_certificate::state_key_error)?;
        let mut live_clocks = Vec::new();
        for (place, clock) in timed.places().iter().zip(current.clocks().values()) {
            if timed
                .live(place, current.discrete(), &meter.ctx())
                .map_err(|stop| expansion(stop, meter))?
            {
                live_clocks.push(clock);
            }
        }
        if expected_position != witness.evaluation.site.position
            || state_key != witness.evaluation.site.state_key
            || &witness.product_state
                != path
                    .steps
                    .last()
                    .map(|step| &step.post_key)
                    .unwrap_or(&evidence.initial_key)
            || !key_matches_timed_state(
                system,
                claim,
                activation.map(|reference| (reference, activated)),
                &witness.product_state,
                &current,
                TimedWitnessPosition {
                    tail: current_tail,
                    monitor: elapsed_measure_monitor(elapsed_phase.as_deref())
                        .or_else(|| monitor.clone())
                        .map(|mut value| {
                            if elapsed_quantile.is_none() {
                                if let Some(phase) =
                                    value.as_array_mut().and_then(|parts| parts.get_mut(2))
                                {
                                    *phase = serde_json::Value::String(monitor_phase.clone());
                                }
                            }
                            value
                        }),
                    elapsed: meter.copy(&elapsed_total)?,
                    measure_started_at: measure_started_at.as_ref(),
                },
                meter,
            )?
            || !locus_matches(&timed, claim, &current, witness, &guard, cancel, meter)?
            || !final_control_undecided(
                claim,
                witness,
                &elapsed_total,
                elapsed_phase.as_deref(),
                meter,
            )?
            || witness.evaluation.site.time.as_ref().is_none_or(|point| {
                point.stamp != elapsed_total || !point.clocks.iter().eq(live_clocks.iter().copied())
            })
        {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        if scheduler.keys().any(|key| !used.contains(*key)) {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        bounded::retain(raw.len(), &mut storage, limits)?;
        check_bits(&mass, limits.max_rational_bits)?;
        poll_cancel(cancel)?;
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness {
                evidence: super::copy_evidence(evidence, system, meter)?,
                mass: Some(mass),
                undefined: Some(Box::new(super::copy_undefined(witness, system, meter)?)),
            },
        )))
    })
}

/// Reconstruct the due race when a timed path has no scheduler row. A row is
/// unnecessary only when every enabled transition has one admissible discrete
/// delay atom and that atom gives the selected identity the unique minimum.
#[implements("FR-196-AC-30", "FR-202-AC-24", "FR-204-AC-31")]
fn unique_deterministic_due_winner(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    supplied: &ProbabilityWitnessStep,
    elapsed: &Rational,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    let Some(action) = supplied.action.as_ref() else {
        return Ok(false);
    };
    let ProductAction::Identity(choice) = &supplied.choice else {
        return Ok(false);
    };
    let Ok(selected) = crate::Schedule::of(system, action) else {
        return Ok(false);
    };
    if &selected != choice {
        return Ok(false);
    }
    let actions = match timed.actions(state.discrete(), &mut meter.ctx_mut()) {
        Ok(Ok(actions)) => actions,
        Ok(Err(_)) => return Ok(false),
        Err(stop) => {
            carried(stop, meter)?;
            return Ok(false);
        }
    };
    let windows = match timed.scheduled_windows(state, &mut meter.ctx_mut()) {
        Ok(windows) => windows,
        Err(stop) => {
            carried_timed(stop, meter)?;
            return Ok(false);
        }
    };
    let mut delays = std::collections::BTreeMap::<crate::Schedule, &Rational>::new();
    for window in &windows {
        let filament_checked::model::probabilistic::DelayDistribution::Discrete(support) = timed
            .delay_law(window)
            .ok_or(ProbabilityWitnessError::Refused)?
        else {
            return Ok(false);
        };
        let [(delay, weight)] = support.as_slice() else {
            return Ok(false);
        };
        if !crate::probability_certificate::positive(weight) {
            return Ok(false);
        }
        let mut admitted = false;
        for interval in &window.intervals {
            if meter.kernel(interval.contains(delay, &meter.ctx()))? {
                admitted = true;
                break;
            }
        }
        if !admitted {
            return Ok(false);
        }
        let transition = window.transition.transition();
        let mut matching = actions.iter().filter(|candidate| {
            candidate.draws.iter().any(|draw| {
                &draw.transition == transition
                    || draw
                        .successors
                        .iter()
                        .any(|(successor, _)| successor == transition)
            })
        });
        let Some(candidate) = matching.next() else {
            return Ok(false);
        };
        if matching.next().is_some() {
            return Ok(false);
        }
        let schedule = match crate::Schedule::of(system, &candidate.identity) {
            Ok(schedule) => schedule,
            Err(_) => return Ok(false),
        };
        if delays
            .insert(schedule, delay)
            .is_some_and(|previous| previous != delay)
        {
            return Ok(false);
        }
    }
    let mut earliest: Option<&Rational> = None;
    for &delay in delays.values() {
        let earlier = match earliest {
            None => true,
            Some(current) => meter.lt(delay, current)?,
        };
        if earlier {
            earliest = Some(delay);
        }
    }
    let Some(earliest) = earliest else {
        return Ok(false);
    };
    let mut earliest_schedules = delays
        .iter()
        .filter(|(_, delay)| **delay == earliest)
        .map(|(schedule, _)| schedule);
    Ok(earliest_schedules.next() == Some(&selected)
        && earliest_schedules.next().is_none()
        && earliest == elapsed)
}

/// A kernel stop inside an expansion refusal is carried as the error; a
/// refusal alone is `Ok`, for the caller to read as its own answer.
fn carried(
    stop: fsl_eval::simulation::ExpansionFailure,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityWitnessError> {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            Err(meter.stop_record_error(record).into())
        }
        fsl_eval::simulation::ExpansionFailure::Allocation { .. }
        | fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => Ok(()),
    }
}

/// [`carried`] for a timed stop: an expansion's kernel stop or a predicate's
/// kernel stop is the error.
fn carried_timed(
    stop: fsl_eval::simulation::model::TimedStop,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityWitnessError> {
    match stop {
        fsl_eval::simulation::model::TimedStop::Expansion(stop) => carried(stop, meter),
        fsl_eval::simulation::model::TimedStop::PredicateStopped(stop) => {
            Err(meter.stop_error(stop).into())
        }
        _ => Ok(()),
    }
}

/// A timed stop as the replay's error: a kernel stop is carried, any other
/// stop refuses the witness.
fn timed_stop(
    stop: fsl_eval::simulation::model::TimedStop,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match carried_timed(stop, meter) {
        Err(error) => error,
        Ok(()) => ProbabilityWitnessError::Refused,
    }
}

/// A kernel stop as the replay's error: a semantic refusal refuses the
/// witness, and a bound stop keeps its record.
fn refused_or_stop(
    stop: filament_exact::Stop,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match stop {
        filament_exact::Stop::Semantic(_) => ProbabilityWitnessError::Refused,
        stop => meter.stop_error(stop).into(),
    }
}

/// An expansion stop as the replay's error: a kernel stop is carried, a
/// refusal refuses the witness.
fn expansion_refused(
    stop: fsl_eval::simulation::ExpansionFailure,
    meter: &ProbabilityCheck<'_>,
) -> ProbabilityWitnessError {
    match carried(stop, meter) {
        Err(error) => error,
        Ok(()) => ProbabilityWitnessError::Refused,
    }
}

/// The `on each` object the witness names, when the claim is `on each`; an
/// origin claim names none. An object the claim does not range over is refused.
#[implements("FR-203-AC-33", "FR-875-AC-9", "FR-875-AC-10")]
fn activation_instance<'a>(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    named: Option<&'a filament_exact::ObjectReference>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<&'a filament_exact::ObjectReference>, ProbabilityWitnessError> {
    match (claim.activation().value_type(), named) {
        (None, None) => Ok(None),
        (Some(value_type), Some(named)) => {
            let filament_exact::ValueType::Reference(object) = value_type else {
                return Err(ProbabilityWitnessError::Refused);
            };
            let instances = system
                .claim_instances(value_type, meter.bounds(), meter.storage())
                .map_err(|refusal| match refusal {
                    fsl_eval::simulation::model::NoClaimInstances::NotSimulated(error) => {
                        ProbabilityWitnessError::from(
                            crate::probability_certificate::instance_graph_error(error),
                        )
                    }
                    _ => ProbabilityWitnessError::Refused,
                })?;
            for instance in instances.as_slice() {
                let written = system
                    .written_reference(object.clone(), instance, meter.bounds(), meter.storage())
                    .map_err(|stop| meter.stop_record_error(stop))?;
                if written.as_ref() == Ok(named) {
                    return Ok(Some(named));
                }
            }
            Err(ProbabilityWitnessError::Refused)
        }
        (None, Some(_)) | (Some(_), None) => Err(ProbabilityWitnessError::Refused),
    }
}

/// The `on each` guard's reading at `state` for `instance`. An origin claim and
/// an unguarded `on each` claim are always active, so read `True`.
#[implements("FR-203-AC-33", "FR-875-AC-9", "FR-875-AC-10")]
fn activation_reading(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    instance: Option<&filament_exact::ObjectReference>,
    over: Option<&filament_exact::ObjectReference>,
    state: &fsl_eval::simulation::model::ModelSimState,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<PredicateReading, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    let (Some(instance), Some(guard)) = (instance, claim.activation().guard()) else {
        return Ok(PredicateReading::True);
    };
    let mut readings = system
        .state_predicates_bound(
            state,
            &[(
                guard,
                over,
                vec![filament_exact::Value::Reference(instance.clone())],
            )],
            &mut meter.ctx_mut(),
        )
        .map_err(|stop| expansion_refused(stop, meter))?;
    match (readings.pop(), readings.is_empty()) {
        (Some(PredicateReading::Refused(_)) | None, _) | (Some(_), false) => {
            Err(ProbabilityWitnessError::Refused)
        }
        (Some(reading), true) => Ok(reading),
    }
}

/// Read the FR-920 pending member when it names the identities left in one
/// timed due episode. The list is canonical and contains only complete
/// schedule triples.
fn tied_pending_members(
    value: Option<&serde_json::Value>,
) -> Result<Option<Vec<Vec<u8>>>, ProbabilityWitnessError> {
    let Some(value) = value else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if value.is_null() {
        return Ok(None);
    }
    let Some(parts) = value.as_array() else {
        return Err(ProbabilityWitnessError::Refused);
    };
    let [tag, members] = parts.as_slice() else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if tag.as_str() != Some("tied") {
        return Ok(None);
    }
    let members = members.as_array().ok_or(ProbabilityWitnessError::Refused)?;
    if members.is_empty() {
        return Err(ProbabilityWitnessError::Refused);
    }
    let mut schedules = Vec::with_capacity(members.len());
    for member in members {
        let bytes = serde_json::to_vec(member).map_err(|_| ProbabilityWitnessError::Refused)?;
        let schedule = crate::Schedule::read_canonical(&bytes)
            .map_err(|_| ProbabilityWitnessError::Refused)?;
        schedules.push(schedule.as_bytes().to_vec());
    }
    if schedules.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(ProbabilityWitnessError::Refused);
    }
    Ok(Some(schedules))
}

/// Validate the pending-tie key transition. The opening hop may carry an
/// outer representative in `choice`; subsequent hops name their selected
/// member directly.
#[implements("FR-202-AC-24", "FR-202-AC-26")]
fn validate_tied_step(
    system: &ModelSystem<'_>,
    source_key: &ProbabilityProductKey,
    post_key: &ProbabilityProductKey,
    step: &ProbabilityWitnessStep,
) -> Result<bool, ProbabilityWitnessError> {
    let source: serde_json::Value = serde_json::from_slice(source_key.as_bytes())
        .map_err(|_| ProbabilityWitnessError::Refused)?;
    let post: serde_json::Value = serde_json::from_slice(post_key.as_bytes())
        .map_err(|_| ProbabilityWitnessError::Refused)?;
    let source_pending = tied_pending_members(source.get(7))?;
    let post_pending = tied_pending_members(post.get(7))?;
    let (Some(action), ProductAction::Identity(choice)) = (&step.action, &step.choice) else {
        if source_pending.is_some() || post_pending.is_some() {
            return Err(ProbabilityWitnessError::Refused);
        }
        return Ok(false);
    };
    let selected = crate::Schedule::of(system, action)
        .map_err(|_| ProbabilityWitnessError::Refused)?
        .as_bytes()
        .to_vec();
    let chosen = choice.as_bytes().to_vec();

    match (source_pending, post_pending) {
        (None, None) => {
            if selected != chosen {
                return Err(ProbabilityWitnessError::Refused);
            }
            Ok(false)
        }
        (None, Some(remaining)) => {
            if remaining.contains(&selected) || (selected != chosen && !remaining.contains(&chosen))
            {
                return Err(ProbabilityWitnessError::Refused);
            }
            Ok(true)
        }
        (Some(remaining), post_remaining) => {
            if chosen != selected {
                return Err(ProbabilityWitnessError::Refused);
            }
            let Some(selected_at) = remaining.iter().position(|member| member == &selected) else {
                return Err(ProbabilityWitnessError::Refused);
            };
            let mut expected = remaining;
            expected.remove(selected_at);
            let expected_after = if expected.is_empty() {
                None
            } else {
                Some(expected)
            };
            if expected_after != post_remaining {
                return Err(ProbabilityWitnessError::Refused);
            }
            Ok(true)
        }
    }
}

/// Whether the witness names the stop locus the replayed run reaches.
#[implements("FR-875-AC-9")]
fn locus_matches(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    state: &TimedState,
    witness: &ProbabilityUndefinedWitness,
    guard: &PredicateReading,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    stop_locus(
        guard,
        matches!(
            witness.evaluation.site.locus,
            crate::UndefinedLocus::Activation
        ),
        &witness.evaluation.cause,
        || undefined_read_matches(timed, claim, state, witness, cancel, meter),
    )
}

/// The stop locus is an undefined activation guard while the instance waits
/// (FR-875-AC-9), and the claim predicate's own undefined read once it has
/// activated; naming the other one is wrong. `claim_read` decides the second.
#[implements("FR-875-AC-9")]
fn stop_locus(
    guard: &PredicateReading,
    names_activation: bool,
    cause: &fsl_eval::temporal::UndefinedCause,
    claim_read: impl FnOnce() -> Result<bool, ProbabilityWitnessError>,
) -> Result<bool, ProbabilityWitnessError> {
    match guard {
        PredicateReading::True if !names_activation => claim_read(),
        PredicateReading::Undefined {
            cause: undefined, ..
        } => Ok(names_activation && undefined == cause),
        PredicateReading::True | PredicateReading::False | PredicateReading::Refused(_) => {
            Ok(false)
        }
    }
}

fn final_control_undecided(
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilityUndefinedWitness,
    elapsed: &Rational,
    measure_phase: Option<&str>,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    if let Some((_, _, _, interval)) = timed_formula(claim, witness)? {
        return Ok(
            before_lower(elapsed, interval, meter)? || current_time(elapsed, interval, meter)?
        );
    }
    if elapsed_quantile_predicates(claim).is_some() {
        return Ok(matches!(measure_phase, Some("inactive" | "active")));
    }
    Ok(true)
}

/// Recompute the monitor and accumulator with the checked measure replay,
/// replacing only the timed model envelope with the same discrete state key.
/// The timed replay below independently checks clocks, deadlines and elapsed
/// values at every supplied position.
fn replay_measure_control(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilityUndefinedWitness,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let mut untimed = super::copy_undefined(witness, system, meter)?;
    untimed.path.initial_key = untimed_key(
        system,
        &witness.path.initial_key,
        &witness.path.initial,
        meter,
    )?;
    for (target, source) in untimed
        .path
        .paths
        .iter_mut()
        .flat_map(|path| path.steps.iter_mut())
        .zip(witness.path.paths.iter().flat_map(|path| path.steps.iter()))
    {
        target.elapsed = meter.integer(0)?;
        target.post_key = untimed_key(system, &source.post_key, &source.post, meter)?;
    }
    let final_state = witness
        .path
        .paths
        .first()
        .and_then(|path| path.steps.last())
        .map(|step| &step.post)
        .unwrap_or(&witness.path.initial);
    untimed.product_state = untimed_key(system, &witness.product_state, final_state, meter)?;
    untimed.evaluation.site.time = None;
    super::measure::replay_undefined(system, claim, &untimed, limits, cancel, Some(meter))
}

fn untimed_key(
    system: &ModelSystem<'_>,
    timed_key: &ProbabilityProductKey,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityWitnessError> {
    let mut root: serde_json::Value = serde_json::from_slice(timed_key.as_bytes())
        .map_err(|_| ProbabilityWitnessError::Refused)?;
    let (raw, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(crate::probability_certificate::state_key_error)?;
    root[4] = serde_json::from_slice(&raw).map_err(|_| ProbabilityWitnessError::Refused)?;
    Ok(ProbabilityProductKey::from_canonical_bytes(
        serde_json::to_vec(&root).map_err(|_| ProbabilityWitnessError::Refused)?,
    ))
}

/// The time accumulated before one read.
struct Elapsed<'a> {
    total: &'a Rational,
    /// The elapsed measure's phase, for a measure over elapsed time.
    measure_phase: Option<&'a str>,
}

/// The caller's cancellation handle and the check that meters the work.
struct Checking<'a, 'c> {
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
}

#[implements("FR-202-AC-24", "FR-202-AC-26", "FR-196-AC-30")]
fn source_claim_undecided(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    state: &TimedState,
    witness: &ProbabilityUndefinedWitness,
    binding: Option<&filament_exact::ObjectReference>,
    elapsed: &Elapsed<'_>,
    checking: Checking<'_, '_>,
) -> Result<bool, ProbabilityWitnessError> {
    let Checking { cancel, meter } = checking;
    if fsl_semantics::check::claim_bounded_measure(claim) {
        if elapsed_quantile_predicates(claim).is_none() {
            // `measure::replay_undefined` independently replays the exact control
            // and accumulator for this pre-read state.
            return Ok(true);
        }
        return Ok(matches!(elapsed.measure_phase, Some("inactive" | "active")));
    }
    if let Some((first, second, operator, interval)) = timed_formula(claim, witness)? {
        let elapsed = elapsed.total;
        if before_lower(elapsed, interval, meter)? {
            return Ok(true);
        }
        if !current_time(elapsed, interval, meter)? {
            return Ok(false);
        }
        return match operator {
            TimedOperator::Unary(operator) => {
                let holds = read_bool(
                    timed,
                    state,
                    first.ok_or(ProbabilityWitnessError::Refused)?,
                    binding,
                    cancel,
                    meter,
                )?;
                Ok(match operator {
                    filament_checked::model::temporal::UnaryTemporal::Eventually => !holds,
                    filament_checked::model::temporal::UnaryTemporal::Always => holds,
                    _ => false,
                })
            }
            TimedOperator::Until => {
                let from = read_bool(
                    timed,
                    state,
                    first.ok_or(ProbabilityWitnessError::Refused)?,
                    binding,
                    cancel,
                    meter,
                )?;
                let until = read_bool(
                    timed,
                    state,
                    second.ok_or(ProbabilityWitnessError::Refused)?,
                    binding,
                    cancel,
                    meter,
                )?;
                Ok(from && !until)
            }
        };
    }
    Ok(match &claim.form() {
        ProbForm::Reach {
            target: ReachTarget::Eventually(predicate),
            ..
        } => !read_bool(timed, state, predicate, binding, cancel, meter)?,
        ProbForm::Reach {
            target: ReachTarget::Always(predicate),
            ..
        } => read_bool(timed, state, predicate, binding, cancel, meter)?,
        ProbForm::Reach {
            target: ReachTarget::Until(from, until),
            ..
        } => {
            let holds_from = read_bool(timed, state, from, binding, cancel, meter)?;
            let holds_until = read_bool(timed, state, until, binding, cancel, meter)?;
            holds_from && !holds_until
        }
        ProbForm::ExpectedReward { until, .. } | ProbForm::MeanTime { until, .. } => {
            !read_bool(timed, state, until, binding, cancel, meter)?
        }
        ProbForm::LongRunFraction { predicate, .. } => {
            let _ = read_bool(timed, state, predicate, binding, cancel, meter)?;
            true
        }
        _ => false,
    })
}

#[implements("FR-202-AC-24", "FR-202-AC-26", "FR-196-AC-30")]
fn read_bool(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    match read_predicate(timed, state, predicate, binding, cancel, meter)? {
        PredicateReading::True => Ok(true),
        PredicateReading::False => Ok(false),
        PredicateReading::Undefined { .. } => Err(ProbabilityWitnessError::Refused),
        PredicateReading::Refused(outcome) => Err(ProbabilityWitnessError::Build(Box::new(
            crate::ExactProbBuildIssue::PredicateShared(outcome),
        ))),
    }
}

#[implements("FR-202-AC-24", "FR-202-AC-26", "FR-196-AC-30")]
fn read_predicate(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<PredicateReading, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    let mut readings = timed
        .claim_readings_bound(
            state,
            &[(predicate, binding, Vec::new())],
            &mut meter.ctx_mut(),
        )
        .map_err(|stop| match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                ProbabilityWitnessError::from(meter.stop_record_error(record))
            }
            stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::Fault(_)
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => ProbabilityWitnessError::Build(
                Box::new(crate::ExactProbBuildIssue::Expansion(stop)),
            ),
        })?;
    let reading = readings.pop().ok_or(ProbabilityWitnessError::Refused)?;
    Ok(meter.kernel(reading.at(state.clocks(), &meter.ctx()))?)
}

fn initial_monitor(
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilityUndefinedWitness,
) -> Result<Option<serde_json::Value>, ProbabilityWitnessError> {
    Ok(timed_formula(claim, witness)?.map(|(_, _, operator, _)| {
        serde_json::json!([
            "deadline",
            match operator {
                TimedOperator::Unary(
                    filament_checked::model::temporal::UnaryTemporal::Eventually,
                ) => "eventually",
                TimedOperator::Unary(filament_checked::model::temporal::UnaryTemporal::Always) =>
                    "always",
                TimedOperator::Until => "until",
                _ => "unsupported",
            },
            "pending"
        ])
    }))
}

#[derive(Clone, Copy)]
enum TimedOperator {
    Unary(filament_checked::model::temporal::UnaryTemporal),
    Until,
}

/// A timed formula's operands, operator and interval.
type TimedFormula<'a> = (
    Option<&'a filament_checked::model::probabilistic::CheckedPredicate>,
    Option<&'a filament_checked::model::probabilistic::CheckedPredicate>,
    TimedOperator,
    &'a TimedInterval,
);

fn timed_formula<'a>(
    claim: &'a CheckedProbabilisticClaim,
    witness: &ProbabilityUndefinedWitness,
) -> Result<Option<TimedFormula<'a>>, ProbabilityWitnessError> {
    let ProbForm::Probability {
        event:
            Event::Formula {
                formula,
                timed_horizon: Some(_),
                ..
            },
        ..
    } = &claim.form()
    else {
        return Ok(None);
    };
    let root = formula.formula().root();
    let Some(crate::UndefinedLocus::Atom(atom)) = Some(&witness.evaluation.site.locus) else {
        return Err(ProbabilityWitnessError::Refused);
    };
    match formula.formula().nodes().get(root.index()) {
        Some(filament_checked::model::temporal::FormulaNode::Unary {
            operator:
                operator @ (filament_checked::model::temporal::UnaryTemporal::Eventually
                | filament_checked::model::temporal::UnaryTemporal::Always),
            interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
            operand,
        }) if atom == operand
            && matches!(
                formula.formula().nodes().get(operand.index()),
                Some(filament_checked::model::temporal::FormulaNode::Holds)
            ) =>
        {
            let predicate = formula
                .condition(operand.index())
                .ok_or(ProbabilityWitnessError::Refused)?;
            Ok(Some((
                Some(predicate),
                None,
                TimedOperator::Unary(*operator),
                interval,
            )))
        }
        Some(filament_checked::model::temporal::FormulaNode::Binary {
            operator: filament_checked::model::temporal::BinaryTemporal::Until,
            interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
            left,
            right,
        }) if (atom == left || atom == right)
            && matches!(
                formula.formula().nodes().get(left.index()),
                Some(filament_checked::model::temporal::FormulaNode::Holds)
            )
            && matches!(
                formula.formula().nodes().get(right.index()),
                Some(filament_checked::model::temporal::FormulaNode::Holds)
            ) =>
        {
            let from = formula
                .condition(left.index())
                .ok_or(ProbabilityWitnessError::Refused)?;
            let until = formula
                .condition(right.index())
                .ok_or(ProbabilityWitnessError::Refused)?;
            Ok(Some((
                Some(from),
                Some(until),
                TimedOperator::Until,
                interval,
            )))
        }
        _ => Err(ProbabilityWitnessError::Refused),
    }
}

fn current_time(
    elapsed: &Rational,
    interval: &TimedInterval,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    Ok(meter.kernel(interval.contains(elapsed, meter.bounds(), meter.storage()))?)
}

fn formula_timed_interval(claim: &CheckedProbabilisticClaim) -> Option<&TimedInterval> {
    let ProbForm::Probability {
        event:
            Event::Formula {
                formula,
                timed_horizon: Some(_),
                ..
            },
        ..
    } = &claim.form()
    else {
        return None;
    };
    let root = formula.formula().root();
    match formula.formula().nodes().get(root.index())? {
        filament_checked::model::temporal::FormulaNode::Unary {
            interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
            ..
        }
        | filament_checked::model::temporal::FormulaNode::Binary {
            interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
            ..
        } => Some(interval),
        _ => None,
    }
}

#[ix_trace_rs::string_edge]
fn measure_phase(key: &ProbabilityProductKey) -> Option<String> {
    let root: serde_json::Value = serde_json::from_slice(key.as_bytes()).ok()?;
    let monitor = root.get(5)?.as_array()?;
    (monitor.first()?.as_str()? == "measure")
        .then(|| monitor.get(2)?.as_str().map(str::to_owned))
        .flatten()
}

fn elapsed_quantile_predicates(
    claim: &CheckedProbabilisticClaim,
) -> Option<(
    &filament_checked::model::probabilistic::CheckedPredicate,
    &filament_checked::model::probabilistic::CheckedPredicate,
    &Rational,
)> {
    match &claim.form() {
        ProbForm::Quantile {
            measure:
                filament_checked::model::probabilistic::BoundedMeasure::Elapsed {
                    from,
                    until,
                    within,
                    ..
                },
            ..
        } => Some((from.as_ref(), until.as_ref(), within)),
        _ => None,
    }
}

fn elapsed_measure_monitor(phase: Option<&str>) -> Option<serde_json::Value> {
    phase.map(|phase| serde_json::json!(["measure", null, phase]))
}

#[implements("FR-202-AC-24")]
fn elapsed_truths(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    from: &filament_checked::model::probabilistic::CheckedPredicate,
    until: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(bool, bool)>, ProbabilityWitnessError> {
    let readings = elapsed_readings(
        system.state_predicates(
            state,
            &[(from, binding), (until, binding)],
            &mut meter.ctx_mut(),
        ),
        cancel,
        meter,
    )?;
    match readings.as_slice() {
        [PredicateReading::True, PredicateReading::True] => Ok(Some((true, true))),
        [PredicateReading::True, PredicateReading::False] => Ok(Some((true, false))),
        [PredicateReading::False, PredicateReading::True] => Ok(Some((false, true))),
        [PredicateReading::False, PredicateReading::False] => Ok(Some((false, false))),
        [PredicateReading::Undefined { .. }, _] | [_, PredicateReading::Undefined { .. }] => {
            Ok(None)
        }
        [PredicateReading::Refused(_), _] | [_, PredicateReading::Refused(_)] => {
            Err(ProbabilityWitnessError::Refused)
        }
        _ => Err(ProbabilityWitnessError::Refused),
    }
}

#[implements("FR-202-AC-24")]
fn elapsed_readings(
    readings: Result<Vec<PredicateReading>, fsl_eval::simulation::ExpansionFailure>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<PredicateReading>, ProbabilityWitnessError> {
    readings.map_err(|stop| cancelled_expansion(stop, cancel, meter))
}

#[ix_trace_rs::string_edge]
fn update_elapsed_phase(
    phase: &mut String,
    started_at: &mut Option<Rational>,
    from: &bool,
    until: &bool,
    elapsed: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityWitnessError> {
    match phase.as_str() {
        "inactive" if *from => {
            *started_at = Some(meter.copy(elapsed)?);
            *phase = if *until { "complete" } else { "active" }.to_owned();
        }
        "active" if *until => *phase = String::from("complete"),
        _ => {}
    }
    Ok(())
}

fn measure_window(claim: &CheckedProbabilisticClaim) -> Option<&Rational> {
    match &claim.form() {
        ProbForm::Quantile {
            measure: filament_checked::model::probabilistic::BoundedMeasure::Elapsed { within, .. },
            ..
        } => Some(within),
        ProbForm::MeanOfFraction { fraction, .. } => fraction.timed_window(),
        _ => None,
    }
}

fn same_model_state(
    system: &ModelSystem<'_>,
    left: &ModelSimState,
    right: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    Ok(system
        .state_key(
            left,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(crate::probability_certificate::state_key_error)?
        .0
        == system
            .state_key(
                right,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &meter.ctx(),
            )
            .map_err(crate::probability_certificate::state_key_error)?
            .0)
}

struct TimedWitnessPosition<'a> {
    tail: crate::DigitalTail,
    monitor: Option<serde_json::Value>,
    elapsed: Rational,
    measure_started_at: Option<&'a Rational>,
}

#[implements("FR-202-AC-24", "FR-202-AC-26")]
#[ix_trace_rs::string_edge]
fn key_matches_timed_state(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    activation: Option<(&filament_exact::ObjectReference, bool)>,
    key: &ProbabilityProductKey,
    state: &TimedState,
    position: TimedWitnessPosition<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    let TimedWitnessPosition {
        tail,
        monitor,
        elapsed,
        measure_started_at,
    } = position;
    let root: serde_json::Value =
        serde_json::from_slice(key.as_bytes()).map_err(|_| ProbabilityWitnessError::Refused)?;
    let (raw, _) = system
        .state_key(
            state.discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map_err(crate::probability_certificate::state_key_error)?;
    let discrete: serde_json::Value =
        serde_json::from_slice(&raw).map_err(|_| ProbabilityWitnessError::Refused)?;
    let Ok(timed) = crate::probability_certificate::timed_subject(system, claim, meter)? else {
        return Err(ProbabilityWitnessError::Refused);
    };
    let unit = serde_json::json!([
        "declared",
        fsl_foundation::node_wire::node_key_to_json(
            timed.source().unit_node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| refused_or_stop(stop, meter))?
    ]);
    let binding = super::claim_binding_with_meter(system, claim, meter)?
        .map(|binding| {
            let text = fsl_eval::simulation::model::reference_canonical_text(&binding.reference)
                .map_err(|_| ProbabilityWitnessError::Refused)?;
            serde_json::from_str::<serde_json::Value>(&text)
                .map_err(|_| ProbabilityWitnessError::Refused)
        })
        .transpose()?
        .unwrap_or(serde_json::Value::Null);
    let (activation_key, activation_phase) = match activation {
        Some((reference, active)) => super::super::document::activation_members(
            reference,
            if active {
                crate::ActivationPhase::Active
            } else {
                crate::ActivationPhase::Waiting
            },
        )
        .map_err(|_| ProbabilityWitnessError::Refused)?,
        None => (serde_json::Value::Null, serde_json::Value::Null),
    };
    let elapsed_measure = elapsed_quantile_predicates(claim).is_some();
    let _ = tied_pending_members(root.get(7))?;
    let mismatches = [
        (
            "version",
            root.get(0).and_then(serde_json::Value::as_str)
                != Some("filament.probability-product-key/v1"),
        ),
        ("binding", root.get(1) != Some(&binding)),
        ("activation key", root.get(2) != Some(&activation_key)),
        ("activation phase", root.get(3) != Some(&activation_phase)),
        (
            "discrete state",
            root.get(4)
                .and_then(|model| model.get(1))
                .and_then(|timed| timed.get(1))
                != Some(&discrete),
        ),
        (
            "unit",
            root.get(4)
                .and_then(|model| model.get(1))
                .and_then(|timed| timed.get(2))
                != Some(&unit),
        ),
        (
            "monitor",
            (!fsl_semantics::check::claim_bounded_measure(claim) || elapsed_measure)
                && root.get(5) != Some(&monitor.unwrap_or(serde_json::Value::Null)),
        ),
        (
            "accumulators",
            (!fsl_semantics::check::claim_bounded_measure(claim) || elapsed_measure)
                && root.get(6).is_none_or(|value| !value.is_null()),
        ),
        (
            "tail",
            root.get(4)
                .and_then(|model| model.get(1))
                .and_then(|timed| timed.get(6))
                .and_then(serde_json::Value::as_str)
                != Some(tail.tag()),
        ),
    ];
    if mismatches.iter().any(|(_, mismatch)| *mismatch) {
        return Ok(false);
    }
    if let Some(clocks) =
        crate::probability_certificate::digital_key_clocks(system, claim, key, meter)?
    {
        if clocks.values() != state.clocks().values() {
            return Ok(false);
        }
    } else if !region_clocks_match(system, claim, state, &root, meter)? {
        return Ok(false);
    }
    let model = root.get(4).and_then(|model| model.get(1));
    let deadline = model.and_then(|timed| timed.get(5));
    let Some(deadline) = deadline else {
        return Ok(false);
    };
    if deadline.is_null() {
        return Ok(measure_window(claim).is_none());
    }
    let scale = model
        .and_then(|timed| timed.get(3))
        .and_then(serde_json::Value::as_str)
        .and_then(|scale| scale.parse::<u64>().ok())
        .ok_or(ProbabilityWitnessError::Refused)?;
    if let Some(interval) = formula_timed_interval(claim) {
        let upper = interval.upper().ok_or(ProbabilityWitnessError::Refused)?;
        let Some(expected_limit) = scaled_integer(upper, scale, meter)? else {
            return Ok(false);
        };
        if deadline.get(1).and_then(serde_json::Value::as_str) != Some(expected_limit.as_str()) {
            return Ok(false);
        }
    }
    if deadline.get(0).and_then(serde_json::Value::as_str) == Some("elapsed") {
        let Some(window) = measure_window(claim) else {
            return Ok(false);
        };
        let Some(expected_window) = scaled_integer(window, scale, meter)? else {
            return Ok(false);
        };
        if deadline.get(1).and_then(serde_json::Value::as_str) != Some(expected_window.as_str()) {
            return Ok(false);
        }
        let phase = measure_phase(key).ok_or(ProbabilityWitnessError::Refused)?;
        let encoded = deadline.get(2).ok_or(ProbabilityWitnessError::Refused)?;
        if phase == "inactive" {
            return Ok(encoded.is_null());
        }
        let Some(started) = measure_started_at else {
            return Ok(false);
        };
        let Some(ticks) = scaled_integer(&meter.sub(&elapsed, started)?, scale, meter)? else {
            return Ok(false);
        };
        let cap = expected_window
            .parse::<u64>()
            .ok()
            .and_then(|window| window.checked_add(1))
            .ok_or(ProbabilityWitnessError::Refused)?;
        let expected = ticks.parse::<u64>().ok().map(|ticks| ticks.min(cap));
        return Ok(encoded.as_str().and_then(|value| value.parse::<u64>().ok()) == expected);
    }
    if model
        .and_then(|timed| timed.get(0))
        .and_then(serde_json::Value::as_str)
        == Some("region")
    {
        let (whole, fraction) = scaled_parts(&elapsed, scale, meter)?;
        return Ok(fraction.is_zero()
            && deadline.get(0).and_then(serde_json::Value::as_str) == Some("deadline")
            && deadline.get(2).and_then(serde_json::Value::as_str)
                == Some(whole.to_string().as_str())
            && deadline.get(3).and_then(serde_json::Value::as_str) == Some("0"));
    }
    let Some(ticks) = scaled_integer(&elapsed, scale, meter)? else {
        return Ok(false);
    };
    Ok(
        deadline.get(0).and_then(serde_json::Value::as_str) == Some("deadline")
            && deadline.get(2).and_then(serde_json::Value::as_str) == Some(ticks.as_str()),
    )
}

fn region_clocks_match(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    state: &TimedState,
    root: &serde_json::Value,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    let Some(timed_key) = root.get(4).and_then(|model| model.get(1)) else {
        return Ok(false);
    };
    let boundary = match timed_key.get(0).and_then(serde_json::Value::as_str) {
        Some("region") => false,
        Some("boundary-region") => true,
        _ => return Ok(false),
    };
    let scale = timed_key
        .get(3)
        .and_then(serde_json::Value::as_str)
        .and_then(|scale| scale.parse::<u64>().ok())
        .ok_or(ProbabilityWitnessError::Refused)?;
    let entries = timed_key
        .get(4)
        .and_then(serde_json::Value::as_array)
        .ok_or(ProbabilityWitnessError::Refused)?;
    let Ok(timed) = crate::probability_certificate::timed_subject(system, claim, meter)? else {
        return Err(ProbabilityWitnessError::Refused);
    };
    if timed.places().len() != entries.len()
        || timed.places().len() != state.clocks().values().len()
    {
        return Ok(false);
    }
    let mut fractions = Vec::new();
    let corner = if boundary {
        Some(
            timed_key
                .get(7)
                .and_then(serde_json::Value::as_array)
                .ok_or(ProbabilityWitnessError::Refused)?,
        )
    } else {
        None
    };
    if corner.is_some_and(|corner| corner.len() != entries.len()) {
        return Ok(false);
    }
    let mut subdivisions = None;
    for (place, value) in timed.places().iter().zip(state.clocks().values()) {
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or(ProbabilityWitnessError::Refused)?;
        let owner_ref = field.owner();
        let owner = owner_ref.original();
        let declaration = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| refused_or_stop(stop, meter))?;
        let declaration = fsl_foundation::node_wire::node_key_to_json(
            &declaration,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| refused_or_stop(stop, meter))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| ProbabilityWitnessError::Refused)?;
        let receiver: serde_json::Value =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityWitnessError::Refused)?;
        let identity = serde_json::json!([declaration, field.name(), receiver]);
        let Some(entry) = entries.iter().find(|entry| entry.get(0) == Some(&identity)) else {
            return Ok(false);
        };
        let value = scaled_parts(value, scale, meter)?;
        let whole = entry
            .get(1)
            .and_then(serde_json::Value::as_str)
            .and_then(|value| value.parse::<u64>().ok())
            .ok_or(ProbabilityWitnessError::Refused)?;
        let cap = entry
            .get(2)
            .and_then(serde_json::Value::as_str)
            .and_then(|value| value.parse::<u64>().ok())
            .ok_or(ProbabilityWitnessError::Refused)?;
        let rank = entry
            .get(3)
            .and_then(serde_json::Value::as_str)
            .and_then(|value| value.parse::<u64>().ok())
            .ok_or(ProbabilityWitnessError::Refused)?;
        if (value.0 != whole && !(value.0 >= cap && whole == cap))
            || (value.1.is_zero() != (rank == 0))
        {
            return Ok(false);
        }
        if let Some(corner) = corner {
            let coordinate = entries
                .iter()
                .position(|candidate| candidate.get(0) == Some(&identity))
                .and_then(|position| corner.get(position))
                .and_then(serde_json::Value::as_str)
                .and_then(|value| value.parse::<u64>().ok())
                .ok_or(ProbabilityWitnessError::Refused)?;
            if value.1.is_zero() {
                let Some(scale_factor) = (whole != 0).then(|| coordinate / whole) else {
                    if coordinate != 0 {
                        return Ok(false);
                    }
                    continue;
                };
                if coordinate % whole != 0
                    || subdivisions.is_some_and(|existing| existing != scale_factor)
                {
                    return Ok(false);
                }
                subdivisions = Some(scale_factor);
            } else {
                let scaled = meter.add(&value.1, &meter.from_integer(&Integer::from(whole))?)?;
                if scaled.is_zero() {
                    return Ok(false);
                }
                let factor =
                    meter.div(&meter.from_integer(&Integer::from(coordinate))?, &scaled)?;
                if !factor.is_integer() {
                    return Ok(false);
                }
                let factor = factor
                    .numerator()
                    .to_u64()
                    .ok_or(ProbabilityWitnessError::Refused)?;
                if subdivisions.is_some_and(|existing| existing != factor) {
                    return Ok(false);
                }
                subdivisions = Some(factor);
            }
        }
        if rank > 0 {
            fractions.push((value.1, rank));
        }
    }
    for (left, left_rank) in &fractions {
        for (right, right_rank) in &fractions {
            if (meter.lt(left, right)? && left_rank >= right_rank)
                || (left == right && left_rank != right_rank)
                || (meter.gt(left, right)? && left_rank <= right_rank)
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `value * scale` split into its whole part and the fraction left, under the
/// check. A whole part past one machine word refuses the witness.
fn scaled_parts(
    value: &Rational,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<(u64, Rational), ProbabilityWitnessError> {
    let scaled = meter.mul(value, &meter.from_integer(&Integer::from(scale))?)?;
    if crate::probability_certificate::negative(&scaled) {
        return Err(ProbabilityWitnessError::Refused);
    }
    let whole = match (scaled.numerator().to_u64(), scaled.denominator().to_u64()) {
        (Some(numerator), Some(denominator)) if denominator != 0 => numerator / denominator,
        _ => {
            // Past one machine word the whole part is found by bisection.
            let limit = meter.add(
                &meter.from_integer(&Integer::from(u64::MAX))?,
                &meter.integer(1)?,
            )?;
            if meter.ge(&scaled, &limit)? {
                return Err(ProbabilityWitnessError::Refused);
            }
            let (mut low, mut high) = (0_u64, u64::MAX);
            while low < high {
                let middle = low + (high - low).div_ceil(2);
                if meter.le(&meter.from_integer(&Integer::from(middle))?, &scaled)? {
                    low = middle;
                } else {
                    high = middle - 1;
                }
            }
            low
        }
    };
    let fraction = meter.sub(&scaled, &meter.from_integer(&Integer::from(whole))?)?;
    Ok((whole, fraction))
}

/// The decimal text of `value * scale`, or `None` when it is not whole.
fn scaled_integer(
    value: &Rational,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<String>, ProbabilityWitnessError> {
    let scaled = meter.mul(value, &meter.from_integer(&Integer::from(scale))?)?;
    if !scaled.is_integer() {
        return Ok(None);
    }
    Ok(Some(meter.integer_text(scaled.numerator())?.to_string()))
}

/// Whether `elapsed` is before `interval` opens.
fn before_lower(
    elapsed: &Rational,
    interval: &TimedInterval,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    Ok(if interval.lower_closed() {
        meter.lt(elapsed, interval.lower())?
    } else {
        meter.le(elapsed, interval.lower())?
    })
}

#[implements("FR-202-AC-24", "FR-202-AC-26", "FR-196-AC-30")]
fn undefined_read_matches(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    state: &TimedState,
    witness: &ProbabilityUndefinedWitness,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    if fsl_semantics::check::claim_bounded_measure(claim)
        && elapsed_quantile_predicates(claim).is_none()
    {
        // The measure replay above verifies the exact undefined locus, cause,
        // and pre-read control without reading outside-window predicates.
        return Ok(true);
    }
    let predicate = match (&claim.form(), &witness.evaluation.site.locus) {
        (
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            },
            crate::UndefinedLocus::Atom(atom),
        ) => formula.condition(atom.index()),
        (
            ProbForm::Reach {
                target: ReachTarget::Eventually(predicate) | ReachTarget::Always(predicate),
                ..
            },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
        ) => Some(predicate),
        (
            ProbForm::Reach {
                target: ReachTarget::Until(from, _),
                ..
            },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::From),
        ) => Some(from),
        (
            ProbForm::Reach {
                target: ReachTarget::Until(_, until),
                ..
            },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Until),
        ) => Some(until),
        (
            ProbForm::LongRunFraction { predicate, .. },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
        ) => Some(predicate),
        (
            ProbForm::ExpectedReward { until, .. } | ProbForm::MeanTime { until, .. },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Until),
        ) => Some(until),
        (
            ProbForm::Quantile {
                measure:
                    filament_checked::model::probabilistic::BoundedMeasure::Elapsed { from, .. },
                ..
            },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::From),
        ) => Some(from.as_ref()),
        (
            ProbForm::Quantile {
                measure:
                    filament_checked::model::probabilistic::BoundedMeasure::Elapsed { until, .. },
                ..
            },
            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Until),
        ) => Some(until.as_ref()),
        _ => None,
    }
    .ok_or(ProbabilityWitnessError::Refused)?;
    let binding = super::claim_binding_with_meter(timed.system(), claim, meter)?;
    match read_predicate(
        timed,
        state,
        predicate,
        binding.as_ref().map(|binding| &binding.reference),
        cancel,
        meter,
    )? {
        PredicateReading::Undefined { cause, .. } => Ok(cause == witness.evaluation.cause),
        PredicateReading::True | PredicateReading::False => Ok(false),
        PredicateReading::Refused(outcome) => Err(ProbabilityWitnessError::Build(Box::new(
            crate::ExactProbBuildIssue::PredicateShared(outcome),
        ))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_eval::temporal::UndefinedCause;
    use ix_trace_rs::trace;

    fn division() -> UndefinedCause {
        UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero)
    }

    #[trace("FR-202-AC-24")]
    #[test]
    fn state_predicate_expansion_stops_remain_build_stops() {
        let stop = fsl_eval::simulation::ExpansionFailure::allocation(17);
        let error = ProbabilityWitnessError::from(stop.clone());
        assert!(matches!(
            error,
            ProbabilityWitnessError::Build(issue)
                if matches!(&*issue, crate::ExactProbBuildIssue::Expansion(actual) if actual == &stop)
        ));
    }

    #[trace("FR-202-AC-24")]
    #[test]
    fn cancelled_elapsed_predicate_read_is_a_cancellation_stop() {
        let cancel = Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let readings = Err(fsl_eval::simulation::ExpansionFailure::allocation(17));

        let limits = crate::ProbabilityDocumentLimits::for_exact(&ExactProbLimits::default());
        let bounds =
            crate::probability_certificate::check::ProbabilityBounds::new(&limits, &cancel);

        assert!(matches!(
            ProbabilityCheck::within(None, &bounds, |meter| elapsed_readings(
                readings, &cancel, meter
            )),
            Err(ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::Cancelled(filament_exact::CancelCause::Requested)
            ))
        ));
    }

    fn undefined() -> PredicateReading {
        PredicateReading::Undefined {
            cause: division(),
            location: None,
        }
    }

    fn claim_read_is_never_asked() -> Result<bool, ProbabilityWitnessError> {
        panic!("the claim predicate is read only after activation")
    }

    /// An undefined activation guard is the stop locus of a waiting instance:
    /// a witness naming it with the guard's cause is the one that replays.
    #[trace("FR-875-AC-9")]
    #[test]
    fn a_waiting_instance_stops_at_its_undefined_guard_read() {
        assert!(stop_locus(&undefined(), true, &division(), claim_read_is_never_asked).unwrap());
        // A claim-predicate locus names the wrong read for a waiting instance.
        assert!(!stop_locus(&undefined(), false, &division(), claim_read_is_never_asked).unwrap());
        // The cause is part of the locus.
        let other = UndefinedCause::Kernel(filament_exact::Undefined::IeeeNotFinite);
        assert!(!stop_locus(&undefined(), true, &other, claim_read_is_never_asked).unwrap());
    }

    /// A witness that reaches the run's end with an instance that did activate
    /// names the claim predicate; naming the guard there is wrong, and a
    /// waiting instance whose guard is defined has no undefined read at all.
    #[trace("FR-875-AC-9")]
    #[test]
    fn an_activated_instance_stops_only_at_its_claim_predicate() {
        assert!(stop_locus(&PredicateReading::True, false, &division(), || Ok(true)).unwrap());
        assert!(!stop_locus(&PredicateReading::True, false, &division(), || Ok(false)).unwrap());
        assert!(!stop_locus(
            &PredicateReading::True,
            true,
            &division(),
            claim_read_is_never_asked
        )
        .unwrap());
        assert!(!stop_locus(
            &PredicateReading::False,
            true,
            &division(),
            claim_read_is_never_asked
        )
        .unwrap());
    }
}
