// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-subject replay of a first undefined probability observation.

use super::*;
use crate::probability_certificate::bounded_monitor::{BoundedMonitor, Handle, Verdict};
use filament_checked::model::probabilistic::Event;
use ix_trace_rs::implements;

/// The undefined replay of a system the checker itself built (a subject): the
/// package-identity guard of the free entry is redundant there. The witness
/// and item pairing guard stays: a witness for another item is a real mixup.
#[implements(
    "FR-202-AC-5",
    "FR-202-AC-47",
    "FR-203-AC-33",
    "FR-875-AC-9",
    "FR-875-AC-10",
    "FR-1051-AC-25"
)]
#[allow(clippy::too_many_arguments)]
pub(in crate::probability_certificate) fn replay_undefined_owned(
    claims: &[filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    system: &ModelSystem<'_>,
    item: &ObligationIdentity,
    witness: &ProbabilityUndefinedWitness,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let evidence = &witness.path;
        if evidence.subsystem.is_some() {
            return Err(ProbabilityWitnessError::Refused);
        }
        if item != &evidence.item {
            return Err(ProbabilityWitnessError::Refused);
        }
        let claim = bind_claim(claims, item, cancel)?;
        if evidence.instance.is_some() {
            if !claim.activation().is_each() {
                return Err(ProbabilityWitnessError::Refused);
            }
            // Only an untimed reachability claim has the on-each profile replay; a
            // timed claim's witness names its instance in the timed replay.
            if crate::probability_certificate::subject_clock(system, claim, meter)?
                == crate::probability_certificate::SubjectClock::Untimed
            {
                return super::super::document::replay_on_each_undefined_witness_with_work_scope(
                    system,
                    claims,
                    item,
                    witness,
                    ProbabilityDocumentLimits::for_exact(limits),
                    limits.max_witness_paths,
                    cancel,
                    work,
                )
                .map_err(Into::into);
            }
        }
        if super::undefined_timed::is_timed_key(&witness.product_state) {
            return super::undefined_timed::replay(system, claim, witness, limits, cancel, work);
        }
        if evidence.instance.is_some() {
            return Err(ProbabilityWitnessError::Refused);
        }
        if fsl_semantics::check::claim_bounded_measure(claim) {
            return super::measure::replay_undefined(system, claim, witness, limits, cancel, work);
        }
        if crate::probability_certificate::subject_clock(system, claim, meter)?
            != crate::probability_certificate::SubjectClock::Untimed
        {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
        }
        let binding = super::claim_binding_with_meter(system, claim, meter)?;
        let reference = binding.as_ref().map(|binding| &binding.reference);
        if reference != evidence.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let workload = claim_workload(system, claim)?;
        if workload.is_some() && !evidence.scheduler.is_empty() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let [path] = evidence.paths.as_slice() else {
            return Err(ProbabilityWitnessError::Refused);
        };
        if limits.max_witness_paths == 0 {
            return Err(ProbabilityWitnessError::Limit {
                limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                value: 0,
            });
        }
        let mut monitor = match &claim.form() {
            ProbForm::Probability {
                event:
                    Event::Formula {
                        formula,
                        timed_horizon: None,
                        ..
                    },
                ..
            } => {
                let context = probabilistic_formula_monitor_context(system, claim, reference)?;
                Some(
                    BoundedMonitor::new(
                        formula.formula(),
                        &context,
                        limits.model.max_automaton_states,
                    )
                    .map_err(bounded::monitor_error)?,
                )
            }
            ProbForm::Reach { .. }
                if fsl_semantics::check::temporal_profile_from_identity(
                    claim.profile().identity(),
                ) == Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace) =>
            {
                None
            }
            ProbForm::LongRunFraction { .. } | ProbForm::ExpectedReward { .. } => None,
            _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
        };
        let mut control: Option<Handle> = None;
        let mut storage = 0;
        let deterministic = super::deterministic_scheduler_rows(&evidence.scheduler)?;
        let scheduler = step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        let mut transition_count = 0;
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        let [initial] = initials.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        if key_of(system, reference, initial, limits, cancel, meter)?
            != key_of(system, reference, &evidence.initial, limits, cancel, meter)?
            || initial.anchor() != evidence.initial.anchor()
            || initial.reached_by() != evidence.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let mut state = initial.clone();
        let mut mass = meter.integer(1)?;
        let mut seen = BTreeSet::new();
        let mut used = BTreeSet::new();
        // Past a state of decided control the path only walks model steps toward
        // a contract conjunction with no value (ADR-018 UE-6): no predicate is
        // read there and the decided control is carried unchanged.
        let mut swept = false;
        for position in 0..=path.steps.len() {
            bounded::visit(meter, cancel)?;
            if let (Some(monitor), Some(control), false) = (monitor.as_ref(), control, swept) {
                if !matches!(monitor.state(control).map_err(bounded::monitor_error)?, Verdict::Open { remaining } if remaining > 0)
                {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
            }
            let (raw, state_key) = system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &meter.ctx(),
                )
                .map_err(crate::probability_certificate::state_key_error)?;
            let pre_key = match monitor.as_ref() {
                Some(monitor) => {
                    let key = match control {
                        Some(control) => monitor.key(control),
                        None => monitor.unread_key(),
                    }
                    .map_err(bounded::monitor_error)?;
                    model_product_key(reference, &raw, Some(&key), limits.document, cancel)
                        .map_err(bounded::document_error)?
                }
                None => key_of(system, reference, &state, limits, cancel, meter)?,
            };
            let mut truths = Vec::new();
            if !swept {
                let predicates: Vec<(
                    &filament_checked::model::probabilistic::CheckedPredicate,
                    crate::UndefinedLocus,
                )> = match &claim.form() {
                    ProbForm::Probability {
                        event: Event::Formula { formula, .. },
                        ..
                    } => {
                        let atom = monitor
                            .as_ref()
                            .ok_or(ProbabilityWitnessError::Refused)?
                            .atom();
                        vec![(
                            formula
                                .condition(atom.index())
                                .ok_or(ProbabilityWitnessError::Refused)?,
                            crate::UndefinedLocus::Atom(
                                filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                                    atom.index(),
                                ),
                            ),
                        )]
                    }
                    ProbForm::Reach {
                        target: ReachTarget::Eventually(p) | ReachTarget::Always(p),
                        ..
                    } => vec![(
                        p,
                        crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
                    )],
                    ProbForm::Reach {
                        target: ReachTarget::Until(a, b),
                        ..
                    } => vec![
                        (
                            a,
                            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::From),
                        ),
                        (
                            b,
                            crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Until),
                        ),
                    ],
                    ProbForm::LongRunFraction { predicate, .. } => vec![(
                        predicate,
                        crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Target),
                    )],
                    ProbForm::ExpectedReward { until, .. } => vec![(
                        until,
                        crate::UndefinedLocus::ClaimPredicate(crate::ClaimPredicate::Until),
                    )],
                    _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
                };
                let inputs = predicates
                    .iter()
                    .map(|(p, _)| (*p, reference))
                    .collect::<Vec<_>>();
                let readings = system
                    .state_predicates(&state, &inputs, &mut meter.ctx_mut())
                    .map_err(|stop| cancelled_expansion(stop, cancel, meter))?;
                poll_cancel(cancel)?;
                for ((_, locus), reading) in predicates.iter().zip(readings) {
                    match reading {
                        PredicateReading::True => truths.push(true),
                        PredicateReading::False => truths.push(false),
                        PredicateReading::Refused(outcome) => {
                            return Err(ProbabilityWitnessError::Build(Box::new(
                                crate::ExactProbBuildIssue::PredicateShared(outcome),
                            )));
                        }
                        PredicateReading::Undefined { cause, .. } => {
                            if !seen.contains(&pre_key)
                                && seen.len() >= limits.model.limits.max_states
                            {
                                return Err(ExactProbabilityGraphError::LimitReached.into());
                            }
                            let evaluation = crate::UndefinedEvaluation {
                                site: crate::UndefinedSite {
                                    position: u64::try_from(position).unwrap_or(u64::MAX),
                                    state_key,
                                    locus: locus.clone(),
                                    transition: None,
                                    time: None,
                                },
                                cause,
                            };
                            let offered_key = if position == 0 {
                                &evidence.initial_key
                            } else {
                                &path.steps[position - 1].post_key
                            };
                            if position != path.steps.len()
                                || evaluation != witness.evaluation
                                || pre_key != witness.product_state
                                || offered_key != &pre_key
                                || scheduler.keys().any(|key| !used.contains(*key))
                            {
                                return Ok(ProbabilityWitnessReplay::Parity);
                            }
                            bounded::retain(pre_key.as_bytes().len(), &mut storage, limits)?;
                            check_bits(&mass, limits.max_rational_bits)?;
                            let token = ReproducedProbabilityWitness {
                                evidence: super::copy_evidence(evidence, system, meter)?,
                                mass: Some(mass),
                                undefined: Some(Box::new(super::copy_undefined(
                                    witness, system, meter,
                                )?)),
                            };
                            poll_cancel(cancel)?;
                            return Ok(ProbabilityWitnessReplay::Reproduced(Box::new(token)));
                        }
                    }
                }
            }
            let (key, decided) = match monitor.as_mut() {
                Some(monitor) if swept => {
                    let control = control.ok_or(ProbabilityWitnessError::Refused)?;
                    let accepted = match monitor.state(control).map_err(bounded::monitor_error)? {
                        Verdict::Accept => true,
                        Verdict::Reject => false,
                        _ => return Ok(ProbabilityWitnessReplay::Parity),
                    };
                    let decision = monitor
                        .decision_key(accepted)
                        .map_err(bounded::monitor_error)?;
                    (
                        model_product_key(
                            reference,
                            &raw,
                            Some(&decision),
                            limits.document,
                            cancel,
                        )
                        .map_err(bounded::document_error)?,
                        true,
                    )
                }
                None if swept => (pre_key.clone(), true),
                Some(monitor) => {
                    let next = match control {
                        Some(control) => monitor.step(control, truths[0]),
                        None => monitor.start(truths[0]),
                    }
                    .map_err(bounded::monitor_error)?;
                    control = Some(next);
                    let key = monitor.key(next).map_err(bounded::monitor_error)?;
                    (
                        model_product_key(reference, &raw, Some(&key), limits.document, cancel)
                            .map_err(bounded::document_error)?,
                        !matches!(
                            monitor.state(next).map_err(bounded::monitor_error)?,
                            Verdict::Open { .. }
                        ),
                    )
                }
                None => {
                    let decided = match &claim.form() {
                        ProbForm::Reach {
                            target: ReachTarget::Eventually(_),
                            ..
                        } => truths[0],
                        ProbForm::Reach {
                            target: ReachTarget::Always(_),
                            ..
                        } => !truths[0],
                        ProbForm::Reach {
                            target: ReachTarget::Until(..),
                            ..
                        } => truths[1] || !truths[0],
                        ProbForm::LongRunFraction { .. } => false,
                        ProbForm::ExpectedReward { .. } => truths[0],
                        _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
                    };
                    (pre_key, decided)
                }
            };
            let offered_key = if position == 0 {
                &evidence.initial_key
            } else {
                &path.steps[position - 1].post_key
            };
            // A contract conjunction with no value at the state is read from the
            // state's expansion, decided control or not (ADR-018 UE-6): the
            // claim need not read it.
            // A bounded form reads the step of a state only below its horizon
            // (ADR-028 XV-8): `always[0,0]` never reads position 1's guard.
            let reads_step = monitor.as_ref().is_none_or(|monitor| {
                u64::try_from(position).is_ok_and(|position| position < monitor.horizon())
            });
            if position == path.steps.len() && &key == offered_key && reads_step {
                if let crate::UndefinedLocus::Contract(clause) = &witness.evaluation.site.locus {
                    return contract_witness(
                        system,
                        &state,
                        clause,
                        position,
                        state_key,
                        &key,
                        ContractWitness {
                            witness,
                            evidence,
                            mass,
                            scheduler_unused: scheduler.keys().any(|key| !used.contains(*key)),
                        },
                        cancel,
                        meter,
                        (&mut storage, limits),
                    );
                }
            }
            if &key != offered_key {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            if decided {
                // Only a contract witness walks on from decided control.
                if !matches!(
                    &witness.evaluation.site.locus,
                    crate::UndefinedLocus::Contract(_)
                ) {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
                swept = true;
            }
            if swept && !reads_step {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            if !seen.insert(key.clone()) && workload.is_none() {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            if seen.len() > limits.model.limits.max_states {
                return Err(ExactProbabilityGraphError::LimitReached.into());
            }
            bounded::retain(key.as_bytes().len(), &mut storage, limits)?;
            let Some(step) = path.steps.get(position) else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            if position >= limits.model.limits.max_transitions {
                return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
            }
            if workload.is_none() && scheduler.get(&key).copied() != Some(&step.choice) {
                return Err(ProbabilityWitnessError::Refused);
            }
            used.insert(key);
            let expected = key_of(system, reference, &step.post, limits, cancel, meter)?;
            let selected = step.resolved.as_ref().unwrap_or(&expected);
            let (probability, post, ()) = step::replay(
                system,
                &state,
                workload,
                step,
                limits,
                meter,
                &mut storage,
                &mut transition_count,
                cancel,
                step::ActionRefusal::UnsupportedDraw,
                |post, _, _, storage| {
                    let candidate = if let Some(monitor) = monitor.as_ref() {
                        let monitor_key = if swept {
                            let Some(control) = control else {
                                return Err(ProbabilityWitnessError::Refused);
                            };
                            let accepted =
                                match monitor.state(control).map_err(bounded::monitor_error)? {
                                    Verdict::Accept => true,
                                    Verdict::Reject => false,
                                    Verdict::Open { .. } => {
                                        return Err(ProbabilityWitnessError::Refused);
                                    }
                                };
                            monitor
                                .decision_key(accepted)
                                .map_err(bounded::monitor_error)?
                        } else if let Some(control) = control {
                            monitor.key(control).map_err(bounded::monitor_error)?
                        } else {
                            monitor.unread_key().map_err(bounded::monitor_error)?
                        };
                        let (raw, _) = system
                            .state_key(
                                post,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &meter.ctx(),
                            )
                            .map_err(crate::probability_certificate::state_key_error)?;
                        model_product_key(
                            reference,
                            &raw,
                            Some(&monitor_key),
                            limits.document,
                            cancel,
                        )
                        .map_err(bounded::document_error)?
                    } else {
                        key_of(system, reference, post, limits, cancel, meter)?
                    };
                    let matches = if step.resolved.is_some() {
                        step::same_product_key(selected, &candidate, limits, cancel, storage)?
                    } else {
                        step::same_model_state(selected, &candidate, limits, storage, cancel)?
                    };
                    Ok(matches.then_some(()))
                },
            )?;
            mass = bounded::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&mass, &probability),
                meter,
                cancel,
            )?;
            check_bits(&mass, limits.max_rational_bits)?;
            state = post;
        }
        Ok(ProbabilityWitnessReplay::Parity)
    })
}

/// What the replay of the path to a contract-locus witness carries.
struct ContractWitness<'w> {
    witness: &'w ProbabilityUndefinedWitness,
    evidence: &'w ProbabilisticCounterexample,
    mass: Rational,
    /// Whether the scheduler names a state the path did not use.
    scheduler_unused: bool,
}

/// Re-expand `state`, the path's last state, and reproduce the witness when
/// the named clause has no value there with the offered cause and guarded
/// transition (ADR-018 UE-6).
#[implements("FR-196-AC-21")]
#[allow(clippy::too_many_arguments)]
fn contract_witness(
    system: &ModelSystem<'_>,
    state: &fsl_eval::simulation::model::ModelSimState,
    clause: &str,
    position: usize,
    state_key: fsl_eval::simulation::StateKey,
    product: &ProbabilityProductKey,
    carried: ContractWitness<'_>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    (storage, limits): (&mut u64, &ExactProbLimits),
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let expansion = system
        .actions(state, &mut meter.ctx_mut())
        .map_err(|stop| cancelled_expansion(stop, cancel, meter))?;
    poll_cancel(cancel)?;
    let Err(undecided) = expansion else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let Some(contract) = undecided.undefined else {
        return Ok(ProbabilityWitnessReplay::Parity);
    };
    let evaluation = crate::UndefinedEvaluation {
        site: crate::UndefinedSite {
            position: u64::try_from(position).unwrap_or(u64::MAX),
            state_key,
            locus: crate::UndefinedLocus::Contract(contract.clause.clone()),
            transition: contract.guard_of,
            time: None,
        },
        cause: contract.cause,
    };
    if contract.clause != clause
        || evaluation != carried.witness.evaluation
        || product != &carried.witness.product_state
        || carried.scheduler_unused
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    bounded::retain(product.as_bytes().len(), storage, limits)?;
    check_bits(&carried.mass, limits.max_rational_bits)?;
    Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
        ReproducedProbabilityWitness {
            evidence: super::copy_evidence(carried.evidence, system, meter)?,
            mass: Some(carried.mass),
            undefined: Some(Box::new(super::copy_undefined(
                carried.witness,
                system,
                meter,
            )?)),
        },
    )))
}
