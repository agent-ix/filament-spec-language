// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native bounded-measure path sets and quantile two-mass replay (FR-202).
use super::super::document::measure::independent;
use super::super::document::measure::ordered;
use super::super::document::measure::{measure_probability_product_key, replay_control};
use super::*;
use filament_exact::OrderingOperator as Order;
use fsl_eval::probabilistic::{Accumulator, MeasureError, MonitorState};
use ix_trace_rs::implements;

fn measure_error(error: MeasureError) -> ProbabilityWitnessError {
    bounded::document_error(ProbabilityDocumentError::from(error))
}
#[implements("FR-203-AC-32")]
fn read(
    system: &ModelSystem<'_>,
    predicates: &[&filament_checked::model::probabilistic::CheckedPredicate],
    binding: Option<&ObjectReference>,
    state: &ModelSimState,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<bool>, ProbabilityWitnessError> {
    let inputs = predicates
        .iter()
        .map(|predicate| (*predicate, binding))
        .collect::<Vec<_>>();
    system
        .state_predicates(state, &inputs, &mut meter.ctx_mut())
        .map_err(|stop| cancelled_expansion(stop, cancel))?
        .into_iter()
        .map(|reading| match reading {
            PredicateReading::True => Ok(true),
            PredicateReading::False => Ok(false),
            PredicateReading::Refused(outcome) => Err(ProbabilityWitnessError::Build(Box::new(
                crate::ExactProbBuildIssue::PredicateShared(outcome),
            ))),
            PredicateReading::Undefined { .. } => Err(ProbabilityWitnessError::Refused),
        })
        .collect()
}
#[allow(clippy::too_many_arguments)]
fn key(
    system: &ModelSystem<'_>,
    binding: Option<&ObjectReference>,
    state: &ModelSimState,
    control: MonitorState,
    accumulator: &Accumulator,
    reward: Option<&ProbabilityRewardObjective>,
    limits: ProbabilityDocumentLimits,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ProbabilityWitnessError> {
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    let raw = system
        .state_key_bytes_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &admission.meter().ctx(),
        )
        .map_err(|error| bounded::document_error(admission.refusal(error)))?;
    measure_probability_product_key(
        binding,
        &raw,
        control,
        accumulator,
        None,
        reward,
        limits,
        &mut admission,
    )
    .map_err(bounded::document_error)
}

/// Check the second scheduler choice of a physical draw before permitting
/// resolved replay. Its key retains the source control and exact draw.
struct ResidualChoice<'a, 'model, 'c> {
    system: &'a ModelSystem<'model>,
    state: &'a ModelSimState,
    reference: Option<&'a ObjectReference>,
    control: MonitorState,
    sums: &'a Accumulator,
    reward: Option<&'a ProbabilityRewardObjective>,
    offered: &'a ProbabilityWitnessStep,
    workload: Option<&'a Workload>,
    scheduler: &'a BTreeMap<&'a ProbabilityProductKey, &'a ProductAction>,
    used: &'a mut BTreeSet<ProbabilityProductKey>,
    seen: &'a mut BTreeSet<ProbabilityProductKey>,
    edges: &'a mut usize,
    execution: &'a ExactProbLimits,
    limits: ProbabilityDocumentLimits,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    cancel: &'a Cancel,
}

fn residual_choice(
    request: ResidualChoice<'_, '_, '_>,
) -> Result<step::ActionRefusal, ProbabilityWitnessError> {
    let ResidualChoice {
        system,
        state,
        reference,
        control,
        sums,
        reward,
        offered,
        workload,
        scheduler,
        used,
        seen,
        edges,
        execution,
        limits,
        meter,
        storage,
        cancel,
    } = request;
    if workload.is_some() || matches!(offered.choice, ProductAction::TerminalStutter) {
        return Ok(step::ActionRefusal::UnsupportedDraw);
    }
    let (Some(identity), Some(draw)) = (&offered.action, &offered.draw) else {
        return Err(ProbabilityWitnessError::Refused);
    };
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    let actions = system
        .actions_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission.meter().ctx_mut(),
        )
        .map_err(|error| match error {
            fsl_eval::simulation::model::ModelKeyExpansionError::Key(error) => {
                bounded::document_error(admission.refusal(error))
            }
            fsl_eval::simulation::model::ModelKeyExpansionError::Expansion(error) => {
                cancelled_expansion(error, cancel)
            }
        })?
        .map_err(|_| ExactProbabilityGraphError::UnsupportedDraw)?;
    let residual = actions
        .iter()
        .filter(|action| &action.identity == identity)
        .flat_map(|action| &action.draws)
        .any(|candidate| same_values(&candidate.random, draw) && candidate.successors.len() > 1);
    if !residual {
        return Ok(step::ActionRefusal::UnsupportedDraw);
    }
    let raw = system
        .state_key_bytes_with_budget(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &admission.meter().ctx(),
        )
        .map_err(|error| bounded::document_error(admission.refusal(error)))?;
    let pending = system
        .pending_key_bytes_with_budget(
            identity,
            draw,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &admission.meter().ctx(),
        )
        .map_err(|error| bounded::document_error(admission.refusal(error)))?;
    let pending = measure_probability_product_key(
        reference,
        &raw,
        control,
        sums,
        Some(&pending),
        reward,
        limits,
        &mut admission,
    )
    .map_err(bounded::document_error)?;
    bounded::admit_state(&pending, seen, storage, execution)?;
    *edges = edges
        .checked_add(1)
        .ok_or(ExactProbabilityGraphError::TooManyEdges)?;
    if *edges > execution.model.limits.max_transitions {
        return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
    }
    let expected = ProductAction::PostState(offered.post_key.clone());
    if scheduler.get(&pending).copied() != Some(&expected) {
        return Err(ProbabilityWitnessError::Refused);
    }
    let actual =
        storage.saturating_add(u64::try_from(pending.as_bytes().len()).unwrap_or(u64::MAX));
    if actual > limits.storage_bytes {
        return Err(ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: limits.storage_bytes,
        });
    }
    *storage = actual;
    used.insert(pending);
    Ok(step::ActionRefusal::CheckedResidual)
}

#[implements("FR-203-AC-32")]
pub(super) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let kind = match &claim.form() {
        ProbForm::Probability { .. } => MeasurePayoffKind::Event,
        ProbForm::Quantile { .. } => MeasurePayoffKind::Satisfied,
        _ => return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into()),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let selected = replay_control(
            system,
            claim,
            kind,
            document_limits,
            cancel,
            meter,
            &mut storage,
        )
        .map_err(bounded::document_error)?;
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())?;
        let reference = binding.as_ref().map(|binding| &binding.reference);
        if reference != witness.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let workload = claim_workload(system, claim)?;
        if workload.is_some() && !witness.scheduler.is_empty() {
            return Err(ProbabilityWitnessError::Refused);
        }
        if u64::try_from(witness.paths.len()).unwrap_or(u64::MAX) > limits.max_witness_paths {
            return Err(ProbabilityWitnessError::Limit {
                limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                value: limits.max_witness_paths,
            });
        }
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        let [initial] = initials.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        let root_truths = read(
            system,
            &selected.predicates,
            reference,
            initial,
            cancel,
            meter,
        )?;
        meter.visit()?;
        let (root_control, root_sums) =
            independent::control::start(&selected.control, &root_truths, meter)
                .map_err(measure_error)?;
        let root_control = root_control.ok_or(ProbabilityWitnessError::Refused)?;
        let root_sums = root_sums.ok_or(ProbabilityWitnessError::Refused)?;
        let root = key(
            system,
            reference,
            initial,
            root_control,
            &root_sums,
            selected.reward.as_ref(),
            document_limits,
            meter,
            &mut storage,
            cancel,
        )?;
        if root != witness.initial_key
            || key(
                system,
                reference,
                &witness.initial,
                root_control,
                &root_sums,
                selected.reward.as_ref(),
                document_limits,
                meter,
                &mut storage,
                cancel,
            )? != root
            || initial.anchor() != witness.initial.anchor()
            || initial.reached_by() != witness.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let deterministic = super::deterministic_scheduler_rows(&witness.scheduler)?;
        let scheduler = step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        let mut used = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut edges = 0;
        let mut cylinders: Vec<&ProbabilityWitnessPath> = Vec::new();
        let mut violating = meter.integer(0)?;
        let mut never = meter.integer(0)?;
        for path in &witness.paths {
            poll_cancel(cancel)?;
            let mut state = initial.clone();
            let mut control = root_control;
            let mut sums = root_sums.clone();
            let mut truths = root_truths.clone();
            let mut current = root.clone();
            let mut mass = meter.integer(1)?;
            for offered in &path.steps {
                bounded::admit_state(&current, &mut seen, &mut storage, limits)?;
                if independent::control::is_decided(control) {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
                if workload.is_none() && !matches!(offered.choice, ProductAction::TerminalStutter) {
                    if scheduler.get(&current).copied() != Some(&offered.choice) {
                        return Err(ProbabilityWitnessError::Refused);
                    }
                    used.insert(current.clone());
                }
                let refusal = residual_choice(ResidualChoice {
                    system,
                    state: &state,
                    reference,
                    control,
                    sums: &sums,
                    reward: selected.reward.as_ref(),
                    offered,
                    workload,
                    scheduler: &scheduler,
                    used: &mut used,
                    seen: &mut seen,
                    edges: &mut edges,
                    execution: limits,
                    limits: document_limits,
                    meter,
                    storage: &mut storage,
                    cancel,
                })?;
                let (probability, post, (next, next_sums, post_truths, post_key)) =
                    step::replay(
                        system,
                        &state,
                        workload,
                        offered,
                        limits,
                        meter,
                        &mut storage,
                        &mut edges,
                        cancel,
                        refusal,
                        |post, rewards, meter, storage| {
                            let post_truths = if independent::control::reads_post(
                                &selected.control,
                                Some(control),
                            ) {
                                read(system, &selected.predicates, reference, post, cancel, meter)?
                            } else {
                                Vec::new()
                            };
                            meter.visit()?;
                            let (next, next_sums) = independent::control::step(
                                &selected.control,
                                Some(control),
                                Some(&sums),
                                &truths,
                                &post_truths,
                                rewards,
                                meter,
                            )
                            .map_err(measure_error)?;
                            let next = next.ok_or(ProbabilityWitnessError::Refused)?;
                            let next_sums = next_sums.ok_or(ProbabilityWitnessError::Refused)?;
                            let post_key = key(
                                system,
                                reference,
                                post,
                                next,
                                &next_sums,
                                selected.reward.as_ref(),
                                document_limits,
                                meter,
                                storage,
                                cancel,
                            )?;
                            let offered_key = key(
                                system,
                                reference,
                                &offered.post,
                                next,
                                &next_sums,
                                selected.reward.as_ref(),
                                document_limits,
                                meter,
                                storage,
                                cancel,
                            )?;
                            Ok((post_key == offered.post_key && post_key == offered_key)
                                .then_some((next, next_sums, post_truths, post_key)))
                        },
                    )?;
                mass = bounded::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&mass, &probability),
                    meter,
                    cancel,
                )?;
                check_bits(&mass, limits.max_rational_bits)?;
                state = post;
                control = next;
                sums = next_sums;
                truths = post_truths;
                current = post_key;
            }
            bounded::admit_state(&current, &mut seen, &mut storage, limits)?;
            meter.visit()?;
            let terminal = independent::payoff::terminal(&selected.payoff, control, &sums, meter)
                .map_err(measure_error)?;
            let Some(value) = terminal else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            let unactivated = matches!(
                sums,
                Accumulator::Steps {
                    activated: false,
                    ..
                } | Accumulator::Reward {
                    activated: false,
                    ..
                }
            );
            let is_violating = match &claim.form() {
                ProbForm::Quantile {
                    threshold: Bound::AtMost(_),
                    ..
                } => !unactivated && value.is_zero(),
                ProbForm::Quantile {
                    threshold: Bound::AtLeast(_),
                    ..
                } => !unactivated && value == meter.integer(1)?,
                ProbForm::Probability {
                    bound: Bound::AtLeast(_),
                    ..
                } => value.is_zero(),
                ProbForm::Probability {
                    bound: Bound::AtMost(_),
                    ..
                } => value == meter.integer(1)?,
                _ => return Err(ProbabilityWitnessError::Refused),
            };
            if !is_violating && !(unactivated && matches!(claim.form(), ProbForm::Quantile { .. }))
            {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            for previous in &cylinders {
                bounded::visit(meter, cancel)?;
                if previous.steps.iter().zip(&path.steps).all(|(a, b)| {
                    a.choice == b.choice
                        && a.transition == b.transition
                        && same_draw(&a.draw, &b.draw)
                        && a.post_key == b.post_key
                }) {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
            }
            bounded::retain(
                std::mem::size_of::<&ProbabilityWitnessPath>(),
                &mut storage,
                limits,
            )?;
            cylinders.push(path);
            if unactivated && matches!(claim.form(), ProbForm::Quantile { .. }) {
                never = bounded::arithmetic(
                    filament_exact::RationalArithmetic::Add(&never, &mass),
                    meter,
                    cancel,
                )?;
            } else {
                violating = bounded::arithmetic(
                    filament_exact::RationalArithmetic::Add(&violating, &mass),
                    meter,
                    cancel,
                )?;
            }
        }
        if scheduler.keys().any(|key| !used.contains(*key)) {
            return Err(ProbabilityWitnessError::Refused);
        }
        let one_minus = |value: &Rational, meter: &ProbabilityCheck<'_>| {
            bounded::arithmetic(
                filament_exact::RationalArithmetic::Subtract(&meter.integer(1)?, value),
                meter,
                cancel,
            )
        };
        let holds = match &claim.form() {
            ProbForm::Quantile { q, threshold, .. } => {
                let remaining = one_minus(&never, meter)?;
                let coefficient = match threshold {
                    Bound::AtMost(_) => one_minus(q, meter)?,
                    Bound::AtLeast(_) => meter.copy(q)?,
                };
                let threshold_mass = bounded::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&coefficient, &remaining),
                    meter,
                    cancel,
                )?;
                match threshold {
                    Bound::AtMost(_) => {
                        ordered(Order::Greater, &violating, &threshold_mass, meter, cancel)
                            .map_err(bounded::document_error)?
                    }
                    Bound::AtLeast(_) => {
                        ordered(
                            Order::Greater,
                            &violating,
                            &meter.integer(0)?,
                            meter,
                            cancel,
                        )
                        .map_err(bounded::document_error)?
                            && ordered(
                                Order::GreaterOrEqual,
                                &violating,
                                &threshold_mass,
                                meter,
                                cancel,
                            )
                            .map_err(bounded::document_error)?
                    }
                }
            }
            ProbForm::Probability {
                bound: Bound::AtLeast(threshold),
                ..
            } => {
                let threshold = one_minus(threshold, meter)?;
                ordered(Order::Greater, &violating, &threshold, meter, cancel)
                    .map_err(bounded::document_error)?
            }
            ProbForm::Probability {
                bound: Bound::AtMost(threshold),
                ..
            } => ordered(Order::Greater, &violating, threshold, meter, cancel)
                .map_err(bounded::document_error)?,
            _ => false,
        };
        if !holds {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let mass = bounded::arithmetic(
            filament_exact::RationalArithmetic::Add(&violating, &never),
            meter,
            cancel,
        )?;
        poll_cancel(cancel)?;
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness {
                evidence: super::copy_evidence(witness, system, meter)?,
                mass: Some(mass),
                undefined: None,
            },
        )))
    })
}

#[allow(clippy::too_many_arguments)]
fn finish_undefined(
    witness: &ProbabilityUndefinedWitness,
    system: &ModelSystem<'_>,
    meter: &ProbabilityCheck<'_>,
    evaluation: crate::UndefinedEvaluation,
    position: usize,
    pre_key: ProbabilityProductKey,
    scheduler: &BTreeMap<&ProbabilityProductKey, &ProductAction>,
    used: &BTreeSet<ProbabilityProductKey>,
    mass: Rational,
    seen: &mut BTreeSet<ProbabilityProductKey>,
    storage: &mut u64,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let evidence = &witness.path;
    let [path] = evidence.paths.as_slice() else {
        return Err(ProbabilityWitnessError::Refused);
    };
    let offered = if position == 0 {
        &evidence.initial_key
    } else {
        &path.steps[position - 1].post_key
    };
    if position != path.steps.len()
        || evaluation != witness.evaluation
        || pre_key != witness.product_state
        || offered != &pre_key
        || scheduler.keys().any(|key| !used.contains(*key))
    {
        return Ok(ProbabilityWitnessReplay::Parity);
    }
    bounded::admit_state(&pre_key, seen, storage, limits)?;
    check_bits(&mass, limits.max_rational_bits)?;
    poll_cancel(cancel)?;
    Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
        ReproducedProbabilityWitness {
            evidence: super::copy_evidence(evidence, system, meter)?,
            mass: Some(mass),
            undefined: Some(Box::new(super::copy_undefined(witness, system, meter)?)),
        },
    )))
}

#[implements("FR-203-AC-32")]
pub(super) fn replay_undefined(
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
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let kind = match &claim.form() {
            ProbForm::Quantile { .. } => MeasurePayoffKind::Satisfied,
            ProbForm::MeanOfFraction { .. } => MeasurePayoffKind::Fraction,
            _ => MeasurePayoffKind::Event,
        };
        let selected = replay_control(
            system,
            claim,
            kind,
            document_limits,
            cancel,
            meter,
            &mut storage,
        )
        .map_err(bounded::document_error)?;
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())?;
        let reference = binding.as_ref().map(|binding| &binding.reference);
        if reference != evidence.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let workload = claim_workload(system, claim)?;
        if workload.is_some() && !evidence.scheduler.is_empty() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let deterministic = super::deterministic_scheduler_rows(&evidence.scheduler)?;
        let scheduler = step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        let [initial] = initials.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        meter.visit()?;
        let (control, sums) = independent::control::initial_control(&selected.control, meter)
            .map_err(measure_error)?;
        let mut control = control.ok_or(ProbabilityWitnessError::Refused)?;
        let mut sums = sums.ok_or(ProbabilityWitnessError::Refused)?;
        if key(
            system,
            reference,
            initial,
            control,
            &sums,
            selected.reward.as_ref(),
            document_limits,
            meter,
            &mut storage,
            cancel,
        )? != key(
            system,
            reference,
            &evidence.initial,
            control,
            &sums,
            selected.reward.as_ref(),
            document_limits,
            meter,
            &mut storage,
            cancel,
        )? || initial.anchor() != evidence.initial.anchor()
            || initial.reached_by() != evidence.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let mut state = initial.clone();
        let mut previous_truths = Vec::new();
        let mut rewards = Vec::new();
        let mut mass = meter.integer(1)?;
        let mut seen = BTreeSet::new();
        let mut used = BTreeSet::new();
        let mut edges = 0;
        for position in 0..=path.steps.len() {
            bounded::visit(meter, cancel)?;
            if position > 0 && independent::control::is_decided(control) {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            let pre_key = key(
                system,
                reference,
                &state,
                control,
                &sums,
                selected.reward.as_ref(),
                document_limits,
                meter,
                &mut storage,
                cancel,
            )?;
            let (_, state_key) = system
                .state_key(
                    &state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &meter.ctx(),
                )
                .map_err(crate::probability_certificate::state_key_error)?;
            if position > 0 && !independent::control::reads_post(&selected.control, Some(control)) {
                meter.visit()?;
                match independent::control::step(
                    &selected.control,
                    Some(control),
                    Some(&sums),
                    &previous_truths,
                    &[],
                    &rewards,
                    meter,
                ) {
                    Err(MeasureError::Undefined(cause)) => {
                        let evaluation = crate::UndefinedEvaluation {
                            site: crate::UndefinedSite {
                                position: u64::try_from(position).unwrap_or(u64::MAX),
                                state_key,
                                locus: crate::UndefinedLocus::FractionValue,
                                transition: None,
                                time: None,
                            },
                            cause: fsl_eval::temporal::UndefinedCause::Kernel(*cause),
                        };
                        return finish_undefined(
                            witness,
                            system,
                            meter,
                            evaluation,
                            position,
                            pre_key,
                            &scheduler,
                            &used,
                            mass,
                            &mut seen,
                            &mut storage,
                            limits,
                            cancel,
                        );
                    }
                    Err(error) => return Err(measure_error(error)),
                    Ok(_) => return Ok(ProbabilityWitnessReplay::Parity),
                }
            }
            let inputs = selected
                .predicates
                .iter()
                .map(|predicate| (*predicate, reference))
                .collect::<Vec<_>>();
            let readings = system
                .state_predicates(&state, &inputs, &mut meter.ctx_mut())
                .map_err(|stop| cancelled_expansion(stop, cancel))?;
            let mut truths = Vec::new();
            for (index, reading) in readings.into_iter().enumerate() {
                match reading {
                    PredicateReading::True => truths.push(true),
                    PredicateReading::False => truths.push(false),
                    PredicateReading::Refused(outcome) => {
                        return Err(ProbabilityWitnessError::Build(Box::new(
                            crate::ExactProbBuildIssue::PredicateShared(outcome),
                        )))
                    }
                    PredicateReading::Undefined { cause, .. } => {
                        let predicate = if selected.predicates.len() == 1 {
                            crate::ClaimPredicate::Target
                        } else if index == 0 {
                            crate::ClaimPredicate::From
                        } else {
                            crate::ClaimPredicate::Until
                        };
                        let evaluation = crate::UndefinedEvaluation {
                            site: crate::UndefinedSite {
                                position: u64::try_from(position).unwrap_or(u64::MAX),
                                state_key,
                                locus: crate::UndefinedLocus::ClaimPredicate(predicate),
                                transition: None,
                                time: None,
                            },
                            cause,
                        };
                        return finish_undefined(
                            witness,
                            system,
                            meter,
                            evaluation,
                            position,
                            pre_key,
                            &scheduler,
                            &used,
                            mass,
                            &mut seen,
                            &mut storage,
                            limits,
                            cancel,
                        );
                    }
                }
            }
            meter.visit()?;
            let (next, next_sums) = if position == 0 {
                independent::control::start(&selected.control, &truths, meter)
            } else {
                independent::control::step(
                    &selected.control,
                    Some(control),
                    Some(&sums),
                    &previous_truths,
                    &truths,
                    &rewards,
                    meter,
                )
            }
            .map_err(measure_error)?;
            control = next.ok_or(ProbabilityWitnessError::Refused)?;
            sums = next_sums.ok_or(ProbabilityWitnessError::Refused)?;
            let current = key(
                system,
                reference,
                &state,
                control,
                &sums,
                selected.reward.as_ref(),
                document_limits,
                meter,
                &mut storage,
                cancel,
            )?;
            let offered = if position == 0 {
                &evidence.initial_key
            } else {
                &path.steps[position - 1].post_key
            };
            if offered != &current || independent::control::is_decided(control) {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            bounded::admit_state(&current, &mut seen, &mut storage, limits)?;
            let Some(offered_step) = path.steps.get(position) else {
                return Ok(ProbabilityWitnessReplay::Parity);
            };
            if workload.is_none() && !matches!(offered_step.choice, ProductAction::TerminalStutter)
            {
                if scheduler.get(&current).copied() != Some(&offered_step.choice) {
                    return Err(ProbabilityWitnessError::Refused);
                }
                used.insert(current);
            }
            let refusal = residual_choice(ResidualChoice {
                system,
                state: &state,
                reference,
                control,
                sums: &sums,
                reward: selected.reward.as_ref(),
                offered: offered_step,
                workload,
                scheduler: &scheduler,
                used: &mut used,
                seen: &mut seen,
                edges: &mut edges,
                execution: limits,
                limits: document_limits,
                meter,
                storage: &mut storage,
                cancel,
            })?;
            let (probability, post, next_rewards) = step::replay(
                system,
                &state,
                workload,
                offered_step,
                limits,
                meter,
                &mut storage,
                &mut edges,
                cancel,
                refusal,
                |post, rewards, meter, storage| {
                    let actual = key(
                        system,
                        reference,
                        post,
                        control,
                        &sums,
                        selected.reward.as_ref(),
                        document_limits,
                        meter,
                        storage,
                        cancel,
                    )?;
                    let offered = key(
                        system,
                        reference,
                        &offered_step.post,
                        control,
                        &sums,
                        selected.reward.as_ref(),
                        document_limits,
                        meter,
                        storage,
                        cancel,
                    )?;
                    bounded::retain(
                        rewards.len().saturating_mul(std::mem::size_of::<(
                            filament_exact::Identifier,
                            SemanticValue,
                        )>()),
                        storage,
                        limits,
                    )?;
                    if actual == offered {
                        Ok(Some(crate::probability_certificate::copy_rewards(
                            rewards, meter,
                        )?))
                    } else {
                        Ok(None)
                    }
                },
            )?;
            mass = bounded::arithmetic(
                filament_exact::RationalArithmetic::Multiply(&mass, &probability),
                meter,
                cancel,
            )?;
            check_bits(&mass, limits.max_rational_bits)?;
            previous_truths = truths;
            rewards = next_rewards;
            state = post;
        }
        Ok(ProbabilityWitnessReplay::Parity)
    })
}

#[implements("FR-203-AC-32")]
pub(super) fn replay_subsystem(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    if !matches!(claim.form(), ProbForm::MeanOfFraction { .. }) || !witness.paths.is_empty() {
        return Err(ProbabilityWitnessError::Refused);
    }
    // A time-window fraction over a timed subject is certified on the timed
    // product (FR-204 "Time-window measures").
    if super::super::document::is_timed_witness_claim(system, claim, limits, cancel, work)? {
        return super::super::document::replay_window_subsystem(
            system, claim, witness, limits, cancel, work,
        );
    }
    let subsystem = witness
        .subsystem
        .as_ref()
        .ok_or(ProbabilityWitnessError::Refused)?;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())?;
        let reference = binding.as_ref().map(|binding| &binding.reference);
        if reference != witness.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let selected = replay_control(
            system,
            claim,
            MeasurePayoffKind::Fraction,
            document_limits,
            cancel,
            meter,
            &mut storage,
        )
        .map_err(bounded::document_error)?;
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        let [initial] = initials.as_slice() else {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        };
        let truths = read(
            system,
            &selected.predicates,
            reference,
            initial,
            cancel,
            meter,
        )?;
        let (control, sums) = independent::control::start(&selected.control, &truths, meter)
            .map_err(measure_error)?;
        let control = control.ok_or(ProbabilityWitnessError::Refused)?;
        let sums = sums.ok_or(ProbabilityWitnessError::Refused)?;
        let initial_key = key(
            system,
            reference,
            initial,
            control,
            &sums,
            selected.reward.as_ref(),
            document_limits,
            meter,
            &mut storage,
            cancel,
        )?;
        if initial_key != witness.initial_key
            || key(
                system,
                reference,
                &witness.initial,
                control,
                &sums,
                selected.reward.as_ref(),
                document_limits,
                meter,
                &mut storage,
                cancel,
            )? != initial_key
            || initial.anchor() != witness.initial.anchor()
            || initial.reached_by() != witness.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let deterministic = super::deterministic_scheduler_rows(&witness.scheduler)?;
        step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        let checked = super::super::document::measure::check_mean_refutation(
            system,
            claim,
            &witness.item,
            subsystem.as_bytes(),
            &deterministic,
            document_limits,
            cancel,
            Some(meter),
        )
        .map_err(|error| match error {
            ProbabilityDocumentError::MalformedMember(member)
            | ProbabilityDocumentError::MissingMember(member) => {
                ProbabilityWitnessError::CertificateRejected(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member(member),
                })
            }
            other => bounded::document_error(other),
        })?;
        match checked {
            super::super::document::measure::MeanRefutationCheck::Accepted
            | super::super::document::measure::MeanRefutationCheck::AcceptedBounds(_) => {
                let mut evidence = super::copy_evidence(witness, system, meter)?;
                if let super::super::document::measure::MeanRefutationCheck::AcceptedBounds(
                    policy,
                ) = checked
                {
                    evidence.scheduler = policy
                        .into_iter()
                        .map(|(key, action)| {
                            (
                                key,
                                super::ProbabilisticSchedulerChoice::Deterministic(action),
                            )
                        })
                        .collect();
                }
                poll_cancel(cancel)?;
                Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
                    ReproducedProbabilityWitness {
                        evidence,
                        mass: Some(meter.integer(1)?),
                        undefined: None,
                    },
                )))
            }
            super::super::document::measure::MeanRefutationCheck::Rejected(rejection) => {
                Err(ProbabilityWitnessError::CertificateRejected(rejection))
            }
            super::super::document::measure::MeanRefutationCheck::PolicyParity => {
                Ok(ProbabilityWitnessReplay::Parity)
            }
        }
    })
}
