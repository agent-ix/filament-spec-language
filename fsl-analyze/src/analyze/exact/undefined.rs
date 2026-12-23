// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize the builder's undefined path for independent checked replay.

use super::*;
use crate::engine_kernel::claim_identity::claim_identity;
use crate::exact_probabilistic::{PredicateRole, UndefinedPath, UndefinedRead};
use fsl_eval::automaton::{Monitor, PropertyAutomaton, QualifiedBoundedMonitor};
use fsl_eval::simulation::model::{
    ModelSimState, ModelSimulationRequest, PredicateReading, TimedSystem,
};
use fsl_replay::ProbabilityUndefinedWitness;
use ix_trace_rs::implements;

#[allow(clippy::too_many_arguments)]
#[implements(
    "FR-203-AC-33",
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22"
)]
#[implements("FR-921-AC-29")]
#[implements("FR-1042-AC-11")]
#[implements("FR-940-AC-39")]
#[implements("FR-621-AC-37")]
pub(super) fn run<'exec>(
    simulation: ModelSimulationRequest<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    path: UndefinedPath,
    monitor: Option<Monitor<PropertyAutomaton>>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &'exec ItemExec<'exec>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    // The checked-subject undefined entry is independent of the numerical
    // threshold and covers each supported product-predicate read.
    if !matches!(
        claim.form(),
        ProbForm::Reach { .. }
            | ProbForm::Probability { .. }
            | ProbForm::MeanOfFraction { .. }
            | ProbForm::Quantile { .. }
            | ProbForm::LongRunFraction { .. }
            | ProbForm::ExpectedReward { .. }
            | ProbForm::MeanTime { .. }
    ) {
        return not_yet(NOT_YET);
    }
    let refusal_claim = (!claim.activation().is_each()).then_some(claim);
    let checker = check_subject(&simulation, exec);
    let system = match admit_in_scope(simulation, exec, cancel) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject, exec),
    };
    let checker = match checker {
        Some(Ok(checker)) => checker,
        Some(Err(error)) => return build_refusal(ProductRefusal::Admission(error), subject, exec),
        None => return broken(),
    };
    let built = materialize(&system, claim, &path, monitor, limits, cancel, exec);
    let (mut witness, scheduler) = match built {
        Ok(built) => built,
        Err(ProducerFailure::Invariant) => return broken(),
        Err(ProducerFailure::Stopped(error)) => {
            return failure(error, subject, limits, refusal_claim, exec)
        }
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness.path);
    }
    let replay = checker.replay_undefined(
        &witness.path.item,
        &witness,
        accounting::replay(accounting, limits),
        cancel,
    );
    match replay {
        Ok(ProbabilityWitnessReplay::Reproduced(token)) => {
            let bound = match &claim.form() {
                ProbForm::MeanTime { bound, .. } => {
                    match fsl_replay::shared_wire::ProbabilisticBound::expected_elapsed(
                        bound,
                        exec.bounds(),
                        exec.storage(),
                    ) {
                        Ok(bound) => bound,
                        Err(stop) => {
                            return failure(
                                ProbabilityWitnessError::from(model_graph::kernel_stop(
                                    &exec.ctx(),
                                    cancel,
                                    stop,
                                )),
                                subject,
                                limits,
                                refusal_claim,
                                exec,
                            )
                        }
                    }
                }
                form => {
                    match fsl_replay::shared_wire::ProbabilisticBound::of_claim(
                        form,
                        exec.bounds(),
                        exec.storage(),
                    ) {
                        Ok(Some(bound)) => bound,
                        Ok(None) => return not_yet(NOT_YET),
                        Err(stop) => {
                            return failure(
                                ProbabilityWitnessError::from(model_graph::kernel_stop(
                                    &exec.ctx(),
                                    cancel,
                                    stop,
                                )),
                                subject,
                                limits,
                                refusal_claim,
                                exec,
                            )
                        }
                    }
                }
            };
            let Some(occurrence) = claim.claim().occurrence() else {
                return broken();
            };
            let wire = fsl_replay::probabilistic_undefined_wire(
                &witness,
                occurrence,
                &bound,
                &claim_subject::value_schema(system.input()),
                &|state| {
                    system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec.ctx(),
                        )
                        .ok()
                        .map(|(_, key)| key)
                },
                &scheduler,
            );
            super::refuted_output(token, wire, &system, cancel, exec)
        }
        Ok(ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(error) => failure(error, subject, limits, refusal_claim, exec),
    }
}

#[implements("FR-203-AC-33", "FR-921-AC-29")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
pub(super) fn failure(
    error: ProbabilityWitnessError,
    subject: SubjectLimits<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    claim: Option<fsl_replay::ClaimRef<'_>>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        ProbabilityWitnessError::Subject(error) => {
            build_refusal(ProductRefusal::Admission(*error), subject, exec)
        }
        ProbabilityWitnessError::Build(issue) => settled(*issue, subject, exec),
        ProbabilityWitnessError::Limit { limit, value } => {
            settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec)
        }
        ProbabilityWitnessError::CertificateRejected(rejection) => checked_report(
            Ok(ExactProbabilityCertificateCheck::Rejected(rejection)),
            ExactProbabilityCertificate { values: Vec::new() },
            None,
            None,
            subject,
            exec,
        ),
        ProbabilityWitnessError::Refused => {
            EngineReport::Exact(Box::new(ExactReport::ReplayRefused))
        }
        ProbabilityWitnessError::Stopped(record) => super::stopped(&record),
        ProbabilityWitnessError::Kernel(_) => broken(),
        ProbabilityWitnessError::Graph(error) => match claim {
            Some(claim) => graph_failure_at_claim(error, limits, subject, Some(claim), exec),
            None => graph_failure(error, limits, subject, exec),
        },
    }
}

type SpelledScheduler = Vec<(
    fsl_eval::simulation::StateKey,
    fsl_eval::simulation::model::ScheduledIdentity,
)>;

#[implements("FR-196-AC-13", "FR-202-AC-25", "FR-203-AC-33")]
fn retain_scheduler_choice(
    scheduler: &mut std::collections::BTreeMap<ProbabilityProductKey, fsl_replay::ProductAction>,
    source: ProbabilityProductKey,
    choice: fsl_replay::ProductAction,
) -> Result<(), ProbabilityWitnessError> {
    if let Some(previous) = scheduler.get(&source) {
        if previous != &choice {
            return Err(ProbabilityWitnessError::Refused);
        }
        return Ok(());
    }
    scheduler.insert(source, choice);
    Ok(())
}

#[implements("FR-203-AC-33")]
#[implements("FR-196-AC-12")]
fn materialize<'exec>(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    path: &UndefinedPath,
    monitor: Option<Monitor<PropertyAutomaton>>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    exec: &'exec ItemExec<'exec>,
) -> Result<(ProbabilityUndefinedWitness, SpelledScheduler), ProducerFailure> {
    materialize_inner(system, claim, path, monitor, limits, cancel, exec)
        .map_err(ProducerFailure::from)
}

#[implements("FR-203-AC-33", "FR-196-AC-12", "FR-196-AC-13")]
#[implements("FR-196-AC-13", "FR-202-AC-25", "FR-203-AC-33")]
fn materialize_inner<'exec>(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    path: &UndefinedPath,
    monitor: Option<Monitor<PropertyAutomaton>>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    exec: &'exec ItemExec<'exec>,
) -> Result<(ProbabilityUndefinedWitness, SpelledScheduler), ProbabilityWitnessError> {
    poll_materialization(&exec.ctx(), cancel)?;
    let item = claim_identity(claim).map_err(|_| ProbabilityWitnessError::Refused)?;
    if path.initial_key.binding != path.binding
        || path.key.binding != path.binding
        || path.initial_key.activation_binding != path.key.activation_binding
    {
        return Err(ProbabilityWitnessError::Refused);
    }
    let binding = match (&claim.over(), &path.binding) {
        (None, None) => None,
        (Some(_), Some(selected)) => Some(
            claim_subject::claim_bindings(system, claim, exec)
                .map_err(|error| match error {
                    claim_subject::ClaimSubjectError::Graph(error) => {
                        ProbabilityWitnessError::Graph(error)
                    }
                    claim_subject::ClaimSubjectError::Stopped(record) => {
                        ProbabilityWitnessError::from(ProbabilityDocumentError::Stopped(record))
                    }
                    claim_subject::ClaimSubjectError::Kernel(stop) => {
                        ProbabilityWitnessError::from(ProbabilityDocumentError::Kernel(stop))
                    }
                })?
                .into_iter()
                .find(|binding| &binding.instance == selected)
                .ok_or(ProbabilityWitnessError::Refused)?,
        ),
        _ => return Err(ProbabilityWitnessError::Refused),
    };
    let reference = binding.as_ref().map(|binding| &binding.reference);
    let activation = claim.activation().value_type();
    let instance = match (activation, &path.key.activation_binding) {
        (None, None) => None,
        (Some(value_type), Some(selected)) => {
            let filament_exact::ValueType::Reference(object) = value_type else {
                return Err(ProbabilityWitnessError::Refused);
            };
            let instances = system
                .claim_instances(value_type, exec.bounds(), exec.storage())
                .map_err(|_| ProbabilityWitnessError::Refused)?;
            if !instances.as_slice().contains(selected) {
                return Err(ProbabilityWitnessError::Refused);
            }
            Some(
                system
                    .written_reference(object.clone(), selected, exec.bounds(), exec.storage())
                    .map_err(|record| ProbabilityDocumentError::Stopped(Box::new(record)))?
                    .map_err(|_| ProbabilityWitnessError::Refused)?,
            )
        }
        _ => return Err(ProbabilityWitnessError::Refused),
    };
    let timed = path.key.certificate_state.is_some();
    let measured = fsl_semantics::check::claim_bounded_measure(claim.claim()) && !timed;
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let mut measure_storage = 0;
    let reward = if measured {
        let kind = match claim.form() {
            ProbForm::Quantile { .. } => fsl_replay::MeasurePayoffKind::Satisfied,
            ProbForm::MeanOfFraction { .. } => fsl_replay::MeasurePayoffKind::Fraction,
            _ => fsl_replay::MeasurePayoffKind::Event,
        };
        super::measure_document::measure_objective(
            system,
            claim,
            kind,
            document_limits,
            cancel,
            exec,
            &mut measure_storage,
        )
        .map_err(ProbabilityWitnessError::from)?
        .objective
        .reward
    } else {
        None
    };
    let measure_storage = std::cell::RefCell::new(measure_storage);
    let monitor = match (&claim.form(), monitor) {
        (
            ProbForm::Probability {
                event: Event::Formula { formula, .. },
                ..
            },
            Some(monitor),
        ) => {
            let context = claim_subject::monitor_context(claim, reference)?;
            Some(
                QualifiedBoundedMonitor::from_observation_monitor(
                    formula.formula(),
                    &context,
                    monitor,
                    limits.model.max_automaton_states,
                )
                .map_err(ProbabilityWitnessError::from)?,
            )
        }
        (
            ProbForm::Probability {
                event:
                    Event::Formula {
                        timed_horizon: Some(_),
                        ..
                    },
                ..
            },
            None,
        ) => None,
        (ProbForm::Reach { .. }, None) => None,
        (ProbForm::MeanTime { .. }, None) => None,
        (ProbForm::LongRunFraction { .. } | ProbForm::ExpectedReward { .. }, None) => None,
        (_, None) if measured || timed => None,
        _ => return Err(ProbabilityWitnessError::Refused),
    };
    let key = |state: &crate::exact_probabilistic::ProbKey,
               exec: &'exec ItemExec<'exec>|
     -> Result<ProbabilityProductKey, ProbabilityWitnessError> {
        match monitor.as_ref() {
            Some(monitor) => {
                bounded_product_key(state, reference, monitor, limits.document, cancel)
                    .map_err(ProbabilityWitnessError::from)
            }
            None if state.certificate_state.is_some() => Ok(state
                .certificate_state
                .clone()
                .ok_or(ProbabilityWitnessError::Refused)?),
            None if measured => {
                let mut storage = measure_storage.borrow_mut();
                super::measure_document::measure_product_key(
                    reference,
                    &state.model,
                    state.monitor.ok_or(ProbabilityWitnessError::Refused)?,
                    state
                        .accumulator
                        .as_ref()
                        .ok_or(ProbabilityWitnessError::Refused)?,
                    None,
                    reward.as_ref(),
                    document_limits,
                    exec,
                )
                .map_err(ProbabilityWitnessError::from)
            }
            None => keys::model_state_key(reference, &state.model, limits.document, cancel)
                .map_err(ProbabilityWitnessError::from),
        }
    };
    let initials = system.try_initial(&mut exec.ctx_mut())?;
    let initial_index =
        usize::try_from(path.initial).map_err(|_| ProbabilityWitnessError::Refused)?;
    let initial = initials
        .get(initial_index)
        .ok_or(ProbabilityWitnessError::Refused)?;
    if !target_matches_model(system, &path.initial_key, initial, &exec.ctx())? {
        return Err(ProbabilityWitnessError::Refused);
    }
    let mut measure_source = None;
    let initial_key = if let Some(initial_key) = path.initial_key.certificate_state.clone() {
        initial_key
    } else if path.steps.is_empty() {
        match monitor.as_ref() {
            Some(monitor) => {
                let control = monitor
                    .unread_key()
                    .map_err(ProbabilityWitnessError::from)?;
                keys::formula_state_key(
                    reference,
                    &path.key.model,
                    &control,
                    limits.document,
                    cancel,
                )
                .map_err(ProbabilityWitnessError::from)?
            }
            None => key(&path.key, exec)?,
        }
    } else if monitor.is_some() {
        let ProbForm::Probability {
            event: Event::Formula { formula, .. },
            ..
        } = &claim.form()
        else {
            return Err(ProbabilityWitnessError::Refused);
        };
        let context = claim_subject::monitor_context(claim, reference)?;
        let mut initial_monitor = QualifiedBoundedMonitor::for_observations(
            formula.formula(),
            &context,
            limits.model.max_automaton_states,
        )
        .map_err(ProbabilityWitnessError::from)?;
        let predicate = formula
            .condition(initial_monitor.atom().index())
            .ok_or(ProbabilityWitnessError::Refused)?;
        let readings = system
            .state_predicates(initial, &[(predicate, reference)], &mut exec.ctx_mut())
            .map_err(|stop| {
                ProbabilityWitnessError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
            })?;
        let truth = match readings.as_slice() {
            [PredicateReading::True] => true,
            [PredicateReading::False] => false,
            [PredicateReading::Refused(outcome)] => {
                return Err(ProbabilityWitnessError::Build(Box::new(
                    ExactProbBuildIssue::PredicateShared(std::sync::Arc::clone(outcome)),
                )));
            }
            _ => return Err(ProbabilityWitnessError::Refused),
        };
        let control = initial_monitor
            .start(truth)
            .map_err(ProbabilityWitnessError::from)?;
        let control = initial_monitor
            .key(control)
            .map_err(ProbabilityWitnessError::from)?;
        let (raw, _) = system
            .state_key(
                initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec.ctx(),
            )
            .map_err(|error| witness_key_failure(&exec.ctx(), error))?;
        keys::formula_state_key(reference, &raw, &control, limits.document, cancel)
            .map_err(ProbabilityWitnessError::from)?
    } else if measured {
        let mut storage = measure_storage.borrow_mut();
        let plan_error = plan_fault_error;
        let (mut plan, predicates) = crate::exact_probabilistic::plan::Plan::of(
            claim,
            limits.model.max_automaton_states,
            exec,
        )
        .map_err(plan_error)?;
        let inputs = predicates
            .iter()
            .map(|(_, predicate)| (*predicate, reference))
            .collect::<Vec<_>>();
        let truths = system
            .state_predicates(initial, &inputs, &mut *exec.ctx_mut())
            .map_err(|error| {
                ProbabilityWitnessError::Build(Box::new(
                    fsl_replay::ExactProbBuildIssue::Expansion(error),
                ))
            })?
            .into_iter()
            .map(|reading| match reading {
                PredicateReading::True => Ok(true),
                PredicateReading::False => Ok(false),
                PredicateReading::Refused(outcome) => Err(ProbabilityWitnessError::Build(
                    Box::new(fsl_replay::ExactProbBuildIssue::PredicateShared(outcome)),
                )),
                PredicateReading::Undefined { cause, .. } => Err(ProbabilityWitnessError::from(
                    fsl_replay::ProbabilityDocumentError::UndefinedPredicate(cause),
                )),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (control, sums) = plan.start(&truths, exec).map_err(plan_error)?;
        measure_source = Some((
            control.ok_or(ProbabilityWitnessError::Refused)?,
            sums.clone().ok_or(ProbabilityWitnessError::Refused)?,
        ));
        let raw = system
            .state_key_bytes_with_budget(
                initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec.ctx(),
            )
            .map_err(|error| model_key_failure(&exec.ctx(), error))?;
        charge(exec, &mut storage, document_limits.storage_bytes, raw.len())?;
        super::measure_document::measure_product_key(
            reference,
            &raw,
            control.ok_or(ProbabilityWitnessError::Refused)?,
            sums.as_ref().ok_or(ProbabilityWitnessError::Refused)?,
            None,
            reward.as_ref(),
            document_limits,
            exec,
        )
        .map_err(ProbabilityWitnessError::from)?
    } else {
        let (raw, _) = system
            .state_key(
                initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec.ctx(),
            )
            .map_err(|error| witness_key_failure(&exec.ctx(), error))?;
        keys::model_state_key(reference, &raw, limits.document, cancel)
            .map_err(ProbabilityWitnessError::from)?
    };
    let mut state = initial.clone();
    let timed_system = if timed {
        Some(
            TimedSystem::for_subject(system, claim.subject(), &exec.ctx())
                .map_err(|_| ProbabilityWitnessError::Refused)?,
        )
    } else {
        None
    };
    let timed_initials = timed_system
        .as_ref()
        .map(|timed| timed.initial(&mut exec.ctx_mut()))
        .transpose()?;
    let mut timed_state = None;
    if let Some(initials) = timed_initials {
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let (initial_key, _) = system
            .state_key(initial, identity, &exec.ctx())
            .map_err(|error| witness_key_failure(&exec.ctx(), error))?;
        if let Some(candidate) = initials.into_iter().nth(initial_index) {
            let (candidate_key, _) = system
                .state_key(candidate.discrete(), identity, &exec.ctx())
                .map_err(|error| witness_key_failure(&exec.ctx(), error))?;
            if candidate_key == initial_key {
                timed_state = Some(candidate);
            }
        }
    }
    let timed_time = if path.key.certificate_state.is_some()
        && TimedSystem::for_subject(system, claim.subject(), &exec.ctx()).is_ok()
    {
        let mut total = super::arithmetic::from_integer(exec, &filament_exact::Integer::zero())
            .map_err(|error| {
                ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
            })?;
        for step in &path.steps {
            total = super::arithmetic::add(exec, &total, &step.elapsed).map_err(|error| {
                ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
            })?;
        }
        Some(
            super::arithmetic::owned_copy(exec, &total).map_err(|error| {
                ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
            })?,
        )
    } else {
        None
    };
    let mut steps = Vec::new();
    let step_bytes = path
        .steps
        .len()
        .checked_mul(std::mem::size_of::<ProbabilityWitnessStep>())
        .ok_or(ProbabilityWitnessError::from(
            ProbabilityDocumentError::KeySizeOverflow,
        ))?;
    charge(
        exec,
        &mut measure_storage.borrow_mut(),
        document_limits.storage_bytes,
        step_bytes,
    )?;
    steps.try_reserve_exact(path.steps.len()).map_err(|_| {
        ProbabilityWitnessError::from(ProbabilityDocumentError::KeyEncoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: step_bytes,
            },
        ))
    })?;
    let mut scheduler = std::collections::BTreeMap::new();
    let mut spelled = Vec::new();
    let mut source_key = initial_key.clone();
    for step in &path.steps {
        poll_materialization(&exec.ctx(), cancel)?;
        if step.action.is_none() {
            let (Some(timed), Some(current), Some(choice)) = (
                timed_system.as_ref(),
                timed_state.as_ref(),
                step.choice.as_ref(),
            ) else {
                return Err(ProbabilityWitnessError::Refused);
            };
            let choice = super::canonical_action_with_keys(system, choice, &|target| {
                target
                    .certificate_state
                    .clone()
                    .ok_or(ProbabilityDocumentError::Malformed)
            })
            .map_err(ProbabilityWitnessError::from)?;
            let delayed = timed
                .delay(current, &step.elapsed, &mut exec.ctx_mut())
                .map_err(|_| ProbabilityWitnessError::Refused)?
                .ok_or(ProbabilityWitnessError::Refused)?;
            if !target_matches_model(system, &step.target, delayed.discrete(), &exec.ctx())?
                || step.draw.is_some()
                || step.resolved.is_some()
            {
                return Err(ProbabilityWitnessError::Refused);
            }
            let post_key = key(&step.target, exec)?;
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let post = system
                .clone_state_with_budget(delayed.discrete(), identity, &exec.ctx())
                .map_err(|error| model_key_failure(&exec.ctx(), error))?;
            // The retained delay is charged as working storage.
            charge(
                exec,
                &mut measure_storage.borrow_mut(),
                document_limits.storage_bytes,
                super::candidate::rational_bytes(&step.elapsed),
            )?;
            let elapsed = super::arithmetic::copy_boxed(exec, &step.elapsed).map_err(|error| {
                ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
            })?;
            if let Some(choice_source) = step.choice_source.as_deref() {
                retain_scheduler_choice(&mut scheduler, key(choice_source, exec)?, choice.clone())?;
            }
            steps.push(ProbabilityWitnessStep {
                choice,
                action: None,
                transition: None,
                draw: None,
                post,
                post_key: post_key.clone(),
                resolved: None,
                elapsed,
            });
            source_key = post_key;
            timed_state = Some(delayed);
            continue;
        }
        let Some(action) = step.action.as_ref() else {
            return Err(ProbabilityWitnessError::Refused);
        };
        let choice = match step.choice.as_ref() {
            Some(choice) => super::canonical_action_with_keys(system, choice, &|target| {
                target
                    .certificate_state
                    .clone()
                    .ok_or(ProbabilityDocumentError::Malformed)
            })
            .map_err(ProbabilityWitnessError::from)?,
            None if !timed => fsl_replay::ProductAction::Identity(
                fsl_replay::Schedule::of(system, action)
                    .map_err(|_| ProbabilityWitnessError::Refused)?,
            ),
            None => return Err(ProbabilityWitnessError::Refused),
        };
        let scheduler_source = match step.choice_source.as_deref() {
            Some(source) => Some(key(source, exec)?),
            None if !timed && matches!(claim.scheduler(), ProbScheduler::Every) => {
                Some(source_key.clone())
            }
            None => None,
        };
        let action_for_scheduler =
            fsl_replay_base::product_action::copy_identity(action, exec.bounds(), exec.storage())
                .map_err(|stop| match exec.fail(stop) {
                crate::exact_probabilistic::Fail::Stopped(record) => {
                    ProbabilityWitnessError::Stopped(record)
                }
                crate::exact_probabilistic::Fail::Kernel(stop) => {
                    ProbabilityWitnessError::Kernel(stop)
                }
            })?;
        if let Some(scheduler_source) = scheduler_source {
            retain_scheduler_choice(&mut scheduler, scheduler_source.clone(), choice.clone())?;
            spelled.push((
                if measured || timed_system.is_some() {
                    fsl_eval::simulation::StateKey::from_canonical_bytes(
                        scheduler_source.as_bytes().to_vec(),
                    )
                } else {
                    system
                        .state_key(
                            &state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec.ctx(),
                        )
                        .map_err(|error| witness_key_failure(&exec.ctx(), error))?
                        .1
                },
                action_for_scheduler,
            ));
        }
        let mut matched = None;
        let actions = system
            .actions(&state, &mut exec.ctx_mut())
            .map_err(|stop| {
                ProbabilityWitnessError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
            })?
            .map_err(|_| ProbabilityWitnessError::Refused)?;
        for candidate in actions {
            if &candidate.identity != &**action {
                continue;
            }
            for candidate_draw in candidate.draws {
                if step.draw.as_ref().is_some_and(|draw| {
                    !fsl_eval::simulation::model::same_values(&candidate_draw.random, draw)
                }) {
                    continue;
                }
                for (transition, post) in candidate_draw.successors {
                    if target_matches_model(system, &step.target, &post, &exec.ctx())? {
                        if matched.is_some() {
                            if step.draw.is_some() {
                                return Err(ProbabilityWitnessError::Refused);
                            }
                            continue;
                        }
                        let random = candidate_draw
                            .random
                            .iter()
                            .map(|value| {
                                value
                                    .checked_copy(exec.bounds(), exec.storage())
                                    .map_err(|stop| match exec.fail(stop) {
                                        crate::exact_probabilistic::Fail::Stopped(record) => {
                                            ProbabilityWitnessError::Stopped(record)
                                        }
                                        crate::exact_probabilistic::Fail::Kernel(stop) => {
                                            ProbabilityWitnessError::Kernel(stop)
                                        }
                                    })
                            })
                            .collect::<Result<Vec<_>, _>>()?;
                        matched = Some((transition, post, random));
                    }
                }
            }
        }
        let Some((transition, post, draw)) = matched else {
            return Err(ProbabilityWitnessError::Refused);
        };
        if let (Some(timed), Some(current)) = (timed_system.as_ref(), timed_state.as_ref()) {
            let delayed = timed
                .delay(current, &step.elapsed, &mut exec.ctx_mut())
                .map_err(|_| ProbabilityWitnessError::Refused)?
                .ok_or(ProbabilityWitnessError::Refused)?;
            let post_key = system
                .state_key(
                    &post,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &exec.ctx(),
                )
                .map_err(|error| witness_key_failure(&exec.ctx(), error))?
                .0;
            let mut reached = None;
            let steps = timed
                .steps(&delayed, &mut exec.ctx_mut())
                .map_err(|_| ProbabilityWitnessError::Refused)?;
            for (guarded, next) in steps {
                if guarded.transition() == &transition
                    && system
                        .state_key(
                            guarded.post(),
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec.ctx(),
                        )
                        .map_err(|error| witness_key_failure(&exec.ctx(), error))?
                        .0
                        == post_key
                {
                    if reached.is_some() {
                        return Err(ProbabilityWitnessError::Refused);
                    }
                    reached = Some(next);
                }
            }
            timed_state = Some(reached.ok_or(ProbabilityWitnessError::Refused)?);
        }
        let post_key = key(&step.target, exec)?;
        let resolved = step
            .resolved
            .as_deref()
            .map(|resolved| key(resolved, exec))
            .transpose()?;
        if measured
            && timed_system.is_none()
            && step.resolved.is_some()
            && matches!(claim.scheduler(), ProbScheduler::Every)
        {
            let (control, sums) = measure_source
                .as_ref()
                .ok_or(ProbabilityWitnessError::Refused)?;
            let mut storage = measure_storage.borrow_mut();
            let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
            let raw = system
                .state_key_bytes_with_budget(&state, identity, &exec.ctx())
                .map_err(|error| model_key_failure(&exec.ctx(), error))?;
            charge(exec, &mut storage, document_limits.storage_bytes, raw.len())?;
            let pending = system
                .pending_key_bytes_with_budget(action, &draw, identity, &exec.ctx())
                .map_err(|error| model_key_failure(&exec.ctx(), error))?;
            charge(
                exec,
                &mut storage,
                document_limits.storage_bytes,
                pending.len(),
            )?;
            let pending = super::measure_document::measure_product_key(
                reference,
                &raw,
                *control,
                sums,
                Some(&pending),
                reward.as_ref(),
                document_limits,
                exec,
            )
            .map_err(ProbabilityWitnessError::from)?;
            scheduler.insert(
                pending,
                fsl_replay::ProductAction::PostState(post_key.clone()),
            );
        }
        if measured && timed_system.is_none() {
            measure_source = Some((
                step.target
                    .monitor
                    .ok_or(ProbabilityWitnessError::Refused)?,
                step.target
                    .accumulator
                    .clone()
                    .ok_or(ProbabilityWitnessError::Refused)?,
            ));
        }
        steps.push(ProbabilityWitnessStep {
            choice,
            action: Some(
                fsl_replay_base::product_action::copy_identity(
                    action,
                    exec.bounds(),
                    exec.storage(),
                )
                .map_err(|stop| match exec.fail(stop) {
                    crate::exact_probabilistic::Fail::Stopped(record) => {
                        ProbabilityWitnessError::Stopped(record)
                    }
                    crate::exact_probabilistic::Fail::Kernel(stop) => {
                        ProbabilityWitnessError::Kernel(stop)
                    }
                })?,
            ),
            transition: Some(transition),
            draw: Some(draw),
            post: post.clone(),
            post_key: post_key.clone(),
            resolved,
            elapsed: super::arithmetic::copy_boxed(exec, &step.elapsed).map_err(|error| {
                ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
            })?,
        });
        source_key = post_key;
        state = post;
    }
    let (locus, guarded) = match &path.read {
        UndefinedRead::FractionValue => (fsl_replay::UndefinedLocus::FractionValue, None),
        UndefinedRead::Atom(atom) => (fsl_replay::UndefinedLocus::Atom(*atom), None),
        UndefinedRead::Predicate(PredicateRole::Activation) => {
            (fsl_replay::UndefinedLocus::Activation, None)
        }
        UndefinedRead::Predicate(role) => (
            fsl_replay::UndefinedLocus::ClaimPredicate(match role {
                PredicateRole::Activation => return Err(ProbabilityWitnessError::Refused),
                PredicateRole::From => fsl_replay::ClaimPredicate::From,
                PredicateRole::Until => fsl_replay::ClaimPredicate::Until,
                PredicateRole::Target => fsl_replay::ClaimPredicate::Target,
            }),
            None,
        ),
        UndefinedRead::Contract(contract) => (
            fsl_replay::UndefinedLocus::Contract(contract.clause.clone()),
            contract.guard_of.clone(),
        ),
    };
    let product_state = if path.steps.is_empty() {
        initial_key.clone()
    } else {
        key(&path.key, exec)?
    };
    let time = timed_time
        .as_ref()
        .map(
            |stamp| -> Result<Option<Box<fsl_replay::TimedPoint>>, ProbabilityWitnessError> {
                let (Some(timed), Some(state)) = (timed_system.as_ref(), timed_state.as_ref())
                else {
                    return Ok(None);
                };
                let mut clocks = Vec::new();
                for (place, clock) in timed.places().iter().zip(state.clocks().values()) {
                    let live =
                        timed
                            .live(place, state.discrete(), &exec.ctx())
                            .map_err(|stop| {
                                ProbabilityWitnessError::Build(Box::new(
                                    ExactProbBuildIssue::Expansion(stop),
                                ))
                            })?;
                    if live {
                        clocks.push(super::arithmetic::owned_copy(exec, clock).map_err(
                            |error| {
                                ProbabilityWitnessError::from(super::candidate::arithmetic_error(
                                    error,
                                ))
                            },
                        )?);
                    }
                }
                let stamp = super::arithmetic::owned_copy(exec, stamp).map_err(|error| {
                    ProbabilityWitnessError::from(super::candidate::arithmetic_error(error))
                })?;
                Ok(Some(Box::new(fsl_replay::TimedPoint { stamp, clocks })))
            },
        )
        .transpose()?
        .flatten();
    Ok((
        ProbabilityUndefinedWitness {
            path: ProbabilisticCounterexample {
                item,
                binding: binding.map(|binding| binding.reference),
                instance,
                initial: initial.clone(),
                initial_key,
                scheduler: scheduler
                    .into_iter()
                    .map(|(key, action)| {
                        (
                            key,
                            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
                        )
                    })
                    .collect(),
                paths: vec![ProbabilityWitnessPath { steps }],
                subsystem: None,
            },
            evaluation: fsl_replay::UndefinedEvaluation {
                site: fsl_replay::UndefinedSite {
                    position: path.position,
                    state_key: path.state_key.clone(),
                    locus,
                    transition: guarded,
                    time,
                },
                cause: path.cause.clone(),
            },
            product_state,
        },
        spelled,
    ))
}

/// One poll of the execution context between materialization steps: a
/// cancellation settles as cancelled, any other stop as its record.
#[implements("FR-203-AC-33")]
fn poll_materialization(
    exec: &EvalContext<'_>,
    cancel: &Cancel,
) -> Result<(), ProbabilityWitnessError> {
    if let Some(cause) = cancel.tripped() {
        return Err(ProbabilityWitnessError::Graph(
            ExactProbabilityGraphError::Cancelled(cause),
        ));
    }
    exec.poll()
        .map_err(|record| ProbabilityWitnessError::from(ProbabilityDocumentError::Stopped(record)))
}

/// A state key's failure: an encoding refusal refuses the witness, a stop
/// keeps its record.
fn witness_key_failure(
    exec: &EvalContext<'_>,
    error: fsl_eval::simulation::StateKeyError,
) -> ProbabilityWitnessError {
    match error {
        fsl_eval::simulation::StateKeyError::Encoding(_) => ProbabilityWitnessError::Refused,
        fsl_eval::simulation::StateKeyError::Stopped(stop) => {
            ProbabilityWitnessError::from(super::candidate::stop_error(exec, stop))
        }
        fsl_eval::simulation::StateKeyError::NotAStop(stop) => {
            ProbabilityWitnessError::from(super::candidate::stop_error(exec, stop.0))
        }
    }
}

/// A budgeted model key's refusal, its stop kept as its record.
fn model_key_failure(
    exec: &EvalContext<'_>,
    error: fsl_eval::simulation::model::ModelKeyError,
) -> ProbabilityWitnessError {
    ProbabilityWitnessError::from(super::candidate::key_refusal(exec, error))
}

/// Charge `bytes` of retained witness storage against the document's bound.
fn charge(
    exec: &ItemExec<'_>,
    storage: &mut u64,
    storage_bound: u64,
    bytes: usize,
) -> Result<(), ProbabilityWitnessError> {
    let mut admission = super::candidate::NativeProbabilityAdmission::new(exec);
    let next = storage
        .checked_add(u64::try_from(bytes).map_err(|_| {
            ProbabilityWitnessError::from(ProbabilityDocumentError::KeySizeOverflow)
        })?)
        .ok_or_else(|| ProbabilityWitnessError::from(ProbabilityDocumentError::KeySizeOverflow))?;
    if next > storage_bound {
        return Err(ProbabilityWitnessError::Limit {
            limit: fsl_replay::ModelCheckLimit::CertificateMaxWorkingBytes,
            value: storage_bound,
        });
    }
    admission
        .reserve(bytes)
        .map_err(|_| ProbabilityWitnessError::from(admission.denied()))?;
    *storage = next;
    Ok(())
}

#[implements("FR-203-AC-33")]
fn target_matches_model(
    system: &ModelSystem<'_>,
    target: &crate::exact_probabilistic::ProbKey,
    state: &ModelSimState,
    exec: &EvalContext<'_>,
) -> Result<bool, ProbabilityWitnessError> {
    let (raw, _) = system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec,
        )
        .map_err(|error| witness_key_failure(exec, error))?;
    let Some(certificate) = target.certificate_state.as_ref() else {
        return Ok(raw == target.model);
    };
    let value: serde_json::Value = serde_json::from_slice(certificate.as_bytes())
        .map_err(|_| ProbabilityWitnessError::Refused)?;
    let Some(discrete) = value
        .get(4)
        .and_then(|model| model.get(1))
        .and_then(|timed| timed.get(1))
    else {
        return Ok(false);
    };
    let expected = serde_json::to_vec(discrete).map_err(|_| ProbabilityWitnessError::Refused)?;
    Ok(raw == expected)
}

enum ProducerFailure {
    Invariant,
    Stopped(ProbabilityWitnessError),
}
impl From<ProbabilityWitnessError> for ProducerFailure {
    fn from(error: ProbabilityWitnessError) -> Self {
        match error {
            ProbabilityWitnessError::Refused
            | ProbabilityWitnessError::Graph(
                ExactProbabilityGraphError::ExpansionRefused
                | ExactProbabilityGraphError::MissingSuccessor
                | ExactProbabilityGraphError::UnsupportedInitial
                | ExactProbabilityGraphError::ClaimNotBound,
            ) => Self::Invariant,
            error => Self::Stopped(error),
        }
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;
    use crate::exact_probabilistic::{ProbBuild, ProductRequest};
    use ix_trace_rs::trace;

    #[trace("FR-196-AC-8", "FR-196-AC-13", "FR-202-AC-24", "FR-203-AC-33")]
    #[trace("FR-202-AC-25")]
    #[test]
    fn materialization_preserves_first_tied_read_and_emits_no_automatic_scheduler_entry() {
        let world = crate::timed_world::world_with_mode(
            &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
             profile d = \"filament.value.integer-division.truncating/v1\";\n",
            &format!("{}\n\
                function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
                pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                post APost using v on M::Call::a {{ self.phase = 1 }}\n\
                pre B using v on M::Call::b {{ self.phase = 0 }}\n\
                delay M::Call::a ~ discrete {{ 1 ms: 1 }};\n\
                delay M::Call::b ~ discrete {{ 1 ms: 1 }};\n\
                workload W on M {{ weight Call::a = 1; weight Call::b = 1; }}\n\
                probabilistic Q using inf on M over (c: M::Call) under W on origin {{ \
                long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}\n\
                probabilistic EveryQ using inf on M over (c: M::Call) under every scheduler on origin {{ \
                long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay >= rational(1,2) }}", crate::timed_world::DENSE),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
        let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
        let cancel = Cancel::new();
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = ItemExec::new(root.exec(), u64::MAX);
        let ProbBuild::Undefined(path) = crate::exact_probabilistic::build_product(
            ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                limits: limits.clone(),
            },
            &exec,
            &cancel,
            candidate::NativeProbabilityOperations,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error)) else {
            panic!("first actual undefined post");
        };
        let system = world.system();
        let (witness, spelled) =
            materialize_inner(&system, claim, &path, None, &limits, &cancel, &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(witness.evaluation.site.position, path.position);
        assert_eq!(witness.evaluation.cause, path.cause);
        assert_eq!(
            witness.product_state,
            *path.key.certificate_state.as_ref().unwrap()
        );
        assert!(witness.path.scheduler.is_empty() && spelled.is_empty());
        let step = &witness.path.paths[0].steps[0];
        assert!(step.draw.as_ref().is_some_and(Vec::is_empty));
        let key: serde_json::Value =
            serde_json::from_slice(witness.product_state.as_bytes()).unwrap();
        assert_eq!(key[7][0], "tied");
        assert_eq!(key[7][1].as_array().unwrap().len(), 1);
        let mut changed = path.clone();
        changed.initial = u32::MAX;
        match materialize_inner(&system, claim, &changed, None, &limits, &cancel, &exec) {
            Err(ProbabilityWitnessError::Refused) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(_) => panic!("the invalid initial-state witness is refused"),
        }
        let mut missing_choice = path.clone();
        missing_choice.steps[0].choice = None;
        match materialize_inner(
            &system,
            claim,
            &missing_choice,
            None,
            &limits,
            &cancel,
            &exec,
        ) {
            Err(ProbabilityWitnessError::Refused) => {}
            Err(other) => std::panic::panic_any(other),
            Ok(_) => panic!("a timed receipt cannot fall back to Identity(selected)"),
        }

        let every_claim = crate::test_claims::claim_ref(world.package.checker_record(), "EveryQ");
        let ProbBuild::Undefined(every_path) = crate::exact_probabilistic::build_product(
            ProductRequest {
                subject: fsl_eval::model_subject::ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim: every_claim,
                limits: limits.clone(),
            },
            &exec,
            &cancel,
            candidate::NativeProbabilityOperations,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error)) else {
            panic!("Every A reaches the same actual undefined read");
        };
        let (every_witness, _) = materialize_inner(
            &system,
            every_claim,
            &every_path,
            None,
            &limits,
            &cancel,
            &exec,
        )
        .unwrap_or_else(|error| std::panic::panic_any(error));
        let decision = every_path
            .steps
            .iter()
            .find_map(|step| step.choice_source.as_deref())
            .expect("the original Every tied graph has a real choice");
        assert_eq!(
            every_witness.path.scheduler.len(),
            1,
            "automatic Given and forced physical continuation do not create scheduler rows"
        );
        assert_eq!(
            every_witness.path.scheduler[0].0,
            *decision.certificate_state.as_ref().unwrap()
        );
        assert_ne!(every_witness.path.scheduler[0].0, every_witness.path.initial_key, "the row belongs to the genuine tied pre-choice key, not the earlier automatic race root");
    }

    #[trace("FR-202-AC-25")]
    #[test]
    fn original_scheduler_key_cannot_be_overwritten_by_a_later_hop_receipt() {
        let world = crate::timed_world::world(
            &crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[])]),
            "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
            &format!("{}\nprobabilistic Q using inf on M under every scheduler on origin {{ long_run_fraction holds(true) weighted by delay >= rational(1,2) }}", crate::timed_world::DENSE),
        );
        let system = world.system();
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let initial = system
            .try_initial(&mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .remove(0);
        let (raw, _) = system
            .state_key(
                &initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec,
            )
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let key = keys::model_state_key(None, &raw, limits.document, &cancel)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let actions = system
            .actions(&initial, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error))
            .unwrap_or_else(|undecided| std::panic::panic_any(undecided));
        assert_eq!(actions.len(), 2);
        let first = fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &actions[0].identity).unwrap(),
        );
        let second = fsl_replay::ProductAction::Identity(
            fsl_replay::Schedule::of(&system, &actions[1].identity).unwrap(),
        );
        let mut scheduler = std::collections::BTreeMap::new();
        retain_scheduler_choice(&mut scheduler, key.clone(), first.clone()).unwrap();
        retain_scheduler_choice(&mut scheduler, key.clone(), first.clone()).unwrap();
        assert!(matches!(
            retain_scheduler_choice(&mut scheduler, key.clone(), second),
            Err(ProbabilityWitnessError::Refused)
        ));
        assert_eq!(scheduler.get(&key), Some(&first));
    }

    /// QSL-4271 FND-001: a plan translation stopped by cancellation settles as
    /// that stop, not as a refused witness. No owning AC: FR-203-AC-33 states
    /// the replay outcome, this asserts only the mapping.
    #[test]
    fn a_plan_translation_stopped_by_cancel_is_not_a_refused_witness() {
        use crate::engine_kernel::formula_monitor::PlanFault;
        use fsl_eval::automaton::AutomatonError;
        let cancelled = plan_fault_error(PlanFault::Automaton(AutomatonError::Cancelled(
            filament_exact::CancelCause::Requested,
        )));
        assert!(matches!(
            cancelled,
            ProbabilityWitnessError::Graph(ExactProbabilityGraphError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
    }
}

/// The witness error of a plan fault.
fn plan_fault_error(
    error: crate::engine_kernel::formula_monitor::PlanFault,
) -> ProbabilityWitnessError {
    use crate::engine_kernel::formula_monitor::PlanFault;
    match error {
        PlanFault::Measure(error) => {
            ProbabilityWitnessError::from(fsl_replay::ProbabilityDocumentError::from(error))
        }
        PlanFault::Broken(invariant) => {
            ProbabilityWitnessError::from(fsl_replay::ProbabilityDocumentError::from(
                fsl_eval::probabilistic::MeasureError::Broken(invariant),
            ))
        }
        PlanFault::Automaton(fsl_eval::automaton::AutomatonError::Cancelled(cause)) => {
            ProbabilityWitnessError::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        PlanFault::Automaton(_) | PlanFault::TimedFormShape { .. } => {
            ProbabilityWitnessError::Refused
        }
    }
}
