// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202 finite event-position witness replay, independent of solver products.

use super::*;
use crate::probability_certificate::bounded_monitor::{
    BoundedMonitor, Handle, MonitorError, Verdict,
};
use filament_checked::model::probabilistic::Event;
use ix_trace_rs::implements;

#[implements("FR-203-AC-32", "FR-1051-AC-25")]
#[implements("FR-202-AC-50")]
pub(super) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let ProbForm::Probability {
        bound,
        event:
            Event::Formula {
                formula,
                horizon,
                timed_horizon: None,
                ..
            },
    } = &claim.form()
    else {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
    };
    let fair_unbounded_eventual = !claim.fairness().is_empty()
        && *claim.scheduler() == filament_checked::model::probabilistic::ProbScheduler::Every
        && *horizon == 0
        && matches!(
            formula
                .formula()
                .nodes()
                .get(formula.formula().root().index()),
            Some(filament_checked::model::temporal::FormulaNode::Unary {
                operator: filament_checked::model::temporal::UnaryTemporal::Eventually,
                interval: None,
                ..
            })
        )
        && fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(filament_checked::model::temporal::TemporalProfile::InfiniteTrace);
    match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => {
            check_bits(threshold, limits.max_rational_bits)?
        }
    }
    if !claim.fairness().is_empty() && !fair_unbounded_eventual
        || !super::untimed(system, claim, limits, cancel, work)?
    {
        return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
    }
    let own_bounds = ProbabilityBounds::new(&ProbabilityDocumentLimits::for_exact(limits), cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let binding = super::claim_binding_with_meter(system, claim, meter)?;
        let reference = binding.as_ref().map(|binding| &binding.reference);
        if reference != witness.binding.as_ref() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let context = probabilistic_formula_monitor_context(system, claim, reference)?;
        let mut monitor = BoundedMonitor::new(
            formula.formula(),
            &context,
            limits.model.max_automaton_states,
        )
        .map_err(monitor_error)?;
        let predicate = formula
            .condition(monitor.atom().index())
            .ok_or(ExactProbabilityGraphError::UnsupportedClaimForm)?;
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
        let initials =
            system
                .try_initial(&mut meter.ctx_mut())
                .map_err(|failure| match failure {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        ProbabilityWitnessError::from(meter.stop_record_error(record))
                    }
                    failure => ExactProbabilityGraphError::NativeConstruction(failure).into(),
                })?;
        if initials.is_empty() {
            return Err(ExactProbabilityGraphError::UnsupportedInitial.into());
        }
        let key_of = |state: &ModelSimState, control: Handle, monitor: &BoundedMonitor| {
            let (bytes, _) = system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &meter.ctx(),
                )
                .map_err(|error| match error {
                    fsl_eval::simulation::StateKeyError::Stopped(stop) => {
                        ProbabilityWitnessError::from(meter.stop_record_error(stop))
                    }
                    fsl_eval::simulation::StateKeyError::Encoding(_) => {
                        ExactProbabilityGraphError::ExpansionRefused.into()
                    }
                    fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
                        ProbabilityWitnessError::from(expansion(
                            crate::state_key_failure(failure),
                            meter,
                        ))
                    }
                })?;
            let monitor_key = monitor.key(control).map_err(monitor_error)?;
            model_product_key(
                reference,
                &bytes,
                Some(&monitor_key),
                limits.document,
                cancel,
            )
            .map_err(document_error)
        };
        // The witness identifies one start by its canonical product key and
        // content. A refutation of one start is sufficient for FR-203's
        // min/max aggregate across initial states.
        let mut selected = None;
        for (index, initial) in initials.iter().enumerate() {
            if index > 0 {
                visit(meter, cancel)?;
            } else {
                poll_cancel(cancel)?;
            }
            if initial.anchor() != witness.initial.anchor()
                || initial.reached_by() != witness.initial.reached_by()
            {
                continue;
            }
            let root = monitor
                .start(observes(
                    system, predicate, reference, initial, cancel, meter,
                )?)
                .map_err(monitor_error)?;
            let root_key = key_of(initial, root, &monitor)?;
            if root_key == witness.initial_key
                && key_of(&witness.initial, root, &monitor)? == root_key
            {
                selected = Some((initial, root, root_key));
                break;
            }
        }
        let Some((initial, root, root_key)) = selected else {
            return Err(ProbabilityWitnessError::Refused);
        };
        let mut seen = BTreeSet::new();
        let mut visited_choices = BTreeSet::new();
        let mut transition_count = 0usize;
        let mut storage = 0u64;
        let mut mass = meter.integer(0)?;
        // A cylinder includes its semantic choice and draw, even when several
        // disjoint draws produce exactly the same model and monitor state.
        let mut cylinders: Vec<&ProbabilityWitnessPath> = Vec::new();
        let deterministic = super::deterministic_scheduler_rows(&witness.scheduler)?;
        let scheduler = step::scheduler(&deterministic, limits, meter, &mut storage, cancel)?;
        for path in &witness.paths {
            poll_cancel(cancel)?;
            let mut state = system
                .clone_state_within(
                    initial,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    meter.bounds(),
                    meter.storage(),
                )
                .map_err(|error| ProbabilityWitnessError::from(meter.key_refusal(error)))?;
            let mut control = root;
            let mut key = root_key.clone();
            let mut probability = meter.integer(1)?;
            for step in &path.steps {
                poll_cancel(cancel)?;
                if step.resolved.is_some() {
                    return Err(ProbabilityWitnessError::Refused);
                }
                admit_state(&key, &mut seen, &mut storage, limits)?;
                if !matches!(
                    monitor.state(control).map_err(monitor_error)?,
                    Verdict::Open { .. }
                ) {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
                if workload.is_none() && scheduler.get(&key).copied() != Some(&step.choice) {
                    return Err(ProbabilityWitnessError::Refused);
                }
                visited_choices.insert(key.clone());
                let (step_mass, post, (next, post_key)) = step::replay(
                    system,
                    &state,
                    workload,
                    step,
                    limits,
                    meter,
                    &mut storage,
                    &mut transition_count,
                    cancel,
                    step::ActionRefusal::ExpansionRefused,
                    |post, _, _, _| {
                        let next = monitor
                            .step(
                                control,
                                observes(system, predicate, reference, post, cancel, meter)?,
                            )
                            .map_err(monitor_error)?;
                        let post_key = key_of(post, next, &monitor)?;
                        Ok((post_key == step.post_key
                            && key_of(&step.post, next, &monitor)? == post_key)
                            .then_some((next, post_key)))
                    },
                )?;
                probability = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&probability, &step_mass),
                    meter,
                    cancel,
                )?;
                check_bits(&probability, limits.max_rational_bits)?;
                retain(post_key.as_bytes().len(), &mut storage, limits)?;
                state = post;
                control = next;
                key = post_key;
            }
            admit_state(&key, &mut seen, &mut storage, limits)?;
            let mut verdict = monitor.state(control).map_err(monitor_error)?;
            if matches!(verdict, Verdict::Open { .. }) {
                let mut issue = None;
                let distributions =
                    model_distributions(system, &state, workload, cancel, meter, &mut |failure| {
                        issue = Some(failure)
                    })
                    .map_err(|error| {
                        issue.map_or(ProbabilityWitnessError::Graph(error), |issue| {
                            ProbabilityWitnessError::Build(Box::new(issue))
                        })
                    })?;
                if !distributions.is_empty() {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
                verdict = monitor.terminal(control).map_err(monitor_error)?;
            }
            if !matches!(
                (bound, verdict),
                (Bound::AtMost(_), Verdict::Accept) | (Bound::AtLeast(_), Verdict::Reject)
            ) {
                return Ok(ProbabilityWitnessReplay::Parity);
            }
            for previous in &cylinders {
                poll_cancel(cancel)?;
                let mut prefix = true;
                for (a, b) in previous.steps.iter().zip(&path.steps) {
                    poll_cancel(cancel)?;
                    if a.action != b.action
                        || a.transition != b.transition
                        || !super::same_draw(&a.draw, &b.draw)
                        || a.post_key != b.post_key
                    {
                        prefix = false;
                        break;
                    }
                }
                if prefix {
                    return Ok(ProbabilityWitnessReplay::Parity);
                }
            }
            retain(
                std::mem::size_of::<&ProbabilityWitnessPath>(),
                &mut storage,
                limits,
            )?;
            cylinders.push(path);
            mass = arithmetic(
                filament_exact::RationalArithmetic::Add(&mass, &probability),
                meter,
                cancel,
            )?;
            check_bits(&mass, limits.max_rational_bits)?;
        }
        if scheduler.keys().any(|key| !visited_choices.contains(*key)) {
            return Err(ProbabilityWitnessError::Refused);
        }
        if fair_unbounded_eventual {
            let rows = super::deterministic_scheduler_rows(&witness.scheduler)?;
            if !super::super::document::fair_scheduler_is_fair(
                system,
                system
                    .input()
                    .source_probabilistic
                    .ok_or(ProbabilityWitnessError::Refused)?
                    .claims(),
                &witness.item,
                &rows,
                ProbabilityDocumentLimits::for_exact(limits),
                cancel,
            )? {
                return Err(ProbabilityWitnessError::Refused);
            }
        }
        let threshold = match bound {
            Bound::AtMost(threshold) => meter.copy(threshold)?,
            Bound::AtLeast(threshold) => arithmetic(
                filament_exact::RationalArithmetic::Subtract(&meter.integer(1)?, threshold),
                meter,
                cancel,
            )?,
        };
        check_bits(&threshold, limits.max_rational_bits)?;
        if meter.le(&mass, &threshold)? {
            return Ok(ProbabilityWitnessReplay::Parity);
        }
        let evidence = super::copy_evidence(witness, system, meter)?;
        poll_cancel(cancel)?;
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness {
                evidence,
                mass: Some(mass),
                undefined: None,
            },
        )))
    })
}

pub(super) fn admit_state(
    key: &ProbabilityProductKey,
    seen: &mut BTreeSet<ProbabilityProductKey>,
    storage: &mut u64,
    limits: &ExactProbLimits,
) -> Result<(), ProbabilityWitnessError> {
    if seen.contains(key) {
        return Ok(());
    }
    if seen.len() >= limits.model.limits.max_states {
        return Err(ExactProbabilityGraphError::LimitReached.into());
    }
    retain(key.as_bytes().len(), storage, limits)?;
    seen.insert(key.clone());
    Ok(())
}

pub(super) fn retain(
    bytes: usize,
    storage: &mut u64,
    limits: &ExactProbLimits,
) -> Result<(), ProbabilityWitnessError> {
    *storage = storage.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
    if *storage > limits.document.storage_bytes {
        return Err(ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: limits.document.storage_bytes,
        });
    }
    Ok(())
}
pub(super) fn visit(
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<(), ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    meter.visit().map_err(document_error)
}
pub(super) fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Rational, ProbabilityWitnessError> {
    poll_cancel(cancel)?;
    meter
        .finish(meter.arithmetic(operation))
        .map_err(|error| match error {
            ProbabilityDocumentError::Stopped(stop) => ProbabilityWitnessError::Stopped(stop),
            _ => ProbabilityWitnessError::Refused,
        })
}
pub(super) fn document_error(error: ProbabilityDocumentError) -> ProbabilityWitnessError {
    error.into()
}

pub(super) fn monitor_error(error: MonitorError) -> ProbabilityWitnessError {
    match error {
        MonitorError::Unsupported => ExactProbabilityGraphError::UnsupportedClaimForm.into(),
        MonitorError::StateLimit { limit } => ProbabilityWitnessError::Limit {
            limit: ModelCheckLimit::ExactProbMaxAutomatonStates,
            value: limit,
        },
        MonitorError::UnknownState | MonitorError::Key => {
            ExactProbabilityGraphError::ExpansionRefused.into()
        }
    }
}
