// SPDX-License-Identifier: AGPL-3.0-or-later
//! A finite policy lower bound and its original TS-5 observation continuation.

use super::*;
use crate::exact_probabilistic::{
    ActionChoice, EntryChoice, ProductAction, SchedulerChoice, WitnessScope,
};
use ix_trace_rs::implements;

#[implements("FR-201-AC-81", "FR-201-AC-82", "FR-202-AC-3", "FR-204-AC-22")]
#[implements("FR-1042-AC-11")]
pub(super) fn refute<'borrow, 'ctx>(
    product: &ProbProduct,
    targets: &[bool],
    request: &chain_search::Refutation<'_, '_, '_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &'borrow mut ItemExec<'ctx>,
) -> Option<EngineReport>
where
    'ctx: 'borrow,
{
    let ProbForm::MeanTime {
        bound: Bound::AtMost(threshold),
        ..
    } = &request.claim.form()
    else {
        return None;
    };
    if request.route != TimedProbabilityRoute::Digital || !request.claim.fairness().is_empty() {
        return None;
    }
    let (_, _, start) = single_initial(&product.initial)?;
    let mut cx = proof_document::Cx::new(request.document_limits, exec);
    if let Err(error) = cx.charge(
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Option<SchedulerChoice>>()),
    ) {
        return Some(document_failure(error, request.subject, cx.exec));
    }
    let mut policy = Vec::with_capacity(product.states.len());
    let zero = match arithmetic::from_integer(cx.exec, &0_i64.into()) {
        Ok(zero) => zero,
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => return Some(stopped(&record)),
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return Some(broken()),
    };
    for state in product.ids() {
        if let Err(record) = exec.poll() {
            return Some(stopped(&record));
        }
        if let Err(error) = cx.tick() {
            return Some(document_failure(error, request.subject, cx.exec));
        }
        let edges = product.outgoing(state);
        let choices = match crate::exact_probabilistic::choices_at(product, state, exec) {
            Ok(choices) => choices,
            Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                return Some(stopped(&record))
            }
            Err(crate::exact_probabilistic::Fail::Kernel(_)) => return Some(broken()),
        };
        let action = |wanted: &ProductAction| {
            choices
                .iter()
                .position(|choice| crate::exact_probabilistic::same_action(choice, wanted))
                .map(ActionChoice)
        };
        let selected = if let Some(enter) = action(&ProductAction::EnterIdleDelay) {
            SchedulerChoice::Deterministic(enter)
        } else {
            let delay = action(&ProductAction::IdleDelay)?;
            let mut self_delay = false;
            let mut goal_observation = false;
            for edge in edges {
                let relevant_delay =
                    matches!(edge.choice, ProductAction::IdleDelay) && edge.to == state;
                let relevant_goal = matches!(edge.choice, ProductAction::IdleObserve)
                    && targets.get(edge.to.index()) == Some(&true);
                if !relevant_delay && !relevant_goal {
                    continue;
                }
                let positive = match arithmetic::compare(cx.exec, &edge.probability, &zero) {
                    Ok(ordering) => ordering == std::cmp::Ordering::Greater,
                    Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                        return Some(stopped(&record))
                    }
                    Err(crate::exact_probabilistic::Fail::Kernel(_)) => return Some(broken()),
                };
                self_delay |= relevant_delay && positive;
                goal_observation |= relevant_goal && positive;
            }
            if self_delay && goal_observation {
                let observe = action(&ProductAction::IdleObserve)?;
                if let Err(error) = cx.charge(2 * std::mem::size_of::<(ActionChoice, Rational)>()) {
                    return Some(document_failure(error, request.subject, cx.exec));
                }
                SchedulerChoice::Randomized(vec![
                    (
                        delay,
                        match cx.exec.small(3, 4) {
                            Ok(value) => value,
                            Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                                return Some(stopped(&record))
                            }
                            Err(crate::exact_probabilistic::Fail::Kernel(_)) => {
                                return Some(broken())
                            }
                        },
                    ),
                    (
                        observe,
                        match cx.exec.small(1, 4) {
                            Ok(value) => value,
                            Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                                return Some(stopped(&record))
                            }
                            Err(crate::exact_probabilistic::Fail::Kernel(_)) => {
                                return Some(broken())
                            }
                        },
                    ),
                ])
            } else {
                SchedulerChoice::Deterministic(delay)
            }
        };
        policy.push(Some(selected));
    }
    for state in &product.states {
        if let Err(error) = cx.tick().and_then(|()| {
            cx.charge(
                std::mem::size_of::<crate::exact_probabilistic::ProbKey>().saturating_add(
                    state
                        .certificate_state
                        .as_ref()
                        .map_or(state.model.len(), |key| key.as_bytes().len())
                        .saturating_mul(4),
                ),
            )
        }) {
            return Some(document_failure(error, request.subject, cx.exec));
        }
    }
    for edge in &product.edges {
        if let Err(error) = cx.tick().and_then(|()| {
            cx.charge(
                std::mem::size_of::<crate::exact_probabilistic::ProbEdge>().saturating_add(
                    edge.rewards.len().saturating_mul(std::mem::size_of::<(
                        filament_exact::Identifier,
                        filament_exact::Value,
                    )>()),
                ),
            )
        }) {
            return Some(document_failure(error, request.subject, cx.exec));
        }
    }
    let chain =
        match crate::exact_probabilistic::induced_fair_randomized_chain(product, &policy, cx.exec) {
            Ok(chain) => chain,
            Err(crate::exact_probabilistic::FairProductError::Product(
                UnboundedError::Stopped(record),
            )) => return Some(stopped(&record.0)),
            Err(_) => return Some(broken()),
        };
    let solved = match decide_expected_reward(
        &chain,
        targets,
        crate::exact_probabilistic::ELAPSED_REWARD,
        UnboundedObjective::Min,
        request.limits,
        cx.exec,
    ) {
        Ok(solved) => solved,
        Err(error) => {
            return Some(unbounded_failure(
                error,
                request.limits,
                request.subject,
                cx.exec,
            ));
        }
    };
    let ExtRational::Finite(value) = solved.values.get(start.index())? else {
        return None;
    };
    match arithmetic::compare(cx.exec, value, threshold) {
        Ok(std::cmp::Ordering::Greater) => {}
        Ok(_) => return None,
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => return Some(stopped(&record)),
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return Some(broken()),
    }
    let included = mean_time_reachable_before_target(&chain, targets)?;
    let rank_policy = vec![Some(0); chain.states.len()];
    let mut ranking = mean_time_ranking(&chain, targets, &included, &rank_policy, cx.exec)?;
    let mut certificate = match certificate_of(
        &chain,
        request.binding,
        &solved.values,
        fsl_replay::ProbabilityDocumentIoLimits {
            bytes: request.document_limits.bytes,
            storage_bytes: request.document_limits.storage_bytes,
        },
        request.cancel,
        cx.exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return Some(document_failure(error, request.subject, cx.exec)),
    };
    let named = chain
        .states
        .iter()
        .enumerate()
        .filter(|(at, _)| included[*at] && !targets[*at])
        .filter_map(|(_, state)| state.certificate_state.clone())
        .collect::<std::collections::BTreeSet<_>>();
    certificate.values.retain(|row| named.contains(&row.state));
    ranking.retain(|(key, _)| named.contains(key));
    let entries = match crate::exact_probabilistic::witness_scheduler(
        product,
        &policy,
        WitnessScope::EveryScheduler,
        *start,
        &vec![false; targets.len()],
        request.limits,
        cx.exec,
    ) {
        Ok(entries) => entries,
        Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
            return Some(settled(
                ExactProbBuildIssue::Limit { limit, value },
                request.subject,
                cx.exec,
            ))
        }
        Err(crate::exact_probabilistic::WitnessError::Stopped(record)) => {
            return Some(stopped(&record.0))
        }
        Err(_) => return Some(broken()),
    };
    let mut scheduler = Vec::with_capacity(entries.len());
    for (state, choice) in entries {
        let Some(key) = product
            .states
            .get(state.index())
            .and_then(|state| state.certificate_state.clone())
        else {
            return Some(broken());
        };
        let choice = match choice {
            EntryChoice::Action(action) => {
                let action = match replay_action(request.system, &action) {
                    Ok(Some(action)) => action,
                    Ok(None) => return Some(broken()),
                    Err(error) => {
                        return Some(document_failure(
                            super::schedule_failure(error),
                            request.subject,
                            exec,
                        ));
                    }
                };
                fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action)
            }
            EntryChoice::Randomized(alternatives) => {
                let mut copied = Vec::with_capacity(alternatives.len());
                for (action, weight) in alternatives {
                    let action = match replay_action(request.system, &action) {
                        Ok(Some(action)) => action,
                        Ok(None) => return Some(broken()),
                        Err(error) => {
                            return Some(document_failure(
                                super::schedule_failure(error),
                                request.subject,
                                exec,
                            ));
                        }
                    };
                    let copy_bytes = std::mem::size_of::<Rational>().saturating_add(
                        usize::try_from(
                            weight
                                .numerator()
                                .magnitude_bits()
                                .saturating_add(weight.denominator().magnitude_bits())
                                .saturating_add(7)
                                / 8,
                        )
                        .unwrap_or(usize::MAX),
                    );
                    if let Err(error) = cx.charge(copy_bytes) {
                        return Some(document_failure(error, request.subject, cx.exec));
                    }
                    let weight = match arithmetic::owned_copy(cx.exec, &weight) {
                        Ok(weight) => weight,
                        Err(failure) => {
                            let error = match failure {
                                crate::exact_probabilistic::Fail::Stopped(record) => {
                                    ProbabilityDocumentError::Stopped(record)
                                }
                                crate::exact_probabilistic::Fail::Kernel(stop) => {
                                    ProbabilityDocumentError::Kernel(stop)
                                }
                            };
                            return Some(document_failure(error, request.subject, cx.exec));
                        }
                    };
                    copied.push((action, weight));
                }
                fsl_replay::ProbabilisticSchedulerChoice::Randomized(copied)
            }
        };
        scheduler.push((key, choice));
    }
    scheduler.sort_by(|left, right| left.0.cmp(&right.0));
    let policy = scheduler
        .iter()
        .map(|(key, choice)| {
            fsl_replay::write_scheduler_choice(choice, request.document_limits, request.cancel)
                .map(|bytes| (key.clone(), bytes))
        })
        .collect::<Result<Vec<_>, _>>();
    let policy = match policy {
        Ok(policy) => policy,
        Err(error) => return Some(document_failure(error, request.subject, cx.exec)),
    };
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: request.identity.clone(),
        targets: Vec::new(),
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: ProbabilityObjective::Maximum,
        timed: Some(TimedProbabilityObjective {
            route: request.route,
            unit: request.timed.source().unit_node().clone(),
            scale: match crate::exact_probabilistic::timed_certificate_scale(
                request.system,
                request.timed,
                request.claim,
                false,
                cx.exec,
            ) {
                Ok(scale) => scale,
                Err(refusal) => return Some(build_refusal(refusal, request.subject, cx.exec)),
            },
            form: TimedProbabilityForm::ExpectedElapsed,
            chain: None,
        }),
        values: certificate.values,
        ranking,
        policy: Some(policy),
    };
    let base = fsl_replay::assemble_probability_proof_document(
        document,
        fsl_replay::ProofProfile::Exact,
        Vec::new(),
    );
    let subsystem = fsl_replay::write_value_bounds_proof_document(
        &base,
        fsl_replay::SubsystemBoundKind::Lower,
        fsl_replay::BoundMembers {
            ranking: true,
            policy: true,
        },
        request.document_limits,
        request.cancel,
        None,
    )
    .and_then(|bytes| {
        fsl_replay::subsystem_from_bytes(&bytes, request.document_limits, request.cancel)
    });
    let subsystem = match subsystem {
        Ok(subsystem) => subsystem,
        Err(error) => return Some(document_failure(error, request.subject, cx.exec)),
    };
    let initials = match request.system.try_initial(cx.exec.ctx_mut()) {
        Ok(initials) => initials,
        Err(stop) => {
            return Some(EngineReport::Refused(
                crate::analyze::items::native_construction(stop),
            ))
        }
    };
    let initial = single_initial(initials.as_slice())?;
    let mut witness = ProbabilisticCounterexample {
        item: request.identity.clone(),
        binding: request.binding.cloned(),
        instance: None,
        initial: initial.clone(),
        initial_key: product
            .states
            .get(start.index())?
            .certificate_state
            .clone()?,
        scheduler,
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness);
    }
    let checked =
        request
            .checker
            .replay_witness(request.identity, &witness, request.limits, request.cancel);
    Some(finish_replay(
        checked,
        request.claim,
        request.system,
        ReplayWitness {
            witness: &witness,
            scheduler: &[],
        },
        request.limits,
        request.subject,
        request.cancel,
        cx.exec,
    ))
}

#[implements("FR-201-AC-81", "FR-202-AC-3")]
fn replay_action(
    system: &ModelSystem<'_>,
    action: &ProductAction,
) -> Result<Option<fsl_replay::ProductAction>, fsl_replay::ProductActionError> {
    match action {
        ProductAction::Identity(identity) => fsl_replay::Schedule::of(system, identity)
            .map(fsl_replay::ProductAction::Identity)
            .map(Some),
        ProductAction::EnterIdleDelay => Ok(Some(fsl_replay::ProductAction::EnterIdleDelay)),
        ProductAction::IdleDelay => Ok(Some(fsl_replay::ProductAction::IdleDelay)),
        ProductAction::IdleObserve => Ok(Some(fsl_replay::ProductAction::IdleObserve)),
        _ => Ok(None),
    }
}
