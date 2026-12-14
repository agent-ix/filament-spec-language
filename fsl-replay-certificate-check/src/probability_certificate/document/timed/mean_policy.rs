// SPDX-License-Identifier: AGPL-3.0-or-later
//! Finite expected-elapsed lower evidence under an offered digital TS-5 policy.

use super::super::super::{ProbabilisticSchedulerChoice, ValueRelation};
use super::*;
use filament_checked::model::probabilistic::ProbScheduler;
use fsl_replay_base::probability_certificate::document::vocabulary::ProbabilityDocumentLimitsExt as _;
use ix_trace_rs::implements;

type Policy = BTreeMap<ProbabilityProductKey, Vec<(usize, Rational)>>;

#[implements(
    "FR-1042-AC-11",
    "FR-202-AC-3",
    "FR-202-AC-11",
    "FR-201-AC-88",
    "FR-922-AC-15"
)]
pub(in crate::probability_certificate) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &super::super::super::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&filament_exact::WorkScope>,
    #[cfg(feature = "test-support")] observe: &mut dyn FnMut(
        super::super::super::ProbabilityWitnessSemanticPhase,
    ),
) -> Result<
    super::super::super::ProbabilityWitnessReplay,
    super::super::super::ProbabilityWitnessError,
> {
    use super::super::super::{
        ProbabilityWitnessError as Error, ProbabilityWitnessReplay as Replay,
    };
    let map = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Limit { limit, bound, .. } => Error::Limit {
            limit: limit.model_limit(),
            value: bound,
        },
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        ProbabilityDocumentError::Graph(error) => Error::Graph(error),
        ProbabilityDocumentError::MalformedMember(member)
        | ProbabilityDocumentError::MissingMember(member) => {
            Error::CertificateRejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member(member),
            })
        }
        _ => Error::Refused,
    };
    if !witness.paths.is_empty() || witness.instance.is_some() {
        return Err(Error::Refused);
    }
    let document_limits = ProbabilityDocumentLimits::for_exact(limits, system.meter_limits());
    let bytes = witness.subsystem.as_ref().ok_or(Error::Refused)?.as_bytes();
    let bound = super::super::value_bounds::unwrap(bytes, document_limits, cancel)
        .map_err(map)?
        .ok_or(Error::Refused)?;
    if bound.side != super::super::super::SubsystemBoundKind::Lower {
        return Err(Error::Refused);
    }
    let document =
        read_probability_certificate(&bound.exact, document_limits, cancel).map_err(map)?;
    if document.identity != witness.item {
        return Err(Error::Refused);
    }
    let timed = TimedSystem::new(system, &claim.subject().alias).map_err(|_| Error::Refused)?;
    if admission::delays_of(system, claim).map_err(map)?
        != fsl_eval::simulation::model::DelayClass::Free
    {
        return Err(Error::Refused);
    }
    let route = admission::certificate_route(system, &timed, claim, document_limits, cancel)
        .map_err(map)?;
    let scale = certificate_scale(system, &timed, claim, route).map_err(map)?;
    let objective = document.timed.as_ref().ok_or(Error::Refused)?;
    if objective.route != route
        || objective.scale != scale
        || objective.unit != *timed.source().unit_node()
        || objective.form != TimedProbabilityForm::ExpectedElapsed
        || objective.chain.is_some()
    {
        return Err(Error::Refused);
    }
    let binding = claim_binding(system, claim)?;
    if binding.as_ref().map(|binding| &binding.reference) != witness.binding.as_ref() {
        return Err(Error::Refused);
    }
    let initials = system.try_initial()?;
    let [initial] = initials.as_slice() else {
        return Err(Error::Refused);
    };
    let identity_limits = filament_semantic_value::identity_limits::IdentityLimits::default();
    if system
        .state_key(initial, identity_limits)
        .map_err(|_| Error::Refused)?
        .0
        != system
            .state_key(&witness.initial, identity_limits)
            .map_err(|_| Error::Refused)?
            .0
        || initial.anchor() != witness.initial.anchor()
        || initial.reached_by() != witness.initial.reached_by()
    {
        return Err(Error::Refused);
    }
    let mut meter = document_limits.accounting_meter_in_scope(cancel, work);
    let mut storage = 0;
    let mut offered = Vec::new();
    for (key, choice) in document.policy.as_ref().ok_or(Error::Refused)? {
        charge_work(&mut meter, cancel, 1).map_err(map)?;
        reserve_storage(
            &mut storage,
            key.as_bytes().len().saturating_add(std::mem::size_of::<(
                ProbabilityProductKey,
                ProbabilisticSchedulerChoice,
            )>()),
            document_limits,
        )
        .map_err(map)?;
        offered.push((
            key.clone(),
            read_scheduler_choice(choice, document_limits, cancel, (&mut meter, &mut storage))
                .map_err(map)?,
        ));
    }
    if offered != witness.scheduler {
        return Err(Error::Refused);
    }
    let (checked, key) = verify(
        system,
        claim,
        bytes,
        document,
        &timed,
        &mut mean_bounds::Context {
            route,
            scale,
            relation: ValueRelation::Lower(super::super::super::CertificateRole::Counterpart),
            limits: document_limits,
            cancel,
            meter: &mut meter,
            storage: &mut storage,
        },
    )
    .map_err(map)?;
    if key != witness.initial_key {
        return Err(Error::Refused);
    }
    let ExactProbabilityCertificateCheck::Accepted(accepted) = checked else {
        return match checked {
            ExactProbabilityCertificateCheck::Rejected(rejection) => {
                Err(Error::CertificateRejected(rejection))
            }
            _ => Err(Error::Refused),
        };
    };
    let Some((Bound::AtMost(threshold), _)) = mean_time_query(claim) else {
        return Err(Error::Refused);
    };
    if accepted.value() <= &threshold {
        return Ok(Replay::Parity);
    }
    charge_work(&mut meter, cancel, 1).map_err(map)?;
    reserve_storage(
        &mut storage,
        bytes
            .len()
            .saturating_add(witness.initial_key.as_bytes().len())
            .saturating_mul(2)
            .saturating_add(std::mem::size_of::<
                super::super::super::ProbabilisticCounterexample,
            >()),
        document_limits,
    )
    .map_err(map)?;
    // The decoded offered scheduler was compared with the witness above. Move
    // that accounted copy; retain every other original witness member.
    let retained = super::super::super::ProbabilisticCounterexample {
        item: witness.item.clone(),
        binding: witness.binding.clone(),
        instance: witness.instance.clone(),
        initial: witness.initial.clone(),
        initial_key: witness.initial_key.clone(),
        scheduler: offered,
        paths: witness.paths.clone(),
        subsystem: witness.subsystem.clone(),
    };
    #[cfg(feature = "test-support")]
    observe(super::super::super::ProbabilityWitnessSemanticPhase::SubsystemFinalPoll);
    poll(cancel).map_err(map)?;
    Ok(Replay::Reproduced(Box::new(
        super::super::super::ReproducedProbabilityWitness::reproduced(retained, one()),
    )))
}

#[implements(
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FR-201-AC-83",
    "FR-201-AC-84",
    "FR-201-AC-88"
)]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    cx: &mut mean_bounds::Context<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    verify(system, claim, bytes, document, timed, cx).map(|(check, _)| check)
}

#[implements(
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FR-201-AC-83",
    "FR-201-AC-84",
    "FR-201-AC-88"
)]
fn verify(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    cx: &mut mean_bounds::Context<'_>,
) -> Result<(ExactProbabilityCertificateCheck, ProbabilityProductKey), ProbabilityDocumentError> {
    let mean_bounds::Context {
        route,
        scale,
        relation,
        limits,
        cancel,
        meter,
        storage,
    } = cx;
    let (route, scale, relation, limits, cancel) = (*route, *scale, *relation, *limits, *cancel);
    let Some((bound @ Bound::AtMost(_), predicate)) = mean_time_query(claim) else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    if route != TimedProbabilityRoute::Digital
        || !claim.fairness().is_empty()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || document.optimization != ProbabilityObjective::Maximum
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if relation.misplaced(&bound) {
        return Ok((
            super::super::super::misplaced_kind(),
            document
                .values
                .first()
                .ok_or(ProbabilityDocumentError::Malformed)?
                .state
                .clone(),
        ));
    }
    let offered = document
        .policy
        .as_ref()
        .ok_or(ProbabilityDocumentError::MissingMember("policy"))?;
    let binding = claim_binding(system, claim)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?
        .map(|binding| binding.reference);
    let MeanTimeGraph {
        graph,
        costs,
        goal_hits,
        ..
    } = enumerate_region_mean_time(
        system,
        timed,
        claim,
        binding.as_ref(),
        predicate,
        scale,
        route,
        limits,
        cancel,
        meter,
        storage,
        None,
        false,
    )?;
    let initial = graph.initial.clone();
    let mut policy = Policy::new();
    for (key, bytes) in offered {
        charge_work(meter, cancel, 1)?;
        let entry = read_scheduler_choice(bytes, limits, cancel, (meter, storage))?;
        let alternatives = match entry {
            ProbabilisticSchedulerChoice::Deterministic(action) => vec![(action, one())],
            ProbabilisticSchedulerChoice::Randomized(alternatives) => alternatives,
        };
        let aliases = graph
            .scheduler_actions
            .get(key)
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
        let mut resolved = Vec::new();
        for (action, weight) in alternatives {
            charge_work(meter, cancel, 1)?;
            let index = aliases
                .iter()
                .position(|aliases| aliases.contains(&action))
                .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
            reserve_storage(storage, std::mem::size_of::<(usize, Rational)>(), limits)?;
            resolved.push((index, weight));
        }
        reserve_storage(
            storage,
            key.as_bytes().len().saturating_add(std::mem::size_of::<(
                ProbabilityProductKey,
                Vec<(usize, Rational)>,
            )>()),
            limits,
        )?;
        if policy.insert(key.clone(), resolved).is_some() {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
    }
    let reachable = reachable_policy(&graph, &policy, limits, cancel, meter, storage)?;
    if policy.len() != reachable.len() {
        return Err(ProbabilityDocumentError::MalformedMember("policy"));
    }
    recurrent_progress(
        &graph,
        &costs,
        &policy,
        &reachable,
        (limits, cancel, meter, storage),
    )?;
    let mut values = BTreeMap::new();
    for row in &document.values {
        charge_work(meter, cancel, 1)?;
        check_scalar(&row.value, limits)?;
        if row.value < zero() {
            return Err(ProbabilityDocumentError::MalformedMember("values"));
        }
        reserve_storage(
            storage,
            row.state
                .as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Rational)>()),
            limits,
        )?;
        values.insert(row.state.clone(), row.value.clone());
    }
    let mut ranks = BTreeMap::new();
    for (key, rank) in &document.ranking {
        charge_work(meter, cancel, 1)?;
        reserve_storage(
            storage,
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<(ProbabilityProductKey, u64)>()),
            limits,
        )?;
        ranks.insert(key.clone(), *rank);
    }
    if ranks.len() != values.len() || ranks.keys().any(|key| !values.contains_key(key)) {
        return Err(ProbabilityDocumentError::MalformedMember("ranking"));
    }
    if !document.targets.is_empty() {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let initial_goal = graph
        .states
        .get(&initial)
        .ok_or(ProbabilityDocumentError::Malformed)?
        .terminal
        == Some(true);
    let mut pretarget = BTreeSet::new();
    let mut pending = VecDeque::new();
    reserve_storage(
        storage,
        initial
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
        limits,
    )?;
    if initial_goal {
        if values.get(&initial) != Some(&zero()) {
            return Ok((
                rejected(ProbabilityCertificateRule::InequalityFails, initial.clone()),
                initial,
            ));
        }
        if ranks.get(&initial) != Some(&0) {
            return Ok((
                rejected(ProbabilityCertificateRule::RankBroken, initial.clone()),
                initial,
            ));
        }
        pretarget.insert(initial.clone());
    } else {
        pending.push_back(initial.clone());
    }
    while let Some(key) = pending.pop_front() {
        charge_work(meter, cancel, 1)?;
        let state = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if pretarget.contains(&key) {
            continue;
        }
        let value = values
            .get(&key)
            .ok_or(ProbabilityDocumentError::MalformedMember("values"))?;
        let rank = ranks
            .get(&key)
            .ok_or(ProbabilityDocumentError::MalformedMember("ranking"))?;
        let mut sum = zero();
        let mut progress = false;
        for (index, weight) in policy
            .get(&key)
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?
        {
            let choice = state
                .choices
                .get(*index)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let edge_costs = costs
                .get(&key)
                .and_then(|costs| costs.get(*index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let goals = goal_hits
                .get(&key)
                .and_then(|choices| choices.get(*index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if goals.len() != choice.len() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            for ((edge, cost), goal) in choice.iter().zip(edge_costs).zip(goals) {
                charge_work(meter, cancel, 1)?;
                if edge.probability <= zero() {
                    continue;
                }
                let (next, next_rank) = if *goal {
                    (zero(), 0)
                } else {
                    reserve_storage(
                        storage,
                        edge.target
                            .as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
                        limits,
                    )?;
                    pending.push_back(edge.target.clone());
                    (
                        values
                            .get(&edge.target)
                            .cloned()
                            .ok_or(ProbabilityDocumentError::MalformedMember("values"))?,
                        *ranks
                            .get(&edge.target)
                            .ok_or(ProbabilityDocumentError::MalformedMember("ranking"))?,
                    )
                };
                progress |= next_rank < *rank;
                let probability = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(weight, &edge.probability),
                    meter,
                    cancel,
                )?;
                let step = arithmetic(
                    filament_exact::RationalArithmetic::Add(cost, &next),
                    meter,
                    cancel,
                )?;
                let term = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&probability, &step),
                    meter,
                    cancel,
                )?;
                sum = arithmetic(
                    filament_exact::RationalArithmetic::Add(&sum, &term),
                    meter,
                    cancel,
                )?;
                check_scalar(&sum, limits)?;
            }
        }
        if *rank == 0 || !progress {
            return Ok((
                rejected(ProbabilityCertificateRule::RankBroken, key),
                initial,
            ));
        }
        if value > &sum {
            return Ok((
                rejected(ProbabilityCertificateRule::InequalityFails, key),
                initial,
            ));
        }
        reserve_storage(
            storage,
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
            limits,
        )?;
        pretarget.insert(key);
    }
    if pretarget.len() != values.len() {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    }
    let value = values
        .get(&initial)
        .ok_or(ProbabilityDocumentError::MalformedMember("values"))?
        .clone();
    poll(cancel)?;
    Ok((
        ExactProbabilityCertificateCheck::Accepted(ExactProbabilityAcceptance {
            initial_values: None,
            value,
            side: ProbabilityBoundSide::AtLeast,
            certificate: ExactProbabilityCertificate {
                values: document.values,
            },
            document: Some(bytes.into()),
            bound: Some(super::super::super::SubsystemBoundKind::Lower.into()),
            policy: Vec::new(),
        }),
        initial,
    ))
}

#[implements("FR-201-AC-82", "FR-202-AC-3")]
fn reachable_policy(
    graph: &CheckerGraph,
    policy: &Policy,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
) -> Result<BTreeSet<ProbabilityProductKey>, ProbabilityDocumentError> {
    let mut reached = BTreeSet::new();
    let mut pending = VecDeque::from([graph.initial.clone()]);
    while let Some(key) = pending.pop_front() {
        charge_work(meter, cancel, 1)?;
        if reached.contains(&key) {
            continue;
        }
        let state = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?;
        for (index, _) in policy
            .get(&key)
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?
        {
            for edge in state
                .choices
                .get(*index)
                .ok_or(ProbabilityDocumentError::Malformed)?
            {
                charge_work(meter, cancel, 1)?;
                if edge.probability > zero() {
                    reserve_storage(
                        storage,
                        edge.target
                            .as_bytes()
                            .len()
                            .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
                        limits,
                    )?;
                    pending.push_back(edge.target.clone());
                }
            }
        }
        reserve_storage(
            storage,
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
            limits,
        )?;
        reached.insert(key);
    }
    Ok(reached)
}

#[implements("FR-201-AC-82", "FR-202-AC-3")]
fn recurrent_progress(
    graph: &CheckerGraph,
    costs: &RegionPolicyWeights,
    policy: &Policy,
    reached: &BTreeSet<ProbabilityProductKey>,
    accounting: (
        ProbabilityDocumentLimits,
        &Cancel,
        &mut filament_exact::Meter,
        &mut u64,
    ),
) -> Result<(), ProbabilityDocumentError> {
    let (limits, cancel, meter, storage) = accounting;
    reserve_storage(
        storage,
        reached.len().saturating_mul(
            std::mem::size_of::<&ProbabilityProductKey>() + 2 * std::mem::size_of::<Vec<usize>>(),
        ),
        limits,
    )?;
    let keys = reached.iter().collect::<Vec<_>>();
    let mut edges = vec![Vec::new(); keys.len()];
    let mut reverse = vec![Vec::new(); keys.len()];
    for (from, key) in keys.iter().enumerate() {
        charge_work(meter, cancel, 1)?;
        let state = graph
            .states
            .get(*key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        for (choice, _) in policy
            .get(*key)
            .ok_or(ProbabilityDocumentError::MalformedMember("policy"))?
        {
            for edge in &state.choices[*choice] {
                charge_work(meter, cancel, 1)?;
                if edge.probability <= zero() {
                    continue;
                }
                let to = keys
                    .binary_search(&&edge.target)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                reserve_storage(storage, 2 * std::mem::size_of::<usize>(), limits)?;
                edges[from].push(to);
                reverse[to].push(from);
            }
        }
    }
    // Work arrays, DFS stacks and the returned SCC partition are all bounded
    // by the number of reached states in the shared component pass.
    reserve_storage(
        storage,
        keys.len().saturating_mul(
            6 * std::mem::size_of::<usize>()
                + 2 * std::mem::size_of::<bool>()
                + std::mem::size_of::<Vec<usize>>(),
        ),
        limits,
    )?;
    let (_, components, closed) =
        super::super::super::bottom_components(&edges, &reverse, &mut |_| {
            charge_work(meter, cancel, 1)
        })?;
    for (members, closed) in components.iter().zip(closed) {
        if !closed {
            continue;
        }
        let mut observation = false;
        let mut elapsed = false;
        for at in members {
            let key = keys[*at];
            for (choice, _) in &policy[key] {
                charge_work(meter, cancel, 1)?;
                observation |= graph.scheduler_actions[key][*choice].iter().any(|action| {
                    matches!(
                        action,
                        crate::ProductAction::IdleObserve | crate::ProductAction::Identity(_)
                    )
                });
                elapsed |= graph.states[key].choices[*choice]
                    .iter()
                    .zip(&costs[key][*choice])
                    .any(|(edge, cost)| edge.probability > zero() && cost > &zero());
            }
        }
        if !observation || !elapsed {
            return Err(ProbabilityDocumentError::MalformedMember("policy"));
        }
    }
    Ok(())
}
