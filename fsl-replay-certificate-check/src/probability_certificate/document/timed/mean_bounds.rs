// SPDX-License-Identifier: AGPL-3.0-or-later
//! Minimum expected-elapsed lower bounds over the rows a document names.

use super::*;
use ix_trace_rs::implements;

pub(super) struct Context<'a, 'c> {
    pub(super) route: TimedProbabilityRoute,
    pub(super) scale: u64,
    pub(super) relation: super::super::super::ValueRelation,
    pub(super) limits: ProbabilityDocumentLimits,
    pub(super) cancel: &'a Cancel,
    pub(super) meter: &'a ProbabilityCheck<'c>,
    pub(super) storage: &'a mut u64,
}

#[implements("FR-1042-AC-11", "FR-201-AC-88")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    cx: &mut Context<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let Context {
        route,
        scale,
        relation,
        limits,
        cancel,
        meter,
        storage,
    } = cx;
    let (route, scale, relation, limits, cancel) = (*route, *scale, *relation, *limits, *cancel);
    let Some((bound, predicate)) = mean_time_query(claim) else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    if !matches!(bound, Bound::AtLeast(_)) {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !claim.fairness().is_empty()
        || !matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Every
        )
        || document.optimization != ProbabilityObjective::Minimum
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
        || document.policy.is_some()
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if relation.misplaced(bound) {
        return Ok(super::super::super::misplaced_kind());
    }
    let mut values = BTreeMap::new();
    for row in &document.values {
        charge_work(meter, cancel, 1)?;
        check_scalar(&row.value, limits)?;
        if is_negative(&row.value) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        reserve_storage(
            storage,
            row.state.as_bytes().len() + std::mem::size_of::<(ProbabilityProductKey, Rational)>(),
            limits,
        )?;
        values.insert(row.state.clone(), meter.copy(&row.value)?);
    }
    let mut named = BTreeSet::new();
    for key in values.keys() {
        charge_work(meter, cancel, 1)?;
        reserve_storage(
            storage,
            key.as_bytes()
                .len()
                .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
            limits,
        )?;
        named.insert(key.clone());
    }
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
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
        Some(&named),
        true,
    )?;
    if !named.contains(&graph.initial)
        || named.iter().any(|key| !graph.states.contains_key(key))
        || target_keys(&graph)
            .into_iter()
            .filter(|key| named.contains(key))
            .collect::<Vec<_>>()
            != document.targets
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    for key in &named {
        let state = graph
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if state.terminal == Some(true) && meter.gt(value, &meter.integer(0)?)? {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
        let action_costs = costs.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        for (index, (choice, edge_costs)) in state.choices.iter().zip(action_costs).enumerate() {
            let goals = goal_hits
                .get(key)
                .and_then(|choices| choices.get(index))
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if goals.len() != choice.len() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let mut sum = meter.integer(0)?;
            for ((edge, cost), goal) in choice.iter().zip(edge_costs).zip(goals) {
                charge_work(meter, cancel, 1)?;
                check_scalar(cost, limits)?;
                let next = if *goal {
                    meter.integer(0)?
                } else {
                    match values.get(&edge.target) {
                        Some(value) => meter.copy(value)?,
                        None => meter.integer(0)?,
                    }
                };
                let step = arithmetic(
                    filament_exact::RationalArithmetic::Add(cost, &next),
                    meter,
                    cancel,
                )?;
                let weighted = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&edge.probability, &step),
                    meter,
                    cancel,
                )?;
                sum = arithmetic(
                    filament_exact::RationalArithmetic::Add(&sum, &weighted),
                    meter,
                    cancel,
                )?;
                check_scalar(&sum, limits)?;
            }
            if meter.gt(value, &sum)? {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
        }
    }
    let value = values
        .get(&graph.initial)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if relation.tests_threshold()
        && !match &bound {
            Bound::AtLeast(threshold) => meter.ge(value, threshold)?,
            Bound::AtMost(threshold) => meter.le(value, threshold)?,
        }
    {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            graph.initial,
        ));
    }
    poll(cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            value: meter.copy(value)?,
            side: ProbabilityBoundSide::AtLeast,
            certificate: ExactProbabilityCertificate {
                values: document.values,
            },
            document: meter.copy_document(bytes),
            bound: Some(super::super::SubsystemBoundKind::Lower.into()),
            policy: Vec::new(),
        },
    )))
}
