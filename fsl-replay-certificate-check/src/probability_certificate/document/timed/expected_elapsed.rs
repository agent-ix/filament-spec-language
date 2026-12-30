// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent exact expected-elapsed certificate checks.

use super::*;
use fsl_eval::simulation::model::DelayClass;
use ix_trace_rs::implements;

#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-24", "FR-921-AC-7")]
pub(super) fn check_expected_elapsed(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let Some((bound, predicate)) = mean_time_query(claim) else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let workload = matches!(
        claim.scheduler(),
        filament_checked::model::probabilistic::ProbScheduler::Workload(_)
    );
    if (workload && !claim.fairness().is_empty())
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let optimization = match bound {
        _ if workload => ProbabilityObjective::Workload,
        Bound::AtLeast(_) => ProbabilityObjective::Minimum,
        Bound::AtMost(_) => ProbabilityObjective::Maximum,
    };
    if document.optimization != optimization {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
        .map_err(|_| ProbabilityDocumentError::Unsupported)?
        .map(|binding| binding.reference);
    let priced = |meter: &ProbabilityCheck<'_>, storage: &mut u64| {
        enumerate_region_mean_time(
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
            true,
        )
    };
    if workload {
        // The priced Given enumerator admits only a single racer under
        // every scheduler. Rebuild digital workload races directly.
        let every = if route == TimedProbabilityRoute::Digital
            && admission::delays_of(system, claim)? == DelayClass::Given
        {
            None
        } else {
            Some(priced(meter, storage)?.graph)
        };
        return check_workload_mean_time(
            system,
            claim,
            bytes,
            &document,
            timed,
            route,
            scale,
            binding.as_ref(),
            predicate,
            every.as_ref(),
            bound,
            limits,
            cancel,
            meter,
            storage,
        );
    }
    let MeanTimeGraph {
        graph,
        costs,
        quiescent,
        ..
    } = priced(meter, storage)?;
    let rebuilt_targets = target_keys(&graph);
    if rebuilt_targets != document.targets {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if !some_policy_reaches_almost_surely(&graph, cancel, meter)?.contains(&graph.initial) {
        return check_infinite_mean_time(graph.initial, bytes, &document, bound);
    }
    // Some policy reaches the target, so the expectation is not infinite and a
    // value-free infinity document is false. A finite value over a quiescent
    // state, which may idle without end, is not derived here.
    if quiescent {
        return quiescent_finite_verdict(graph.initial, &document);
    }
    let checked = check_mean_time_values(
        &graph,
        &costs,
        &document,
        optimization,
        bound,
        limits,
        cancel,
        meter,
    )?;
    match checked {
        ExactProbabilityCertificateCheck::Accepted(mut accepted) => {
            accepted.document = meter.copy_document(bytes);
            Ok(ExactProbabilityCertificateCheck::Accepted(accepted))
        }
        rejected => Ok(rejected),
    }
}

/// When available, an every-scheduler graph can prove infinity for all
/// workloads at once. Otherwise the digital workload graph must establish
/// infinity under every remaining choice of free delays.
#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-24", "FR-921-AC-7")]
fn check_workload_mean_time(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: &ProbabilityCertificateDocument,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    binding: Option<&filament_exact::ObjectReference>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    every: Option<&CheckerGraph>,
    bound: &Bound,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    if let Some(every) = every {
        if !some_policy_reaches_almost_surely(every, cancel, meter)?.contains(&every.initial) {
            let targets = target_keys(every);
            if !document
                .targets
                .iter()
                .all(|target| targets.contains(target))
            {
                return Err(ProbabilityDocumentError::ObjectiveMismatch);
            }
            return check_infinite_mean_time(every.initial.clone(), bytes, document, bound);
        }
    }
    if route != TimedProbabilityRoute::Digital {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let graph = enumerate_digital_deadline(
        system,
        timed,
        claim,
        binding,
        None,
        &Watch::Until(predicate),
        0,
        scale,
        limits,
        cancel,
        meter,
        storage,
        &mut BTreeMap::new(),
        &mut BTreeSet::new(),
        None,
    )?;
    if target_keys(&graph) != document.targets {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    if some_policy_reaches_almost_surely(&graph, cancel, meter)?.contains(&graph.initial) {
        return Ok(rejected(
            ProbabilityCertificateRule::Malformed,
            graph.initial,
        ));
    }
    check_infinite_mean_time(graph.initial, bytes, document, bound)
}
