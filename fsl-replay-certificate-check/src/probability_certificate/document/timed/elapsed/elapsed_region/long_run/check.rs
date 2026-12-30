// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public General evidence is checked against its original source and budget.

use super::*;
use crate::probability_certificate::document;
use crate::probability_certificate::{
    CheckedInitialValues, ExactProbabilityAcceptance, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck, ProbabilityBounds, ProbabilityCheck,
};
use filament_checked::model::probabilistic::Bound;
use fsl_eval::simulation::model::ModelSystem;

#[path = "conditional.rs"]
pub(super) mod conditional;

/// A decoded document remains untrusted until every reconstructed premise and
/// numerical row has passed. This helper also serves strict refutation replay.
#[implements(
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-20"
)]
fn checked_subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &crate::ObligationIdentity,
    bytes: &[u8],
    budget: &mut Budget<'_, '_>,
    scope: &ProbabilityCheck<'_>,
) -> Result<
    Result<(crate::GeneralLongRunDocument, SourceGraph, Bound), ExactProbabilityCertificateCheck>,
    Error,
> {
    let identity = document::general_long_run::identity_with_budget(
        bytes,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )?;
    if &identity != item || !crate::probability_certificate::claims_match_evaluator(system, claims)
    {
        return Err(Error::IdentityMismatch);
    }
    let original = document::bind_claim(claims, item, budget.cancel)?;
    let worker = system
        .probability_worker(&mut scope.ctx_mut())
        .map_err(|failure| reset_long_run::worker_failure(failure, budget.cancel, scope))?;
    if let Some(outcome) =
        crate::probability_certificate::instancing_outcome(&worker, original, &mut scope.ctx_mut())?
    {
        return Ok(Err(outcome));
    }
    let ProbForm::LongRunFraction {
        predicate: _,
        bound,
        weight: Some(Weighting::Delay),
    } = &original.form()
    else {
        return Err(Error::ObjectiveMismatch);
    };
    let timed = TimedSystem::for_subject(&worker, original.subject(), &budget.meter.ctx())
        .map_err(|refusal| {
            crate::probability_certificate::document::timed::timed_refusal(budget.meter, refusal)
        })?;
    let grid = grid::reconstruct(&timed, original, budget)?;
    let minimum = matches!(bound, Bound::AtLeast(_));
    let expected_reading = if minimum {
        crate::ProbabilityLimitReading::Liminf
    } else {
        crate::ProbabilityLimitReading::Limsup
    };
    let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, budget)?;
    let expected_optimization = match (&original.scheduler(), graph.residual_choice, minimum) {
        (ProbScheduler::Every, _, true) => crate::LongRunOptimization::Minimum,
        (ProbScheduler::Every, _, false) => crate::LongRunOptimization::Maximum,
        (ProbScheduler::Workload(_), false, _) => crate::LongRunOptimization::Workload,
        (ProbScheduler::Workload(_), true, true) => crate::LongRunOptimization::WorkloadMinimum,
        (ProbScheduler::Workload(_), true, false) => crate::LongRunOptimization::WorkloadMaximum,
    };
    let offered = document::general_long_run::read_with_metadata(
        bytes,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
        |identity, unit, scale, optimization, reading| {
            if identity != item {
                return Err(Error::IdentityMismatch);
            }
            if optimization != expected_optimization {
                return Err(Error::OptimizationMismatch);
            }
            if unit != timed.source().unit_node()
                || scale != grid.scale
                || reading != expected_reading
            {
                return Err(Error::ObjectiveMismatch);
            }
            Ok(())
        },
    )?;
    if !original.activation().is_each() && offered.conditional.is_some() {
        return Err(unavailable());
    }
    let fair = fairness::records(
        &worker,
        original,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
        &fairness::Control::new(budget.cancel),
    )?;
    if !fairness::same(
        &fair,
        &offered.certificate.fairness,
        budget.limits,
        budget.cancel,
        budget.meter,
        budget.storage,
    )? {
        return Err(Error::ObjectiveMismatch);
    }
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if matches!(node.control, GeneralLongRunControl::Fire { .. })
            && !graph.law_cells.contains_key(key)
        {
            return Err(unavailable());
        }
    }
    let rejection = if original.activation().is_each() {
        conditional::check(&graph, &timed, original, &offered, budget)?
    } else {
        check_graph(&graph, &timed, original, &offered, minimum, budget)?
    };
    if let Some(rejection) = rejection {
        return Ok(Err(ExactProbabilityCertificateCheck::Rejected(rejection)));
    }
    let bound = crate::probability_certificate::copy_bound(bound, budget.meter)?;
    Ok(Ok((offered, graph, bound)))
}

/// The post role keeps the same original active-history keys and source laws.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn check_graph(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    offered: &crate::GeneralLongRunDocument,
    minimum: bool,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    continuation_domain(graph, timed, offered.scale, budget)?;
    check_graph_rows(graph, timed, original, offered, minimum, budget)
}

/// Prove original positive-support continuation existence before any vacuity
/// decision. Neither the offered value nor a selected fair policy supplies it.
#[implements(
    "FR-196-AC-16",
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-15",
    "FSpec-FR-725-AC-16"
)]
fn continuation_domain(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    scale: u64,
    budget: &mut Budget<'_, '_>,
) -> Result<(), Error> {
    // An unknown continuation is not a physical lock or a payoff. Whole
    // support existence is independent of fairness and selected routing.
    let continuation = continuation::classify(graph, budget)?;
    let locks = graph.physical_lock_keys(timed, scale, budget)?;
    // A finite original continuation may end in an independently proven lock.
    // Its ancestors are not locks and still need the numerical proper policy.
    let can_reach_lock = conditional::predecessors(graph, locks, budget)?;
    if graph.nodes.keys().any(|key| {
        !can_reach_lock.contains(key)
            && !continuation.can_reach_divergent_observations.contains(key)
    }) {
        return Err(unavailable());
    }
    Ok(())
}

/// Numerical roles on an immutable graph whose original continuation domain
/// was independently established in this same checker call.
#[implements("FR-204-AC-44", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn check_graph_rows(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    offered: &crate::GeneralLongRunDocument,
    minimum: bool,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    if let Some(rejection) = graph.check_routing(timed, original, offered, budget)? {
        return Ok(Some(rejection));
    }
    let components = graph.accepting_components(timed, original, offered.scale, budget)?;
    // The family fixes the entire positive full-support cover recipe. Its
    // independently derived c_delta precedes every geometric error choice;
    // optimal cores may omit original fairness and observations.
    let half = budget
        .meter
        .ratio(&Integer::from(1_u64), &Integer::from(2_u64))?;
    for (component, core) in components.iter().zip(&offered.certificate.components) {
        if realization::controller(
            graph,
            component,
            core,
            minimum,
            realization::Accuracy {
                delta: &half,
                epsilon: &half,
            },
            offered.scale,
            budget,
        )?
        .is_none()
        {
            return Err(unavailable());
        }
    }
    Ok(None)
}

#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
pub(in crate::probability_certificate) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &crate::ObligationIdentity,
    bytes: &[u8],
    limits: document::ProbabilityDocumentLimits,
    cancel: &crate::Cancel,
    document_scope: document::DocumentCheckScope<'_, '_>,
) -> Result<ExactProbabilityCertificateCheck, Error> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    document_scope.within(&own_bounds, |scope| {
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel,
            meter: scope,
            storage: &mut storage,
        };
        let (offered, graph, bound) =
            match checked_subject(system, claims, item, bytes, &mut budget, scope) {
                Ok(Ok(checked)) => checked,
                Ok(Err(outcome)) => return Ok(outcome),
                Err(error) => return document::document_admission_error(error),
            };
        if matches!(
            offered.conditional,
            Some(crate::ProbabilityConditional::Vacuous)
        ) {
            return Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(
                crate::probability_certificate::ProbabilityValueFreeAcceptance {
                    document: scope.copy_document(bytes),
                    side: match bound {
                        Bound::AtLeast(_) => crate::ProbabilityBoundSide::AtLeast,
                        Bound::AtMost(_) => crate::ProbabilityBoundSide::AtMost,
                    },
                },
            ));
        }
        let values = offered
            .certificate
            .values
            .iter()
            .map(|row| (&row.state, &row.value))
            .collect::<BTreeMap<_, _>>();
        let mut coverage = Vec::new();
        let mut bindings = Vec::new();
        let mut instances = Vec::new();
        let mut value: Option<Rational> = None;
        for (position, key, binding) in &graph.roots {
            budget.work(1)?;
            let instance = graph
                .nodes
                .get(key)
                .ok_or_else(unavailable)?
                .activation
                .as_ref()
                .map(|(instance, _)| instance.clone());
            let Some(own) = values.get(key).copied() else {
                if offered.conditional.is_none() {
                    return Err(Error::MalformedMember("values"));
                }
                budget.retain(key.as_bytes().len().saturating_add(256))?;
                coverage.push((*position, None));
                bindings.push(binding.clone());
                instances.push(instance);
                continue;
            };
            if !match &bound {
                Bound::AtLeast(threshold) => scope.ge(own, threshold)?,
                Bound::AtMost(threshold) => scope.le(own, threshold)?,
            } {
                return Ok(ExactProbabilityCertificateCheck::Rejected(
                    ProbabilityCertificateRejection {
                        rule: ProbabilityCertificateRule::ThresholdMissed,
                        at: ProbabilityCertificateLocus::ProductState(key.clone()),
                    },
                ));
            }
            budget.retain(key.as_bytes().len().saturating_add(256))?;
            coverage.push((*position, Some(scope.copy(own)?)));
            bindings.push(binding.clone());
            instances.push(instance);
            value = Some(match value {
                Some(old) => match &bound {
                    Bound::AtLeast(_) => scope.min(&old, own)?,
                    Bound::AtMost(_) => scope.max(&old, own)?,
                },
                None => scope.copy(own)?,
            });
        }
        document::poll(cancel)?;
        Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
            ExactProbabilityAcceptance {
                initial_values: Some(CheckedInitialValues {
                    instances: Some(instances),
                    values: coverage,
                    bindings,
                }),
                value: value.ok_or(Error::MalformedMember("values"))?,
                side: match bound {
                    Bound::AtLeast(_) => crate::ProbabilityBoundSide::AtLeast,
                    Bound::AtMost(_) => crate::ProbabilityBoundSide::AtMost,
                },
                certificate: ExactProbabilityCertificate {
                    values: offered.certificate.values,
                },
                document: scope.copy_document(bytes),
                bound: None,
                policy: Vec::new(),
            },
        )))
    })
}

/// Rebuild the same original source before minting a strict counterexample.
#[implements("FR-921-AC-24", "FR-921-AC-28", "FR-921-AC-29", "FR-921-AC-33")]
pub(in crate::probability_certificate) fn replay(
    system: &ModelSystem<'_>,
    witness: &crate::ProbabilisticCounterexample,
    limits: document::ProbabilityDocumentLimits,
    cancel: &crate::Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<crate::ProbabilityWitnessReplay, crate::ProbabilityWitnessError> {
    if !witness.paths.is_empty() || !witness.scheduler.is_empty() {
        return Err(crate::ProbabilityWitnessError::CertificateRejected(
            ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member("policy"),
            },
        ));
    }
    let subsystem = witness.subsystem.as_ref().ok_or(Error::Malformed)?;
    let claims = system
        .input()
        .source_probabilistic
        .ok_or(Error::IdentityMismatch)?
        .claims();
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |scope| {
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel,
            meter: scope,
            storage: &mut storage,
        };
        let (offered, graph, bound) = match checked_subject(
            system,
            claims,
            &witness.item,
            subsystem.as_bytes(),
            &mut budget,
            scope,
        )? {
            Ok(checked) => checked,
            Err(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
                return Err(crate::ProbabilityWitnessError::CertificateRejected(
                    rejection,
                ));
            }
            Err(_) => return Err(crate::ProbabilityWitnessError::Refused),
        };
        document::refutation::replay_exact_initial_value(
            system,
            witness,
            graph
                .roots
                .iter()
                .filter(|(_, key, _)| {
                    graph
                        .nodes
                        .get(key)
                        .and_then(|node| node.activation.as_ref())
                        .map(|(instance, _)| instance)
                        == witness.instance.as_ref()
                })
                .map(|(_, key, binding)| {
                    (
                        key,
                        binding,
                        graph.nodes.get(key).map(|node| &node.frame.state),
                    )
                }),
            &offered.certificate.values,
            &bound,
            &mut document::reset_long_run::ScaleAdmission {
                limits,
                cancel,
                meter: budget.meter,
                storage: budget.storage,
            },
        )
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-44", "FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
    #[test]
    fn general_finite_flow_to_proven_lock_checks_zero_at_original_ancestors() {
        let source = crate::timed_world::document(&["x"], &[("tick", &["x"])]);
        let body = format!(
            "{}\
            pre Never using v on M::Call::tick {{ self.x > 3 ms }}\n\
            post Ticked using v on M::Call::tick {{ self.x = 0 ms }}\n\
            time invariant Bound when {{ true }} {{ self.x <= 2 ms }}\n\
            probabilistic Lower using inf on M over (c: M::Call) under every scheduler on origin \
            {{ long_run_fraction holds(true) weighted by delay >= rational(1, 2) }}\n",
            crate::timed_world::DENSE
        );
        let world = crate::timed_world::world(&source, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let original = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Lower")
            .unwrap();
        let cancel = crate::Cancel::new();
        let mut limits = document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let timed =
            TimedSystem::for_subject(&system, original.subject(), &own_check.ctx()).unwrap();
        let meter = &own_check;
        let zero = meter.integer(0).expect("zero probability");
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
        // Exercise the independently sufficient narrow endpoint route before
        // deriving any whole-source exact-zero suffix facts.
        let mut graph =
            enumerate_stages(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
        free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
        let locks = graph
            .physical_lock_keys(&timed, grid.scale, &mut budget)
            .unwrap();
        assert!(!locks.is_empty());
        assert!(
            graph.roots.iter().all(|(_, key, _)| !locks.contains(key)),
            "original Ready ancestors are not themselves physical lock endpoints"
        );
        assert!(continuation::classify(&graph, &mut budget)
            .unwrap()
            .can_reach_divergent_observations
            .is_empty());
        let mut ranks = locks
            .iter()
            .map(|key| (key.clone(), 0_u64))
            .collect::<BTreeMap<_, _>>();
        loop {
            let mut additions = Vec::new();
            for (key, node) in &graph.nodes {
                if ranks.contains_key(key) {
                    continue;
                }
                if let Some(rank) = node
                    .actions
                    .iter()
                    .flat_map(|action| action.successors.iter())
                    .filter(|(_, probability)| {
                        meter.gt(probability, &zero).expect("bounded comparison")
                    })
                    .filter_map(|(target, _)| ranks.get(target))
                    .min()
                {
                    additions.push((key.clone(), rank + 1));
                }
            }
            if additions.is_empty() {
                break;
            }
            ranks.extend(additions);
        }
        assert_eq!(ranks.len(), graph.nodes.len());
        let mut policy = Vec::new();
        let mut ranking = Vec::new();
        for (key, node) in &graph.nodes {
            if locks.contains(key) {
                continue;
            }
            let selected = node
                .actions
                .iter()
                .find(|action| {
                    action.successors.iter().any(|(target, probability)| {
                        meter.gt(probability, &zero).expect("bounded comparison")
                            && ranks[target] < ranks[key]
                    })
                })
                .unwrap();
            policy.push(crate::LongRunPolicyRow {
                state: key.clone(),
                choice: LongRunPolicyChoice::Deterministic(selected.choice.clone()),
            });
            ranking.push((key.clone(), ranks[key]));
        }
        let offered = crate::GeneralLongRunDocument {
            certificate: crate::LongRunProbabilityDocument {
                identity: crate::ObligationIdentity::new(crate::fixture_node(1), None, 0),
                optimization: crate::LongRunOptimization::Minimum,
                fairness: Vec::new(),
                predicate_states: graph
                    .nodes
                    .iter()
                    .filter(|(_, node)| node.control.held())
                    .map(|(key, _)| key.clone())
                    .collect(),
                values: graph
                    .nodes
                    .keys()
                    .map(|key| crate::ExactProbabilityValue {
                        state: key.clone(),
                        value: meter.integer(0).expect("zero probability"),
                    })
                    .collect(),
                components: Vec::new(),
            },
            unit: timed.source().unit_node().clone(),
            scale: grid.scale,
            reading: crate::ProbabilityLimitReading::Liminf,
            ranking,
            policy,
            conditional: None,
        };
        assert_eq!(check_graph(&graph, &timed, original, &offered, true, &mut budget).unwrap(), None,
            "the proper finite route to a proven lock establishes zero without an infinite observation continuation");
    }
}
