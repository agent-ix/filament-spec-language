// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public General evidence is checked against its original source and budget.

use super::*;
use crate::probability_certificate::document;
use crate::probability_certificate::{
    CheckedInitialValues, ExactProbabilityAcceptance, ExactProbabilityCertificate,
    ExactProbabilityCertificateCheck,
};
use fsl_eval::simulation::model::ModelSystem;
use fsl_semantics::check::Bound;

#[path = "conditional.rs"]
mod conditional;

/// A decoded document remains untrusted until every reconstructed premise and
/// numerical row has passed. This helper also serves strict refutation replay.
#[implements("FR-921-AC-33", "FR-924-AC-10", "FSpec-FR-725-AC-16")]
fn checked_subject(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &crate::ObligationIdentity,
    bytes: &[u8],
    budget: &mut Budget<'_>,
    scope: &filament_exact::WorkScope,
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
        .scoped_probability_worker(scope.clone(), budget.cancel)
        .map_err(|failure| reset_long_run::worker_failure(failure, budget.cancel))?;
    if let Some(outcome) = crate::probability_certificate::instancing_outcome(&worker, original)? {
        return Ok(Err(outcome));
    }
    let ProbForm::LongRunFraction {
        predicate: _,
        bound,
        weight: Some(Weighting::Delay),
    } = &original.form
    else {
        return Err(Error::ObjectiveMismatch);
    };
    // The remaining source lanes retain their native route-unavailable result.
    // Their claims are never replaced by Origin/Every claims.
    if !matches!(original.scheduler, ProbScheduler::Every) {
        return Err(unavailable());
    }
    let timed = TimedSystem::for_subject(&worker, &original.subject).map_err(|_| unavailable())?;
    let grid = grid::reconstruct(&timed, original, budget)?;
    let minimum = matches!(bound, Bound::AtLeast(_));
    let expected_optimization = if minimum {
        crate::LongRunOptimization::Minimum
    } else {
        crate::LongRunOptimization::Maximum
    };
    let expected_reading = if minimum {
        crate::ProbabilityLimitReading::Liminf
    } else {
        crate::ProbabilityLimitReading::Limsup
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
            if unit != &timed.source().unit_node
                || scale != grid.scale
                || reading != expected_reading
            {
                return Err(Error::ObjectiveMismatch);
            }
            Ok(())
        },
    )?;
    if matches!(original.activation, ClaimActivation::Origin) && offered.conditional.is_some() {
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
    let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, budget)?;
    for (key, node) in &graph.nodes {
        budget.work(1)?;
        if matches!(node.control, GeneralLongRunControl::Fire { .. })
            && !graph.law_cells.contains_key(key)
        {
            return Err(unavailable());
        }
    }
    let rejection = if matches!(original.activation, ClaimActivation::Each { .. }) {
        conditional::check(&graph, &timed, original, &offered, budget)?
    } else {
        check_graph(&graph, &timed, original, &offered, minimum, budget)?
    };
    if let Some(rejection) = rejection {
        return Ok(Err(ExactProbabilityCertificateCheck::Rejected(rejection)));
    }
    Ok(Ok((offered, graph, bound.clone())))
}

/// The post role keeps the same original active-history keys and source laws.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16")]
fn check_graph(
    graph: &SourceGraph,
    timed: &TimedSystem<'_, '_>,
    original: &CheckedProbabilisticClaim,
    offered: &crate::GeneralLongRunDocument,
    minimum: bool,
    budget: &mut Budget<'_>,
) -> Result<Option<ProbabilityCertificateRejection>, Error> {
    // An unknown continuation is not a physical lock or a payoff. Whole
    // support existence is independent of fairness and selected routing.
    let continuation = continuation::classify(graph, budget)?;
    let locks = graph.physical_lock_keys(timed, offered.scale, budget)?;
    if graph.nodes.keys().any(|key| {
        !locks.contains(key) && !continuation.can_reach_divergent_observations.contains(key)
    }) {
        return Err(unavailable());
    }
    if let Some(rejection) = graph.check_routing(timed, original, offered, budget)? {
        return Ok(Some(rejection));
    }
    let components = graph.accepting_components(timed, original, offered.scale, budget)?;
    // The family fixes the entire positive full-support cover recipe. Its
    // independently derived c_delta precedes every geometric error choice;
    // optimal cores may omit original fairness and observations.
    let half =
        Rational::new(Integer::from(1_u64), Integer::from(2_u64)).map_err(|_| unavailable())?;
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
    work: Option<&filament_exact::WorkScope>,
) -> Result<ExactProbabilityCertificateCheck, Error> {
    let scope = work.map_or_else(
        || filament_exact::WorkScope::new(limits.accounting),
        |scope| scope.narrow(limits.accounting),
    );
    let mut meter = scope.meter().with_cancel(cancel.clone());
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel,
        meter: &mut meter,
        storage: &mut storage,
    };
    let (offered, graph, bound) =
        match checked_subject(system, claims, item, bytes, &mut budget, &scope) {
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
                document: bytes.into(),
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
            Bound::AtLeast(threshold) => own >= threshold,
            Bound::AtMost(threshold) => own <= threshold,
        } {
            return Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::ThresholdMissed,
                    at: ProbabilityCertificateLocus::ProductState(key.clone()),
                },
            ));
        }
        budget.retain(key.as_bytes().len().saturating_add(256))?;
        coverage.push((*position, Some(own.clone())));
        bindings.push(binding.clone());
        instances.push(instance);
        value = Some(match value {
            Some(old) => match &bound {
                Bound::AtLeast(_) => old.min(own.clone()),
                Bound::AtMost(_) => old.max(own.clone()),
            },
            None => own.clone(),
        });
    }
    document::poll(cancel)?;
    Ok(ExactProbabilityCertificateCheck::Accepted(
        ExactProbabilityAcceptance {
            initial_values: Some(CheckedInitialValues {
                instances,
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
            document: Some(bytes.into()),
            bound: None,
            policy: Vec::new(),
        },
    ))
}

/// Rebuild the same original source before minting a strict counterexample.
#[implements("FR-921-AC-24", "FR-921-AC-28", "FR-921-AC-29", "FR-921-AC-33")]
pub(in crate::probability_certificate) fn replay(
    system: &ModelSystem<'_>,
    witness: &crate::ProbabilisticCounterexample,
    limits: document::ProbabilityDocumentLimits,
    cancel: &crate::Cancel,
    work: Option<&filament_exact::WorkScope>,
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
    let scope = work.map_or_else(
        || filament_exact::WorkScope::new(limits.accounting),
        |scope| scope.narrow(limits.accounting),
    );
    let mut meter = scope.meter().with_cancel(cancel.clone());
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel,
        meter: &mut meter,
        storage: &mut storage,
    };
    let (offered, graph, bound) = match checked_subject(
        system,
        claims,
        &witness.item,
        subsystem.as_bytes(),
        &mut budget,
        &scope,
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
}
