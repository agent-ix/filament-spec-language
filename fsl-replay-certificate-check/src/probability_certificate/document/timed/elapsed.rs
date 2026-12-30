// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-877's independent check of an elapsed-quantile document: the checker
//! rebuilds the elapsed clock, activation, completion, censoring and the
//! quantile transform's terminal reward itself (FR-921 "Re-derived by the
//! checker", item 6) and reads nothing of them from the document.

use super::*;
use ix_trace_rs::implements;

mod elapsed_region;
pub(in crate::probability_certificate) use elapsed_region::long_run::{
    check as check_general_long_run, first_free_undefined_race, replay as replay_general_long_run,
};

pub(super) use elapsed_region::eligible as symbolic_eligible;

pub(super) use elapsed_region::replay_subsystem;

/// The checked claim's elapsed-quantile query.
pub(super) struct Query<'a> {
    pub(super) q: &'a Rational,
    pub(super) bound: &'a Bound,
    pub(super) from: &'a filament_checked::model::probabilistic::CheckedPredicate,
    pub(super) until: &'a filament_checked::model::probabilistic::CheckedPredicate,
    pub(super) within: &'a Rational,
}

pub(super) fn query(claim: &CheckedProbabilisticClaim) -> Option<Query<'_>> {
    let filament_checked::model::probabilistic::ProbForm::Quantile {
        q,
        measure:
            filament_checked::model::probabilistic::BoundedMeasure::Elapsed {
                from,
                until,
                within,
                ..
            },
        threshold,
    } = &claim.form()
    else {
        return None;
    };
    Some(Query {
        q,
        bound: threshold,
        from,
        until,
        within,
    })
}

/// The threshold `c` of the claim's comparison.
pub(super) fn threshold(bound: &Bound) -> &Rational {
    match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-32", "FR-204-AC-21")]
#[implements(
    "FR-877-AC-1",
    "FR-877-AC-3",
    "FR-877-AC-4",
    "FR-877-AC-7",
    "FR-877-AC-8",
    "FR-877-AC-9",
    "FR-877-AC-11",
    "FR-877-AC-15",
    "FR-877-AC-16"
)]
#[implements(
    "FR-921-AC-16",
    "FR-921-AC-17",
    "FR-921-AC-18",
    "FR-921-AC-19",
    "FR-921-AC-20"
)]
pub(super) fn check(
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
    let Some(query) = query(claim) else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    if symbolic_eligible(system, timed, claim) {
        if document.cyclic_dtmc
            || document.event.is_some()
            || !document.failures.is_empty()
            || document.reward.is_some()
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        return elapsed_region::check(
            system, timed, claim, bytes, document, scale, route, limits, cancel, meter, storage,
        );
    }
    if route == TimedProbabilityRoute::Region {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    // FR-877: `<= c` normally uses the digital minimum and `>= c` the strict
    // region maximum. A value-free conditional document may use region
    // enumeration for `<= c` when digital route admission is unavailable.
    let (at_least, expected_route) = match &query.bound {
        Bound::AtMost(_) => {
            let value_free = document.values.is_empty()
                && document.ranking.is_empty()
                && document.targets.is_empty();
            (
                false,
                if value_free {
                    route
                } else {
                    TimedProbabilityRoute::Digital
                },
            )
        }
        Bound::AtLeast(_) => (true, TimedProbabilityRoute::Region),
    };
    let workload = matches!(
        claim.scheduler(),
        filament_checked::model::probabilistic::ProbScheduler::Workload(_)
    );
    let optimization = if workload {
        ProbabilityObjective::Workload
    } else if at_least {
        ProbabilityObjective::Maximum
    } else {
        ProbabilityObjective::Minimum
    };
    if route != expected_route || !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if document.optimization != optimization
        || !document.ranking.is_empty()
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let (graph, terminals, activated) = enumerate(
        system, claim, &query, timed, route, scale, limits, cancel, meter, storage,
    )?;
    if activated.is_empty() {
        if document.values.is_empty() && document.ranking.is_empty() {
            return Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(
                ProbabilityValueFreeAcceptance {
                    document: meter.copy_document(bytes),
                    side: if at_least {
                        ProbabilityBoundSide::AtLeast
                    } else {
                        ProbabilityBoundSide::AtMost
                    },
                },
            ));
        }
        return Ok(rejected(
            ProbabilityCertificateRule::InequalityFails,
            graph.initial,
        ));
    }
    if document.values.is_empty() && document.ranking.is_empty() {
        return Ok(rejected(
            ProbabilityCertificateRule::InequalityFails,
            graph.initial,
        ));
    }
    let mut targets = terminals
        .iter()
        .filter(|(_, (_, within))| *within)
        .map(|(key, _)| key.clone())
        .collect::<Vec<_>>();
    targets.sort();
    if targets != document.targets {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let rewards: BTreeMap<_, _> = terminals
        .into_iter()
        .map(|(key, (reward, _))| (key, reward))
        .collect();
    let certificate = ExactProbabilityCertificate {
        values: document.values,
    };
    let (certificate_bound, reading, side) = if workload {
        if at_least {
            (
                Bound::AtMost(meter.copy(query.q)?),
                super::super::super::RewardValues::StrictUpper,
                ProbabilityBoundSide::AtMost,
            )
        } else {
            (
                Bound::AtLeast(meter.copy(query.q)?),
                super::super::super::RewardValues::Exact,
                ProbabilityBoundSide::AtLeast,
            )
        }
    } else if at_least {
        (
            Bound::AtMost(meter.integer(0)?),
            super::super::super::RewardValues::StrictUpper,
            ProbabilityBoundSide::AtMost,
        )
    } else {
        (
            Bound::AtLeast(meter.integer(0)?),
            super::super::super::RewardValues::Exact,
            ProbabilityBoundSide::AtLeast,
        )
    };
    let mut work = super::super::super::GraphWork::metered(meter);
    let mut checked = super::super::super::check_exact_terminal_rewards(
        &graph,
        &rewards,
        &certificate,
        optimization,
        &certificate_bound,
        reading,
        side,
        &activated,
        super::super::super::TerminalOrder::Topological,
        cancel,
        &mut work,
    )
    .map_err(|error| super::window::graph_failure(&mut work, error))?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut checked {
        accepted.document = meter.copy_document(bytes);
    }
    Ok(checked)
}

/// Check a bounded probability comparison over a timed Steps or Elapsed
/// measure by reconstructing its monitor and pricing the terminal event.
#[implements("FR-204-AC-21")]
#[allow(clippy::too_many_arguments)]
pub(super) fn check_event(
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
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    use filament_checked::model::probabilistic::ProbScheduler;
    let ProbForm::Probability {
        bound,
        event: Event::Compare { .. },
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    let expected = match bound {
        Bound::AtLeast(_) => ProbabilityObjective::Minimum,
        Bound::AtMost(_) => ProbabilityObjective::Maximum,
    };
    let optimization_admitted = if matches!(claim.scheduler(), ProbScheduler::Workload(_)) {
        super::workload_objective(document.optimization)
    } else {
        document.optimization == expected
    };
    if route != TimedProbabilityRoute::Digital
        || !claim.fairness().is_empty()
        || !optimization_admitted
        || !document.ranking.is_empty()
        || document.cyclic_dtmc
        || document.event.is_some()
        || !document.failures.is_empty()
        || document.reward.is_some()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let Some((_, watch)) = super::bounded_event(claim, scale, meter)? else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
        .map_err(|_| ProbabilityDocumentError::Unsupported)?
        .map(|binding| binding.reference);
    let window = super::time_bound(claim, scale)?;
    let mut terminals = BTreeMap::new();
    let mut activated = BTreeSet::new();
    let graph = super::enumerate_digital_deadline(
        system,
        timed,
        claim,
        binding.as_ref(),
        None,
        &watch,
        window,
        scale,
        limits,
        cancel,
        meter,
        storage,
        &mut terminals,
        &mut activated,
        None,
    )?;
    let mut targets = terminals
        .iter()
        .filter(|(_, (_, holds))| *holds)
        .map(|(key, _)| key.clone())
        .collect::<Vec<_>>();
    targets.sort();
    if targets != document.targets {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let rewards: BTreeMap<_, _> = terminals
        .into_iter()
        .map(|(key, (reward, _))| (key, reward))
        .collect();
    let certificate = ExactProbabilityCertificate {
        values: document.values,
    };
    let mut work = super::super::super::GraphWork::metered(meter);
    let mut checked = super::super::super::check_exact_terminal_rewards(
        &graph,
        &rewards,
        &certificate,
        document.optimization,
        bound,
        super::super::super::RewardValues::Exact,
        match bound {
            Bound::AtLeast(_) => super::super::super::ProbabilityBoundSide::AtLeast,
            Bound::AtMost(_) => super::super::super::ProbabilityBoundSide::AtMost,
        },
        &activated,
        super::super::super::TerminalOrder::Topological,
        cancel,
        &mut work,
    )
    .map_err(|error| super::window::graph_failure(&mut work, error))?;
    if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut checked {
        accepted.document = meter.copy_document(bytes);
    }
    Ok(checked)
}

/// The checker's own graph of the elapsed-quantile product, the decided
/// measures' rewards (`(reward, within)` per terminal key) and the keys of
/// every activated state. `<= c` is enumerated over the digital route and
/// `>= c` over the region route, whose `M < c` is strict.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FR-203-AC-32", "FR-204-AC-21")]
#[implements(
    "FR-921-AC-16",
    "FR-921-AC-17",
    "FR-921-AC-18",
    "FR-921-AC-19",
    "FR-921-AC-20"
)]
fn enumerate(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    query: &Query<'_>,
    timed: &TimedSystem<'_, '_>,
    route: TimedProbabilityRoute,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<
    (
        CheckerGraph,
        BTreeMap<ProbabilityProductKey, (Rational, bool)>,
        BTreeSet<ProbabilityProductKey>,
    ),
    ProbabilityDocumentError,
> {
    let at_least = matches!(query.bound, Bound::AtLeast(_));
    let window = time_units(query.within, scale).ok_or(ProbabilityDocumentError::Unsupported)?;
    let threshold_units =
        time_units(threshold(query.bound), scale).ok_or(ProbabilityDocumentError::Unsupported)?;
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
        .map_err(|_| ProbabilityDocumentError::Unsupported)?
        .map(|binding| binding.reference);
    let watch = Watch::Elapsed(ElapsedWatch {
        from: query.from,
        until: query.until,
        q: if matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ) {
            meter.integer(0)?
        } else {
            meter.copy(query.q)?
        },
        threshold: threshold_units,
        strict: at_least,
        event_at_least: None,
    });
    let mut terminals = BTreeMap::new();
    let mut activated = BTreeSet::new();
    let graph = if route == TimedProbabilityRoute::Region {
        enumerate_region_deadline(
            system,
            timed,
            claim,
            binding.as_ref(),
            &watch,
            window,
            scale,
            scale,
            limits,
            cancel,
            meter,
            storage,
            &mut terminals,
            &mut activated,
            false,
        )?
    } else {
        enumerate_digital_deadline(
            system,
            timed,
            claim,
            binding.as_ref(),
            None,
            &watch,
            window,
            scale,
            limits,
            cancel,
            meter,
            storage,
            &mut terminals,
            &mut activated,
            None,
        )?
    };
    Ok((graph, terminals, activated))
}

/// FR-877: replay a path-set refutation of an elapsed-quantile claim.
///
/// The checker enumerates the elapsed product itself, exactly as it does to
/// check a certificate, and reads the witness as paths of product-state keys
/// from the initial state to a decided measure the refutation counts: `M > c`
/// (or censored) for `<= c`, `M < c` for `>= c`. The witness's own action
/// spellings are not trusted; the paths select one choice per state, and the
/// counted mass and the mass of every decided measure are recomputed under it.
/// `<= c` is refuted when the counted mass exceeds `(1 - q)` of the decided
/// mass (the transform's minimum is negative); `>= c` when it is positive and
/// reaches `q` of the decided mass (the transform's maximum is not negative).
#[implements("FR-203-AC-32")]
#[implements(
    "FR-877-AC-2",
    "FR-877-AC-4",
    "FR-877-AC-8",
    "FR-877-AC-9",
    "FR-877-AC-13"
)]
pub(super) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    query: &Query<'_>,
    witness: &super::super::super::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<
    super::super::super::ProbabilityWitnessReplay,
    super::super::super::ProbabilityWitnessError,
> {
    use super::super::super::{
        ProbabilityWitnessError as Error, ProbabilityWitnessReplay as Replay,
    };
    let unsupported = || Error::Graph(ExactProbabilityGraphError::UnsupportedClaimForm);
    let from_document = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Limit { limit, bound, .. } => Error::Limit {
            limit: limit.model_limit(),
            value: bound,
        },
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        ProbabilityDocumentError::Graph(error) => Error::Graph(error),
        error @ (ProbabilityDocumentError::Stopped(_)
        | ProbabilityDocumentError::Kernel(_)
        | ProbabilityDocumentError::Build(_)) => Error::from(error),
        _ => unsupported(),
    };
    let at_least = matches!(query.bound, Bound::AtLeast(_));
    if !claim.fairness().is_empty() {
        return Err(unsupported());
    }
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| from_document(timed_refusal(meter, refusal)))?;
        let route = super::admission::certificate_route(
            system,
            &timed,
            claim,
            ProbabilityDocumentLimits::for_exact(limits),
            cancel,
        )
        .map_err(from_document)?;
        if symbolic_eligible(system, &timed, claim) {
            return elapsed_region::replay_paths(
                system,
                &timed,
                claim,
                witness,
                limits,
                cancel,
                Some(meter),
            );
        }
        if !matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Every
        ) {
            return Err(unsupported());
        }
        if route == TimedProbabilityRoute::Region {
            return Err(unsupported());
        }
        if (route == TimedProbabilityRoute::Region) != at_least {
            return Err(unsupported());
        }
        let scale = certificate_scale(system, &timed, claim, route).map_err(from_document)?;
        let reference = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| unsupported())?
            .map(|binding| binding.reference);
        if reference != witness.binding {
            return Err(Error::Refused);
        }
        let mut storage = 0;
        let (graph, terminals, _) = enumerate(
            system,
            claim,
            query,
            &timed,
            route,
            scale,
            document_limits,
            cancel,
            meter,
            &mut storage,
        )
        .map_err(from_document)?;
        if witness.initial_key != graph.initial {
            return Err(Error::Refused);
        }
        let violating = terminals
            .iter()
            .filter(|(_, (_, within))| *within == at_least)
            .map(|(key, _)| key.clone())
            .collect::<BTreeSet<_>>();
        let activated = terminals.keys().cloned().collect::<BTreeSet<_>>();
        let sequences: Vec<Vec<ProbabilityProductKey>> = witness
            .paths
            .iter()
            .map(|path| {
                path.steps
                    .iter()
                    .map(|step| step.post_key.clone())
                    .collect()
            })
            .collect();
        let payoff = Payoff::Elapsed {
            violating: &violating,
            activated: &activated,
            q: query.q,
            strict: at_least,
        };
        let Some((kept, mass)) = price_paths(
            &graph,
            &BTreeMap::new(),
            &payoff,
            &sequences,
            // Every scheduler picks the tied identities, so no two runs of one
            // policy share their keys.
            &mut |_, _| Ok(false),
            limits.max_rational_bits,
            super::Checking { cancel, meter },
        )?
        else {
            return Ok(Replay::Parity);
        };
        // The graph prices the keys; the stated delays have to run them.
        let subject = super::run::RunSubject {
            system,
            timed: &timed,
            claim,
            binding: reference.as_ref(),
            activation_binding: None,
            route,
            grid: scale,
            bound: time_units(query.within, scale).ok_or_else(unsupported)?,
            window_horizon: None,
            steps: None,
        };
        if !super::run::paths_run(&subject, witness, &kept, cancel, meter).map_err(from_document)? {
            return Ok(Replay::Parity);
        }
        // `kept` is ascending, so the kept paths keep the witness's order.
        let mut validated = super::super::super::witness::copy_evidence(witness, system, meter)?;
        let listed = std::mem::take(&mut validated.paths);
        validated.paths = listed
            .into_iter()
            .enumerate()
            .filter(|(index, _)| kept.binary_search(index).is_ok())
            .map(|(_, path)| path)
            .collect();
        Ok(Replay::Reproduced(Box::new(
            super::super::super::ReproducedProbabilityWitness::reproduced(validated, mass),
        )))
    })
}
