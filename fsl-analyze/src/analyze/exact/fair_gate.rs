// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer premise gate for a fairness set on an origin expected elapsed claim
//! (FR-198 "Fairness over an expected elapsed claim with a quiescent goal").
//!
//! The gate reads the original subject and decides one thing: whether the claim
//! has the same set of achievable values as its fairness-free twin. It computes
//! no value. A failed semantic premise settles the existing typed
//! `RegionCause::Fairness` stop; a real source refusal, limit or cancellation
//! keeps its own typed cause.

use super::reset_long_run::{bindings, build_error};
use super::*;
use crate::exact_probabilistic::fair_elapsed::{admits, Root};
use crate::exact_probabilistic::reset_long_run::{self as kernel, BuildError};
use filament_exact::{Charge, ChargePoint, Integer};
use fsl_eval::simulation::model::PredicateReading;
use fsl_semantics::check::ClaimActivation;

/// Whether the claim has the shape the profile covers at all.
pub(super) fn candidate(claim: &fsl_semantics::check::CheckedProbabilisticClaim) -> bool {
    matches!(claim.form, ProbForm::MeanTime { .. })
}

/// `Ok` when every premise holds; otherwise the report to settle.
#[implements("FR-198-AC-11", "FR-198-AC-12", "FR-198-AC-13", "FR-198-AC-14")]
#[implements("FR-198-AC-15")]
pub(super) fn admit(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    request: &ProductRequest<'_>,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
) -> Result<(), Box<EngineReport>> {
    let claim = request.claim;
    let premise = || {
        Box::new(settled(
            &ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness),
            subject,
        ))
    };
    let ProbForm::MeanTime { until, .. } = &claim.form else {
        return Err(premise());
    };
    if !matches!(claim.activation, ClaimActivation::Origin)
        || !matches!(claim.scheduler, ProbScheduler::Every)
        || claim.reads_clock()
        || fairness_records::admit_fair_profile(claim).is_err()
    {
        return Err(premise());
    }
    let limits = &request.limits;
    let work = WorkScope::new(request.subject.simulation.meter);
    let mut meter = work.meter().with_cancel(cancel.clone());
    let source = match kernel::source(system, timed, &claim.subject, limits, cancel, &mut meter) {
        Ok(source) => source,
        Err(BuildError::OutsideStage | BuildError::UndefinedReplay) => return Err(premise()),
        Err(error) => return Err(Box::new(build_error(error, subject))),
    };
    if source.initial.len() != 1 || !source.full_resets {
        return Err(premise());
    }
    let bindings = bindings(system, claim)
        .map_err(|error| Box::new(build_refusal(error, subject)))?;
    let mut retained = source.retained_bytes;
    for (_, reference) in bindings {
        let mut roots = Vec::with_capacity(source.states.len());
        for state in &source.states {
            let readings = system
                .state_predicates_with_cancel(&state.model, &[(until, reference.as_ref())], cancel)
                .map_err(|error| {
                    Box::new(build_refusal(ProductRefusal::Expansion(error), subject))
                })?;
            let target = match readings.first() {
                Some(PredicateReading::True) => true,
                Some(PredicateReading::False) => false,
                Some(PredicateReading::Refused(outcome)) => {
                    return Err(Box::new(build_refusal(
                        ProductRefusal::PredicateRefused(outcome.clone()),
                        subject,
                    )))
                }
                Some(PredicateReading::Undefined { .. }) | None => return Err(premise()),
            };
            let mut actions = Vec::with_capacity(state.choices.len());
            for choice in &state.choices {
                let mut law = Vec::with_capacity(choice.draws.len());
                for draw in &choice.draws {
                    let [post] = draw.posts.as_slice() else {
                        return Err(premise());
                    };
                    law.push((*post, draw.probability.clone()));
                }
                actions.push(law);
            }
            roots.push(Root {
                target,
                terminal: state.terminal,
                locked: state.lock.is_some(),
                actions,
            });
        }
        let mut failure = None;
        let admitted = admits(&roots, |count, bytes| {
            if cancel.poll() {
                if let Some(cause) = cancel.tripped() {
                    failure = Some(ProductRefusal::Stopped(ProductStop::Cancelled(cause)));
                    return Err(());
                }
            }
            let next = retained.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
            if next > limits.document.storage_bytes {
                failure = Some(ProductRefusal::Stopped(ProductStop::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: limits.document.storage_bytes,
                }));
                return Err(());
            }
            retained = next;
            meter
                .charge(
                    Charge::new(ChargePoint::GraphEdge)
                        .work(Integer::from(u64::try_from(count).unwrap_or(u64::MAX))),
                )
                .map_err(|error| {
                    failure = Some(ProductRefusal::PredicateRefused(
                        fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                    ));
                })
        });
        match admitted {
            Ok(true) => {}
            Ok(false) => return Err(premise()),
            Err(()) => {
                let refusal = failure.take().ok_or_else(premise)?;
                return Err(Box::new(build_refusal(refusal, subject)));
            }
        }
    }
    Ok(())
}
