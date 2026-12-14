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
use filament_checked::model::probabilistic::ClaimActivation;
use filament_exact::{Charge, ChargePoint, Integer, Rational};
use fsl_eval::simulation::model::PredicateReading;

/// Whether the claim has the shape the profile covers at all.
pub(super) fn candidate(claim: fsl_replay::ClaimRef<'_>) -> bool {
    matches!(claim.form(), ProbForm::MeanTime { .. })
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
            ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness),
            subject,
        ))
    };
    let ProbForm::MeanTime { until, .. } = &claim.form() else {
        return Err(premise());
    };
    if claim.activation().is_each()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || fsl_semantics::check::claim_reads_clock(claim.claim())
        || fairness_records::admit_fair_profile(claim).is_err()
    {
        return Err(premise());
    }
    let limits = &request.limits;
    let work = WorkScope::new(request.subject.simulation.limits.meter);
    let mut meter = work.meter().with_cancel(cancel.clone());
    let source = match kernel::source(
        system,
        timed,
        claim.subject(),
        limits,
        cancel,
        &mut meter,
        candidate::NativeProbabilityOperations,
    ) {
        Ok(source) => source,
        Err(BuildError::OutsideStage) => return Err(premise()),
        Err(error) => return Err(Box::new(build_error(error, subject))),
    };
    if single_initial(&source.initial).is_none() || !source.full_resets {
        return Err(premise());
    }
    let bindings =
        bindings(system, claim).map_err(|error| Box::new(build_refusal(error, subject)))?;
    // One shared allowance for this gate's retained vectors and scan work.
    let failure = std::cell::RefCell::new(None);
    let mut retained = source.retained_bytes;
    let mut charge = |count: usize, bytes: usize| -> Result<(), ()> {
        let stop = |refusal| {
            *failure.borrow_mut() = Some(refusal);
        };
        if cancel.poll() {
            if let Some(cause) = cancel.tripped() {
                stop(ProductRefusal::Stopped(ProductStop::Cancelled(cause)));
                return Err(());
            }
        }
        let next = retained.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
        if next > limits.document.storage_bytes {
            stop(ProductRefusal::Stopped(ProductStop::Limit {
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
                stop(ProductRefusal::predicate_refused(
                    fsl_eval::simulation::model::ClauseOutcome::Incomplete(error),
                ));
            })
    };
    let stopped = || {
        failure
            .borrow_mut()
            .take()
            .map_or_else(premise, |refusal| Box::new(build_refusal(refusal, subject)))
    };
    for (_, reference) in bindings {
        charge(
            1,
            source
                .states
                .len()
                .saturating_mul(std::mem::size_of::<Root>()),
        )
        .map_err(|()| stopped())?;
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
                        ProductRefusal::PredicateShared(outcome.clone()),
                        subject,
                    )))
                }
                Some(PredicateReading::Undefined { .. }) | None => return Err(premise()),
            };
            let mut actions = Vec::with_capacity(state.choices.len());
            for choice in &state.choices {
                charge(
                    1 + choice.draws.len(),
                    choice
                        .draws
                        .len()
                        .saturating_mul(std::mem::size_of::<(usize, Rational)>()),
                )
                .map_err(|()| stopped())?;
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
        match admits(&roots, &mut charge) {
            Ok(true) => {}
            Ok(false) => return Err(premise()),
            Err(()) => return Err(stopped()),
        }
    }
    Ok(())
}
