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
use filament_exact::Rational;
use fsl_eval::simulation::model::PredicateReading;

/// Whether the claim has the shape the profile covers at all.
pub(super) fn candidate(claim: fsl_replay::ClaimRef<'_>) -> bool {
    matches!(claim.form(), ProbForm::MeanTime { .. })
}

/// `Ok` when every premise holds; otherwise the report to settle.
#[implements("FR-198-AC-11", "FR-198-AC-12", "FR-198-AC-13", "FR-198-AC-14")]
#[implements("FR-198-AC-15")]
pub(super) fn admit<'a>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    request: &ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'a mut ItemExec<'a>,
    subject: SubjectLimits<'_>,
) -> Result<(), Box<EngineReport>> {
    let claim = request.claim;
    let premise = |exec: &ItemExec<'_>| {
        Box::new(settled(
            ExactProbBuildIssue::RegionNotBuilt(fsl_eval::simulation::model::RegionCause::Fairness),
            subject,
            exec,
        ))
    };
    let ProbForm::MeanTime { until, .. } = &claim.form() else {
        return Err(premise(exec));
    };
    if claim.activation().is_each()
        || !matches!(claim.scheduler(), ProbScheduler::Every)
        || fsl_semantics::check::claim_reads_clock(claim.claim())
        || fairness_records::admit_fair_profile(claim).is_err()
    {
        return Err(premise(exec));
    }
    let limits = &request.limits;
    let source_result = {
        let operations = candidate::NativeProbabilityOperations;
        let mut admission = crate::exact_probabilistic::route::ProbabilityOperations::admission(
            &operations,
            exec,
        );
        kernel::source(
            system,
            timed,
            claim.subject(),
            limits,
            &mut admission,
            operations,
        )
    };
    let source = match source_result {
        Ok(source) => source,
        Err(BuildError::OutsideStage) => return Err(premise(exec)),
        Err(error) => return Err(Box::new(build_error(error, subject, exec))),
    };
    if single_initial(&source.initial).is_none() || !source.full_resets {
        return Err(premise(exec));
    }
    let bindings = bindings(system, claim, exec)
        .map_err(|error| Box::new(build_refusal(error, subject, exec)))?;
    // One shared allowance for this gate's retained vectors.
    let failure = std::cell::RefCell::new(None);
    let mut retained = source.retained_bytes;
    let mut charge = |exec: &mut ItemExec<'_>, _: usize, bytes: usize| -> Result<(), ()> {
        let stop = |refusal| {
            *failure.borrow_mut() = Some(refusal);
        };
        if let Err(record) = exec.poll() {
            stop(ProductRefusal::Stopped(ProductStop::Record(record)));
            return Err(());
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
        Ok(())
    };
    let stopped = |exec: &ItemExec<'_>| {
        match failure.borrow_mut().take() {
            Some(refusal) => Box::new(build_refusal(refusal, subject, exec)),
            None => premise(exec),
        }
    };
    for (_, reference) in bindings {
        charge(
            exec,
            1,
            source
                .states
                .len()
                .saturating_mul(std::mem::size_of::<Root>()),
        )
        .map_err(|()| stopped(exec))?;
        let mut roots = Vec::with_capacity(source.states.len());
        for state in &source.states {
            let readings = {
                let mut context = exec.ctx_mut();
                system.state_predicates(&state.model, &[(until, reference.as_ref())], &mut *context)
            }
            .map_err(|error| {
                Box::new(build_refusal(
                    ProductRefusal::Expansion(error),
                    subject,
                    exec,
                ))
            })?;
            let target = match readings.first() {
                Some(PredicateReading::True) => true,
                Some(PredicateReading::False) => false,
                Some(PredicateReading::Refused(outcome)) => {
                    return Err(Box::new(build_refusal(
                        ProductRefusal::PredicateShared(outcome.clone()),
                        subject,
                        exec,
                    )))
                }
                Some(PredicateReading::Undefined { .. }) | None => return Err(premise(exec)),
            };
            let mut actions = Vec::with_capacity(state.choices.len());
            for choice in &state.choices {
                charge(
                    exec,
                    1 + choice.draws.len(),
                    choice
                        .draws
                        .len()
                        .saturating_mul(std::mem::size_of::<(usize, Rational)>()),
                )
                .map_err(|()| stopped(exec))?;
                let mut law = Vec::with_capacity(choice.draws.len());
                for draw in &choice.draws {
                    let [post] = draw.posts.as_slice() else {
                        return Err(premise(exec));
                    };
                    let probability =
                        super::arithmetic::copy(exec, &draw.probability).map_err(|fail| {
                            Box::new(document_failure(
                                candidate::arithmetic_error(fail),
                                subject,
                                exec,
                            ))
                        })?;
                    law.push((*post, probability));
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
        match admits(&roots, exec) {
            Ok(true) => {}
            Ok(false) => return Err(premise(exec)),
            Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                return Err(Box::new(build_refusal(
                    ProductRefusal::Stopped(crate::exact_probabilistic::ProductStop::Record(
                        record,
                    )),
                    subject,
                    exec,
                )))
            }
            Err(crate::exact_probabilistic::Fail::Kernel(_)) => return Err(Box::new(broken())),
        }
    }
    Ok(())
}
