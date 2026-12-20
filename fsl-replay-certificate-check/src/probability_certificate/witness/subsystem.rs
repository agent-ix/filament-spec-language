// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-202's checked-subject subsystem entry for untimed long-run fractions,
//! expected rewards and unwindowed `eventually`, `until` and `always` claims.

use super::*;
use crate::probability_certificate::document::{long_run, refutation};
use ix_trace_rs::implements;

/// Bind the evidence to the checked claim, rebuild the workload- or
/// scheduler-induced chain and check its certificate in the counterexample
/// role. A token is minted only after the strict refutation comparison and a
/// final cancellation poll.
#[implements("FR-203-AC-32")]
#[implements("FR-202-AC-49")]
pub(super) fn replay(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &ProbabilisticCounterexample,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ProbabilityWitnessReplay, ProbabilityWitnessError> {
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        if let Some(subsystem) = &witness.subsystem {
            if super::super::document::reset_long_run::owns(
                subsystem.as_bytes(),
                document_limits,
                cancel,
            )? {
                return super::super::document::reset_long_run::replay(
                    system,
                    witness,
                    document_limits,
                    cancel,
                    Some(meter),
                );
            }
        }
        let long_run_claim = matches!(claim.form(), ProbForm::LongRunFraction { .. });
        let fair_minimum_ranked = !claim.fairness().is_empty()
            && matches!(claim.scheduler(), ProbScheduler::Every)
            && matches!(
                claim.form(),
                ProbForm::Reach {
                    bound: Bound::AtLeast(_),
                    target: ReachTarget::Eventually(_),
                }
            )
            && witness.subsystem.as_ref().is_some_and(|certificate| {
                serde_json::from_slice::<serde_json::Value>(certificate.as_bytes())
                    .ok()
                    .is_some_and(|document| {
                        document
                            .pointer("/objective/base/profile")
                            .and_then(serde_json::Value::as_str)
                            == Some("filament.probability-objective/cyclic-mdp-fair-eventual/v1")
                            && document.get("ranking").is_some()
                    })
            });
        if fair_minimum_ranked
            && !super::super::cyclic::admit_acyclic_probabilistic_refutation_subject(
                system,
                limits,
                cancel,
                Some(meter),
            )
            .map_err(bounded::document_error)?
        {
            return Err(ProbabilityWitnessError::CertificateRejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("ranking"),
                },
            ));
        }
        if !(long_run_claim
            || matches!(claim.form(), ProbForm::ExpectedReward { .. })
            || matches!(
                claim.form(),
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_)
                        | ReachTarget::Until(..)
                        | ReachTarget::Always(_),
                    ..
                }
            ))
            && !matches!(
                claim.form(),
                ProbForm::Probability {
                    event: filament_checked::model::probabilistic::Event::Formula { .. },
                    ..
                }
            )
            || !witness.paths.is_empty()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        // Only the long-run profile reads a fairness set (FR-412-AC-27).
        if (!claim.fairness().is_empty()
            && !long_run_claim
            && !matches!(
                &claim.form(),
                ProbForm::Reach {
                    target: ReachTarget::Eventually(_),
                    ..
                } | ProbForm::Probability {
                    event: filament_checked::model::probabilistic::Event::Formula { .. },
                    ..
                }
            ))
            || crate::probability_certificate::subject_clock(system, claim, meter)?
                != crate::probability_certificate::SubjectClock::Untimed
        {
            return Err(ExactProbabilityGraphError::UnsupportedClaimForm.into());
        }
        let subsystem = witness
            .subsystem
            .as_ref()
            .ok_or(ProbabilityWitnessError::Refused)?;
        let bindings = claim_bindings(system, claim, meter.bounds(), meter.storage())?;
        let reference = match witness.binding.as_ref() {
            Some(reference) => Some(
                &bindings
                    .iter()
                    .find(|binding| &binding.reference == reference)
                    .ok_or(ProbabilityWitnessError::Refused)?
                    .reference,
            ),
            None if bindings.is_empty() => None,
            None => return Err(ProbabilityWitnessError::Refused),
        };
        let initials = system.try_initial(&mut meter.ctx_mut())?;
        if initials.is_empty() {
            return Err(ExactProbabilityGraphError::NoInitialState.into());
        }
        let mut initial = None;
        for candidate in &initials {
            if key_of(system, reference, candidate, limits, cancel, meter)? == witness.initial_key {
                initial = Some(candidate);
                break;
            }
        }
        let initial = initial.ok_or(ProbabilityWitnessError::Refused)?;
        if key_of(system, reference, initial, limits, cancel, meter)? != witness.initial_key
            || key_of(system, reference, &witness.initial, limits, cancel, meter)?
                != witness.initial_key
            || initial.anchor() != witness.initial.anchor()
            || initial.reached_by() != witness.initial.reached_by()
        {
            return Err(ProbabilityWitnessError::Refused);
        }
        let workload = matches!(claim.scheduler(), ProbScheduler::Workload(_));
        // FR-412-AC-27: a long-run witness over every scheduler whose rows are not
        // a deterministic stationary policy is malformed at `policy`, not refused.
        let policy_malformed = || {
            ProbabilityWitnessError::CertificateRejected(ProbabilityCertificateRejection {
                rule: ProbabilityCertificateRule::Malformed,
                at: ProbabilityCertificateLocus::Member("policy"),
            })
        };
        let randomized_long_run = long_run_claim && !workload && !claim.fairness().is_empty();
        let rows = if randomized_long_run {
            Vec::new()
        } else {
            match deterministic_scheduler_rows(&witness.scheduler) {
                Err(ProbabilityWitnessError::Refused) if long_run_claim && !workload => {
                    return Err(policy_malformed())
                }
                other => other?,
            }
        };
        // A workload counterexample has no scheduler. An every-scheduler one
        // carries FR-200's deterministic memoryless scheduler, whose coverage of
        // the induced chain the role checker decides.
        if workload && !rows.is_empty() {
            return Err(ProbabilityWitnessError::Refused);
        }
        let document_limits = ProbabilityDocumentLimits::for_exact(limits);
        let claims = system
            .input()
            .source_probabilistic
            .ok_or(ProbabilityWitnessError::Refused)?
            .claims();
        let member = |error| match error {
            ProbabilityDocumentError::MalformedMember(member)
            | ProbabilityDocumentError::MissingMember(member) => {
                ProbabilityWitnessError::CertificateRejected(ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member(member),
                })
            }
            other => bounded::document_error(other),
        };
        if long_run_claim {
            let long_run_rows = if randomized_long_run {
                witness
                    .scheduler
                    .iter()
                    .map(|(key, choice)| -> Result<_, ProbabilityWitnessError> {
                        let choice = match choice {
                            ProbabilisticSchedulerChoice::Deterministic(action) => {
                                crate::LongRunPolicyChoice::Deterministic(action.clone())
                            }
                            ProbabilisticSchedulerChoice::Randomized(distribution) => {
                                let mut copied = Vec::new();
                                crate::certificate::exact_ops::growth(
                                    &mut copied,
                                    distribution.len(),
                                    meter,
                                )
                                .map_err(|stop| meter.stop_error(stop))?;
                                for (action, weight) in distribution {
                                    copied.push((action.clone(), meter.copy(weight)?));
                                }
                                crate::LongRunPolicyChoice::Randomized(copied)
                            }
                        };
                        Ok((key.clone(), choice))
                    })
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                rows.iter()
                    .map(|(key, action)| {
                        (
                            key.clone(),
                            crate::LongRunPolicyChoice::Deterministic(action.clone()),
                        )
                    })
                    .collect()
            };
            match long_run::check_refutation(
                system,
                claims,
                &witness.item,
                subsystem.as_bytes(),
                &long_run_rows,
                &witness.initial_key,
                document_limits,
                cancel,
                Some(meter),
            )
            .map_err(member)?
            {
                long_run::LongRunRefutation::Checked(check) => match *check {
                    ExactProbabilityCertificateCheck::Accepted(_) => {}
                    ExactProbabilityCertificateCheck::Rejected(rejection) => {
                        return Err(ProbabilityWitnessError::CertificateRejected(rejection));
                    }
                    ExactProbabilityCertificateCheck::AcceptedVacuous(_)
                    | ExactProbabilityCertificateCheck::AcceptedInfinite(_)
                    | ExactProbabilityCertificateCheck::NoInitialState
                    | ExactProbabilityCertificateCheck::NoInstance => {
                        return Err(ProbabilityWitnessError::Refused);
                    }
                },
                long_run::LongRunRefutation::SchedulerRefused if workload => {
                    return Err(ProbabilityWitnessError::Refused);
                }
                long_run::LongRunRefutation::SchedulerRefused => return Err(policy_malformed()),
            }
        } else {
            match refutation::check(
                system,
                claims,
                &witness.item,
                subsystem.as_bytes(),
                &rows,
                witness.binding.as_ref(),
                &witness.initial_key,
                document_limits,
                cancel,
                Some(meter),
            )
            .map_err(member)?
            {
                refutation::SubsystemRefutationCheck::Accepted => {}
                refutation::SubsystemRefutationCheck::Rejected(rejection) => {
                    return Err(ProbabilityWitnessError::CertificateRejected(rejection));
                }
                refutation::SubsystemRefutationCheck::SchedulerRefused => {
                    return Err(ProbabilityWitnessError::Refused);
                }
            }
        }
        poll_cancel(cancel)?;
        Ok(ProbabilityWitnessReplay::Reproduced(Box::new(
            ReproducedProbabilityWitness {
                evidence: super::copy_evidence(witness, system, meter)?,
                mass: Some(meter.integer(1)?),
                undefined: None,
            },
        )))
    })
}
