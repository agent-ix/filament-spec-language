// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Every delay-ratio production, independently checked on the public path.

use crate::analyze::exact::candidate::CandidateBudget;
use crate::analyze::exact::*;
use crate::exact_probabilistic::elapsed_region::long_run as kernel;
use crate::exact_probabilistic::{
    decide_general_delay_long_run_mdp, ExactProbLimits, ExtRational, Graph, LongRunResult,
    UnboundedObjective,
};
use crate::exact_probabilistic::{ProbProduct, ProductAction};
use fsl_eval::simulation::model::RegionCause;
use fsl_replay::{write_general_long_run_probability_certificate, ProbabilitySubsystemCertificate};
use fsl_semantics::check::{ClaimActivation, TemporalProfile};
use ix_trace_rs::implements;

#[path = "general/conditional.rs"]
mod conditional;
#[path = "general/document.rs"]
mod document;

struct Part {
    source: kernel::Source,
    solution: LongRunResult,
    reference: Option<ObjectReference>,
}

/// Bridge the existing candidate owners after its temporary admission borrow
/// has ended. The WorkScope clone is the same paid prefix, and retained storage
/// remains the candidate's original counter.
#[allow(
    clippy::too_many_arguments,
    reason = "Pass existing source and caller owners without a second budget context."
)]
#[implements("FR-204-AC-44", "FR-204-AC-45")]
fn refine_source_locks(
    source: &mut kernel::Source,
    timed: &TimedSystem<'_, '_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    grid: &kernel::Grid,
    needed: &[bool],
    limits: &ExactProbLimits,
    storage_bound: u64,
    candidate: &mut CandidateBudget<'_>,
    cancel: &Cancel,
) -> Result<bool, kernel::SourceError> {
    let work = candidate.work_scope().clone();
    source.mark_ready_source_locks(
        timed,
        claim,
        grid,
        needed,
        limits,
        &work,
        &mut candidate.retained,
        storage_bound,
        cancel,
    )
}

/// Reconstruct the original Every source before candidate solving. Each uses
/// its original conditional history; an unestablished source premise retains
/// the native explicit region-unavailable cause.
#[implements("FR-204-AC-45", "FR-204-AC-46", "FR-920-AC-11", "FR-921-AC-33")]
pub(in crate::analyze::exact) fn run_in_scope(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    work: WorkScope,
) -> EngineReport {
    if matches!(request.claim.activation, ClaimActivation::Each { .. }) {
        return conditional::run_in_scope(request, cancel, tamper, tamper_witness, work);
    }
    let claim = request.claim;
    let ProbForm::LongRunFraction {
        predicate: _,
        bound,
        ..
    } = &claim.form
    else {
        return broken();
    };
    let simulation = request.subject.simulation.clone();
    let subject = SubjectLimits {
        expansion: simulation.expansion,
        meter: &simulation.meter,
    };
    let unavailable = || {
        settled(
            &ExactProbBuildIssue::RegionNotBuilt(RegionCause::DelayWeightedFraction),
            subject,
        )
    };
    if !matches!(claim.activation, ClaimActivation::Origin)
        || !matches!(claim.scheduler, ProbScheduler::Every)
        || !matches!(
            TemporalProfile::from_identity(claim.profile.identity()),
            Some(TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension)
        )
    {
        return unavailable();
    }
    let system = match admit_in_scope(simulation.clone(), work.clone(), cancel) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject),
    };
    let timed = match TimedSystem::for_subject(&system, &claim.subject) {
        Ok(timed) => timed,
        Err(_) => return unavailable(),
    };
    if !matches!(
        timed.source().source,
        fsl_semantics::source::TimeSourceKind::Dense
    ) {
        return unavailable();
    }
    let limits = request.limits;
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits, simulation.meter);
    let mut candidate = CandidateBudget::new(document_limits, &work, cancel);
    let grid = match kernel::derive_grid(&timed, claim, &limits, cancel, &mut candidate.admission())
    {
        Ok(grid) => grid,
        Err(error) => return reset_long_run::build_error(error, subject),
    };
    let bindings = match reset_long_run::bindings(&system, claim) {
        Ok(bindings) => bindings,
        Err(error) => return build_refusal(error, subject),
    };
    if bindings.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInstance));
    }
    let identity = match claim_subject::claim_identity(claim) {
        Ok(identity) => identity,
        Err(error) => return graph_failure(error, &limits, subject),
    };
    let objective = match bound {
        Bound::AtLeast(_) => UnboundedObjective::Min,
        Bound::AtMost(_) => UnboundedObjective::Max,
    };
    let mut parts = Vec::new();
    for (instance, reference) in bindings {
        let mut source = match kernel::every_free_native(
            kernel::SourceSubject {
                timed: &timed,
                claim,
                instance,
                binding: reference.as_ref(),
                activation: None,
                grid: &grid,
            },
            document_limits,
            cancel,
            candidate.admission(),
        ) {
            Ok(source) => source,
            Err(kernel::SourceError::Document(ProbabilityDocumentError::UndefinedPredicate(_)))
            | Err(kernel::SourceError::Timed(
                fsl_eval::simulation::model::TimedStop::Undefined(_)
                | fsl_eval::simulation::model::TimedStop::Undecided(_),
            ))
            | Err(kernel::SourceError::Kernel(
                crate::exact_probabilistic::reset_long_run::BuildError::UndefinedReplay,
            )) => {
                return super::run_in_scope(request, cancel, tamper, tamper_witness, work.clone());
            }
            Err(kernel::SourceError::Document(error)) => return document_failure(error, subject),
            Err(kernel::SourceError::Product(error)) => return build_refusal(error, subject),
            Err(kernel::SourceError::Kernel(error)) => {
                return reset_long_run::build_error(error, subject)
            }
            Err(kernel::SourceError::Timed(error)) => {
                return reset_long_run::build_error(
                    crate::exact_probabilistic::reset_long_run::timed_error(error),
                    subject,
                )
            }
        };
        if source.product.initial.is_empty() {
            return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
        }
        if !source.dead.is_empty() {
            if let Err(error) = candidate.reserve(source.product.states.len()) {
                return document_failure(error, subject);
            }
            let mut needed = vec![false; source.product.states.len()];
            for state in &source.dead {
                needed[state.index()] = true;
            }
            if let Err(error) = refine_source_locks(
                &mut source,
                &timed,
                claim,
                &grid,
                &needed,
                &limits,
                document_limits.storage_bytes,
                &mut candidate,
                cancel,
            ) {
                return match error {
                    kernel::SourceError::Document(error) => document_failure(error, subject),
                    kernel::SourceError::Product(error) => build_refusal(error, subject),
                    kernel::SourceError::Kernel(error) => {
                        reset_long_run::build_error(error, subject)
                    }
                    kernel::SourceError::Timed(error) => reset_long_run::build_error(
                        crate::exact_probabilistic::reset_long_run::timed_error(error),
                        subject,
                    ),
                };
            }
            // Only an actual Ready position can gain a separately proved
            // source-lock payoff; unknown accounting dead ends remain unknown.
            if !source.dead.is_empty() {
                return unavailable();
            }
        }
        let accepting = match source.accepting_components(&mut candidate.meter, cancel) {
            Ok(accepting) => accepting,
            Err(crate::exact_probabilistic::FairProductError::Product(error)) => {
                return unbounded_failure(error, &limits, subject)
            }
            Err(
                crate::exact_probabilistic::FairProductError::MissingOperation
                | crate::exact_probabilistic::FairProductError::InvalidForm
                | crate::exact_probabilistic::FairProductError::UnfairWitness,
            ) => return broken(),
        };
        if let Err(error) = candidate.reserve(source.product.states.len()) {
            return document_failure(error, subject);
        }
        let mut target = vec![false; source.product.states.len()];
        for component in &accepting {
            for state in component {
                target[*state] = true;
            }
        }
        for (state, _) in &source.product.decided {
            target[state.index()] = true;
        }
        let mut domain = {
            let graph = match Graph::new(&source.product) {
                Ok(graph) => graph,
                Err(error) => return unbounded_failure(error, &limits, subject),
            };
            match graph.almost_sure_reach_with_work(&target, &mut || {
                crate::exact_probabilistic::charge_refinement_work(&mut candidate.meter, cancel)
            }) {
                Ok(domain) => domain,
                Err(error) => return unbounded_failure(error, &limits, subject),
            }
        };
        if domain.iter().any(|covered| !*covered) {
            for covered in &mut domain {
                *covered = !*covered;
            }
            match refine_source_locks(
                &mut source,
                &timed,
                claim,
                &grid,
                &domain,
                &limits,
                document_limits.storage_bytes,
                &mut candidate,
                cancel,
            ) {
                Ok(true) => {}
                Ok(false) => return unavailable(),
                Err(error) => {
                    return match error {
                        kernel::SourceError::Document(error) => document_failure(error, subject),
                        kernel::SourceError::Product(error) => build_refusal(error, subject),
                        kernel::SourceError::Kernel(error) => {
                            reset_long_run::build_error(error, subject)
                        }
                        kernel::SourceError::Timed(error) => reset_long_run::build_error(
                            crate::exact_probabilistic::reset_long_run::timed_error(error),
                            subject,
                        ),
                    }
                }
            }
            // Every supplied accepting component was already a target, so
            // the uncovered mask cannot add a lock inside one of those cores.
            for (state, _) in &source.product.decided {
                target[state.index()] = true;
            }
            let graph = match Graph::new(&source.product) {
                Ok(graph) => graph,
                Err(error) => return unbounded_failure(error, &limits, subject),
            };
            match graph.almost_sure_reach_with_work(&target, &mut || {
                crate::exact_probabilistic::charge_refinement_work(&mut candidate.meter, cancel)
            }) {
                Ok(domain) if domain.iter().all(|covered| *covered) => {}
                Ok(_) => return unavailable(),
                Err(error) => return unbounded_failure(error, &limits, subject),
            }
        }
        let predicate = source
            .product
            .labels
            .iter()
            .map(|labels| labels[0])
            .collect::<Vec<_>>();
        let solution = match decide_general_delay_long_run_mdp(
            &source.product,
            &predicate,
            &accepting,
            objective,
            &limits,
            cancel,
            &mut candidate.meter,
        ) {
            Ok(solution) => solution,
            Err(error) => return unbounded_failure(error, &limits, subject),
        };
        if let Err(error) = candidate.reserve(std::mem::size_of::<Part>()) {
            return document_failure(error, subject);
        }
        parts.push(Part {
            source,
            solution,
            reference,
        });
    }
    if let Err(error) = candidate.reserve(
        parts
            .len()
            .saturating_mul(std::mem::size_of::<(&ProbProduct, &LongRunResult)>()),
    ) {
        return document_failure(error, subject);
    }
    let borrowed = parts
        .iter()
        .map(|part| (&part.source.product, &part.solution))
        .collect::<Vec<_>>();
    let fairness = match fairness_records::fair_records(
        &system,
        claim,
        document_limits,
        cancel,
        &mut candidate.meter,
        &mut candidate.retained,
    ) {
        Ok(fairness) => fairness,
        Err(error) => return document_failure(error, subject),
    };
    let mut document = match document::document(
        document::Subject {
            identity: identity.clone(),
            claim,
            unit: timed.source().unit_node.clone(),
            scale: grid.scale,
            residual_choice: parts.iter().any(|part| part.source.residual_choice),
        },
        &borrowed,
        fairness,
        &mut candidate,
        |part, state, choice, candidate| {
            action(&system, &parts[part].source, state, choice, candidate)
        },
    ) {
        Ok(document) => document,
        Err(error) => return document_failure(error, subject),
    };
    let failing = parts.iter().enumerate().find_map(|(part, data)| {
        data.source
            .product
            .initial
            .iter()
            .find_map(|(_, _, state)| {
                let Some(ExtRational::Finite(value)) = data.solution.values.get(state.index())
                else {
                    return None;
                };
                (!holds(bound, value)).then_some((part, *state))
            })
    });
    let checker = match check_subject(&simulation, cancel) {
        Some(Ok(checker)) => checker,
        Some(Err(error)) => return EngineReport::Refused(admission(&error)),
        None => return broken(),
    };
    if let Some((part, state)) = failing {
        let bytes = match write_general_long_run_probability_certificate(
            &document,
            document_limits,
            cancel,
        ) {
            Ok(bytes) => bytes,
            Err(error) => return document_failure(error, subject),
        };
        let subsystem =
            match ProbabilitySubsystemCertificate::from_bytes(&bytes, document_limits, cancel) {
                Ok(subsystem) => subsystem,
                Err(error) => return document_failure(error, subject),
            };
        let data = &parts[part];
        let Some(initial) = data.source.model_at(state) else {
            return broken();
        };
        let Some(initial_key) = data.source.product.states[state.index()]
            .certificate_state
            .as_ref()
        else {
            return broken();
        };
        let mut witness = ProbabilisticCounterexample {
            item: identity.clone(),
            binding: data.reference.clone(),
            instance: None,
            initial: initial.clone(),
            initial_key: initial_key.clone(),
            scheduler: Vec::new(),
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper_witness {
            tamper(&mut witness);
        }
        let replayed = checker.replay_witness_with_work_scope(
            &identity,
            &witness,
            &limits,
            cancel,
            Some(&work),
        );
        return finish_replay(
            replayed,
            claim,
            &system,
            ReplayWitness {
                witness: &witness,
                scheduler: &[],
            },
            &limits,
            subject,
            cancel,
        );
    }
    let mut certificate = ExactProbabilityCertificate {
        values: document.certificate.values.clone(),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
        document.certificate.values = certificate.values.clone();
    }
    let bytes =
        match write_general_long_run_probability_certificate(&document, document_limits, cancel) {
            Ok(bytes) => bytes,
            Err(error) => return document_failure(error, subject),
        };
    let claims = match simulation.source_package() {
        Some(package) => package.graph().probabilistic_model().claims(),
        None => return broken(),
    };
    let checked = checker.check_document_as_with_work_scope(
        claims,
        &identity,
        &bytes,
        fsl_replay::CertificateRole::Claim,
        document_limits,
        cancel,
        &work,
    );
    checked_report(checked, certificate, None, None, subject)
}

fn holds(bound: &Bound, value: &Rational) -> bool {
    match bound {
        Bound::AtLeast(threshold) => value >= threshold,
        Bound::AtMost(threshold) => value <= threshold,
    }
}

#[implements("FR-196-AC-31", "FR-920-AC-11")]
fn action(
    system: &ModelSystem<'_>,
    source: &kernel::Source,
    state: crate::exact_probabilistic::ProbStateId,
    choice: &ProductAction,
    candidate: &mut CandidateBudget<'_>,
) -> Result<fsl_replay::ProductAction, ProbabilityDocumentError> {
    if matches!(choice, ProductAction::Identity(_)) {
        let schedule = source
            .schedule_for(state, choice)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        candidate
            .reserve(std::mem::size_of::<fsl_replay::Schedule>() + schedule.as_bytes().len())?;
        return Ok(fsl_replay::ProductAction::Identity(schedule.clone()));
    }
    canonical_action(system, &source.product, choice, &|key| {
        key.certificate_state
            .clone()
            .ok_or(ProbabilityDocumentError::Malformed)
    })
}
