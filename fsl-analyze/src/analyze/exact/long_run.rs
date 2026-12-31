// SPDX-License-Identifier: AGPL-3.0-or-later
//! Candidate production for the independently checked DTMC long-run profile.

use super::candidate::{rational_bytes, sort, CandidateBudget};
use super::long_run_document::{long_run_document, weighted_long_run_document};
use super::*;
use crate::exact_probabilistic::{
    build_retaining_monitor_in_scope, build_retaining_monitor_with_budget_in_scope,
    decide_long_run_workload, BudgetedProductError, FairRandomizedWitness, ProductKind,
};
use fsl_engine_probabilistic::exact_probabilistic::{LongRunResult, ZeroWeightResult};
use fsl_replay::{
    read_long_run_probability_certificate, write_long_run_probability_certificate,
    write_weighted_long_run_probability_certificate, LongRunProbabilityComponent,
    ProbabilityDocumentIoLimits,
};
use ix_trace_rs::implements;

#[path = "long_run/general.rs"]
mod general;
pub(super) use general::run as run_delay_general;

type LongRunSolution = (
    Vec<ExtRational>,
    Option<Vec<Option<usize>>>,
    Option<LongRunResult>,
    Option<FairRandomizedWitness>,
);

#[implements("FR-203-AC-29", "FR-203-AC-30", "FR-203-AC-31", "FR-203-AC-32")]
#[implements("FR-203-AC-25")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
#[implements("FR-202-AC-24", "FR-202-AC-25")]
#[implements("FR-199-AC-3")]
#[implements("FR-199-AC-4")]
#[implements("FR-199-AC-5")]
#[implements("FR-199-AC-6")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-33")]
#[implements("FR-940-AC-39")]
pub(super) fn run<'item: 'exec, 'exec>(
    mut request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'item ItemExec<'exec>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let ProbForm::LongRunFraction { bound, weight, .. } = &claim.form() else {
        return not_yet(NOT_YET);
    };
    let (delay_weight, weight) = long_run_weighting(weight);
    if !matches!(
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()),
        Some(
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                | filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        )
    ) {
        return not_yet(NOT_YET);
    }
    let every = matches!(claim.scheduler(), ProbScheduler::Every);
    if every && weight.is_some() && !claim.fairness().is_empty() {
        // FR-199 covers weighted MECs; weighted fair MECs have a separate
        // objective and are outside this route.
        return not_yet(NOT_YET);
    }
    let simulation = request.subject.simulation.clone();
    let Some(probabilistic) = simulation.input.source_probabilistic else {
        return not_yet(NOT_YET);
    };
    let limits = request.limits;
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let system = match admit_in_scope(simulation.clone(), exec, cancel) {
        Ok(system) => system,
        Err(error) => return build_refusal(error, subject, exec),
    };
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim), exec),
    };
    let binding = match claim_binding(&system, claim, exec) {
        Ok(binding) => binding,
        Err(error) => {
            return document_failure_at_claim(
                super::reward_admission::claim_subject_error(error),
                subject,
                claim,
                exec,
            )
        }
    };
    let io = ProbabilityDocumentIoLimits {
        bytes: limits.document.bytes,
        storage_bytes: limits.document.storage_bytes,
    };
    let document_limits = ProbabilityDocumentLimits {
        bytes: io.bytes,
        storage_bytes: io.storage_bytes,
        states: limits.model.limits.max_states,
        edges: limits.model.limits.max_transitions,
        scalar_bits: limits.max_rational_bits,
        state_edge_visits: limits.max_state_edge_visits,
    };
    let claims = probabilistic.claims();
    // The delay-weighted workload and the every-scheduler weighted form over a
    // timed subject are not decided by this long-run solver. They still share
    // its first undefined read contract, so inspect the ordinary product
    // before refusing those forms. The key-budgeted builder cannot construct
    // a timed product; use the scoped retaining builder for this undefined-only
    // pass. An untimed every-scheduler weighted claim is decided below (FR-199).
    let timed_subject = fsl_eval::simulation::model::TimedSystem::for_subject(
        &system,
        claim.subject(),
        &exec.ctx(),
    )
    .is_ok();
    if delay_weight || (every && weight.is_some() && timed_subject) {
        return match build_retaining_monitor_in_scope(
            accounting::product(accounting, request),
            exec,
            cancel,
            candidate::NativeProbabilityOperations,
        ) {
            Ok((ProbBuild::Undefined(path), monitor)) => undefined::run(
                simulation.clone(),
                claim,
                path,
                monitor,
                &limits,
                cancel,
                subject,
                tamper_witness,
                exec,
                accounting,
            ),
            Ok((ProbBuild::Partial { .. }, _)) => max_states_limit(&limits, subject, exec),
            // A timed walk that reaches no undefined read is refused as the
            // long-run form's shape: the form is not yet decided here.
            Ok((ProbBuild::Built(_), _))
            | Ok((ProbBuild::ActivationFrontier { .. }, _))
            | Err(ProductRefusal::TimedFormShape { .. }) => not_yet(NOT_YET),
            Err(error) => build_refusal(error, subject, exec),
        };
    }
    let mut candidate =
        CandidateBudget::new(accounting::candidate(accounting, document_limits), exec);
    let product = {
        let identity = candidate.identity;
        let proof_bounds = std::mem::take(&mut request.subject.proof_bounds);
        match build_retaining_monitor_with_budget_in_scope(
            accounting::product(accounting, request),
            identity,
            exec,
            cancel,
            candidate::NativeProbabilityOperations,
        ) {
            Ok((ProbBuild::Built(product), _)) => product,
            Ok((ProbBuild::Partial { .. }, _)) => return max_states_limit(&limits, subject, exec),
            Ok((ProbBuild::ActivationFrontier { .. }, _)) => return not_yet(NOT_YET),
            Ok((ProbBuild::Undefined(path), monitor)) => {
                return undefined::run(
                    simulation.clone(),
                    claim,
                    path,
                    monitor,
                    &limits,
                    cancel,
                    subject,
                    tamper_witness,
                    exec,
                    accounting,
                );
            }
            Err(BudgetedProductError::Product(error)) => {
                return build_refusal(error, subject, exec)
            }
            Err(BudgetedProductError::Key(error)) => {
                return document_failure(
                    candidate::key_refusal(&exec.ctx(), *error),
                    subject,
                    exec,
                );
            }
            Err(BudgetedProductError::Undefined(_)) => {
                let undefined_request = ProductRequest {
                    subject: fsl_eval::model_subject::ModelSubject {
                        simulation: simulation.clone(),
                        proof_bounds,
                    },
                    claim,
                    limits,
                };
                match build_retaining_monitor_in_scope(
                    accounting::product(accounting, undefined_request),
                    exec,
                    cancel,
                    candidate::NativeProbabilityOperations,
                ) {
                    Ok((ProbBuild::Undefined(path), monitor)) => {
                        return undefined::run(
                            simulation.clone(),
                            claim,
                            path,
                            monitor,
                            &limits,
                            cancel,
                            subject,
                            tamper_witness,
                            exec,
                            accounting,
                        );
                    }
                    Ok((ProbBuild::Partial { .. }, _)) => {
                        return max_states_limit(&limits, subject, exec);
                    }
                    Ok((ProbBuild::ActivationFrontier { .. }, _)) => return not_yet(NOT_YET),
                    Ok((ProbBuild::Built(_), _)) => return broken(),
                    Err(error) => return build_refusal(error, subject, exec),
                }
            }
        }
    };
    for state in &product.states {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        if state.certificate_state.is_some() {
            return not_yet(NOT_YET);
        }
    }
    let kind = if every {
        ProductKind::Mdp
    } else {
        ProductKind::Dtmc
    };
    if product.kind != kind {
        return not_yet(NOT_YET);
    }
    for state in &product.states {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        if state.monitor.is_some() || state.accumulator.is_some() || state.pending.is_some() {
            return not_yet(NOT_YET);
        }
    }
    if let Some(weight) = weight {
        let rewards = product.edges.iter().map(|edge| edge.rewards.as_slice());
        if let Err(error) = admit_weights(rewards, weight, document_limits, &mut candidate) {
            return document_failure(error, subject, exec);
        }
    }
    let mut predicate = Vec::with_capacity(product.labels.len());
    for labels in &product.labels {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        predicate.push(labels.first().copied().unwrap_or(false));
    }
    let checker = match optional_check_subject(&simulation, exec) {
        Ok(checker) => checker,
        Err(report) => return *report,
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    if every {
        let reference = binding.as_ref().map(|b| &b.reference);
        return every_scheduler(
            EveryScheduler {
                system: &system,
                checker: checker.as_ref(),
                claim,
                claims,
                item: &item,
                product: &product,
                predicate: &predicate,
                binding: reference,
                claim_binding: binding.clone(),
                limits: &limits,
                document_limits,
                subject,
                cancel,
            },
            &mut candidate,
            exec,
            tamper_witness,
            accounting,
        );
    }
    let solution = match decide_long_run_workload(
        &product,
        &predicate,
        weight.map(|name| name.as_str()),
        accounting::solver(accounting, &limits),
        exec,
    ) {
        Ok(solution) => solution,
        Err(UnboundedError::MaxRationalBits) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxRationalBits,
                    value: limits.max_rational_bits,
                },
                subject,
                exec,
            );
        }
        Err(UnboundedError::MaxPolicyIterations) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::ExactProbMaxPolicyIterations,
                    value: limits.max_policy_iterations,
                },
                subject,
                exec,
            );
        }
        Err(UnboundedError::MaxWorkingBytes) => {
            return settled(
                ExactProbBuildIssue::Limit {
                    limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                    value: limits.document.storage_bytes,
                },
                subject,
                exec,
            );
        }
        Err(UnboundedError::Stopped(stop)) => return stopped(&stop.0),
        Err(UnboundedError::ZeroWeightComponent) => {
            return EngineReport::Refused(Refusal::Unsupported(ZERO_WEIGHT_COMPONENT));
        }
        // `MissingReward` included: `admit_weights` refused every non-numeric or
        // negative reward above, so a solve that still names one is a disagreement
        // between admission and the solver, the engine's own fault.
        Err(_) => return broken(),
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    if product.initial.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    }
    let (initial, value) = match worst_initial_value(&product, &solution.values, bound, exec) {
        Ok(Some((initial, ExtRational::Finite(value)))) => (initial, value),
        Ok(_) => return broken(),
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => return super::stopped(&record),
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
    };
    let ordering = match bound {
        Bound::AtLeast(threshold) | Bound::AtMost(threshold) => {
            match super::arithmetic::compare(exec, value, threshold) {
                Ok(ordering) => ordering,
                Err(error) => {
                    return document_failure(
                        super::candidate::arithmetic_error(error),
                        subject,
                        exec,
                    )
                }
            }
        }
    };
    let holds = match bound {
        Bound::AtLeast(_) => ordering != std::cmp::Ordering::Less,
        Bound::AtMost(_) => ordering != std::cmp::Ordering::Greater,
    };
    if holds && checker.is_none() {
        return match ordinary::product_value_basis(
            &product,
            &solution.values,
            binding.as_ref(),
            bound,
            None,
            exec,
        ) {
            Ok(basis) => ordinary::proof(basis, &system, exec),
            Err(report) => *report,
        };
    }
    let reference = binding.as_ref().map(|b| &b.reference);
    let mut certificate = match super::candidate::values_for_reference(
        &product,
        binding.as_ref().map(|b| &b.reference),
        &solution.values,
        &mut candidate,
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure(error, subject, exec),
    };
    let components = match components(
        &product,
        reference,
        &solution,
        None,
        None,
        &mut candidate,
        exec,
    ) {
        Ok(components) => components,
        Err(error) => return document_failure(error, subject, exec),
    };
    if !holds {
        // FR-202: the same long-run evidence, checked over the rebuilt
        // workload chain in its counterexample role, settles `refuted` only
        // after replay reproduces the strict comparison.
        let initial_key = match candidate.key(reference, &product.states[initial.index()].model) {
            Ok(key) => key,
            Err(error) => return document_failure(error, subject, exec),
        };
        let subsystem = if weight.is_some() {
            weighted_long_run_document(
                &system,
                claim,
                &item,
                certificate.values,
                components,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )
            .and_then(|document| {
                fsl_replay::subsystem_from_weighted_long_run(&document, document_limits, cancel)
            })
        } else {
            long_run_document(
                &system,
                claim,
                &item,
                certificate.values,
                components,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )
            .and_then(|document| {
                fsl_replay::subsystem_from_long_run(&document, document_limits, cancel)
            })
        };
        let subsystem = match subsystem {
            Ok(subsystem) => subsystem,
            Err(error) => return document_failure(error, subject, exec),
        };
        let initial_state = match super::model_initial_state(&system, &product, initial, exec) {
            Ok(Some(initial)) => initial,
            Ok(None) => return broken(),
            Err(stop) => {
                return EngineReport::Refused(crate::analyze::items::native_construction(stop))
            }
        };
        let mut witness = ProbabilisticCounterexample {
            item: item.clone(),
            binding: reference.cloned(),
            instance: None,
            initial: initial_state,
            initial_key,
            scheduler: Vec::new(),
            paths: Vec::new(),
            subsystem: Some(Box::new(subsystem)),
        };
        if let Some(tamper) = tamper_witness {
            tamper(&mut witness);
        }
        let Some(checker) = checker else {
            return unchecked_probability_output(witness, claim, &system, &[], exec);
        };
        return finish_replay(
            checker.replay_witness(
                &item,
                &witness,
                accounting::replay(accounting, &limits),
                cancel,
            ),
            claim,
            &system,
            ReplayWitness {
                witness: &witness,
                scheduler: &[],
            },
            &limits,
            subject,
            cancel,
            exec,
        );
    }
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    for row in &certificate.values {
        if let Err(error) = candidate.retain_row(row) {
            return document_failure(error, subject, exec);
        }
    }
    let document_values = match certificate
        .values
        .iter()
        .map(|row| {
            Ok(ExactProbabilityValue {
                state: row.state.clone(),
                value: super::arithmetic::owned_copy(exec, &row.value)
                    .map_err(super::candidate::arithmetic_error)?,
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
    {
        Ok(values) => values,
        Err(error) => return document_failure(error, subject, exec),
    };
    let bytes = if weight.is_some() {
        weighted_long_run_document(
            &system,
            claim,
            &item,
            document_values,
            components,
            accounting::document(accounting, document_limits),
            cancel,
            exec,
        )
        .and_then(|document| {
            write_weighted_long_run_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )
        })
    } else {
        long_run_document(
            &system,
            claim,
            &item,
            document_values,
            components,
            accounting::document(accounting, document_limits),
            cancel,
            exec,
        )
        .and_then(|document| {
            write_long_run_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )
        })
    };
    let Some(checker) = checker else {
        return broken();
    };
    let checked = bytes.and_then(|bytes| {
        checker.check_document_as(
            claims,
            &item,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        )
    });
    checked_report_in(
        checked,
        certificate,
        binding,
        None,
        subject,
        &system,
        cancel,
        exec,
    )
}

fn long_run_weighting(
    weight: &Option<filament_checked::model::probabilistic::Weighting>,
) -> (bool, Option<&filament_exact::Identifier>) {
    let delay = matches!(
        weight,
        Some(filament_checked::model::probabilistic::Weighting::Delay)
    );
    let reward = match weight {
        Some(filament_checked::model::probabilistic::Weighting::Reward(name)) => Some(name),
        Some(filament_checked::model::probabilistic::Weighting::Delay) | None => None,
    };
    (delay, reward)
}

/// What an every-scheduler long-run solve reads (FR-411 "Long-run fractions").
struct EveryScheduler<'a> {
    system: &'a ModelSystem<'a>,
    checker: Option<&'a ProbabilityCheckSubject<'a>>,
    claim: fsl_replay::ClaimRef<'a>,
    claims: &'a [filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    item: &'a fsl_package_base::ObligationIdentity,
    product: &'a ProbProduct,
    predicate: &'a [bool],
    binding: Option<&'a ObjectReference>,
    claim_binding: Option<fsl_replay::ClaimBinding>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    subject: SubjectLimits<'a>,
    cancel: &'a Cancel,
}

/// Settle `long_run_fraction` over every scheduler (FR-411-AC-18). The
/// extremum comes from `decide_long_run_mdp`, or under a fairness set from the
/// fair-end-component solver. A violated bound is refuted by a deterministic
/// stationary scheduler, written with the long-run evidence of the chain it
/// induces and settled only after FR-202 replay reproduces it (FR-412-AC-27).
#[implements("FR-199-AC-6")]
#[implements("FR-203-AC-29")]
#[implements("FR-621-AC-37")]
fn every_scheduler(
    request: EveryScheduler<'_>,
    candidate: &mut CandidateBudget<'_, '_>,
    exec: &ItemExec<'_>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    use crate::exact_probabilistic::{
        decide_fair_long_run_mdp, decide_long_run_mdp, deterministic_policy_is_fair, induced_chain,
        policy_action, FairProductError, LongRunResult, ProbStateId, ProductAction,
    };
    let EveryScheduler {
        system,
        checker,
        claim,
        claims,
        item,
        product,
        predicate,
        binding,
        claim_binding,
        limits,
        document_limits,
        subject,
        cancel,
    } = request;
    let ProbForm::LongRunFraction { bound, .. } = &claim.form() else {
        return not_yet(NOT_YET);
    };
    let objective = match bound {
        Bound::AtLeast(_) => UnboundedObjective::Min,
        Bound::AtMost(_) => UnboundedObjective::Max,
    };
    let stopped = |error: UnboundedError| match error {
        UnboundedError::MissingReward => not_yet(NOT_YET),
        other => unbounded_failure(other, limits, subject, exec),
    };
    let weight = match &claim.form() {
        ProbForm::LongRunFraction {
            weight: Some(filament_checked::model::probabilistic::Weighting::Reward(name)),
            ..
        } => Some(name.as_str()),
        _ => None,
    };
    let (values, policy, solution, fair_witness): LongRunSolution = if claim.fairness().is_empty() {
        match decide_long_run_mdp(product, predicate, weight, objective, limits, exec) {
            Ok(solution) => (
                solution.values.clone(),
                solution.policy.clone(),
                Some(solution),
                None,
            ),
            Err(error) => return stopped(error),
        }
    } else {
        match decide_fair_long_run_mdp(product, predicate, None, bound, limits, exec) {
            Ok(solution) => {
                let fair_witness = solution.witness.clone();
                let component_solution = LongRunResult {
                    components: solution.components.clone(),
                    values: solution.values.clone(),
                    policy: Some(solution.deterministic.clone()),
                    component_policy: Some(solution.component_policy.clone()),
                    gain_bias: solution.gain_bias.clone(),
                    zero_weight: Vec::new(),
                };
                (
                    solution.values,
                    Some(solution.deterministic),
                    Some(component_solution),
                    fair_witness,
                )
            }
            Err(FairProductError::Product(error)) => return stopped(error),
            Err(_) => return super::broken(),
        }
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    if product.initial.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    }
    let (initial, value) = match worst_initial_value(product, &values, bound, exec) {
        Ok(Some((initial, ExtRational::Finite(value)))) => (initial, value),
        Ok(_) => return broken(),
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
            return stopped(UnboundedError::Stopped(record.into()))
        }
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
    };
    let threshold = match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    };
    let comparison = match super::arithmetic::compare(exec, &value, threshold) {
        Ok(comparison) => comparison,
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
            return stopped(UnboundedError::Stopped(record.into()))
        }
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
    };
    let holds = match bound {
        Bound::AtLeast(_) => comparison != std::cmp::Ordering::Less,
        Bound::AtMost(_) => comparison != std::cmp::Ordering::Greater,
    };
    if holds {
        let Some(checker) = checker else {
            let extremum = match bound {
                Bound::AtLeast(_) => Extremum::Min,
                Bound::AtMost(_) => Extremum::Max,
            };
            return match ordinary::product_value_basis(
                product,
                &values,
                claim_binding.as_ref(),
                bound,
                Some(extremum),
                exec,
            ) {
                Ok(basis) => ordinary::proof(basis, system, exec),
                Err(report) => *report,
            };
        };
        // FR-412-AC-26 and FR-1041: each fair end component carries its own
        // independently checked gain-bias pair and staying policy.
        let Some(solution) = solution else {
            return not_yet(NOT_YET);
        };
        let Some(policy) = solution.component_policy.clone() else {
            return broken();
        };
        let certificate = match super::candidate::values_for_reference(
            product,
            binding,
            &solution.values,
            candidate,
            exec,
        ) {
            Ok(certificate) => certificate,
            Err(error) => return document_failure(error, subject, exec),
        };
        let components = match components(
            product,
            binding,
            &solution,
            Some((system, ComponentPolicy::Deterministic(&policy))),
            weight,
            candidate,
            exec,
        ) {
            Ok(components) => components,
            Err(error) => return document_failure(error, subject, exec),
        };
        let document_values = match certificate
            .values
            .iter()
            .map(|row| {
                Ok(ExactProbabilityValue {
                    state: row.state.clone(),
                    value: super::arithmetic::owned_copy(exec, &row.value)
                        .map_err(super::candidate::arithmetic_error)?,
                })
            })
            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
        {
            Ok(values) => values,
            Err(error) => return document_failure(error, subject, exec),
        };
        let bytes = if weight.is_some() {
            weighted_long_run_document(
                system,
                claim,
                item,
                document_values,
                components,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )
            .and_then(|document| {
                write_weighted_long_run_probability_certificate(
                    &document,
                    accounting::document(accounting, document_limits),
                    cancel,
                )
            })
        } else {
            long_run_document(
                system,
                claim,
                item,
                document_values,
                components,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )
            .and_then(|document| {
                write_long_run_probability_certificate(
                    &document,
                    accounting::document(accounting, document_limits),
                    cancel,
                )
            })
        };
        let checked = bytes.and_then(|bytes| {
            checker.check_document_as(
                claims,
                item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            )
        });
        return checked_report_in(
            checked,
            certificate,
            claim_binding,
            None,
            subject,
            system,
            cancel,
            exec,
        );
    }
    let Some(policy) = policy else {
        return broken();
    };
    if !claim.fairness().is_empty() {
        if let Some(fair_witness) = fair_witness.as_ref() {
            return fair_randomized_refutation(
                system,
                checker,
                claim,
                item,
                product,
                predicate,
                binding,
                fair_witness,
                document_limits,
                limits,
                cancel,
                subject,
                candidate,
                exec,
                tamper_witness,
                accounting,
            );
        }
        // A deterministic witness counts only when its induced chain is fair;
        // the fair extremum need not be attained by one (FR-411).
        match deterministic_policy_is_fair(product, &policy, initial, exec) {
            Ok(true) => {}
            Ok(false) => return not_yet(NOT_YET),
            Err(_) => return super::broken(),
        }
    }
    let chain = match induced_chain(product, &policy, exec) {
        Ok(chain) => chain,
        Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
            return super::stopped(&stop.0)
        }
        Err(_) => return broken(),
    };
    let solved = match crate::exact_probabilistic::decide_long_run_workload(
        &chain, predicate, weight, limits, exec,
    ) {
        Ok(solved) => solved,
        Err(error) => return stopped(error),
    };
    let Some(ExtRational::Finite(induced)) = solved.values.get(initial.index()) else {
        return broken();
    };
    let threshold = match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    };
    let comparison = match super::arithmetic::compare(exec, induced, threshold) {
        Ok(comparison) => comparison,
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => return super::stopped(&record),
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
    };
    let refutes = match bound {
        Bound::AtLeast(_) => comparison == std::cmp::Ordering::Less,
        Bound::AtMost(_) => comparison == std::cmp::Ordering::Greater,
    };
    if !refutes {
        return not_yet(NOT_YET);
    }
    // Only what the scheduler reaches belongs to the evidence.
    let mut reached = vec![false; product.states.len()];
    let mut pending = vec![initial];
    reached[initial.index()] = true;
    while let Some(state) = pending.pop() {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        for edge in chain.outgoing(state) {
            if let Err(error) = candidate.poll() {
                return document_failure(error, subject, exec);
            }
            if !edge.probability.is_zero() && !reached[edge.to.index()] {
                reached[edge.to.index()] = true;
                pending.push(edge.to);
            }
        }
    }
    let mut rows = Vec::new();
    let mut reached_count = 0usize;
    for is_reached in &reached {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        reached_count += usize::from(*is_reached);
    }
    if let Err(error) = candidate.reserve(
        reached_count.saturating_mul(std::mem::size_of::<ExactProbabilityValue>()),
    ) {
        return document_failure(error, subject, exec);
    }
    for (state, model) in product.states.iter().enumerate() {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        if !reached[state] {
            continue;
        }
        let Some(ExtRational::Finite(value)) = solved.values.get(state) else {
            return broken();
        };
        if let Err(error) = candidate.reserve(rational_bytes(value)) {
            return document_failure(error, subject, exec);
        }
        match candidate.key(binding, &model.model) {
            Ok(state) => match super::arithmetic::owned_copy(exec, value)
                .map_err(super::candidate::arithmetic_error)
            {
                Ok(value) => rows.push(ExactProbabilityValue { state, value }),
                Err(error) => return document_failure(error, subject, exec),
            },
            Err(error) => return document_failure(error, subject, exec),
        }
    }
    if let Err(error) = sort(&mut rows, |row| &row.state, exec) {
        return document_failure(error, subject, exec);
    }
    let mut evidence = solved.clone();
    let keep = |first: Option<&ProbStateId>| first.is_some_and(|state| reached[state.index()]);
    let (mut kept_components, mut kept_gain_bias) = (Vec::new(), Vec::new());
    for (component, gain_bias) in evidence
        .components
        .drain(..)
        .zip(evidence.gain_bias.drain(..))
    {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        if keep(component.states.first()) {
            kept_components.push(component);
            kept_gain_bias.push(gain_bias);
        }
    }
    evidence.components = kept_components;
    evidence.gain_bias = kept_gain_bias;
    let components = match components(
        product,
        binding,
        &evidence,
        Some((system, ComponentPolicy::Deterministic(&policy))),
        None,
        candidate,
        exec,
    ) {
        Ok(components) => components,
        Err(error) => return document_failure(error, subject, exec),
    };
    let mut scheduler = Vec::new();
    let mut spelled = Vec::new();
    for state in product.ids() {
        if let Err(error) = candidate.poll() {
            return document_failure(error, subject, exec);
        }
        if !reached[state.index()] {
            continue;
        }
        let action = match policy_action(product, state, &policy, exec) {
            Ok(Some(action)) => action,
            Ok(None) => continue,
            Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
                return stopped(UnboundedError::Stopped(stop))
            }
            Err(_) => return broken(),
        };
        let ProductAction::Identity(identity) = &action else {
            if matches!(action, ProductAction::TerminalStutter) {
                continue;
            }
            return not_yet(NOT_YET);
        };
        let key = match candidate.key(binding, &product.states[state.index()].model) {
            Ok(key) => key,
            Err(error) => return document_failure(error, subject, exec),
        };
        let schedule = match fsl_replay::Schedule::of(system, identity) {
            Ok(schedule) => schedule,
            Err(fsl_replay::ProductActionError::Stopped(stop)) => {
                return document_failure(
                    ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop))),
                    subject,
                    exec,
                )
            }
            Err(_) => return not_yet(NOT_YET),
        };
        let owned_identity = match system.clone_scheduled_identity_within(
            identity,
            system.identity_limits(),
            exec.bounds(),
            exec.storage(),
        ) {
            Ok(identity) => identity,
            Err(error) => {
                return document_failure(candidate::key_refusal(&exec.ctx(), error), subject, exec)
            }
        };
        spelled.push((
            fsl_eval::simulation::StateKey::from_canonical_bytes(key.as_bytes().to_vec()),
            owned_identity,
        ));
        scheduler.push((
            key,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                fsl_replay::ProductAction::Identity(schedule),
            ),
        ));
    }
    if let Err(error) = candidate::sort(&mut scheduler, |row| &row.0, exec) {
        return document_failure(error, subject, exec);
    }
    let subsystem = if weight.is_some() {
        weighted_long_run_document(
            system,
            claim,
            item,
            rows,
            components,
            accounting::document(accounting, document_limits),
            cancel,
            exec,
        )
        .and_then(|document| {
            fsl_replay::subsystem_from_weighted_long_run(&document, document_limits, cancel)
        })
    } else {
        long_run_document(
            system,
            claim,
            item,
            rows,
            components,
            accounting::document(accounting, document_limits),
            cancel,
            exec,
        )
        .and_then(|document| {
            fsl_replay::subsystem_from_long_run(&document, document_limits, cancel)
        })
    };
    let subsystem = match subsystem {
        Ok(subsystem) => subsystem,
        Err(error) => return document_failure(error, subject, exec),
    };
    let initial_key = match candidate.key(binding, &product.states[initial.index()].model) {
        Ok(key) => key,
        Err(error) => return document_failure(error, subject, exec),
    };
    let initial_state = match super::model_initial_state(system, product, initial, exec) {
        Ok(Some(initial)) => initial,
        Ok(None) => return broken(),
        Err(stop) => {
            return EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
    };
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: None,
        initial: initial_state,
        initial_key,
        scheduler,
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = tamper_witness {
        tamper(&mut witness);
    }
    let Some(checker) = checker else {
        return unchecked_probability_output(witness, claim, system, &spelled, exec);
    };
    let replayed = checker.replay_witness(
        item,
        &witness,
        accounting::replay(accounting, limits),
        cancel,
    );
    finish_replay(
        replayed,
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &spelled,
        },
        limits,
        subject,
        cancel,
        exec,
    )
}

#[implements("FR-199-AC-6", "FR-203-AC-29", "FR-621-AC-37")]
fn worst_initial_value<'a>(
    product: &crate::exact_probabilistic::ProbProduct,
    values: &'a [crate::exact_probabilistic::ExtRational],
    bound: &filament_checked::model::probabilistic::Bound,
    exec: &ItemExec<'_>,
) -> Result<
    Option<(
        crate::exact_probabilistic::ProbStateId,
        &'a crate::exact_probabilistic::ExtRational,
    )>,
    crate::exact_probabilistic::Fail,
> {
    let mut initial_values = Vec::with_capacity(product.initial.len());
    for (_, _, initial) in &product.initial {
        exec
            .poll()
            .map_err(crate::exact_probabilistic::Fail::Stopped)?;
        if let Some(value) = values.get(initial.index()) {
            initial_values.push((initial, value));
        }
    }
    if initial_values.len() != product.initial.len() {
        return Ok(None);
    }
    let mut worst = initial_values.first().copied();
    for candidate in initial_values.iter().skip(1).copied() {
        exec
            .poll()
            .map_err(crate::exact_probabilistic::Fail::Stopped)?;
        let Some((_, previous)) = worst else {
            worst = Some(candidate);
            continue;
        };
        let ordering = match (previous, candidate.1) {
            (
                crate::exact_probabilistic::ExtRational::Finite(left),
                crate::exact_probabilistic::ExtRational::Finite(right),
            ) => super::arithmetic::compare(exec, left, right)?,
            (
                crate::exact_probabilistic::ExtRational::Finite(_),
                crate::exact_probabilistic::ExtRational::PlusInfinity,
            ) => std::cmp::Ordering::Less,
            (
                crate::exact_probabilistic::ExtRational::PlusInfinity,
                crate::exact_probabilistic::ExtRational::Finite(_),
            ) => std::cmp::Ordering::Greater,
            (
                crate::exact_probabilistic::ExtRational::PlusInfinity,
                crate::exact_probabilistic::ExtRational::PlusInfinity,
            ) => std::cmp::Ordering::Equal,
        };
        let replace = match bound {
            filament_checked::model::probabilistic::Bound::AtLeast(_) => {
                ordering == std::cmp::Ordering::Greater
            }
            filament_checked::model::probabilistic::Bound::AtMost(_) => {
                ordering == std::cmp::Ordering::Less
            }
        };
        if replace {
            worst = Some(candidate);
        }
    }
    Ok(worst.map(|(initial, value)| (*initial, value)))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-621-AC-37")]
fn fair_randomized_refutation(
    system: &ModelSystem<'_>,
    checker: Option<&ProbabilityCheckSubject<'_>>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &fsl_package_base::ObligationIdentity,
    product: &ProbProduct,
    predicate: &[bool],
    binding: Option<&ObjectReference>,
    fair_witness: &crate::exact_probabilistic::FairRandomizedWitness,
    document_limits: ProbabilityDocumentLimits,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    budget: &mut CandidateBudget<'_, '_>,
    exec: &ItemExec<'_>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    use crate::exact_probabilistic::{
        decide_long_run_workload, induced_fair_randomized_chain, policy_action, ActionChoice,
        ProductAction as AnalyzerAction,
    };
    let chain = match induced_fair_randomized_chain(product, &fair_witness.policy, exec) {
        Ok(chain) => chain,
        Err(_) => return broken(),
    };
    let solution = match decide_long_run_workload(&chain, predicate, None, limits, exec) {
        Ok(solution) => solution,
        Err(error) => return unbounded_failure(error, limits, subject, exec),
    };
    let certificate = match super::candidate::values_for_reference(
        &chain,
        binding,
        &solution.values,
        budget,
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure(error, subject, exec),
    };
    let components = match components(
        product,
        binding,
        &solution,
        Some((system, ComponentPolicy::Randomized(&fair_witness.policy))),
        None,
        budget,
        exec,
    ) {
        Ok(components) => components,
        Err(error) => return document_failure(error, subject, exec),
    };
    let bytes = long_run_document(
        system,
        claim,
        item,
        certificate.values,
        components,
        accounting::document(accounting, document_limits),
        cancel,
        exec,
    )
    .and_then(|document| {
        write_long_run_probability_certificate(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )
    });
    let bytes = match bytes {
        Ok(bytes) => bytes,
        Err(error) => return document_failure(error, subject, exec),
    };
    let subsystem = match read_long_run_probability_certificate(&bytes, document_limits, cancel)
        .and_then(|document| {
            fsl_replay::subsystem_from_long_run(&document, document_limits, cancel)
        }) {
        Ok(subsystem) => subsystem,
        Err(error) => return document_failure(error, subject, exec),
    };
    let mut reached = vec![false; chain.states.len()];
    let mut pending = Vec::new();
    let Some((_, _, initial)) = single_initial(&chain.initial) else {
        return not_yet(NOT_YET);
    };
    reached[initial.index()] = true;
    pending.push(*initial);
    while let Some(state) = pending.pop() {
        if let Err(error) = budget.poll() {
            return document_failure(error, subject, exec);
        }
        for edge in chain.outgoing(state) {
            if let Err(error) = budget.poll() {
                return document_failure(error, subject, exec);
            }
            if !edge.probability.is_zero() && !reached[edge.to.index()] {
                reached[edge.to.index()] = true;
                pending.push(edge.to);
            }
        }
    }
    let key = |state: crate::exact_probabilistic::ProbStateId,
               budget: &mut CandidateBudget<'_, '_>| {
        budget.key(binding, &product.states[state.index()].model)
    };
    let mut scheduler = Vec::new();
    let mut spelled = Vec::new();
    for state in product.ids() {
        if let Err(error) = budget.poll() {
            return document_failure(error, subject, exec);
        }
        if !reached[state.index()] {
            continue;
        }
        let Some(choice) = fair_witness
            .policy
            .get(state.index())
            .and_then(Option::as_ref)
        else {
            continue;
        };
        let alternatives = match choice {
            crate::exact_probabilistic::SchedulerChoice::Deterministic(ActionChoice(index)) => {
                let mut selected = vec![None; product.states.len()];
                selected[state.index()] = Some(*index);
                let action = match policy_action(product, state, &selected, exec) {
                    Ok(Some(action)) => action,
                    Ok(None) => return broken(),
                    Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
                        return stopped(&stop.0)
                    }
                    Err(_) => return broken(),
                };
                let AnalyzerAction::Identity(identity) = action else {
                    return broken();
                };
                vec![(
                    AnalyzerAction::Identity(identity),
                    match super::arithmetic::from_integer(
                        exec,
                        &filament_exact::Integer::from(1_i64),
                    ) {
                        Ok(value) => value,
                        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                            return stopped(&record)
                        }
                        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                    },
                )]
            }
            crate::exact_probabilistic::SchedulerChoice::Randomized(distribution) => {
                let mut alternatives = Vec::with_capacity(distribution.len());
                for (ActionChoice(index), probability) in distribution {
                    if let Err(error) = budget.poll() {
                        return document_failure(error, subject, exec);
                    }
                    let mut selected = vec![None; product.states.len()];
                    selected[state.index()] = Some(*index);
                    let resolved = match policy_action(product, state, &selected, exec) {
                        Ok(Some(action)) => action,
                        Ok(None) => return broken(),
                        Err(crate::exact_probabilistic::WitnessError::Stopped(stop)) => {
                            return stopped(&stop.0)
                        }
                        Err(_) => return broken(),
                    };
                    let AnalyzerAction::Identity(identity) = resolved else {
                        return broken();
                    };
                    let probability = match super::arithmetic::copy(exec, probability) {
                        Ok(probability) => probability,
                        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                            return stopped(&record)
                        }
                        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                    };
                    alternatives.push((AnalyzerAction::Identity(identity), probability));
                }
                alternatives
            }
        };
        let mut distribution = Vec::with_capacity(alternatives.len());
        let state_key = match key(state, budget) {
            Ok(key) => key,
            Err(error) => return document_failure(error, subject, exec),
        };
        let spelled_key =
            fsl_eval::simulation::StateKey::from_canonical_bytes(state_key.as_bytes().to_vec());
        for (action, probability) in alternatives {
            if let Err(error) = budget.poll() {
                return document_failure(error, subject, exec);
            }
            let AnalyzerAction::Identity(identity) = action else {
                return not_yet(NOT_YET);
            };
            let schedule = match fsl_replay::Schedule::of(system, &identity) {
                Ok(schedule) => schedule,
                Err(fsl_replay::ProductActionError::Stopped(stop)) => {
                    return document_failure(
                        ProbabilityDocumentError::Build(Box::new(
                            ExactProbBuildIssue::Expansion(stop),
                        )),
                        subject,
                        exec,
                    )
                }
                Err(_) => return super::broken(),
            };
            let identity = match system.clone_scheduled_identity_within(
                &identity,
                system.identity_limits(),
                exec.bounds(),
                exec.storage(),
            ) {
                Ok(identity) => identity,
                Err(error) => {
                    return document_failure(
                        candidate::key_refusal(&exec.ctx(), error),
                        subject,
                        exec,
                    )
                }
            };
            spelled.push((spelled_key.clone(), identity));
            let probability = match super::arithmetic::owned_copy(exec, &probability) {
                Ok(probability) => probability,
                Err(crate::exact_probabilistic::Fail::Stopped(record)) => return stopped(&record),
                Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
            };
            distribution.push((fsl_replay::ProductAction::Identity(schedule), probability));
        }
        let choice = if distribution.len() == 1 {
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(distribution.remove(0).0)
        } else {
            fsl_replay::ProbabilisticSchedulerChoice::Randomized(distribution)
        };
        scheduler.push((state_key, choice));
    }
    if let Err(error) = candidate::sort(&mut scheduler, |row| &row.0, exec) {
        return document_failure(error, subject, exec);
    }
    let initial_model = match system.try_initial(&mut exec.ctx_mut()) {
        Ok(initials) => initials,
        Err(stop) => {
            return EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
    };
    let Some(first) = single_initial(initial_model.as_slice()) else {
        return not_yet(NOT_YET);
    };
    let initial_key = match key(*initial, budget) {
        Ok(key) => key,
        Err(error) => return document_failure(error, subject, exec),
    };
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: None,
        initial: first.clone(),
        initial_key,
        scheduler,
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = tamper_witness {
        tamper(&mut witness);
    }
    let Some(checker) = checker else {
        return unchecked_probability_output(witness, claim, system, &spelled, exec);
    };
    finish_replay(
        checker.replay_witness(
            item,
            &witness,
            accounting::replay(accounting, limits),
            cancel,
        ),
        claim,
        system,
        ReplayWitness {
            witness: &witness,
            scheduler: &spelled,
        },
        limits,
        subject,
        cancel,
        exec,
    )
}

/// Admit the weight `name` on each product edge's rewards: one unit for each
/// edge, then the reward's own charges.
#[implements("FR-203-AC-38")]
fn admit_weights<'e>(
    edges: impl Iterator<Item = &'e [(filament_exact::Identifier, filament_exact::Value)]>,
    name: &filament_exact::Identifier,
    limits: ProbabilityDocumentLimits,
    budget: &mut CandidateBudget<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    use filament_exact::Value;
    for rewards in edges {
        budget.poll()?;
        for (reward, value) in rewards {
            budget.poll()?;
            let admission = budget.admission();
            if reward != name {
                continue;
            }
            let (bits, negative) = match value {
                Value::Integer(integer) => {
                    admission.integer(integer).map_err(|_| admission.denied())?;
                    (integer.magnitude_bits(), integer.is_negative())
                }
                Value::Quantity(quantity) => (
                    quantity
                        .magnitude()
                        .numerator()
                        .magnitude_bits()
                        .max(quantity.magnitude().denominator().magnitude_bits()),
                    quantity.magnitude().numerator().is_negative(),
                ),
                _ => return Err(ProbabilityDocumentError::Unsupported),
            };
            if negative {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            if bits > limits.scalar_bits {
                return Err(ProbabilityDocumentError::Limit {
                    limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
                    bound: limits.scalar_bits,
                    actual: bits,
                });
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum ComponentPolicy<'a> {
    Deterministic(&'a [Option<usize>]),
    Randomized(&'a [Option<crate::exact_probabilistic::SchedulerChoice>]),
}

#[implements("FR-199-AC-6", "FR-201-AC-33")]
fn bias_rows(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    evidence: &crate::exact_probabilistic::GainBias,
    budget: &mut CandidateBudget<'_, '_>,
    exec: &ItemExec<'_>,
) -> Result<Vec<ExactProbabilityValue>, ProbabilityDocumentError> {
    budget.reserve(
        evidence
            .bias
            .len()
            .saturating_mul(std::mem::size_of::<ExactProbabilityValue>()),
    )?;
    let mut rows = Vec::with_capacity(evidence.bias.len());
    for (state, value) in &evidence.bias {
        budget.poll()?;
        let state = product
            .states
            .get(state.index())
            .ok_or(ProbabilityDocumentError::Malformed)?;
        budget.reserve(rational_bytes(value))?;
        rows.push(ExactProbabilityValue {
            state: budget.key(binding, &state.model)?,
            value: super::arithmetic::owned_copy(exec, value)
                .map_err(super::candidate::arithmetic_error)?,
        });
    }
    sort(&mut rows, |row| &row.state, exec)?;
    let offset_row = rows.first().ok_or(ProbabilityDocumentError::Malformed)?;
    let offset = super::arithmetic::owned_copy(exec, &offset_row.value)
        .map_err(super::candidate::arithmetic_error)?;
    for row in &mut rows {
        let difference = super::arithmetic::sub(exec, &row.value, &offset)
            .map_err(super::candidate::arithmetic_error)?;
        row.value = super::arithmetic::owned_copy(exec, &difference)
            .map_err(super::candidate::arithmetic_error)?;
    }
    Ok(rows)
}

#[implements("FR-199-AC-6", "FR-201-AC-92")]
fn components(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    solution: &LongRunResult,
    // Under every scheduler: the system and the policy each component's rows
    // name the actions of.
    policy: Option<(&ModelSystem<'_>, ComponentPolicy<'_>)>,
    centered_weight: Option<&str>,
    budget: &mut CandidateBudget<'_, '_>,
    exec: &ItemExec<'_>,
) -> Result<Vec<LongRunProbabilityComponent>, ProbabilityDocumentError> {
    use crate::exact_probabilistic::{policy_action, ProductAction};
    if solution.components.len() != solution.gain_bias.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    budget.reserve(
        solution
            .components
            .len()
            .saturating_mul(std::mem::size_of::<LongRunProbabilityComponent>()),
    )?;
    let mut components = Vec::with_capacity(solution.components.len());
    for (component, evidence) in solution.components.iter().zip(&solution.gain_bias) {
        budget.poll()?;
        if component.states.len() != evidence.bias.len() {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let bias = bias_rows(product, binding, evidence, budget, exec)?;
        let source_policy = policy;
        let policy = match source_policy {
            None => None,
            Some((system, ComponentPolicy::Deterministic(selected))) => {
                let mut rows = Vec::with_capacity(component.states.len());
                for state in &component.states {
                    budget.poll()?;
                    let choice =
                        match policy_action(product, *state, selected, exec).map_err(|error| {
                            match error {
                                crate::exact_probabilistic::WitnessError::Stopped(stop) => {
                                    ProbabilityDocumentError::Stopped(stop.0)
                                }
                                _ => ProbabilityDocumentError::Malformed,
                            }
                        })? {
                            Some(ProductAction::Identity(identity)) => {
                                fsl_replay::ProductAction::Identity(
                                    fsl_replay::Schedule::of(system, &identity)
                                        .map_err(super::schedule_failure)?,
                                )
                            }
                            Some(ProductAction::TerminalStutter) | None => {
                                fsl_replay::ProductAction::TerminalStutter
                            }
                            Some(_) => return Err(ProbabilityDocumentError::Unsupported),
                        };
                    let model = product
                        .states
                        .get(state.index())
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    rows.push(fsl_replay::LongRunPolicyRow {
                        state: budget.key(binding, &model.model)?,
                        choice: fsl_replay::LongRunPolicyChoice::Deterministic(choice),
                    });
                }
                sort(&mut rows, |row| &row.state, exec)?;
                Some(rows)
            }
            Some((system, ComponentPolicy::Randomized(selected))) => {
                let mut rows = Vec::with_capacity(component.states.len());
                for state in &component.states {
                    budget.poll()?;
                    let choices = match selected.get(state.index()).and_then(Option::as_ref) {
                        Some(crate::exact_probabilistic::SchedulerChoice::Deterministic(
                            crate::exact_probabilistic::ActionChoice(index),
                        )) => {
                            let mut selected = vec![None; product.states.len()];
                            selected[state.index()] = Some(*index);
                            let action = crate::exact_probabilistic::policy_action(
                                product, *state, &selected, exec,
                            )
                            .map_err(|error| match error {
                                crate::exact_probabilistic::WitnessError::Stopped(stop) => {
                                    ProbabilityDocumentError::Stopped(stop.0)
                                }
                                _ => ProbabilityDocumentError::Malformed,
                            })?
                            .ok_or(ProbabilityDocumentError::Malformed)?;
                            let action = match action {
                                ProductAction::Identity(identity) => {
                                    fsl_replay::ProductAction::Identity(
                                        fsl_replay::Schedule::of(system, &identity)
                                            .map_err(super::schedule_failure)?,
                                    )
                                }
                                ProductAction::TerminalStutter => {
                                    fsl_replay::ProductAction::TerminalStutter
                                }
                                _ => return Err(ProbabilityDocumentError::Unsupported),
                            };
                            fsl_replay::LongRunPolicyChoice::Deterministic(action)
                        }
                        Some(crate::exact_probabilistic::SchedulerChoice::Randomized(
                            distribution,
                        )) => {
                            let mut rows = Vec::with_capacity(distribution.len());
                            for (crate::exact_probabilistic::ActionChoice(index), probability) in
                                distribution
                            {
                                let mut selected = vec![None; product.states.len()];
                                selected[state.index()] = Some(*index);
                                let action = crate::exact_probabilistic::policy_action(
                                    product, *state, &selected, exec,
                                )
                                .map_err(|error| match error {
                                    crate::exact_probabilistic::WitnessError::Stopped(stop) => {
                                        ProbabilityDocumentError::Stopped(stop.0)
                                    }
                                    _ => ProbabilityDocumentError::Malformed,
                                })?
                                .ok_or(ProbabilityDocumentError::Malformed)?;
                                let action = match action {
                                    ProductAction::Identity(identity) => {
                                        fsl_replay::ProductAction::Identity(
                                            fsl_replay::Schedule::of(system, &identity)
                                                .map_err(|error| match error {
                                                    fsl_replay::ProductActionError::Stopped(
                                                        stop,
                                                    ) => ProbabilityDocumentError::Build(
                                                        Box::new(ExactProbBuildIssue::Expansion(
                                                            stop,
                                                        )),
                                                    ),
                                                    _ => ProbabilityDocumentError::Unsupported,
                                                },
                                            )?,
                                        )
                                    }
                                    ProductAction::TerminalStutter => {
                                        fsl_replay::ProductAction::TerminalStutter
                                    }
                                    _ => return Err(ProbabilityDocumentError::Unsupported),
                                };
                                rows.push((
                                    action,
                                    super::arithmetic::owned_copy(exec, probability)
                                        .map_err(super::candidate::arithmetic_error)?,
                                ));
                            }
                            fsl_replay::LongRunPolicyChoice::Randomized(rows)
                        }
                        None => fsl_replay::LongRunPolicyChoice::Deterministic(
                            fsl_replay::ProductAction::TerminalStutter,
                        ),
                    };
                    let model = product
                        .states
                        .get(state.index())
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    rows.push(fsl_replay::LongRunPolicyRow {
                        state: budget.key(binding, &model.model)?,
                        choice: choices,
                    });
                }
                sort(&mut rows, |row| &row.state, exec)?;
                Some(rows)
            }
        };
        let mut zero_weight = None;
        for pair in &solution.zero_weight {
            budget.poll()?;
            let pair: &ZeroWeightResult = pair;
            if pair.component == component.states {
                zero_weight = Some(zero_weight_pair(
                    product,
                    binding,
                    pair,
                    source_policy
                        .map(|(system, _)| system)
                        .ok_or(ProbabilityDocumentError::Malformed)?,
                    budget,
                    exec,
                )?);
                break;
            }
        }
        components.push(LongRunProbabilityComponent {
            value: super::arithmetic::owned_copy(exec, &evidence.gain)
                .map_err(super::candidate::arithmetic_error)?,
            gain: if centered_weight.is_some() {
                let zero =
                    super::arithmetic::from_integer(exec, &filament_exact::Integer::from(0_u64))
                        .map_err(super::candidate::arithmetic_error)?;
                super::arithmetic::owned_copy(exec, &zero)
                    .map_err(super::candidate::arithmetic_error)?
            } else {
                super::arithmetic::owned_copy(exec, &evidence.gain)
                    .map_err(super::candidate::arithmetic_error)?
            },
            bias,
            policy,
            zero_weight,
        });
    }
    sort(
        &mut components,
        |component| &component.bias[0].state,
        exec,
    )?;
    Ok(components)
}

#[implements("FR-199-AC-6", "FR-201-AC-92")]
fn zero_weight_pair(
    product: &ProbProduct,
    binding: Option<&ObjectReference>,
    pair: &ZeroWeightResult,
    system: &ModelSystem<'_>,
    budget: &mut CandidateBudget<'_, '_>,
    exec: &ItemExec<'_>,
) -> Result<fsl_replay::LongRunClassPair, ProbabilityDocumentError> {
    budget.reserve(
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Option<usize>>()),
    )?;
    budget.reserve(
        pair.policy
            .len()
            .saturating_mul(std::mem::size_of::<fsl_replay::LongRunPolicyRow>()),
    )?;
    let mut selected = vec![None; product.states.len()];
    for (state, choice) in &pair.policy {
        budget.poll()?;
        selected[state.index()] = Some(*choice);
    }
    let mut policy = Vec::new();
    for (state, _) in &pair.policy {
        budget.poll()?;
        let action =
            match crate::exact_probabilistic::policy_action(product, *state, &selected, exec)
                .map_err(|error| match error {
                    crate::exact_probabilistic::WitnessError::Stopped(stop) => {
                        ProbabilityDocumentError::Stopped(stop.0)
                    }
                    _ => ProbabilityDocumentError::Malformed,
                })? {
                Some(crate::exact_probabilistic::ProductAction::Identity(identity)) => {
                    fsl_replay::ProductAction::Identity(
                        fsl_replay::Schedule::of(system, &identity)
                            .map_err(super::schedule_failure)?,
                    )
                }
                Some(crate::exact_probabilistic::ProductAction::TerminalStutter) => {
                    fsl_replay::ProductAction::TerminalStutter
                }
                _ => return Err(ProbabilityDocumentError::Unsupported),
            };
        policy.push(fsl_replay::LongRunPolicyRow {
            state: budget.key(binding, &product.states[state.index()].model)?,
            choice: fsl_replay::LongRunPolicyChoice::Deterministic(action),
        });
    }
    sort(&mut policy, |row| &row.state, exec)?;
    Ok(fsl_replay::LongRunClassPair {
        value: super::arithmetic::owned_copy(exec, &pair.gain_bias.gain)
            .map_err(super::candidate::arithmetic_error)?,
        gain: {
            let zero = super::arithmetic::from_integer(exec, &filament_exact::Integer::from(0_u64))
                .map_err(super::candidate::arithmetic_error)?;
            super::arithmetic::owned_copy(exec, &zero)
                .map_err(super::candidate::arithmetic_error)?
        },
        bias: bias_rows(product, binding, &pair.gain_bias, budget, exec)?,
        policy,
    })
}
