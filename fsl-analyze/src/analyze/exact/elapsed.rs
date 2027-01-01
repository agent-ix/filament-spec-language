// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-877: an elapsed-quantile claim over a timed subject, decided by ADR-028
//! XF-2's transform over the product with the measure's elapsed clock and
//! certified in `timed-product/v1` with `form: "elapsed-quantile"`.

use super::*;
use crate::exact_probabilistic::{MeasurePhase, MonitorState, MonitorVerdict};
use ix_trace_rs::implements;

/// FR-877: refute an elapsed-quantile claim with a path set, under a scheduler
/// attaining the transform's extremum, over the decided measures the refutation
/// counts (`M > c` or censored for `<= c`, `M < c` for `>= c`). Checked
/// evidence independently replays the selected finding.
/// What `refute` reads: the claim over the built product and its transform values.
struct Refutation<'a> {
    system: &'a ModelSystem<'a>,
    claim: fsl_replay::ClaimRef<'a>,
    product: &'a ProbProduct,
    start: crate::exact_probabilistic::ProbStateId,
    at_least: bool,
    q: &'a Rational,
    /// Ordinary settlement over the exact source quotient, before the
    /// selected path shape is known.
    native: bool,
    binding: Option<&'a filament_exact::ObjectReference>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'a>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
}

#[implements("FR-877-AC-19", "FR-920-AC-4")]
fn objective(
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    at_least: bool,
) -> ProbabilityObjective {
    let residual = product.ids().any(|state| {
        let edges = product.outgoing(state);
        edges
            .first()
            .is_some_and(|first| edges.iter().any(|edge| edge.choice != first.choice))
    });
    match (&claim.scheduler(), residual, at_least) {
        (ProbScheduler::Workload(_), false, _) => ProbabilityObjective::Workload,
        (ProbScheduler::Workload(_), true, true) => ProbabilityObjective::WorkloadMaximum,
        (ProbScheduler::Workload(_), true, false) => ProbabilityObjective::WorkloadMinimum,
        (_, _, true) => ProbabilityObjective::Maximum,
        (_, _, false) => ProbabilityObjective::Minimum,
    }
}

fn arithmetic_error(error: crate::exact_probabilistic::Fail) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(stop) => ProbabilityDocumentError::Stopped(stop),
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    }
}

/// A completed measurement at the original initial observation takes no
/// operation or given delay. The single path carries all the probability.
#[implements("FR-203-AC-42", "FR-877-AC-9", "FR-877-AC-20")]
fn given_initial_elapsed_path(
    request: &Refutation<'_>,
    solution: &crate::exact_probabilistic::elapsed_region::Solution,
    exec: &ItemExec<'_>,
) -> Result<Option<crate::exact_probabilistic::ProducedWitness>, ProductRefusal> {
    use crate::exact_probabilistic::{ProducedPath, ProducedWitness};
    if !request.native
        || request.limits.max_witness_paths == 0
        || single_initial(&request.product.initial)
            .is_none_or(|(_, _, root)| *root != request.start)
        || !matches!(
            request.product.states[request.start.index()].monitor,
            Some(MonitorState::Measure {
                phase: MeasurePhase::Complete,
                ..
            })
        )
    {
        return Ok(None);
    }
    let produced = ProducedWitness {
        entries: Vec::new(),
        paths: vec![ProducedPath {
            steps: Vec::new(),
            probability: exec.one()?,
        }],
    };
    let refutes = solution.finite_refutes(
        request.product,
        &produced,
        request.q,
        request.at_least,
        request.limits,
        exec,
    )?;
    Ok(refutes.then_some(produced))
}

#[implements("FR-877-AC-9", "FR-877-AC-13", "FR-877-AC-14", "FR-877-AC-18")]
#[implements("FR-877-AC-19")]
#[implements("FR-877-AC-10", "FR-202-AC-4")]
#[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
#[implements("FR-203-AC-42")]
#[implements("FR-621-AC-37")]
fn refute_symbolic<'a>(
    request: Refutation<'a>,
    solution: &crate::exact_probabilistic::elapsed_region::Solution,
    checker: impl FnOnce() -> Step<ProbabilityCheckSubject<'a>>,
    region: bool,
    scale: u64,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    if solution.initial != request.start {
        return broken();
    }
    let given = crate::exact_probabilistic::every_delay_given(request.system, request.claim);
    let finite = if given {
        given_initial_elapsed_path(&request, solution, exec)
    } else {
        solution.finite_paths(request.product, request.limits, exec)
    };
    match finite {
        Ok(Some(produced)) => {
            let native = if given {
                // The zero-step candidate reached this arm only after its
                // original transformed payoff was validated.
                true
            } else if request.native
                && crate::exact_probabilistic::every_delay_free(request.system, request.claim)
            {
                match solution.finite_refutes(
                    request.product,
                    &produced,
                    request.q,
                    request.at_least,
                    request.limits,
                    exec,
                ) {
                    Ok(native) => native,
                    Err(refusal) => return build_refusal(refusal, request.subject, exec),
                }
            } else {
                false
            };
            let checker = if native {
                None
            } else {
                match checker() {
                    Ok(checker) => Some(checker),
                    Err(report) => return *report,
                }
            };
            return replay_timed_paths(
                request.system,
                checker.as_ref(),
                request.claim,
                request.product,
                produced,
                request.start,
                request.binding,
                request.limits,
                request.cancel,
                request.subject,
                request.tamper_witness,
                exec,
                accounting,
            )
        }
        Ok(None) => {}
        // Finite full support can be exponentially larger than its selected
        // chain. Extraction drops its partial tree on this typed storage stop;
        // the existing exact subsystem still has to pass every own limit.
        Err(ProductRefusal::Stopped(ProductStop::Limit {
            limit:
                ModelCheckLimit::CertificateMaxWorkingBytes | ModelCheckLimit::ExactProbMaxWitnessPaths,
            ..
        })) => {}
        Err(refusal) => return build_refusal(refusal, request.subject, exec),
    }
    let checker = match checker() {
        Ok(checker) => checker,
        Err(report) => return *report,
    };
    let identity = match crate::engine_kernel::claim_identity::claim_identity(request.claim) {
        Ok(identity) => identity,
        Err(error) => {
            return graph_failure_at_claim(
                error,
                request.limits,
                request.subject,
                Some(request.claim),
                exec,
            )
        }
    };
    let key_of = |state: &crate::exact_probabilistic::ProbKey| {
        state
            .certificate_state
            .clone()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    let mut values = Vec::new();
    let mut targets = Vec::new();
    for state in &solution.witness_states {
        let key = match key_of(&request.product.states[*state]) {
            Ok(key) => key,
            Err(error) => return document_failure(error, request.subject, exec),
        };
        if request
            .product
            .decided
            .iter()
            .any(|(id, verdict)| id.index() == *state && *verdict == MonitorVerdict::Accept)
        {
            targets.push(key.clone());
        }
        values.push(fsl_replay::ExactProbabilityValue {
            state: key,
            value: match super::arithmetic::owned_copy(exec, &solution.values[*state]) {
                Ok(value) => value,
                Err(error) => {
                    return document_failure(arithmetic_error(error), request.subject, exec)
                }
            },
        });
    }
    values.sort_by(|left, right| left.state.cmp(&right.state));
    targets.sort();
    targets.dedup();
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(
        request.system,
        request.claim.subject(),
        &exec.ctx(),
    ) {
        Ok(timed) => timed,
        Err(error) => return EngineReport::Refused(subject_refusal(&error)),
    };
    if timed.carries_clocks() {
        // The checked quotient has a fixed live clock set and constant
        // resets; it does not establish clock-collection carry dynamics.
        return not_yet(NOT_YET);
    }
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: objective(request.claim, request.product, request.at_least),
        timed: Some(TimedProbabilityObjective {
            route: if region {
                TimedProbabilityRoute::Region
            } else {
                TimedProbabilityRoute::Digital
            },
            unit: timed.source().unit_node().clone(),
            scale,
            form: TimedProbabilityForm::ElapsedQuantile,
            chain: None,
        }),
        values,
        ranking: Vec::new(),
        policy: None,
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(request.limits);
    let bytes = match fsl_replay::write_elapsed_quantile_subsystem(
        &document,
        accounting::document(accounting, document_limits),
        request.cancel,
    ) {
        Ok(bytes) => bytes,
        Err(error) => return document_failure(error, request.subject, exec),
    };
    let subsystem = match fsl_replay::subsystem_from_bytes(
        &bytes,
        accounting::document(accounting, document_limits),
        request.cancel,
    ) {
        Ok(subsystem) => subsystem,
        Err(error) => return document_failure(error, request.subject, exec),
    };
    let mut scheduler = Vec::new();
    for (state, action) in &solution.recipe {
        let key = match key_of(&request.product.states[*state]) {
            Ok(key) => key,
            Err(error) => return document_failure(error, request.subject, exec),
        };
        let action = match canonical_action(request.system, request.product, action, exec, &key_of)
        {
            Ok(action) => action,
            Err(error) => return document_failure(error, request.subject, exec),
        };
        scheduler.push((
            key,
            fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
        ));
    }
    scheduler.sort_by(|left, right| left.0.cmp(&right.0));
    let initial_state =
        match super::model_initial_state(request.system, request.product, request.start, exec) {
            Ok(Some(initial)) => initial,
            Ok(None) => return broken(),
            Err(stop) => {
                return EngineReport::Refused(crate::analyze::items::native_construction(stop))
            }
        };
    let initial_key = match key_of(&request.product.states[request.start.index()]) {
        Ok(key) => key,
        Err(error) => return document_failure(error, request.subject, exec),
    };
    let mut witness = ProbabilisticCounterexample {
        item: identity.clone(),
        binding: request.binding.cloned(),
        instance: None,
        initial: initial_state,
        initial_key,
        scheduler,
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = request.tamper_witness {
        tamper(&mut witness);
    }
    finish_replay(
        checker.replay_witness(
            &identity,
            &witness,
            accounting::replay(accounting, request.limits),
            request.cancel,
        ),
        request.claim,
        request.system,
        ReplayWitness {
            witness: &witness,
            scheduler: &[],
        },
        request.limits,
        request.subject,
        request.cancel,
        exec,
    )
}

#[implements("FR-203-AC-29", "FR-203-AC-30", "FR-203-AC-31", "FR-203-AC-32")]
#[implements("FR-203-AC-42", "FR-877-AC-11")]
#[implements("FR-203-AC-18", "FR-203-AC-19", "FR-203-AC-21", "FR-203-AC-22")]
#[implements("FR-877-AC-6", "FR-940-AC-39")]
#[implements(
    "FR-877-AC-1",
    "FR-877-AC-2",
    "FR-877-AC-3",
    "FR-877-AC-4",
    "FR-877-AC-5",
    "FR-877-AC-7",
    "FR-877-AC-8",
    "FR-877-AC-9",
    "FR-877-AC-10",
    "FR-877-AC-11",
    "FR-877-AC-12",
    "FR-877-AC-13",
    "FR-877-AC-14",
    "FR-877-AC-15",
    "FR-877-AC-16",
    "FR-877-AC-17",
    "FR-877-AC-18"
)]
#[implements("FR-877-AC-19")]
#[implements("FR-203-AC-27")]
#[implements("FR-877-AC-20", "FR-877-AC-21", "FR-877-AC-22")]
#[implements("FR-621-AC-37")]
pub(super) fn run<'i>(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'i ItemExec<'i>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let ProbForm::Quantile { q, threshold, .. } = &claim.form() else {
        return not_yet(NOT_YET);
    };
    // The closed comparison uses the transform's minimum and the strict
    // comparison its maximum; route admission is established separately.
    let at_least = matches!(threshold, Bound::AtLeast(_));
    if !claim.fairness().is_empty() {
        return not_yet(NOT_YET);
    }
    let simulation = request.subject.simulation.clone();
    let Some(source_probabilistic) = simulation.input.source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    let limits = request.limits;
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let document_limits = ProbabilityDocumentLimits {
        bytes: limits.document.bytes,
        storage_bytes: limits.document.storage_bytes,
        states: limits.model.limits.max_states,
        edges: limits.model.limits.max_transitions,
        scalar_bits: limits.max_rational_bits,
        state_edge_visits: limits.max_state_edge_visits,
    };
    let admitted = crate::exact_probabilistic::admit_in_scope(simulation.clone(), exec, cancel);
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(failure) => return build_refusal(failure, subject, exec),
    };
    let checker = || match check_subject(&simulation, exec) {
        Some(Ok(checker)) => Ok(checker),
        Some(Err(error)) => stop(build_refusal(
            ProductRefusal::admission(error),
            subject,
            exec,
        )),
        None => stop(broken()),
    };
    let timed = match fsl_eval::simulation::model::TimedSystem::for_subject(
        &system,
        claim.subject(),
        &exec.ctx(),
    ) {
        Ok(timed) => timed,
        Err(error) => return EngineReport::Refused(subject_refusal(&error)),
    };
    if timed.carries_clocks() {
        return not_yet(NOT_YET);
    }
    let (route, region_route, exact_kernel) =
        match route_configuration(&system, &timed, claim, &limits, exec, subject) {
            Ok(configuration) => configuration,
            Err(report) => return report,
        };
    let certificate_scale = match crate::exact_probabilistic::timed_certificate_scale(
        &system,
        &timed,
        claim,
        region_route,
        exec,
    ) {
        Ok(scale) => scale,
        Err(refusal) => return build_refusal(refusal, subject, exec),
    };
    let product_request = ProductRequest {
        subject: request.subject,
        claim,
        limits,
    };
    let (built, monitor, region_analysis) = if exact_kernel {
        let build_timed = match fsl_eval::simulation::model::TimedSystem::for_subject(
            &system,
            claim.subject(),
            &exec.ctx(),
        ) {
            Ok(timed) => timed,
            Err(error) => return EngineReport::Refused(subject_refusal(&error)),
        };
        match crate::exact_probabilistic::elapsed_region::build(
            &system,
            build_timed,
            claim,
            &limits,
            region_route,
            candidate::NativeProbabilityOperations,
            exec,
        ) {
            Ok((built, analysis)) => (built, None, analysis),
            Err(refusal) => return build_refusal(refusal, subject, exec),
        }
    } else {
        match build_retaining_monitor_routed(
            accounting::timed_product(accounting, product_request),
            exec,
            region_route,
            cancel,
            candidate::NativeProbabilityOperations,
        ) {
            Ok((built, monitor)) => (built, monitor, None),
            Err(refusal) => return build_refusal(refusal, subject, exec),
        }
    };
    accounting::built(accounting, &built);
    let product = match built {
        ProbBuild::Built(product) => product,
        ProbBuild::Partial { .. } => return not_yet(NOT_YET),
        ProbBuild::ActivationFrontier { .. } => return not_yet(NOT_YET),
        ProbBuild::Undefined(path) => {
            return undefined::run(
                simulation,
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
    };
    let starts = product
        .initial
        .iter()
        .map(|(_, _, start)| *start)
        .collect::<Vec<_>>();
    if starts.is_empty() {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    }
    // Symbolic continuation establishes source coverage, including the
    // inactive states from which no positive-mass activation is reachable.
    let native = !exec.evidence_mode().is_checked() && region_analysis.is_some();
    let activated = product.states.iter().any(|state| {
        matches!(
            state.monitor,
            Some(MonitorState::Measure {
                phase: MeasurePhase::Active | MeasurePhase::Complete | MeasurePhase::Censored,
                ..
            })
        )
    });
    if !activated {
        if native {
            return ordinary::proof(fsl_replay::ProofBasis::Exhaustive, &system, exec);
        }
        let checker = match checker() {
            Ok(checker) => checker,
            Err(report) => return *report,
        };
        let identity = match crate::engine_kernel::claim_identity::claim_identity(claim) {
            Ok(identity) => identity,
            Err(error) => {
                return graph_failure_at_claim(error, &limits, subject, Some(claim), exec)
            }
        };
        let binding = match claim_binding(&system, claim, exec) {
            Ok(binding) => binding,
            Err(error) => {
                return document_failure(
                    super::reward_admission::claim_subject_error(error),
                    subject,
                    exec,
                )
            }
        };
        let certificate = ExactProbabilityCertificate { values: Vec::new() };
        let document = ProbabilityCertificateDocument {
            cyclic_dtmc: false,
            identity: identity.clone(),
            targets: Vec::new(),
            event: None,
            failures: Vec::new(),
            reward: None,
            optimization: objective(claim, &product, at_least),
            timed: Some(TimedProbabilityObjective {
                route: if region_route || at_least {
                    TimedProbabilityRoute::Region
                } else {
                    TimedProbabilityRoute::Digital
                },
                unit: timed.source().unit_node().clone(),
                scale: certificate_scale,
                form: TimedProbabilityForm::ElapsedQuantile,
                chain: None,
            }),
            values: Vec::new(),
            ranking: Vec::new(),
            policy: None,
        };
        let checked = (|| {
            let bytes = write_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )?;
            checker.check_document_as(
                claims,
                &identity,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            )
        })();
        return checked_report_in(
            checked,
            certificate,
            binding,
            None,
            subject,
            &system,
            cancel,
            exec,
        );
    }
    if let Some(super::timed_route::TimedRoute::RegionNotBuilt(cause)) = route {
        return settled(ExactProbBuildIssue::RegionNotBuilt(cause), subject, exec);
    }
    let zero = match super::arithmetic::from_integer(exec, &filament_exact::Integer::from(0_i64)) {
        Ok(zero) => zero,
        Err(error) => return document_failure(arithmetic_error(error), subject, exec),
    };
    let mut solved = match crate::exact_probabilistic::elapsed_region::solve(
        &product,
        q,
        at_least,
        region_analysis.as_ref(),
        &limits,
        exec,
    ) {
        Ok(solution) => solution,
        Err(refusal) => return build_refusal(refusal, subject, exec),
    };
    let strict_zero_covered = solved.strict_zero_covered;
    let values = solved.values.clone();
    let start_values = starts
        .iter()
        .filter_map(|start| values.get(start.index()).map(|value| (*start, value)))
        .collect::<Vec<_>>();
    if start_values.len() != starts.len() {
        return broken();
    }
    let mut selected = None;
    for (start, value) in &start_values {
        let replace = match selected {
            None => true,
            Some((_, previous)) => {
                let order = match super::arithmetic::compare(exec, value, previous) {
                    Ok(order) => order,
                    Err(error) => return document_failure(arithmetic_error(error), subject, exec),
                };
                if at_least {
                    order == std::cmp::Ordering::Greater
                } else {
                    order == std::cmp::Ordering::Less
                }
            }
        };
        if replace {
            selected = Some((*start, *value));
        }
    }
    let Some((start, worst_value)) = selected else {
        return broken();
    };
    // `quantile q of M <= c` holds exactly when the minimum is not negative and
    // `>= c` when the maximum is negative; the converse is a refutation, read
    // as a witness path set under a scheduler attaining the extremum.
    // A maximum of exactly 0 proves the claim only when no tight action leads
    // to an activated state (FR-201, ADR-028 CE-4).
    let mut violating = None;
    for (start, value) in &start_values {
        let order = match super::arithmetic::compare(exec, value, &zero) {
            Ok(order) => order,
            Err(error) => return document_failure(arithmetic_error(error), subject, exec),
        };
        if (at_least && order == std::cmp::Ordering::Greater)
            || (!at_least && order == std::cmp::Ordering::Less)
        {
            violating = Some(*start);
            break;
        }
    }
    // Tight activation is root-specific. A zero-valued inactive initial
    // cannot decide equality for another initial's activating strategy.
    if at_least && violating.is_none() && !strict_zero_covered {
        for (candidate, value) in &start_values {
            let order = match super::arithmetic::compare(exec, value, &zero) {
                Ok(order) => order,
                Err(error) => return document_failure(arithmetic_error(error), subject, exec),
            };
            if order != std::cmp::Ordering::Equal {
                continue;
            }
            if solved.initial != *candidate {
                solved = match crate::exact_probabilistic::elapsed_region::solve_at(
                    &product,
                    *candidate,
                    q,
                    at_least,
                    region_analysis.as_ref(),
                    &limits,
                    exec,
                ) {
                    Ok(solution) => solution,
                    Err(refusal) => return build_refusal(refusal, subject, exec),
                };
            }
            if solved.tight_activates {
                violating = Some(*candidate);
                break;
            }
        }
    }
    let misses_bound = violating.is_some();
    if native && !misses_bound && (!at_least || !worst_value.is_zero() || strict_zero_covered) {
        let binding = match claim_binding(&system, claim, exec) {
            Ok(binding) => binding,
            Err(error) => {
                return document_failure(
                    super::reward_admission::claim_subject_error(error),
                    subject,
                    exec,
                )
            }
        };
        let zero = match arithmetic::owned_copy(exec, &zero) {
            Ok(zero) => zero,
            Err(error) => return document_failure(arithmetic_error(error), subject, exec),
        };
        let (bound, extremum) = if at_least {
            (Bound::AtMost(zero), Extremum::Max)
        } else {
            (Bound::AtLeast(zero), Extremum::Min)
        };
        let values = values
            .into_iter()
            .map(ExtRational::Finite)
            .collect::<Vec<_>>();
        return match ordinary::product_value_basis(
            &product,
            &values,
            binding.as_ref(),
            &bound,
            Some(extremum),
            exec,
        ) {
            Ok(basis) => ordinary::proof(basis, &system, exec),
            Err(report) => *report,
        };
    }
    let start = violating.unwrap_or(start);
    if misses_bound && tamper.is_none() && solved.initial != start {
        solved = match crate::exact_probabilistic::elapsed_region::solve_at(
            &product,
            start,
            q,
            at_least,
            region_analysis.as_ref(),
            &limits,
            exec,
        ) {
            Ok(solution) => solution,
            Err(refusal) => return build_refusal(refusal, subject, exec),
        };
    }
    // Root selection is complete. Replay rebuilds source continuation data
    // independently, so evidence materialization need not retain it.
    drop(region_analysis);
    // A set `tamper` (test support) builds the certificate of the claim's own
    // graph even where the bound fails, so a test can forge it and show the
    // checker rejecting it (FR-1051-AC-17); unset, a missed bound is refuted.
    if misses_bound && tamper.is_none() {
        let binding = match claim_binding(&system, claim, exec) {
            Ok(binding) => binding,
            Err(error) => {
                return document_failure(
                    super::reward_admission::claim_subject_error(error),
                    subject,
                    exec,
                )
            }
        };
        let refutation = Refutation {
            system: &system,
            claim,
            product: &product,
            start,
            at_least,
            q,
            native: native && tamper_witness.is_none(),
            binding: binding.as_ref().map(|binding| &binding.reference),
            limits: &limits,
            cancel,
            subject,
            tamper_witness,
        };
        drop(values);
        return refute_symbolic(
            refutation,
            &solved,
            checker,
            region_route,
            certificate_scale,
            exec,
            accounting,
        );
    }
    let checker = match checker() {
        Ok(checker) => checker,
        Err(report) => return *report,
    };
    let values = values
        .into_iter()
        .map(ExtRational::Finite)
        .collect::<Vec<_>>();
    let identity = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(identity) => identity,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim), exec),
    };
    let binding = match claim_binding(&system, claim, exec) {
        Ok(binding) => binding,
        Err(error) => {
            return document_failure(
                super::reward_admission::claim_subject_error(error),
                subject,
                exec,
            )
        }
    };
    let mut certificate = match certificate_of(
        &product,
        None,
        &values,
        accounting::io(
            accounting,
            fsl_replay::ProbabilityDocumentIoLimits {
                bytes: document_limits.bytes,
                storage_bytes: document_limits.storage_bytes,
            },
        ),
        cancel,
        exec,
    ) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure(error, subject, exec),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    let values = match certificate
        .values
        .iter()
        .map(|row| {
            Ok(fsl_replay::ExactProbabilityValue {
                state: row.state.clone(),
                value: super::arithmetic::owned_copy(exec, &row.value).map_err(arithmetic_error)?,
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()
    {
        Ok(values) => values,
        Err(error) => return document_failure(error, subject, exec),
    };
    let mut targets = product
        .decided
        .iter()
        .filter(|(_, verdict)| *verdict == MonitorVerdict::Accept)
        .filter_map(|(state, _)| product.states[state.index()].certificate_state.clone())
        .collect::<Vec<_>>();
    targets.sort();
    targets.dedup();
    let document = ProbabilityCertificateDocument {
        cyclic_dtmc: false,
        identity: identity.clone(),
        targets,
        event: None,
        failures: Vec::new(),
        reward: None,
        optimization: objective(claim, &product, at_least),
        timed: Some(TimedProbabilityObjective {
            route: if region_route || at_least {
                TimedProbabilityRoute::Region
            } else {
                TimedProbabilityRoute::Digital
            },
            unit: timed.source().unit_node().clone(),
            scale: certificate_scale,
            form: TimedProbabilityForm::ElapsedQuantile,
            chain: None,
        }),
        values,
        ranking: Vec::new(),
        policy: None,
    };
    let checked = (|| {
        let bytes = write_probability_certificate(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )?;
        checker.check_document_as(
            claims,
            &identity,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        )
    })();
    let extremum = if at_least {
        Extremum::Max
    } else {
        Extremum::Min
    };
    checked_report_in(
        checked,
        certificate,
        binding,
        Some(extremum),
        subject,
        &system,
        cancel,
        exec,
    )
}

#[expect(
    clippy::result_large_err,
    reason = "FR-169-AC-8 and FR-331-AC-87 require the original state-graph instance to return without allocation on denial; the shared graph refusal remains inline."
)]
fn route_configuration(
    system: &ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &fsl_replay::ExactProbLimits,
    exec: &ItemExec<'_>,
    subject: SubjectLimits<'_>,
) -> Result<(Option<super::timed_route::TimedRoute>, bool, bool), EngineReport> {
    let route = super::timed_route::timed_route(system, timed, claim, limits, exec);
    match route {
        Some(super::timed_route::TimedRoute::Stopped(ProductStop::NativeConstruction(stop))) => {
            return Err(EngineReport::Refused(
                crate::analyze::items::native_construction(*stop),
            ));
        }
        Some(super::timed_route::TimedRoute::Stopped(ProductStop::Limit { limit, value })) => {
            return Err(settled(
                ExactProbBuildIssue::Limit { limit, value },
                subject,
                exec,
            ));
        }
        Some(super::timed_route::TimedRoute::Stopped(ProductStop::Cancelled(cause))) => {
            return Err(settled(
                ExactProbBuildIssue::Cancelled(cause),
                subject,
                exec,
            ));
        }
        _ => {}
    }
    let route_unavailable = matches!(
        route,
        Some(super::timed_route::TimedRoute::RegionNotBuilt(_))
    );
    let strict = crate::exact_probabilistic::timed_region_route(timed, claim);
    let region_route = strict
        || route_unavailable
        || matches!(
            route,
            Some(super::timed_route::TimedRoute::Product { region: true })
        );
    let exact_kernel = crate::exact_probabilistic::symbolic_elapsed_claim(system, claim);
    if region_route && !exact_kernel {
        // A legacy grid walk does not establish either region values or
        // unreachable activation for a source kernel outside this quotient.
        return Err(match route {
            Some(super::timed_route::TimedRoute::RegionNotBuilt(cause)) => {
                settled(ExactProbBuildIssue::RegionNotBuilt(cause), subject, exec)
            }
            _ => not_yet(NOT_YET),
        });
    }
    Ok((route, region_route, exact_kernel))
}
