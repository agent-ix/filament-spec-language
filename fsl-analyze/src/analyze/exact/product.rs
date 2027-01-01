// SPDX-License-Identifier: AGPL-3.0-or-later
//! Build, solve and settle the complete or partial probability product.

use filament_checked::model::probabilistic::{Bound, ProbForm};
use filament_exact::{Cancel, Rational};
use fsl_replay::{
    ExactProbabilityCertificate, ProbabilisticCounterexample, ProbabilityDocumentError,
};
use ix_trace_rs::implements;

use crate::analyze::{AnalyzePhase, AnalyzePhaseObservation, AnalyzePhaseObserver, EngineReport};

use super::{
    accounting, admit_subjects, bounded_solve_failure, broken, build_product, build_refusal,
    candidate, claim_interval_ends, claim_subject, document_failure_at_claim, fairness_records,
    graph_failure_at_claim, max_states_limit, optional_monitor, ordinary, prepare, refute,
    resolve_build, reward_admission, settle_certificate, settle_fair_proved, settle_interval_claim,
    settle_partial_lower, solve, stop, verdict, Budget, ClaimSystem, ExactReport, ExtRational,
    Interval, ItemExec, ModelSystem, Prepared, ProductCx, ProductRefusal, ProductRequest,
    PropertyMonitor, Settling, Shape, Solution, Step,
};

/// Build and solve the products admitted by [`super::run`], then settle the
/// numerical result or construct the required refutation.
#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-1042-AC-11",
    "FSpec-FR-411-AC-8",
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-203-AC-33",
    "FR-203-AC-23",
    "FR-203-AC-24"
)]
#[implements("FR-201-AC-44", "FSpec-FR-412-AC-45")]
#[implements("FR-1041-AC-1", "FR-1041-AC-3", "FR-1041-AC-8", "FR-1041-AC-9")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-42")]
pub(super) fn run_product<'a>(
    request: ProductRequest<'a>,
    cancel: &'a Cancel,
    exec: &'a ItemExec<'a>,
    tamper: Option<&'a dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
    phases: Option<AnalyzePhaseObserver<'a>>,
) -> EngineReport {
    let simulation = request.subject.simulation.clone();
    let Some(source_probabilistic) = simulation.input.source_probabilistic else {
        return broken();
    };
    let policy_budget = Budget::from_settings(&request.limits, cancel);
    let cx = ProductCx {
        claim: request.claim,
        claims: source_probabilistic.claims(),
        limits: request.limits,
        simulation,
        policy_budget,
        cancel,
        exec,
        tamper,
        tamper_witness,
        phases,
    };
    let shape = match Shape::of(&cx) {
        Ok(shape) => shape,
        Err(report) => return *report,
    };
    let admitted = match admit_subjects(&cx, &shape, exec) {
        Ok(admitted) => admitted,
        Err(report) => return *report,
    };
    let mut candidate_budget = shape.candidate_limits.map(|limits| {
        candidate::CandidateBudget::new(accounting::candidate(accounting, limits), exec)
    });
    let mut construction = AnalyzePhase::ExactProductConstruction.begin(phases);
    let built = match build_product(&cx, request, candidate_budget.as_mut(), exec, accounting) {
        Ok(built) => built,
        Err(report) => return *report,
    };
    let built = match resolve_build(&cx, &shape, admitted.stopped, built, exec, accounting) {
        Ok(built) => built,
        Err(report) => return *report,
    };
    let (prep, monitor) = match prepare(&cx, &shape, admitted.undefined, built) {
        Ok(prepared) => prepared,
        Err(report) => return *report,
    };
    if let Some(phase) = construction
        .as_mut()
        .filter(|_| prep.lower_product.is_none())
    {
        phase.complete_exact_product(&prep.product);
    }
    drop(construction);
    if !exec.evidence_mode().is_checked()
        && shape.bounded_formula.is_some()
        && !shape.bounded_fair
        && prep.lower_product.is_none()
    {
        match stationary_proof_roots(&cx, &shape, &prep) {
            Ok(None) => {}
            Ok(Some((start, values))) => {
                let _validation = AnalyzePhase::ExactValidation.begin(phases);
                return match ordinary_product_proof(
                    &cx,
                    &shape,
                    &prep,
                    admitted.system.as_ref(),
                    monitor,
                    OrdinaryValues::Initial(&values),
                    start,
                ) {
                    Ok(report) => report,
                    Err(report) => *report,
                };
            }
            Err(report) => return *report,
        }
    }
    let mut solving = AnalyzePhase::ExactRationalSolve.begin(phases);
    let sparse_work = std::cell::Cell::new(std::time::Duration::ZERO);
    let observe_sparse_work = |elapsed: std::time::Duration| {
        sparse_work.set(sparse_work.get().saturating_add(elapsed));
    };
    let solution = solve(
        &cx,
        &shape,
        &prep,
        exec,
        accounting,
        phases.map(|_| &observe_sparse_work as &dyn Fn(std::time::Duration)),
    );
    if let Some(solving) = solving.as_mut() {
        solving.exclude(sparse_work.get());
    }
    drop(solving);
    if let (Some(observer), elapsed) = (phases, sparse_work.get()) {
        if !elapsed.is_zero() {
            observer(AnalyzePhaseObservation {
                phase: AnalyzePhase::SparseRepeatedMatrix,
                elapsed,
                exact_product: None,
            });
        }
    }
    let solution = match solution {
        Ok(solution) => solution,
        Err(report) => return *report,
    };
    let (start, holds) = match verdict(&cx, &shape, &prep, &solution) {
        Ok(verdict) => verdict,
        Err(report) => return *report,
    };
    let complete = prep.lower_product.is_none();
    let ordinary = !exec.evidence_mode().is_checked();
    if ordinary && !complete && (!holds || !matches!(shape.bound, Bound::AtLeast(_))) {
        return max_states_limit(&cx.limits, cx.subject(), exec);
    }
    if ordinary && holds {
        let _validation = AnalyzePhase::ExactValidation.begin(phases);
        match ordinary_partial_admitted(&cx, &shape, &prep, admitted.system.as_ref()) {
            Ok(true) => {}
            Ok(false) => return max_states_limit(&cx.limits, cx.subject(), exec),
            Err(report) => return *report,
        }
        let values = match solution.interval.as_ref() {
            Some(interval) => OrdinaryValues::Interval(interval),
            None => OrdinaryValues::Product(&solution.values),
        };
        return match ordinary_product_proof(
            &cx,
            &shape,
            &prep,
            admitted.system.as_ref(),
            monitor,
            values,
            start,
        ) {
            Ok(report) => report,
            Err(report) => *report,
        };
    }
    let check = exec.evidence_mode().is_checked();
    let sys = match ClaimSystem::admit(&cx, admitted.system, check, exec) {
        Ok(sys) => sys,
        Err(report) => return *report,
    };
    let Solution {
        values,
        policy,
        interval,
        fair_policy,
    } = solution;
    let at = Settling {
        cx: &cx,
        shape: &shape,
        prep: &prep,
        sys: &sys,
        values: &values,
        policy: &policy,
        fair_policy: fair_policy.as_deref(),
        start,
        holds,
    };
    if let Some(report) = settle_fair_proved(
        &at,
        interval.as_ref(),
        &mut candidate_budget,
        exec,
        accounting,
    ) {
        return report;
    }
    if let Some(report) = settle_partial_lower(&at, interval.as_ref(), exec, accounting) {
        return report;
    }
    if shape.fair_eventual && interval.is_none() && holds {
        return broken();
    }
    if !holds {
        return refute(
            &at,
            interval.as_ref(),
            monitor,
            &mut candidate_budget,
            exec,
            accounting,
        );
    }
    if let Some(interval) = interval {
        return settle_interval_claim(&at, interval, monitor, exec, accounting);
    }
    settle_certificate(&at, monitor, &mut candidate_budget, exec, accounting)
}

/// Establish when the built lower completion justifies an ordinary result.
/// At its rejecting sink, reachability and safety contribute zero, and
/// first-hit rewards retain the cost of the draw before stopping.
#[implements("FR-1041-AC-9", "FR-1042-AC-11", "FR-203-AC-42", "FSpec-FR-411-AC-8")]
fn ordinary_partial_admitted(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    system: Option<&ModelSystem<'_>>,
) -> Step<bool> {
    let Some(completion) = prep.lower_product.as_ref() else {
        return Ok(true);
    };
    let Bound::AtLeast(threshold) = shape.bound else {
        return Ok(false);
    };
    if shape.bounded_formula.is_some() {
        return Ok(!shape.bounded_fair);
    }
    if !shape.fair_eventual && matches!(cx.claim.form(), ProbForm::Reach { .. }) {
        return Ok(true);
    }
    if !prep.unique_draw_successors {
        return Ok(false);
    }
    if shape.fair_eventual {
        let one = cx.exec.one().map_err(|failure| {
            Box::new(match failure {
                super::Fail::Stopped(record) => super::stopped(&record),
                super::Fail::Kernel(_) => broken(),
            })
        })?;
        return Ok(!threshold.is_zero()
            && !threshold.numerator().is_negative()
            && ordinary::compare(cx.exec, threshold, &one)?.is_lt());
    }
    if shape.expected_reward {
        let Some(system) = system else {
            return stop(broken());
        };
        reward_admission::validate_partial_costs(
            system,
            cx.claim,
            completion,
            &prep.target,
            shape.document_limits,
            cx.exec,
        )
        .map_err(|error| {
            Box::new(document_failure_at_claim(
                error,
                cx.subject(),
                cx.claim,
                cx.exec,
            ))
        })?;
        return Ok(true);
    }
    Ok(false)
}

type StationaryRoots = (
    crate::exact_probabilistic::ProbStateId,
    Vec<crate::exact_probabilistic::Q>,
);

fn stationary_proof_roots(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
) -> Step<Option<StationaryRoots>> {
    if cx.limits.precision_bits == 0 || cx.limits.max_precision_bits < cx.limits.precision_bits {
        return Ok(None);
    }
    let solving = AnalyzePhase::ExactRationalSolve.begin(cx.phases);
    let values = crate::exact_probabilistic::stationary_bounded_roots(
        &prep.product,
        cx.limits.max_rational_bits,
        cx.exec,
    )
    .map_err(|error| {
        Box::new(bounded_solve_failure(
            error,
            &cx.limits,
            cx.subject(),
            cx.exec,
        ))
    })?;
    drop(solving);
    let Some(values) = values else {
        return Ok(None);
    };
    let _validation = AnalyzePhase::ExactValidation.begin(cx.phases);
    let (start, value) = select_exact_root(cx, shape.bound, prep, &values)?;
    let holds = match shape.bound {
        Bound::AtLeast(threshold) => !ordinary::compare(cx.exec, value, threshold)?.is_lt(),
        Bound::AtMost(threshold) => !ordinary::compare(cx.exec, value, threshold)?.is_gt(),
    };
    if !holds {
        // Construct a refutation from the general solver's per-state policy.
        return Ok(None);
    }
    Ok(Some((start, values)))
}

fn select_exact_root<'a>(
    cx: &ProductCx<'_>,
    bound: &Bound,
    prep: &Prepared,
    values: &'a [crate::exact_probabilistic::Q],
) -> Step<(crate::exact_probabilistic::ProbStateId, &'a Rational)> {
    if values.len() != prep.starts.len() {
        return stop(broken());
    }
    let mut roots = prep.starts.iter().copied().zip(values.iter());
    let Some((mut start, mut value)) = roots.next() else {
        return stop(broken());
    };
    for (candidate, candidate_value) in roots {
        let ordering = ordinary::compare(cx.exec, candidate_value, value)?;
        if match bound {
            Bound::AtLeast(_) => ordering.is_lt(),
            Bound::AtMost(_) => ordering.is_gt(),
        } {
            start = candidate;
            value = candidate_value;
        }
    }
    Ok((start, value))
}

enum OrdinaryValues<'a> {
    Product(&'a [ExtRational]),
    Initial(&'a [crate::exact_probabilistic::Q]),
    Interval(&'a Interval),
}

/// Settle the numerical result from the completed product. The solver
/// establishes normalized actions and exact values or outward enclosures.
/// Settlement checks coverage against the admitted initial and binding domain.
#[implements(
    "FR-203-AC-1",
    "FR-203-AC-8",
    "FR-203-AC-9",
    "FR-203-AC-23",
    "FR-203-AC-24",
    "FR-203-AC-27"
)]
fn ordinary_product_proof<'a>(
    cx: &ProductCx<'a>,
    shape: &Shape<'_>,
    prep: &Prepared,
    system: Option<&ModelSystem<'a>>,
    monitor: Option<PropertyMonitor>,
    values: OrdinaryValues<'_>,
    start: crate::exact_probabilistic::ProbStateId,
) -> Step<EngineReport> {
    let exec = cx.exec;
    if let Err(error) = crate::engine_kernel::claim_identity::claim_identity(cx.claim) {
        return stop(graph_failure_at_claim(
            error,
            &cx.limits,
            cx.subject(),
            Some(cx.claim),
            exec,
        ));
    }
    let admitted;
    let system = match system {
        Some(system) => system,
        None => {
            admitted = match ModelSystem::new(cx.simulation.clone(), &mut exec.ctx_mut()) {
                Ok(system) => system,
                Err(error) => {
                    return stop(build_refusal(
                        ProductRefusal::admission(error),
                        cx.subject(),
                        exec,
                    ))
                }
            };
            &admitted
        }
    };
    let bindings = match claim_subject::claim_bindings(system, cx.claim, exec) {
        Ok(bindings) => bindings,
        Err(error) => {
            return stop(document_failure_at_claim(
                reward_admission::claim_subject_error(error),
                cx.subject(),
                cx.claim,
                exec,
            ))
        }
    };
    if shape.fair_eventual || shape.bounded_fair {
        if let Err(error) = fairness_records::admit_fair_profile(cx.claim) {
            return stop(document_failure_at_claim(
                error,
                cx.subject(),
                cx.claim,
                exec,
            ));
        }
    }
    optional_monitor(
        cx,
        shape.bounded_formula,
        monitor,
        bindings.first().map(|binding| &binding.reference),
    )?;
    let slots = bindings.len().max(1);
    let initial = &prep.product.initial;
    // The builder fully enumerated the admitted initial stream, including
    // generated roots. Validate its rectangular coverage in discovery order.
    let complete = match values {
        OrdinaryValues::Product(values) => values.len() == prep.product.states.len(),
        OrdinaryValues::Initial(values) => values.len() == initial.len(),
        OrdinaryValues::Interval(interval) => {
            interval.lower.len() == prep.product.states.len()
                && interval.upper.len() == prep.product.states.len()
        }
    };
    if !initial.len().is_multiple_of(slots) || !complete {
        return stop(broken());
    }
    let mut entries = Vec::new();
    if entries.try_reserve_exact(initial.len()).is_err() {
        return stop(EngineReport::Exact(Box::new(
            ExactReport::ResourceExhausted,
        )));
    }
    let mut selected = None;
    for (position, (index, instance, state)) in initial.iter().enumerate() {
        let binding = bindings.get(position % slots);
        if usize::try_from(*index).ok() != Some(position / slots)
            || instance.as_ref() != binding.map(|binding| &binding.instance)
            || prep
                .product
                .states
                .get(state.index())
                .is_none_or(|key| key.binding != *instance || key.activation_binding.is_some())
        {
            return stop(broken());
        }
        let value = match values {
            OrdinaryValues::Interval(interval) => {
                let lower = ordinary_interval_end(cx, &interval.lower[state.index()])?;
                let upper = ordinary_interval_end(cx, &interval.upper[state.index()])?;
                if ordinary::compare(exec, &lower, &upper)?.is_gt() {
                    return stop(broken());
                }
                fsl_replay::ExactOrBounds::Bounds {
                    lower: ordinary::rational(&lower, exec)?,
                    upper: fsl_replay::ExactBound::Finite(ordinary::rational(&upper, exec)?),
                }
            }
            OrdinaryValues::Initial(values) => {
                let value = &values[position];
                if *state == start && selected.is_none() {
                    selected = Some(ordinary::rational(value, exec)?);
                }
                fsl_replay::ExactOrBounds::Exact {
                    value: ordinary::rational(value, exec)?,
                }
            }
            OrdinaryValues::Product(values) => {
                let ExtRational::Finite(value) = &values[state.index()] else {
                    return stop(document_failure_at_claim(
                        ProbabilityDocumentError::MixedInfiniteCoverage,
                        cx.subject(),
                        cx.claim,
                        exec,
                    ));
                };
                if *state == start && selected.is_none() {
                    selected = Some(ordinary::rational(value, exec)?);
                }
                fsl_replay::ExactOrBounds::Exact {
                    value: ordinary::rational(value, exec)?,
                }
            }
        };
        entries.push(fsl_replay::ExactEntry {
            initial: *index,
            binding: binding.map(|binding| binding.reference.clone()),
            instance: None,
            value,
            extremum: shape.extremum,
        });
    }
    if let OrdinaryValues::Interval(interval) = values {
        let (lower, upper) = claim_interval_ends(cx, shape.bound, &prep.starts, interval)?;
        let basis = fsl_replay::ProofBasis::ValueBounds {
            lower: ordinary::rational(&lower, exec)?,
            upper: fsl_replay::ExactBound::Finite(ordinary::rational(&upper, exec)?),
            method: interval.method.clone(),
            exploration: fsl_replay::BoundsExploration::Complete,
            entries,
            reductions: Vec::new(),
        };
        return settle_ordinary_product(cx, shape, prep, basis, interval.method, system);
    }
    let Some(value) = selected else {
        return stop(broken());
    };
    let basis = fsl_replay::ProofBasis::ExactValue {
        value,
        entries,
        reductions: Vec::new(),
    };
    let method = fsl_replay::BoundsMethod::IntervalIteration {
        precision_bits: cx.limits.max_precision_bits,
        sweeps: cx.limits.max_iterations,
    };
    settle_ordinary_product(cx, shape, prep, basis, method, system)
}

fn settle_ordinary_product(
    cx: &ProductCx<'_>,
    shape: &Shape<'_>,
    prep: &Prepared,
    basis: fsl_replay::ProofBasis,
    method: fsl_replay::BoundsMethod,
    system: &ModelSystem<'_>,
) -> Step<EngineReport> {
    let basis = if prep.lower_product.is_some() && shape.expected_reward {
        ordinary::partial_lower_basis(basis, method, None, cx.exec)?
    } else if prep.lower_product.is_some() {
        let one = cx.exec.one().map_err(|failure| {
            Box::new(match failure {
                super::Fail::Stopped(record) => super::stopped(&record),
                super::Fail::Kernel(_) => broken(),
            })
        })?;
        ordinary::partial_lower_basis(basis, method, Some(&one), cx.exec)?
    } else {
        basis
    };
    Ok(ordinary::proof(basis, system, cx.exec))
}

fn ordinary_interval_end(
    cx: &ProductCx<'_>,
    value: &crate::exact_probabilistic::Dyadic,
) -> Step<crate::exact_probabilistic::Q> {
    value.rational(cx.exec).map_err(|error| {
        Box::new(bounded_solve_failure(
            error,
            &cx.limits,
            cx.subject(),
            cx.exec,
        ))
    })
}
