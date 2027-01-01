// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared-control finite-horizon induction and independently accepted proofs.
use super::measure_document::{
    measure_document, measure_objective, measure_product_key, vacuous_measure_document,
};
use super::*;
use crate::exact_probabilistic::{
    backward_induction, decide_measure_exact, select_tight_measure_activation, Dyadic, FhError,
    FhObjective, ProductAction, ProductKind,
};
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::temporal::TemporalProfile;
use fsl_eval::simulation::model::{en5_admission, Admission, DelayClass, TimedSystem};
use fsl_replay::{
    conditional_measure_probability_certificate, write_measure_probability_certificate,
    MeasurePayoffKind,
};
use ix_trace_rs::implements;

#[implements(
    "FR-203-AC-18",
    "FR-203-AC-19",
    "FR-203-AC-21",
    "FR-203-AC-22",
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32"
)]
#[implements("FR-940-AC-39")]
#[implements("FR-920-AC-13")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-42", "FR-1042-AC-11", "FSpec-FR-411-AC-8")]
#[implements("FR-201-AC-5", "FR-1043-AC-3")]
#[implements("FR-1043-AC-1", "FR-1043-AC-4")]
#[implements("FR-204-AC-56")]
#[implements("FR-203-AC-10", "FR-1043-AC-10")]
pub(super) fn run<'item>(
    mut request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'item ItemExec<'item>,
    tamper: Option<&dyn Fn(&mut ExactProbabilityCertificate)>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let limits = request.limits;
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let admitted = ModelSystem::new(simulation.clone(), &mut *exec.ctx_mut());
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(error) => return build_refusal(ProductRefusal::admission(error), subject, exec),
    };
    let Some(probabilistic) = simulation.input.source_probabilistic else {
        return not_yet(NOT_YET);
    };
    let claims = probabilistic.claims();
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure_at_claim(error, &limits, subject, Some(claim), exec),
    };
    let binding = match claim_binding(&system, claim, exec) {
        Ok(binding) => binding,
        Err(error) => {
            return document_failure_at_claim(
                reward_admission::claim_subject_error(error),
                subject,
                claim,
                exec,
            );
        }
    };
    let reference = binding.as_ref().map(|binding| &binding.reference);
    let timed = TimedSystem::for_subject(&system, claim.subject(), &exec.ctx()).ok();
    let timed_product = if timed.is_some() {
        let timed_request = ProductRequest {
            subject: fsl_eval::model_subject::ModelSubject {
                simulation: simulation.clone(),
                proof_bounds: std::mem::take(&mut request.subject.proof_bounds),
            },
            claim,
            limits,
        };
        match build_retaining_monitor_in_scope(
            accounting::timed_product(accounting, timed_request),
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
            Ok(built) => Some(built),
            Err(error) => return build_refusal(error, subject, exec),
        }
    } else {
        None
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
    let mut storage = 0;
    let Some(kind) = measure_payoff_kind(claim) else {
        return not_yet(NOT_YET);
    };
    let (payoff, reward, optimization) = match measure_objective(
        &system,
        claim,
        kind,
        document_limits,
        cancel,
        exec,
        &mut storage,
    ) {
        Ok(selected) => (
            selected.payoff,
            selected.objective.reward,
            selected.objective.optimization,
        ),
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let built = match timed_product {
        Some(built) => Ok(built),
        None => build_retaining_monitor_in_scope(
            accounting::product(accounting, request),
            exec,
            cancel,
            candidate::NativeProbabilityOperations,
        ),
    };
    if let Ok((built, _)) = &built {
        accounting::built(accounting, built);
    }
    let (mut product, lower_product) = match built {
        Ok((ProbBuild::Built(product), _)) => (product, None),
        Ok((
            ProbBuild::Partial {
                product,
                lower_product,
                ..
            },
            _,
        )) => {
            if matches!(claim.form(), ProbForm::MeanOfFraction { .. })
                && matches!(claim.scheduler(), ProbScheduler::Workload(_))
            {
                return max_states_limit(&limits, subject, exec);
            }
            (product, Some(lower_product))
        }
        Ok((ProbBuild::ActivationFrontier { .. }, _)) => return not_yet(NOT_YET),
        Ok((ProbBuild::Undefined(path), monitor)) => {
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
        Err(error) => return build_refusal(error, subject, exec),
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    let Some(initial) = product.initial.first().map(|(_, _, initial)| *initial) else {
        return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
    };
    let untimed = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::EventPositionFalseExtension);
    let ordinary_untimed = !exec.evidence_mode().is_checked() && untimed;
    let ordinary_complete = ordinary_untimed && lower_product.is_none();
    let steps_or_reward_quantile = matches!(
        claim.form(),
        ProbForm::Quantile {
            measure: BoundedMeasure::Steps { .. } | BoundedMeasure::Accumulate { .. },
            ..
        }
    );
    let activation_unreachable = matches!(claim.form(), ProbForm::Quantile { .. })
        && !product.states.iter().any(|state| {
            matches!(
                state.accumulator.as_ref(),
                Some(
                    crate::exact_probabilistic::Accumulator::Steps {
                        activated: true,
                        ..
                    } | crate::exact_probabilistic::Accumulator::Reward {
                        activated: true,
                        ..
                    }
                )
            )
        });
    let dtmc = product.kind == ProductKind::Dtmc;
    let ordinary_timed_window = if !exec.evidence_mode().is_checked()
        && steps_or_reward_quantile
        && crate::exact_probabilistic::is_window_quantile(claim)
        && matches!(claim.scheduler(), ProbScheduler::Workload(_))
        && claim.fairness().is_empty()
        && !claim.activation().is_each()
        && lower_product.is_none()
        && single_initial(&product.initial).is_some()
        // A residual choice to continue or enter the digital idle tail
        // cannot change vacuity once the complete product has no activation.
        && (dtmc
            || (activation_unreachable
                && product
                    .edges
                    .iter()
                    .any(|edge| edge.choice == ProductAction::EnterIdleDelay)
                && product.edges.iter().all(|edge| {
                    matches!(
                        edge.choice,
                        ProductAction::Identity(_)
                            | ProductAction::UnitDelay
                            | ProductAction::EnterIdleDelay
                            | ProductAction::IdleDelay
                            | ProductAction::IdleObserve
                    )
                })))
    {
        match timed.as_ref().filter(|timed| !timed.carries_clocks()) {
            Some(timed) => match crate::exact_probabilistic::route::conditions(
                &system, timed, claim, exec,
            ) {
                Ok(conditions) => conditions.is_some_and(|conditions| {
                    conditions.delays == DelayClass::Given
                        && matches!(en5_admission(conditions), Admission::Digital)
                }),
                Err(error) => return build_refusal(ProductRefusal::expansion(error), subject, exec),
            },
            None => false,
        }
    } else {
        false
    };
    if activation_unreachable {
        if (ordinary_complete || ordinary_timed_window) && steps_or_reward_quantile {
            return ordinary::proof(fsl_replay::ProofBasis::Exhaustive, &system, exec);
        }
        let checker = match check_subject(&simulation, exec) {
            Some(Ok(checker)) => checker,
            Some(Err(error)) => {
                return build_refusal(ProductRefusal::admission(error), subject, exec)
            }
            None => return broken(),
        };
        let empty = ExactProbabilityCertificate { values: Vec::new() };
        let checked = (|| {
            let document = vacuous_measure_document(
                &system,
                claim,
                &item,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )?;
            let bytes = write_measure_probability_certificate(
                &document,
                accounting::document(accounting, document_limits),
                cancel,
            )?;
            checker.check_document_as(
                claims,
                &item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            )
        })();
        return checked_report_in(
            checked, empty, binding, None, subject, &system, cancel, exec,
        );
    }
    let terminal = match product
        .states
        .iter()
        .map(|state| {
            let control = state.monitor.ok_or(ProbabilityDocumentError::Malformed)?;
            let sums = state
                .accumulator
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            payoff
                .terminal(control, sums, exec.bounds(), exec.storage())
                .map_err(ProbabilityDocumentError::from)
        })
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(terminal) => terminal,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let objective = match optimization {
        ProbabilityObjective::Maximum => FhObjective::Max,
        _ => FhObjective::Min,
    };
    let mut lower_terminal = match terminal
        .iter()
        .map(|value| {
            value
                .as_ref()
                .map(|value| arithmetic::copy(exec, value))
                .transpose()
        })
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(values) => values,
        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
            return document_failure_at_claim(
                ProbabilityDocumentError::Stopped(record),
                subject,
                claim,
                exec,
            )
        }
        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
    };
    if lower_product.is_some() {
        let least = if kind == MeasurePayoffKind::Shifted {
            match &claim.form() {
                ProbForm::Quantile { q, .. } => match arithmetic::neg(exec, q) {
                    Ok(value) => value,
                    Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                        return document_failure_at_claim(
                            ProbabilityDocumentError::Stopped(record),
                            subject,
                            claim,
                            exec,
                        )
                    }
                    Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                },
                _ => return not_yet(NOT_YET),
            }
        } else {
            match arithmetic::from_integer(exec, &filament_exact::Integer::zero()) {
                Ok(value) => value,
                Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                    return document_failure_at_claim(
                        ProbabilityDocumentError::Stopped(record),
                        subject,
                        claim,
                        exec,
                    )
                }
                Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
            }
        };
        lower_terminal.push(Some(least));
    }
    let solve_product = lower_product.as_ref().unwrap_or(&product);
    let mut interval = None;
    let result = decide_measure_exact(
        solve_product,
        &lower_terminal,
        objective,
        accounting::rational_bits(accounting, limits.max_rational_bits),
        exec,
    );
    let (values, policy) = match result {
        Ok(FhResult::Exact { values, policy }) => (values, policy),
        Ok(FhResult::Bounds {
            lower,
            upper,
            precision_bits,
            policy,
        }) if lower_product.is_none()
            && matches!(
                kind,
                MeasurePayoffKind::Fraction | MeasurePayoffKind::Shifted
            ) =>
        {
            let values = match lower
                .iter()
                .map(|end| end.rational(exec))
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(values) => values,
                Err(error) => {
                    return document_failure_at_claim(
                        induction_failure(error, cancel),
                        subject,
                        claim,
                        exec,
                    )
                }
            };
            interval = Some((lower, upper, precision_bits));
            (values, policy)
        }
        Err(FhError::RationalBits { .. })
            if lower_product.is_none()
                && matches!(
                    kind,
                    MeasurePayoffKind::Fraction | MeasurePayoffKind::Shifted
                ) =>
        {
            let threshold = match (&claim.form(), kind) {
                (
                    ProbForm::MeanOfFraction {
                        bound: Bound::AtLeast(value) | Bound::AtMost(value),
                        ..
                    },
                    MeasurePayoffKind::Fraction,
                ) => match exec.copy(value) {
                    Ok(value) => value,
                    Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                        return document_failure_at_claim(
                            ProbabilityDocumentError::Stopped(record),
                            subject,
                            claim,
                            exec,
                        )
                    }
                    Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                },
                (ProbForm::Quantile { .. }, MeasurePayoffKind::Shifted) => {
                    match arithmetic::from_integer(exec, &filament_exact::Integer::zero()) {
                        Ok(value) => value,
                        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                            return document_failure_at_claim(
                                ProbabilityDocumentError::Stopped(record),
                                subject,
                                claim,
                                exec,
                            )
                        }
                        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                    }
                }
                _ => return not_yet(NOT_YET),
            };
            match backward_induction(
                solve_product,
                &lower_terminal,
                objective,
                &threshold,
                limits.max_rational_bits,
                limits.precision_bits,
                accounting::precision_bits(accounting, limits.max_precision_bits),
                exec,
            ) {
                Ok(FhResult::Bounds {
                    lower,
                    upper,
                    precision_bits,
                    policy,
                }) => {
                    let values = match lower
                        .iter()
                        .map(|end| end.rational(exec))
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(values) => values,
                        Err(error) => {
                            return document_failure_at_claim(
                                induction_failure(error, cancel),
                                subject,
                                claim,
                                exec,
                            )
                        }
                    };
                    interval = Some((lower, upper, precision_bits));
                    (values, policy)
                }
                Ok(FhResult::Exact { values, policy }) => (values, policy),
                Ok(FhResult::PrecisionBudget { .. }) => {
                    return settled(
                        ExactProbBuildIssue::Limit {
                            limit: ModelCheckLimit::ExactProbMaxPrecisionBits,
                            value: u64::from(limits.max_precision_bits),
                        },
                        subject,
                        exec,
                    );
                }
                Err(error) => {
                    return document_failure_at_claim(
                        induction_failure(error, cancel),
                        subject,
                        claim,
                        exec,
                    );
                }
            }
        }
        Err(error) => {
            return document_failure_at_claim(
                induction_failure(error, cancel),
                subject,
                claim,
                exec,
            );
        }
        Ok(_other) => {
            return broken();
        }
    };
    let values = values
        .into_iter()
        .take(product.states.len())
        .collect::<Vec<_>>();
    let mut policy = policy
        .into_iter()
        .take(product.states.len())
        .collect::<Vec<_>>();
    if ordinary_untimed
        && lower_product.is_some()
        && claim.fairness().is_empty()
        && product.initial.len() == 1
        && matches!(kind, MeasurePayoffKind::Event | MeasurePayoffKind::Shifted)
        && matches!(
            claim.form(),
            ProbForm::Probability {
                event: Event::Compare {
                    measure: BoundedMeasure::Steps { .. }
                        | BoundedMeasure::Accumulate {
                            timed_within: None, ..
                        },
                    ..
                },
                ..
            } | ProbForm::Quantile {
                measure: BoundedMeasure::Steps { .. }
                    | BoundedMeasure::Accumulate {
                        timed_within: None, ..
                    },
                ..
            }
        )
    {
        return match ordinary_partial_measure_basis(
            claim,
            &product,
            values,
            binding.as_ref(),
            optimization,
            &limits,
            exec,
        ) {
            Ok(Some(basis)) => ordinary::proof(basis, &system, exec),
            Ok(None) => max_states_limit(&limits, subject, exec),
            Err(report) => *report,
        };
    }
    let ordinary_exact = ordinary_complete && interval.is_none();
    let tight_activation = if untimed
        && lower_product.is_none()
        && interval.is_none()
        && steps_or_reward_quantile
        && kind == MeasurePayoffKind::Shifted
        && matches!(optimization, ProbabilityObjective::Maximum)
        && matches!(
            claim.form(),
            ProbForm::Quantile {
                threshold: Bound::AtLeast(_), ..
            }
        )
        && claim.fairness().is_empty()
        && product.initial.len() == 1
        && values
            .get(initial.index())
            .is_some_and(|value| value.is_zero())
        && tamper.is_none()
    {
        match select_tight_measure_activation(
            &product,
            initial,
            &lower_terminal,
            &values,
            &mut policy,
            exec,
        ) {
            Ok(activates) => Some(activates),
            Err(error) => {
                return document_failure_at_claim(
                    induction_failure(error, cancel),
                    subject,
                    claim,
                    exec,
                );
            }
        }
    } else {
        None
    };
    if ordinary_complete && claim.fairness().is_empty() {
        if let Some((lower, upper, precision_bits)) = &interval {
            let basis = ordinary_measure_interval_basis(
                claim,
                &product,
                (lower, upper, *precision_bits),
                binding.as_ref(),
                optimization,
                exec,
            );
            match basis {
                Ok(Some(basis)) => return ordinary::proof(basis, &system, exec),
                Ok(None) => {}
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            }
        }
    }
    let mut threshold_missed = false;
    let timed_ratio = ordinary_timed_window && dtmc && interval.is_none();
    if (ordinary_exact || timed_ratio)
        && steps_or_reward_quantile
        && kind == MeasurePayoffKind::Satisfied
    {
        let denominator = match activation_values(
            &system,
            claim,
            &product,
            objective,
            document_limits,
            cancel,
            exec,
            &mut storage,
        ) {
            Ok(values) => values,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        match ordinary_ratio_outcome(
            claim,
            &product,
            &values,
            &denominator,
            binding.as_ref(),
            document_limits.scalar_bits,
            exec,
        ) {
            Ok(RatioOutcome::Proved(basis)) => return ordinary::proof(basis, &system, exec),
            Ok(RatioOutcome::Missed) if ordinary_exact => threshold_missed = true,
            Ok(RatioOutcome::Missed | RatioOutcome::Unsettled) => {}
            Err(report) => return *report,
        }
    }
    if ordinary_exact
        && steps_or_reward_quantile
        && kind == MeasurePayoffKind::Shifted
        && product.initial.len() == 1
    {
        let ProbForm::Quantile { threshold, .. } = &claim.form() else {
            return broken();
        };
        let Some(value) = values.get(initial.index()) else {
            return broken();
        };
        let zero = match exec.zero() {
            Ok(zero) => zero,
            Err(Fail::Stopped(record)) => return stopped(&record),
            Err(Fail::Kernel(_)) => return broken(),
        };
        let ordering = match ordinary::compare(exec, value, &zero) {
            Ok(ordering) => ordering,
            Err(report) => return *report,
        };
        let holds = match threshold {
            Bound::AtLeast(_) if ordering.is_eq() => tight_activation.map(|activates| !activates),
            Bound::AtLeast(_) => Some(ordering.is_lt()),
            Bound::AtMost(_) => Some(!ordering.is_lt()),
        };
        threshold_missed = holds == Some(false);
        if holds == Some(true) {
            if !claim.fairness().is_empty() {
                if let Err(error) = super::fairness_records::admit_fair_profile(claim) {
                    return document_failure_at_claim(error, subject, claim, exec);
                }
            }
            let zero = match arithmetic::owned_copy(exec, &zero) {
                Ok(zero) => zero,
                Err(Fail::Stopped(record)) => return stopped(&record),
                Err(Fail::Kernel(_)) => return broken(),
            };
            let (bound, extremum) = match threshold {
                Bound::AtLeast(_) => (Bound::AtMost(zero), Extremum::Max),
                Bound::AtMost(_) => (Bound::AtLeast(zero), Extremum::Min),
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
    }
    if ordinary_exact && product.initial.len() == 1 {
        if let ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } =
            &claim.form()
        {
            let Some(value) = values.get(initial.index()) else {
                return broken();
            };
            match ordinary::holds(bound, value, exec) {
                Ok(true) => {
                    if !claim.fairness().is_empty() {
                        if let Err(error) = super::fairness_records::admit_fair_profile(claim) {
                            return document_failure_at_claim(error, subject, claim, exec);
                        }
                    }
                    let extremum = match optimization {
                        ProbabilityObjective::Minimum => Some(Extremum::Min),
                        ProbabilityObjective::Maximum => Some(Extremum::Max),
                        _ => None,
                    };
                    let values = values
                        .into_iter()
                        .map(ExtRational::Finite)
                        .collect::<Vec<_>>();
                    return match ordinary::product_value_basis(
                        &product,
                        &values,
                        binding.as_ref(),
                        bound,
                        extremum,
                        exec,
                    ) {
                        Ok(basis) => ordinary::proof(basis, &system, exec),
                        Err(report) => *report,
                    };
                }
                Ok(false) => {
                    threshold_missed = matches!(
                        claim.form(),
                        ProbForm::Probability {
                            event: Event::Compare {
                                measure: BoundedMeasure::Steps { .. }
                                    | BoundedMeasure::Accumulate {
                                        timed_within: None, ..
                                    },
                                ..
                            },
                            ..
                        }
                    );
                }
                Err(report) => return *report,
            }
        }
    }
    let native_refutation = threshold_missed
        && claim.fairness().is_empty()
        && tamper.is_none()
        && tamper_witness.is_none();
    let checker = if native_refutation {
        None
    } else {
        match check_subject(&simulation, exec) {
            Some(Ok(checker)) => Some(checker),
            Some(Err(error)) => return build_refusal(ProductRefusal::admission(error), subject, exec),
            None => return broken(),
        }
    };
    let key_limits = if native_refutation {
        ProbabilityDocumentLimits {
            bytes: filament_semantic_value::identity_limits::IdentityLimits::default().input_bytes,
            ..document_limits
        }
    } else {
        document_limits
    };
    for state in &mut product.states {
        let Some(control) = state.monitor else {
            return broken();
        };
        let Some(sums) = state.accumulator.as_ref() else {
            return broken();
        };
        // A timed product's state already carries its FR-920 key, written by
        // the one digital key type; no untimed measure key is written around it.
        if state.certificate_state.is_some() {
            continue;
        }
        let pending = state
            .pending
            .as_ref()
            .map(|pending| {
                let bytes = system
                    .pending_key_bytes_with_budget(
                        &pending.identity,
                        &pending.random,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &exec.ctx(),
                    )
                    .map_err(|error| candidate::key_refusal(&exec.ctx(), error))?;
                let mut admission = candidate::NativeProbabilityAdmission::new(exec);
                admission
                    .reserve(bytes.len())
                    .map_err(|_| admission.denied())?;
                Ok(bytes)
            })
            .transpose();
        let pending = match pending {
            Ok(pending) => pending,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        let key = match measure_product_key(
            reference,
            &state.model,
            control,
            sums,
            pending.as_deref(),
            reward.as_ref(),
            key_limits,
            exec,
        ) {
            Ok(key) => key,
            Err(ProbabilityDocumentError::Limit {
                limit: fsl_replay::ProbabilityDocumentLimit::Bytes,
                bound,
                ..
            }) if native_refutation => {
                return settled(
                    ExactProbBuildIssue::Limit {
                        limit: ModelCheckLimit::IdentityInputBytes,
                        value: bound,
                    },
                    subject,
                    exec,
                );
            }
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        state.certificate_state = Some(key);
    }
    let Some(checker) = checker else {
        return refute(
            &system,
            None,
            claim,
            &product,
            RefutationContext {
                policy: &policy,
                initial,
                binding: reference,
                limits: &limits,
                cancel,
                subject,
                tamper: None,
                storage,
            },
            exec,
            accounting,
        );
    };
    let rows =
        |values: &[crate::exact_probabilistic::Q]| -> Result<ExactProbabilityCertificate, ProbabilityDocumentError> {
            let mut rows = product
                .states
                .iter()
                .zip(values)
                .map(|(state, value)| {
                    Ok(ExactProbabilityValue {
                        state: state
                            .certificate_state
                            .clone()
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                        value: arithmetic::owned_copy(exec, value).map_err(arithmetic_error)?,
                    })
                })
                .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
            rows.sort_by(|a, b| a.state.cmp(&b.state));
            Ok(ExactProbabilityCertificate { values: rows })
        };
    let mut certificate = match rows(&values) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    if let Some(tamper) = tamper {
        tamper(&mut certificate);
    }
    if let Some((lower, upper, precision_bits)) = interval {
        if lower_product.is_some() {
            return not_yet(NOT_YET);
        }
        let bound = match claim_side_bound(claim.form(), exec) {
            Ok(Some(bound)) => bound,
            Ok(None) => return not_yet(NOT_YET),
            Err(error) => {
                return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
            }
        };
        return finish_measure_interval(FinishMeasureInterval {
            bound: &bound,
            system: &system,
            checker: &checker,
            claim,
            claims,
            item: &item,
            product: &product,
            kind,
            lower,
            upper,
            precision_bits,
            exact_limits: &limits,
            limits: document_limits,
            cancel,
            optimization,
            binding: binding.as_ref(),
            subject,
            exec,
            accounting,
        });
    }
    if lower_product.is_some() {
        // A partial product shows only a `lower`: the claim side of `>= θ`
        // and of a `<= c` quantile.
        let side = match claim_side_bound(claim.form(), exec) {
            Ok(side) => side,
            Err(error) => {
                return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
            }
        };
        if !matches!(side, Some(Bound::AtLeast(_))) {
            return max_states_limit(&limits, subject, exec);
        }
        let checked = (|| {
            let document = measure_document(
                &system,
                claim,
                &item,
                &product,
                &certificate,
                kind,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )?;
            let (document, members) =
                super::bound_members::measure_side(document, fsl_replay::SubsystemBoundKind::Lower);
            let bytes = fsl_replay::write_value_bounds_measure_certificate(
                &document,
                fsl_replay::SubsystemBoundKind::Lower,
                members,
                accounting::document(accounting, document_limits),
                cancel,
            )?;
            checker.check_document_as(
                claims,
                &item,
                &bytes,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            )
        })();
        let check = match checked {
            Ok(check) => check,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        // A prefix whose bound misses the threshold settles nothing (FR-196).
        if matches!(&check, ExactProbabilityCertificateCheck::Rejected(rejection)
            if rejection.rule == ProbabilityCertificateRule::ThresholdMissed)
        {
            return max_states_limit(&limits, subject, exec);
        }
        let ExactProbabilityCertificateCheck::Accepted(_) = &check else {
            return checked_report_in(
                Ok(check),
                certificate,
                binding,
                None,
                subject,
                &system,
                cancel,
                exec,
            );
        };
        let upper = (|| -> Result<_, ProbabilityDocumentError> {
            let value = if kind == MeasurePayoffKind::Shifted {
                let ProbForm::Quantile { q, .. } = &claim.form() else {
                    return Err(ProbabilityDocumentError::Malformed);
                };
                let one =
                    super::arithmetic::from_integer(exec, &filament_exact::Integer::from(1_u64))
                        .map_err(arithmetic_error)?;
                super::arithmetic::sub(exec, &one, q).map_err(arithmetic_error)?
            } else {
                super::arithmetic::from_integer(exec, &filament_exact::Integer::from(1_u64))
                    .map_err(arithmetic_error)?
            };
            let value = super::arithmetic::owned_copy(exec, &value).map_err(arithmetic_error)?;
            fsl_replay::ExactRational::new(value, exec.bounds(), exec.storage())
                .map(fsl_replay::ExactBound::Finite)
                .map_err(|stop| ProbabilityDocumentError::Kernel(Box::new(stop)))
        })();
        let upper = match upper {
            Ok(upper) => upper,
            Err(error) => return document_failure_at_claim(error, subject, claim, exec),
        };
        let binding = binding.map(|bound| bound.reference);
        let extremum = match optimization {
            ProbabilityObjective::Maximum => Some(Extremum::Max),
            ProbabilityObjective::Minimum => Some(Extremum::Min),
            _ => None,
        };
        return proof_output(
            EngineReport::Exact(Box::new(ExactReport::ProvedPartialBounds {
                backend_basis: None,
                claim: check,
                upper,
                // The values are exact; FSpec's method still states the
                // run's positive starting precision.
                method: fsl_replay::BoundsMethod::BackwardInduction {
                    precision_bits: limits.precision_bits,
                },
                extremum,
                binding,
                certificate,
            })),
            &system,
            exec,
        );
    }
    let checked = (|| {
        let numerator = measure_document(
            &system,
            claim,
            &item,
            &product,
            &certificate,
            kind,
            accounting::document(accounting, document_limits),
            cancel,
            exec,
        )?;
        let document = if kind == MeasurePayoffKind::Satisfied {
            let denominator = activation_values(
                &system,
                claim,
                &product,
                objective,
                document_limits,
                cancel,
                exec,
                &mut storage,
            )?;
            let denominator = measure_document(
                &system,
                claim,
                &item,
                &product,
                &rows(&denominator)?,
                MeasurePayoffKind::Activated,
                accounting::document(accounting, document_limits),
                cancel,
                exec,
            )?;
            conditional_measure_probability_certificate(
                numerator,
                denominator,
                document_limits,
                cancel,
            )?
        } else {
            numerator
        };
        let bytes = write_measure_probability_certificate(
            &document,
            accounting::document(accounting, document_limits),
            cancel,
        )?;
        checker.check_document_as(
            claims,
            &item,
            &bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        )
    })();
    let failed_bound = matches!(&checked, Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) if rejection.rule == ProbabilityCertificateRule::ThresholdMissed || matches!(&claim.form(),ProbForm::Quantile { threshold:Bound::AtLeast(_),.. }) && values.get(initial.index()).is_some_and(|value| value.is_zero()));
    if failed_bound && tamper.is_none() {
        if matches!(claim.form(), ProbForm::MeanOfFraction { .. }) {
            return refute_mean(
                &system,
                &checker,
                claim,
                &product,
                &policy,
                initial,
                reference,
                &certificate,
                &limits,
                cancel,
                subject,
                tamper_witness,
                exec,
                accounting,
            );
        }
        return refute(
            &system,
            Some(&checker),
            claim,
            &product,
            RefutationContext {
                policy: &policy,
                initial,
                binding: reference,
                limits: &limits,
                cancel,
                subject,
                tamper: tamper_witness,
                storage,
            },
            exec,
            accounting,
        );
    }
    let extremum = match optimization {
        ProbabilityObjective::Minimum => Some(Extremum::Min),
        ProbabilityObjective::Maximum => Some(Extremum::Max),
        ProbabilityObjective::Workload
        | ProbabilityObjective::WorkloadMinimum
        | ProbabilityObjective::WorkloadMaximum => None,
    };
    checked_report_in(
        checked,
        certificate,
        binding,
        extremum,
        subject,
        &system,
        cancel,
        exec,
    )
}

/// Read the complete backward-induction enclosure at its admitted root.
/// A strict shifted quantile needs an upper endpoint strictly below zero.
#[implements("FR-1042-AC-31", "FR-1043-AC-5", "FR-203-AC-24")]
fn ordinary_measure_interval_basis(
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    (lower, upper, precision_bits): (&[Dyadic], &[Dyadic], u32),
    binding: Option<&fsl_replay::ClaimBinding>,
    optimization: ProbabilityObjective,
    exec: &ItemExec<'_>,
) -> Result<Option<fsl_replay::ProofBasis>, ProbabilityDocumentError> {
    let Some((initial, instance, root)) = single_initial(&product.initial) else {
        return Ok(None);
    };
    if *initial != 0
        || lower.len() != product.states.len()
        || upper.len() != product.states.len()
        || instance.as_ref() != binding.map(|binding| &binding.instance)
        || product
            .states
            .get(root.index())
            .is_none_or(|key| key.binding != *instance || key.activation_binding.is_some())
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let lower = lower[root.index()]
        .rational(exec)
        .map_err(|error| induction_failure(error, exec.cancel()))?;
    let upper = upper[root.index()]
        .rational(exec)
        .map_err(|error| induction_failure(error, exec.cancel()))?;
    if exec.cmp(&lower, &upper).map_err(arithmetic_error)?.is_gt() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let holds = match &claim.form() {
        ProbForm::MeanOfFraction {
            bound: Bound::AtLeast(threshold),
            ..
        } => !exec
            .cmp(&lower, threshold)
            .map_err(arithmetic_error)?
            .is_lt(),
        ProbForm::MeanOfFraction {
            bound: Bound::AtMost(threshold),
            ..
        } => !exec
            .cmp(&upper, threshold)
            .map_err(arithmetic_error)?
            .is_gt(),
        ProbForm::Quantile {
            threshold: Bound::AtLeast(_),
            ..
        } => upper.numerator().is_negative(),
        ProbForm::Quantile {
            threshold: Bound::AtMost(_),
            ..
        } => !lower.numerator().is_negative(),
        _ => return Ok(None),
    };
    if !holds {
        return Ok(None);
    }
    let retain = |value: &Rational| {
        let value = arithmetic::owned_copy(exec, value).map_err(arithmetic_error)?;
        exec.kernel(fsl_replay::ExactRational::new(
            value,
            exec.bounds(),
            exec.storage(),
        ))
        .map_err(arithmetic_error)
    };
    let extremum = match optimization {
        ProbabilityObjective::Minimum => Some(Extremum::Min),
        ProbabilityObjective::Maximum => Some(Extremum::Max),
        _ => None,
    };
    let upper_bound = || retain(&upper).map(fsl_replay::ExactBound::Finite);
    let entry = fsl_replay::ExactEntry {
        initial: *initial,
        binding: binding.map(|binding| binding.reference.clone()),
        instance: None,
        value: fsl_replay::ExactOrBounds::Bounds {
            lower: retain(&lower)?,
            upper: upper_bound()?,
        },
        extremum,
    };
    Ok(Some(fsl_replay::ProofBasis::ValueBounds {
        lower: retain(&lower)?,
        upper: upper_bound()?,
        method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
        exploration: fsl_replay::BoundsExploration::Complete,
        entries: vec![entry],
        reductions: Vec::new(),
    }))
}

/// The lower completion retained each omitted edge's mass at the least
/// possible payoff. This proves a lower claim once its initial value holds.
#[implements("FR-1042-AC-11", "FSpec-FR-411-AC-8")]
fn ordinary_partial_measure_basis(
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    values: Vec<crate::exact_probabilistic::Q>,
    binding: Option<&fsl_replay::ClaimBinding>,
    optimization: ProbabilityObjective,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    exec: &ItemExec<'_>,
) -> Step<Option<fsl_replay::ProofBasis>> {
    let held = match &claim.form() {
        ProbForm::Probability {
            bound: Bound::AtLeast(value),
            ..
        } => arithmetic::owned_copy(exec, value),
        ProbForm::Quantile {
            threshold: Bound::AtMost(_),
            ..
        } => arithmetic::from_integer(exec, &filament_exact::Integer::zero())
            .and_then(|zero| arithmetic::owned_copy(exec, &zero)),
        _ => return Ok(None),
    };
    let bound = Bound::AtLeast(held.map_err(|failure| match failure {
        Fail::Stopped(record) => Box::new(stopped(&record)),
        Fail::Kernel(_) => Box::new(broken()),
    })?);
    let Some((_, _, state)) = single_initial(&product.initial) else {
        return stop(broken());
    };
    let Some(value) = values.get(state.index()) else {
        return stop(broken());
    };
    if !ordinary::holds(&bound, value, exec)? {
        return Ok(None);
    }
    let upper = exec
        .one()
        .and_then(|one| match &claim.form() {
            ProbForm::Quantile { q, .. } => exec.sub(&one, q),
            _ => Ok(one),
        })
        .map_err(|failure| match failure {
            Fail::Stopped(record) => Box::new(stopped(&record)),
            Fail::Kernel(_) => Box::new(broken()),
        })?;
    let extremum = match optimization {
        ProbabilityObjective::Minimum => Some(Extremum::Min),
        ProbabilityObjective::Maximum => Some(Extremum::Max),
        _ => None,
    };
    let values = values
        .into_iter()
        .map(ExtRational::Finite)
        .collect::<Vec<_>>();
    let basis = ordinary::product_value_basis(product, &values, binding, &bound, extremum, exec)?;
    let method = fsl_replay::BoundsMethod::BackwardInduction {
        precision_bits: limits.precision_bits,
    };
    ordinary::partial_lower_basis(basis, method, Some(&upper), exec).map(Some)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-12", "FR-1043-AC-1")]
fn activation_values<'a>(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    objective: FhObjective,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &'a ItemExec<'a>,
    storage: &mut u64,
) -> Result<Vec<crate::exact_probabilistic::Q>, ProbabilityDocumentError> {
    let activated = measure_objective(
        system,
        claim,
        MeasurePayoffKind::Activated,
        limits,
        cancel,
        exec,
        storage,
    )?
    .payoff;
    let terminal = product
        .states
        .iter()
        .map(|state| {
            let control = state.monitor.ok_or(ProbabilityDocumentError::Malformed)?;
            let sums = state
                .accumulator
                .as_ref()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            activated
                .terminal(control, sums, exec.bounds(), exec.storage())?
                .as_ref()
                .map(|value| exec.copy(value))
                .transpose()
                .map_err(arithmetic_error)
        })
        .collect::<Result<Vec<_>, _>>()?;
    match decide_measure_exact(product, &terminal, objective, limits.scalar_bits, exec)
        .map_err(|error| induction_failure(error, cancel))?
    {
        FhResult::Exact { values, .. } => Ok(values),
        _ => Err(ProbabilityDocumentError::Malformed),
    }
}

enum RatioOutcome {
    Proved(fsl_replay::ProofBasis),
    Missed,
    Unsettled,
}

#[implements("FR-203-AC-12", "FR-203-AC-42", "FR-1043-AC-1", "FR-1043-AC-4")]
fn ordinary_ratio_outcome(
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    numerator: &[crate::exact_probabilistic::Q],
    denominator: &[crate::exact_probabilistic::Q],
    binding: Option<&fsl_replay::ClaimBinding>,
    scalar_bits: u64,
    exec: &ItemExec<'_>,
) -> Step<RatioOutcome> {
    let ProbForm::Quantile { threshold, q, .. } = &claim.form() else {
        return stop(broken());
    };
    if numerator.len() != product.states.len() || denominator.len() != product.states.len() {
        return stop(broken());
    }
    if product.kind != crate::exact_probabilistic::ProductKind::Dtmc {
        return Ok(RatioOutcome::Unsettled);
    }
    let strict_upper = matches!(threshold, Bound::AtLeast(_));
    let mut entries = Vec::with_capacity(product.initial.len());
    let mut worst: Option<crate::exact_probabilistic::Q> = None;
    for (position, (initial, instance, state)) in product.initial.iter().enumerate() {
        if usize::try_from(*initial).ok() != Some(position)
            || instance.as_ref() != binding.map(|binding| &binding.instance)
            || product
                .states
                .get(state.index())
                .is_none_or(|key| key.binding != *instance)
        {
            return stop(broken());
        }
        let numerator = &numerator[state.index()];
        let denominator = &denominator[state.index()];
        if numerator.numerator().is_negative()
            || denominator.numerator().is_negative()
            || ordinary::compare(exec, numerator, denominator)?.is_gt()
        {
            return stop(broken());
        }
        if denominator.is_zero() {
            if !numerator.is_zero() {
                return stop(broken());
            }
            continue;
        }
        let value = match exec.div(numerator, denominator) {
            Ok(Some(value)) => value,
            Ok(None) | Err(Fail::Kernel(_)) => return stop(broken()),
            Err(Fail::Stopped(record)) => return stop(stopped(&record)),
        };
        if value
            .numerator()
            .magnitude_bits()
            .max(value.denominator().magnitude_bits())
            > scalar_bits
        {
            return Ok(RatioOutcome::Unsettled);
        }
        let ordering = ordinary::compare(exec, &value, q)?;
        if (strict_upper && !ordering.is_lt()) || (!strict_upper && ordering.is_lt()) {
            // Finite-measure replay authenticates one original initial and
            // a strict refutation requires positive counted violation mass.
            if product.initial.len() == 1 && (!strict_upper || !numerator.is_zero()) {
                return Ok(RatioOutcome::Missed);
            }
            return Ok(RatioOutcome::Unsettled);
        }
        let replace = match worst.as_ref() {
            Some(previous) => {
                let ordering = ordinary::compare(exec, &value, previous)?;
                if strict_upper {
                    ordering.is_gt()
                } else {
                    ordering.is_lt()
                }
            }
            None => true,
        };
        entries.push(fsl_replay::ExactEntry {
            initial: *initial,
            binding: binding.map(|binding| binding.reference.clone()),
            instance: None,
            value: fsl_replay::ExactOrBounds::Exact {
                value: ordinary::rational(&value, exec)?,
            },
            extremum: None,
        });
        if replace {
            worst = Some(value);
        }
    }
    let Some(value) = worst else {
        return Ok(RatioOutcome::Unsettled);
    };
    Ok(RatioOutcome::Proved(fsl_replay::ProofBasis::ExactValue {
        value: ordinary::rational(&value, exec)?,
        entries,
        reductions: Vec::new(),
    }))
}

fn measure_payoff_kind(claim: fsl_replay::ClaimRef<'_>) -> Option<MeasurePayoffKind> {
    match &claim.form() {
        ProbForm::Probability {
            event: Event::Compare { .. },
            ..
        } => Some(MeasurePayoffKind::Event),
        ProbForm::MeanOfFraction { .. } => Some(MeasurePayoffKind::Fraction),
        ProbForm::Quantile { .. } if matches!(claim.scheduler(), ProbScheduler::Workload(_)) => {
            Some(MeasurePayoffKind::Satisfied)
        }
        ProbForm::Quantile { .. } => Some(MeasurePayoffKind::Shifted),
        _ => None,
    }
}
/// FR-1042 "Pairing, side and results": the direction in which the documents
/// of `form`'s base meet the claim. A quantile compares its shifted payoff the
/// other way round, `lower` for `<= c`.
fn claim_side_bound(
    form: &ProbForm,
    exec: &ItemExec<'_>,
) -> Result<Option<Bound>, crate::exact_probabilistic::Fail> {
    match form {
        ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => {
            let bound = match bound {
                Bound::AtMost(value) => Bound::AtMost(super::arithmetic::owned_copy(exec, value)?),
                Bound::AtLeast(value) => {
                    Bound::AtLeast(super::arithmetic::owned_copy(exec, value)?)
                }
            };
            Ok(Some(bound))
        }
        ProbForm::Quantile { threshold, .. } => Ok(Some(match threshold {
            Bound::AtMost(value) => Bound::AtLeast(super::arithmetic::owned_copy(exec, value)?),
            Bound::AtLeast(value) => Bound::AtMost(super::arithmetic::owned_copy(exec, value)?),
        })),
        _ => Ok(None),
    }
}

struct FinishMeasureInterval<'a, 'model, 'e> {
    bound: &'a Bound,
    system: &'a ModelSystem<'model>,
    checker: &'a ProbabilityCheckSubject<'model>,
    claim: fsl_replay::ClaimRef<'a>,
    claims: &'a [filament_checked::model::probabilistic::CheckedProbabilisticClaim],
    item: &'a fsl_package_base::ObligationIdentity,
    product: &'a ProbProduct,
    kind: MeasurePayoffKind,
    lower: Vec<Dyadic>,
    upper: Vec<Dyadic>,
    precision_bits: u32,
    exact_limits: &'a crate::exact_probabilistic::ExactProbLimits,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    optimization: ProbabilityObjective,
    binding: Option<&'a fsl_replay::ClaimBinding>,
    subject: SubjectLimits<'model>,
    exec: &'e ItemExec<'e>,
    accounting: &'a mut accounting::Capture,
}

#[implements("FR-1042-AC-31")]
#[implements("FR-621-AC-37")]
fn finish_measure_interval(request: FinishMeasureInterval<'_, '_, '_>) -> EngineReport {
    let FinishMeasureInterval {
        bound,
        system,
        checker,
        claim,
        claims,
        item,
        product,
        kind,
        lower,
        upper,
        precision_bits,
        exact_limits,
        limits,
        cancel,
        optimization,
        binding,
        subject,
        exec,
        accounting,
    } = request;
    let interval_limits = ProbabilityDocumentLimits::for_interval(exact_limits);
    let certificate = |ends: Vec<Dyadic>| {
        let mut values = product
            .states
            .iter()
            .zip(ends)
            .map(|(state, value)| {
                let rational = value
                    .rational(exec)
                    .map_err(|error| induction_failure(error, cancel))?;
                Ok(ExactProbabilityValue {
                    state: state
                        .certificate_state
                        .clone()
                        .ok_or(ProbabilityDocumentError::Malformed)?,
                    value: super::arithmetic::owned_copy(exec, &rational)
                        .map_err(arithmetic_error)?,
                })
            })
            .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
        values.sort_by(|left, right| left.state.cmp(&right.state));
        Ok::<_, ProbabilityDocumentError>(ExactProbabilityCertificate { values })
    };
    let lower_certificate = match certificate(lower) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let upper_certificate = match certificate(upper) {
        Ok(certificate) => certificate,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let mut check = |certificate: &ExactProbabilityCertificate,
                     side: fsl_replay::SubsystemBoundKind| {
        let document = measure_document(
            system,
            claim,
            item,
            product,
            certificate,
            kind,
            accounting::document(accounting, interval_limits),
            cancel,
            exec,
        )?;
        let (document, members) = super::bound_members::measure_side(document, side);
        let bytes = fsl_replay::write_value_bounds_measure_certificate(
            &document,
            side,
            members,
            accounting::document(accounting, interval_limits),
            cancel,
        )?;
        checker.check_document_as(
            claims,
            item,
            &bytes,
            interval_role(side, bound),
            accounting::document(accounting, interval_limits),
            cancel,
        )
    };
    let checked = (
        check(&lower_certificate, fsl_replay::SubsystemBoundKind::Lower),
        check(&upper_certificate, fsl_replay::SubsystemBoundKind::Upper),
    );
    let (lower_check, upper_check) = match checked {
        (Ok(lower), Ok(upper)) => (lower, upper),
        (Err(error), _) | (_, Err(error)) => {
            return document_failure_at_claim(error, subject, claim, exec);
        }
    };
    let claim_check = match bound {
        Bound::AtLeast(_) => &lower_check,
        Bound::AtMost(_) => &upper_check,
    };
    if matches!(
        claim_check,
        fsl_replay::ExactProbabilityCertificateCheck::Rejected(rejection)
            if rejection.rule == ProbabilityCertificateRule::ThresholdMissed
    ) {
        return settled(
            ExactProbBuildIssue::Limit {
                limit: ModelCheckLimit::ExactProbMaxRationalBits,
                value: exact_limits.max_rational_bits,
            },
            subject,
            exec,
        );
    }
    let extremum = match optimization {
        ProbabilityObjective::Maximum => Some(Extremum::Max),
        ProbabilityObjective::Minimum => Some(Extremum::Min),
        _ => None,
    };
    finish_interval(
        IntervalSettlement {
            bound,
            limits: exact_limits,
            claim,
            lower: Ok((lower_certificate, lower_check)),
            upper: Ok((upper_certificate, upper_check)),
            binding,
            extremum,
            method: fsl_replay::BoundsMethod::BackwardInduction { precision_bits },
        },
        subject,
        system,
        cancel,
        exec,
    )
    .unwrap_or_else(|rejected| *rejected)
}

struct RefutationContext<'a> {
    policy: &'a [Option<usize>],
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&'a ObjectReference>,
    limits: &'a crate::exact_probabilistic::ExactProbLimits,
    cancel: &'a Cancel,
    subject: SubjectLimits<'a>,
    tamper: Option<&'a dyn Fn(&mut ProbabilisticCounterexample)>,
    storage: u64,
}

#[implements("FR-621-AC-37", "FR-203-AC-42", "FR-1043-AC-2", "FR-1043-AC-3")]
#[implements("FR-1043-AC-1", "FR-1043-AC-4")]
fn refute<'item>(
    system: &ModelSystem<'_>,
    checker: Option<&ProbabilityCheckSubject<'_>>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    context: RefutationContext<'_>,
    exec: &'item ItemExec<'item>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let RefutationContext {
        policy,
        initial,
        binding,
        limits,
        cancel,
        subject,
        tamper,
        mut storage,
    } = context;
    use crate::exact_probabilistic::{
        produce_quantile_witness, produce_witness, WitnessError, WitnessScope,
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let kind = if matches!(claim.form(), ProbForm::Quantile { .. }) {
        MeasurePayoffKind::Satisfied
    } else {
        MeasurePayoffKind::Event
    };
    let payoff = match measure_objective(
        system,
        claim,
        kind,
        document_limits,
        cancel,
        exec,
        &mut storage,
    ) {
        Ok(selected) => selected.payoff,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let terminal = match product
        .states
        .iter()
        .map(|state| {
            payoff
                .terminal(
                    state.monitor.ok_or(ProbabilityDocumentError::Malformed)?,
                    state
                        .accumulator
                        .as_ref()
                        .ok_or(ProbabilityDocumentError::Malformed)?,
                    exec.bounds(),
                    exec.storage(),
                )
                .map_err(ProbabilityDocumentError::from)
        })
        .collect::<Result<Vec<_>, _>>()
    {
        Ok(terminal) => terminal,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let scope = match claim.scheduler() {
        ProbScheduler::Every => WitnessScope::EveryScheduler,
        ProbScheduler::Workload(_) => WitnessScope::Workload,
    };
    let produced = match &claim.form() {
        ProbForm::Quantile { q, threshold, .. } => {
            let strict = matches!(threshold, Bound::AtLeast(_));
            let never = product
                .states
                .iter()
                .map(|state| {
                    matches!(
                        state.accumulator,
                        Some(
                            fsl_eval::probabilistic::Accumulator::Steps {
                                activated: false,
                                ..
                            } | fsl_eval::probabilistic::Accumulator::Reward {
                                activated: false,
                                ..
                            }
                        )
                    ) && state
                        .monitor
                        .is_some_and(fsl_eval::probabilistic::MonitorState::is_decided)
                })
                .collect::<Vec<_>>();
            let one = match super::arithmetic::from_integer(
                exec,
                &filament_exact::Integer::from(1_u64),
            ) {
                Ok(value) => value,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            let zero = match super::arithmetic::from_integer(exec, &filament_exact::Integer::zero())
            {
                Ok(value) => value,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            let accepting = terminal
                .iter()
                .enumerate()
                .map(
                    |(i, value)| -> Result<bool, crate::exact_probabilistic::Fail> {
                        if never[i] {
                            return Ok(true);
                        }
                        let Some(value) = value.as_ref() else {
                            return Ok(false);
                        };
                        let target = if strict { &one } else { &zero };
                        Ok(super::arithmetic::compare(exec, value, target)?
                            == std::cmp::Ordering::Equal)
                    },
                )
                .collect::<Result<Vec<_>, _>>();
            let accepting = match accepting {
                Ok(accepting) => accepting,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            produce_quantile_witness(
                product, policy, scope, initial, &accepting, &never, q, strict, limits, exec,
            )
        }
        ProbForm::Probability { bound, .. } => {
            let one = match super::arithmetic::from_integer(
                exec,
                &filament_exact::Integer::from(1_u64),
            ) {
                Ok(value) => value,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            let zero = match super::arithmetic::from_integer(exec, &filament_exact::Integer::zero())
            {
                Ok(value) => value,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            let accepting = terminal
                .iter()
                .map(|value| -> Result<bool, crate::exact_probabilistic::Fail> {
                    let Some(value) = value.as_ref() else {
                        return Ok(false);
                    };
                    let target = match bound {
                        Bound::AtLeast(_) => &zero,
                        Bound::AtMost(_) => &one,
                    };
                    Ok(super::arithmetic::compare(exec, value, target)?
                        == std::cmp::Ordering::Equal)
                })
                .collect::<Result<Vec<_>, _>>();
            let accepting = match accepting {
                Ok(accepting) => accepting,
                Err(error) => {
                    return document_failure_at_claim(arithmetic_error(error), subject, claim, exec)
                }
            };
            let past = match bound {
                Bound::AtLeast(value) => {
                    let one = match super::arithmetic::from_integer(
                        exec,
                        &filament_exact::Integer::from(1_u64),
                    ) {
                        Ok(one) => one,
                        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                            return document_failure_at_claim(
                                ProbabilityDocumentError::Stopped(record),
                                subject,
                                claim,
                                exec,
                            )
                        }
                        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                    };
                    match super::arithmetic::sub(exec, &one, value) {
                        Ok(past) => past,
                        Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                            return document_failure_at_claim(
                                ProbabilityDocumentError::Stopped(record),
                                subject,
                                claim,
                                exec,
                            )
                        }
                        Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                    }
                }
                Bound::AtMost(value) => match super::arithmetic::copy(exec, value) {
                    Ok(value) => value,
                    Err(crate::exact_probabilistic::Fail::Stopped(record)) => {
                        return document_failure_at_claim(
                            ProbabilityDocumentError::Stopped(record),
                            subject,
                            claim,
                            exec,
                        )
                    }
                    Err(crate::exact_probabilistic::Fail::Kernel(_)) => return broken(),
                },
            };
            produce_witness(
                product, policy, scope, initial, &accepting, &past, limits, exec,
            )
        }
        _ => return not_yet(NOT_YET),
    };
    let produced = match produced {
        Ok(produced) => produced,
        Err(WitnessError::Limit { limit, value }) => {
            return settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec);
        }
        Err(WitnessError::Stopped(record)) => return stopped(&record.0),
        Err(_) => return broken(),
    };
    let produced = match require_witness(produced) {
        Ok(produced) => produced,
        Err(report) => return *report,
    };
    replay_produced_witness(
        ReplayProducedWitness {
            system,
            checker,
            claim,
            product,
            produced,
            initial,
            binding,
            monitor: None,
            limits,
            cancel,
            subject,
            tamper,
            producer_storage: storage,
            accounting,
            phases: None,
        },
        exec,
    )
}

fn arithmetic_error(error: crate::exact_probabilistic::Fail) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(_) => ProbabilityDocumentError::Malformed,
    }
}

fn induction_failure(error: FhError, cancel: &Cancel) -> ProbabilityDocumentError {
    if let Some(cause) = cancel.tripped() {
        return ProbabilityDocumentError::Cancelled(cause);
    }
    match error {
        FhError::Stopped(record) => ProbabilityDocumentError::Stopped(record.0),
        FhError::RationalBits { bound, actual } => ProbabilityDocumentError::Limit {
            limit: fsl_replay::ProbabilityDocumentLimit::RationalBits,
            bound,
            actual,
        },
        error => match error {
            FhError::Cycle => ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle),
            FhError::InvalidState
            | FhError::MissingAction
            | FhError::InvalidProbability
            | FhError::InvalidPrecision
            | FhError::PolicyIterationLimit
            | FhError::MaxWorkingBytes => ProbabilityDocumentError::Malformed,
            FhError::RationalBits { .. } | FhError::Stopped(_) => unreachable!(),
        },
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-940-AC-39")]
#[implements("FR-621-AC-37")]
fn refute_mean<'item>(
    system: &ModelSystem<'_>,
    checker: &ProbabilityCheckSubject<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    product: &ProbProduct,
    policy: &[Option<usize>],
    initial: crate::exact_probabilistic::ProbStateId,
    binding: Option<&ObjectReference>,
    certificate: &ExactProbabilityCertificate,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    cancel: &Cancel,
    subject: SubjectLimits<'_>,
    tamper: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    exec: &'item ItemExec<'item>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(_) => return broken(),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let document = match measure_document(
        system,
        claim,
        &item,
        product,
        certificate,
        MeasurePayoffKind::Fraction,
        accounting::document(accounting, document_limits),
        cancel,
        exec,
    ) {
        Ok(document) => document,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let subsystem = match fsl_replay::subsystem_from_measure_document(
        &document,
        accounting::document(accounting, document_limits),
        cancel,
    ) {
        Ok(subsystem) => subsystem,
        Err(error) => return document_failure_at_claim(error, subject, claim, exec),
    };
    let key_of = |state: &crate::exact_probabilistic::ProbKey| {
        state
            .certificate_state
            .clone()
            .ok_or(ProbabilityDocumentError::Malformed)
    };
    let mut scheduler = Vec::new();
    if matches!(claim.scheduler(), ProbScheduler::Every) {
        for state in product.ids() {
            let action =
                match crate::exact_probabilistic::policy_action(product, state, policy, exec) {
                    Ok(Some(action)) => action,
                    Ok(None) => continue,
                    Err(crate::exact_probabilistic::WitnessError::Limit { limit, value }) => {
                        return settled(ExactProbBuildIssue::Limit { limit, value }, subject, exec)
                    }
                    Err(_) => return broken(),
                };
            let Some(node) = product.states.get(state.index()) else {
                return broken();
            };
            let key = match key_of(node) {
                Ok(key) => key,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            let action = match canonical_action(system, product, &action, exec, &key_of) {
                Ok(action) => action,
                Err(error) => return document_failure_at_claim(error, subject, claim, exec),
            };
            scheduler.push((key, action));
        }
    }
    scheduler.sort_by(|a, b| a.0.cmp(&b.0));
    let initials = match system.try_initial(&mut *exec.ctx_mut()) {
        Ok(initials) => initials,
        Err(stop) => {
            return EngineReport::Refused(crate::analyze::items::native_construction(stop))
        }
    };
    let Some(first) = single_initial(initials.as_slice()) else {
        return not_yet(NOT_YET);
    };
    let initial_key = match product
        .states
        .get(initial.index())
        .and_then(|state| state.certificate_state.clone())
    {
        Some(key) => key,
        None => return broken(),
    };
    let mut witness = ProbabilisticCounterexample {
        item: item.clone(),
        binding: binding.cloned(),
        instance: None,
        initial: first.clone(),
        initial_key,
        scheduler: scheduler
            .into_iter()
            .map(|(key, action)| {
                (
                    key,
                    fsl_replay::ProbabilisticSchedulerChoice::Deterministic(action),
                )
            })
            .collect(),
        paths: Vec::new(),
        subsystem: Some(Box::new(subsystem)),
    };
    if let Some(tamper) = tamper {
        tamper(&mut witness);
    }
    match checker.replay_witness(
        &item,
        &witness,
        accounting::replay(accounting, limits),
        cancel,
    ) {
        Ok(ProbabilityWitnessReplay::Reproduced(token)) => {
            let mut spelled = Vec::new();
            for (key, action) in &token.evidence().scheduler {
                let fsl_replay::ProbabilisticSchedulerChoice::Deterministic(
                    fsl_replay::ProductAction::Identity(schedule),
                ) = action
                else {
                    continue;
                };
                let Some(state) = product.ids().find(|state| {
                    product
                        .states
                        .get(state.index())
                        .and_then(|state| state.certificate_state.as_ref())
                        == Some(key)
                }) else {
                    return broken();
                };
                let identity = product.outgoing(state).iter().find_map(|edge| {
                    let crate::exact_probabilistic::ProductAction::Identity(identity) =
                        &edge.choice
                    else {
                        return None;
                    };
                    (fsl_replay::Schedule::of(system, identity).as_ref() == Ok(schedule))
                        .then_some(identity)
                });
                let Some(identity) = identity else {
                    return broken();
                };
                let identity = match system.clone_scheduled_identity_within(
                    identity,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    exec.bounds(),
                    exec.storage(),
                ) {
                    Ok(identity) => identity,
                    Err(error) => {
                        return document_failure_at_claim(
                            candidate::key_refusal(&exec.ctx(), error),
                            subject,
                            claim,
                            exec,
                        )
                    }
                };
                spelled.push((
                    fsl_eval::simulation::StateKey::from_canonical_bytes(key.as_bytes().to_vec()),
                    identity,
                ));
            }
            let bound = match fsl_replay::shared_wire::ProbabilisticBound::of_claim(
                claim.form(),
                exec.bounds(),
                exec.storage(),
            ) {
                Ok(Some(bound)) => bound,
                Ok(None) => return broken(),
                Err(stop) => {
                    return document_failure_at_claim(
                        ProbabilityDocumentError::Kernel(Box::new(stop)),
                        subject,
                        claim,
                        exec,
                    )
                }
            };
            let wire = fsl_replay::probabilistic_wire(
                token.evidence(),
                &bound,
                &claim_subject::value_schema(system.input()),
                &|state| {
                    system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                            &exec.ctx(),
                        )
                        .ok()
                        .map(|(_, key)| key)
                },
                &spelled,
            );
            super::refuted_output(token, wire, system, cancel, exec)
        }
        Ok(ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(error) => undefined::failure(error, subject, limits, Some(claim), exec),
    }
}
