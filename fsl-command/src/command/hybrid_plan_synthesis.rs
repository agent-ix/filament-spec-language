// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-819: source-derived hybrid models for native plan proofs.

use filament_checked::model::capability::Capability;
use filament_exact::{CancelCause, Integer, Outcome, Rational, RationalArithmetic};
use fsl_analyze::analyze::document::{ItemSelection, SettledRun, SubjectSelection};
use fsl_analyze::hybrid_plan_adapter as adapter;
use fsl_analyze::hybrid_plan_rendering::{self as rendering, ScheduledTransition};
use fsl_forms::HybridForm;
use fsl_semantics::check::{CheckedHybridSynthesis, HybridPlanGoal};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::path::Path;
use std::time::{Duration, Instant};

struct GeneratedClaimContext<'a, 'i, 'n> {
    ctx: &'a fsl_eval::context::EvalContext<'i>,
    directory: &'a Path,
    original: &'a crate::formal_source::FormalSource,
    package_name: &'a str,
    model_documents: &'a fsl_semantics::model::intake::ModelPackageInput,
    compiled_original: &'a crate::package_inputs::EmittedPackageInputs,
    libraries: &'a [crate::formal_source::FormalSource],
    spine: fsl_replay::spine::SpineLimits,
    overrides: &'a super::RequestOverrides<'a>,
    settle: &'a super::settle::Settle<'n, 'i>,
    deadline_ms: Option<u64>,
    started: Instant,
}

/// The inputs the native synthesis route already checked before selecting
/// this hybrid-only lowering path.
pub(super) struct HybridPlanRun<'a, 'i, 'n> {
    pub directory: &'a Path,
    pub source: &'a crate::formal_source::FormalSource,
    pub synthesis: &'a CheckedHybridSynthesis,
    pub package: &'a str,
    pub member: &'a Value,
    pub models: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub compiled: &'a crate::package_inputs::EmittedPackageInputs,
    pub libraries: &'a [crate::formal_source::FormalSource],
    pub spine: fsl_replay::spine::SpineLimits,
    pub overrides: &'a super::RequestOverrides<'a>,
    pub settle: &'a super::settle::Settle<'n, 'i>,
    pub started: Instant,
    pub deadline_ms: u64,
}

#[implements("FSpec-FR-819-AC-3")]
fn plan_request(
    member: &Value,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> super::Result<super::plan_request::PlanRequest> {
    super::plan_request::PlanRequest::read(
        member,
        "/request/synthesis",
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|error| match error {
        super::plan_request::PlanRequestReadError::Refused(refusal) => plan_refusal(refusal),
        super::plan_request::PlanRequestReadError::Stopped(stop) => super::ctx_stop(ctx, stop),
    })
}

#[implements("FSpec-FR-819-AC-3")]
fn plan_refusal(refusal: super::plan_request::PlanRequestRefusal) -> super::RunCause {
    super::RunCause::SynthesisRequest {
        last_stage: None,
        reason: refusal.to_string(),
        path: refusal.pointer,
        code: fsl_foundation::Code::InvalidRuntimeInput,
        cause: refusal.cause.name(),
    }
}

#[implements("FSpec-FR-819-AC-3")]
fn refused(pointer: &str, cause: &'static str) -> super::RunCause {
    super::RunCause::SynthesisRequest {
        last_stage: None,
        reason: format!("{cause} at {pointer}"),
        path: pointer.to_owned(),
        code: fsl_foundation::Code::InvalidRuntimeInput,
        cause,
    }
}

#[implements("FSpec-FR-819-AC-3")]
fn has_hybrid_provider(settle: &super::settle::Settle<'_, '_>) -> bool {
    settle.engines.registrations().any(|descriptor| {
        descriptor.advertises().any(|(kind, mode)| {
            kind == Capability::TemporalSatisfaction && mode == fsl_route::Mode::Bounded
        }) && descriptor
            .dynamics()
            .is_some_and(|dynamics| dynamics.contains(&fsl_route::DynamicsKind::Hybrid))
    })
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
#[implements("FR-1010-AC-3")]
fn settle_generated_claim(
    context: GeneratedClaimContext<'_, '_ , '_>,
    generated: &str,
    claim: &str,
) -> super::Result<Option<SettledRun>> {
    let GeneratedClaimContext {
        directory,
        original,
        ctx,
        package_name,
        model_documents,
        compiled_original,
        libraries,
        spine,
        overrides,
        settle,
        deadline_ms,
        started,
    } = context;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    super::poll_cancel(settle.cancel)?;
    let compiled = crate::package_inputs::compile_inputs_with_cancel(
        &fsl_cst::ParserContext::new(),
        crate::package_inputs::Inputs {
            source_path: directory.join(original.source().path()),
            source_identity: Some(original.source().identity().clone()),
            source: generated.as_bytes().to_vec(),
            models: compiled_original.models.clone(),
            libraries: compiled_original.libraries.clone(),
            package_name: package_name.to_owned(),
            points: Default::default(),
            temporal_selections: Vec::new(),
            limits: spine,
        },
        settle.cancel,
    )
    .map_err(|_| {
        super::poll_cancel(settle.cancel)
            .err()
            .unwrap_or(super::RunCause::AnalyzeFault)
    })?;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    let read_limits = spine.imports;
    adapter::admit_candidate(
        compiled.emitted.package().bytes(),
        model_documents,
        read_limits,
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|failure| match failure {
        adapter::HybridCandidateAdmissionFailure::Stopped(stop) => super::RunCause::NativeStop(stop),
        adapter::HybridCandidateAdmissionFailure::Admission
        | adapter::HybridCandidateAdmissionFailure::Evidence => super::RunCause::AnalyzeFault,
    })?;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    let remaining_ms = remaining_deadline_ms(deadline_ms, started.elapsed());
    if remaining_ms == Some(0) {
        return Ok(None);
    }
    // The generated claim settles under the search's own value limits and the
    // caller's analysis limits.
    let limits = fsl_analyze::analyze::AnalyzeLimits {
        value: *ctx.bounds().limits(),
        ..super::overrides::analyze_limits(
            super::analyze::analyze_limits(
                &super::wire::AnalyzeRequestLimitOverrides::default(),
                remaining_ms,
            ),
            overrides,
        )
    };
    let generated_source = crate::formal_source::FormalSource::new(
        compiled.checked.source().clone(),
        original.identity().clone(),
    );
    let routed = super::analyze::RoutedItems {
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        bounds: ctx.bounds().clone(),
        storage: ctx.builder().clone(),
        population_paths: Default::default(),
        documents: DocumentProvision::default(),
        subject: SubjectSelection::default(),
        memory: Vec::new(),
        items: Some(vec![ItemSelection {
            claim: Some(claim.to_owned()),
            ..ItemSelection::default()
        }]),
        limits,
        deadline_ms: remaining_ms,
        certification: None,
        invocation: None,
        source_observation: None,
        request: Vec::new(),
    };
    // The ordinary analyze settlement API consumes the checked package
    // emitted by the same compile. The V2 read above independently admits
    // the emitted artifact before that settlement starts.
    let settled = super::analyze::settle_items(
        compiled.checked.package(),
        &compiled.packages,
        std::iter::once(&generated_source).chain(libraries),
        &[],
        &routed,
        settle,
    )?;
    Ok(Some(settled))
}

enum PlanDisposition {
    Feasible,
    Infeasible,
}

enum IncompleteCause {
    Limit { limit: &'static str, value: u64 },
    GridExhausted(Rational),
    Cancelled(CancelCause),
}

use adapter::FinalModeCandidateValidation as FinalModeCandidate;

use adapter::{HybridCandidateSearch, HybridCandidateStop as SearchStop};

#[implements("FR-1010-AC-3")]
fn remaining_deadline_ms(limit_ms: Option<u64>, elapsed: Duration) -> Option<u64> {
    let limit_ms = limit_ms?;
    let limit_ns = u128::from(limit_ms).saturating_mul(1_000_000);
    let elapsed_ns = elapsed.as_nanos();
    let remaining_ns = limit_ns.saturating_sub(elapsed_ns);
    Some(u64::try_from(remaining_ns / 1_000_000).unwrap_or(u64::MAX))
}

#[implements("FR-1010-AC-3")]
fn deadline_reached(limit_ms: u64, elapsed: Duration) -> bool {
    remaining_deadline_ms(Some(limit_ms), elapsed) == Some(0)
}

struct PlanResultInput<'a> {
    package: &'a str,
    declaration: &'a str,
    request: &'a super::plan_request::PlanRequest,
    schedule: Option<&'a [ScheduledTransition]>,
    states: Vec<Value>,
    settled: &'a SettledRun,
    disposition: PlanDisposition,
    counts: fsl_analyze::hybrid_plan_adapter::HybridCandidateCounts,
    sources: crate::Sources,
    ctx: &'a fsl_eval::context::EvalContext<'a>,
}

struct IncompleteResultInput<'a> {
    package: &'a str,
    declaration: &'a str,
    request: &'a super::plan_request::PlanRequest,
    sources: crate::Sources,
    counts: fsl_analyze::hybrid_plan_adapter::HybridCandidateCounts,
    cause: IncompleteCause,
    ctx: &'a fsl_eval::context::EvalContext<'a>,
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
fn sound_proof_certification(settled: &SettledRun) -> Option<&'static str> {
    let item = settled.items.first()?;
    if item.get("certificate")?.get("accepted")? != true {
        return None;
    }
    let fsl_replay::TerminalValue::Proved { basis, .. } = settled.records.first()?.value() else {
        return None;
    };
    match basis {
        fsl_replay::ProofBasis::BoundedSolver {
            method:
                fsl_replay::SolverMethod::FlowpipeOutwardRounded
                | fsl_replay::SolverMethod::InductiveEnclosure,
            ..
        } => Some("certified"),
        fsl_replay::ProofBasis::InductiveSolver {
            method: fsl_replay::SolverMethod::InductiveEnclosure,
        } => Some("certified"),
        _ => None,
    }
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
fn proved_with_sound_method(settled: &SettledRun) -> bool {
    sound_proof_certification(settled).is_some()
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
#[implements("FR-1021-AC-1")]
fn proved_result(input: PlanResultInput<'_>) -> super::Result<super::RunResult> {
    let PlanResultInput {
        package,
        declaration,
        request,
        schedule,
        states,
        settled,
        disposition,
        counts,
        sources,
        ctx,
    } = input;
    let status = match disposition {
        PlanDisposition::Feasible => "feasible",
        PlanDisposition::Infeasible => "infeasible",
    };
    let item = settled.items.first().cloned().unwrap_or(Value::Null);
    let certificate = item.get("certificate").cloned().unwrap_or(Value::Null);
    let objective_value = if let Some(steps) = schedule {
        let mut elapsed = crate::bounded::rational(
            &filament_exact::Integer::zero(),
            &filament_exact::Integer::one(),
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|stop| super::ctx_stop(ctx, stop))?;
        for step in steps {
            elapsed = match filament_exact::evaluate_rational_arithmetic(
                RationalArithmetic::Add(&elapsed, step.dwell()),
                None,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Outcome::Completed(value) => value,
                Outcome::Stopped(stop) => return Err(super::ctx_stop(ctx, stop)),
            };
        }
        let numerator =
            crate::bounded::integer_text(elapsed.numerator(), ctx.bounds(), ctx.builder())
                .map_err(|stop| super::ctx_stop(ctx, stop))?;
        let denominator =
            crate::bounded::integer_text(elapsed.denominator(), ctx.bounds(), ctx.builder())
                .map_err(|stop| super::ctx_stop(ctx, stop))?;
        Some(json!({
            "type": "rational",
            "numerator": numerator.as_str(),
            "denominator": denominator.as_str(),
        }))
    } else {
        None
    };
    let plan = if let Some(steps) = schedule {
        let steps = steps
            .iter()
            .enumerate()
            .map(|(index, step)| {
                let numerator = crate::bounded::integer_text(
                    step.dwell().numerator(),
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|stop| super::ctx_stop(ctx, stop))?;
                let denominator = crate::bounded::integer_text(
                    step.dwell().denominator(),
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|stop| super::ctx_stop(ctx, stop))?;
                Ok(json!({
                    "index": index,
                    "operation": step.operation(),
                    "arguments": [],
                    "delay": {
                        "type": "rational",
                        "numerator": numerator.as_str(),
                        "denominator": denominator.as_str(),
                    }
                }))
            })
            .collect::<super::Result<Vec<_>>>()?;
        Some(json!({
            "length": steps.len(),
            "steps": steps,
            "states": states
        }))
    } else {
        None
    };
    let document = json!({
        "format": "filament.plan-outcome/v1",
        "package": package,
        "declaration": declaration,
        "status": status,
        "objective": {"direction": "minimize", "expression": "elapsed", "value": objective_value},
        "plan": plan,
        "replay": if schedule.is_some() { json!({"outcome": "reproduced", "item": item}) } else { Value::Null },
        "certificate": certificate,
        "certification": "certified",
        "bound": Value::Null,
        "explored": {"states": counts.states(), "work": counts.work(), "nan_objectives": 0, "undefined_objectives": 0},
        "limits": request.limits.by_setting().into_iter().map(|(setting, value)| (setting.to_owned(), json!(value))).collect::<serde_json::Map<_, _>>(),
        "cause": Value::Null,
    });
    Ok(super::RunResult {
        exit_code: match disposition {
            PlanDisposition::Feasible => 0,
            PlanDisposition::Infeasible => 10,
        },
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    })
}

#[implements("FR-1021-AC-1")]
fn provider_validates_final_mode_candidate(
    context: GeneratedClaimContext<'_, '_ , '_>,
    generated: &str,
    claim: &str,
    synthesis: &CheckedHybridSynthesis,
    authored_model: &HybridForm,
    schedule: &[ScheduledTransition],
    goal: &HybridPlanGoal,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> super::Result<FinalModeCandidate> {
    let GeneratedClaimContext {
        directory,
        original,
        package_name,
        model_documents,
        compiled_original,
        spine,
        settle,
        deadline_ms,
        started,
        ..
    } = context;
    super::poll_cancel(settle.cancel)?;
    let compiled = crate::package_inputs::compile_inputs_with_cancel(
        &fsl_cst::ParserContext::new(),
        crate::package_inputs::Inputs {
            source_path: directory.join(original.source().path()),
            source_identity: Some(original.source().identity().clone()),
            source: generated.as_bytes().to_vec(),
            models: compiled_original.models.clone(),
            libraries: compiled_original.libraries.clone(),
            package_name: package_name.to_owned(),
            points: Default::default(),
            temporal_selections: Vec::new(),
            limits: spine,
        },
        settle.cancel,
    )
    .map_err(|_| {
        super::poll_cancel(settle.cancel)
            .err()
            .unwrap_or(super::RunCause::AnalyzeFault)
    })?;
    adapter::validate_final_mode_candidate(adapter::ValidateFinalModeCandidateRequest {
        graph: compiled.checked.package().checker_record(),
        package_bytes: compiled.emitted.package().bytes(),
        model_documents,
        read_limits: spine.imports,
        synthesis,
        authored_model,
        schedule,
        goal,
        claim_name: claim,
        engines: settle.engines,
        cancel: settle.cancel,
        remaining_deadline_ms: remaining_deadline_ms(deadline_ms, started.elapsed()),
    })
    .map_err(|failure| match failure {
        adapter::HybridCandidateValidationFailure::Admission => super::RunCause::AnalyzeFault,
        adapter::HybridCandidateValidationFailure::InvalidTrace { code, pointer } => {
            super::RunCause::SynthesisRequest {
                last_stage: None,
                reason: format!("{code}: {pointer}"),
                path: pointer,
                code: fsl_foundation::Code::InvalidRuntimeInput,
                cause: "invalid-result",
            }
        }
        adapter::HybridCandidateValidationFailure::Stopped(stop) => super::ctx_stop(ctx, stop),
    })
}

/// A candidate stop that is the caller's cancellation settles the plan
/// `incomplete` with that cause; any other stop stays the run's error.
#[implements("FR-1021-AC-4")]
fn cancelled_or<T>(
    error: super::RunCause,
) -> std::result::Result<Option<std::result::Result<T, CancelCause>>, super::RunCause> {
    match error {
        super::RunCause::SpineRun(refusal) => match *refusal {
            fsl_replay::spine::RunRefusal::Cancelled(cause) => Ok(Some(Err(cause))),
            other => Err(super::RunCause::SpineRun(Box::new(other))),
        },
        super::RunCause::NativeStop(filament_exact::Stop::Cancelled { cause }) => {
            Ok(Some(Err(cause)))
        }
        other => Err(other),
    }
}

#[implements("FR-1010-AC-3", "FR-1011-AC-1", "FR-1021-AC-1")]
fn incomplete_result(input: IncompleteResultInput<'_>) -> super::Result<super::RunResult> {
    let IncompleteResultInput {
        package,
        declaration,
        request,
        sources,
        counts,
        cause,
        ctx,
    } = input;
    let states = counts.states();
    let work = counts.work();
    let cause = match cause {
        IncompleteCause::Limit { limit, value } => json!({
            "type": "limit-reached",
            "limit": limit,
            "value": value,
            "setting": format!("plan_search.{limit}"),
        }),
        IncompleteCause::Cancelled(source) => json!({
            "type": "cancelled",
            "source": match source {
                CancelCause::Requested => "requested",
                CancelCause::Deadline => "deadline",
            },
        }),
        IncompleteCause::GridExhausted(dwell_grid) => {
            let numerator =
                crate::bounded::integer_text(dwell_grid.numerator(), ctx.bounds(), ctx.builder())
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
            let denominator =
                crate::bounded::integer_text(dwell_grid.denominator(), ctx.bounds(), ctx.builder())
                    .map_err(|stop| super::ctx_stop(ctx, stop))?;
            json!({
                "type": "grid-exhausted",
                "dwell_grid": {
                    "type": "rational",
                    "numerator": numerator.as_str(),
                    "denominator": denominator.as_str(),
                },
            })
        }
    };
    let document = json!({
        "format": "filament.plan-outcome/v1",
        "package": package,
        "declaration": declaration,
        "status": "incomplete",
        "objective": {"direction": "minimize", "expression": "elapsed", "value": Value::Null},
        "plan": Value::Null,
        "replay": Value::Null,
        "certificate": Value::Null,
        "certification": Value::Null,
        "bound": Value::Null,
        "explored": {"states": states, "work": work, "nan_objectives": 0, "undefined_objectives": 0},
        "limits": request.limits.by_setting().into_iter().map(|(setting, value)| (setting.to_owned(), json!(value))).collect::<serde_json::Map<_, _>>(),
        "cause": cause,
    });
    Ok(super::RunResult {
        exit_code: 22,
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    })
}

#[implements("FR-1010-AC-3", "FR-1011-AC-1")]
fn stopped_result(
    package: &str,
    declaration: &str,
    request: &super::plan_request::PlanRequest,
    counts: fsl_analyze::hybrid_plan_adapter::HybridCandidateCounts,
    stop: SearchStop,
    sources: crate::Sources,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> super::Result<super::RunResult> {
    let cause = match stop {
        SearchStop::Limit { limit, value } => IncompleteCause::Limit { limit, value },
        SearchStop::Deadline => IncompleteCause::Cancelled(CancelCause::Deadline),
        SearchStop::Cancelled(cause) => IncompleteCause::Cancelled(cause),
        SearchStop::GridExhausted(grid) => IncompleteCause::GridExhausted(grid),
        SearchStop::Stopped(stop) => return Err(super::ctx_stop(ctx, stop)),
    };
    incomplete_result(IncompleteResultInput {
        package,
        declaration,
        request,
        sources,
        counts,
        cause,
        ctx,
    })
}

#[implements("FR-1021-AC-1")]
fn hybrid_plan_states(
    model: &HybridForm,
    initial: usize,
    schedule: &[ScheduledTransition],
) -> Vec<Value> {
    model
        .modes
        .get(initial)
        .map(|mode| json!({"mode": mode.name.name}))
        .into_iter()
        .chain(
            schedule
                .iter()
                .map(|step| json!({"mode": step.operation()})),
        )
        .collect()
}

/// Return the specified unsupported result when the caller's engine set has
/// no provider for hybrid temporal satisfaction.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2", "FSpec-FR-819-AC-3")]
#[implements("FR-1010-AC-3", "FR-1011-AC-1", "FR-1021-AC-1")]
#[implements("FR-1037-AC-4")]
pub(super) fn run(context: HybridPlanRun<'_, '_ , '_>) -> super::Result<super::RunResult> {
    let HybridPlanRun {
        directory,
        source,
        synthesis,
        package,
        member,
        models,
        compiled,
        libraries,
        spine,
        overrides,
        settle,
        started,
        deadline_ms,
    } = context;
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        settle.cancel,
    );
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let mut request = plan_request(member, &ctx).map_err(super::synthesis::after_package_read)?;
    request.deadline_ms = Some(deadline_ms);
    request
        .check_grammar(true, "/request/synthesis")
        .map_err(plan_refusal)
        .map_err(super::synthesis::after_package_read)?;
    // Everything after the request read runs under the request's `accounting`
    // entries with each value limit the caller names.
    let bounds = fsl_replay_spine::route::route_bounds(
        overrides.value_limits_over(super::plan_synthesis::plan_value_limits(&request)),
        settle.cancel,
    );
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let make_sources = || {
        crate::Sources::from_sources(
            std::iter::once(source.source().clone())
                .chain(libraries.iter().map(|library| library.source().clone())),
        )
    };
    if !has_hybrid_provider(settle) {
        let mut result =
            run_unsupported_if_missing_provider(package, synthesis.name(), member, settle)?;
        result.sources = make_sources();
        return Ok(result);
    }
    let minimum = synthesis
        .lengths()
        .lower()
        .to_u64()
        .ok_or_else(|| refused("/request/synthesis", "plan length is not representable"))
        .map_err(super::synthesis::after_package_read)?;
    let maximum = synthesis
        .lengths()
        .upper()
        .to_u64()
        .ok_or_else(|| refused("/request/synthesis", "plan length is not representable"))
        .map_err(super::synthesis::after_package_read)?;
    let model = synthesis.model_form();
    let checked_graph = compiled.checked.package().checker_record();
    let Some(checked_model) = checked_graph.hybrid_models().get(synthesis.model().get()) else {
        return Err(super::RunCause::AnalyzeFault);
    };
    let grid = request
        .dwell_grid
        .as_ref()
        .ok_or_else(|| refused("/request/synthesis/dwell_grid", "missing-member"))
        .map_err(super::synthesis::after_package_read)?;
    let initial = adapter::initial_entries(source.source().text(), model).and_then(|entries| {
        let [(mode, _)] = entries.as_slice() else {
            return None;
        };
        Some(*mode)
    });
    let search = adapter::search_candidates(
        adapter::SearchCandidatesRequest {
            source: source.source().text(),
            model,
            checked_model,
            checked_graph,
            synthesis,
            minimum,
            maximum,
            grid,
            limits: &request.limits,
            deadline_ms: remaining_deadline_ms(request.deadline_ms, started.elapsed()),
            exec: &ctx,
        },
        |candidate, claim, schedule| {
            if matches!(synthesis.goal(), HybridPlanGoal::FinalMode { .. }) {
                let validated = provider_validates_final_mode_candidate(
                    GeneratedClaimContext {
                        ctx: &ctx,
                        directory,
                        original: source,
                        package_name: package,
                        model_documents: models,
                        compiled_original: compiled,
                        libraries,
                        spine,
                        overrides,
                        settle,
                        deadline_ms: request.deadline_ms,
                        started,
                    },
                    candidate,
                    claim,
                    synthesis,
                    model,
                    schedule,
                    synthesis.goal(),
                    &ctx,
                );
                let validated = match validated {
                    Ok(validated) => validated,
                    Err(error) => return cancelled_or(error),
                };
                match validated {
                    FinalModeCandidate::Validated | FinalModeCandidate::NotApplicable => {}
                    FinalModeCandidate::Rejected => {
                        if let Some(cause) = settle.cancel.cause() {
                            return Ok(Some(Err(cause)));
                        }
                    }
                }
            }
            let settled = settle_generated_claim(
                GeneratedClaimContext {
                    ctx: &ctx,
                    directory,
                    original: source,
                    package_name: package,
                    model_documents: models,
                    compiled_original: compiled,
                    libraries,
                    spine,
                    overrides,
                    settle,
                    deadline_ms: request.deadline_ms,
                    started,
                },
                candidate,
                claim,
            );
            let settled = match settled {
                Ok(settled) => settled,
                Err(error) => return cancelled_or(error),
            };
            let Some(settled) = settled else {
                return Ok(None);
            };
            Ok(proved_with_sound_method(&settled).then_some(Ok(settled)))
        },
    )
    .map_err(super::synthesis::after_package_read)?;
    let counts = match search {
        HybridCandidateSearch::Feasible {
            value: Ok(settled),
            schedule,
            counts,
        } => {
            let Some(initial) = initial else {
                return Err(super::RunCause::AnalyzeFault);
            };
            return proved_result(PlanResultInput {
                package,
                declaration: synthesis.name(),
                request: &request,
                schedule: Some(&schedule),
                states: hybrid_plan_states(model, initial, &schedule),
                settled: &settled,
                disposition: PlanDisposition::Feasible,
                counts,
                sources: make_sources(),
                ctx: &ctx,
            });
        }
        HybridCandidateSearch::Feasible {
            value: Err(cause),
            counts,
            ..
        } => {
            return incomplete_result(IncompleteResultInput {
                package,
                declaration: synthesis.name(),
                request: &request,
                sources: make_sources(),
                counts,
                cause: IncompleteCause::Cancelled(cause),
                ctx: &ctx,
            });
        }
        HybridCandidateSearch::Stopped { counts, cause } => {
            return stopped_result(
                package,
                synthesis.name(),
                &request,
                counts,
                cause,
                make_sources(),
                &ctx,
            );
        }
        HybridCandidateSearch::Exhausted { counts } => counts,
    };
    let counts = counts.with_work(counts.work() + 1);
    let Some(space) = rendering::infeasibility_source(
        source.source().text(),
        model,
        synthesis.form(),
        synthesis.goal(),
    ) else {
        return incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts,
            cause: IncompleteCause::GridExhausted(
                (*grid)
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(|stop| super::ctx_stop(&ctx, stop))?,
            ),
            ctx: &ctx,
        });
    };
    if request
        .deadline_ms
        .is_some_and(|limit| deadline_reached(limit, started.elapsed()))
    {
        return stopped_result(
            package,
            synthesis.name(),
            &request,
            counts,
            SearchStop::Deadline,
            make_sources(),
            &ctx,
        );
    }
    let claim = adapter::fresh_claim_name(source.source().text(), synthesis.name());
    if let Some(settled) = settle_generated_claim(
        GeneratedClaimContext {
            ctx: &ctx,
            directory,
            original: source,
            package_name: package,
            model_documents: models,
            compiled_original: compiled,
            libraries,
            spine,
            overrides,
            settle,
            deadline_ms: request.deadline_ms,
            started,
        },
        &space,
        &claim,
    )? {
        if request
            .deadline_ms
            .is_some_and(|limit| deadline_reached(limit, started.elapsed()))
        {
            return stopped_result(
                package,
                synthesis.name(),
                &request,
                counts,
                SearchStop::Deadline,
                make_sources(),
                &ctx,
            );
        }
        if proved_with_sound_method(&settled) {
            return proved_result(PlanResultInput {
                package,
                declaration: synthesis.name(),
                request: &request,
                schedule: None,
                states: Vec::new(),
                settled: &settled,
                disposition: PlanDisposition::Infeasible,
                counts,
                sources: make_sources(),
                ctx: &ctx,
            });
        }
    }
    incomplete_result(IncompleteResultInput {
        package,
        declaration: synthesis.name(),
        request: &request,
        sources: make_sources(),
        counts,
        cause: IncompleteCause::GridExhausted(
            (*grid)
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(|stop| super::ctx_stop(&ctx, stop))?,
        ),
        ctx: &ctx,
    })
}

#[implements("FSpec-FR-819-AC-3")]
#[implements("FR-1037-AC-4")]
pub(super) fn run_unsupported_if_missing_provider(
    package: &str,
    declaration: &str,
    member: &Value,
    settle: &super::settle::Settle<'_, '_>,
) -> super::Result<super::RunResult> {
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        settle.cancel,
    );
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let request = super::plan_request::PlanRequest::read(
        member,
        "/request/synthesis",
        ctx.bounds(),
        ctx.builder(),
    )
    .map_err(|error| match error {
        super::plan_request::PlanRequestReadError::Refused(refusal) => {
            super::RunCause::SynthesisRequest {
                last_stage: None,
                reason: refusal.to_string(),
                path: refusal.pointer,
                code: fsl_foundation::Code::InvalidRuntimeInput,
                cause: refusal.cause.name(),
            }
        }
        super::plan_request::PlanRequestReadError::Stopped(stop) => super::ctx_stop(&ctx, stop),
    })
    .map_err(super::synthesis::after_package_read)?;
    request
        .check_grammar(true, "/request/synthesis")
        .map_err(|refusal| super::RunCause::SynthesisRequest {
            last_stage: None,
            reason: refusal.to_string(),
            path: refusal.pointer,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: refusal.cause.name(),
        })
        .map_err(super::synthesis::after_package_read)?;
    let supported = settle.engines.registrations().any(|descriptor| {
        descriptor.advertises().any(|(kind, mode)| {
            kind == Capability::TemporalSatisfaction && mode == fsl_route::Mode::Bounded
        }) && descriptor
            .dynamics()
            .is_some_and(|dynamics| dynamics.contains(&fsl_route::DynamicsKind::Hybrid))
    });
    if supported {
        return Err(super::RunCause::AnalyzeNotYetImplemented {
            member: "synthesis",
            item: None,
            detail:
                "the registered hybrid provider cannot be called before a scheduled item is built"
                    .to_owned(),
            locus: None,
        });
    }
    let objective = fsl_analyze::plan_adapter::PlanObjective::new(
        fsl_analyze::plan_search::Direction::Minimize,
        "elapsed",
        fsl_analyze::plan_adapter::ValueForm::Rational,
    );
    let document = super::plan_request::unsupported_outcome(
        super::plan_request::OutcomeHeader {
            package,
            declaration,
            objective: &objective,
            limits: &request.limits,
        },
        json!({
            "code": "unsupported_projection",
            "cause": "unsupported-requested-capability",
            "capability": "temporal-satisfaction",
            "dynamics": "hybrid-dynamics",
        }),
    );
    Ok(super::RunResult {
        exit_code: super::plan_request::UNSUPPORTED_EXIT,
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-1010-AC-3")]
    #[test]
    fn remaining_deadline_subtracts_elapsed_request_time() {
        assert_eq!(
            remaining_deadline_ms(Some(100), Duration::from_millis(40)),
            Some(60)
        );
        assert_eq!(
            remaining_deadline_ms(Some(100), Duration::from_millis(100)),
            Some(0)
        );
        assert_eq!(remaining_deadline_ms(None, Duration::from_millis(40)), None);
    }

    /// FR-1021-AC-4: a cancellation seen by the candidate's package admission
    /// (`NativeStop`) or by the replay spine settles the plan with its own
    /// cause, as the provider-side checkpoint does; any other stop stays the
    /// run's error.
    #[trace("FR-1021-AC-4")]
    #[test]
    fn a_candidate_cancellation_keeps_its_cause_at_every_checkpoint() {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let native = super::super::RunCause::NativeStop(filament_exact::Stop::Cancelled {
                cause,
            });
            let spine = super::super::RunCause::SpineRun(Box::new(
                fsl_replay::spine::RunRefusal::Cancelled(cause),
            ));
            for error in [native, spine] {
                let settled = cancelled_or::<()>(error).expect("a cancellation settles");
                assert_eq!(settled, Some(Err(cause)));
            }
        }
        assert!(matches!(
            cancelled_or::<()>(super::super::RunCause::AnalyzeFault),
            Err(super::super::RunCause::AnalyzeFault)
        ));
    }
}
