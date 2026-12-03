// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-819: source-derived hybrid models for native plan proofs.

use filament_exact::{CancelCause, Integer, Rational};
use fsl_analyze::analyze::document::{ItemSelection, SettledRun, SubjectSelection};
use fsl_forms::{BinaryOperator, ExprNode, ExpressionForm, HybridForm, SynthesisForm};
use fsl_semantics::check::{Capability, CheckedHybridSynthesis, HybridPlanGoal};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::path::Path;
use std::time::{Duration, Instant};

/// One transition and exact dwell in a candidate hybrid schedule.
#[derive(Clone, Debug)]
pub(super) struct ScheduledTransition {
    pub(super) source_mode: usize,
    pub(super) transition: usize,
    pub(super) operation: String,
    pub(super) dwell: Rational,
}

struct GeneratedClaimContext<'a, 'i> {
    directory: &'a Path,
    original: &'a crate::formal_source::FormalSource,
    package_name: &'a str,
    model_documents: &'a fsl_semantics::model::intake::PackageInput,
    compiled_original: &'a crate::emit_checked_v2::Compiled,
    libraries: &'a [crate::formal_source::FormalSource],
    spine: fsl_replay::spine::SpineLimits,
    settle: &'a super::settle::Settle<'i>,
    deadline_ms: Option<u64>,
    started: Instant,
}

/// The inputs the native synthesis route already checked before selecting
/// this hybrid-only lowering path.
pub(super) struct HybridPlanRun<'a, 'i> {
    pub directory: &'a Path,
    pub source: &'a crate::formal_source::FormalSource,
    pub synthesis: &'a CheckedHybridSynthesis,
    pub package: &'a str,
    pub member: &'a Value,
    pub models: &'a fsl_semantics::model::intake::PackageInput,
    pub compiled: &'a crate::emit_checked_v2::Compiled,
    pub libraries: &'a [crate::formal_source::FormalSource],
    pub spine: fsl_replay::spine::SpineLimits,
    pub settle: &'a super::settle::Settle<'i>,
    pub started: Instant,
}

#[implements("FSpec-FR-819-AC-3")]
fn plan_request(member: &Value) -> super::Result<super::plan_request::PlanRequest> {
    super::plan_request::PlanRequest::read(member, "/request/synthesis").map_err(plan_refusal)
}

#[implements("FSpec-FR-819-AC-3")]
fn plan_refusal(refusal: super::plan_request::PlanRequestRefusal) -> super::RunCause {
    super::RunCause::SynthesisRequest {
        reason: refusal.to_string(),
        path: refusal.pointer,
        code: fsl_foundation::Code::InvalidRuntimeInput,
        cause: refusal.cause.name(),
    }
}

#[implements("FSpec-FR-819-AC-3")]
fn refused(pointer: &str, cause: &'static str) -> super::RunCause {
    super::RunCause::SynthesisRequest {
        reason: format!("{cause} at {pointer}"),
        path: pointer.to_owned(),
        code: fsl_foundation::Code::InvalidRuntimeInput,
        cause,
    }
}

#[implements("FSpec-FR-819-AC-3")]
fn has_hybrid_provider(settle: &super::settle::Settle<'_>) -> bool {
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
    context: GeneratedClaimContext<'_, '_>,
    generated: &str,
    claim: &str,
) -> super::Result<Option<SettledRun>> {
    let GeneratedClaimContext {
        directory,
        original,
        package_name,
        model_documents,
        compiled_original,
        libraries,
        spine,
        settle,
        deadline_ms,
        started,
    } = context;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    let compiled = crate::emit_checked_v2::compile_inputs(
        &fsl_cst::ParserContext::new(),
        crate::emit_checked_v2::Inputs {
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
    )
    .map_err(|_| super::RunCause::AnalyzeFault)?;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    let read_limits = spine.imports;
    admit_compiled_candidate(&compiled, model_documents, read_limits)?;
    if deadline_ms.is_some_and(|limit| deadline_reached(limit, started.elapsed())) {
        return Ok(None);
    }
    let remaining_ms = remaining_deadline_ms(deadline_ms, started.elapsed());
    if remaining_ms == Some(0) {
        return Ok(None);
    }
    let generated_source = crate::formal_source::FormalSource::new(
        compiled.checked.source().clone(),
        original.identity().clone(),
    );
    let routed = super::analyze::RoutedItems {
        documents: DocumentProvision::default(),
        subject: SubjectSelection::default(),
        memory: Vec::new(),
        items: Some(vec![ItemSelection {
            claim: Some(claim.to_owned()),
            ..ItemSelection::default()
        }]),
        limits: super::analyze::analyze_limits(
            &super::wire::AnalyzeLimits::default(),
            remaining_ms,
        ),
        deadline_ms: remaining_ms,
        certification: None,
        invocation: None,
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
        fsl_replay::Operation::Analyze,
    )?;
    Ok(Some(settled))
}

enum PlanDisposition {
    Feasible,
    Infeasible,
}

enum IncompleteCause {
    Limit { limit: &'static str, value: u64 },
    Deadline,
    Cancelled(CancelCause),
    GridExhausted(Rational),
}

enum FinalModeCandidate {
    NotApplicable,
    Rejected,
    Validated,
}

#[derive(Clone, Copy)]
enum SearchStop {
    Limit { limit: &'static str, value: u64 },
    Deadline,
}

#[derive(Clone, Copy)]
struct PlanCounts {
    states: u64,
    work: u64,
}

struct SearchMeter {
    states: u64,
    work: u64,
    max_states: u64,
    max_work: u64,
    deadline_ms: Option<u64>,
    started: Instant,
}

struct SearchPathState {
    path: Vec<(usize, usize)>,
    mode: usize,
}

impl SearchMeter {
    #[implements("FR-1011-AC-1")]
    fn new(request: &super::plan_request::PlanRequest, started: Instant) -> Self {
        Self {
            states: 0,
            work: 0,
            max_states: request
                .limits
                .get(fsl_analyze::plan_search::PlanLimit::MaxStates),
            max_work: request
                .limits
                .get(fsl_analyze::plan_search::PlanLimit::MaxWork),
            deadline_ms: request.deadline_ms,
            started,
        }
    }

    #[implements("FR-1010-AC-3")]
    fn check_deadline(&self) -> Result<(), SearchStop> {
        if self
            .deadline_ms
            .is_some_and(|limit| deadline_reached(limit, self.started.elapsed()))
        {
            Err(SearchStop::Deadline)
        } else {
            Ok(())
        }
    }

    #[implements("FR-1011-AC-1")]
    fn charge_work(&mut self) -> Result<(), SearchStop> {
        self.check_deadline()?;
        if self.work >= self.max_work {
            return Err(SearchStop::Limit {
                limit: "max_work",
                value: self.max_work,
            });
        }
        self.work += 1;
        Ok(())
    }

    #[implements("FR-1011-AC-1")]
    fn admit_state(&mut self) -> Result<(), SearchStop> {
        self.check_deadline()?;
        if self.states >= self.max_states {
            return Err(SearchStop::Limit {
                limit: "max_states",
                value: self.max_states,
            });
        }
        self.states += 1;
        Ok(())
    }

    #[implements("FR-1011-AC-1")]
    fn counts(&self) -> PlanCounts {
        PlanCounts {
            states: self.states,
            work: self.work,
        }
    }
}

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
    counts: PlanCounts,
    sources: crate::Sources,
}

struct IncompleteResultInput<'a> {
    package: &'a str,
    declaration: &'a str,
    request: &'a super::plan_request::PlanRequest,
    sources: crate::Sources,
    counts: PlanCounts,
    cause: IncompleteCause,
}

struct CandidateModelNames<'a> {
    clock: &'a str,
    elapsed: &'a str,
    goal_flag: &'a str,
    layer_prefix: &'a str,
    goal_marker: usize,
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
fn proved_result(input: PlanResultInput<'_>) -> super::RunResult {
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
    } = input;
    let status = match disposition {
        PlanDisposition::Feasible => "feasible",
        PlanDisposition::Infeasible => "infeasible",
    };
    let item = settled.items.first().cloned().unwrap_or(Value::Null);
    let certificate = item.get("certificate").cloned().unwrap_or(Value::Null);
    let objective_value = schedule.map(|steps| {
        let elapsed = steps
            .iter()
            .fold(Rational::from_integer(Integer::zero()), |total, step| {
                total.add(&step.dwell)
            });
        json!({
            "type": "rational",
            "numerator": elapsed.numerator().to_string(),
            "denominator": elapsed.denominator().to_string(),
        })
    });
    let plan = schedule.map(|steps| {
        json!({
            "length": steps.len(),
            "steps": steps.iter().enumerate().map(|(index, step)| json!({
                "index": index,
                "operation": step.operation,
                "arguments": [],
                "delay": {
                    "type": "rational",
                    "numerator": step.dwell.numerator().to_string(),
                    "denominator": step.dwell.denominator().to_string(),
                }
            })).collect::<Vec<_>>(),
            "states": states
        })
    });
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
        "explored": {"states": counts.states, "work": counts.work, "nan_objectives": 0, "undefined_objectives": 0},
        "limits": request.limits.by_setting().into_iter().map(|(setting, value)| (setting.to_owned(), json!(value))).collect::<serde_json::Map<_, _>>(),
        "cause": Value::Null,
    });
    super::RunResult {
        exit_code: match disposition {
            PlanDisposition::Feasible => 0,
            PlanDisposition::Infeasible => 10,
        },
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    }
}

#[implements("FR-1021-AC-1")]
fn exact_feasible_result(
    package: &str,
    declaration: &str,
    request: &super::plan_request::PlanRequest,
    schedule: &[ScheduledTransition],
    states: Vec<Value>,
    counts: PlanCounts,
    sources: crate::Sources,
) -> super::RunResult {
    let elapsed = schedule
        .iter()
        .fold(Rational::from_integer(Integer::zero()), |total, step| {
            total.add(&step.dwell)
        });
    let rational = |value: &Rational| {
        json!({
            "type": "rational",
            "numerator": value.numerator().to_string(),
            "denominator": value.denominator().to_string(),
        })
    };
    let steps = schedule
        .iter()
        .enumerate()
        .map(|(index, step)| {
            json!({
                "index": index,
                "operation": step.operation,
                "arguments": [],
                "delay": rational(&step.dwell),
            })
        })
        .collect::<Vec<_>>();
    let document = json!({
        "format": "filament.plan-outcome/v1",
        "package": package,
        "declaration": declaration,
        "status": "feasible",
        "objective": {"direction": "minimize", "expression": "elapsed", "value": rational(&elapsed)},
        "plan": {"length": schedule.len(), "steps": steps, "states": states},
        "replay": {"outcome": "reproduced", "steps": schedule.len()},
        "certificate": Value::Null,
        "certification": "certified",
        "bound": Value::Null,
        "explored": {"states": counts.states, "work": counts.work, "nan_objectives": 0, "undefined_objectives": 0},
        "limits": request.limits.by_setting().into_iter().map(|(setting, value)| (setting.to_owned(), json!(value))).collect::<serde_json::Map<_, _>>(),
        "cause": Value::Null,
    });
    super::RunResult {
        exit_code: 0,
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    }
}

#[implements("FR-1021-AC-1")]
fn provider_validates_final_mode_candidate(
    context: GeneratedClaimContext<'_, '_>,
    generated: &str,
    claim: &str,
    synthesis: &CheckedHybridSynthesis,
    authored_model: &HybridForm,
    schedule: &[ScheduledTransition],
    goal: &HybridPlanGoal,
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
    let compiled = crate::emit_checked_v2::compile_inputs(
        &fsl_cst::ParserContext::new(),
        crate::emit_checked_v2::Inputs {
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
    )
    .map_err(|_| super::RunCause::AnalyzeFault)?;
    admit_compiled_candidate(&compiled, model_documents, spine.imports)?;
    let graph = compiled.checked.package().graph();
    let Some(model) = graph.hybrid_models().get(synthesis.model().get()) else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    let Some((expected_mode, equal)) = goal_mode(goal) else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    let Some(expected_name) = authored_model
        .modes
        .get(expected_mode)
        .map(|mode| mode.name.name.as_str())
    else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    let Some(initial) = model.initial.first() else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    if model.initial.len() != 1 {
        return Ok(FinalModeCandidate::NotApplicable);
    }
    let mut mode = initial.mode;
    let mut dwells = Vec::with_capacity(schedule.len());
    let mut target_modes = Vec::with_capacity(schedule.len());
    for step in schedule {
        let Some(source_mode) = model.modes.get(mode.get()) else {
            return Ok(FinalModeCandidate::NotApplicable);
        };
        if source_mode.transitions.len() != 1 {
            return Ok(FinalModeCandidate::NotApplicable);
        }
        let transition_index = 0;
        let transition = &source_mode.transitions[transition_index];
        dwells.push(step.dwell.clone());
        target_modes.push(transition.target);
        mode = transition.target;
    }
    let Some(terminal) = model.modes.get(mode.get()) else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    if (terminal.name.as_str() == expected_name) != equal {
        return Ok(FinalModeCandidate::NotApplicable);
    }
    let Some(claim_node) = graph
        .hybrid_claim_sites()
        .iter()
        .find(|site| site.name == claim)
        .map(|site| site.identity.clone())
    else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    let Ok(wire) = fsl_semantics::check::wire_id::WireGraph::of_package_bytes(
        compiled.emitted.package().bytes(),
    ) else {
        return Ok(FinalModeCandidate::NotApplicable);
    };
    let checked_schedule = fsl_replay::HybridPlanSchedule {
        dwells,
        target_modes,
    };
    let provider_request = fsl_replay::HybridPlanSolveRequest {
        graph,
        wire: &wire,
        model,
        synthesis: &claim_node,
        schedule: &checked_schedule,
        goal_mode: mode,
        budget: fsl_replay::SolverBudget::default(),
        options: std::collections::BTreeMap::new(),
        deadline_ms: remaining_deadline_ms(deadline_ms, started.elapsed()),
    };
    let Some(answer) = settle
        .engines
        .solve_hybrid_plan(&provider_request, settle.cancel)
    else {
        return Ok(FinalModeCandidate::Rejected);
    };
    if let Err(trace_error) = answer.check_trace_bounds() {
        return Err(super::RunCause::SynthesisRequest {
            reason: format!("{}: {}", trace_error.code.as_str(), trace_error.pointer),
            path: trace_error.pointer,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: "invalid-result",
        });
    }
    let certificate_check = answer.check_exact_certificate(&provider_request);
    Ok(
        if answer.verdict == fsl_replay::HybridPlanVerdict::Validated && certificate_check.is_ok() {
            FinalModeCandidate::Validated
        } else {
            FinalModeCandidate::Rejected
        },
    )
}

#[implements("FSpec-FR-819-AC-1")]
fn admit_compiled_candidate(
    compiled: &crate::emit_checked_v2::Compiled,
    model_documents: &fsl_semantics::model::intake::PackageInput,
    read_limits: fsl_package::V2ReadLimits,
) -> super::Result<()> {
    let evidence =
        fsl_package::checked_package_evidence(model_documents, &std::collections::BTreeMap::new())
            .map_err(|_| super::RunCause::AnalyzeFault)?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let mut budget = read_limits.native_join_budget();
    let _admitted = fsl_package::admit_checked_package_with_catalog(
        compiled.emitted.package().bytes(),
        &evidence,
        &definition_catalog,
        read_limits,
        &mut budget,
    )
    .map_err(|_| super::RunCause::AnalyzeFault)?;
    Ok(())
}

#[implements("FSpec-FR-819-AC-3")]
#[implements("FR-1010-AC-3", "FR-1011-AC-1", "FR-1021-AC-1")]
fn incomplete_result(input: IncompleteResultInput<'_>) -> super::RunResult {
    let IncompleteResultInput {
        package,
        declaration,
        request,
        sources,
        counts: PlanCounts { states, work },
        cause,
    } = input;
    let cause = match cause {
        IncompleteCause::Limit { limit, value } => json!({
            "type": "limit-reached",
            "limit": limit,
            "value": value,
            "setting": format!("plan_search.{limit}"),
        }),
        IncompleteCause::Deadline => json!({"type": "cancelled", "source": "deadline"}),
        IncompleteCause::Cancelled(source) => json!({
            "type": "cancelled",
            "source": match source {
                CancelCause::Requested => "requested",
                CancelCause::Deadline => "deadline",
            },
        }),
        IncompleteCause::GridExhausted(dwell_grid) => json!({
            "type": "grid-exhausted",
            "dwell_grid": {
                "type": "rational",
                "numerator": dwell_grid.numerator().to_string(),
                "denominator": dwell_grid.denominator().to_string(),
            },
        }),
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
    super::RunResult {
        exit_code: 22,
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    }
}

#[implements("FR-1010-AC-3", "FR-1011-AC-1")]
fn stopped_result(
    package: &str,
    declaration: &str,
    request: &super::plan_request::PlanRequest,
    meter: &SearchMeter,
    stop: SearchStop,
    sources: crate::Sources,
) -> super::RunResult {
    let cause = match stop {
        SearchStop::Limit { limit, value } => IncompleteCause::Limit { limit, value },
        SearchStop::Deadline => IncompleteCause::Deadline,
    };
    incomplete_result(IncompleteResultInput {
        package,
        declaration,
        request,
        sources,
        counts: meter.counts(),
        cause,
    })
}

/// Replace the original declaration by a model whose only transitions are
/// the selected schedule, then append its exact-time hybrid claim.
#[implements("FSpec-FR-819-AC-1")]
pub(super) fn candidate_source(
    source: &str,
    model: &HybridForm,
    synthesis: &SynthesisForm,
    schedule: &[ScheduledTransition],
    goal: &HybridPlanGoal,
) -> Option<String> {
    let start_mode = initial_modes(model)?;
    if start_mode.len() != 1 {
        return None;
    }
    let mut mode = start_mode[0];
    let mut horizon = Rational::from_integer(Integer::zero());
    for step in schedule {
        if step.source_mode != mode
            || step.dwell < Rational::from_integer(Integer::zero())
            || step.dwell == Rational::from_integer(Integer::zero())
        {
            return None;
        }
        let transition = model
            .modes
            .get(step.source_mode)?
            .transitions
            .get(step.transition)?;
        mode = mode_index(model, &transition.target.name)?;
        horizon = horizon.add(&step.dwell);
    }
    let terminal_mode = mode;
    let (clock, elapsed, goal_flag, layer_prefix) = fresh_names(source);
    let generated = render_model(
        source,
        model,
        schedule,
        CandidateModelNames {
            clock: &clock,
            elapsed: &elapsed,
            goal_flag: &goal_flag,
            layer_prefix: &layer_prefix,
            goal_marker: usize::from(goal_matches(goal_mode(goal), terminal_mode)) * 2,
        },
    )?;
    let mut output = replace_model(source, model, &generated)?;
    let name = fresh_claim_name(&output, &synthesis.name.name);
    let goal_text = match goal {
        HybridPlanGoal::FinalMode { .. } => format!("h.{goal_flag} >= 1"),
        HybridPlanGoal::Continuous(_) => {
            let expression = source_expression(source, &synthesis.satisfies)?;
            let prefix = format!("{}.final.", synthesis.name.name);
            expression.replace(&prefix, "h.")
        }
    };
    let time = rational_text(&horizon);
    output.push_str(&format!(
        "\ntemporal {name} using {} over (h: {}) clock \"model-time\" on origin {{ eventually [{time}, {time}] holds({goal_text}) }}\n",
        model.profile.alias, model.name.name,
    ));
    Some(output)
}

/// Build an FR-652 claim over the original hybrid model as an overapproximation
/// of all dwell-grid schedules: every scheduled run is an original-model run.
#[implements("FSpec-FR-819-AC-2")]
fn infeasibility_source(
    source: &str,
    model: &HybridForm,
    synthesis: &SynthesisForm,
    goal: &HybridPlanGoal,
) -> Option<String> {
    let goal = match goal {
        HybridPlanGoal::FinalMode {
            mode: target_mode,
            equal,
        } => {
            let goal_flag = fresh_mode_goal_name(source);
            let initials = initial_entries(source, model)?;
            let mut generated = format!(
                "hybrid {} using {} {{\n  initial {{\n",
                model.name.name, model.profile.alias
            );
            // The 2/0 margin survives outward-rounded intervals; zero flow
            // and transition resets keep the marker bound to the mode.
            for (mode, condition) in initials {
                let marker = usize::from((mode == target_mode.get()) == *equal) * 2;
                generated.push_str(&format!(
                    "    mode {} when {{ ({condition}) and {goal_flag} = {marker} }};\n",
                    model.modes[mode].name.name
                ));
            }
            generated.push_str("  }\n");
            for mode in &model.modes {
                let invariant = source_expression(source, &mode.invariant)?;
                generated.push_str(&format!(
                    "  mode {} invariant {{ {invariant} }} flow {{\n",
                    mode.name.name
                ));
                for equation in &mode.equations {
                    generated.push_str(&format!("    {}\n", source_slice(source, equation.span)?));
                }
                generated.push_str(&format!("    {goal_flag}' = 0;\n  }}\n"));
                for transition in &mode.transitions {
                    let guard = source_expression(source, &transition.guard)?;
                    let reset = source_expression(source, &transition.reset)?;
                    let target = mode_index(model, &transition.target.name)?;
                    let marker = usize::from((target == target_mode.get()) == *equal) * 2;
                    generated.push_str(&format!(
                        "  transition to {} when {{ ({guard}) }} reset {{ ({reset}) and {goal_flag} = {marker} }};\n",
                        transition.target.name
                    ));
                }
            }
            generated.push_str("}\n");
            let output = replace_model(source, model, &generated)?;
            let claim = fresh_claim_name(&output, &synthesis.name.name);
            let output = format!(
                "{output}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not (h.{goal_flag} >= 1)) }}\n",
                model.profile.alias, model.name.name
            );
            return Some(output);
        }
        HybridPlanGoal::Continuous(_) => {
            let expression = source_expression(source, &synthesis.satisfies)?;
            expression.replace(&format!("{}.final.", synthesis.name.name), "h.")
        }
    };
    let claim = fresh_claim_name(source, &synthesis.name.name);
    Some(format!(
        "{source}\ntemporal {claim} using {} over (h: {}) clock \"model-time\" on origin {{ always holds(not ({goal})) }}\n",
        model.profile.alias, model.name.name
    ))
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
fn goal_mode(goal: &HybridPlanGoal) -> Option<(usize, bool)> {
    match goal {
        HybridPlanGoal::FinalMode { mode, equal } => Some((mode.get(), *equal)),
        HybridPlanGoal::Continuous(_) => None,
    }
}

#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2")]
fn goal_matches(target: Option<(usize, bool)>, mode: usize) -> bool {
    target.is_some_and(|(target_mode, equal)| (target_mode == mode) == equal)
}

#[implements("FR-1021-AC-1")]
fn hybrid_plan_states(
    model: &HybridForm,
    initial: usize,
    schedule: &[ScheduledTransition],
) -> Vec<Value> {
    std::iter::once(json!({"mode": model.modes[initial].name.name}))
        .chain(schedule.iter().map(|step| json!({"mode": step.operation})))
        .collect()
}

#[implements("FSpec-FR-819-AC-2")]
fn fresh_mode_goal_name(source: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("fslPlanInfeasibleModeGoal{suffix}");
        if !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated identifier exists")
}

/// Return the specified unsupported result when the caller's engine set has
/// no provider for hybrid temporal satisfaction.
#[implements("FSpec-FR-819-AC-1", "FSpec-FR-819-AC-2", "FSpec-FR-819-AC-3")]
#[implements("FR-1010-AC-3", "FR-1011-AC-1", "FR-1021-AC-1")]
pub(super) fn run(context: HybridPlanRun<'_, '_>) -> super::Result<super::RunResult> {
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
        settle,
        started,
    } = context;
    let request = plan_request(member)?;
    request
        .check_grammar(true, "/request/synthesis")
        .map_err(plan_refusal)?;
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
        .ok_or_else(|| refused("/request/synthesis", "plan length is not representable"))?;
    let maximum = synthesis
        .lengths()
        .upper()
        .to_u64()
        .ok_or_else(|| refused("/request/synthesis", "plan length is not representable"))?;
    let model = synthesis.model_form();
    let Some(initial) =
        initial_modes(model).and_then(|modes| (modes.len() == 1).then_some(modes[0]))
    else {
        return Ok(incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts: PlanCounts { states: 0, work: 0 },
            cause: IncompleteCause::Limit {
                limit: "max_work",
                value: request
                    .limits
                    .get(fsl_analyze::plan_search::PlanLimit::MaxWork),
            },
        }));
    };
    let grid = request
        .dwell_grid
        .as_ref()
        .ok_or_else(|| refused("/request/synthesis/dwell_grid", "missing-member"))?;

    let mut meter = SearchMeter::new(&request, started);
    if let Err(stop) = meter.admit_state() {
        return Ok(stopped_result(
            package,
            synthesis.name(),
            &request,
            &meter,
            stop,
            make_sources(),
        ));
    }
    let mut paths = vec![SearchPathState {
        path: Vec::new(),
        mode: initial,
    }];
    for length in 0..=maximum {
        if paths.is_empty() {
            break;
        }
        if length >= minimum {
            for state in &paths {
                if let Err(stop) = meter.check_deadline() {
                    return Ok(stopped_result(
                        package,
                        synthesis.name(),
                        &request,
                        &meter,
                        stop,
                        make_sources(),
                    ));
                }
                let path = &state.path;
                let dwell_horizon =
                    path_dwell_horizon(source.source().text(), model, initial, path);
                let mut total = 0_u64;
                loop {
                    if let Err(stop) = meter.check_deadline() {
                        return Ok(stopped_result(
                            package,
                            synthesis.name(),
                            &request,
                            &meter,
                            stop,
                            make_sources(),
                        ));
                    }
                    let total_dwell = grid.mul(&Rational::from_integer(Integer::from(total)));
                    if dwell_horizon
                        .as_ref()
                        .is_some_and(|maximum| total_dwell > *maximum)
                    {
                        break;
                    }
                    let mut dwell_vectors = DwellVectors::new(path.len(), total);
                    while dwell_vectors.has_next() {
                        if let Err(stop) = meter.charge_work() {
                            return Ok(stopped_result(
                                package,
                                synthesis.name(),
                                &request,
                                &meter,
                                stop,
                                make_sources(),
                            ));
                        }
                        let Some(dwell_values) = dwell_vectors.next() else {
                            break;
                        };
                        let schedule = path
                            .iter()
                            .zip(&dwell_values)
                            .map(
                                |(&(source_mode, transition), multiplier)| ScheduledTransition {
                                    source_mode,
                                    transition,
                                    operation: model.modes[source_mode].transitions[transition]
                                        .target
                                        .name
                                        .clone(),
                                    dwell: grid
                                        .mul(&Rational::from_integer(Integer::from(*multiplier))),
                                },
                            )
                            .collect::<Vec<_>>();
                        let Some(candidate) = candidate_source(
                            source.source().text(),
                            model,
                            synthesis.form(),
                            &schedule,
                            synthesis.goal(),
                        ) else {
                            continue;
                        };
                        let claim = fresh_claim_name(source.source().text(), synthesis.name());
                        if matches!(synthesis.goal(), HybridPlanGoal::FinalMode { .. }) {
                            match provider_validates_final_mode_candidate(
                                GeneratedClaimContext {
                                    directory,
                                    original: source,
                                    package_name: package,
                                    model_documents: models,
                                    compiled_original: compiled,
                                    libraries,
                                    spine,
                                    settle,
                                    deadline_ms: request.deadline_ms,
                                    started,
                                },
                                &candidate,
                                &claim,
                                synthesis,
                                model,
                                &schedule,
                                synthesis.goal(),
                            )? {
                                FinalModeCandidate::Validated => {
                                    return Ok(exact_feasible_result(
                                        package,
                                        synthesis.name(),
                                        &request,
                                        &schedule,
                                        hybrid_plan_states(model, initial, &schedule),
                                        meter.counts(),
                                        make_sources(),
                                    ));
                                }
                                FinalModeCandidate::NotApplicable => {}
                                FinalModeCandidate::Rejected => {
                                    if let Some(source) = settle.cancel.cause() {
                                        return Ok(incomplete_result(IncompleteResultInput {
                                            package,
                                            declaration: synthesis.name(),
                                            request: &request,
                                            sources: make_sources(),
                                            counts: meter.counts(),
                                            cause: IncompleteCause::Cancelled(source),
                                        }));
                                    }
                                }
                            }
                            continue;
                        }
                        let Some(settled) = settle_generated_claim(
                            GeneratedClaimContext {
                                directory,
                                original: source,
                                package_name: package,
                                model_documents: models,
                                compiled_original: compiled,
                                libraries,
                                spine,
                                settle,
                                deadline_ms: request.deadline_ms,
                                started,
                            },
                            &candidate,
                            &claim,
                        )?
                        else {
                            if request
                                .deadline_ms
                                .is_some_and(|limit| deadline_reached(limit, started.elapsed()))
                            {
                                return Ok(stopped_result(
                                    package,
                                    synthesis.name(),
                                    &request,
                                    &meter,
                                    SearchStop::Deadline,
                                    make_sources(),
                                ));
                            }
                            continue;
                        };
                        if let Err(stop) = meter.check_deadline() {
                            return Ok(stopped_result(
                                package,
                                synthesis.name(),
                                &request,
                                &meter,
                                stop,
                                make_sources(),
                            ));
                        }
                        let proof_certification = sound_proof_certification(&settled);
                        if proof_certification.is_some() {
                            return Ok(proved_result(PlanResultInput {
                                package,
                                declaration: synthesis.name(),
                                request: &request,
                                schedule: Some(&schedule),
                                states: hybrid_plan_states(model, initial, &schedule),
                                settled: &settled,
                                disposition: PlanDisposition::Feasible,
                                counts: meter.counts(),
                                sources: make_sources(),
                            }));
                        }
                    }
                    if path.is_empty() {
                        break;
                    }
                    if total == u64::MAX {
                        break;
                    }
                    total += 1;
                }
            }
        }
        if length < maximum {
            match expand_transition_paths(model, &paths, &mut meter) {
                Ok(next) => paths = next,
                Err(stop) => {
                    return Ok(stopped_result(
                        package,
                        synthesis.name(),
                        &request,
                        &meter,
                        stop,
                        make_sources(),
                    ));
                }
            }
        }
    }
    if let Some(source) = settle.cancel.cause() {
        return Ok(incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts: meter.counts(),
            cause: IncompleteCause::Cancelled(source),
        }));
    }
    if let Err(stop) = meter.charge_work() {
        return Ok(stopped_result(
            package,
            synthesis.name(),
            &request,
            &meter,
            stop,
            make_sources(),
        ));
    }
    let Some(space) = infeasibility_source(
        source.source().text(),
        model,
        synthesis.form(),
        synthesis.goal(),
    ) else {
        return Ok(incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts: meter.counts(),
            cause: IncompleteCause::GridExhausted(grid.clone()),
        }));
    };
    if request
        .deadline_ms
        .is_some_and(|limit| deadline_reached(limit, started.elapsed()))
    {
        return Ok(stopped_result(
            package,
            synthesis.name(),
            &request,
            &meter,
            SearchStop::Deadline,
            make_sources(),
        ));
    }
    let claim = fresh_claim_name(source.source().text(), synthesis.name());
    if let Some(settled) = settle_generated_claim(
        GeneratedClaimContext {
            directory,
            original: source,
            package_name: package,
            model_documents: models,
            compiled_original: compiled,
            libraries,
            spine,
            settle,
            deadline_ms: request.deadline_ms,
            started,
        },
        &space,
        &claim,
    )? {
        if let Err(stop) = meter.check_deadline() {
            return Ok(stopped_result(
                package,
                synthesis.name(),
                &request,
                &meter,
                stop,
                make_sources(),
            ));
        }
        if proved_with_sound_method(&settled) {
            return Ok(proved_result(PlanResultInput {
                package,
                declaration: synthesis.name(),
                request: &request,
                schedule: None,
                states: Vec::new(),
                settled: &settled,
                disposition: PlanDisposition::Infeasible,
                counts: meter.counts(),
                sources: make_sources(),
            }));
        }
    }
    Ok(incomplete_result(IncompleteResultInput {
        package,
        declaration: synthesis.name(),
        request: &request,
        sources: make_sources(),
        counts: meter.counts(),
        cause: IncompleteCause::GridExhausted(grid.clone()),
    }))
}

#[implements("FSpec-FR-819-AC-3")]
pub(super) fn run_unsupported_if_missing_provider(
    package: &str,
    declaration: &str,
    member: &Value,
    settle: &super::settle::Settle<'_>,
) -> super::Result<super::RunResult> {
    let request = super::plan_request::PlanRequest::read(member, "/request/synthesis").map_err(
        |refusal| super::RunCause::SynthesisRequest {
            reason: refusal.to_string(),
            path: refusal.pointer,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: refusal.cause.name(),
        },
    )?;
    request
        .check_grammar(true, "/request/synthesis")
        .map_err(|refusal| super::RunCause::SynthesisRequest {
            reason: refusal.to_string(),
            path: refusal.pointer,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: refusal.cause.name(),
        })?;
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
            detail:
                "the registered hybrid provider cannot be called before a scheduled item is built"
                    .to_owned(),
            locus: None,
        });
    }
    let objective = super::plan_request::PlanObjective {
        direction: fsl_analyze::plan_search::Direction::Minimize,
        expression: "elapsed".to_owned(),
        form: super::plan_request::ValueForm::Rational,
    };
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

#[implements("FSpec-FR-819-AC-1")]
fn render_model(
    source: &str,
    model: &HybridForm,
    schedule: &[ScheduledTransition],
    names: CandidateModelNames<'_>,
) -> Option<String> {
    let CandidateModelNames {
        clock,
        elapsed,
        goal_flag,
        layer_prefix,
        goal_marker,
    } = names;
    let mut output = format!(
        "hybrid {} using {} {{\n",
        model.name.name, model.profile.alias
    );
    let initials = initial_entries(source, model)?;
    let initial_goal_marker = if schedule.is_empty() { goal_marker } else { 0 };
    output.push_str("  initial {\n");
    for (mode_index, condition) in initials {
        output.push_str(&format!(
            "    mode {} when {{ ({condition}) and {clock} = 0 and {elapsed} = 0 and {goal_flag} = {initial_goal_marker} }};\n",
            candidate_mode_name(
                layer_prefix,
                0,
                schedule.len(),
                &model.modes[mode_index].name.name,
            )
        ));
    }
    output.push_str("  }\n");
    let variables = model
        .modes
        .iter()
        .flat_map(|mode| {
            mode.equations
                .iter()
                .map(|equation| equation.variable.name.as_str())
        })
        .collect::<std::collections::BTreeSet<_>>();
    for (mode_position, mode) in model.modes.iter().enumerate() {
        let original_invariant = source_expression(source, &mode.invariant)?;
        let source_mode = mode.name.name.as_str();
        for position in 0..=schedule.len() {
            let layer_name =
                candidate_mode_name(layer_prefix, position, schedule.len(), source_mode);
            let terminal = position == schedule.len();
            let mut invariant = format!("({original_invariant}) and {clock} >= 0");
            if let Some(step) = schedule
                .get(position)
                .filter(|step| step.source_mode == mode_position)
            {
                invariant.push_str(&format!(" and {clock} <= {}", rational_text(&step.dwell)));
            }
            output.push_str(&format!(
                "  mode {layer_name} invariant {{ {invariant} }} flow {{\n"
            ));
            if terminal {
                for variable in &variables {
                    output.push_str(&format!("    {variable}' = 0;\n"));
                }
                output.push_str(&format!(
                    "    {clock}' = 0; {elapsed}' = 0; {goal_flag}' = 0;\n  }}\n",
                ));
                continue;
            }
            for equation in &mode.equations {
                output.push_str(&format!("    {}\n", source_slice(source, equation.span)?));
            }
            output.push_str(&format!(
                "    {clock}' = 1; {elapsed}' = 1; {goal_flag}' = 0;\n  }}\n"
            ));
            let Some(step) = schedule
                .get(position)
                .filter(|step| step.source_mode == mode_position)
            else {
                continue;
            };
            let transition = mode.transitions.get(step.transition)?;
            let guard = source_expression(source, &transition.guard)?;
            let reset = source_expression(source, &transition.reset)?;
            let target = candidate_mode_name(
                layer_prefix,
                position + 1,
                schedule.len(),
                &transition.target.name,
            );
            let reset_goal_marker = if position + 1 == schedule.len() {
                goal_marker
            } else {
                0
            };
            output.push_str(&format!(
                "  transition to {target} when {{ ({guard}) and {clock} = {} }} reset {{ ({reset}) and {clock} = 0 and {goal_flag} = {reset_goal_marker} }};\n",
                rational_text(&step.dwell),
            ));
        }
    }
    output.push_str("}\n");
    Some(output)
}

#[implements("FSpec-FR-819-AC-1")]
fn candidate_layer_name(prefix: &str, position: usize, mode: &str) -> String {
    format!("{prefix}Layer{position}{mode}")
}

#[implements("FSpec-FR-819-AC-1")]
fn candidate_mode_name(prefix: &str, position: usize, length: usize, mode: &str) -> String {
    if position == length {
        mode.to_owned()
    } else {
        candidate_layer_name(prefix, position, mode)
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn initial_modes(model: &HybridForm) -> Option<Vec<usize>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| mode_index(model, &entry.mode.name))
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![0]),
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn initial_entries<'a>(source: &'a str, model: &'a HybridForm) -> Option<Vec<(usize, &'a str)>> {
    match &model.initial {
        Some(initial) => initial
            .entries
            .iter()
            .map(|entry| {
                Some((
                    mode_index(model, &entry.mode.name)?,
                    source_expression(source, &entry.condition)?,
                ))
            })
            .collect(),
        None if model.modes.is_empty() => None,
        None => Some(vec![(0, "true")]),
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn mode_index(model: &HybridForm, name: &str) -> Option<usize> {
    model.modes.iter().position(|mode| mode.name.name == name)
}

#[implements("FSpec-FR-819-AC-1", "FR-1011-AC-1")]
fn expand_transition_paths(
    model: &HybridForm,
    paths: &[SearchPathState],
    meter: &mut SearchMeter,
) -> Result<Vec<SearchPathState>, SearchStop> {
    meter.check_deadline()?;
    let mut output = Vec::new();
    for state in paths {
        let Some(current) = model.modes.get(state.mode) else {
            continue;
        };
        for (index, transition) in current.transitions.iter().enumerate() {
            meter.charge_work()?;
            let Some(target) = mode_index(model, &transition.target.name) else {
                continue;
            };
            meter.admit_state()?;
            let mut next = state.path.clone();
            next.push((state.mode, index));
            output.push(SearchPathState {
                path: next,
                mode: target,
            });
        }
    }
    Ok(output)
}

#[implements("FSpec-FR-819-AC-1")]
fn path_dwell_horizon(
    source: &str,
    model: &HybridForm,
    initial_mode: usize,
    path: &[(usize, usize)],
) -> Option<Rational> {
    if path.len() != 1 || path[0].0 != initial_mode {
        return None;
    }
    let entries = initial_entries(source, model)?;
    if entries.len() != 1 || entries[0].0 != initial_mode {
        return None;
    }
    let mode = model.modes.get(initial_mode)?;
    for equation in &mode.equations {
        let variable = equation.variable.name.as_str();
        let start = equality_value(&model.initial.as_ref()?.entries[0].condition, variable)?;
        let rate = exact_literal(&equation.rate)?;
        let zero = Rational::from_integer(Integer::zero());
        if rate == zero {
            continue;
        }
        let bound = invariant_bound(&mode.invariant, variable, rate > zero)?;
        let duration = if rate > zero {
            bound.sub(&start).div(&rate)?
        } else {
            start.sub(&bound).div(&rate.neg())?
        };
        if duration >= zero {
            return Some(duration);
        }
    }
    None
}

#[implements("FSpec-FR-819-AC-1")]
fn equality_value(expression: &ExpressionForm, variable: &str) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable).or_else(|| find(root.at(*right), variable));
        }
        if *operator != BinaryOperator::Equal {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        if expression_name(root.at(*right)) == Some(variable) {
            return exact_literal_ref(root.at(*left));
        }
        None
    }
    find(expression.expression.root(), variable)
}

#[implements("FSpec-FR-819-AC-1")]
fn invariant_bound(expression: &ExpressionForm, variable: &str, upper: bool) -> Option<Rational> {
    fn find(root: fsl_forms::ExprRef<'_>, variable: &str, upper: bool) -> Option<Rational> {
        let ExprNode::Binary {
            operator,
            left,
            right,
        } = root.node()
        else {
            return None;
        };
        if *operator == BinaryOperator::And {
            return find(root.at(*left), variable, upper)
                .or_else(|| find(root.at(*right), variable, upper));
        }
        let accepted = if upper {
            matches!(operator, BinaryOperator::Less | BinaryOperator::LessOrEqual)
        } else {
            matches!(
                operator,
                BinaryOperator::Greater | BinaryOperator::GreaterOrEqual
            )
        };
        if !accepted {
            return None;
        }
        if expression_name(root.at(*left)) == Some(variable) {
            return exact_literal_ref(root.at(*right));
        }
        None
    }
    find(expression.expression.root(), variable, upper)
}

#[implements("FSpec-FR-819-AC-1")]
fn exact_literal(expression: &ExpressionForm) -> Option<Rational> {
    exact_literal_ref(expression.expression.root())
}

#[implements("FSpec-FR-819-AC-1")]
fn exact_literal_ref(expression: fsl_forms::ExprRef<'_>) -> Option<Rational> {
    match expression.node() {
        ExprNode::Integer(value) => Some(Rational::from_integer(value.clone())),
        ExprNode::Rational(numerator, denominator) => {
            Rational::new(numerator.clone(), denominator.clone()).ok()
        }
        ExprNode::Negate(inner) => Some(exact_literal_ref(expression.at(*inner))?.neg()),
        _ => None,
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn expression_name(expression: fsl_forms::ExprRef<'_>) -> Option<&str> {
    match expression.node() {
        ExprNode::Name(name) => Some(name.name.as_str()),
        _ => None,
    }
}

struct DwellVectors {
    values: Vec<u64>,
    total: u64,
    empty_pending: bool,
    done: bool,
}

impl DwellVectors {
    #[implements("FR-1011-AC-1")]
    fn new(length: usize, total: u64) -> Self {
        if length == 0 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: total == 0,
                done: total != 0,
            };
        }
        let length_u64 = u64::try_from(length).unwrap_or(u64::MAX);
        if total < length_u64 {
            return Self {
                values: Vec::new(),
                total,
                empty_pending: false,
                done: true,
            };
        }
        let mut values = vec![1; length];
        values[length - 1] = total - (length_u64 - 1);
        Self {
            values,
            total,
            empty_pending: false,
            done: false,
        }
    }

    #[implements("FSpec-FR-819-AC-1", "FR-1011-AC-1")]
    fn advance(&mut self) -> bool {
        let length = self.values.len();
        for index in (0..length.saturating_sub(1)).rev() {
            let prefix = self.values[..index].iter().copied().sum::<u64>();
            let remaining_slots = u64::try_from(length - index - 1).unwrap_or(u64::MAX);
            let maximum = self.total - prefix - remaining_slots;
            if self.values[index] < maximum {
                self.values[index] += 1;
                let remaining = self.total - self.values[..=index].iter().copied().sum::<u64>();
                self.values[index + 1..].fill(1);
                let last = self.values.len() - 1;
                self.values[last] = remaining - (remaining_slots - 1);
                return true;
            }
        }
        false
    }

    #[implements("FR-1011-AC-1")]
    fn has_next(&self) -> bool {
        self.empty_pending || !self.done
    }
}

impl Iterator for DwellVectors {
    type Item = Vec<u64>;

    #[implements("FR-1011-AC-1")]
    fn next(&mut self) -> Option<Self::Item> {
        if self.empty_pending {
            self.empty_pending = false;
            self.done = true;
            return Some(Vec::new());
        }
        if self.done {
            return None;
        }
        let current = self.values.clone();
        self.done = !self.advance();
        Some(current)
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn fresh_names(source: &str) -> (String, String, String, String) {
    for suffix in 0_u64.. {
        let clock = format!("fslPlanClock{suffix}");
        let elapsed = format!("fslPlanElapsed{suffix}");
        let goal = format!("fslPlanGoal{suffix}");
        let layer = format!("FslPlanCandidate{suffix}");
        if !source.contains(&clock)
            && !source.contains(&elapsed)
            && !source.contains(&goal)
            && !source.contains(&layer)
        {
            return (clock, elapsed, goal, layer);
        }
    }
    unreachable!("a fresh generated identifier exists")
}

#[implements("FSpec-FR-819-AC-1")]
fn fresh_claim_name(source: &str, synthesis_name: &str) -> String {
    for suffix in 0_u64.. {
        let name = format!("FslPlanClaim{suffix}");
        if name != synthesis_name && !source.contains(&name) {
            return name;
        }
    }
    unreachable!("a fresh generated declaration name exists")
}

#[implements("FSpec-FR-819-AC-1")]
fn rational_text(value: &Rational) -> String {
    if value.denominator().to_string() == "1" {
        value.numerator().to_string()
    } else {
        format!("{}/{}", value.numerator(), value.denominator())
    }
}

#[implements("FSpec-FR-819-AC-1")]
fn source_expression<'a>(source: &'a str, expression: &ExpressionForm) -> Option<&'a str> {
    let span = expression.spans.span(expression.spans.root())?;
    source.get(span.start..span.end)
}

#[implements("FSpec-FR-819-AC-1")]
fn source_slice(source: &str, span: fsl_foundation::Span) -> Option<&str> {
    source.get(span.start..span.end)
}

#[implements("FSpec-FR-819-AC-1")]
fn replace_model(source: &str, model: &HybridForm, generated: &str) -> Option<String> {
    let span = model.span;
    let mut output = String::with_capacity(source.len().saturating_add(generated.len()));
    output.push_str(source.get(..span.start)?);
    output.push_str(generated);
    output.push_str(source.get(span.end..)?);
    Some(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_forms::DeclarationForm;
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    #[trace("FR-1011-AC-1", "FSpec-FR-819-AC-1")]
    #[test]
    fn dwell_vectors_are_lazy_and_keep_canonical_composition_order() {
        assert_eq!(
            DwellVectors::new(2, 4).collect::<Vec<_>>(),
            vec![vec![1, 3], vec![2, 2], vec![3, 1]]
        );
        assert_eq!(DwellVectors::new(2, 1).next(), None);
        assert_eq!(
            DwellVectors::new(0, 0).collect::<Vec<_>>(),
            vec![Vec::<u64>::new()]
        );
    }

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

    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile p = \"filament.temporal.infinite-trace/v1\";\n\
        hybrid Tank using p {\n\
          initial { mode Fill when { h = 0 }; }\n\
          mode Fill invariant { h <= 10 } flow { h' = 1; }\n\
            transition to Drain when { h >= 8 } reset { h = h };\n\
          mode Drain invariant { h >= 0 } flow { h' = -2; }\n\
        }\n\
        type Lengths = Int[0, 1];\n\
        synthesis Reach using p grammar Tank domain Lengths satisfies { Reach.final.mode = Tank::Mode::Drain };\n";

    #[trace("FSpec-TC-1966", "FSpec-FR-819-AC-1")]
    #[test]
    fn candidate_model_keeps_authored_dynamics_and_exact_delay() {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "test:hybrid-plan-source"),
            "program.native",
            SOURCE.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("the hybrid source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source forms");
        let model = unit
            .forms()
            .iter()
            .find_map(|form| match form.form() {
                DeclarationForm::Hybrid(model) => Some(model.as_ref()),
                _ => None,
            })
            .expect("the source declares a hybrid model");
        let synthesis = unit
            .forms()
            .iter()
            .find_map(|form| match form.form() {
                DeclarationForm::Synthesis(synthesis) => Some(synthesis.as_ref()),
                _ => None,
            })
            .expect("the source declares the hybrid plan");
        let generated_text = candidate_source(
            SOURCE,
            model,
            synthesis,
            &[ScheduledTransition {
                source_mode: 0,
                transition: 0,
                operation: "Drain".to_owned(),
                dwell: Rational::from_integer(Integer::from(8_i64)),
            }],
            &HybridPlanGoal::FinalMode {
                mode: fsl_semantics::check::ModeIndex::new(1),
                equal: true,
            },
        )
        .expect("the generated schedule is well formed");
        let generated = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("agent-ix", "test:hybrid-plan-generated"),
            "generated.native",
            generated_text.as_bytes(),
            fsl_cst::Limits::default(),
        )
        .expect("the scheduled source parses");
        assert!(
            generated.is_admissible(),
            "{:?}\n--- generated source ---\n{}",
            generated.diagnostics(),
            generated_text
        );
        let generated = fsl_forms::build_unit(&generated).expect("S2 reads the scheduled source");
        assert!(generated.forms().iter().any(|form| {
            matches!(form.form(), DeclarationForm::Temporal(temporal) if temporal.name.name == "FslPlanClaim0")
        }));
        assert!(generated_text.contains("fslPlanClock0' = 1"));
        assert!(generated_text.contains("fslPlanGoal0 = 0"));
        assert!(generated_text.contains("fslPlanGoal0 = 2"));
        assert!(generated_text.contains("FslPlanCandidate0Layer0Fill"));
        assert!(generated_text.contains("mode Drain invariant"));
        assert!(generated_text.contains("eventually [8, 8] holds(h.fslPlanGoal0 >= 1)"));
        assert!(!generated_text.contains("fslPlanStage0"));
        assert!(generated_text.contains("h' = 1"));

        let non_goal_candidate = candidate_source(
            SOURCE,
            model,
            synthesis,
            &[ScheduledTransition {
                source_mode: 0,
                transition: 0,
                operation: "Drain".to_owned(),
                dwell: Rational::from_integer(Integer::from(8_i64)),
            }],
            &HybridPlanGoal::FinalMode {
                mode: fsl_semantics::check::ModeIndex::new(0),
                equal: true,
            },
        )
        .expect("the non-goal schedule is well formed");
        assert!(non_goal_candidate.contains("fslPlanGoal0 = 0"));
        assert!(non_goal_candidate.contains("eventually [8, 8] holds(h.fslPlanGoal0 >= 1)"));
    }
}
