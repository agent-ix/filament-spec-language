// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-819: source-derived hybrid models for native plan proofs.

use filament_exact::{Integer, Rational};
use fsl_analyze::analyze::document::{ItemSelection, SettledRun, SubjectSelection};
use fsl_forms::{BinaryOperator, ExprNode, ExpressionForm, HybridForm, SynthesisForm};
use fsl_semantics::check::{Capability, CheckedHybridSynthesis, HybridPlanGoal};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::path::Path;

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
    let evidence =
        fsl_package::checked_package_evidence(model_documents, &std::collections::BTreeMap::new())
            .map_err(|_| super::RunCause::AnalyzeFault)?;
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let read_limits = spine.imports;
    let mut budget = read_limits.native_join_budget();
    let _admitted = fsl_package::admit_checked_package_with_catalog(
        compiled.emitted.package().bytes(),
        &evidence,
        &definition_catalog,
        read_limits,
        &mut budget,
    )
    .map_err(|_| super::RunCause::AnalyzeFault)?;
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
        limits: super::analyze::analyze_limits(&super::wire::AnalyzeLimits::default(), deadline_ms),
        deadline_ms,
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
    )?;
    Ok(Some(settled))
}

enum PlanDisposition {
    Feasible,
    Infeasible,
}

#[derive(Clone, Copy)]
struct PlanCounts {
    states: u64,
    work: u64,
}

struct PlanResultInput<'a> {
    package: &'a str,
    declaration: &'a str,
    request: &'a super::plan_request::PlanRequest,
    schedule: Option<&'a [ScheduledTransition]>,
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
    limit: &'static str,
    value: u64,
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
fn proved_result(input: PlanResultInput<'_>) -> super::RunResult {
    let PlanResultInput {
        package,
        declaration,
        request,
        schedule,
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
            "states": []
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

#[implements("FSpec-FR-819-AC-3")]
fn incomplete_result(input: IncompleteResultInput<'_>) -> super::RunResult {
    let IncompleteResultInput {
        package,
        declaration,
        request,
        sources,
        counts: PlanCounts { states, work },
        limit,
        value,
    } = input;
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
        "cause": {"type": "limit-reached", "limit": limit, "value": value, "setting": format!("plan_search.{limit}")},
    });
    super::RunResult {
        exit_code: 22,
        value: super::output::NativeResult::synthesis_document(json!({"synthesis": document})),
        outcome: None,
        requirements: None,
        sources,
    }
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
    if maximum
        > request
            .limits
            .get(fsl_analyze::plan_search::PlanLimit::MaxStates)
    {
        return Ok(incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts: PlanCounts { states: 0, work: 0 },
            limit: "max_states",
            value: request
                .limits
                .get(fsl_analyze::plan_search::PlanLimit::MaxStates),
        }));
    }
    let model = synthesis.model_form();
    let mut work = 0_u64;
    let Some(initial) =
        initial_modes(model).and_then(|modes| (modes.len() == 1).then_some(modes[0]))
    else {
        return Ok(incomplete_result(IncompleteResultInput {
            package,
            declaration: synthesis.name(),
            request: &request,
            sources: make_sources(),
            counts: PlanCounts { states: 0, work },
            limit: "max_work",
            value: request
                .limits
                .get(fsl_analyze::plan_search::PlanLimit::MaxWork),
        }));
    };
    let max_work = request
        .limits
        .get(fsl_analyze::plan_search::PlanLimit::MaxWork);
    let grid = request
        .dwell_grid
        .as_ref()
        .ok_or_else(|| refused("/request/synthesis/dwell_grid", "missing-member"))?;
    for length in minimum..=maximum {
        let paths = transition_paths(model, initial, length, max_work.saturating_sub(work));
        for path in paths {
            let dwell_horizon = path_dwell_horizon(source.source().text(), model, initial, &path);
            let mut total = 0_u64;
            loop {
                let total_dwell = grid.mul(&Rational::from_integer(Integer::from(total)));
                if dwell_horizon
                    .as_ref()
                    .is_some_and(|maximum| total_dwell > *maximum)
                {
                    break;
                }
                for dwell_values in dwell_vectors(path.len(), total, max_work) {
                    if work >= max_work {
                        return Ok(incomplete_result(IncompleteResultInput {
                            package,
                            declaration: synthesis.name(),
                            request: &request,
                            sources: make_sources(),
                            counts: PlanCounts { states: 0, work },
                            limit: "max_work",
                            value: max_work,
                        }));
                    }
                    let schedule = path
                        .iter()
                        .zip(dwell_values)
                        .map(
                            |(&(source_mode, transition), multiplier)| ScheduledTransition {
                                source_mode,
                                transition,
                                operation: model.modes[source_mode].transitions[transition]
                                    .target
                                    .name
                                    .clone(),
                                dwell: grid.mul(&Rational::from_integer(Integer::from(multiplier))),
                            },
                        )
                        .collect::<Vec<_>>();
                    work = work.saturating_add(1);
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
                        },
                        &candidate,
                        &claim,
                    )?
                    else {
                        continue;
                    };
                    let proof_certification = sound_proof_certification(&settled);
                    if proof_certification.is_some() {
                        return Ok(proved_result(PlanResultInput {
                            package,
                            declaration: synthesis.name(),
                            request: &request,
                            schedule: Some(&schedule),
                            settled: &settled,
                            disposition: PlanDisposition::Feasible,
                            counts: PlanCounts { states: work, work },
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
    if work < max_work {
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
                counts: PlanCounts { states: 0, work },
                limit: "max_work",
                value: max_work,
            }));
        };
        let claim = fresh_claim_name(source.source().text(), synthesis.name());
        work = work.saturating_add(1);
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
            },
            &space,
            &claim,
        )? {
            if proved_with_sound_method(&settled) {
                return Ok(proved_result(PlanResultInput {
                    package,
                    declaration: synthesis.name(),
                    request: &request,
                    schedule: None,
                    settled: &settled,
                    disposition: PlanDisposition::Infeasible,
                    counts: PlanCounts { states: 0, work },
                    sources: make_sources(),
                }));
            }
        }
    }
    Ok(incomplete_result(IncompleteResultInput {
        package,
        declaration: synthesis.name(),
        request: &request,
        sources: make_sources(),
        counts: PlanCounts { states: work, work },
        limit: "max_work",
        value: max_work,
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
    output.push_str("  initial {\n");
    for (mode_index, condition) in initials {
        output.push_str(&format!(
            "    mode {} when {{ ({condition}) and {clock} = 0 and {elapsed} = 0 and {goal_flag} = {goal_marker} }};\n",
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
                    "    {clock}' = 0; {elapsed}' = 0; {goal_flag}' = 0;\n  }}\n"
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
            output.push_str(&format!(
                "  transition to {target} when {{ ({guard}) and {clock} = {} }} reset {{ ({reset}) and {clock} = 0 }};\n",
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

#[implements("FSpec-FR-819-AC-1")]
fn transition_paths(
    model: &HybridForm,
    initial: usize,
    length: u64,
    limit: u64,
) -> Vec<Vec<(usize, usize)>> {
    fn extend(
        model: &HybridForm,
        mode: usize,
        remaining: u64,
        path: &mut Vec<(usize, usize)>,
        output: &mut Vec<Vec<(usize, usize)>>,
        limit: u64,
    ) {
        if output.len() as u64 >= limit {
            return;
        }
        if remaining == 0 {
            output.push(path.clone());
            return;
        }
        let Some(current) = model.modes.get(mode) else {
            return;
        };
        for (index, transition) in current.transitions.iter().enumerate() {
            let Some(target) = mode_index(model, &transition.target.name) else {
                continue;
            };
            path.push((mode, index));
            extend(model, target, remaining - 1, path, output, limit);
            path.pop();
            if output.len() as u64 >= limit {
                return;
            }
        }
    }
    let mut output = Vec::new();
    extend(model, initial, length, &mut Vec::new(), &mut output, limit);
    output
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

#[implements("FSpec-FR-819-AC-1")]
fn dwell_vectors(length: usize, total: u64, limit: u64) -> Vec<Vec<u64>> {
    fn compositions(
        remaining_slots: usize,
        remaining_total: u64,
        current: &mut Vec<u64>,
        output: &mut Vec<Vec<u64>>,
        limit: u64,
    ) {
        if output.len() as u64 >= limit {
            return;
        }
        if remaining_slots == 0 {
            if remaining_total == 0 {
                output.push(current.clone());
            }
            return;
        }
        let slots_after = remaining_slots - 1;
        if remaining_total <= slots_after as u64 {
            return;
        }
        let maximum = remaining_total - slots_after as u64;
        for value in 1..=maximum {
            current.push(value);
            compositions(slots_after, remaining_total - value, current, output, limit);
            current.pop();
            if output.len() as u64 >= limit {
                return;
            }
        }
    }
    if length == 0 {
        return if total == 0 {
            vec![Vec::new()]
        } else {
            Vec::new()
        };
    }
    let mut output = Vec::new();
    compositions(length, total, &mut Vec::new(), &mut output, limit);
    output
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
        assert!(generated_text.contains("fslPlanGoal0 = 2"));
        assert!(generated_text.contains("FslPlanCandidate0Layer0Fill"));
        assert!(generated_text.contains("mode Drain invariant"));
        assert!(generated_text.contains("eventually [8, 8] holds(h.fslPlanGoal0 >= 1)"));
        assert!(!generated_text.contains("fslPlanStage0"));
        assert!(generated_text.contains("h' = 1"));
    }
}
