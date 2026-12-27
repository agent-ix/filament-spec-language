// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1038 (FSpec FR-824): a `native-run/1` request's `verification_plan`
//! member. [`request`] is its strict reader and [`outcome`] the writer of the
//! `filament.verification-plan-outcome/v1` document; `run_bytes` compiles
//! the program, selects one emitted plan, hands its inputs to FR-753's
//! coordinator and writes the outcome.

pub mod outcome;
pub mod request;

use std::path::Path;

use fsl_analyze::analyze::document::SubjectSelection;
use fsl_analyze::analyze::{GraphUnavailable, SourceProvision};
use fsl_analyze::plan::{
    execute_plan, plan_consumers, PlanInputs, PlanPackage, PlanRefusal, ResolvedPlan,
};
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::Code;
use fsl_package::verification_plan::{VerificationPlan, VerificationPlanRefusal};
use fsl_package::{emit_verification_plans, write_verification_plan};
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::Value;

use super::settle::Settle;
use super::{
    check_sources, intake_with_bytes, request_integer_division, require_native_header, wire,
    FileCounts, NativeResult, RequestOverrides, Result, RunCause, RunLimits, RunResult,
};

/// Read the `verification_plan` member of the `native-run/1` request in
/// `bytes`, when it carries one, before any stage runs. A request with a
/// `package` member is a run over a selected checked package, which carries
/// the plan `document`; any other request is a source run.
///
/// # Errors
///
/// The reader's refusal of a malformed member.
pub(super) fn check_member(bytes: &[u8]) -> Result<()> {
    member(bytes).map(drop)
}

/// The request's route and its read `verification_plan` member, when the
/// document is a `native-run/1` request carrying one.
fn member(bytes: &[u8]) -> Result<Option<(request::Route, request::PlanRequest)>> {
    let Some(document) = super::wire::RequestMembers::read(bytes).map_err(RunCause::Json)? else {
        return Ok(None);
    };
    if !document.has_format(fsl_foundation::wire_format::WireFormat::RunRequest) {
        return Ok(None);
    }
    let route = if document.request.contains_key("package") {
        request::Route::Package
    } else {
        request::Route::Source
    };
    match document.request.get("verification_plan") {
        Some(member) => {
            let member: Value = serde_json::from_str(member.get()).map_err(RunCause::Json)?;
            request::read(&member, route).map(|read| Some((route, read)))
        }
        None => Ok(None),
    }
}

fn refuse(code: Code, pointer: &str, cause: &'static str, reason: impl Into<String>) -> RunCause {
    RunCause::PlanRequest {
        code,
        path: format!("/request/verification_plan{pointer}"),
        cause,
        reason: reason.into(),
    }
}

/// FR-1038: run a source request's `verification_plan` member. `None` when
/// the request carries no such member, or is a run over a selected checked
/// package, which the package route serves.
///
/// The program is compiled as FR-100 compiles it; the plan is selected from
/// the plan documents S4 emits for the package (FSpec FR-824 "Selection");
/// the member set is closed by the selected plan; `initial` is resolved
/// against the request file's directory; and FR-753's coordinator runs the
/// plan when `execute` holds.
///
/// # Errors
///
/// A refusal at the member's pointer, or the compile's refusal.
#[implements("FR-480-AC-2", "FR-1038-AC-2", "FR-1052-AC-17", "FSpec-FR-824-AC-2")]
#[implements("FR-621-AC-31")]
pub(super) fn run_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: RunLimits,
    overrides: &RequestOverrides<'_>,
    settle: &Settle<'_, '_>,
) -> Result<Option<RunResult>> {
    let Some((mut request, plan_request, requirements)) = validated_plan_request(bytes, overrides)?
    else {
        return Ok(None);
    };
    let integer_division = request_integer_division(request.integer_division.take())?;
    let certification =
        super::analyze::read_certification_override(request.require_certified.take())?;
    let program = super::required_program(&request)?;
    let mut intake = intake_with_bytes(
        directory,
        FileCounts {
            programs: request.libraries.len().saturating_add(1),
            models: request.models.len(),
            observations: usize::from(plan_request.initial.is_some())
                + usize::from(plan_request.universe_snapshot.is_some()),
            extensions: request.extensions.len(),
        },
        limits.dependent_bytes,
    )?
    .with_cancel(settle.cancel);
    let source = intake.source(&program.source, "program.source")?;
    require_native_header(source.source())?;
    let compile = compile_verification_plan_request(&mut request)?;
    let sources = std::slice::from_ref(&source);
    let result = check_sources(
        &compile,
        None,
        &mut intake,
        sources,
        false,
        overrides.spine_limits(),
        integer_division,
        None,
        super::SourceClockSelections::Available,
        |intake, checked, selections, _, packages, units, _, _, _, _, _| {
            let package = checked.package();
            let plans = emit_verification_plans(package, intake.bounds(), intake.storage())
                .map_err(|refusal| {
                    RunCause::AnalyzeEmission(GraphUnavailable::EmitRefused(Box::new(refusal)))
                })?;
            let non_plan_form = plan_request
                .plan
                .as_deref()
                .and_then(|name| non_plan_declaration_form(package.checker_record(), name));
            let plan = select(&plans, plan_request.plan.as_deref(), non_plan_form)?;
            let mut provision =
                SourceProvision::default().with_temporal_selections(selections.to_vec());
            for unit in std::iter::once(&source).chain(units) {
                provision.insert(
                    unit.source().reference(),
                    unit.source().text().as_bytes().to_vec(),
                );
            }
            let inputs = PlanInputs {
                backend: requirements.call.backend.clone(),
                backend_options: requirements.call.options.clone(),
                bindings: std::collections::BTreeMap::new(),
                provision,
                seed: plan_request.seed,
                max_trace_length: plan_request.max_trace_length,
                max_value_bits: plan_request.max_value_bits,
                certification: fsl_replay::CertificationPolicy::for_profile_selected(
                    certification,
                    package.checker_record().assurance_profile_selected(),
                ),
            };
            // The native-run request carries no analysis limits or deadline member
            // (FSpec FR-824 "no member sets a step's limits"), so the limits are
            // the analyze route's own over its empty `limits` member.
            let analyze_limits = super::overrides::analyze_limits(
                super::analyze::analyze_limits(
                    &wire::AnalyzeRequestLimitOverrides::default(),
                    None,
                ),
                overrides,
            );
            let bounds = fsl_replay_spine::route::route_bounds(analyze_limits.value, settle.cancel);
            let route_ctx = fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits::default(),
            );
            let plan = ResolvedPlan::admit(
                PlanPackage::Source(package),
                plan,
                &analyze_limits,
                settle.cancel,
            )
            .map_err(|failure| plan_refusal(failure, &route_ctx))?;
            run_selected(
                &plan,
                &plan_request,
                &packages,
                inputs,
                intake,
                &analyze_limits,
                settle,
                &route_ctx,
            )
        },
    )?;
    let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    Ok(Some(RunResult { sources, ..result }))
}

/// Load consumed inputs and execute the one admitted coordinator on either route.
#[implements("FR-1038-AC-2", "FR-1038-AC-4", "FR-753-AC-8", "FR-753-AC-10")]
pub(super) fn run_selected(
    plan: &ResolvedPlan<'_>,
    plan_request: &request::PlanRequest,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    inputs: PlanInputs<'_>,
    intake: &mut super::Intake<'_>,
    analyze_limits: &fsl_analyze::analyze::AnalyzeLimits,
    settle: &Settle<'_, '_>,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<RunResult> {
    let input = plan.model_input();
    if plan_request.universe_snapshot.is_some()
        && plan_consumers(plan, &inputs, &analyze_limits, settle.cancel)
            .map_err(|failure| plan_refusal(failure, route_ctx))?
            .state_tester_universe
            .is_empty()
    {
        return Err(refuse(
            Code::InvalidRuntimeInput,
            "/universe_snapshot",
            "unknown-member",
            "no selected step consumes a population universe",
        ));
    }
    let mut documents = DocumentProvision::default();
    let mut initial = Vec::new();
    let mut universe = None;
    if let Some(file) = &plan_request.universe_snapshot {
        let bytes = intake
            .file(file, intake.remaining)
            .map_err(|error| match error {
                RunCause::Io { .. } => refuse(
                    Code::IoError,
                    "/universe_snapshot",
                    "io-error",
                    error.to_string(),
                ),
                other => other,
            })?;
        let read = fsl_replay::spine::SuppliedObservation::from_document(
            "verification_plan.universe_snapshot",
            bytes,
        )
        .map_err(|error| {
            refuse(
                Code::InvalidRuntimeInput,
                "/universe_snapshot",
                "invalid-value",
                error.reason,
            )
        })?;
        universe = Some(read.reference.clone());
        documents.insert(read.reference.clone(), read.bytes);
        let input = plan.model_input();
        // The admission's route root: the run's value limits and cancel handle.
        fsl_semantics::model::observation::admit_current_snapshot(
            fsl_semantics::model::observation::ModelSelections::new(
                input.model_selections,
                input.source_packages,
            ),
            input.types,
            packages,
            analyze_limits.subject.normalization,
            &documents,
            &read.reference,
            analyze_limits.subject.observation,
            route_ctx.bounds(),
            route_ctx.builder(),
        )
        .map_err(|failure| match failure {
            fsl_semantics::model::observation::AdmissionFailure::Refused(record)
            | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
                let mut pointer = "/universe_snapshot".to_owned();
                for step in &record.path {
                    use fsl_semantics::model::observation::PathStep;
                    match step {
                        PathStep::Field(name) => {
                            pointer.push('/');
                            pointer.push_str(&name.replace('~', "~0").replace('/', "~1"));
                        }
                        PathStep::Index(index) => {
                            pointer.push('/');
                            pointer.push_str(&index.to_string());
                        }
                        PathStep::OptionValue => pointer.push_str("/value"),
                    }
                }
                refuse(
                    Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput),
                    &pointer,
                    record.catalog.cause(),
                    format!("universe snapshot admission: {record:?}"),
                )
            }
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                super::ctx_stop(route_ctx, stop)
            }
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                super::ctx_stop_record(record)
            }
            fsl_semantics::model::observation::AdmissionFailure::Fault(_) => RunCause::AnalyzeFault,
        })?;
    }
    if let Some(file) = &plan_request.initial {
        let bytes = intake.file(file, intake.remaining)?;
        let read = fsl_replay::spine::SuppliedObservation::from_document(
            "verification_plan.initial",
            bytes,
        )
        .map_err(|error| {
            refuse(
                Code::InvalidRuntimeInput,
                "/initial",
                "invalid-value",
                error.reason,
            )
        })?;
        if documents
            .get(&read.reference)
            .is_some_and(|bytes| *bytes != read.bytes)
        {
            return Err(refuse(
                Code::InvalidRuntimeInput,
                "/initial",
                "conflicting-identity",
                "initial and universe snapshots reuse one identity for different documents",
            ));
        }
        initial.push(read.reference.clone());
        documents.insert(read.reference, read.bytes);
    }
    // FSpec FR-824: `initial` is the state each consuming step starts
    // from, and its complete populations are the subject's universes.
    let mut selection = SubjectSelection::default_over(&documents);
    if let Some(reference) = universe {
        selection.universes = vec![fsl_analyze::analyze::document::DocumentSelection {
            authority: reference.authority,
            identity: reference.identity,
        }];
    }
    let mut binding = selection
        .binding_with_source_packages(packages, &documents, input.source_packages)
        .map_err(|ambiguity| {
            refuse(
                Code::AmbiguousDeclaration,
                "/initial",
                "ambiguous-name",
                ambiguity.to_string(),
            )
        })?;
    binding.initial = initial;
    let inputs = PlanInputs {
        bindings: plan
            .nodes
            .iter()
            .map(|node| (node.name.clone(), binding.clone()))
            .collect(),
        ..inputs
    };
    let consumers = plan_consumers(plan, &inputs, &analyze_limits, settle.cancel)
        .map_err(|failure| plan_refusal(failure, route_ctx))?;
    plan_request.close_by_plan(&request::Consumers {
        initial: first(&consumers.initial),
        universe: first(&consumers.state_tester_universe),
        seed: first(&consumers.seed),
        max_trace_length: first(&consumers.max_trace_length),
        max_value_bits: first(&consumers.max_value_bits),
        allows_unused_value_bits: consumers.allows_unused_value_bits,
    })?;
    let dispositions = if plan_request.execute {
        let outcome = execute_plan(
            &plan,
            &inputs,
            settle.engines,
            &mut *settle.negotiator(),
            &analyze_limits,
            settle.cancel,
        )
        .map_err(|failure| plan_refusal(failure, route_ctx))?
        .into_value();
        Some(outcome::dispositions(
            outcome,
            plan.package.as_str(),
            route_ctx,
        )?)
    } else {
        None
    };
    let run = outcome::PlanRunOutcome {
        package: plan.package.as_str().to_owned(),
        plan: plan.plan.name.clone(),
        document: if plan_request.emit {
            Some(
                fsl_foundation::unique_json::read(&write_verification_plan(plan)?)
                    .map_err(|message| {
                        RunCause::Output(serde_json::Error::io(std::io::Error::other(message)))
                    })?
                    .into_inner(),
            )
        } else {
            None
        },
        initial: plan_request.initial.clone(),
        seed: plan_request.effective_seed(),
        max_trace_length: plan_request.max_trace_length,
        max_value_bits: plan_request.max_value_bits,
        dispositions,
    };
    Ok(RunResult {
        exit_code: run.exit_code(),
        value: NativeResult::plan_document(run.document()),
        outcome: None,
        requirements: None,
        sources: crate::Sources::default(),
    })
}

pub(super) fn input_error(error: RunCause, pointer: &str) -> RunCause {
    match error {
        RunCause::Io { .. } => refuse(Code::IoError, pointer, "io-error", error.to_string()),
        other => other,
    }
}

/// Decode and validate the request-level selection before admitting sources.
#[implements("FR-480-AC-2", "FR-1038-AC-2", "FR-1052-AC-17", "FSpec-FR-824-AC-2")]
#[implements("FR-621-AC-31")]
#[implements("FR-255-AC-59")]
fn validated_plan_request(
    bytes: &[u8],
    overrides: &RequestOverrides<'_>,
) -> Result<
    Option<(
        wire::Request,
        request::PlanRequest,
        super::requirements::Requirements,
    )>,
> {
    let Some((request::Route::Source, plan_request)) = member(bytes)? else {
        return Ok(None);
    };
    super::overrides::admit(super::overrides::RunRoute::VerificationPlan, overrides)?;
    let request: wire::Request = super::request_with_overrides(bytes, overrides)?;
    // A `synthesis` beside this member is refused by the synthesis run's own
    // mutual-exclusion check (FR-1037), which names every excluded member.
    if request.synthesis.is_some() {
        return Ok(None);
    }
    if request.call.is_some()
        || request.clause.is_some()
        || request.items.is_some()
        || request.tl_lowering.is_some()
    {
        return Err(RunCause::ClauseRequest {
            member: "verification_plan".to_owned(),
            reason: "a verification plan run is the request's one run selection".to_owned(),
        });
    }
    let requirements = request
        .requirements
        .as_ref()
        .map(|value| super::requirements::read(value, "/requirements"))
        .transpose()?
        .unwrap_or_default();
    if !requirements.items.is_empty() {
        return Err(RunCause::ClauseRequest {
            member: "/requirements/items".to_owned(),
            reason: "per-claim call selectors do not select verification-plan steps".to_owned(),
        });
    }
    Ok(Some((request, plan_request, requirements)))
}

/// Build the linked compile request used by the source verification-plan route.
#[implements("FR-480-AC-2", "FR-1038-AC-2", "FR-1052-AC-17", "FSpec-FR-824-AC-2")]
#[implements("FR-621-AC-31")]
fn compile_verification_plan_request(request: &mut wire::Request) -> Result<wire::CompileRequest> {
    let libraries = std::mem::take(&mut request.libraries)
        .into_iter()
        .enumerate()
        .map(|(index, library)| {
            if library.integer_division.is_some() {
                return Err(RunCause::ClauseRequest {
                    member: format!("libraries[{index}].integer_division"),
                    reason: "a verification plan run compiles each library under its own law"
                        .to_owned(),
                });
            }
            Ok(wire::Library {
                identity: library.identity,
                refinement_internals: library.refinement_internals,
                integer_division: None,
                source: library.source,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(wire::CompileRequest {
        deadline_ms: None,
        models: Some(std::mem::take(&mut request.models)),
        program: wire::CompileProgram {
            sources: Vec::new(),
            extraction: false,
        },
        refinement_internals: None,
        libraries: Some(libraries),
        extensions: std::mem::take(&mut request.extensions),
        clocks: Some(request.clocks.clone()),
        output: None,
        handoff: None,
        integer_division: None,
        call_site: None,
        check_mode: filament_semantic_value::checking::CheckMode::Linked,
    })
}

/// The first step in source order of `steps`.
fn first(steps: &[String]) -> Option<&str> {
    steps.first().map(String::as_str)
}

/// FSpec FR-824 "Selection": the plan `name` selects among `plans` by the
/// last segment of a plan's `qualified_name` (a bare name) or its whole path
/// (a qualified name); an absent name selects the only plan.
#[implements("FSpec-FR-824-AC-2")]
pub(super) fn select<'p>(
    plans: &'p [VerificationPlan],
    name: Option<&str>,
    non_plan_form: Option<&str>,
) -> Result<&'p VerificationPlan> {
    let names = || {
        plans
            .iter()
            .map(|plan| plan.plan.qualified_name.join("::"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let Some(name) = name else {
        return match plans {
            [plan] => Ok(plan),
            [] => Err(refuse(
                Code::MissingDeclaration,
                "/plan",
                "missing-name",
                "the program declares no verification plan",
            )),
            _ => Err(refuse(
                Code::InvalidRuntimeInput,
                "/plan",
                "missing-member",
                format!("the program declares several plans: {}", names()),
            )),
        };
    };
    let path: Vec<&str> = name.split("::").collect();
    let matched: Vec<&VerificationPlan> = plans
        .iter()
        .filter(|plan| {
            let qualified = &plan.plan.qualified_name;
            if path.len() == 1 {
                qualified.last().map(String::as_str) == Some(name)
            } else {
                qualified
                    .iter()
                    .map(String::as_str)
                    .eq(path.iter().copied())
            }
        })
        .collect();
    match matched.as_slice() {
        [plan] => Ok(plan),
        [] => Err(refuse(
            Code::MissingDeclaration,
            "/plan",
            "missing-name",
            non_plan_form.map_or_else(
                || format!("`{name}` names no verification plan"),
                |form| format!("`{name}` names a {form}, not a verification plan"),
            ),
        )),
        _ => Err(refuse(
            Code::AmbiguousDeclaration,
            "/plan",
            "ambiguous-name",
            format!(
                "`{name}` names several plans: {}",
                matched
                    .iter()
                    .map(|plan| plan.plan.qualified_name.join("::"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        )),
    }
}

/// The non-plan declaration form named by an FR-824 plan selection.
///
/// FR-824 requires missing-name refusals to identify the form when the name
/// resolves to a declaration that is not a verification plan.
#[implements("FSpec-FR-824-AC-2")]
fn non_plan_declaration_form(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> Option<&'static str> {
    let is_claim = graph
        .checked()
        .state_clauses()
        .iter()
        .any(|claim| claim.name() == name)
        || graph
            .checked()
            .temporal_clauses()
            .iter()
            .any(|claim| claim.clause().name() == name)
        || graph
            .checked()
            .state_graph_claims()
            .iter()
            .any(|claim| claim.name() == name)
        || graph
            .hybrid_claim_sites()
            .iter()
            .any(|claim| claim.name == name)
        || graph
            .checked()
            .hyper_clauses()
            .iter()
            .any(|claim| claim.name() == name)
        || graph
            .checked()
            .task_sets()
            .claims()
            .iter()
            .any(|claim| claim.name() == name)
        || graph
            .checked()
            .refinements()
            .iter()
            .any(|claim| claim.name() == name)
        || graph
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .any(|claim| claim.name() == name);
    if is_claim {
        return Some("claim");
    }
    graph
        .synthesis_claims()
        .iter()
        .any(|declaration| declaration.name() == name)
        .then_some("synthesis")
}

/// A coordinator refusal at its request pointer (FSpec FR-824): a missing
/// consumed bound at its member, an `initial` no consuming model admits at
/// `/initial`, and a plan document of another package at `/document`.
#[implements("FR-753-AC-11")]
#[implements("FR-1039-AC-22")]
pub(super) fn plan_refusal(
    failure: StageFailure<PlanRefusal>,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    let refusal = match failure {
        StageFailure::Fault(original) => {
            return RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(original)))
        }
        StageFailure::Cancelled(original) => {
            return RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(original)))
        }
        StageFailure::Stopped(stop) => {
            return RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
        }
        StageFailure::Refused(refusal) => refusal,
        _ => return RunCause::AnalyzeFault,
    };
    match refusal {
        PlanRefusal::UnavailableDomainDeclaration { pointer, package, name } => refuse(
            Code::UnknownRequiredFeature, &format!("/document{pointer}"), "unsupported-feature",
            format!("domain {package}::{name} has no retained declaration: domain-declaration-not-retained"),
        ),
        PlanRefusal::PackageInput { package, failure } => {
            super::analyze::package_input_refusal(*failure, &package, |stop| {
                super::ctx_stop(route_ctx, stop)
            })
        }
        PlanRefusal::InvalidMember { pointer, reason } => refuse(
            Code::InvalidRuntimeInput, &format!("/document{pointer}"), "invalid-value", reason,
        ),
        PlanRefusal::MissingMember { member, step } => refuse(
            Code::InvalidRuntimeInput,
            &format!("/{member}"),
            "missing-member",
            format!("the step `{step}` consumes `{member}`"),
        ),
        PlanRefusal::OutputAdmission(failure) => RunCause::PlanOutputAdmission(failure),
        PlanRefusal::Stopped(stop) => super::ctx_stop_record(stop),
        PlanRefusal::ModelBasedTest(error) => {
            super::model_based_test::model_input_error(*error, route_ctx)
        }
        PlanRefusal::Initial(
            fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
        ) => super::ctx_stop(route_ctx, stop),
        PlanRefusal::Initial(
            fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
        ) => super::ctx_stop_record(record),
        refusal @ PlanRefusal::Initial(_) => {
            // FSpec FR-824: the snapshot admission's own refusal, at `/initial`.
            let catalog = filament_semantic_value::catalog::CatalogCoded::catalog_code(&refusal);
            refuse(
                Code::from_code(catalog.code()).unwrap_or(Code::InvalidRuntimeInput),
                "/initial",
                catalog.cause(),
                format!("no consuming step's model admits `initial`: {refusal}"),
            )
        }
        PlanRefusal::Reader(VerificationPlanRefusal::PackageIdentityMismatch {
            expected,
            actual,
        }) => refuse(
            Code::InvalidRuntimeInput,
            "/document",
            "invalid-value",
            format!("the plan document is bound to `{actual}`, not the selected `{expected}`"),
        ),
        PlanRefusal::Reader(VerificationPlanRefusal::InvalidDocument { reason }) => refuse(
            Code::InvalidRuntimeInput,
            "/document",
            "invalid-value",
            reason,
        ),
    }
}

#[cfg(test)]
mod tests {
    use fsl_foundation::Code;
    use fsl_package::verification_plan::VerificationPlan;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::{select, RunCause};

    /// A plan named `Release` declared in the scope `scope`.
    fn release_in(scope: &str) -> VerificationPlan {
        serde_json::from_value(json!({
            "format": "filament.verification-plan/v1",
            "package": "test:plans",
            "plan": {"name": "Release", "qualified_name": [scope, "Release"],
                "source_location": {
                    "source": {"authority": "agent-ix", "identity": "test:plans"},
                    "start": 0, "end": 1}},
            "profile": "v",
            "nodes": [],
            "edges": []
        }))
        .expect("a plan document")
    }

    /// FSpec FR-824-AC-2, its ambiguous selection: a bare `Release` matching
    /// `A::Release` and `B::Release` refuses at the `plan` pointer, naming
    /// both, with the refusal exit.
    #[test]
    #[trace("FSpec-TC-2039", "FSpec-FR-824-AC-2")]
    fn a_bare_name_matching_two_plans_refuses_ambiguous_naming_both() {
        let plans = [release_in("A"), release_in("B")];
        let refusal = select(&plans, Some("Release"), None).expect_err("two plans match");
        assert_eq!(refusal.category().exit_code(), 20, "{refusal}");
        let RunCause::PlanRequest {
            code,
            path,
            cause,
            reason,
        } = refusal
        else {
            panic!("a plan request refusal: {refusal}");
        };
        assert_eq!(code, Code::AmbiguousDeclaration);
        assert_eq!(cause, "ambiguous-name");
        assert_eq!(path, "/request/verification_plan/plan");
        assert_eq!(
            reason,
            "`Release` names several plans: A::Release, B::Release"
        );
    }

    #[test]
    #[trace("FSpec-FR-824-AC-2")]
    fn a_missing_plan_name_refusal_identifies_non_plan_declaration_form() {
        let plans = [];
        for form in ["claim", "synthesis"] {
            let refusal = select(&plans, Some("Safe"), Some(form))
                .expect_err("a non-plan declaration is not a plan");
            assert_eq!(refusal.category().exit_code(), 20, "{refusal}");
            let RunCause::PlanRequest {
                code,
                path,
                cause,
                reason,
            } = refusal
            else {
                panic!("a plan request refusal: {refusal}");
            };
            assert_eq!(code, Code::MissingDeclaration);
            assert_eq!(cause, "missing-name");
            assert_eq!(path, "/request/verification_plan/plan");
            assert_eq!(
                reason,
                format!("`Safe` names a {form}, not a verification plan")
            );
        }
    }

    /// A real plan output-owner refusal remains typed at
    /// the command boundary and retains the output owner's stage limit.
    #[test]
    #[trace("FR-255-AC-68")]
    #[trace("FR-255-AC-81")]
    #[trace("TC-721")]
    fn plan_output_admission_refusal_keeps_its_typed_owner_failure() {
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

        let mut exact = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 6 });
        exact.admit_projected_nodes(4).unwrap();
        exact.admit_projected_nodes(2).unwrap();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 5 });
        owner.admit_projected_nodes(4).unwrap();
        let failure = owner.admit_projected_nodes(2).unwrap_err();
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let cause = super::plan_refusal(
            fsl_foundation::diagnostic::StageFailure::Refused(
                fsl_analyze::plan::PlanRefusal::OutputAdmission(failure),
            ),
            &ctx,
        );
        assert_eq!(cause.code(), Code::StageLimitExceeded);
        let error = super::super::RunError::new(
            fsl_replay::Operation::Execute,
            cause,
            crate::Sources::default(),
        );
        assert_eq!(error.category().exit_code(), 22);
        let envelope = error.value().unwrap();
        assert_eq!(envelope["cause"], "node-count-exceeded");
        assert_eq!(envelope["details"]["setting"], "output.projected_nodes");
        assert_eq!(envelope["details"]["bound"], "5");
        assert_eq!(envelope["details"]["actual"], "6");
        assert!(matches!(
            error.cause,
            RunCause::PlanOutputAdmission(
                fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes {
                    limit: 5,
                    consumed: 4,
                    requested: 2,
                }
            )
        ));
    }

    #[trace("FR-753-AC-11")]
    #[test]
    fn source_plan_admission_cancellation_keeps_its_original_command_cause() {
        let cancel = filament_exact::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        for original in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let cause = super::plan_refusal(
                fsl_foundation::diagnostic::StageFailure::Cancelled(original),
                &ctx,
            );
            assert_eq!(cause.code(), Code::Cancelled);
            let RunCause::SpineRun(failure) = cause else {
                panic!("the original cancellation retains the existing spine owner");
            };
            assert_eq!(failure.category().exit_code(), 22);
            assert!(matches!(
                *failure,
                fsl_replay::spine::RunRefusal::Cancelled(actual) if actual == original
            ));
        }
    }
}
