// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650 and FR-805: the plan search behind the native-run
//! `synthesis` member, for a declaration whose grammar is a model object
//! type.
//!
//! The member is read by [`PlanRequest`], the model and the initial snapshot
//! are admitted into a [`ModelSystem`], the declaration's checked goal and
//! objective judge the plan through [`CheckedPlanReader`], and
//! [`fsl_analyze::plan_search::search`] settles the result, which
//! [`plan_request::plan_outcome`] writes as the `filament.plan-outcome/v1`
//! document.

use fsl_replay::plan_certificate::{PlanStep, RetainedPlanSemanticIncomplete, RuleStop};

use filament_exact::{Cancel, Stop};
use fsl_analyze::analyze::document::{DocumentSelection, SubjectSelection};
use fsl_analyze::plan_adapter::{
    PlanAdapterError, PlanExecutionError, PlanObjective, PlanRenderFailure,
};
use fsl_analyze::plan_search::{PlanLengths, PlanResult, PlanSearchError, PlanStopCause};
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    declaration_identity_text, typed_value_json, ExpansionLimits, ModelCheckInput, ModelSimState,
    ModelSimulationRequest, ModelSystem,
};
use fsl_foundation::Code;
use fsl_package::CheckedPackage;
use fsl_replay::plan_certificate::{CheckedPlanReader, PlanReaderError};
use fsl_replay::{OutcomeDiagnostic, OutcomeLocus};
use fsl_replay_base::limits::ValueLimitsExt as _;
use fsl_semantics::check::CheckedSynthesis;
use fsl_semantics::model::observation::{AdmissionRecord, DocumentProvision, PathStep};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value as Json};

use super::analyze::deadline::RouteDeadline;
use super::overrides::{effective_limits, stated_emit, RequestLimits, RunRoute};
use super::plan_request::{
    self, OutcomeHeader, PlanRequest, PlanRequestRefusal, RenderedPlan, RenderedStep,
    NATIVE_RUN_POINTER,
};
use super::{Intake, RunCause};

/// What a plan run reads of the request and the checked package.
pub(super) struct PlanRun<'r, 'i> {
    /// The checked package identity the outcome names.
    pub package_name: &'r str,
    /// The authored name of the selected declaration.
    pub declaration: &'r str,
    /// The checked package the declaration belongs to.
    pub package: &'r CheckedPackage,
    /// The selected declaration.
    pub checked: &'r CheckedSynthesis,
    /// The engine set selected by this native run.
    pub engines: &'r fsl_analyze::analyze::Engines,
    /// The caller's cancellation token for this native run.
    pub cancel: &'r Cancel,
    /// The checked package's emitted node identities.
    pub wire: &'r fsl_package_base::wire_id::WireGraph,
    /// The synthesis request node used as the generated plan goal.
    pub synthesis_node: &'r filament_exact::NodeKey,
    /// The `synthesis` member as the caller sent it.
    pub member: &'r Json,
    /// The domain packages of the request's models, by identity.
    pub packages: &'r fsl_semantics::model::intake::ModelPackageInput,
    /// The request's files.
    pub intake: &'r mut Intake<'i>,
}

struct HybridPlanContext<'r> {
    package_name: &'r str,
    declaration: &'r str,
    package: &'r CheckedPackage,
    checked: &'r CheckedSynthesis,
    engines: &'r fsl_analyze::analyze::Engines,
    cancel: &'r Cancel,
    /// The value limits the hybrid plan evaluates under.
    value: filament_exact::ValueLimits,
    wire: &'r fsl_package_base::wire_id::WireGraph,
    synthesis_node: &'r filament_exact::NodeKey,
}

fn refusal(pointer: &str, cause: &'static str, reason: impl Into<String>) -> RunCause {
    RunCause::SynthesisRequest {
        last_stage: None,
        path: pointer.to_owned(),
        code: Code::InvalidRuntimeInput,
        cause,
        reason: reason.into(),
    }
}

fn request_refusal(refusal: PlanRequestRefusal) -> RunCause {
    RunCause::SynthesisRequest {
        last_stage: None,
        reason: refusal.to_string(),
        path: refusal.pointer,
        code: Code::InvalidRuntimeInput,
        cause: refusal.cause.name(),
    }
}

#[implements("FR-1013-AC-4")]
fn read_initial_snapshot(
    intake: &mut Intake<'_>,
    file: &str,
) -> Result<fsl_replay::spine::SuppliedObservation, RunCause> {
    let bytes = intake.file(file, intake.remaining)?;
    fsl_replay::spine::SuppliedObservation::from_document("synthesis.initial", bytes).map_err(
        |error| RunCause::SynthesisSnapshot {
            file: file.to_owned(),
            record: Box::new(AdmissionRecord {
                catalog: filament_semantic_value::catalog::CatalogCode::new(
                    Code::InvalidRuntimeInput.as_str(),
                    "invalid-value",
                ),
                fields: std::collections::BTreeMap::from([("schema_reason", error.reason)]).into(),
                path: error
                    .at
                    .strip_prefix("observations.synthesis.initial.")
                    .into_iter()
                    .flat_map(|member| member.split('.'))
                    .map(|member| PathStep::Field(member.to_owned()))
                    .collect(),
                kernel: None,
            }),
        },
    )
}

#[implements("FR-1013-AC-4")]
pub(super) fn snapshot_diagnostic(
    file: &str,
    record: &AdmissionRecord,
    admission_message: impl FnOnce() -> String,
) -> OutcomeDiagnostic {
    let request_pointer = "/request/synthesis/initial";
    let snapshot_pointer = fsl_replay_base::outcome::locus::snapshot_admission_pointer(record);
    let reason = record.fields.get("schema_reason");
    let snapshot_located = !snapshot_pointer.is_empty() || reason.is_some();
    let pointer = if snapshot_located {
        snapshot_pointer
    } else {
        request_pointer.to_owned()
    };
    let message = match reason {
        Some(reason) if pointer.is_empty() => format!("invalid initial snapshot {file}: {reason}"),
        Some(reason) => format!("invalid initial snapshot {file} at {pointer}: {reason}"),
        None => admission_message(),
    };
    OutcomeDiagnostic::new(
        Some(record.catalog.cause()),
        record.catalog.code(),
        Some(OutcomeLocus::Input {
            operand: file.to_owned(),
            member: None,
            pointer: Some(pointer),
        }),
        message,
    )
    .with_details(
        snapshot_located.then(|| Map::from_iter([("pointer".to_owned(), json!(request_pointer))])),
    )
}

#[implements("FR-1012-AC-12")]
fn read_request(
    member: &Json,
    checked: &CheckedSynthesis,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    stop: impl FnOnce(Stop) -> RunCause,
) -> Result<PlanRequest, RunCause> {
    let request = PlanRequest::read(member, NATIVE_RUN_POINTER, bounds, storage).map_err(
        |error| match error {
            plan_request::PlanRequestReadError::Refused(refusal) => request_refusal(refusal),
            plan_request::PlanRequestReadError::Stopped(stopped) => stop(stopped),
        },
    )?;
    request
        .check_grammar(checked.is_hybrid_plan(), NATIVE_RUN_POINTER)
        .map_err(request_refusal)?;
    Ok(request)
}

/// Ask the analyze adapter to convert the checked domain to plan lengths.
fn lengths(checked: &CheckedSynthesis) -> Result<PlanLengths, RunCause> {
    fsl_analyze::plan_adapter::plan_lengths(checked).map_err(lengths_failure)
}

fn lengths_failure(error: fsl_analyze::plan_adapter::PlanLengthsError) -> RunCause {
    let reason = match error {
        fsl_analyze::plan_adapter::PlanLengthsError::NonIntegerDomain => {
            "the plan lengths are not a finite integer range"
        }
        fsl_analyze::plan_adapter::PlanLengthsError::OutOfRange => {
            "the plan lengths exceed 64 bits"
        }
        fsl_analyze::plan_adapter::PlanLengthsError::Empty => "the plan lengths are empty",
    };
    refusal("/request/synthesis/declaration", "invalid-value", reason)
}

/// Build the outcome objective from the checked declaration in the analyze adapter.
fn objective(
    package: &CheckedPackage,
    package_name: &str,
    checked: &CheckedSynthesis,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    stop_cause: impl FnOnce(Stop) -> RunCause,
) -> Result<PlanObjective, RunCause> {
    fsl_analyze::plan_adapter::objective(package, package_name, checked, bounds, storage)
        .map_err(|error| objective_failure(error, stop_cause))
}

fn objective_failure(
    error: fsl_analyze::plan_adapter::PlanObjectiveError,
    stop_cause: impl FnOnce(Stop) -> RunCause,
) -> RunCause {
    match error {
        fsl_analyze::plan_adapter::PlanObjectiveError::Stopped(original) => stop_cause(original),
        fsl_analyze::plan_adapter::PlanObjectiveError::MissingTimeSource => refusal(
            "/request/synthesis/declaration/objective",
            "invalid-value",
            "the timed plan objective has no time source",
        ),
        fsl_analyze::plan_adapter::PlanObjectiveError::UnitUnresolved => {
            RunCause::SynthesisRequest {
                last_stage: None,
                path: "/request/synthesis".to_owned(),
                code: Code::RuntimeInvariant,
                cause: "objective-unit-unresolved",
                reason: "the checked objective's quantity unit has no source name".to_owned(),
            }
        }
    }
}

/// The plan's value limits: its eight request entries over the finite defaults.
pub(super) fn plan_value_limits(request: &PlanRequest) -> filament_exact::ValueLimits {
    let mut limits = fsl_replay_base::limits::default_value_limits();
    for (setting, bound) in &request.accounting {
        if let Some(field) = fsl_foundation::value_limit_field(&mut limits, *setting) {
            *field = bound.get();
        }
    }
    limits
}

/// Run `plan` over the plan synthesis.
#[implements(
    "FR-1012-AC-12",
    "FR-1012-AC-13",
    "FR-1012-AC-14",
    "FR-1013-AC-3",
    "FR-569-AC-9",
    "FR-480-AC-2"
)]
#[implements("FR-755-AC-2", "FR-755-AC-4")]
#[ix_trace_rs::string_edge]
#[implements("FR-262-AC-14", "FR-1037-AC-4")]
pub(super) fn run(
    plan: PlanRun<'_, '_>,
    overrides: &super::RequestOverrides<'_>,
    deadline: &RouteDeadline<'_>,
    #[cfg(feature = "test-support")] plan_fault: Option<&fsl_analyze::plan_search::PlanFault>,
) -> super::Result<(u8, Json)> {
    let PlanRun {
        package_name,
        declaration,
        package,
        checked,
        engines,
        cancel,
        wire,
        synthesis_node,
        member,
        packages,
        intake,
    } = plan;
    let request = read_request(member, checked, intake.bounds(), intake.storage(), |stop| {
        intake.stop(stop)
    })
    .map_err(super::synthesis::after_package_read)?;
    if checked.is_hybrid_plan() {
        let output_bytes = match stated_emit(overrides) {
            Some(bound) => bound,
            None => u64::try_from(intake.remaining).map_err(|_| {
                method_failure(
                    "the source intake byte allowance exceeds the native emit limit representation",
                )
            })?,
        };
        let mut output_owner = super::package_run::output_owner();
        let value = effective_limits(
            RunRoute::PlanSynthesis,
            RequestLimits {
                value_limits: overrides.value_limits_over(plan_value_limits(&request)),
                observation: None,
            },
            overrides,
        )?
        .value;
        return run_hybrid_plan(
            HybridPlanContext {
                package_name,
                declaration,
                package,
                checked,
                engines,
                cancel,
                value,
                wire,
                synthesis_node,
            },
            &request,
            deadline,
            &mut output_owner,
            output_bytes,
        );
    }
    let lengths = lengths(checked).map_err(super::synthesis::after_package_read)?;
    let Some(initial) = request.initial.as_deref() else {
        return Err(super::synthesis::after_package_read(refusal(
            &format!("{NATIVE_RUN_POINTER}/initial"),
            "missing-member",
            "a plan over a state model needs its initial snapshot",
        )));
    };

    // The initial snapshot is the plan's initial state and its universe.
    let read = read_initial_snapshot(intake, initial)?;
    let selection = DocumentSelection {
        authority: read.reference.authority.clone(),
        identity: read.reference.identity.clone(),
    };
    let mut documents = DocumentProvision::default();
    documents.insert(read.reference, read.bytes);
    let subject = SubjectSelection {
        initial_states: vec![selection.clone()],
        universes: vec![selection],
        ..SubjectSelection::default()
    };
    let binding = subject
        .binding_with_source_packages(
            packages,
            &documents,
            package.checker_record().source_packages(),
        )
        .map_err(|ambiguity| RunCause::SynthesisSnapshot {
            file: initial.to_owned(),
            record: Box::new(ambiguity.admission_record()),
        })?;
    let effective = effective_limits(
        RunRoute::PlanSynthesis,
        RequestLimits {
            value_limits: overrides.value_limits_over(plan_value_limits(&request)),
            observation: None,
        },
        overrides,
    )?;
    let limits = effective.value;
    let emit_output_bytes = match stated_emit(overrides) {
        Some(bound) => bound,
        None => u64::try_from(intake.remaining).map_err(|_| {
            method_failure(
                "the source intake byte allowance exceeds the native emit limit representation",
            )
        })?,
    };
    let model = ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: effective.spine.model,
            observation: effective.observation,
            expansion: ExpansionLimits { max_candidates: 0 },
            emit: fsl_package_base::EmitLimits::new(emit_output_bytes).with_use_location_limits(
                effective.spine.package.use_location_steps,
                effective.spine.package.use_location_storage,
            ),
        },
    };
    // The plan search is its own route root: the request's value limits over
    // the run's cancellation handle, which the route deadline trips.
    let bounds = fsl_replay_spine::route::route_bounds(limits, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let (mut result, rendered) = fsl_analyze::plan_adapter::execute_plan_with(
        fsl_analyze::plan_adapter::PlanExecutionInput::new(
            package,
            checked,
            model,
            &request.policy,
            lengths,
            request.limits,
            cancel,
            &mut ctx,
            #[cfg(feature = "test-support")]
            plan_fault,
            #[cfg(not(feature = "test-support"))]
            None,
        ),
        |system, rules, result, render_ctx| {
            render(
                Some(package.checked().scope()),
                system,
                rules,
                result,
                render_ctx.bounds(),
                render_ctx.builder(),
            )
        },
    )
    .or_else(|failure| {
        let failure = match failure {
            PlanRenderFailure::Analysis(failure) => *failure,
            PlanRenderFailure::Render(error) => return Err(render_failure(error, &ctx)),
        };
        let failure = match failure {
            PlanExecutionError::Search(PlanAdapterError::Search(PlanSearchError::RuleStopped(
                stop,
            ))) => return Err(plan_failure(PlanSearchError::RuleStopped(stop))),
            other => other,
        };
        Err(match failure {
            fsl_analyze::plan_adapter::PlanExecutionError::Model(error) => match error {
                fsl_analyze::plan_adapter::PlanModelError::MissingModelAlias => {
                    method_failure("the checked plan grammar has no model alias")
                }
                fsl_analyze::plan_adapter::PlanModelError::MissingModel => {
                    method_failure("the checked plan grammar has no admitted model")
                }
                fsl_analyze::plan_adapter::PlanModelError::InvalidCheckedPlan(reason) => {
                    method_failure(reason)
                }
                fsl_analyze::plan_adapter::PlanModelError::InitialExpansion(error) => {
                    plan_failure(error)
                }
                fsl_analyze::plan_adapter::PlanModelError::PopulationOutOfBound {
                    population,
                    count,
                    maximum,
                } => population_bound_failure(initial, population, count, maximum),
                fsl_analyze::plan_adapter::PlanModelError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record)
                    | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record),
                ) => RunCause::SynthesisSnapshot {
                    file: initial.to_owned(),
                    record,
                },
                fsl_analyze::plan_adapter::PlanModelError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Stopped(stop),
                ) => super::ctx_stop(&ctx, stop),
                fsl_analyze::plan_adapter::PlanModelError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Recorded(record),
                ) => super::ctx_stop_record(record),
                fsl_analyze::plan_adapter::PlanModelError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Fault(_),
                ) => method_failure("initial snapshot admission violated its invariant"),
            },
            fsl_analyze::plan_adapter::PlanExecutionError::Policy {
                position,
                name: _,
                code,
                cause,
                reason,
            } => RunCause::SynthesisRequest {
                last_stage: None,
                path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                code,
                cause,
                reason,
            },
            fsl_analyze::plan_adapter::PlanExecutionError::PolicyPopulation(identity) => {
                policy_population_failure(initial, identity)
            }
            fsl_analyze::plan_adapter::PlanExecutionError::Search(error) => match error {
                fsl_analyze::plan_adapter::PlanAdapterError::Source(error) => {
                    source_failure(error, initial, package, intake, &ctx)
                }
                fsl_analyze::plan_adapter::PlanAdapterError::EvaluationFault(fault) => {
                    RunCause::SynthesisRequest {
                        last_stage: None,
                        path: "/request/synthesis".to_owned(),
                        code: Code::RuntimeInvariant,
                        cause: "evaluation-fault",
                        reason: format!("a checked plan expression faulted: {fault}"),
                    }
                }
                fsl_analyze::plan_adapter::PlanAdapterError::Search(error) => plan_failure(error),
            },
        })
    })?;

    let objective = objective(
        package,
        package_name,
        checked,
        intake.bounds(),
        intake.storage(),
        |stop| intake.stop(stop),
    )?;
    let header = OutcomeHeader {
        package: package_name,
        declaration,
        objective: &objective,
        limits: &request.limits,
    };
    let output_storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        emit_output_bytes,
    );
    let document = plan_request::plan_outcome(
        header,
        &mut result,
        rendered.as_ref(),
        Some(&mut super::package_run::output_owner()),
        intake.bounds(),
        &output_storage,
    )
    .map_err(plan_failure)?;
    Ok((plan_request::exit_code(result.status), document))
}

#[implements("FR-1012-AC-13")]
fn policy_population_failure(initial: &str, identity: String) -> RunCause {
    RunCause::SynthesisSnapshot {
        file: initial.to_owned(),
        record: Box::new(fsl_semantics::model::observation::AdmissionRecord {
            catalog: filament_semantic_value::catalog::CatalogCode::new(
                "incomplete_population",
                "missing-required-artifact",
            ),
            fields: std::collections::BTreeMap::from([("population", identity)]).into(),
            path: Vec::new(),
            kernel: None,
        }),
    }
}

/// Run one state-model synthesis over an already admitted strict package.
#[allow(clippy::too_many_arguments)]
pub(super) fn run_package(
    bare: &fsl_package::BarePackage<'_>,
    claim: &filament_contract_model::ClaimNameRow,
    member: &Json,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    intake: &mut Intake<'_>,
    overrides: &super::RequestOverrides<'_>,
    cancel: &Cancel,
    #[cfg(feature = "test-support")] plan_fault: Option<&fsl_analyze::plan_search::PlanFault>,
) -> super::Result<(u8, Json)> {
    use fsl_analyze::plan_adapter::{
        execute_package_plan_with, package_objective, plan_length_range, PlanAdapterError,
        PlanExecutionError, PlanModelError, PlanRenderFailure,
    };
    use fsl_eval::simulation::model::PackageModelInput;
    let request = PlanRequest::read(
        member,
        NATIVE_RUN_POINTER,
        intake.bounds(),
        intake.storage(),
    )
    .map_err(|error| match error {
        plan_request::PlanRequestReadError::Refused(refusal) => request_refusal(refusal),
        plan_request::PlanRequestReadError::Stopped(stop) => intake.stop(stop),
    })
    .map_err(super::synthesis::after_package_read)?;
    request
        .check_grammar(false, NATIVE_RUN_POINTER)
        .map_err(request_refusal)
        .map_err(super::synthesis::after_package_read)?;
    let initial = request.initial.as_deref().ok_or_else(|| {
        super::synthesis::after_package_read(refusal(
            &format!("{NATIVE_RUN_POINTER}/initial"),
            "missing-member",
            "a plan over a state model needs its initial snapshot",
        ))
    })?;
    intake.admit_additional_file(super::FileCategory::Observation)?;
    let read = read_initial_snapshot(intake, initial)?;
    let selection = DocumentSelection {
        authority: read.reference.authority.clone(),
        identity: read.reference.identity.clone(),
    };
    let mut documents = DocumentProvision::default();
    documents.insert(read.reference, read.bytes);
    let subject = SubjectSelection {
        initial_states: vec![selection.clone()],
        universes: vec![selection],
        ..SubjectSelection::default()
    };
    let effective = effective_limits(
        RunRoute::PackagePlanSynthesis,
        RequestLimits {
            value_limits: overrides.value_limits_over(plan_value_limits(&request)),
            observation: None,
        },
        overrides,
    )?;
    let limits = effective.value;
    let identity = fsl_foundation::Setting::IdentityInputBytes;
    let identity = filament_semantic_value::identity_limits::IdentityLimits {
        input_bytes: overrides
            .limits
            .and_then(|limits| limits.get(&identity).copied())
            .or_else(|| identity.default_bound())
            .ok_or_else(|| method_failure("identity encoding has no published default bound"))?,
    };
    let emit_output_bytes = stated_emit(overrides).map_or_else(
        || {
            u64::try_from(intake.remaining)
                .map_err(|_| method_failure("native output allowance overflow"))
        },
        Ok,
    )?;
    let package = bare.package().name();
    // The package plan search is its own route root: the request's value
    // limits over the run's cancellation handle.
    let bounds = fsl_replay_spine::route::route_bounds(limits, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let (mut result, rendered, objective) = {
        let owner = PackageModelInput::of_bounded(
            bare,
            packages,
            effective.spine.model,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|original| {
            super::analyze::package_input_refusal(original, package, |stop| {
                super::ctx_stop(&ctx, stop)
            })
        })?
        .with_reference_budget(
            std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
                ctx.bounds(),
                ctx.builder(),
            )),
            identity,
        );
        let projected = owner
            .project_plan(bare, &claim.declaration, &mut ctx)
            .map_err(|original| {
                super::analyze::package_input_refusal(original, package, |stop| {
                    super::ctx_stop(&ctx, stop)
                })
            })?;
        let objective = package_objective(
            bare,
            owner.refinement_world(),
            &projected,
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(|error| {
            objective_failure(error, |stop| super::package_run::route_stop(&ctx, stop))
        })?;
        let lengths = plan_length_range(projected.domain()).map_err(lengths_failure)?;
        let input = owner.input();
        let binding = subject
            .binding_with_source_packages(packages, &documents, input.source_packages)
            .map_err(|ambiguity| RunCause::SynthesisSnapshot {
                file: initial.to_owned(),
                record: Box::new(ambiguity.admission_record()),
            })?;
        let model = ModelSimulationRequest {
            input,
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial,
            universes: binding.universes,
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: effective.spine.model,
                observation: effective.observation,
                expansion: ExpansionLimits { max_candidates: 0 },
                emit: fsl_package_base::EmitLimits::new(emit_output_bytes)
                    .with_use_location_limits(
                        effective.spine.package.use_location_steps,
                        effective.spine.package.use_location_storage,
                    ),
            },
        };
        let (result, rendered) = execute_package_plan_with(
            &owner,
            &claim.declaration,
            &claim.name,
            &projected,
            model,
            &request.policy,
            fsl_analyze::plan_search::PlanSearchRequest {
                lengths,
                limits: request.limits,
                cancel,
                #[cfg(feature = "test-support")]
                fault: plan_fault,
                #[cfg(not(feature = "test-support"))]
                fault: None,
            },
            &mut ctx,
            |system, rules, result, render_ctx| {
                render(
                    None,
                    system,
                    rules,
                    result,
                    render_ctx.bounds(),
                    render_ctx.builder(),
                )
            },
        )
        .or_else(|error| match error {
            PlanRenderFailure::Render(original) => Err(render_failure(original, &ctx)),
            PlanRenderFailure::Analysis(original) => Err(match *original {
                PlanExecutionError::Search(PlanAdapterError::Search(
                    PlanSearchError::RuleStopped(stop),
                )) => plan_failure(PlanSearchError::RuleStopped(stop)),
                PlanExecutionError::Policy {
                    position,
                    code,
                    cause,
                    reason,
                    ..
                } => RunCause::SynthesisRequest {
                    last_stage: None,
                    path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                    code,
                    cause,
                    reason,
                },
                PlanExecutionError::PolicyPopulation(identity) => {
                    policy_population_failure(initial, identity)
                }
                PlanExecutionError::Model(PlanModelError::Admission(
                    fsl_semantics::model::observation::AdmissionFailure::Refused(record),
                )) if !record.path.is_empty() || record.fields.contains_key("path") => {
                    RunCause::SynthesisSnapshot {
                        file: initial.to_owned(),
                        record,
                    }
                }
                PlanExecutionError::Model(PlanModelError::Admission(original)) => {
                    super::analyze::package_input_refusal(
                        fsl_eval::simulation::model::PendingPackageForm::Model(original),
                        package,
                        |stop| super::ctx_stop(&ctx, stop),
                    )
                }
                PlanExecutionError::Model(PlanModelError::PopulationOutOfBound {
                    population,
                    count,
                    maximum,
                }) => population_bound_failure(initial, population, count, maximum),
                PlanExecutionError::Model(PlanModelError::InitialExpansion(original)) => {
                    plan_failure(original)
                }
                PlanExecutionError::Search(PlanAdapterError::Source(
                    PlanReaderError::PackageInput(original),
                ))
                | PlanExecutionError::Search(PlanAdapterError::Search(
                    PlanSearchError::PackageInput(original),
                )) => super::analyze::package_input_refusal(*original, package, |stop| {
                    super::ctx_stop(&ctx, stop)
                }),
                PlanExecutionError::Search(PlanAdapterError::Search(
                    PlanSearchError::PackagePolicy(original),
                )) => super::package_run::clause_form_not_read(&ctx, *original),
                PlanExecutionError::Search(PlanAdapterError::Source(
                    PlanReaderError::PackageUnsupported(reason),
                )) => RunCause::SynthesisRequest {
                    last_stage: Some(fsl_replay::OutcomeStage::S5),
                    path: format!("{NATIVE_RUN_POINTER}/declaration"),
                    code: Code::UnsupportedConstruct,
                    cause: "not-yet-implemented",
                    reason,
                },
                PlanExecutionError::Search(PlanAdapterError::Source(PlanReaderError::Stopped(
                    stop,
                ))) => RunCause::NativeStop(stop),
                PlanExecutionError::Search(PlanAdapterError::Search(original)) => {
                    plan_failure(original)
                }
                original => method_failure(&original.to_string()),
            }),
        })?;
        (result, rendered, objective)
    };
    let output_storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        emit_output_bytes,
    );
    let document = plan_request::plan_outcome(
        OutcomeHeader {
            package,
            declaration: &claim.name,
            objective: &objective,
            limits: &request.limits,
        },
        &mut result,
        rendered.as_ref(),
        Some(&mut super::package_run::output_owner()),
        ctx.bounds(),
        &output_storage,
    )
    .map_err(plan_failure)?;
    Ok((plan_request::exit_code(result.status), document))
}

#[implements("FR-1013-AC-2", "FSpec-FR-806-AC-4")]
fn population_bound_failure(
    initial: &str,
    population: impl std::fmt::Display,
    count: usize,
    maximum: u64,
) -> RunCause {
    RunCause::SynthesisSnapshot {
        file: initial.to_owned(),
        record: Box::new(fsl_semantics::model::observation::AdmissionRecord {
            catalog: filament_semantic_value::catalog::CatalogCode::new(
                "cardinality_out_of_bound",
                "above-maximum",
            ),
            fields: std::collections::BTreeMap::from([
                ("population", population.to_string()),
                ("count", count.to_string()),
                ("maximum", maximum.to_string()),
            ])
            .into(),
            path: Vec::new(),
            kernel: None,
        }),
    }
}

#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
#[implements("FR-1021-AC-3")]
#[implements("FR-262-AC-14", "FR-1037-AC-4")]
fn run_hybrid_plan(
    context: HybridPlanContext<'_>,
    request: &PlanRequest,
    deadline: &RouteDeadline<'_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    output_bytes: u64,
) -> super::Result<(u8, Json)> {
    let HybridPlanContext {
        package_name,
        declaration,
        package,
        checked,
        engines,
        cancel,
        value,
        wire,
        synthesis_node,
    } = context;
    let bounds = fsl_replay_spine::route::route_bounds(value, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let objective = objective(
        package,
        package_name,
        checked,
        ctx.bounds(),
        ctx.builder(),
        |stop| super::package_run::route_stop(&ctx, stop),
    )?;
    let header = OutcomeHeader {
        package: package_name,
        declaration,
        objective: &objective,
        limits: &request.limits,
    };
    let Some(grid) = request.dwell_grid.as_ref() else {
        return Err(super::synthesis::after_package_read(request_refusal(
            PlanRequestRefusal {
                pointer: format!("{NATIVE_RUN_POINTER}/dwell_grid"),
                cause: super::plan_request::PlanRequestCause::MissingMember,
            },
        )));
    };
    let deadline_ms = Some(u64::try_from(deadline.remaining().as_millis()).unwrap_or(u64::MAX));
    // The hybrid plan is its own route root over the run's cancellation
    // handle, which the route deadline trips.
    let execution = fsl_analyze::hybrid_plan_adapter::execute_hybrid_plan(
        fsl_analyze::hybrid_plan_adapter::ExecuteHybridPlanRequest {
            package,
            checked,
            engines,
            exec: &ctx,
            wire,
            synthesis_node,
            grid,
            deadline_ms,
        },
    )
    .map_err(|failure| match failure {
        fsl_analyze::hybrid_plan_adapter::HybridPlanExecutionFailure::Invariant(message) => {
            method_failure(message)
        }
        fsl_analyze::hybrid_plan_adapter::HybridPlanExecutionFailure::Stopped(stop) => {
            RunCause::NativeStop(stop)
        }
        fsl_analyze::hybrid_plan_adapter::HybridPlanExecutionFailure::InvalidTrace {
            code,
            pointer,
        } => refusal(&pointer, "invalid-result", format!("{code}: {pointer}")),
    })?;
    match execution {
        fsl_analyze::hybrid_plan_adapter::HybridPlanExecution::Unsupported { reason } => {
            let outcome = plan_request::unsupported_outcome(header, reason);
            Ok((plan_request::UNSUPPORTED_EXIT, outcome))
        }
        fsl_analyze::hybrid_plan_adapter::HybridPlanExecution::Plan {
            mut result,
            rendered,
        } => {
            let rendered = rendered
                .map(
                    |rendered: fsl_analyze::hybrid_plan_adapter::HybridPlanRender| {
                        let (initial_mode, target_mode, steps) = rendered.into_parts();
                        let steps = steps
                            .into_iter()
                            .map(|step: fsl_analyze::hybrid_plan_adapter::HybridPlanStep| {
                                let (operation, delay) = step.into_parts();
                                let numerator = delay
                                    .numerator()
                                    .to_decimal_text(ctx.bounds(), ctx.builder())?;
                                let denominator = delay
                                    .denominator()
                                    .to_decimal_text(ctx.bounds(), ctx.builder())?;
                                Ok::<_, Stop>(RenderedStep {
                                    operation,
                                    arguments: Vec::new(),
                                    receiver: None,
                                    outcome_ordinal: None,
                                    delay: Some(json!({
                                        "type": "rational",
                                        "numerator": numerator.as_str(),
                                        "denominator": denominator.as_str(),
                                    })),
                                })
                            })
                            .collect::<Result<Vec<_>, Stop>>()?;
                        Ok::<_, Stop>(RenderedPlan {
                            steps,
                            states: vec![
                                json!({"mode": initial_mode}),
                                json!({"mode": target_mode}),
                            ],
                        })
                    },
                )
                .transpose()
                .map_err(|stop| super::ctx_stop(&ctx, stop))?;
            let output_admission = if matches!(
                result.cause,
                Some(fsl_analyze::plan_search::PlanStopCause::Cancelled(_))
            ) {
                None
            } else {
                Some(output_owner)
            };
            let output_storage = filament_exact::StorageBudget::new(
                filament_exact::StorageClass::Builder,
                output_bytes,
            );
            let outcome = plan_request::plan_outcome(
                header,
                &mut result,
                rendered.as_ref(),
                output_admission,
                ctx.bounds(),
                &output_storage,
            )
            .map_err(plan_failure)?;
            Ok((plan_request::exit_code(result.status), outcome))
        }
    }
}

/// Preserve a capability refusal at the checked objective's authored source
/// location; every other source-plan error retains its request refusal.
#[implements("FR-262-AC-14", "FSpec-FR-806-AC-9")]
fn source_failure(
    error: PlanReaderError,
    initial: &str,
    package: &CheckedPackage,
    intake: &Intake<'_>,
    ctx: &EvalContext<'_>,
) -> RunCause {
    let error = match error {
        PlanReaderError::Policy(fsl_eval::automaton::PolicyStateError::Stopped(record)) => {
            return super::ctx_stop_record(record);
        }
        PlanReaderError::Stopped(stop) => return super::ctx_stop(ctx, stop),
        PlanReaderError::Policy(policy) => {
            return plan_rule_failure(Box::new(RuleStop::NativePolicy(policy)));
        }
        PlanReaderError::Native(stop) => match stop {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                return super::ctx_stop_record(record);
            }
            fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes } => {
                return RunCause::NativeConstruction {
                    requested: requested_bytes,
                    location: None,
                };
            }
            fsl_eval::simulation::ExpansionFailure::Fault(_) => {
                return method_failure("ordinary native reservation unexpectedly denied");
            }
            fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(failure) => {
                return method_failure(&format!("native predicate provider failure {failure:?}"));
            }
        },
        error => error,
    };
    let location = match &error {
        PlanReaderError::Native(stop) => {
            return match stop.allocation_requested() {
                Some(requested) => RunCause::NativeConstruction {
                    requested,
                    location: None,
                },
                None => method_failure("ordinary native reservation unexpectedly denied"),
            };
        }
        PlanReaderError::Policy(_) | PlanReaderError::Stopped(_) => {
            unreachable!("stops and policy errors are returned before source lookup")
        }
        PlanReaderError::UnsupportedForm { location, .. } => location,
        PlanReaderError::UnsupportedResultDomain { location, .. } => location,
        PlanReaderError::NotAPlan(_)
        | PlanReaderError::UnknownOperation(_)
        | PlanReaderError::PackageInput(_)
        | PlanReaderError::PackageUnsupported(_) => {
            return method_failure(&error.to_string());
        }
        PlanReaderError::ConflictingIdentity(conflict) => {
            return match conflict.admission_failure() {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record) => {
                    RunCause::SynthesisSnapshot {
                        file: initial.to_owned(),
                        record,
                    }
                }
                fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
                    super::ctx_stop(ctx, stop)
                }
                fsl_semantics::model::observation::AdmissionFailure::Recorded(record) => {
                    super::ctx_stop_record(record)
                }
                _ => method_failure("a conflicting identity was not an admission refusal"),
            };
        }
    };
    let (feature, declaration, profile) = match &error {
        PlanReaderError::UnsupportedResultDomain {
            declaration,
            profile,
            ..
        } => (
            Some(
                "finite native plan result-set generation for non-enumerable result types"
                    .to_owned(),
            ),
            Some(declaration.clone()),
            Some(profile.clone()),
        ),
        _ => (None, None, None),
    };
    let broken = || RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis/declaration".to_owned(),
        code: Code::RuntimeInvariant,
        cause: "evaluation-fault",
        reason: "the checked objective has no admitted source locus".to_owned(),
    };
    let Some(region) = package.checker_record().region(location) else {
        return broken();
    };
    let Some(source) = intake
        .sources
        .iter()
        .find(|source| source.reference() == region.source())
    else {
        return broken();
    };
    let Some(span) = source.render(&region) else {
        return broken();
    };
    RunCause::SynthesisUnsupported {
        diagnostic: fsl_foundation::diagnostic::error(
            source,
            Code::UnsupportedConstruct,
            fsl_foundation::Phase::Evaluate,
            span.start.byte,
            span.end.byte,
            error.to_string(),
        ),
        feature,
        declaration,
        profile,
    }
}

/// Keep native allocation requests and locations; replay failures are method
/// failures (FSpec FR-650), and other search failures remain invariant faults.
#[implements("FR-262-AC-14", "FR-286-AC-43")]
#[implements("FR-259-AC-7")]
#[implements("FR-1012-AC-19")]
fn plan_failure(error: PlanSearchError<RuleStop>) -> RunCause {
    use fsl_eval::simulation::model::ClauseOutcome;
    let error = match error {
        PlanSearchError::RuleStopped(stop) => return plan_rule_failure(stop),
        PlanSearchError::Encoding(original) => return RunCause::PlanEncoding(original),
        PlanSearchError::Kernel(original) => match physical_failure(&original) {
            Some(cause) => return cause,
            None => PlanSearchError::Kernel(original),
        },
        PlanSearchError::NativeEvaluation(outcome) => match *outcome {
            fsl_eval::simulation::model::ClauseOutcome::Allocation {
                requested,
                location,
            } => {
                return RunCause::NativeConstruction {
                    requested,
                    location,
                }
            }
            other => PlanSearchError::NativeEvaluation(Box::new(other)),
        },
        PlanSearchError::RetainedNativeEvaluation(original)
            if matches!(
                &*original,
                fsl_eval::simulation::model::ClauseOutcome::Allocation { .. }
            ) =>
        {
            return RunCause::NativeConstructionRetained(original);
        }
        PlanSearchError::RetainedNativeEvaluation(original)
            if matches!(
                &*original,
                ClauseOutcome::KernelRefused(_)
                    | ClauseOutcome::FamilyRefused(_)
                    | ClauseOutcome::Stopped(_)
            ) =>
        {
            return RunCause::PlanTimedPredicate(original);
        }
        other => other,
    };
    if let PlanSearchError::Expansion(stop) = &error {
        if let Some(requested) = stop.allocation_requested() {
            return RunCause::NativeConstruction {
                requested,
                location: None,
            };
        }
    }
    RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis".to_owned(),
        code: Code::RuntimeInvariant,
        cause: match error {
            PlanSearchError::ReplayFailed { .. } | PlanSearchError::ReplayRejected(_) => {
                "replay-failed"
            }
            _ => "search-failed",
        },
        reason: error.to_string(),
    }
}

#[implements("FR-262-AC-14", "FR-286-AC-43", "FR-259-AC-7", "FR-1012-AC-19")]
fn plan_rule_failure(stop: Box<RuleStop>) -> RunCause {
    use fsl_eval::{
        automaton::{AutomatonError, PolicyStateError},
        simulation::model::{ClauseOutcome, ModelKeyError, SharedClauseOutcome, TimedStop},
        temporal::TemporalRefusal,
    };

    match *stop {
        RuleStop::UnsupportedTimedPolicy { ordinal, form } => RunCause::SynthesisRequest {
            last_stage: None,
            path: format!("{NATIVE_RUN_POINTER}/policy/{ordinal}"),
            code: Code::UnsupportedConstruct,
            cause: "not-yet-implemented",
            reason: form.to_string(),
        },
        RuleStop::NativePolicy(PolicyStateError::NativeKey(ModelKeyError::Transition(
            original,
        ))) => RunCause::PlanTransition(original),
        RuleStop::NativePolicy(PolicyStateError::NativeKey(ModelKeyError::TransitionIdentity(
            original,
        ))) => RunCause::PlanTransitionIdentity(original),
        RuleStop::Kernel(ref original) => match physical_failure(original) {
            Some(cause) => cause,
            None => plan_rule_invariant(stop),
        },
        RuleStop::Temporal(TemporalRefusal::Encoding(original)) => RunCause::PlanEncoding(original),
        RuleStop::NativeTimed(TimedStop::PredicateReadingRefused(original)) => match &*original {
            ClauseOutcome::Allocation { .. } => RunCause::NativeConstructionShared(original),
            _ => RunCause::PlanTimedPredicate(SharedClauseOutcome::from_reading(original)),
        },
        RuleStop::NativeTimed(TimedStop::PredicateAllocation {
            requested,
            location,
        }) => RunCause::NativeConstruction {
            requested,
            location,
        },
        RuleStop::NativeConstruction(ref original) => match original.allocation_requested() {
            Some(requested) => RunCause::NativeConstruction {
                requested,
                location: None,
            },
            None => plan_rule_invariant(stop),
        },
        RuleStop::NativePolicy(
            ref refusal @ (PolicyStateError::UnsupportedGoalComparison
            | PolicyStateError::Automaton(
                AutomatonError::PastOverFuture
                | AutomatonError::RepeatedPunctualInterval
                | AutomatonError::ClockLimit { .. },
            )),
        ) => RunCause::SynthesisRequest {
            last_stage: Some(fsl_replay::OutcomeStage::S5),
            path: NATIVE_RUN_POINTER.to_owned(),
            code: Code::UnsupportedConstruct,
            cause: "not-yet-implemented",
            reason: refusal.to_string(),
        },
        _ => plan_rule_invariant(stop),
    }
}

#[implements("FR-1012-AC-19")]
fn plan_rule_invariant(stop: Box<RuleStop>) -> RunCause {
    RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis".to_owned(),
        code: Code::RuntimeInvariant,
        cause: "search-failed",
        reason: PlanSearchError::RuleStopped(stop).to_string(),
    }
}

/// The outcome of a physical kernel failure in the plan's native storage: an
/// unrepresentable layout keeps its requested size, an allocator denial its
/// requested bytes. `None` for any other kernel refusal.
#[implements("FR-286-AC-43", "FR-1012-AC-19")]
fn physical_failure(original: &Stop) -> Option<RunCause> {
    use filament_exact::{Needed, PhysicalStop};
    match original {
        Stop::Physical(PhysicalStop::Capacity { requested }) => {
            Some(RunCause::PlanStorageCapacity {
                requested: match requested {
                    Needed::Exact(bytes) | Needed::AtLeast(bytes) => {
                        usize::try_from(*bytes).unwrap_or(usize::MAX)
                    }
                    Needed::Unrepresentable => usize::MAX,
                },
            })
        }
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => Some(
            RunCause::PlanEncoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: *requested_bytes,
            }),
        ),
        _ => None,
    }
}

/// The reported plan as the outcome document writes it.
#[implements("FR-1012-AC-2")]
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn render<'a, T: fsl_eval::value::PlanTerms<'a>>(
    scope: Option<&filament_checked::model::scope::CheckedScopeView>,
    system: &ModelSystem<'_>,
    rules: &CheckedPlanReader<'a, T>,
    result: &PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<RenderedPlan>, PlanRenderError> {
    let reported_plan: Option<&fsl_analyze::plan_search::ReportedPlan<PlanStep>> =
        result.plan.as_ref();
    let Some(reported) = reported_plan else {
        return Ok(None);
    };
    let steps = reported
        .steps
        .iter()
        .map(|step| {
            let operation = rules.operation(step).ok_or_else(|| {
                PlanRenderError::Run(method_failure("a reported step has no admitted operation"))
            })?;
            if operation.name().is_empty() || operation.parameters().len() != step.arguments().len()
            {
                return Err(PlanRenderError::Run(method_failure(
                    "a reported step violates its admitted operation signature",
                )));
            }
            let arguments = operation
                .parameters()
                .iter()
                .zip(step.arguments())
                .map(|((name, _), text)| {
                    let value = rendered_argument(text)?;
                    Ok((name.clone(), value))
                })
                .collect::<Result<_, PlanRenderError>>()?;
            let delay = rules
                .timed_delay(step)
                .map(|(delay, unit)| {
                    let numerator = delay.numerator().to_decimal_text(bounds, storage)?;
                    let denominator = delay.denominator().to_decimal_text(bounds, storage)?;
                    Ok::<_, filament_exact::Stop>(json!({
                        "type": "rational",
                        "numerator": numerator.as_str(),
                        "denominator": denominator.as_str(),
                        "unit": unit,
                    }))
                })
                .transpose()
                .map_err(PlanRenderError::Stopped)?;
            Ok(RenderedStep {
                operation: operation.name().to_owned(),
                arguments,
                delay,
                receiver: step.receiver().map(rendered_argument).transpose()?,
                outcome_ordinal: step.outcome_ordinal(),
            })
        })
        .collect::<Result<_, PlanRenderError>>()?;
    let states = reported
        .states
        .iter()
        .map(|state| {
            state_document(system, scope, state).ok_or_else(|| {
                PlanRenderError::Run(method_failure("a reported plan state cannot be rendered"))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(RenderedPlan { steps, states }))
}

#[derive(Debug)]
enum PlanRenderError {
    Run(RunCause),
    Stopped(Stop),
}

fn render_failure(error: PlanRenderError, ctx: &EvalContext<'_>) -> RunCause {
    match error {
        PlanRenderError::Run(cause) => cause,
        PlanRenderError::Stopped(stop) => super::package_run::route_stop(ctx, stop),
    }
}

/// A reported step argument or receiver in FSpec FR-181's wire form: the
/// engine holds an object identity as its key text, the wire as the lowercase
/// hexadecimal of its UTF-8 bytes.
#[implements("FR-741-AC-7")]
fn rendered_argument(text: &str) -> Result<Json, PlanRenderError> {
    let value: Json = serde_json::from_str(text).map_err(|_| {
        PlanRenderError::Run(method_failure(
            "a reported argument is not canonical typed JSON",
        ))
    })?;
    if !value.is_object() || value.get("type").and_then(Json::as_str).is_none() {
        return Err(PlanRenderError::Run(method_failure(
            "a reported argument has no typed value",
        )));
    }
    fsl_replay::shared_wire::typed_value_wire(text).map_err(|_| {
        PlanRenderError::Run(method_failure(
            "a reported argument has an identity with no spelling",
        ))
    })
}

fn method_failure(reason: &str) -> RunCause {
    RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis".to_owned(),
        code: Code::RuntimeInvariant,
        cause: "evaluation-fault",
        reason: reason.to_owned(),
    }
}

/// A state as a `filament.state.snapshot/v1` object world, its values in
/// FSpec FR-181's typed form.
#[implements("FR-1012-AC-2")]
fn state_document(
    system: &ModelSystem<'_>,
    scope: Option<&filament_checked::model::scope::CheckedScopeView>,
    state: &ModelSimState,
) -> Option<Json> {
    let mut populations = Vec::new();
    for (population, objects) in &state.state().populations {
        let mut listed = Vec::new();
        for (key, object) in objects.iter() {
            let mut fields = Map::new();
            for field in system.fields_of(&object.type_identity)? {
                if let Some(value) = object.fields.get(&field.key) {
                    fields.insert(
                        field.name.clone(),
                        match scope {
                            Some(scope) => typed_value_json(
                                value,
                                scope.types(),
                                scope.variant_types(),
                                scope.enums(),
                            )?,
                            None => system.typed_value(value)?,
                        },
                    );
                }
            }
            listed.push(json!({
                "key": key.as_ref(),
                "type": declaration_identity_text(&object.type_identity)?,
                "fields": fields,
            }));
        }
        populations.push(json!({
            "population": declaration_identity_text(population)?,
            "complete": true,
            "objects": listed,
        }));
    }
    Some(json!({
        "format": "filament.state.snapshot/v1",
        "populations": populations,
    }))
}

#[cfg(test)]
mod tests {
    use fsl_replay_base::test_support::prelude::FixtureContext;
    use ix_trace_rs::trace;

    use super::*;

    /// An identity allowance is the original calling-stage limit, including
    /// its full counter and locus, rather than a plan method failure.
    #[test]
    #[trace("FR-259-AC-7", "FR-096-AC-2", "FR-096-AC-7", "FR-1012-AC-19")]
    fn plan_identity_encoding_limit_keeps_its_original_stage_fields_and_locus() {
        use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded, Locus};
        use fsl_foundation::setting::Setting;
        for direct in [false, true] {
            let actual = u128::from(u64::MAX) + 1;
            let limit =
                LimitExceeded::new(Setting::IdentityInputBytes, 7, actual).at(Some(Locus::Input {
                    operand: "snapshot.json".to_owned(),
                    member: None,
                    pointer: Some("/populations/0/objects/0".parse().unwrap()),
                }));
            let original = EncodingRefusal::Limit(limit);
            let cause = plan_failure(if direct {
                PlanSearchError::Encoding(original)
            } else {
                PlanSearchError::RuleStopped(Box::new(RuleStop::Temporal(
                    fsl_eval::temporal::TemporalRefusal::Encoding(original),
                )))
            });
            assert_eq!(cause.code(), Code::StageLimitExceeded);
            let error = super::super::RunError::new(
                fsl_replay::Operation::Analyze,
                cause,
                crate::Sources::default(),
            );
            let document =
                crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
            let diagnostic = &document["diagnostics"][0];
            assert_eq!(diagnostic["code"], "stage_limit_exceeded");
            assert_eq!(diagnostic["cause"], "input-bytes-exceeded");
            assert_eq!(
                diagnostic["details"],
                json!({
                    "kind": "input-bytes-exceeded", "bound": "7",
                    "actual": actual.to_string(), "setting": "identity.input_bytes",
                })
            );
            assert_eq!(
                diagnostic["locus"],
                json!({
                    "kind": "input", "operand": "snapshot.json", "member": null,
                    "pointer": "/populations/0/objects/0",
                })
            );
            let rendered = super::super::output::error(&error, false).unwrap();
            assert_eq!(rendered["stage"], "evaluate");
            assert_eq!(rendered["code"], diagnostic["code"]);
            assert_eq!(rendered["cause"], diagnostic["cause"]);
            for field in ["kind", "bound", "actual", "setting"] {
                assert_eq!(rendered["details"][field], diagnostic["details"][field]);
            }
            assert_eq!(rendered["details"]["locus"], diagnostic["locus"]);
        }
    }

    /// Physical failure and a value with no canonical encoding remain
    /// different native outcomes, without fabricated limit fields.
    #[test]
    #[trace("FR-262-AC-14", "FR-259-AC-7", "FR-1012-AC-19")]
    fn plan_identity_encoding_failures_keep_allocation_and_value_refusal_distinct() {
        use fsl_foundation::diagnostic::EncodingRefusal;
        for direct in [false, true] {
            for (original, code, cause, requested) in [
                (
                    EncodingRefusal::Allocation { requested: 4096 },
                    Code::ResourceExhausted,
                    "allocation-failed",
                    Some("4096"),
                ),
                (
                    EncodingRefusal::NoEncoding(
                        "the original native value has no canonical key".to_owned(),
                    ),
                    Code::InvalidRuntimeInput,
                    "invalid-value",
                    None,
                ),
            ] {
                let stopped = plan_failure(if direct {
                    PlanSearchError::Encoding(original)
                } else {
                    PlanSearchError::RuleStopped(Box::new(RuleStop::Temporal(
                        fsl_eval::temporal::TemporalRefusal::Encoding(original),
                    )))
                });
                assert_eq!(stopped.code(), code);
                let error = super::super::RunError::new(
                    fsl_replay::Operation::Analyze,
                    stopped,
                    crate::Sources::default(),
                );
                let document =
                    crate::outcome_format::outcome_document_value(&error.outcome_document())
                        .unwrap();
                let diagnostic = &document["diagnostics"][0];
                assert_eq!(diagnostic["code"], code.as_str());
                assert_eq!(diagnostic["cause"], cause);
                for field in ["bound", "actual", "setting"] {
                    assert!(diagnostic["details"].get(field).is_none());
                }
                assert_eq!(diagnostic["details"]["requested"].as_str(), requested);
                let rendered = super::super::output::error(&error, false).unwrap();
                assert_eq!(rendered["stage"], "evaluate");
                assert_eq!(rendered["code"], diagnostic["code"]);
                assert_eq!(rendered["cause"], diagnostic["cause"]);
                if requested.is_some() {
                    assert_eq!(rendered["details"], diagnostic["details"]);
                } else {
                    assert!(diagnostic["details"].is_null());
                    assert_eq!(rendered["details"], json!({}));
                }
            }
        }
    }

    /// Supplied native records exercise the transport boundary, not an allocator fixture.
    #[test]
    #[trace("FR-286-AC-43", "FR-1012-AC-19")]
    fn plan_storage_capacity_keeps_the_requested_bytes_in_both_codecs() {
        use filament_exact::{Needed, PhysicalStop};

        let capacity = || {
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Exact(4096),
            })
        };
        for original in [
            PlanSearchError::Kernel(Box::new(capacity())),
            PlanSearchError::RuleStopped(Box::new(RuleStop::Kernel(capacity()))),
        ] {
            let error = super::super::RunError::new(
                fsl_replay::Operation::Analyze,
                plan_failure(original),
                crate::Sources::default(),
            );
            let document =
                crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
            let diagnostic = &document["diagnostics"][0];
            assert_eq!(diagnostic["code"], "resource_exhausted");
            assert_eq!(diagnostic["cause"], "reservation-size-overflow");
            assert_eq!(diagnostic["details"], json!({"requested": "4096"}));
            let legacy = super::super::output::error(&error, false).unwrap();
            assert_eq!(legacy["stage"], "evaluate");
            assert_eq!(legacy["code"], diagnostic["code"]);
            assert_eq!(legacy["cause"], diagnostic["cause"]);
            assert_eq!(legacy["details"], diagnostic["details"]);
        }
    }

    /// Supplied native records exercise the transport boundary, not an allocator fixture.
    #[test]
    #[trace("FR-262-AC-14")]
    fn native_plan_failure_retains_request_and_original_point() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};

        let point = ExpressionLocation::at(ExpressionOwner::Expression, &[1, 2]);
        let original = fsl_eval::simulation::model::ClauseOutcome::Allocation {
            requested: usize::MAX,
            location: Some(point.clone()),
        };
        match plan_failure(PlanSearchError::NativeEvaluation(Box::new(original))) {
            RunCause::NativeConstruction {
                requested,
                location: Some(location),
            } => {
                assert_eq!(requested, usize::MAX);
                assert_eq!(location, point);
                assert!(location.shares_chain_with(&point));
            }
            other => panic!("original clause allocation was relabelled: {other:?}"),
        }
        let stop = || fsl_eval::simulation::ExpansionFailure::allocation(17);
        for original in [
            PlanSearchError::Expansion(Box::new(stop())),
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeConstruction(Box::new(stop())))),
        ] {
            assert!(matches!(
                plan_failure(original),
                RunCause::NativeConstruction {
                    requested: 17,
                    location: None
                },
            ));
        }
    }

    #[test]
    #[trace("FR-262-AC-14", "FR-286-AC-43")]
    fn retained_native_plan_failure_preserves_allocation_denial() {
        use std::sync::Arc;

        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};

        let point = ExpressionLocation::at(ExpressionOwner::Expression, &[2, 1]);
        let original = Arc::new(ClauseOutcome::Allocation {
            requested: 8193,
            location: Some(point.clone()),
        });
        let retained = SharedClauseOutcome::from_shared("goal".to_owned(), original);
        let error = super::super::RunError {
            operation: fsl_replay::Operation::Execute,
            recording_retained: None,
            cause: plan_failure(PlanSearchError::RetainedNativeEvaluation(retained)),
            sources: crate::Sources::default(),
        };
        let RunCause::NativeConstructionRetained(retained) = &error.cause else {
            panic!("retained allocation must keep its whole native owner: {error:?}");
        };
        let ClauseOutcome::Allocation {
            requested,
            location: Some(location),
        } = &**retained
        else {
            panic!("the native owner must retain its original allocation payload");
        };
        assert_eq!(*requested, 8193);
        assert_eq!(location, &point);
        assert!(location.shares_chain_with(&point));
        let document = crate::outcome_format::outcome_document_value(&error.outcome_document())
            .expect("native error output");
        assert_eq!(document["category"], "incomplete");
        assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
        assert_eq!(document["diagnostics"][0]["details"]["requested"], "8193");
        assert!(document["diagnostics"][0]["details"]
            .get("location")
            .is_some());
        assert!(document["diagnostics"][0]["details"].get("bound").is_none());
        assert!(document["diagnostics"][0]["details"]
            .get("setting")
            .is_none());
    }

    #[test]
    #[trace("FR-262-AC-14", "FR-286-AC-43")]
    fn retained_native_plan_failure_sufficient_control_keeps_nonallocation_errors() {
        use std::sync::Arc;

        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};

        let original = Arc::new(ClauseOutcome::NotBoolean);
        let retained = SharedClauseOutcome::from_shared("goal".to_owned(), original);
        assert!(matches!(
            plan_failure(PlanSearchError::RetainedNativeEvaluation(retained)),
            RunCause::SynthesisRequest {
                code: Code::RuntimeInvariant,
                cause: "search-failed",
                ..
            }
        ));
        let owned = PlanSearchError::NativeEvaluation(Box::new(ClauseOutcome::NotBoolean));
        assert!(matches!(
            plan_failure(owned),
            RunCause::SynthesisRequest {
                code: Code::RuntimeInvariant,
                cause: "search-failed",
                ..
            }
        ));
    }

    #[test]
    #[trace("FR-262-AC-14", "FR-286-AC-43")]
    fn native_plan_allocations_preserve_owned_and_retained_location_storage() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};
        use std::sync::Arc;

        for retained in [false, true] {
            let location = ExpressionLocation::at(ExpressionOwner::Expression, &[4, 1]);
            let original_chain = location.chain_address();
            let original = Arc::new(ClauseOutcome::Allocation {
                requested: 4096,
                location: Some(location),
            });
            let original_pointer = Arc::as_ptr(&original);
            let cause = if retained {
                let source =
                    SharedClauseOutcome::from_shared("clause/pre".into(), Arc::clone(&original));
                plan_failure(PlanSearchError::RetainedNativeEvaluation(source))
            } else {
                let location = ExpressionLocation::at(ExpressionOwner::Expression, &[4, 1]);
                let original_chain = location.chain_address();
                let cause = plan_failure(PlanSearchError::NativeEvaluation(Box::new(
                    ClauseOutcome::Allocation {
                        requested: 4096,
                        location: Some(location),
                    },
                )));
                let RunCause::NativeConstruction {
                    requested: 4096,
                    location: Some(location),
                } = &cause
                else {
                    panic!("the owned native allocation moves without changing classification");
                };
                assert_eq!(location.chain_address(), original_chain);
                cause
            };
            assert_eq!(cause.code(), Code::ResourceExhausted);
            let error = super::super::RunError {
                operation: fsl_replay::Operation::Analyze,
                recording_retained: None,
                cause,
                sources: crate::Sources::default(),
            };
            if retained {
                let RunCause::NativeConstructionRetained(actual) = &error.cause else {
                    panic!("the complete original conjunction handle must be retained");
                };
                assert!(std::ptr::eq(&**actual, original_pointer));
                let ClauseOutcome::Allocation {
                    requested,
                    location: Some(location),
                } = &**actual
                else {
                    panic!("the retained payload is the original physical failure");
                };
                assert_eq!(*requested, 4096);
                assert_eq!(location.chain_address(), original_chain);
                assert_eq!(location.origin, ExpressionOwner::Expression);
                assert_eq!(location.depth(), 2);
                assert_eq!(location.last_index(), Some(1));
            }
            let document =
                crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
            assert_eq!(document["last_stage"], serde_json::Value::Null);
            assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
            assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
            assert_eq!(document["diagnostics"][0]["details"]["requested"], "4096");
            assert!(document["diagnostics"][0]["details"]["location"].is_object());
            let rendered = super::super::output::error(&error, false)
                .expect("the original allocation has its native codec");
            assert_eq!(rendered["stage"], "evaluate");
            assert_eq!(rendered["code"], "resource_exhausted");
            assert_eq!(rendered["cause"], "allocation-failed");
            assert_eq!(rendered["details"], document["diagnostics"][0]["details"]);
        }
    }

    #[test]
    #[trace("FR-1012-AC-19", "FR-286-AC-43")]
    fn plan_predicate_refusals_keep_original_kernel_fields_on_both_wire_routes() {
        use filament_exact::{NodeKey, PathSegment, Refusal, UniverseId};
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome, TimedStop};
        use std::sync::Arc;

        let fixture = FixtureContext::new();
        let key = |name: &str| {
            NodeKey::construct(
                "plan".to_owned(),
                vec![PathSegment::Text(name.to_owned())],
                0,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("a bounded plan node key")
        };
        let required = key("required");
        let supplied = key("supplied");
        let required_universe =
            UniverseId::construct(required, fixture.bounds(), fixture.storage())
                .expect("the required universe is bounded");
        let supplied_universe =
            UniverseId::construct(supplied, fixture.bounds(), fixture.storage())
                .expect("the supplied universe is bounded");
        let refusal = Arc::new(ClauseOutcome::KernelRefused(Refusal::ForeignReference {
            required: required_universe,
            supplied: supplied_universe,
        }));
        let stopped = [
            PlanSearchError::RetainedNativeEvaluation(SharedClauseOutcome::from_shared(
                "pre".to_owned(),
                Arc::clone(&refusal),
            )),
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeTimed(
                TimedStop::PredicateReadingRefused(Arc::clone(&refusal)),
            ))),
        ];
        for native in stopped {
            let error = super::super::RunError {
                operation: fsl_replay::Operation::Analyze,
                recording_retained: None,
                cause: plan_failure(native),
                sources: crate::Sources::default(),
            };
            let RunCause::PlanTimedPredicate(original) = &error.cause else {
                panic!("the native predicate refusal must survive: {error:?}");
            };
            assert!(std::ptr::eq(&**original, Arc::as_ptr(&refusal)));
            let legacy = error.value().unwrap();
            assert_eq!(legacy["code"], "foreign_reference", "{legacy}");
            assert_eq!(legacy["cause"], "foreign-universe", "{legacy}");
            assert_eq!(
                legacy["details"]["required"].as_str(),
                Some("plan:[\"required\",]:0")
            );
            assert_eq!(
                legacy["details"]["supplied"].as_str(),
                Some("plan:[\"supplied\",]:0")
            );
            let document =
                crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
            let diagnostic = &document["diagnostics"][0];
            assert_eq!(diagnostic["code"], legacy["code"]);
            assert_eq!(diagnostic["cause"], legacy["cause"]);
            assert_eq!(diagnostic["details"], legacy["details"]);
        }
    }

    #[test]
    #[trace("FR-262-AC-14", "FR-286-AC-43")]
    fn retained_nonallocation_plan_sources_never_become_allocator_failures() {
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};
        use std::sync::Arc;
        let original = Arc::new(ClauseOutcome::NotBoolean);
        let source =
            || SharedClauseOutcome::from_shared("clause/pre".into(), Arc::clone(&original));
        assert!(matches!(
            plan_failure(PlanSearchError::RetainedNativeEvaluation(source())),
            RunCause::SynthesisRequest {
                code: Code::RuntimeInvariant,
                cause: "search-failed",
                ..
            }
        ));
        let error = super::super::RunError {
            operation: fsl_replay::Operation::Analyze,
            recording_retained: None,
            cause: RunCause::NativeConstructionRetained(source()),
            sources: crate::Sources::default(),
        };
        assert_eq!(error.cause.code(), Code::RuntimeInvariant);
        let RunCause::NativeConstructionRetained(actual) = &error.cause else {
            unreachable!()
        };
        assert!(std::ptr::eq(&**actual, Arc::as_ptr(&original)));
        assert!(super::super::output::error(&error, false).is_err());
        let document =
            crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
        assert_eq!(document["category"], "internal-failure");
        assert_eq!(document["diagnostics"][0]["code"], "runtime_invariant");
        assert_eq!(
            document["diagnostics"][0]["cause"],
            "established-invariant-broken"
        );
    }

    #[test]
    fn reported_argument_corruption_is_a_method_failure() {
        for text in ["{", "null", "[]", "{}"] {
            let failure = rendered_argument(text)
                .expect_err("a reported argument must retain its typed value");
            assert!(matches!(
                failure,
                super::PlanRenderError::Run(RunCause::SynthesisRequest {
                    last_stage: None,
                    code: Code::RuntimeInvariant,
                    cause: "evaluation-fault",
                    ..
                })
            ));
        }
        assert_eq!(
            rendered_argument(r#"{"type":"integer","value":"3"}"#).unwrap(),
            json!({"type":"integer", "value":"3"})
        );
    }

    /// FR-741-AC-7: a plan step's receiver reads as the FR-181 reference with the
    /// lowercase hexadecimal identity, as an argument holding one does.
    #[trace("FR-741-AC-7")]
    #[test]
    fn a_reported_reference_is_written_with_its_hex_identity() {
        let reference = |identity: &str| {
            format!(
                r#"{{"type":"reference","universe":{{"package":"p","path":["model"],"ordinal":0}},"object_type":{{"owner_effective_type":null,"original":{{"package":"p","node":"ix://p/T"}}}},"identity":"{identity}"}}"#
            )
        };
        let written = rendered_argument(&reference("m")).expect("a reference is spelled");
        assert_eq!(written["identity"], "6d");
        assert_eq!(written["type"], "reference");
    }
}
