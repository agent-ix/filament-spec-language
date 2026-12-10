// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650 and FR-805: the plan search behind the native-run
//! `synthesis` member, for a declaration whose grammar is a model object
//! type.
//!
//! The member is read by [`PlanRequest`], the model and the initial snapshot
//! are admitted into a [`ModelSystem`], the declaration's checked goal and
//! objective judge the plan through [`SourcePlan`], and
//! [`fsl_analyze::plan_search::search`] settles the result, which
//! [`plan_request::plan_outcome`] writes as the `filament.plan-outcome/v1`
//! document.

use std::time::Duration;

use filament_exact::{Cancel, Integer, ValueType};
use fsl_analyze::analyze::document::{DocumentSelection, SubjectSelection};
use fsl_analyze::plan_search::{
    search, CheckedPackagePlanCertificateChecker, Direction, PlanExplored, PlanLengths, PlanResult,
    PlanSearchError, PlanSearchRequest, PlanStatus, ReportedPlan,
};
use fsl_analyze::plan_source::{PlanSourceError, SourcePlan};
use fsl_eval::simulation::model::{
    declaration_identity_text, typed_value_json, ExpansionLimits, ModelCheckInput, ModelSimState,
    ModelSimulationRequest, ModelSystem,
};
use fsl_foundation::Code;
use fsl_hybrid_reference::ScheduleFailure;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value as Json};

use super::analyze::deadline::with_deadline;
use super::overrides::{effective_limits, stated_emit, RequestLimits, RunRoute};
use super::plan_request::{
    self, OutcomeHeader, PlanObjective, PlanRequest, PlanRequestRefusal, RenderedPlan,
    RenderedStep, ValueForm, NATIVE_RUN_POINTER,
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
    pub wire: &'r fsl_semantics::check::wire_id::WireGraph,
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
    wire: &'r fsl_semantics::check::wire_id::WireGraph,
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

/// The plan lengths of the declaration's domain: a bounded range of
/// non-negative integers, which S3 has checked.
fn lengths(checked: &CheckedSynthesis) -> Result<PlanLengths, RunCause> {
    let ValueType::Int(domain) = checked.domain() else {
        return Err(refusal(
            "/request/synthesis/declaration",
            "invalid-value",
            "the plan lengths are not a finite integer range",
        ));
    };
    let bound = |value: &Integer| {
        value.to_u64().ok_or_else(|| {
            refusal(
                "/request/synthesis/declaration",
                "invalid-value",
                "the plan lengths exceed 64 bits",
            )
        })
    };
    PlanLengths::new(bound(domain.lower())?, bound(domain.upper())?).ok_or_else(|| {
        refusal(
            "/request/synthesis/declaration",
            "invalid-value",
            "the plan lengths are empty",
        )
    })
}

/// The objective as the outcome names it.
#[implements(
    "FSpec-FR-802-AC-3",
    "FSpec-FR-805-AC-7",
    "FSpec-FR-808-AC-1",
    "FSpec-FR-808-AC-2",
    "FSpec-FR-808-AC-3"
)]
fn objective(
    package: &CheckedPackage,
    package_name: &str,
    checked: &CheckedSynthesis,
) -> Result<PlanObjective, RunCause> {
    let (direction, expression, value_type) = match checked.objective() {
        None => (Direction::Minimize, "length", None),
        Some(body) => (
            match checked.objective_direction() {
                Some("maximize") => Direction::Maximize,
                _ => Direction::Minimize,
            },
            checked.objective_source().unwrap_or("length"),
            Some(body.root().value_type().clone()),
        ),
    };
    let form = match &value_type {
        Some(ValueType::Decimal(decimal)) => ValueForm::Decimal {
            scale: decimal.max_scale(),
        },
        Some(ValueType::Rational(_)) => ValueForm::Rational,
        Some(ValueType::Float(float)) => ValueForm::Float {
            width: float.width(),
        },
        Some(ValueType::Quantity(unit)) => quantity_value_form(package, package_name, unit)?,
        Some(ValueType::BoundedQuantity(quantity)) => {
            quantity_value_form(package, package_name, quantity.unit())?
        }
        Some(ValueType::CarriedQuantity(quantity)) => {
            quantity_value_form(package, package_name, quantity.unit())?
        }
        None if checked.plan().is_some()
            && checked
                .plan_facts()
                .is_some_and(|facts| facts.time_source().is_some()) =>
        {
            let source = checked
                .plan()
                .and(checked.plan_facts())
                .and_then(|facts| facts.time_source())
                .expect("timed plan objective has a time source");
            ValueForm::Quantity {
                unit: source.unit.clone(),
            }
        }
        _ => ValueForm::Integer,
    };
    Ok(PlanObjective {
        direction,
        expression: expression.to_owned(),
        form,
    })
}

#[implements("FSpec-FR-802-AC-3", "FSpec-FR-805-AC-7")]
fn quantity_value_form(
    package: &CheckedPackage,
    package_name: &str,
    unit: &filament_exact::UnitId,
) -> Result<ValueForm, RunCause> {
    fsl_semantics::model::observation::unit_name_of(
        package.graph().scope().types(),
        package_name,
        unit,
    )
    .map(|unit| ValueForm::Quantity { unit })
    .ok_or_else(|| RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis".to_owned(),
        code: Code::RuntimeInvariant,
        cause: "objective-unit-unresolved",
        reason: "the checked objective's quantity unit has no source name".to_owned(),
    })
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
    started: std::time::Instant,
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
    let request = PlanRequest::read(member, NATIVE_RUN_POINTER)
        .map_err(request_refusal)
        .map_err(super::synthesis::after_package_read)?;
    request
        .check_grammar(checked.is_hybrid_plan(), NATIVE_RUN_POINTER)
        .map_err(request_refusal)
        .map_err(super::synthesis::after_package_read)?;
    if checked.is_hybrid_plan() {
        let work_units = overrides
            .accounting_over(scalar_limits(
                &request,
                super::call_accounting(&super::wire::Accounting::default()),
            ))
            .work_units;
        let output_bytes = match stated_emit(overrides) {
            Some(bound) => bound,
            None => u64::try_from(intake.remaining).map_err(|_| {
                method_failure(
                    "the source intake byte allowance exceeds the native emit limit representation",
                )
            })?,
        };
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units,
                output_bytes,
            },
        );
        return run_hybrid_plan(
            HybridPlanContext {
                package_name,
                declaration,
                package,
                checked,
                engines,
                cancel,
                wire,
                synthesis_node,
            },
            &request,
            started,
            &mut output_owner,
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
    let bytes = intake.file(initial, intake.remaining)?;
    let read = fsl_replay::spine::SuppliedObservation::from_document("synthesis.initial", bytes)
        .map_err(|error| {
            refusal(
                &format!("{NATIVE_RUN_POINTER}/initial"),
                "invalid-value",
                error.reason,
            )
        })?;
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
        .binding_with_source_packages(packages, &documents, package.graph().source_packages())
        .map_err(|ambiguity| RunCause::SynthesisSnapshot {
            file: initial.to_owned(),
            record: Box::new(ambiguity.admission_record()),
        })?;
    let effective = effective_limits(
        RunRoute::PlanSynthesis,
        RequestLimits {
            accounting: scalar_limits(
                &request,
                super::call_accounting(&super::wire::Accounting::default()),
            ),
            observation: None,
        },
        overrides,
    )?;
    let limits = effective.accounting.0;
    let emit_output_bytes = match stated_emit(overrides) {
        Some(bound) => bound,
        None => u64::try_from(intake.remaining).map_err(|_| {
            method_failure(
                "the source intake byte allowance exceeds the native emit limit representation",
            )
        })?,
    };
    let model_alias = checked
        .grammar_model()
        .ok_or_else(|| method_failure("the checked plan grammar has no model alias"))?;
    let (system, checker_binding) = plan_model_and_checker_binding(
        package,
        model_alias,
        &binding,
        effective,
        limits,
        emit_output_bytes,
        initial,
    )?;
    // Source bounds are part of snapshot admission even when no expression
    // happens to call allInstances and observe the population's cardinality.
    use fsl_eval::simulation::TransitionSystem;
    for bound in package
        .graph()
        .population_bounds()
        .iter()
        .filter(|bound| bound.model() == model_alias)
    {
        let shape = checked
            .plan()
            .ok_or_else(|| method_failure("plan shape missing"))?
            .shape();
        let population = shape
            .populations()
            .iter()
            .find(|population| population.field() == bound.population().as_str())
            .ok_or_else(|| {
                method_failure("the checked population bound has no admitted plan population")
            })?;
        for state in system
            .try_initial()
            .map_err(|stop| plan_failure(PlanSearchError::Expansion(Box::new(stop))))?
        {
            let count = state
                .state()
                .populations
                .get(population.key())
                .map_or(0, |objects| objects.len());
            if u64::try_from(count).unwrap_or(u64::MAX) > bound.maximum() {
                return Err(RunCause::SynthesisSnapshot {
                    file: initial.to_owned(),
                    record: Box::new(fsl_semantics::model::observation::AdmissionRecord {
                        catalog: filament_semantic_value::catalog::CatalogCode::new(
                            "cardinality_out_of_bound",
                            "above-maximum",
                        ),
                        fields: std::collections::BTreeMap::from([
                            ("population", population.field().to_owned()),
                            ("count", count.to_string()),
                            ("maximum", bound.maximum().to_string()),
                        ]),
                        path: Vec::new(),
                        kernel: None,
                    }),
                });
            }
        }
    }

    let mut policies = Vec::with_capacity(request.policy.len());
    for (position, name) in request.policy.iter().enumerate() {
        let node = package
            .graph()
            .temporal_clauses()
            .iter()
            .find(|node| node.clause().name() == name)
            .ok_or_else(|| RunCause::SynthesisRequest {
                last_stage: None,
                path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                code: Code::MissingDeclaration,
                cause: "missing-name",
                reason: format!("no temporal clause is named `{name}`"),
            })?;
        let same_model = match (&node.clause().over().1, checked.grammar()) {
            (ValueType::Reference(over), ValueType::Reference(grammar)) => {
                let graph = package.graph();
                graph
                    .object_type_key(over.clone())
                    .zip(graph.object_type_key(grammar.clone()))
                    .is_some_and(|(over, grammar)| over.package == grammar.package)
            }
            _ => false,
        };
        if !same_model {
            return Err(RunCause::SynthesisRequest {
                last_stage: None,
                path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                code: Code::IllTyped,
                cause: "type-mismatch",
                reason: format!(
                    "the clause `{name}` is not over an object of the plan grammar's model"
                ),
            });
        }
        if lengths.max() > 0 && !SourcePlan::supports_positive_policy(node) {
            return Err(RunCause::SynthesisRequest {
                last_stage: None,
                path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                code: Code::UnsupportedConstruct,
                cause: "not-yet-implemented",
                reason: format!("positive-length policy `{name}` is outside the infinite-trace model-steps adapter"),
            });
        }
        policies.push(node);
    }
    for policy in &policies {
        if let Some(population) = system.unlisted_population_overlapping(&policy.clause().over().1)
        {
            let identity = if population.key.node.starts_with("ix://") {
                population.key.node.clone()
            } else {
                let package = population
                    .key
                    .package
                    .strip_prefix("ix://")
                    .unwrap_or(&population.key.package);
                format!("ix://{package}/{}", population.key.node)
            };
            return Err(RunCause::SynthesisSnapshot {
                file: initial.to_owned(),
                record: Box::new(fsl_semantics::model::observation::AdmissionRecord {
                    catalog: filament_semantic_value::catalog::CatalogCode::new(
                        "incomplete_population",
                        "missing-required-artifact",
                    ),
                    fields: std::collections::BTreeMap::from([("population", identity)]),
                    path: Vec::new(),
                    kernel: None,
                }),
            });
        }
    }
    let mut checker = CheckedPackagePlanCertificateChecker::new(
        package,
        checked,
        checker_binding,
        policies.clone(),
        limits,
    );
    let mut rules = SourcePlan::new(package, checked, &system, policies, limits)
        .map_err(|error| source_failure(error, initial, package, intake))?;
    let cancel = Cancel::new();
    system.cancel_plan_with(&cancel);
    let deadline = request
        .deadline_ms
        .map(|milliseconds| Duration::from_millis(milliseconds).saturating_sub(started.elapsed()));
    let result = with_deadline(&cancel, deadline, || {
        search(
            &system,
            &mut rules,
            &mut checker,
            PlanSearchRequest {
                lengths,
                limits: request.limits,
                cancel: &cancel,
                #[cfg(feature = "test-support")]
                fault: plan_fault,
                #[cfg(not(feature = "test-support"))]
                fault: None,
            },
        )
    });
    if let Some(fault) = rules.fault() {
        return Err(RunCause::SynthesisRequest {
            last_stage: None,
            path: "/request/synthesis".to_owned(),
            code: Code::RuntimeInvariant,
            cause: "evaluation-fault",
            reason: format!("a checked plan expression faulted: {fault}"),
        });
    }
    let mut result = result.map_err(plan_failure)?;

    let objective = objective(package, package_name, checked)?;
    let rendered = render(package, &system, &rules, &result)?;
    let header = OutcomeHeader {
        package: package_name,
        declaration,
        objective: &objective,
        limits: &request.limits,
    };
    let document = plan_request::plan_outcome(
        header,
        &mut result,
        rendered.as_ref(),
        Some(&mut fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: limits.work_units,
                output_bytes: emit_output_bytes,
            },
        )),
    )
    .map_err(plan_failure)?;
    Ok((plan_request::exit_code(result.status), document))
}

#[implements("FR-755-AC-2", "FR-755-AC-4", "FR-262-AC-14", "FR-1037-AC-4")]
fn plan_model_and_checker_binding<'a>(
    package: &'a CheckedPackage,
    model_alias: &str,
    binding: &fsl_replay::SubjectBinding<'a>,
    effective: fsl_replay::CallerLimits,
    limits: fsl_replay::ScalarLimits,
    emit_output_bytes: u64,
    initial: &str,
) -> super::Result<(ModelSystem<'a>, fsl_replay::PlanCertificateBinding<'a>)> {
    let model_identity = package
        .graph()
        .model_package_identity(model_alias)
        .ok_or_else(|| method_failure("the checked plan grammar has no admitted model"))?;
    let emit_limits = fsl_package::EmitLimits::new(emit_output_bytes).with_use_location_limits(
        effective.spine.package.use_location_work_units,
        effective.spine.package.use_location_storage,
    );
    let checker_binding = fsl_replay::PlanCertificateBinding {
        packages: binding.packages,
        normalization: effective.spine.model,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        expansion: ExpansionLimits { max_candidates: 0 },
        observation: effective.observation,
        emit: emit_limits.clone(),
    };
    let system = ModelSystem::over_model(
        ModelSimulationRequest {
            input: ModelCheckInput::source(package),
            packages: binding.packages,
            normalization: effective.spine.model,
            snapshots: binding.snapshots,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
            observation: effective.observation,
            // Source search, replay and certificate re-derivation use the
            // accounted native cursor exclusively. A legacy eager expansion
            // is denied rather than borrowing a planner work counter.
            expansion: ExpansionLimits { max_candidates: 0 },
            meter: limits,
            emit: emit_limits,
        },
        model_identity,
    )
    .map_err(|failure| match failure {
        fsl_semantics::model::observation::AdmissionFailure::Refused(record)
        | fsl_semantics::model::observation::AdmissionFailure::Incomplete(record) => {
            RunCause::SynthesisSnapshot {
                file: initial.to_owned(),
                record,
            }
        }
        fsl_semantics::model::observation::AdmissionFailure::Fault(_) => {
            method_failure("initial snapshot admission violated its invariant")
        }
    })?;
    Ok((system, checker_binding))
}

#[implements("FR-1021-AC-3", "FR-1021-AC-4", "FR-276-AC-7")]
#[implements("FR-1021-AC-3")]
#[implements("FR-262-AC-14", "FR-1037-AC-4")]
fn run_hybrid_plan(
    context: HybridPlanContext<'_>,
    request: &PlanRequest,
    started: std::time::Instant,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> super::Result<(u8, Json)> {
    let HybridPlanContext {
        package_name,
        declaration,
        package,
        checked,
        engines,
        cancel,
        wire,
        synthesis_node,
    } = context;
    let objective = objective(package, package_name, checked)?;
    let header = OutcomeHeader {
        package: package_name,
        declaration,
        objective: &objective,
        limits: &request.limits,
    };
    let model_name = checked
        .grammar_name()
        .rsplit("::")
        .next()
        .filter(|name| !name.is_empty())
        .ok_or_else(|| method_failure("the checked hybrid grammar has no model name"))?;
    let Some(model) = package
        .graph()
        .hybrid_models()
        .iter()
        .find(|model| model.name.as_str() == model_name)
    else {
        return Err(method_failure("the checked hybrid plan model is missing"));
    };
    let Some(goal_name) = checked.hybrid_goal_mode() else {
        let outcome = plan_request::unsupported_outcome(
            header,
            json!({"type": "unsupported_construct", "construct": "hybrid-plan-goal"}),
        );
        return Ok((plan_request::UNSUPPORTED_EXIT, outcome));
    };
    let Some(goal_mode) = model
        .modes
        .iter()
        .position(|mode| mode.name.as_str() == goal_name)
        .map(fsl_semantics::check::ModeIndex::new)
    else {
        let outcome = plan_request::unsupported_outcome(
            header,
            json!({"type": "unsupported_construct", "construct": "hybrid-plan-goal"}),
        );
        return Ok((plan_request::UNSUPPORTED_EXIT, outcome));
    };
    let Some(grid) = request.dwell_grid.as_ref() else {
        return Err(super::synthesis::after_package_read(request_refusal(
            PlanRequestRefusal {
                pointer: format!("{NATIVE_RUN_POINTER}/dwell_grid"),
                cause: super::plan_request::PlanRequestCause::MissingMember,
            },
        )));
    };
    let schedule = match fsl_hybrid_reference::one_step_schedule(
        package.graph(),
        model,
        goal_mode,
        grid,
        cancel,
    ) {
        Ok(schedule) => schedule,
        Err(ScheduleFailure::GridExhausted) => {
            let mut result = PlanResult {
                status: PlanStatus::Incomplete,
                plan: None,
                objective: None,
                bound: None,
                certificate: None,
                certified: false,
                explored: PlanExplored::default(),
                cause: Some(fsl_analyze::plan_search::PlanStopCause::GridExhausted {
                    dwell_grid: grid.clone(),
                }),
                negative_step: None,
            };
            let outcome = plan_request::plan_outcome(header, &mut result, None, Some(output_owner))
                .map_err(plan_failure)?;
            return Ok((plan_request::exit_code(result.status), outcome));
        }
        Err(ScheduleFailure::Cancelled(cause)) => {
            let mut result = PlanResult {
                status: PlanStatus::Incomplete,
                plan: None,
                objective: None,
                bound: None,
                certificate: None,
                certified: false,
                explored: PlanExplored::default(),
                cause: Some(fsl_analyze::plan_search::PlanStopCause::Cancelled(cause)),
                negative_step: None,
            };
            let outcome = plan_request::plan_outcome(header, &mut result, None, None)
                .map_err(plan_failure)?;
            return Ok((plan_request::exit_code(result.status), outcome));
        }
        Err(ScheduleFailure::Unsupported) => {
            let mut result = PlanResult {
                status: PlanStatus::Inconclusive,
                plan: None,
                objective: None,
                bound: None,
                certificate: None,
                certified: false,
                explored: PlanExplored::default(),
                cause: None,
                negative_step: None,
            };
            let outcome = plan_request::plan_outcome(header, &mut result, None, Some(output_owner))
                .map_err(plan_failure)?;
            return Ok((plan_request::exit_code(PlanStatus::Inconclusive), outcome));
        }
    };
    let deadline_ms = request
        .deadline_ms
        .map(|milliseconds| Duration::from_millis(milliseconds).saturating_sub(started.elapsed()))
        .map(|remaining| u64::try_from(remaining.as_millis()).unwrap_or(u64::MAX));
    let provider_request = fsl_replay::HybridPlanSolveRequest {
        graph: package.graph(),
        wire,
        model,
        synthesis: synthesis_node,
        schedule: &schedule,
        goal_mode,
        budget: fsl_replay::SolverBudget::default(),
        options: std::collections::BTreeMap::new(),
        deadline_ms,
    };
    let Some(answer) = engines.solve_hybrid_plan(&provider_request, cancel) else {
        let outcome = plan_request::unsupported_outcome(
            header,
            json!({"type": "unavailable-capability", "capability": "hybrid-plan-validation"}),
        );
        return Ok((plan_request::UNSUPPORTED_EXIT, outcome));
    };
    if let Err(trace_error) = answer.check_trace_bounds() {
        return Err(refusal(
            &trace_error.pointer,
            "invalid-result",
            format!("{}: {}", trace_error.code.as_str(), trace_error.pointer),
        ));
    }
    if let Some(cause) = cancel.cause() {
        let mut result = PlanResult {
            status: PlanStatus::Incomplete,
            plan: None,
            objective: None,
            bound: None,
            certificate: None,
            certified: false,
            explored: PlanExplored::default(),
            cause: Some(fsl_analyze::plan_search::PlanStopCause::Cancelled(cause)),
            negative_step: None,
        };
        let outcome = plan_request::plan_outcome(header, &mut result, None, Some(output_owner))
            .map_err(plan_failure)?;
        return Ok((plan_request::exit_code(result.status), outcome));
    }
    let elapsed = schedule
        .elapsed()
        .ok_or_else(|| method_failure("the hybrid schedule is malformed"))?;
    let validated = match answer.verdict {
        fsl_replay::HybridPlanVerdict::Validated => {
            answer.check_exact_certificate(&provider_request).is_ok()
        }
        fsl_replay::HybridPlanVerdict::Infeasible
        | fsl_replay::HybridPlanVerdict::Inconclusive
        | fsl_replay::HybridPlanVerdict::Unsupported(_) => false,
    };
    if !validated {
        let mut result = PlanResult {
            status: PlanStatus::Inconclusive,
            plan: None,
            objective: None,
            bound: None,
            certificate: None,
            certified: false,
            explored: PlanExplored::default(),
            cause: None,
            negative_step: None,
        };
        let outcome = plan_request::plan_outcome(header, &mut result, None, Some(output_owner))
            .map_err(plan_failure)?;
        return Ok((plan_request::exit_code(PlanStatus::Inconclusive), outcome));
    }
    let initial_mode = model.initial[0].mode;
    let target_mode = &model.modes[goal_mode.get()].name;
    let rendered = RenderedPlan {
        steps: schedule
            .dwells
            .iter()
            .zip(&schedule.target_modes)
            .map(|(dwell, target)| RenderedStep {
                operation: model.modes[target.get()].name.as_str().to_owned(),
                arguments: Vec::new(),
                receiver: None,
                outcome_ordinal: None,
                delay: Some(json!({
                    "type": "rational",
                    "numerator": dwell.numerator().as_big().to_string(),
                    "denominator": dwell.denominator().as_big().to_string(),
                })),
            })
            .collect(),
        states: vec![
            json!({"mode": model.modes[initial_mode.get()].name.as_str()}),
            json!({"mode": target_mode.as_str()}),
        ],
    };
    let length = u64::try_from(schedule.dwells.len()).unwrap_or(u64::MAX);
    let mut result = PlanResult {
        status: PlanStatus::Feasible,
        plan: Some(ReportedPlan {
            states: Vec::new(),
            scenarios: Vec::new(),
            steps: Vec::new(),
        }),
        objective: Some(filament_exact::Rational::from_integer(Integer::from(
            length,
        ))),
        bound: None,
        certificate: None,
        certified: true,
        explored: PlanExplored {
            states: 1,
            work: 1,
            nan_objectives: 0,
            undefined_objectives: 0,
        },
        cause: None,
        negative_step: None,
    };
    let _ = elapsed;
    let outcome =
        plan_request::plan_outcome(header, &mut result, Some(&rendered), Some(output_owner))
            .map_err(plan_failure)?;
    Ok((plan_request::exit_code(result.status), outcome))
}

/// The evaluation meter's limits: the plan request's `accounting` over the
/// defaults.
fn scalar_limits(
    request: &PlanRequest,
    defaults: filament_exact::ScalarLimits,
) -> filament_exact::ScalarLimits {
    let mut limits = fsl_replay::AccountingLimits(defaults);
    for (setting, bound) in &request.accounting {
        limits.set_bound(*setting, bound.get());
    }
    limits.0
}

/// Preserve a capability refusal at the checked objective's authored source
/// location; every other source-plan error retains its request refusal.
#[implements("FR-262-AC-14", "FSpec-FR-806-AC-9")]
fn source_failure(
    error: PlanSourceError,
    initial: &str,
    package: &CheckedPackage,
    intake: &Intake<'_>,
) -> RunCause {
    let location = match &error {
        PlanSourceError::Native(stop) => {
            return match stop.allocation_requested {
                Some(requested) => RunCause::NativeConstruction {
                    requested,
                    location: None,
                },
                None => method_failure("ordinary native reservation unexpectedly denied"),
            };
        }
        PlanSourceError::UnsupportedForm { location, .. } => location,
        PlanSourceError::UnsupportedResultDomain { location, .. } => location,
        PlanSourceError::NotAPlan(_) | PlanSourceError::UnknownOperation(_) => {
            return method_failure(&error.to_string());
        }
        PlanSourceError::ConflictingIdentity(conflict) => {
            return match conflict.admission_failure() {
                fsl_semantics::model::observation::AdmissionFailure::Refused(record) => {
                    RunCause::SynthesisSnapshot {
                        file: initial.to_owned(),
                        record,
                    }
                }
                _ => method_failure("a conflicting identity was not an admission refusal"),
            };
        }
    };
    let broken = || RunCause::SynthesisRequest {
        last_stage: None,
        path: "/request/synthesis/declaration".to_owned(),
        code: Code::RuntimeInvariant,
        cause: "evaluation-fault",
        reason: "the checked objective has no admitted source locus".to_owned(),
    };
    let Some(region) = package.graph().region(location) else {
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
    let (feature, declaration, profile) = match &error {
        PlanSourceError::UnsupportedResultDomain {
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
fn plan_failure(error: PlanSearchError) -> RunCause {
    let error = match error {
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
        other => other,
    };
    if let PlanSearchError::RuleStopped(stop) = &error {
        if let fsl_analyze::plan_search::RuleStop::NativeConstruction(stop) = stop.as_ref() {
            if let Some(requested) = stop.allocation_requested {
                return RunCause::NativeConstruction {
                    requested,
                    location: None,
                };
            }
        }
    }
    if let PlanSearchError::Expansion(stop) = &error {
        if let Some(requested) = stop.allocation_requested {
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

/// The reported plan as the outcome document writes it.
#[implements("FR-1012-AC-2")]
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn render(
    package: &CheckedPackage,
    system: &ModelSystem<'_>,
    rules: &SourcePlan<'_>,
    result: &PlanResult,
) -> Result<Option<RenderedPlan>, RunCause> {
    let Some(reported) = result.plan.as_ref() else {
        return Ok(None);
    };
    let scope = package.graph().scope();
    let steps = reported
        .steps
        .iter()
        .map(|step| {
            let operation = rules
                .operation(step)
                .ok_or_else(|| method_failure("a reported step has no admitted operation"))?;
            if operation.name().is_empty() || operation.parameters().len() != step.arguments().len()
            {
                return Err(method_failure(
                    "a reported step violates its admitted operation signature",
                ));
            }
            let arguments = operation
                .parameters()
                .iter()
                .zip(step.arguments())
                .map(|((name, _), text)| {
                    let value = rendered_argument(text)?;
                    Ok((name.clone(), value))
                })
                .collect::<Result<_, RunCause>>()?;
            Ok(RenderedStep {
                operation: operation.name().to_owned(),
                arguments,
                delay: rules.timed_delay(step).map(|(delay, unit)| {
                    json!({
                        "type": "rational",
                        "numerator": delay.numerator().to_string(),
                        "denominator": delay.denominator().to_string(),
                        "unit": unit,
                    })
                }),
                receiver: step.receiver().map(rendered_argument).transpose()?,
                outcome_ordinal: step.outcome_ordinal(),
            })
        })
        .collect::<Result<_, RunCause>>()?;
    let states = reported
        .states
        .iter()
        .map(|state| {
            state_document(system, scope, state)
                .ok_or_else(|| method_failure("a reported plan state cannot be rendered"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some(RenderedPlan { steps, states }))
}

/// A reported step argument or receiver in FSpec FR-181's wire form: the
/// engine holds an object identity as its key text, the wire as the lowercase
/// hexadecimal of its UTF-8 bytes.
#[implements("FR-741-AC-7")]
fn rendered_argument(text: &str) -> Result<Json, RunCause> {
    let value: Json = serde_json::from_str(text)
        .map_err(|_| method_failure("a reported argument is not canonical typed JSON"))?;
    if !value.is_object() || value.get("type").and_then(Json::as_str).is_none() {
        return Err(method_failure("a reported argument has no typed value"));
    }
    fsl_replay::shared_wire::typed_value_wire(text)
        .map_err(|_| method_failure("a reported argument has an identity with no spelling"))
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
    scope: &fsl_semantics::check::Scope,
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
                        typed_value_json(
                            value,
                            scope.types(),
                            scope.variant_types(),
                            scope.enums(),
                        )?,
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
    use ix_trace_rs::trace;

    use super::*;

    /// Supplied native records exercise the transport boundary, not an allocator fixture.
    #[test]
    #[trace("FR-262-AC-14")]
    fn native_plan_failure_retains_request_and_original_point() {
        use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
        use fsl_analyze::plan_search::RuleStop;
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
        let stop = fsl_eval::simulation::ExpansionStop::allocation(17);
        for original in [
            PlanSearchError::Expansion(Box::new(stop)),
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeConstruction(Box::new(stop)))),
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
        let document = serde_json::to_value(error.outcome_document(fsl_replay::Operation::Execute))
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
                serde_json::to_value(error.outcome_document(fsl_replay::Operation::Analyze))
                    .unwrap();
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
            serde_json::to_value(error.outcome_document(fsl_replay::Operation::Analyze)).unwrap();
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
                RunCause::SynthesisRequest {
                    last_stage: None,
                    code: Code::RuntimeInvariant,
                    cause: "evaluation-fault",
                    ..
                }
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
