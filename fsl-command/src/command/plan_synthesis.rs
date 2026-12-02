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
    search, Direction, PlanLengths, PlanResult, PlanSearchError, PlanSearchRequest,
};
use fsl_analyze::plan_source::{PlanSourceError, SourcePlan};
use fsl_eval::simulation::model::{
    declaration_identity_text, typed_value_json, ExpansionLimits, ModelCheckInput, ModelSimState,
    ModelSimulationRequest, ModelSystem,
};
use fsl_foundation::Code;
use fsl_package::CheckedPackage;
use fsl_semantics::check::CheckedSynthesis;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value as Json};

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
    /// The `synthesis` member as the caller sent it.
    pub member: &'r Json,
    /// The domain packages of the request's models, by identity.
    pub packages: &'r fsl_semantics::model::intake::PackageInput,
    /// The request's files.
    pub intake: &'r mut Intake<'i>,
}

fn refusal(pointer: &str, cause: &'static str, reason: impl Into<String>) -> RunCause {
    RunCause::SynthesisRequest {
        path: pointer.to_owned(),
        code: Code::InvalidRuntimeInput,
        cause,
        reason: reason.into(),
    }
}

fn request_refusal(refusal: PlanRequestRefusal) -> RunCause {
    RunCause::SynthesisRequest {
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
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
fn objective(checked: &CheckedSynthesis) -> PlanObjective {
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
        Some(ValueType::Quantity(unit)) => ValueForm::Quantity {
            unit: checked
                .plan()
                .and_then(|plan| plan.shape().time_source.as_ref())
                .filter(|source| {
                    unit == &filament_exact::UnitId::declared(source.unit_node.clone())
                })
                .map_or_else(|| "time".to_owned(), |source| source.unit.clone()),
        },
        None if checked
            .plan()
            .is_some_and(|plan| plan.shape().time_source.is_some()) =>
        {
            let source = checked
                .plan()
                .and_then(|plan| plan.shape().time_source.as_ref())
                .expect("timed plan objective has a time source");
            ValueForm::Quantity {
                unit: source.unit.clone(),
            }
        }
        _ => ValueForm::Integer,
    };
    PlanObjective {
        direction,
        expression: expression.to_owned(),
        form,
    }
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
        member,
        packages,
        intake,
    } = plan;
    let request = PlanRequest::read(member, NATIVE_RUN_POINTER).map_err(request_refusal)?;
    request
        .check_grammar(checked.is_hybrid_plan(), NATIVE_RUN_POINTER)
        .map_err(request_refusal)?;
    let lengths = lengths(checked)?;
    let Some(initial) = request.initial.as_deref() else {
        return Err(refusal(
            &format!("{NATIVE_RUN_POINTER}/initial"),
            "missing-member",
            "a plan over a state model needs its initial snapshot",
        ));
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
    let model_alias = checked
        .grammar_model()
        .ok_or_else(|| method_failure("the checked plan grammar has no model alias"))?;
    let model_identity = package
        .graph()
        .model_package_identity(model_alias)
        .ok_or_else(|| method_failure("the checked plan grammar has no admitted model"))?;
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
            emit: fsl_package::EmitLimits::new(match stated_emit(overrides) {
                Some(bound) => bound,
                None => u64::try_from(intake.remaining).map_err(|_| {
                    method_failure(
                        "the source intake byte allowance exceeds the native emit limit representation",
                    )
                })?,
            }).with_use_location_limits(
                effective.spine.package.use_location_work_units,
                effective.spine.package.use_location_storage,
            ),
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
    // Source bounds are part of snapshot admission even when no expression
    // happens to call allInstances and observe the population's cardinality.
    use fsl_eval::simulation::TransitionSystem;
    for bound in package
        .graph()
        .population_bounds()
        .iter()
        .filter(|bound| bound.model == model_alias)
    {
        let shape = checked
            .plan()
            .ok_or_else(|| method_failure("plan shape missing"))?
            .shape();
        let population = shape
            .populations
            .iter()
            .find(|population| population.field == bound.population.as_str())
            .ok_or_else(|| {
                method_failure("the checked population bound has no admitted plan population")
            })?;
        for state in system.initial() {
            let count = state
                .state()
                .populations
                .get(&population.key)
                .map_or(0, |objects| objects.len());
            if u64::try_from(count).unwrap_or(u64::MAX) > bound.maximum {
                return Err(RunCause::SynthesisSnapshot {
                    file: initial.to_owned(),
                    record: Box::new(fsl_semantics::model::observation::AdmissionRecord {
                        catalog: filament_semantic_value::catalog::CatalogCode::new(
                            "cardinality_out_of_bound",
                            "above-maximum",
                        ),
                        fields: std::collections::BTreeMap::from([
                            ("population", population.field.clone()),
                            ("count", count.to_string()),
                            ("maximum", bound.maximum.to_string()),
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
                path: format!("{NATIVE_RUN_POINTER}/policy/{position}"),
                code: Code::UnsupportedConstruct,
                cause: "not-yet-implemented",
                reason: format!("positive-length policy `{name}` is outside capture-free origin model-step safety and bounded F/G[0,k]"),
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
            path: "/request/synthesis".to_owned(),
            code: Code::RuntimeInvariant,
            cause: "evaluation-fault",
            reason: format!("a checked plan expression faulted: {fault}"),
        });
    }
    let result = result.map_err(plan_failure)?;

    let objective = objective(checked);
    let rendered = render(package, &system, &rules, &result)?;
    let header = OutcomeHeader {
        package: package_name,
        declaration,
        objective: &objective,
        limits: &request.limits,
    };
    let document = plan_request::plan_outcome(header, &result, rendered.as_ref());
    Ok((plan_request::exit_code(result.status), document))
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
fn source_failure(
    error: PlanSourceError,
    initial: &str,
    package: &CheckedPackage,
    intake: &Intake<'_>,
) -> RunCause {
    let location = match &error {
        PlanSourceError::UnsupportedObjective { location, .. }
        | PlanSourceError::UnsupportedForm { location, .. } => location,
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
    RunCause::SynthesisUnsupported {
        diagnostic: fsl_foundation::diagnostic::error(
            source,
            Code::UnsupportedConstruct,
            fsl_foundation::Phase::Evaluate,
            span.start.byte,
            span.end.byte,
            error.to_string(),
        ),
    }
}

/// A plan search that could not produce a result: a replay that fails is a
/// method failure (FSpec FR-650), everything else an invariant fault.
fn plan_failure(error: PlanSearchError) -> RunCause {
    RunCause::SynthesisRequest {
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

/// Run `work` with `cancel` cancelled for its deadline once `remaining`
/// elapses.
fn with_deadline<T>(cancel: &Cancel, remaining: Option<Duration>, work: impl FnOnce() -> T) -> T {
    match remaining {
        None => work(),
        Some(wait) if wait.is_zero() => {
            cancel.cancel(filament_exact::CancelCause::Deadline);
            work()
        }
        Some(wait) => std::thread::scope(|scope| {
            let (done, finished) = std::sync::mpsc::channel::<()>();
            let timer = cancel.clone();
            scope.spawn(move || {
                if let Err(std::sync::mpsc::RecvTimeoutError::Timeout) = finished.recv_timeout(wait)
                {
                    timer.cancel(filament_exact::CancelCause::Deadline);
                }
            });
            let value = work();
            let _ = done.send(());
            value
        }),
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
            if operation.name.is_empty() || operation.parameters.len() != step.arguments().len() {
                return Err(method_failure(
                    "a reported step violates its admitted operation signature",
                ));
            }
            let arguments = operation
                .parameters
                .iter()
                .zip(step.arguments())
                .map(|((name, _), text)| {
                    let value = rendered_argument(text)?;
                    Ok((name.clone(), value))
                })
                .collect::<Result<_, RunCause>>()?;
            Ok(RenderedStep {
                operation: operation.name.clone(),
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

    #[test]
    fn reported_argument_corruption_is_a_method_failure() {
        for text in ["{", "null", "[]", "{}"] {
            let failure = rendered_argument(text)
                .expect_err("a reported argument must retain its typed value");
            assert!(matches!(
                failure,
                RunCause::SynthesisRequest {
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
