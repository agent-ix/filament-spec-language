// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-945, FR-1039: run a function of a selected checked package from its
//! bytes.
//!
//! The request selected an admitted `filament.checked-package/v2` artifact in
//! place of a program. The call resolves its function by the package's
//! `declaration.qualified_name`, reads each parameter and the result type
//! from the package's checked type nodes, admits the arguments in FR-650's
//! run value form and evaluates through the [`BarePackage`]'s
//! `CheckedPackageEvaluation`. No source is compiled and no `CheckedPackage`
//! is built; the package's `lock` supplies every law the call evaluates under,
//! the integer-division law included (FR-767).

use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, Meter, Outcome, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::supplied_stop::SuppliedRun;
use fsl_eval::execution::SuppliedBackends;
use fsl_eval::value::{CheckedPackageEvaluation, QualifiedName};
use fsl_package::{BarePackage, BareSelectionFailure};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{composite_bounds, AdmissionFailure};
use fsl_semantics::model::state::CompositeBounds;
use ix_trace_rs::implements;

use super::call::{
    admit_wire_arguments, bind_arguments, convert_call_failure, convert_outcome_resolving,
    is_identifier, Call, CallOutcome, CallValue, RunRefusal, SuppliedForms,
};
use super::run_value::{Forms, WriteStop};

/// The caller's domain packages and the limits they normalize under, from which
/// a call that supplies no snapshot views reads the selected models' unit bounds.
#[derive(Clone, Copy)]
pub struct DomainPackages<'a> {
    /// The domain packages the package's model selections are read from.
    pub packages: &'a ModelPackageInput,
    /// The limits those packages normalize under.
    pub limits: ModelNormalizationLimits,
}

/// Call `call`'s named function of the admitted `package` with its
/// arguments, under `call`'s accounting and supplied-value limits (FR-945).
/// Returns the outcome the same call over the package's source returns.
///
/// `cancel` is the caller's handle (ADR-029): a cancel observed before or
/// during the call is [`RunRefusal::Cancelled`].
///
/// # Errors
///
/// [`RunRefusal::MissingDeclaration`] for a `function` that is not one
/// identifier segment or that no function declaration of the package names;
/// [`RunRefusal::UnsupportedParameter`] and [`RunRefusal::UnsupportedResult`]
/// for a type with no run value form, a parameter checked before the result,
/// before any argument is admitted; the argument refusals of FR-650; and the
/// call's own failures, as [`super::run`] returns them.
pub fn run_package(
    package: &BarePackage<'_>,
    call: &Call,
    objects: &ObjectEnvironment,
    models: DomainPackages<'_>,
    cancel: &Cancel,
) -> Result<CallOutcome, Box<RunRefusal>> {
    run_package_with_sources(package, call, objects, models, &[], cancel).outcome
}

/// A package call's original result beside any unavailable source attribution.
/// Attribution does not replace the evaluated code, cause or fields.
#[derive(Debug)]
pub struct PackageCallResult {
    /// The unchanged execution result, with a rendered locus when available.
    pub outcome: Result<CallOutcome, Box<RunRefusal>>,
    /// An admitted location whose occurrence attribution was unavailable.
    pub attribution: Option<PackageSourceAttributionFailure>,
    /// What the evaluation meter charged, when the call reached evaluation.
    pub evaluation: Option<EvaluationUsage>,
}

/// What a call's evaluation meter charged: the admissions and each limit's
/// consumed total.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EvaluationUsage {
    /// How many charges the meter admitted in total.
    pub admissions: u64,
    /// The consumed total of each `LimitKind::ALL`.
    pub consumed: Vec<(filament_exact::LimitKind, u64)>,
}

/// A source-attribution failure retained beside the original evaluated result.
#[derive(Debug)]
pub struct PackageSourceAttributionFailure {
    /// The actual semantic location selected by evaluation.
    pub selector: filament_semantic_value::location::ExpressionLocation,
    /// The helper's original typed reason, without diagnostic normalization.
    pub reason: fsl_package::occurrence_source::OccurrenceSourceRefusal,
    /// The original budget denial, when a metered owner supplied one.
    pub budget_context: Option<fsl_foundation::diagnostic::BudgetDenial>,
}

/// Run the admitted package with caller-admitted rendering sources. Source
/// paths and text supply no package semantics or authentication.
pub fn run_package_with_sources(
    package: &BarePackage<'_>,
    call: &Call,
    objects: &ObjectEnvironment,
    models: DomainPackages<'_>,
    sources: &[fsl_foundation::Source],
    cancel: &Cancel,
) -> PackageCallResult {
    let attribution = std::cell::RefCell::new(None);
    let usage = std::cell::RefCell::new(None);
    let outcome = run_package_resolving(
        package,
        call,
        objects,
        (ViewSource::Domain(models), None),
        sources,
        cancel,
        &attribution,
        &usage,
    );
    PackageCallResult {
        outcome,
        attribution: attribution.into_inner(),
        evaluation: usage.into_inner(),
    }
}

/// Run a package call with the caller's cumulative native allowance, without
/// requiring snapshot views. Enum form lookup spends this same allowance.
pub fn run_package_with_sources_and_budget(
    package: &BarePackage<'_>,
    call: &Call,
    objects: &ObjectEnvironment,
    models: DomainPackages<'_>,
    joins: &mut filament_contract_model::NativeJoinBudget,
    sources: &[fsl_foundation::Source],
    cancel: &Cancel,
) -> PackageCallResult {
    let attribution = std::cell::RefCell::new(None);
    let usage = std::cell::RefCell::new(None);
    let outcome = run_package_resolving(
        package,
        call,
        objects,
        (ViewSource::Domain(models), Some(joins)),
        sources,
        cancel,
        &attribution,
        &usage,
    );
    PackageCallResult {
        outcome,
        attribution: attribution.into_inner(),
        evaluation: usage.into_inner(),
    }
}

/// Run a package call using the effective views retained by its snapshot
/// admission. Population arguments bind against those same views, preserving
/// their declared maxima without normalizing the selected models again.
pub fn run_package_with_snapshot_views(
    package: &BarePackage<'_>,
    call: &Call,
    objects: &ObjectEnvironment,
    views: &[fsl_semantics::model::intake::NormalizedModel],
    joins: &mut filament_contract_model::NativeJoinBudget,
    sources: &[fsl_foundation::Source],
    cancel: &Cancel,
) -> PackageCallResult {
    let attribution = std::cell::RefCell::new(None);
    let usage = std::cell::RefCell::new(None);
    let outcome = run_package_resolving(
        package,
        call,
        objects,
        (ViewSource::Snapshot(views), Some(joins)),
        sources,
        cancel,
        &attribution,
        &usage,
    );
    PackageCallResult {
        outcome,
        attribution: attribution.into_inner(),
        evaluation: usage.into_inner(),
    }
}

#[implements("FR-945-AC-1")]
fn run_package_resolving(
    package: &BarePackage<'_>,
    call: &Call,
    objects: &ObjectEnvironment,
    (source, mut joins): (
        ViewSource<'_>,
        Option<&mut filament_contract_model::NativeJoinBudget>,
    ),
    sources: &[fsl_foundation::Source],
    cancel: &Cancel,
    attribution: &std::cell::RefCell<Option<PackageSourceAttributionFailure>>,
    usage: &std::cell::RefCell<Option<EvaluationUsage>>,
) -> Result<CallOutcome, Box<RunRefusal>> {
    let views = match source {
        ViewSource::Snapshot(views) => Some(views),
        ViewSource::Domain(_) => None,
    };
    // FR-296: a backend the caller did not supply refuses before any stage.
    SuppliedBackends::default()
        .member(call.backend)
        .map_err(|entry| Box::new(RunRefusal::Unsupported(entry)))?;
    if let Some(cause) = cancel.cause() {
        return Err(Box::new(RunRefusal::Cancelled(cause)));
    }
    let missing = || {
        Box::new(RunRefusal::MissingDeclaration {
            function: call.function.clone(),
        })
    };
    let segment = call.function.as_str();
    if segment.is_empty() || segment.contains('.') || !is_identifier(segment) {
        return Err(missing());
    }
    let name = QualifiedName::unqualified(segment).map_err(|_| missing())?;
    let projection = match package.project_function(segment) {
        Ok(Some(projection)) => projection,
        Ok(None) => return Err(missing()),
        Err(BareSelectionFailure::FunctionParameterType { position, .. }) => {
            return Err(Box::new(RunRefusal::UnsupportedParameter { position }));
        }
        Err(BareSelectionFailure::FunctionResultType { .. }) => {
            return Err(Box::new(RunRefusal::UnsupportedResult {
                function: call.function.clone(),
            }));
        }
        Err(
            failure @ (BareSelectionFailure::Identity(_)
            | BareSelectionFailure::Equality(_)
            | BareSelectionFailure::Unsupported(_)),
        ) => {
            let view = failure
                .into_view(package.package().name())
                .expect("identity and projection refusals have typed views");
            return Err(Box::new(RunRefusal::PackageProjection(view)));
        }
        // Any other projection failure is the call's own refusal, as the
        // bare package's evaluation entry reports it.
        Err(_) => return Err(call_failure(package, &name, objects, call, cancel)),
    };
    let selected = projection.selected_function().ok_or_else(|| {
        Box::new(RunRefusal::Fault(InternalFault::new(
            "FR-945",
            "bare-call-has-selected-function",
        )))
    })?;
    let parameters: Vec<(String, ValueType)> = selected
        .parameters
        .iter()
        .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
        .collect();
    let world = match package.world() {
        Ok(world) => world,
        Err(_) => return Err(call_failure(package, &name, objects, call, cancel)),
    };
    let bound_objects;
    let objects = match (call.snapshot.as_ref(), views) {
        (Some(_), Some(views)) => {
            bound_objects = super::call::bind_snapshot_populations(
                objects,
                views.iter().map(|model| model.view()),
                &parameters,
                call,
            )?;
            &bound_objects
        }
        _ => objects,
    };
    let universe_of = |declared: &filament_exact::EffectiveId| {
        objects.population_universe_for_type(declared).cloned()
    };
    let catalog = match (call.canonical_values, views, joins.as_deref_mut()) {
        (true, Some(models), Some(joins)) => Some(
            fsl_package::ReferenceCatalog::from_admitted_call(package.package(), models, joins)
                .map_err(|cause| {
                    cancel.poll();
                    match cancel.tripped() {
                        Some(cause) => Box::new(RunRefusal::Cancelled(cause)),
                        None => super::run_value::catalog_refusal(cause),
                    }
                })?,
        ),
        _ => None,
    };
    let references = match (&catalog, views) {
        (Some(catalog), Some(models)) => Some(
            crate::reference_codec::ReferenceCodec::for_admitted_call(
                catalog,
                package.package(),
                models,
                objects,
            )
            .map_err(super::run_value::reference_refusal)?,
        ),
        _ => None,
    };
    let supplied_run = std::sync::Mutex::new(
        SuppliedRun::new(call.supplied, cancel.clone())
            .map_err(|stop| Box::new(RunRefusal::Supplied(stop)))?,
    );
    let restore = |value: &serde_json::Value, argument: usize, node: u64| {
        let mut run = supplied_run.lock().expect("conversion does not unwind");
        let mut admission =
            super::run_value::SuppliedReferenceAdmission::new(&mut run, argument, node);
        let restored = references
            .as_ref()
            .ok_or(super::run_value::ReadStop::Fault(
                "admitted-call-has-reference-catalog",
            ))?
            .restore_reference(value, &mut admission, cancel, usize::MAX)
            .map_err(|cause| {
                super::run_value::ReadStop::Refusal(Box::new(RunRefusal::Reference(Box::new(
                    cause,
                ))))
            });
        match admission.stopped {
            Some(stop) => Err(super::run_value::ReadStop::Refusal(Box::new(
                RunRefusal::Supplied(stop),
            ))),
            None => restored,
        }
    };
    let encode = |value: &Value| {
        let mut admission = match &catalog {
            Some(catalog) => super::run_value::NormalizationReferenceBudget::snapshot(catalog),
            None => super::run_value::NormalizationReferenceBudget::physical(),
        };
        super::run_value::write_run_value(
            value,
            (world.types(), &[], &[], Some(world.enum_members())),
            references.as_ref(),
            &mut admission,
            cancel,
        )
    };
    let object_world = call.snapshot.as_ref().map(|_| super::run_value::World {
        objects,
        universe_of: &universe_of,
        restore_reference: references.as_ref().map(|_| {
            &restore
                as &dyn Fn(
                    &serde_json::Value,
                    usize,
                    u64,
                )
                    -> Result<filament_exact::ObjectReference, super::run_value::ReadStop>
        }),
    });
    let enum_budget = std::cell::RefCell::new(joins);
    let forms = Forms::from_admitted(world.types(), world.source_enums(), &enum_budget)
        .with_canonical_writer(&encode)
        .in_world(package.package().name(), object_world.as_ref());
    // Enum scope is admitted before arguments. Existing form and argument
    // refusals retain their original validation points below.
    for (_, value_type) in &parameters {
        forms.has_form_scoped(value_type)?;
    }
    forms.has_form_scoped(selected.result_type)?;
    let read = admit_wire_arguments(&forms, &parameters, call, &supplied_run)?;
    let arguments = bind_arguments(&parameters, &read.arguments)?;
    // A unit bound sits on a slot of a model composite, so only an argument
    // that holds a container reads the models.
    let holds_container = arguments.iter().any(|argument| {
        matches!(
            argument,
            Value::Composite(_)
                | Value::Union(_)
                | Value::Option(_)
                | Value::Collection(_)
                | Value::Map(_)
        )
    });
    if holds_container {
        super::call::admit_unit_bounds(
            &unit_bounds(package, source)?,
            world.types(),
            &parameters,
            &arguments,
            Some(SuppliedForms {
                forms: &forms,
                wire: &call.wire_arguments,
                canonical: &read.canonical,
            }),
        )?;
    }
    let mut meter = Meter::new(call.accounting).with_cancel(cancel.clone());
    // One run for the whole invocation: both helper budgets and the caller's
    // original handle (FR-277).
    let evaluation = package.call_supplied(
        &name,
        arguments,
        objects,
        &mut meter,
        &mut supplied_run
            .lock()
            .expect("conversion and execution do not unwind"),
    );
    if let Some(cause) = cancel.tripped() {
        return Err(Box::new(RunRefusal::Cancelled(cause)));
    }
    let evaluation = evaluation.map_err(|failure| match failure {
        filament_eval::CallFailure::Cancelled(cause) => Box::new(RunRefusal::Cancelled(cause)),
        other => convert_call_failure(other),
    })?;
    let outcome = match &evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value))
            if call.canonical_values
                || !matches!(
                    value,
                    Value::Boolean(_) | Value::Integer(_) | Value::Reference(_)
                ) =>
        {
            match if call.canonical_values {
                forms.write_canonical(value)
            } else {
                forms.write(value)
            } {
                Ok(form) => Ok(CallOutcome::Completed(CallValue::Written(form))),
                Err(WriteStop::NoForm) => Err(Box::new(RunRefusal::UnsupportedResult {
                    function: call.function.clone(),
                })),
                Err(WriteStop::Fault(invariant)) => Err(Box::new(RunRefusal::Fault(
                    InternalFault::new("call", invariant),
                ))),
                Err(WriteStop::Refusal(refusal)) => Err(refusal),
            }
        }
        _ => convert_outcome_resolving(
            evaluation,
            |location| match projection.source_at_location(package, location) {
                Ok(region) => region,
                Err(reason) => {
                    *attribution.borrow_mut() = Some(PackageSourceAttributionFailure {
                        selector: location.clone(),
                        reason,
                        budget_context: None,
                    });
                    None
                }
            },
            sources,
        ),
    };
    *usage.borrow_mut() = Some(EvaluationUsage {
        admissions: meter.admission_count(),
        consumed: filament_exact::LimitKind::ALL
            .iter()
            .map(|kind| (*kind, meter.consumed(*kind)))
            .collect(),
    });
    outcome
}

/// The refusal the bare package's evaluation entry gives a call its function
/// projection or world refused, so the refusal is the evaluator's own.
fn call_failure(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    objects: &ObjectEnvironment,
    call: &Call,
    cancel: &Cancel,
) -> Box<RunRefusal> {
    let mut meter = Meter::new(call.accounting).with_cancel(cancel.clone());
    match package.call(name, Vec::new(), objects, &mut meter) {
        Err(filament_eval::CallFailure::Cancelled(cause)) => Box::new(RunRefusal::Cancelled(cause)),
        Err(failure) => convert_call_failure(failure),
        Ok(_) => Box::new(RunRefusal::Fault(InternalFault::new(
            "FR-945",
            "a-refused-projection-refuses-the-call",
        ))),
    }
}

/// Where a package call reads its selected models from.
#[derive(Clone, Copy)]
enum ViewSource<'a> {
    /// The effective views the call's snapshot admission retained.
    Snapshot(&'a [fsl_semantics::model::intake::NormalizedModel]),
    /// The caller's domain packages, normalized when a bound has to be read.
    Domain(DomainPackages<'a>),
}

/// The unit bounds of the models `package` selects (FSpec FR-154 "Unit
/// bounds"), which the checked package does not itself carry.
#[implements("FR-650-AC-25")]
fn unit_bounds(
    package: &BarePackage<'_>,
    source: ViewSource<'_>,
) -> Result<CompositeBounds, Box<RunRefusal>> {
    match source {
        ViewSource::Snapshot(views) => Ok(CompositeBounds::of(views.iter().map(|m| m.view()))),
        ViewSource::Domain(models) => composite_bounds(
            package.model_selections().as_slice(),
            models.packages,
            models.limits,
        )
        .map_err(|failure| {
            Box::new(match failure {
                AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                    RunRefusal::ObjectEnvironment(record)
                }
                AdmissionFailure::Fault(fault) => RunRefusal::Fault(fault),
            })
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use filament_semantic_value::supplied_stop::SuppliedLimits;
    use fsl_foundation::SourceIdentity;
    use fsl_model_intake::package_input;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use std::collections::BTreeMap;

    /// FR-945-AC-1: preserve the typed missing-equality refusal and source
    /// call outcome when the equality and model identity witnesses are admitted.
    #[test]
    #[ix_trace_rs::trace("FR-945-AC-1")]
    fn admitted_config_version_package_returns_typed_call_refusals() {
        let source = crate::reference_codec::reference_fixture::unit_text();
        let models = fsl_model_intake::package_input([
            crate::reference_codec::reference_fixture::DOMAIN_PACKAGE.as_bytes(),
        ])
        .expect("the ConfigVersion model is valid");
        let identity = SourceIdentity::new("fsl-bench", "config_version");
        let path = "config_version";
        let limits = super::super::SpineLimits::default();
        let cancel = Cancel::new();
        let parsed = crate::spine::parse(
            &crate::spine::ParseRequest {
                source: &identity,
                path,
                bytes: source.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("ConfigVersion source parses")
        .into_value();
        let selected = crate::spine::select(&parsed, &models, limits.model, &cancel)
            .expect("ConfigVersion model selection succeeds")
            .into_value();
        let checked = crate::spine::check(
            &parsed,
            crate::spine::UnitCheckOptions::new(
                "config_version".to_owned(),
                &selected,
                &crate::spine::DependencyInput::default(),
                limits,
                &cancel,
            ),
        )
        .expect("ConfigVersion source checks")
        .into_value();
        let emitted =
            crate::spine::package(&checked, crate::spine::PackageLimits::default(), &cancel)
                .expect("ConfigVersion package emits")
                .into_value();
        let bytes = emitted.package().bytes();
        let evidence = fsl_package::checked_package_evidence(&models, &BTreeMap::new())
            .expect("the seed model is admissible evidence");
        let read_limits =
            fsl_package::V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
        let mut budget = read_limits.native_join_budget();
        let admitted = fsl_package::admit_checked_package_with_catalog(
            bytes,
            &evidence,
            &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            read_limits,
            &mut budget,
        )
        .expect("the emitted ConfigVersion bytes are admitted");
        let empty_identities = fsl_package::ReadIdentityRows::of_rows(
            &admitted,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let bare = fsl_package::BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &empty_identities,
                    equality: None,
                },
                &mut budget,
            )
            .expect("the file-route identity rows join");
        let call = crate::spine::Call::new(
            "sameIdentity".to_owned(),
            Vec::new(),
            crate::spine::default_accounting(10_000),
            SuppliedLimits::default(),
        );
        let source_result = crate::spine::run(crate::RunRequest::new(
            crate::CompileUnit {
                source: identity,
                package_name: "config_version".to_owned(),
                path: path,
                bytes: source.as_bytes(),
            },
            &models,
            &crate::spine::DependencyInput::default(),
            limits,
            &call,
            &ObjectEnvironment::default(),
            &cancel,
        ));
        assert!(
            matches!(&source_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::UnboundParameter { .. })),
            "source route: {source_result:?}"
        );
        let package_result = run_package(
            &bare,
            &call,
            &ObjectEnvironment::default(),
            DomainPackages {
                packages: &models,
                limits: limits.model,
            },
            &cancel,
        );
        assert!(
            matches!(&package_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::PackageProjection(view) if view.reason() == &fsl_package::UnsupportedReason::MissingEqualityWitness)),
            "package route: {package_result:?}"
        );
        let Err(package_refusal) = package_result else {
            unreachable!("the package requires its equality witness")
        };
        assert_eq!(package_refusal.code().category().exit_code(), 21);

        let mut aligned_budget = read_limits.native_join_budget();
        let equality = emitted
            .emission()
            .equality_witness(&admitted, &mut aligned_budget)
            .expect("the genuine emission supplies its equality witness");
        let aligned_identities = fsl_package::ReadIdentityRows::of_rows(
            &admitted,
            selected.selected_models().exact_declaration_rows().to_vec(),
            selected.selected_models().exact_field_rows().to_vec(),
            Vec::new(),
            Vec::new(),
        );
        let aligned_bare = fsl_package::BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                fsl_package::BareSupply {
                    identities: &aligned_identities,
                    equality: Some(&equality),
                },
                &mut aligned_budget,
            )
            .expect("the emitted equality witness joins");
        let aligned_result = run_package(
            &aligned_bare,
            &call,
            &ObjectEnvironment::default(),
            DomainPackages {
                packages: &models,
                limits: limits.model,
            },
            &cancel,
        );
        assert!(
            matches!(&aligned_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::UnboundParameter { .. })),
            "package route with the producer equality witness: {aligned_result:?}"
        );
    }
}
