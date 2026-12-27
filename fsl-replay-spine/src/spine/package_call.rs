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
use filament_exact::{Cancel, Outcome, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::supplied_stop::SuppliedRun;
use fsl_eval::execution::SuppliedBackends;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::node_wire::OwnedJson;
use fsl_foundation::QualifiedName;
use fsl_package_read::{
    reader_protocol_projection::UnsupportedReason, BarePackage, BareSelectionFailure,
};
use fsl_replay_base::reference_codec::ReferenceCodecExt as _;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{composite_bounds, AdmissionFailure};
use fsl_semantics::model::state::CompositeBounds;
use ix_trace_rs::implements;

use super::call::{
    admit_wire_arguments, bind_arguments, convert_call_failure, convert_outcome_resolving,
    is_identifier, Call, CallOutcome, CallValue, RunRefusal, SuppliedForms,
    UnsupportedResultReason,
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

/// What one [`run_package`] asks for.
pub struct PackageRun<'a, 'p> {
    /// The admitted package.
    pub package: &'a BarePackage<'p>,
    /// The function, its arguments, and the call's accounting and
    /// supplied-value limits.
    pub call: &'a Call,
    /// The objects the arguments may reference.
    pub objects: &'a ObjectEnvironment,
    /// Where the call reads the package's selected models from.
    pub views: PackageViews<'a>,
    /// Require admitted value forms and a catalog for canonical references.
    pub strict_value_forms: bool,
    /// Caller-admitted rendering sources. Source paths and text supply no
    /// package semantics or authentication.
    pub sources: &'a [fsl_foundation::Source],
    /// The caller's handle (ADR-029): a cancel observed before or during the
    /// call is [`RunRefusal::Cancelled`].
    pub cancel: &'a Cancel,
}

impl<'a, 'p> PackageRun<'a, 'p> {
    /// A run with no native allowance and no rendering sources.
    pub fn new(
        package: &'a BarePackage<'p>,
        call: &'a Call,
        objects: &'a ObjectEnvironment,
        views: PackageViews<'a>,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            package,
            call,
            objects,
            views,
            strict_value_forms: false,
            sources: &[],
            cancel,
        }
    }
}

/// A package call's original result beside any unavailable source attribution.
/// Attribution does not replace the evaluated code, cause or fields.
#[derive(Debug)]
pub struct PackageCallResult {
    /// The unchanged execution result, with a rendered locus when available.
    pub outcome: Result<CallOutcome, Box<RunRefusal>>,
    /// An admitted location whose occurrence attribution was unavailable.
    pub attribution: Option<PackageSourceAttributionFailure>,
}

/// A source-attribution failure retained beside the original evaluated result.
#[derive(Debug)]
pub struct PackageSourceAttributionFailure {
    /// The actual semantic location selected by evaluation.
    pub selector: filament_semantic_value::location::ExpressionLocation,
    /// The helper's original typed reason, without diagnostic normalization.
    pub reason: fsl_package_read::occurrence_source::OccurrenceSourceRefusal,
    /// The original reached bound, when the owning reader supplied one.
    pub budget_context: Option<fsl_foundation::stop_record::StopRecord>,
}

/// Call the named function of the admitted package with its arguments, under
/// the call's accounting and supplied-value limits (FR-945). The outcome is
/// the one the same call over the package's source returns.
///
/// With [`PackageViews::Snapshot`], population arguments bind against those
/// same views, preserving their declared maxima without normalizing the
/// selected models again.
///
/// # Errors
///
/// In [`PackageCallResult::outcome`]: [`RunRefusal::MissingDeclaration`] for a
/// `function` that is not one identifier segment or that no function
/// declaration of the package names; [`RunRefusal::UnsupportedParameter`] and
/// [`RunRefusal::UnsupportedResult`] for a type with no run value form, a
/// parameter checked before the result, before any argument is admitted; the
/// argument refusals of FR-650; and the call's own failures, as [`super::run`]
/// returns them.
pub fn run_package(request: PackageRun<'_, '_>) -> PackageCallResult {
    let attribution = std::cell::RefCell::new(None);
    let outcome = run_package_resolving(request, &attribution);
    PackageCallResult {
        outcome,
        attribution: attribution.into_inner(),
    }
}

#[implements("FR-945-AC-1", "FR-945-AC-3", "FR-945-AC-4", "FR-255-AC-81")]
fn run_package_resolving(
    request: PackageRun<'_, '_>,
    attribution: &std::cell::RefCell<Option<PackageSourceAttributionFailure>>,
) -> Result<CallOutcome, Box<RunRefusal>> {
    let PackageRun {
        package,
        call,
        objects,
        views: source,
        strict_value_forms,
        sources,
        cancel,
    } = request;
    let views = match source {
        PackageViews::Snapshot(views) => Some(views),
        PackageViews::Domain(_) => None,
    };
    // FR-296: a backend the caller did not supply refuses before any stage.
    SuppliedBackends::default()
        .member(call.backend)
        .map_err(|entry| Box::new(RunRefusal::Unsupported(entry)))?;
    if let Some(cause) = cancel.cause() {
        return Err(Box::new(RunRefusal::Cancelled(cause)));
    }
    let bounds = crate::route::route_bounds(call.accounting, cancel);
    let mut ctx = crate::route::route_ctx(&bounds, call.storage)
        .with_live_occurrences(call.live_occurrences);
    let storage = ctx.builder().clone();
    let route = super::call::route_view(&ctx);
    let stopped = |stop| super::call::stop_refusal(&route, stop);
    let missing = || {
        Box::new(RunRefusal::MissingDeclaration {
            function: call.function.clone(),
        })
    };
    let segment = call.function.as_str();
    if segment.is_empty() || segment.contains('.') || !is_identifier(segment) {
        return Err(missing());
    }
    let name =
        QualifiedName::unqualified(segment, &bounds, &storage).map_err(|error| match error {
            fsl_foundation::QualifiedNameError::Stopped(stop) => stopped(stop),
            fsl_foundation::QualifiedNameError::Invalid(_) => missing(),
        })?;
    let (selected_projection, identity_free_projection) =
        match package.project_identity_free_function(segment, &bounds, &storage) {
            Ok(projection) => (Ok(projection), true),
            Err(identity_free_failure) => {
                let named_type_refusal = matches!(
                    &identity_free_failure,
                    BareSelectionFailure::FunctionParameterType { .. }
                        | BareSelectionFailure::FunctionResultType { .. }
                );
                match package.project_function(segment, &bounds, &storage) {
                    Ok(projection) => (Ok(projection), false),
                    Err(BareSelectionFailure::Identity(_)) if named_type_refusal => {
                        (Err(identity_free_failure), false)
                    }
                    Err(failure) => (Err(failure), false),
                }
            }
        };
    let projection = match selected_projection {
        Ok(Some(projection)) => projection,
        Ok(None) => return Err(missing()),
        Err(BareSelectionFailure::FunctionParameterType { position, .. }) => {
            return Err(Box::new(RunRefusal::UnsupportedParameter { position }));
        }
        Err(BareSelectionFailure::FunctionResultType { view, .. }) => {
            return Err(Box::new(RunRefusal::UnsupportedResult {
                function: call.function.clone(),
                reason: match view.reason() {
                    UnsupportedReason::MissingSourceRecordWitness => {
                        UnsupportedResultReason::MissingSourceRecordWitness
                    }
                    _ => UnsupportedResultReason::PackageResultType,
                },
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
        Err(failure) => match failure.into_stop() {
            Ok(stop) => return Err(stopped(stop)),
            Err(_) => return Err(call_failure(package, &name, objects, &mut ctx)),
        },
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
        .map(|parameter| {
            Ok((
                parameter.name.clone(),
                parameter.value_type.checked_copy(&bounds, &storage)?,
            ))
        })
        .collect::<Result<_, filament_exact::Stop>>()
        .map_err(stopped)?;
    let world = if identity_free_projection {
        match package.identity_free_call_world(&selected) {
            Some(world) => world,
            None => return Err(call_failure(package, &name, objects, &mut ctx)),
        }
    } else {
        match package.world(&bounds, &storage) {
            Ok(world) => world,
            Err(failure) => match failure.into_stop() {
                Ok(stop) => return Err(stopped(stop)),
                Err(_) => return Err(call_failure(package, &name, objects, &mut ctx)),
            },
        }
    };
    let bound_objects;
    let objects = match (call.snapshot.as_ref(), views) {
        (Some(_), Some(views)) => {
            bound_objects = super::call::bind_snapshot_populations(
                objects,
                views.iter().map(|model| model.view()),
                &parameters,
                call,
                &route,
            )?;
            &bound_objects
        }
        _ => objects,
    };
    let universe_of = |declared: &filament_exact::EffectiveId| {
        objects.population_universe_for_type(declared).cloned()
    };
    let catalog = match (call.canonical_values, views, strict_value_forms) {
        (true, Some(models), true) => Some(
            fsl_package_read::reference_catalog::ReferenceCatalog::from_admitted_call(
                package.package(),
                models,
                &bounds,
                &storage,
            )
            .map_err(|cause| match cause {
                fsl_package_read::reference_catalog::ReferenceCatalogError::Denied(stop) => {
                    stopped(stop)
                }
                cause => super::run_value::catalog_refusal(cause),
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
        SuppliedRun::new(call.supplied, bounds.clone(), storage.clone())
            .map_err(|stop| Box::new(RunRefusal::Supplied(stop)))?,
    );
    let restore = |value: &serde_json::Value| {
        references
            .as_ref()
            .ok_or(super::run_value::ReadStop::Fault(
                "admitted-call-has-reference-catalog",
            ))?
            .restore_reference(
                value,
                crate::reference_budget::ReferenceResources::new(&bounds, &storage),
                usize::MAX,
            )
            .map_err(|cause| {
                super::run_value::ReadStop::Refusal(Box::new(RunRefusal::Reference(Box::new(
                    cause,
                ))))
            })
    };
    let call_ctx = std::cell::RefCell::new(&mut ctx);
    let encode = |value: &Value| {
        super::run_value::write_run_value(
            value,
            (world.types(), &[], &[], Some(world.enum_members())),
            references.as_ref(),
            &call_ctx.borrow(),
        )
    };
    let object_world = call.snapshot.as_ref().map(|_| super::run_value::World {
        objects,
        universe_of: &universe_of,
        restore_reference: references.as_ref().map(|_| {
            &restore
                as &dyn Fn(
                    &serde_json::Value,
                )
                    -> Result<filament_exact::ObjectReference, super::run_value::ReadStop>
        }),
    });
    let forms = Forms::from_admitted(
        world.types(),
        world.source_enums(),
        strict_value_forms,
        &route,
    )
    .with_canonical_writer(&encode)
    .in_world(package.package().name(), object_world.as_ref());
    // Enum scope is admitted before arguments. Existing form and argument
    // refusals retain their original validation points below.
    for (_, value_type) in &parameters {
        forms.has_form_scoped(value_type)?;
    }
    forms.has_form_scoped(selected.result_type)?;
    let mut read = admit_wire_arguments(&forms, &parameters, call, &supplied_run, &route)?;
    let arguments = bind_arguments(&parameters, std::mem::take(&mut read.arguments))?;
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
            &unit_bounds(package, source, &route)?,
            world.types(),
            &parameters,
            &arguments,
            Some(SuppliedForms {
                forms: &forms,
                wire: &call.wire_arguments,
                canonical: &read.canonical,
            }),
            &route,
        )?;
    }
    // One run for the whole invocation: both helper budgets and the caller's
    // original handle (FR-277).
    let mut ctx = call_ctx.borrow_mut();
    let mut supplied_run = supplied_run
        .lock()
        .expect("conversion and execution do not unwind");
    let evaluation = if identity_free_projection {
        fsl_eval::value::call_prepared_package_function_with_run(
            &world,
            &projection,
            arguments,
            objects,
            &mut ctx,
            &mut supplied_run,
        )
    } else {
        package.call_supplied(&name, arguments, objects, &mut ctx, &mut supplied_run)
    };
    drop(ctx);
    if let Some(cause) = cancel.tripped() {
        return Err(Box::new(RunRefusal::Cancelled(cause)));
    }
    let evaluation = evaluation.map_err(|failure| convert_call_failure(failure, &route))?;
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
                Ok(form) => Ok(CallOutcome::Completed(CallValue::Written(OwnedJson::new(
                    form,
                )))),
                Err(WriteStop::NoForm) => Err(Box::new(RunRefusal::UnsupportedResult {
                    function: call.function.clone(),
                    reason: UnsupportedResultReason::NoRunValueForm,
                })),
                Err(WriteStop::Fault(invariant)) => Err(Box::new(RunRefusal::Fault(
                    InternalFault::new("call", invariant),
                ))),
                Err(WriteStop::Refusal(refusal)) => Err(refusal),
            }
        }
        _ => convert_outcome_resolving(
            evaluation,
            |location| match projection.source_at_location(package, location, &bounds, &storage) {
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
            &route,
        ),
    };
    outcome
}

/// The refusal the bare package's evaluation entry gives a call its function
/// projection or world refused, so the refusal is the evaluator's own.
fn call_failure(
    package: &BarePackage<'_>,
    name: &QualifiedName,
    objects: &ObjectEnvironment,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> Box<RunRefusal> {
    match package.call(name, Vec::new(), objects, ctx) {
        Err(failure) => convert_call_failure(failure, ctx.route()),
        Ok(_) => Box::new(RunRefusal::Fault(InternalFault::new(
            "FR-945",
            "a-refused-projection-refuses-the-call",
        ))),
    }
}

/// Where a package call reads its selected models from.
#[derive(Clone, Copy)]
pub enum PackageViews<'a> {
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
    source: PackageViews<'_>,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<CompositeBounds, Box<RunRefusal>> {
    let (bounds, storage) = (exec.bounds(), exec.storage().budget());
    match source {
        PackageViews::Snapshot(views) => {
            CompositeBounds::of(views.iter().map(|m| m.view()), bounds, storage)
                .map_err(|stop| super::call::stop_refusal(exec, stop))
        }
        PackageViews::Domain(models) => composite_bounds(
            package.model_selections().as_slice(),
            models.packages,
            models.limits,
            bounds,
            storage,
        )
        .map_err(|failure| match failure {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                Box::new(RunRefusal::ObjectEnvironment(record))
            }
            AdmissionFailure::Fault(fault) => Box::new(RunRefusal::Fault(fault)),
            AdmissionFailure::Stopped(stop) => super::call::stop_refusal(exec, stop),
            AdmissionFailure::Recorded(record) => Box::new(RunRefusal::Stopped(Box::new(record))),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use filament_semantic_value::supplied_stop::SuppliedLimits;
    use fsl_foundation::SourceIdentity;
    use fsl_semantics::model::object_environment::ObjectEnvironment;
    use std::collections::BTreeMap;

    /// FR-945-AC-1: preserve the typed missing-equality refusal and source
    /// call outcome when the equality and model identity witnesses are admitted.
    #[test]
    #[ix_trace_rs::trace("FR-945-AC-1", "FR-945-AC-4")]
    fn fr945_admitted_config_version_package_returns_typed_call_refusals() {
        let source = crate::reference_fixture::unit_text();
        let identity = SourceIdentity::new("fsl-bench", "config_version");
        let path = "config_version";
        let limits = super::super::SpineLimits::default();
        let cancel = Cancel::new();
        let bounds = crate::route::test_bounds();
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            crate::route::DEFAULT_BUILDER_BYTES,
        );
        let models = fsl_model_intake::package_input(
            [crate::reference_fixture::DOMAIN_PACKAGE.as_bytes()],
            &bounds,
            &storage,
        )
        .expect("the ConfigVersion model is valid");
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
        let selected = crate::spine::select(&parsed, &models, limits.model, &bounds, &storage)
            .expect("ConfigVersion model selection succeeds")
            .into_value();
        let checked = crate::spine::check::<fsl_package::UseEmissionBudget>(
            &parsed,
            crate::spine::UnitCheckOptions::new(
                "config_version".to_owned(),
                &selected,
                &crate::spine::DependencyInput::default(),
                limits,
                &bounds,
                &storage,
            ),
        )
        .expect("ConfigVersion source checks")
        .into_value();
        let emitted = crate::spine::package::<fsl_package::UseEmissionBudget>(
            &checked,
            crate::spine::PackageEmissionLimits::default(),
            // The source-use owner is bound to the check's cancel handle.
            bounds.cancel(),
        )
        .expect("ConfigVersion package emits")
        .into_value();
        let bytes = emitted.package().bytes();
        let evidence = fsl_package_read::internal::package_admission::checked_package_evidence(
            &models,
            &BTreeMap::new(),
        )
        .expect("the seed model is admissible evidence");
        let read_limits =
            fsl_package_base::V2ReadLimits::bounded(16_777_216).with_artifact_bytes(1_048_576);
        let admitted =
            fsl_package_read::internal::package_admission::admit_checked_package_with_catalog(
                bytes,
                &evidence,
                &fsl_semantics::library::bundle::DefinitionCatalog::default(),
                read_limits,
                &bounds,
                &storage,
            )
            .expect("the emitted ConfigVersion bytes are admitted");
        let empty_identities = fsl_package_read::ReadIdentityRows::of_rows(
            &admitted,
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let bare = fsl_package_read::BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &empty_identities,
                    equality: None,
                },
                &bounds,
                &storage,
            )
            .expect("the file-route identity rows join");
        let call = crate::spine::Call::new(
            "sameIdentity".to_owned(),
            Vec::new(),
            crate::route::test_limits(),
            SuppliedLimits::default(),
        );
        let source_result =
            crate::spine::run::<fsl_package::UseEmissionBudget>(crate::RunRequest::new(
                crate::CompileUnit {
                    source: identity,
                    package_name: "config_version".to_owned(),
                    path,
                    bytes: source.as_bytes(),
                },
                &models,
                &crate::spine::DependencyInput::default(),
                limits,
                &call,
                &ObjectEnvironment::default(),
                &cancel,
            ))
            .map(|execution| execution.outcome);
        assert!(
            matches!(&source_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::UnboundParameter { .. })),
            "source route: {source_result:?}"
        );
        let no_objects = ObjectEnvironment::default();
        let package_run = |package| {
            run_package(PackageRun::new(
                package,
                &call,
                &no_objects,
                PackageViews::Domain(DomainPackages {
                    packages: &models,
                    limits: limits.model,
                }),
                &cancel,
            ))
            .outcome
        };
        let unwitnessed = fsl_package_read::BarePackage::new(&admitted).with_canonical_bytes(bytes);
        let identity_free =
            unwitnessed.project_identity_free_function("sameIdentity", &bounds, &storage);
        let identity_free_failure = identity_free.as_ref().err();
        assert!(
            matches!(
                &identity_free,
                Err(fsl_package_read::BareSelectionFailure::FunctionParameterType {
                    position: 0,
                    ..
                })
            ),
            "identity-free projection names the first identity-bearing parameter: {identity_free_failure:?}"
        );
        let unwitnessed_result = package_run(&unwitnessed);
        assert!(
            matches!(&unwitnessed_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::UnsupportedParameter { position: 0 })),
            "identity-bearing parameters keep requiring a handoff witness: {unwitnessed_result:?}"
        );
        let package_result = package_run(&bare);
        assert!(
            matches!(&package_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::PackageProjection(view) if view.reason() == &fsl_package_read::reader_protocol_projection::UnsupportedReason::MissingEqualityWitness)),
            "package route: {package_result:?}"
        );
        let Err(package_refusal) = package_result else {
            unreachable!("the package requires its equality witness")
        };
        assert_eq!(package_refusal.code().category().exit_code(), 21);

        let equality = fsl_package_read::source_read::equality_witness(
            emitted.emission(),
            &admitted,
            &bounds,
            &storage,
        )
        .expect("the genuine emission supplies its equality witness");
        let aligned_identities = fsl_package_read::ReadIdentityRows::of_rows(
            &admitted,
            selected.selected_models().exact_declaration_rows().to_vec(),
            selected.selected_models().exact_field_rows().to_vec(),
            Vec::new(),
            Vec::new(),
        );
        let aligned_bare = fsl_package_read::BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                fsl_package_read::BareSupply {
                    identities: &aligned_identities,
                    equality: Some(&equality),
                },
                &bounds,
                &storage,
            )
            .expect("the emitted equality witness joins");
        let aligned_result = package_run(&aligned_bare);
        assert!(
            matches!(&aligned_result, Err(refusal) if matches!(refusal.as_ref(), RunRefusal::UnboundParameter { .. })),
            "package route with the producer equality witness: {aligned_result:?}"
        );
    }
}
