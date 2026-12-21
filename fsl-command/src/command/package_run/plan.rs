// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted plan documents and the retained package invocation they execute.

use super::*;
use fsl_analyze::plan::{PackagePlanInput, PlanInputs, PlanPackage, ResolvedPlan};
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::verification_plan::VerificationPlan;
use ix_trace_rs::implements;

pub(super) struct Work {
    request: super::super::plan::request::PlanRequest,
    document: VerificationPlan,
    directory: std::path::PathBuf,
    remaining: usize,
    additional_files: usize,
    dependent_bytes: usize,
    named: super::super::requirements::Named,
}

#[implements("FR-1039-AC-20")]
#[implements("FR-255-AC-59")]
pub(super) fn prepare(
    directory: &Path,
    request: &wire::Request,
    selection: &wire::RunPackageSelection,
    dependent_bytes: usize,
    overrides: &super::super::RequestOverrides<'_>,
    cancel: &filament_exact::Cancel,
) -> Result<PreparedPackageRun> {
    use super::super::plan::{
        plan_refusal,
        request::{read, Route},
    };
    let route_bounds = fsl_replay_spine::route::route_bounds(
        super::super::overrides::effective_value_limits(
            fsl_replay_base::limits::default_value_limits(),
            overrides,
        ),
        cancel,
    );
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&route_bounds, filament_eval::StorageLimits::default());
    let selected = read(
        request.verification_plan.as_ref().expect("selected plan"),
        Route::Package,
    )?;
    super::super::overrides::admit(
        super::super::overrides::RunRoute::VerificationPlan,
        overrides,
    )?;
    let requirements = request
        .requirements
        .as_ref()
        .map(|value| super::super::requirements::read(value, "/requirements"))
        .transpose()?
        .unwrap_or_default();
    if !requirements.items.is_empty() {
        return Err(invalid(
            "requirements.items",
            "per-claim selectors do not select plan steps",
        ));
    }
    if request.call.is_some()
        || request.clause.is_some()
        || request.items.is_some()
        || request.tl_lowering.is_some()
        || request.model_based_test.is_some()
    {
        return Err(invalid(
            "verification_plan",
            "a verification plan is the request's one run selection",
        ));
    }
    let stage = overrides.spine_limits();
    let (core, budget, mut intake) = admit_core(
        directory,
        request,
        selection,
        dependent_bytes,
        1 + usize::from(selected.initial.is_some())
            + usize::from(selected.universe_snapshot.is_some()),
        &stage,
        cancel,
    )?;
    let limits = super::super::overrides::analyze_limits(
        fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        ),
        overrides,
    );
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let file = selected
        .document
        .as_deref()
        .expect("strict package plan reader requires document");
    let bytes = intake
        .file(file, intake.remaining)
        .map_err(|error| super::super::plan::input_error(error, "/document"))?;
    let document = fsl_package::read_verification_plan(&core.package, &bytes).map_err(|error| {
        plan_refusal(
            fsl_foundation::diagnostic::StageFailure::Refused(
                fsl_analyze::plan::PlanRefusal::Reader(error),
            ),
            |stop| super::super::package_run::route_stop(&route_ctx, stop),
        )
    })?;
    super::super::plan::select(
        std::slice::from_ref(&document),
        selected.plan.as_deref(),
        None,
    )?;
    let certification = CertificationPolicy::for_assurance_selections(
        super::super::analyze::read_certification_override(request.require_certified.clone())?,
        &core.package.lock().profile_selections,
    );
    Ok(PreparedPackageRun {
        package: core.package,
        package_bytes: core.package_bytes,
        dependencies: core.dependencies,
        identities: core.identities,
        equality: core.equality,
        budget,
        definition_catalog: core.definition_catalog,
        packages: core.packages,
        model_limits: stage.model,
        read_limits: stage.imports,
        emit_output_bytes: super::super::overrides::stated_emit(overrides)
            .unwrap_or_else(|| fsl_replay::spine::PackageEmissionLimits::default().output_bytes),
        work: super::Work::Plan(Box::new(Work {
            request: selected,
            document,
            directory: directory.to_owned(),
            remaining: intake.remaining,
            additional_files: intake.additional_files,
            dependent_bytes,
            named: requirements.call,
        })),
        certification,
        item_limits: limits,
        selection: core.selection,
        models: core.models,
        sources: core.sources,
    })
}

#[implements("FR-1039-AC-20", "FR-753-AC-8", "FR-753-AC-10", "FR-753-AC-11")]
pub(super) fn execute(
    bare: &fsl_package::BarePackage<'_>,
    bytes: &[u8],
    supply: fsl_replay::HandoffSupply<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    mut budget: filament_contract_model::NativeJoinBudget,
    limits: fsl_analyze::analyze::AnalyzeLimits,
    certification: CertificationPolicy,
    work: Work,
    settle: &super::super::settle::Settle<'_>,
) -> Result<RunResult> {
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, settle.cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let model = PackageModelInput::of_item_inputs_cancellable(
        bare,
        None,
        &[],
        packages,
        limits.subject.normalization,
        &mut budget,
    )
    .map_err(|error| {
        super::super::analyze::package_input_refusal(error, bare.package().name(), |stop| {
                super::route_stop(&route_ctx, stop)
        })
    })?
    .with_reference_budget(
        std::sync::Arc::new(std::sync::Mutex::new(budget)),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: limits
                .engines
                .get(fsl_foundation::Setting::IdentityInputBytes)
                .unwrap_or_else(|| {
                    fsl_foundation::Setting::IdentityInputBytes
                        .default_bound()
                        .expect("published identity bound")
                }),
        },
    );
    let plan = ResolvedPlan::admit(
        PlanPackage::Package(PackagePlanInput {
            model: &model,
            bytes,
            supply,
        }),
        &work.document,
        &limits,
        settle.cancel,
    )
    .map_err(|failure| {
        super::super::plan::plan_refusal(failure, |stop| {
            super::super::package_run::route_stop(&route_ctx, stop)
        })
    })?;
    let inputs = PlanInputs {
        backend: work.named.backend,
        backend_options: work.named.options,
        bindings: std::collections::BTreeMap::new(),
        provision: fsl_analyze::analyze::SourceProvision::default(),
        seed: work.request.seed,
        max_trace_length: work.request.max_trace_length,
        max_value_bits: work.request.max_value_bits,
        certification,
    };
    let mut intake = super::super::intake_with_bytes(
        &work.directory,
        FileCounts {
            programs: 0,
            models: 0,
            observations: 0,
            extensions: 0,
        },
        work.dependent_bytes,
    )?
    .with_cancel(settle.cancel);
    intake.remaining = work.remaining;
    intake.additional_files = work.additional_files;
    super::super::plan::run_selected(
        &plan,
        &work.request,
        packages,
        inputs,
        &mut intake,
        &limits,
        settle,
        &route_ctx,
    )
}
