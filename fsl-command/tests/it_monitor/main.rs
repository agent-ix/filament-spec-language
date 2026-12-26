// SPDX-License-Identifier: AGPL-3.0-or-later
//! Runtime monitor acceptance tests.

#[path = "../../../fsl-analyze/tests/support/counter.rs"]
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod counter;
#[path = "../../../fsl-analyze/tests/support/letters.rs"]
mod letters;
#[path = "../../../fsl-analyze/tests/support/units.rs"]
mod units;
#[path = "../../../fsl-analyze/tests/support/world.rs"]
mod shared_world;

#[path = "../../../fsl-analyze/tests/it/litmus.rs"]
mod litmus;
#[path = "../../../tests/support/published_fspec.rs"]
mod published_fspec;

mod monitor;
mod monitor_aggregate_rendering;
mod monitor_incremental;
mod monitor_inputs;
mod monitor_limits;
mod monitor_plan_vectors;
mod monitor_protocol_stream;
mod monitor_verdicts;
#[path = "../it/negotiation.rs"]
mod negotiation;

/// Read package documents under a fresh bounded fixture context.
pub(crate) fn fixture_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<fsl_model_intake::ModelPackageInput, fsl_semantics::model::normalize::ModelRefusal> {
    let context = fsl_replay_base::test_support::FixtureContext::new();
    match fsl_model_intake::package_input(documents, context.bounds(), context.storage()) {
        Ok(packages) => Ok(packages),
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => Err(refusal),
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => std::panic::panic_any(stop),
    }
}

/// Run one package temporal request under a fresh bounded fixture context.
pub(crate) fn run_package_temporal(
    request: &fsl_replay_clause::spine::clause::PackageTemporalRequest<'_>,
) -> fsl_replay_clause::spine::clause::ClauseRunReport {
    run_package_temporal_with_cancel(request, &filament_exact::Cancel::new())
}

/// Run one package temporal request under fixture bounds sharing `cancel`.
pub(crate) fn run_package_temporal_with_cancel(
    request: &fsl_replay_clause::spine::clause::PackageTemporalRequest<'_>,
    cancel: &filament_exact::Cancel,
) -> fsl_replay_clause::spine::clause::ClauseRunReport {
    with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
        fsl_replay_clause::spine::clause::run_package_temporal(request, context)
    })
}

/// Run a callback with a fixture-owned bounded evaluation context.
pub(crate) fn with_eval_context<R>(
    limits: filament_exact::ValueLimits,
    cancel: &filament_exact::Cancel,
    body: impl FnOnce(&mut fsl_eval::context::EvalContext<'_>) -> R,
) -> R {
    let fixture = fsl_replay_base::test_support::FixtureContext::new()
        .with_limits(limits)
        .with_cancel(cancel.clone());
    let mut context = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "test.builder_bytes",
            pending: "test.pending_bytes",
        },
    );
    body(&mut context)
}

/// Preserve a typed kernel stop when a fixture operation is expected to complete.
pub(crate) fn expect_completed(
    outcome: filament_exact::Outcome<filament_exact::Value>,
) -> filament_exact::Value {
    match outcome {
        filament_exact::Outcome::Completed(value) => value,
        filament_exact::Outcome::Stopped(stop) => std::panic::panic_any(stop),
    }
}

/// Run the batch monitor under a fixture-owned route context.
pub(crate) fn monitor(
    package: &fsl_package::CheckedPackage,
    request: &fsl_analyze::monitor::MonitorRequest<'_>,
    limits: &fsl_analyze::monitor::MonitorLimits,
    cancel: &filament_exact::Cancel,
) -> Result<
    fsl_foundation::diagnostic::Staged<fsl_analyze::monitor::MonitorOutcome>,
    fsl_foundation::diagnostic::StageFailure<fsl_analyze::monitor::MonitorRefusal>,
> {
    with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
        fsl_analyze::monitor::monitor(package, request, limits, context)
    })
}

/// Run an evaluator under a fixture-owned route context.
pub(crate) fn monitor_with_evaluator(
    evaluator: fsl_analyze::monitor::TraceEvaluator,
    package: &fsl_package::CheckedPackage,
    request: &fsl_analyze::monitor::MonitorRequest<'_>,
    limits: &fsl_analyze::monitor::MonitorLimits,
    cancel: &filament_exact::Cancel,
) -> Result<
    fsl_foundation::diagnostic::Staged<fsl_analyze::monitor::MonitorOutcome>,
    fsl_foundation::diagnostic::StageFailure<fsl_analyze::monitor::MonitorRefusal>,
> {
    with_eval_context(fsl_foundation::default_value_limits(), cancel, |context| {
        fsl_analyze::monitor::monitor_with_evaluator(
            evaluator, package, request, limits, context,
        )
    })
}
