// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only outer-adapter helpers for replay fixtures.

use fsl_eval::context::EvalContext;
use fsl_replay_base::test_support::prelude::FixtureContext;
use std::borrow::Borrow;
#[path = "model_intake_support_core.rs"]
mod common;
use common::ReplayReferenceBudget;
pub(crate) use common::{packages_for_wire, replay_model_trace, replay_protocol_trace};

pub(crate) fn package_provision(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_package_base::PackageProvision {
    fsl_package::provide_package(
        package,
        selections,
        fsl_package::EmitLimits::fixture(),
        &filament_exact::Cancel::new(),
    )
    .expect("fixture package dependency closure emits")
}

pub(crate) fn with_model_certificate_provision<'a>(
    mut request: fsl_replay::CertificateRequest<'a>,
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_replay::CertificateRequest<'a> {
    request.package_provision = Ok(Some(package_provision(package, selections)));
    request
}

pub(crate) fn with_protocol_certificate_provision<'a>(
    mut request: fsl_replay::ProtocolCertificateRequest<'a>,
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_replay::ProtocolCertificateRequest<'a> {
    request.package_provision = Ok(Some(package_provision(package, selections)));
    request
}

pub(crate) fn replay_model_trace_with_temporal_selections<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        fsl_replay::ModelTraceEvidence { subject, envelope },
        reference_budget,
        selections,
        limits,
        cancel,
    )
}

pub(crate) fn replay_model_trace_from_package<P>(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let fixture = FixtureContext::new()
        .with_limits(wire.value_limits)
        .with_cancel(cancel.clone());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    replay_model_trace_from_package_with_context(
        wire,
        supply,
        subject,
        envelope,
        reference_budget,
        limits,
        &mut ctx,
    )
}

pub(crate) fn replay_model_trace_from_package_with_context<P>(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_from_package(
        fsl_replay::ReplayRequestInput {
            wire,
            packages: &packages,
        },
        supply,
        subject,
        envelope,
        fsl_replay::ReplayControls {
            reference_budget,
            replay_limits: limits,
            ctx,
        },
    )
}

pub(crate) fn replay_model_graph(
    wire: fsl_replay::ReplayRequestWire,
    package: &fsl_package::CheckedPackage,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    let provision = package_provision(package, &[]);
    fsl_replay::replay_model_graph(
        wire,
        fsl_replay::GraphSourceReplayEvidence {
            packages: &packages,
            subject,
            provision: &provision,
            expected: None,
        },
        None,
        fsl_replay::ModelCheckLimits::default().identity,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_graph_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    package: &fsl_package::CheckedPackage,
    subject: &fsl_replay::ModelTraceSubject,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    let provision = package_provision(package, selections);
    fsl_replay::replay_model_graph_with_temporal_selections(
        wire,
        fsl_replay::GraphSourceReplayEvidence {
            packages: &packages,
            subject,
            provision: &provision,
            expected: None,
        },
        selections,
        None,
        fsl_replay::ModelCheckLimits::default().identity,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_graph_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let fixture = FixtureContext::new().with_limits(wire.value_limits);
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    replay_model_graph_from_package_with_context(wire, supply, subject, limits, &mut ctx)
}

pub(crate) fn replay_model_graph_from_package_with_context(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_graph_from_package(
        fsl_replay::ReplayRequestInput {
            wire,
            packages: &packages,
        },
        supply,
        subject,
        None,
        None,
        fsl_replay::GraphReplayControls {
            reference_budget: None,
            identity: fsl_replay::ModelCheckLimits::default().identity,
            replay_limits: limits,
            ctx,
        },
    )
}

pub(crate) fn replay_protocol_trace_with_temporal_selections<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload
        + Borrow<
            fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
        >,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        fsl_replay::ProtocolReplayEvidence {
            packages: &packages,
            subject,
            envelope,
        },
        reference_budget,
        selections,
        limits,
        &filament_exact::Cancel::new(),
    )
}

/// A dependency-free handoff must reproduce with ordinary storage and carry
/// the caller's physical storage stop when its original live owner is empty.
pub(crate) fn assert_native_join_limits(
    wire: &fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    replay: impl Fn(
        fsl_replay::ReplayRequestWire,
        &mut EvalContext<'_>,
    ) -> Result<(), fsl_replay::ReplayRefusal>,
) {
    use filament_exact::{PhysicalStop, Stop, StorageClass};

    assert!(supply.dependencies.is_empty());
    let fixture = FixtureContext::new().with_limits(wire.value_limits);
    let mut storage = filament_eval::StorageLimits::default();
    let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), storage);
    replay(wire.fixture_copy(), &mut ctx).expect("reproduces with the original storage owner");

    storage.builder_bytes = 0;
    let mut ctx = fsl_replay_spine::route::route_ctx(fixture.bounds(), storage);
    let refusal = replay(wire.fixture_copy(), &mut ctx).expect_err("no native storage");
    // The route keeps the denial either as the kernel stop or, where its
    // admission already recorded it, as the FR-286 record of that stop.
    let retained = match &refusal {
        fsl_replay::ReplayRefusal::ValueMaterialization(Stop::Physical(
            PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                bound: 0,
                ..
            },
        )) => true,
        fsl_replay::ReplayRefusal::Stopped(record) => {
            record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                && record.setting == Some("storage.builder_bytes")
                && record.bound == Some(0)
        }
        _ => false,
    };
    assert!(
        retained,
        "the original live storage stop must be retained: {refusal:?}"
    );
}
