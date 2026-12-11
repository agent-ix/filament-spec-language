// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only outer-adapter helpers for replay fixtures.

use std::borrow::Borrow;
use std::sync::{Arc, Mutex};

type ReplayReferenceBudget = Option<(
    Arc<Mutex<filament_contract_model::NativeJoinBudget>>,
    filament_semantic_value::identity_limits::IdentityLimits,
)>;

pub(crate) fn packages_for_wire(
    wire: &fsl_replay::ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
        .expect("fixture domain-package documents admit")
}

pub(crate) fn package_provision(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package::TemporalClockSelection],
) -> fsl_package_base::PackageProvision {
    let limits = fsl_package::EmitLimits::fixture();
    let request = fsl_package::EmitRequest::new(limits)
        .selections(selections)
        .through_original_operation();
    let emission = fsl_package::emit(package, &request.analysis());
    let closure = fsl_package::provide_closure(package, limits)
        .expect("fixture package dependency closure emits");
    fsl_package_base::PackageProvision::new(emission, closure)
}

pub(crate) fn replay_model_trace<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>
where
    P: fsl_replay::FamilyPayload + Borrow<fsl_replay::TemporalCounterexample>,
{
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace(
        wire,
        &packages,
        subject,
        envelope,
        reference_budget,
        limits,
        cancel,
    )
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
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_from_package(
        wire,
        &packages,
        supply,
        subject,
        envelope,
        reference_budget,
        limits,
        cancel,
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
    fsl_replay::replay_model_graph(wire, &packages, subject, &provision, limits)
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
        wire, &packages, subject, selections, &provision, limits,
    )
}

pub(crate) fn replay_model_graph_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_graph_from_package(wire, &packages, supply, subject, limits)
}

pub(crate) fn replay_protocol_trace<P>(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<P>,
    reference_budget: ReplayReferenceBudget,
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
        &packages,
        subject,
        envelope,
        reference_budget,
        &[],
        limits,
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
        &packages,
        subject,
        envelope,
        reference_budget,
        selections,
        limits,
    )
}
