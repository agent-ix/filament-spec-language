// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only outer-adapter helpers for replay fixtures.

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

pub(crate) fn replay_model_trace(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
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

pub(crate) fn replay_model_trace_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        envelope,
        reference_budget,
        selections,
        limits,
        cancel,
    )
}

pub(crate) fn replay_model_trace_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
    cancel: &filament_exact::Cancel,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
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
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_graph(wire, &packages, subject, limits)
}

pub(crate) fn replay_model_graph_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_graph_with_temporal_selections(
        wire, &packages, subject, selections, limits,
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

pub(crate) fn replay_protocol_trace(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<
        fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    >,
    reference_budget: ReplayReferenceBudget,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace(wire, &packages, subject, envelope, reference_budget, limits)
}

pub(crate) fn replay_protocol_trace_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<
        fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    >,
    reference_budget: ReplayReferenceBudget,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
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
