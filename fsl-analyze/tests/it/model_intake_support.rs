// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only outer-adapter helpers for replay fixtures.

pub(crate) trait ReplayBudgetArgument {
    fn into_replay_budget(self) -> Option<fsl_eval::simulation::model::ReferenceBudget>;
}

impl ReplayBudgetArgument for Option<fsl_eval::simulation::model::ReferenceBudget> {
    fn into_replay_budget(self) -> Option<fsl_eval::simulation::model::ReferenceBudget> {
        self
    }
}

impl<T: fsl_eval::model_subject::ModelLetters + ?Sized> ReplayBudgetArgument for &T {
    fn into_replay_budget(self) -> Option<fsl_eval::simulation::model::ReferenceBudget> {
        None
    }
}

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
    budget: impl ReplayBudgetArgument,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace(
        wire,
        &packages,
        subject,
        envelope,
        budget.into_replay_budget(),
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_trace_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    budget: impl ReplayBudgetArgument,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        envelope,
        budget.into_replay_budget(),
        selections,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_trace_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    budget: impl ReplayBudgetArgument,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_model_trace_from_package(
        wire,
        &packages,
        supply,
        subject,
        envelope,
        budget.into_replay_budget(),
        limits,
        &filament_exact::Cancel::new(),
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
    budget: impl ReplayBudgetArgument,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace(
        wire,
        &packages,
        subject,
        envelope,
        budget.into_replay_budget(),
        limits,
    )
}

pub(crate) fn replay_protocol_trace_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ProtocolTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<
        fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>,
    >,
    budget: impl ReplayBudgetArgument,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = packages_for_wire(&wire);
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        &packages,
        subject,
        envelope,
        budget.into_replay_budget(),
        selections,
        limits,
    )
}
