// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay calls that supply the model packages a request names, shared by
//! every integration binary that replays a request.

use fsl_replay_base::test_support::prelude::*;

pub(crate) fn replay_model_packages(
    wire: &fsl_replay::ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let fixture = FixtureContext::new();
    fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture domain-package documents admit")
}

pub(crate) fn replay_with_model_input(
    wire: fsl_replay::ReplayRequestWire,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay::replay(fsl_replay::ReplayJob::new_with_owner(
        fsl_replay::decode_replay_request(wire, limits),
        &packages,
        limits,
        &mut ctx,
        &mut output_owner,
        fixture.storage(),
    ))
}

pub(crate) fn settle_plugin_request(
    wire: fsl_replay::ReplayRequestWire,
    index: fsl_replay::RequestIndex,
    backend: fsl_replay::BackendId,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::TerminalRecord, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay::settle::plugin_counterexample_record(
        index,
        backend,
        fsl_replay::ReplayJob::new_with_owner(
            fsl_replay::decode_replay_request(wire, limits),
            &packages,
            limits,
            &mut ctx,
            &mut output_owner,
            fixture.storage(),
        ),
    )
}

pub(crate) fn replay_model_trace(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    _letters: &dyn fsl_eval::model_subject::ModelLetters,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    fsl_replay::replay_model_trace(
        wire,
        &packages,
        subject,
        envelope,
        None,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_trace_with_temporal_selections(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    envelope: &fsl_replay::WitnessEnvelope<fsl_replay::TemporalCounterexample>,
    _letters: &dyn fsl_eval::model_subject::ModelLetters,
    selections: &[fsl_package::TemporalClockSelection],
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    fsl_replay::replay_model_trace_with_temporal_selections(
        wire,
        &packages,
        fsl_replay::ModelTraceEvidence { subject, envelope },
        None,
        selections,
        limits,
        &filament_exact::Cancel::new(),
    )
}
