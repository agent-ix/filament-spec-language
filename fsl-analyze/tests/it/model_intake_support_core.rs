// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared original-wire package and trace replay inputs for integration fixtures.

use std::borrow::Borrow;
use std::sync::{Arc, Mutex};

pub(super) type ReplayReferenceBudget = Option<(
    Arc<Mutex<filament_contract_model::NativeJoinBudget>>,
    filament_semantic_value::identity_limits::IdentityLimits,
)>;

pub(crate) fn packages_for_wire(
    wire: &fsl_replay::ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    let fixture = fsl_replay_base::test_support::prelude::FixtureContext::new();
    fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture domain-package documents admit")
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
    let cancel = filament_exact::Cancel::new();
    fsl_replay::replay_protocol_trace_with_temporal_selections(
        wire,
        fsl_replay::ProtocolReplayEvidence {
            packages: &packages,
            subject,
            envelope,
        },
        reference_budget,
        &[],
        limits,
        &cancel,
    )
}
