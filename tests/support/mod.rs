// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers for the root integration-test binary.

pub mod canonical_reference;
pub mod cargo_artifacts;
#[path = "../../examples/config-version/spine_corpus.rs"]
pub mod config_version_spine;
pub mod front_end;
pub mod lift_document;
pub(crate) mod plan_model;
#[path = "../../fsl-semantics/tests/support/abstraction.rs"]
pub(crate) mod probabilistic_model;
#[path = "refinement_cas.rs"]
pub mod refinement_cas;
pub(crate) mod replay_source_documents;
pub mod route_result;
pub mod spine_model;
pub mod workspace;

pub(crate) fn replay_model_packages(
    wire: &fsl_replay::ReplayRequestWire,
) -> fsl_semantics::model::intake::ModelPackageInput {
    fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
        .expect("fixture domain-package documents admit")
}

pub(crate) fn replay_with_model_input(
    wire: fsl_replay::ReplayRequestWire,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: wire.accounting_limits.work_units,
            output_bytes: u64::MAX,
        },
    );
    fsl_replay::replay(fsl_replay::ReplayJob::new(
        wire,
        &packages,
        limits,
        &mut output_owner,
    ))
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
        subject,
        envelope,
        None,
        selections,
        limits,
        &filament_exact::Cancel::new(),
    )
}

pub(crate) fn replay_model_graph(
    wire: fsl_replay::ReplayRequestWire,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    fsl_replay::replay_model_graph(wire, &packages, subject, limits)
}

pub(crate) fn replay_model_graph_from_package(
    wire: fsl_replay::ReplayRequestWire,
    supply: fsl_replay::HandoffSupply<'_>,
    subject: &fsl_replay::ModelTraceSubject,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let packages = replay_model_packages(&wire);
    fsl_replay::replay_model_graph_from_package(wire, &packages, supply, subject, limits)
}

#[cfg(feature = "checked-handoff")]
pub(crate) fn observation_producer() -> filament_observation::AdmittedStaticBundle {
    fsl_eval::temporal::evidence::producer_bundle()
        .expect("fixed producer selection")
        .admit()
        .expect("caller admits producer")
}

#[path = "admitted_charge.rs"]
mod admitted_charge;
pub(crate) use admitted_charge::admitted_charge_points;

/// A checked-package document's JSON in its resolved form: every FR-322
/// operand slot a node holds replaced by the graph index its row names, so a
/// node's ids are comparable across nodes and edits keep their meaning.
#[cfg(feature = "checked-handoff")]
pub(crate) fn resolved_package(bytes: &[u8]) -> serde_json::Value {
    let mut wire: serde_json::Value = serde_json::from_slice(bytes).expect("a package document");
    fsl_semantics::check::wire_id::resolve_operand_slots(&mut wire)
        .expect("every operand slot names a row entry");
    wire
}

/// The bytes of a document edited in resolved form, with operand slots and
/// rows written for its nodes.
#[cfg(feature = "checked-handoff")]
pub(crate) fn slotted_package_bytes(wire: &serde_json::Value) -> Vec<u8> {
    let mut wire = wire.clone();
    fsl_semantics::check::wire_id::write_operand_rows(&mut wire);
    serde_json::to_vec(&wire).expect("the wire encodes")
}
pub(crate) mod published_fspec;
