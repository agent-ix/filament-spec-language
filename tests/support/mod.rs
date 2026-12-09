// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared helpers for the root integration-test binary.

#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod canonical_reference;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod cargo_artifacts;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[path = "../../examples/config-version/spine_corpus.rs"]
pub mod config_version_spine;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod front_end;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod lift_document;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub(crate) mod plan_model;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[path = "refinement_cas.rs"]
pub mod refinement_cas;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub(crate) mod replay_source_documents;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod route_result;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod spine_model;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub mod workspace;

#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[path = "replay_model.rs"]
mod replay_model;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
pub(crate) use replay_model::{
    replay_model_graph, replay_model_graph_from_package, replay_model_packages, replay_model_trace,
    replay_model_trace_with_temporal_selections, replay_with_model_input,
};

#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[cfg(feature = "checked-handoff")]
pub(crate) fn observation_producer() -> filament_observation::AdmittedStaticBundle {
    fsl_eval::temporal::evidence::producer_bundle()
        .expect("fixed producer selection")
        .admit()
        .expect("caller admits producer")
}

#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[path = "admitted_charge.rs"]
mod admitted_charge;
#[allow(
    unused_imports,
    reason = "only some root binaries use the charge points"
)]
pub(crate) use admitted_charge::admitted_charge_points;

/// A checked-package document's JSON in its resolved form: every FR-322
/// operand slot a node holds replaced by the graph index its row names, so a
/// node's ids are comparable across nodes and edits keep their meaning.
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[cfg(feature = "checked-handoff")]
pub(crate) fn resolved_package(bytes: &[u8]) -> serde_json::Value {
    let mut wire: serde_json::Value = serde_json::from_slice(bytes).expect("a package document");
    fsl_semantics::check::wire_id::resolve_operand_slots(&mut wire)
        .expect("every operand slot names a row entry");
    wire
}

/// The bytes of a document edited in resolved form, with operand slots and
/// rows written for its nodes.
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared support its modules need"
)]
#[cfg(feature = "checked-handoff")]
pub(crate) fn slotted_package_bytes(wire: &serde_json::Value) -> Vec<u8> {
    let mut wire = wire.clone();
    fsl_semantics::check::wire_id::write_operand_rows(&mut wire);
    serde_json::to_vec(&wire).expect("the wire encodes")
}
pub(crate) mod published_fspec;
