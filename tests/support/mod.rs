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
pub mod route_result;
pub mod spine_model;
pub mod workspace;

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
