// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for EN-6 zone checking, implemented by `fsl-engine-zone`.

pub(crate) use fsl_engine_zone::zone_check::dbm;
pub use fsl_engine_zone::zone_check::manifest;
pub(crate) use fsl_engine_zone::zone_check::state_graph_certificate;
pub use fsl_engine_zone::zone_check::{
    canonical_symbolic_state, check_free_delay_refinement, check_task_product,
    check_task_product_with_cancel, check_timed_model, check_timed_refinement,
    concretise_timed_state_graph_path, decide_timed_state_graph,
    decide_timed_state_graph_with_constraint, explore_task_symbolic, explore_timed_state_graph,
    no_release_task_product_certificate, scale_constants, task_product_certificate, Bound, Dbm,
    DbmError, ScaledConstants, SymbolicEdge, SymbolicGraph, SymbolicIdentity, SymbolicStop,
    SymbolicVertex, TaskCertificateRefusal, TaskProductSearchFrontier, TaskProductSearchLimits,
    TaskProductSearchOutcome, TaskProductSearchRefusal, TaskProductSearchRefutation,
    TaskProductSearchStop, TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome,
    TimedRefinementRefusal, TimedRefinementRequest, TimedRefinementStop, TimedRefinementUndecided,
    TimedSafetyOutcome, TimedStateGraph, TimedStateGraphDecision, TimedStateGraphEdge,
    TimedStateGraphNode, TimedStateGraphUndefined, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits,
    ZoneCheckOutcome, ZoneCheckRefusal, ZoneCheckRequest, ZoneReduction, ZoneStats, ZoneStop,
    ZoneUndecided,
};
pub(crate) use fsl_engine_zone::zone_check::{
    check_timed_refinement_retaining_systems, TimedRefinementRun,
};

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_replay::{
    read_stored_certificate, StoredZoneCertificate, ZoneCertificate, ZoneCertificateWire,
};
use ix_trace_rs::implements;

/// The wire `built` writes and the certificate the checker reads from it, or
/// `None` when the reading is not `built`: a different identity, `admitted`
/// witness (start, path and divergent target: the wire carries no target, so
/// a changed one shows only in the decoded value) or respelling. Transitions
/// are equal by wire spelling, never structurally.
#[implements("FSpec-FR-418-AC-14")]
pub(crate) fn read_back_unchanged(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
) -> Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)> {
    read_back(built, identity, claim, None)
}

/// Reads the emitted task certificate with genuine source clock identities.
/// Its LU bounds, guard fragments, delay edges and admission witness must all
/// survive the round trip unchanged before the independent check runs.
#[implements("FSpec-FR-418-AC-14")]
pub(crate) fn read_back_unchanged_with_source(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
    source: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
) -> Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)> {
    read_back(built, identity, claim, Some(source))
}

#[implements("FSpec-FR-418-AC-14")]
fn read_back(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
    source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
) -> Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)> {
    let checked = read_stored_certificate(&built).ok()?;
    let wire = match source {
        Some(source) => checked.to_wire_with_source(identity.clone(), source),
        None => checked.to_wire(identity.clone()),
    }
    .ok()?;
    let (read, read_identity) = match source {
        Some(source) => ZoneCertificate::from_wire_with_source(&wire, claim.clone(), source),
        None => ZoneCertificate::from_wire(&wire, claim.clone()),
    }
    .ok()?;
    let written = match source {
        Some(source) => read.to_wire_with_source(read_identity.clone(), source),
        None => read.to_wire(read_identity.clone()),
    }
    .ok()?;
    (read_identity == identity
        && read.admitted == built.admitted
        && read.lu_bounds == built.lu_bounds
        && read.edges.len() == built.edges.len()
        && read.edges.iter().zip(&built.edges).all(|(read, built)| {
            read.from == built.from
                && read.to == built.to
                && read.part == built.part
                && read.horizon == built.horizon
                && read.silent == built.silent
        })
        && written == wire)
        .then_some((wire, read))
}

#[cfg(test)]
mod transport_tests {
    use filament_exact::{Integer, NodeKey, Origin, PathSegment, Role};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_replay::{
        CertEdge, DivergenceWitness, DivergentTarget, LuBounds, StoredCertNode, StoredZone,
        StoredZoneCertificate, ZoneCertificateWire,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FSpec-TC-371")]
    #[test]
    fn a_witness_the_wire_decodes_differently_is_not_read_back_unchanged() {
        let key = NodeKey::new("fixture", vec![PathSegment::Text("claim".to_owned())], 0)
            .expect("fixture occurrence");
        let occurrence = OccurrenceKey::new(key, Origin::new(Role::new("claim"), 0));
        let node = |key: &[u8]| StoredCertNode {
            state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(key.to_vec()),
            automaton_state: 0,
            zone: StoredZone::new(1, vec![Some((Integer::from(0_i64), false))])
                .expect("zero-clock matrix"),
            locked: false,
            product: None,
        };
        let mut certificate = StoredZoneCertificate {
            obligation: occurrence.clone(),
            scale: Integer::from(1_i64),
            lu_bounds: LuBounds {
                lower: Vec::new(),
                upper: Vec::new(),
            },
            nodes: vec![node(b"[0,[]]"), node(b"[1,[]]")],
            edges: vec![CertEdge {
                from: 0,
                transition: None,
                task_transition: None,
                part: None,
                horizon: None,
                to: 1,
                silent: None,
            }],
            initials: vec![0],
            components: None,
            non_zeno: None,
            divergence: None,
            admitted: Some(DivergenceWitness {
                start: 0,
                path: vec![0],
                target: DivergentTarget::Quiescent(1),
            }),
            state_graph: None,
            refinement: None,
            task_product: None,
        };
        let (honest_wire, _) = super::read_back_unchanged(&certificate, json!({}), &occurrence)
            .expect("the honest witness reads back unchanged");
        certificate.admitted.as_mut().expect("witness").target = DivergentTarget::Quiescent(0);
        let forged_wire = fsl_replay::read_stored_certificate(&certificate)
            .expect("stored matrices")
            .to_wire(json!({}))
            .expect("the target is omitted by the writer");
        assert_eq!(
            forged_wire, honest_wire,
            "only the unwritten target changed"
        );
        assert!(super::read_back_unchanged(&certificate, json!({}), &occurrence).is_none());
    }
}
