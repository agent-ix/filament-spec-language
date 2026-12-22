// SPDX-License-Identifier: AGPL-3.0-or-later
//! Facade for EN-6 zone checking, implemented by `fsl-engine-zone`.

pub(crate) use fsl_engine_zone::zone_check::check_timed_refinement_retaining_systems;
pub use fsl_engine_zone::zone_check::manifest;
pub(crate) use fsl_engine_zone::zone_check::state_graph_certificate;
pub use fsl_engine_zone::zone_check::{
    canonical_symbolic_state, check_free_delay_refinement, check_task_product, check_timed_model,
    check_timed_refinement, concretise_timed_state_graph_path, decide_timed_state_graph,
    decide_timed_state_graph_with_constraint, explore_task_symbolic, explore_timed_state_graph,
    no_release_task_product_certificate, scale_constants, task_product_certificate, Bound, Dbm,
    DbmError, ScaledConstants, SymbolicEdge, SymbolicGraph, SymbolicIdentity, SymbolicStop,
    SymbolicVertex, TaskCertificateRefusal, TaskProductSearchFrontier,
    TaskProductSearchOutcome, TaskProductSearchRefusal, TaskProductSearchRefutation,
    TaskProductSearchStop, TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome,
    TimedRefinementRefusal, TimedRefinementRequest, TimedRefinementStop, TimedRefinementUndecided,
    TimedSafetyOutcome, TimedStateGraph, TimedStateGraphDecision, TimedStateGraphEdge,
    TimedStateGraphNode, TimedStateGraphUndefined, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits,
    ZoneCheckOutcome, ZoneCheckRefusal, ZoneCheckRequest, ZoneReduction, ZoneStats, ZoneStop,
    ZoneUndecided,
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
#[cfg(test)]
#[implements("FSpec-FR-418-AC-14")]
pub(crate) fn read_back_unchanged(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
) -> Result<Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)>, filament_exact::Stop> {
    let root = crate::test_context::TestRoot::new();
    let ctx = root.exec();
    read_back(built, identity, claim, None, &ctx)
}

/// Reads the emitted task certificate with genuine source clock identities.
/// Its LU bounds, guard fragments, delay edges and admission witness must all
/// survive the round trip unchanged before the independent check runs.
#[implements("FSpec-FR-418-AC-14", "FSpec-FR-418-AC-23")]
pub(crate) fn read_back_unchanged_with_source(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
    source: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)>, filament_exact::Stop> {
    read_back(built, identity, claim, Some(source), ctx)
}

#[implements("FSpec-FR-418-AC-14")]
fn read_back(
    built: &StoredZoneCertificate<OccurrenceKey>,
    identity: serde_json::Value,
    claim: &OccurrenceKey,
    source: Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<Option<(serde_json::Value, ZoneCertificate<OccurrenceKey>)>, filament_exact::Stop> {
    let checked = match read_stored_certificate(built, ctx) {
        Ok(checked) => checked,
        Err(fsl_replay::ZoneError::Stopped(stop)) => return Err(stop),
        Err(_) => return Ok(None),
    };
    let wire = match source {
        Some(source) => checked.to_wire_with_source(identity.clone(), source, ctx),
        None => checked.to_wire(identity.clone()),
    };
    let wire = match wire {
        Ok(wire) => wire,
        Err(error) => return match wire_stop(error) {
            Some(stop) => Err(stop),
            None => Ok(None),
        },
    };
    let (read, read_identity) = match source {
        Some(source) => ZoneCertificate::from_wire_with_source(&wire, claim.clone(), source, ctx),
        None => ZoneCertificate::from_wire(&wire, claim.clone()),
    };
    let (read, read_identity) = match read {
        Ok(read) => read,
        Err(error) => return match wire_stop(error) {
            Some(stop) => Err(stop),
            None => Ok(None),
        },
    };
    let written = match source {
        Some(source) => read.to_wire_with_source(read_identity.clone(), source, ctx),
        None => read.to_wire(read_identity.clone()),
    };
    let written = match written {
        Ok(written) => written,
        Err(error) => return match wire_stop(error) {
            Some(stop) => Err(stop),
            None => Ok(None),
        },
    };
    if read_identity != identity
        || read.admitted != built.admitted
        || read.lu_bounds != built.lu_bounds
        || read.edges.len() != built.edges.len()
    {
        return Ok(None);
    }
    for (read_edge, built_edge) in read.edges.iter().zip(&built.edges) {
        ctx.bounds().poll()?;
        if read_edge.from != built_edge.from
            || read_edge.to != built_edge.to
            || read_edge.part != built_edge.part
            || read_edge.silent != built_edge.silent
            || !same_place_constraints(
                read_edge.horizon.as_deref(),
                built_edge.horizon.as_deref(),
                ctx,
            )?
        {
            return Ok(None);
        }
    }
    if !same_json_with_poll(&written, &wire, ctx)? {
        return Ok(None);
    }
    Ok(Some((wire, read)))
}

fn wire_stop(error: fsl_replay::ZoneCertificateWireError) -> Option<filament_exact::Stop> {
    match error {
        fsl_replay::ZoneCertificateWireError::ClockLayout { source, .. } => match *source {
            fsl_eval::simulation::model::ModelRestoreError::Key(
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop),
            ) => Some(stop),
            _ => None,
        },
        _ => None,
    }
}

fn same_place_constraints(
    left: Option<&[fsl_eval::simulation::model::PlaceConstraint]>,
    right: Option<&[fsl_eval::simulation::model::PlaceConstraint]>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<bool, filament_exact::Stop> {
    match (left, right) {
        (None, None) => Ok(true),
        (Some(left), Some(right)) => {
            if left.len() != right.len() {
                return Ok(false);
            }
            for (left, right) in left.iter().zip(right) {
                ctx.bounds().poll()?;
                if left.place() != right.place()
                    || left.op() != right.op()
                    || left.bound().numerator() != right.bound().numerator()
                    || left.bound().denominator() != right.bound().denominator()
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn same_json_with_poll(
    left: &serde_json::Value,
    right: &serde_json::Value,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<bool, filament_exact::Stop> {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        ctx.bounds().poll()?;
        match (left, right) {
            (serde_json::Value::Null, serde_json::Value::Null) => {}
            (serde_json::Value::Bool(left), serde_json::Value::Bool(right)) if left == right => {}
            (serde_json::Value::Number(left), serde_json::Value::Number(right)) if left == right => {}
            (serde_json::Value::String(left), serde_json::Value::String(right)) if left == right => {}
            (serde_json::Value::Array(left), serde_json::Value::Array(right)) => {
                if left.len() != right.len() {
                    return Ok(false);
                }
                for (left, right) in left.iter().zip(right) {
                    ctx.bounds().poll()?;
                    pending.push((left, right));
                }
            }
            (serde_json::Value::Object(left), serde_json::Value::Object(right)) => {
                if left.len() != right.len() {
                    return Ok(false);
                }
                for (key, left_value) in left {
                    ctx.bounds().poll()?;
                    let Some(right_value) = right.get(key) else {
                        return Ok(false);
                    };
                    pending.push((left_value, right_value));
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
}

#[cfg(test)]
mod transport_tests {
    use filament_exact::Integer;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_replay::{
        DivergenceWitness, DivergentTarget, LuBounds, StoredCertNode, StoredZone,
        StoredZoneCertificate, ZoneCertificateWire,
    };
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FSpec-TC-371")]
    #[test]
    fn a_witness_the_wire_decodes_differently_is_not_read_back_unchanged() {
        let key = fsl_replay_base::test_support::fixture_node(7);
        let origin = fsl_replay_base::test_support::fixture_origin("claim", 0);
        let occurrence = OccurrenceKey::new(key, origin);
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
            nodes: vec![node(b"[0,[]]")],
            edges: Vec::new(),
            initials: vec![0],
            components: None,
            non_zeno: None,
            divergence: None,
            admitted: Some(DivergenceWitness {
                start: 0,
                path: Vec::new(),
                target: DivergentTarget::Quiescent(0),
            }),
            state_graph: None,
            refinement: None,
            task_product: None,
        };
        let (honest_wire, _) = super::read_back_unchanged(&certificate, json!({}), &occurrence)
            .expect("read operation did not stop")
            .expect("the honest witness reads back unchanged");
        certificate.admitted.as_mut().expect("witness").target = DivergentTarget::Quiescent(1);
        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let forged_wire = fsl_replay::read_stored_certificate(&certificate, &exec)
            .expect("stored matrices")
            .to_wire(json!({}))
            .expect("the target is omitted by the writer");
        assert_eq!(
            forged_wire, honest_wire,
            "only the unwritten target changed"
        );
        assert!(super::read_back_unchanged(&certificate, json!({}), &occurrence)
            .expect("read operation did not stop")
            .is_none());
    }
}
