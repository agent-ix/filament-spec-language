// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bytes a zone certificate is written as, charged at and retained at.

use filament_exact::{Integer, NodeKey, Origin, PathSegment, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use ix_trace_rs::trace;

use super::vocabulary::{StoredCertNode, StoredZone, StoredZoneCertificate};
use super::{
    certificate_bytes, read_stored_certificate, CertEdge, LuBounds, ZoneCertificate,
    ZoneCertificateWire, ZoneObligation,
};
use crate::model_check::state_graph::GraphEvidenceEnvelope;

/// Two nodes over a strict, a non-strict, an infinite and a many-limb bound,
/// and one edge.
fn certificate<O: Clone + ZoneObligation>(obligation: O) -> ZoneCertificate<O> {
    read_stored_certificate(&stored(obligation)).expect("four bounds")
}

/// The same certificate as an engine stores it.
fn stored<O>(obligation: O) -> StoredZoneCertificate<O> {
    let bound = |value: i64, strict: bool| Some((Integer::from(value), strict));
    let node = |key: &[u8], cells: Vec<Option<(Integer, bool)>>| StoredCertNode {
        state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(key.to_vec()),
        automaton_state: 0,
        zone: StoredZone::new(2, cells).expect("four bounds"),
        locked: false,
        product: None,
    };
    StoredZoneCertificate {
        obligation,
        scale: Integer::from(3_i64),
        lu_bounds: LuBounds {
            lower: Vec::new(),
            upper: Vec::new(),
        },
        nodes: vec![
            node(
                b"[0,[]]",
                vec![bound(0, false), bound(0, false), None, bound(0, false)],
            ),
            node(
                b"[1,[]]",
                vec![
                    bound(0, false),
                    bound(-5, true),
                    bound(i64::MAX, false),
                    bound(0, false),
                ],
            ),
        ],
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
        admitted: None,
        state_graph: None,
        refinement: None,
        task_product: None,
    }
}

fn envelope() -> GraphEvidenceEnvelope {
    let node = NodeKey::new("fixture", vec![PathSegment::Text("claim".to_owned())], 0)
        .expect("a fixture node key");
    let occurrence = OccurrenceKey::new(node.clone(), Origin::new(Role::new("claim"), 0));
    GraphEvidenceEnvelope::new(
        crate::ObligationIdentity::new(node.clone(), None, 0),
        ItemObligation {
            subject: crate::SubjectIdentity::default(),
            kind: ObligationKind::DeadlockFreedom,
            reductions: ObligationReductions::default(),
        },
        occurrence,
        node,
        Vec::new(),
        filament_exact::ScalarLimits {
            integer_bits: 1,
            decimal_digits: 1,
            scale_expansion: 1,
            text_input_bytes: 1,
            text_scalars: 1,
            normalized_scalars: 1,
            unit_edges: 1,
            value_occurrences: 1,
            work_units: 1,
            result_units: 1,
            projection_bytes: 1,
        },
        Vec::new(),
        fsl_foundation::BackendId::new("en-6"),
        Vec::new(),
    )
}

fn unit_obligation() -> ItemObligation<()> {
    ItemObligation {
        subject: (),
        kind: ObligationKind::DeadlockFreedom,
        reductions: ObligationReductions::default(),
    }
}

#[trace("FSpec-FR-418-AC-11")]
#[test]
fn the_wire_spells_each_stored_bound() {
    let mut certificate = certificate(unit_obligation());
    certificate.edges.clear();
    let wire = certificate.to_wire(serde_json::json!({})).expect("a wire");
    assert_eq!(
        wire.to_string(),
        r#"{"bounds":[],"edges":[],"identity":{},"initials":[0],"nodes":[{"automaton":0,"state":{"key":"WzAsW11d"},"zone":[[{"bound":"0","strict":false},{"bound":"0","strict":false}],["infinity",{"bound":"0","strict":false}]]},{"automaton":0,"state":{"key":"WzEsW11d"},"zone":[[{"bound":"0","strict":false},{"bound":"-5","strict":true}],[{"bound":"9223372036854775807","strict":false},{"bound":"0","strict":false}]]}],"scale":"3"}"#
    );
}

#[trace("FR-244-AC-8")]
#[test]
fn the_certificate_byte_charge_counts_each_node_cell_and_edge() {
    assert_eq!(certificate_bytes(&certificate(unit_obligation())), 151);
}

#[trace("FR-1051-AC-42", "FR-1051-AC-43", "FSpec-FR-418-AC-11")]
#[test]
fn concrete_scope_data_keeps_unit_and_name_certificate_wire() {
    let mut original = certificate(unit_obligation());
    original.edges.clear();
    let mut concrete = certificate(ItemObligation {
        subject: serde_json::Value::Null,
        kind: ObligationKind::DeadlockFreedom,
        reductions: ObligationReductions::default(),
    });
    concrete.edges.clear();
    let original_identity = serde_json::to_value(()).unwrap();
    assert_eq!(original_identity, serde_json::Value::Null);
    assert_eq!(
        original.to_wire(original_identity).unwrap(),
        concrete.to_wire(serde_json::Value::Null).unwrap()
    );
    let mut named = certificate(ItemObligation {
        subject: "c",
        kind: ObligationKind::DeadlockFreedom,
        reductions: ObligationReductions::default(),
    });
    named.edges.clear();
    let mut concrete = certificate(ItemObligation {
        subject: serde_json::Value::String("c".to_owned()),
        kind: ObligationKind::DeadlockFreedom,
        reductions: ObligationReductions::default(),
    });
    concrete.edges.clear();
    let identity = serde_json::to_value("c").unwrap();
    assert_eq!(identity, serde_json::Value::String("c".to_owned()));
    assert_eq!(
        named.to_wire(identity).unwrap(),
        concrete
            .to_wire(serde_json::Value::String("c".to_owned()))
            .unwrap()
    );
    assert_eq!(certificate_bytes(&original), certificate_bytes(&concrete));
}

#[trace("FR-170-AC-11")]
#[cfg(target_pointer_width = "64")]
#[test]
fn an_envelope_retains_its_certificate_at_its_node_and_edge_sizes() {
    let plain = envelope();
    let retaining = envelope().with_zone_certificate(stored(unit_obligation()));

    assert_eq!(std::mem::size_of::<GraphEvidenceEnvelope>(), 456);
    assert_eq!(
        retaining.fixture_measured_bytes() - plain.fixture_measured_bytes(),
        528
    );
}
