// SPDX-License-Identifier: AGPL-3.0-or-later
//! The bytes a zone certificate is written as and measured at.

use filament_exact::Integer;
use fsl_replay_base::test_support::prelude::*;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use ix_trace_rs::trace;

use super::vocabulary::{StoredCertNode, StoredZone, StoredZoneCertificate};
use super::{
    certificate_bytes, read_stored_certificate, CertEdge, LuBounds, ZoneCertificate,
    ZoneCertificateWire, ZoneObligation,
};
use crate::exec_fixture::Root;

/// Two nodes over a strict, a non-strict, an infinite and a many-limb bound,
/// and one edge.
fn certificate<O: Clone + ZoneObligation>(obligation: O) -> ZoneCertificate<O> {
    let root = Root::new();
    let ctx = root.ctx();
    read_stored_certificate(&stored(obligation), &ctx).expect("four bounds")
}

/// The same certificate as an engine stores it.
fn stored<O>(obligation: O) -> StoredZoneCertificate<O> {
    let bound = |value: i64, strict: bool| Some((fixture_integer_value(i128::from(value)), strict));
    let node = |key: &[u8], cells: Vec<Option<(Integer, bool)>>| StoredCertNode {
        state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(key.to_vec()),
        automaton_state: 0,
        zone: StoredZone::new(2, cells).expect("four bounds"),
        locked: false,
        product: None,
    };
    StoredZoneCertificate {
        obligation,
        scale: fixture_integer_value(3),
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
fn the_certificate_byte_count_covers_each_node_cell_and_edge() {
    let root = Root::new();
    let exec = root.exec();
    assert_eq!(
        certificate_bytes(&certificate(unit_obligation()), &exec).expect("bounded byte count"),
        151
    );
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
    let root = Root::new();
    let exec = root.exec();
    assert_eq!(
        certificate_bytes(&original, &exec).expect("bounded original byte count"),
        certificate_bytes(&concrete, &exec).expect("bounded concrete byte count")
    );
}
