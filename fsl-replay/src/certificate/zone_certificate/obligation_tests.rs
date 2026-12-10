// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker derives each supported obligation kind from the shared request type.

use std::collections::BTreeSet;

use super::ItemIdentity;
use filament_exact::{NodeKey, Origin, PathSegment, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use ix_trace_rs::trace;

use super::obligation_identity::Read;

fn occurrence(name: &str) -> OccurrenceKey {
    OccurrenceKey::new(
        NodeKey::new("fixture", vec![PathSegment::Text(name.to_owned())], 0)
            .expect("a fixture node key is well formed"),
        Origin::new(Role::new("claim"), 0),
    )
}

fn obligation(kind: ObligationKind) -> ItemObligation<&'static str> {
    ItemObligation {
        subject: "c",
        kind,
        reductions: ObligationReductions::default(),
    }
}

#[trace("FR-245-AC-1")]
#[test]
fn each_obligation_kind_names_its_hand_listed_item() {
    let occ = occurrence("claim");
    let initial = BTreeSet::new();
    let repeat = filament_checked::model::protocol::ProtocolNodeId::new(0);
    let rows: Vec<(ObligationKind, ItemIdentity)> = vec![
        (
            ObligationKind::Authored(occ.clone()),
            ItemIdentity::Clause(occ.clone()),
        ),
        (
            ObligationKind::StateGraphAuthored(occ.clone()),
            ItemIdentity::StateGraph(occ.clone()),
        ),
        (
            ObligationKind::DeadlockFreedom,
            ItemIdentity::DeadlockFreedom,
        ),
        (
            ObligationKind::TimeLockFreedom,
            ItemIdentity::TimeLockFreedom,
        ),
        (
            ObligationKind::Refinement {
                occurrence: occ.clone(),
                abstract_initial: initial.clone(),
            },
            ItemIdentity::Refinement {
                occurrence: occ.clone(),
                abstract_initial: initial.clone(),
            },
        ),
        (
            ObligationKind::ProtocolAuthored {
                occurrence: occ.clone(),
                protocol: None,
                terminal: None,
                models: Vec::new(),
            },
            ItemIdentity::Other,
        ),
        (
            ObligationKind::ProtocolDeadlockFreedom {
                protocol: None,
                terminal: None,
                models: Vec::new(),
            },
            ItemIdentity::Other,
        ),
        (
            ObligationKind::RaceFreedom {
                protocol: None,
                terminal: None,
                models: Vec::new(),
            },
            ItemIdentity::Other,
        ),
        (
            ObligationKind::ProtocolLoopInvariant {
                repeat,
                protocol: None,
                terminal: None,
                models: Vec::new(),
            },
            ItemIdentity::Other,
        ),
        (
            ObligationKind::ProtocolLoopTermination {
                repeat,
                protocol: None,
                terminal: None,
                models: Vec::new(),
            },
            ItemIdentity::Other,
        ),
    ];
    for (kind, expected) in &rows {
        let obligation = obligation(kind.clone());
        assert_eq!(obligation.identity(), expected.clone(), "{kind:?}");
    }
}
