// SPDX-License-Identifier: AGPL-3.0-or-later
//! The FR-245 obligation-to-item table (QSL-3501 O-8 hand vector 1), row by
//! row, as `certificate_item` maps it today. The checker-side mapping that
//! replaces it must give the same rows.

use std::collections::BTreeSet;

use filament_exact::{NodeKey, Origin, PathSegment, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_replay::CertificateItem;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::ObligationReductions;
use ix_trace_rs::trace;

use super::certificate_item;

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

#[trace("TC-700", "FR-245-AC-1")]
#[test]
fn each_obligation_kind_names_its_hand_listed_item() {
    let occ = occurrence("claim");
    let initial = BTreeSet::new();
    let repeat = fsl_semantics::check::ProtocolNodeId(0);
    let rows: Vec<(ObligationKind, CertificateItem<'_>)> = vec![
        (
            ObligationKind::Authored(occ.clone()),
            CertificateItem::Clause(&occ),
        ),
        (
            ObligationKind::StateGraphAuthored(occ.clone()),
            CertificateItem::StateGraph(&occ),
        ),
        (
            ObligationKind::DeadlockFreedom,
            CertificateItem::DeadlockFreedom,
        ),
        (
            ObligationKind::TimeLockFreedom,
            CertificateItem::TimeLockFreedom,
        ),
        (
            ObligationKind::Refinement {
                occurrence: occ.clone(),
                abstract_initial: initial.clone(),
            },
            CertificateItem::Refinement {
                occurrence: &occ,
                abstract_initial: &initial,
            },
        ),
        (
            ObligationKind::ProtocolAuthored {
                occurrence: occ.clone(),
                models: Vec::new(),
            },
            CertificateItem::Other,
        ),
        (
            ObligationKind::ProtocolDeadlockFreedom { models: Vec::new() },
            CertificateItem::Other,
        ),
        (
            ObligationKind::RaceFreedom { models: Vec::new() },
            CertificateItem::Other,
        ),
        (
            ObligationKind::ProtocolLoopInvariant {
                repeat,
                models: Vec::new(),
            },
            CertificateItem::Other,
        ),
        (
            ObligationKind::ProtocolLoopTermination {
                repeat,
                models: Vec::new(),
            },
            CertificateItem::Other,
        ),
    ];
    for (kind, expected) in &rows {
        let obligation = obligation(kind.clone());
        assert_eq!(certificate_item(&obligation), *expected, "{kind:?}");
    }
}
