// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" guard for the zone checker (QSL-3501, row
//! O-8, forged case F-2): a certificate written for clause B whose
//! obligation names clause A.
//!
//! The checker reads the obligation's item identity itself, so B's proof
//! offered under obligation A is refused before its graph is examined.
//!
//! Hand-derived truths over `Rpc` with client deadline 2 ms (server
//! deadline 3 ms, reply from 1 ms): the client may time out at 2 ms before
//! the reply, which then arrives late, so A, `always holds(not c.late)`, is
//! false; B, `always holds(c.phase <= 3)`, holds, since `phase` takes only
//! the values 0 to 3.

use fsl_analyze::zone_check::{check_timed_model, ZoneCheckItem, ZoneCheckRequest};
use fsl_replay::ZoneCertificateRequest;
use fsl_route::reductions::{ObligationReductions, Reductions};
use ix_trace_rs::trace;

use super::*;
use crate::zone_search::{rpc_claim, INFINITE};

fn two_clauses() -> World {
    rpc_claim(
        2,
        INFINITE,
        "temporal LateA using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n\
         temporal PhaseB using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(c.phase <= 3) }\n",
    )
}

/// EN-6's run of `world`'s clause `index` under the obligation `kind`.
fn run(world: &World, index: usize, kind: ObligationKind) -> Outcome {
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&system, "M", &exec).expect("a timed subject");
    let node = &world.package.checked().temporal_clauses()[index];
    let letters = system.clause_letters(node, &exec).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind,
                reductions: ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &mut exec,
    )
    .expect("EN-6 takes the claim")
}

/// B's proof under obligation A is refused `IdentityMismatch`; B's honest
/// proof remains accepted, and A's own run refutes A.
#[trace("FR-245-AC-1")]
#[test]
fn f2_obligation_named_for_another_clause_is_rejected() {
    let world = two_clauses();
    let clauses = world.package.checked().temporal_clauses();
    assert_eq!(clauses.len(), 2);
    let a = fsl_replay::node_occurrence(&clauses[0]);
    let b = fsl_replay::node_occurrence(&clauses[1]);
    assert_ne!(a, b);
    assert!(
        matches!(
            run(&world, 0, ObligationKind::Authored(a.clone())),
            ZoneCheckOutcome::Violated { .. }
        ),
        "A is refuted"
    );
    let forged = proved(run(&world, 1, ObligationKind::Authored(a.clone())));
    assert_eq!(forged.obligation.kind, ObligationKind::Authored(a.clone()));

    let node = &clauses[1];
    let check_as_b = |certificate: &Certificate| {
        fsl_replay::check_zone_certificate(
            ZoneCertificateRequest {
                identity: world.system().identity_limits(),
                subject: fsl_replay::checked_subject(&(world.request()), Vec::new())
                    .expect("the zone subject names its package"),
                package_provision: Ok(Some(&crate::timed_world::package_provision(
                    &world.package,
                    world.request().limits.emit,
                ))),
                model: "M",
                max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
                item: fsl_replay::CertifiedItem::Clause {
                    claim: fsl_replay::node_occurrence(node),
                },
            },
            &certificate.obligation,
            &fsl_replay::read_stored_certificate(
                certificate,
                &crate::route::TestRoot::new().exec(),
            )
            .expect("a matrix"),
            CertificateCheckLimits::default(),
            &mut crate::route::TestRoot::new().exec(),
        )
    };
    assert!(matches!(
        check_as_b(&forged),
        Err(ZoneCertificateRefusal::IdentityMismatch { certificate, recompiled })
            if certificate.as_ref() == &ItemIdentity::Clause(a)
                && recompiled.as_ref() == &ItemIdentity::Clause(b.clone())
    ));
    let honest = proved(run(&world, 1, ObligationKind::Authored(b)));
    assert!(matches!(
        check_as_b(&honest),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
}
