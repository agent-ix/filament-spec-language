// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 "No producer objects" guard for the zone checker (QSL-3501, row
//! O-8, forged case F-2): a certificate written for clause B whose
//! obligation names clause A.
//!
//! On main `check_zone_certificate` maps the certificate's obligation to an
//! item identity through the caller's `item_of` closure, so a producer whose
//! mapping lies (`|_| Clause(B)`) has B's proof accepted for obligation A.
//! The test asserts that verdict through [`main_verdict`]; the commit that
//! makes the checker derive the obligation's item itself changes that one
//! assertion to `IdentityMismatch { certificate: Clause(A), recompiled:
//! Clause(B) }`, on purpose.
//!
//! Hand-derived truths over `Rpc` with client deadline 2 ms (server
//! deadline 3 ms, reply from 1 ms): the client may time out at 2 ms before
//! the reply, which then arrives late, so A, `always holds(not c.late)`, is
//! false; B, `always holds(c.phase <= 3)`, holds, since `phase` takes only
//! the values 0 to 3.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::zone_check::{check_timed_model, ZoneCheckItem, ZoneCheckRequest};
use fsl_replay::{CertificateItem, ZoneCertificateRequest};
use fsl_route::reductions::{ObligationReductions, Reductions};

use super::*;
use crate::zone_search::{rpc_claim, INFINITE};

/// The verdict the zone checker gives on main for the forged certificate.
fn main_verdict(
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<&'static str>>> {
    Ok(ZoneCertificateVerdict::Accepted)
}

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
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[index];
    let letters = system.clause_letters(node).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind,
                reductions: ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    )
    .expect("EN-6 takes the claim")
}

/// F-2: B's proof under obligation A, checked as B with a lying `item_of`,
/// is accepted on main. The honest mapping (`certificate_item`) refuses it
/// `IdentityMismatch`, and A's own run refutes A.
#[trace("TC-700", "FR-245-AC-1")]
#[test]
fn f2_obligation_named_for_another_clause_is_accepted_on_main() {
    let world = two_clauses();
    let clauses = world.package.graph().temporal_clauses();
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

    let system = world.system();
    let node = &clauses[1];
    let letters = system.clause_letters(node).expect("letters");
    let check_as_b =
        |item_of: &dyn for<'o> Fn(&'o ItemObligation<&'static str>) -> CertificateItem<'o>| {
            fsl_replay::check_zone_certificate(
                ZoneCertificateRequest {
                    simulation: world.request(),
                    model: "M",
                    max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
                    item: fsl_replay::CertifiedItem::Clause {
                        clause: node.clause(),
                        letters: &letters,
                    },
                },
                &forged.obligation,
                item_of,
                &forged,
                CertificateCheckLimits::default(),
                &Cancel::new(),
            )
        };
    // A producer's mapping can name any occurrence that outlives the
    // check; a leaked copy of B's stands for one.
    let lying: &'static OccurrenceKey = Box::leak(Box::new(b.clone()));
    assert_eq!(
        check_as_b(&|_| CertificateItem::Clause(lying)),
        main_verdict()
    );
    assert_eq!(
        check_as_b(&|obligation| certificate_item(obligation)),
        Err(ZoneCertificateRefusal::IdentityMismatch {
            certificate: Box::new(ItemIdentity::Clause(a)),
            recompiled: Box::new(ItemIdentity::Clause(b.clone())),
        })
    );
}
