// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-244's component and divergence parts (TC-699) and FR-245's check of
//! them (TC-700, TC-1197): the certificates of a liveness `Holds` on
//! FR-240's product and of the time-lock-freedom item, each accepted by the
//! core's checker and rejected with one part tampered.

use crate::route::TestRoot;
use filament_exact::Cancel;
use fsl_analyze::zone_check::ZoneCheckLimits;
use fsl_replay::{
    CertificateCheckLimits, CertificateLocus, CertificateMember, CertificateRule, ComponentReason,
    Components, DivergenceWitness, DivergentTarget, FairnessMember, NonZeno,
    ZoneCertificateVerdict,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_route::deadlock::ObligationKind;
use ix_trace_rs::trace;

use crate::timed_world::{document, world, World, DENSE};
use crate::zone_liveness::{decide, response, serve};
use crate::zone_search::{
    check, claim, proved, rpc, time_lock_item, violated, Certificate, INFINITE,
};

fn verdict(world: &World, certificate: &Certificate) -> ZoneCertificateVerdict {
    check(world, certificate, CertificateCheckLimits::default()).expect("the check runs")
}

fn assert_rejection(
    actual: ZoneCertificateVerdict,
    expected_rule: CertificateRule,
    expected_locus: CertificateLocus,
) {
    let ZoneCertificateVerdict::Rejected(actual) = actual else {
        match actual {
            ZoneCertificateVerdict::Stopped(stop) => std::panic::panic_any(stop),
            other => panic!("expected {expected_rule:?} at {expected_locus:?}, got {other:?}"),
        }
    };
    assert_eq!(actual.rule, expected_rule);
    let locus_matches = match (&actual.at, &expected_locus) {
        (
            CertificateLocus::ZoneEdge {
                edge: actual,
                verdict: None,
            },
            CertificateLocus::ZoneEdge {
                edge: expected,
                verdict: None,
            },
        ) => actual == expected,
        (
            CertificateLocus::ZoneComponent { component: actual },
            CertificateLocus::ZoneComponent {
                component: expected,
            },
        ) => actual == expected,
        (
            CertificateLocus::ZoneNode { node: actual },
            CertificateLocus::ZoneNode { node: expected },
        ) => actual == expected,
        (
            CertificateLocus::CertificateMember(actual),
            CertificateLocus::CertificateMember(expected),
        ) => actual == expected,
        (CertificateLocus::NonZenoMember, CertificateLocus::NonZenoMember) => true,
        _ => false,
    };
    assert!(
        locus_matches,
        "expected locus {expected_locus:?}, got {:?}",
        actual.at
    );
}

fn components(certificate: &Certificate) -> &Components {
    certificate.components.as_ref().expect("a component part")
}

/// Whether every edge of `certificate` goes to an equal or greater
/// component, every node is numbered, and every index has a reason.
fn numbered(certificate: &Certificate) -> bool {
    let components = components(certificate);
    components.numbering.len() == certificate.nodes.len()
        && components
            .numbering
            .iter()
            .all(|index| index.is_some_and(|index| index < components.reasons.len()))
        && certificate
            .edges
            .iter()
            .all(|edge| components.numbering[edge.to] >= components.numbering[edge.from])
}

/// The components that hold an edge of operation `operation` between two
/// of their nodes.
fn holding(certificate: &Certificate, operation: &str) -> Vec<usize> {
    let numbering = &components(certificate).numbering;
    let mut found: Vec<usize> = certificate
        .edges
        .iter()
        .filter(|edge| {
            numbering[edge.from] == numbering[edge.to]
                && edge.transition.as_ref().is_some_and(|transition| {
                    transition
                        .operation()
                        .contains(&format!("Call/{operation}\""))
                })
        })
        .filter_map(|edge| numbering[edge.from])
        .collect();
    found.sort_unstable();
    found.dedup();
    found
}

/// FR-244-AC-2 and FR-245-AC-1: FR-240-AC-1's liveness proof over `Rpc`
/// with `T = 4 ms` carries a component part in which every edge respects
/// the numbering and each component names its reason, and no divergence
/// part; FR-240-AC-2's fair proof over `Serve` names `fair weak serve` as
/// the reason of the component that holds the `idle` loop. The checker
/// accepts both, and two runs give equal certificates.
#[trace("TC-699", "FR-244-AC-2")]
#[trace("TC-700", "FR-245-AC-1")]
#[test]
fn a_liveness_proof_carries_components_with_reasons() {
    let rpc = response(4, "");
    let certificate = proved(decide(&rpc));
    assert!(certificate.divergence.is_none());
    assert!(numbered(&certificate));
    assert!(certificate.nodes.iter().all(|node| node.product.is_some()));
    let repeated = proved(decide(&rpc));
    assert_eq!(format!("{certificate:#?}"), format!("{repeated:#?}"));
    assert!(matches!(
        verdict(&rpc, &certificate),
        ZoneCertificateVerdict::Accepted
    ));

    let fair = serve(">= 1 ms", "fair weak M::Call::serve;");
    let certificate = proved(decide(&fair));
    assert!(numbered(&certificate));
    let weak_serve = ComponentReason::Weak(FairnessMember {
        constraint: 0,
        transition: None,
    });
    let idling = holding(&certificate, "idle");
    assert!(
        idling
            .iter()
            .any(|&index| components(&certificate).reasons[index] == weak_serve),
        "{:?}",
        components(&certificate).reasons
    );
    assert!(matches!(
        verdict(&fair, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
}

/// FR-244-AC-3 and FR-245-AC-1: the time-lock-freedom item over the
/// unmodified `Rpc` (`T = 4 ms`) is proved with a divergence part that
/// names, for every node, a path from it to a quiescent node, and no
/// component part. Two runs give equal certificates, and the checker
/// accepts it.
#[trace("TC-699", "FR-244-AC-3")]
#[trace("TC-700", "FR-245-AC-1")]
#[test]
fn a_time_lock_proof_carries_a_divergence_part() {
    let world = rpc(4);
    let certificate = proved(time_lock_item(&world));
    assert_eq!(certificate.obligation.kind, ObligationKind::TimeLockFreedom);
    assert!(certificate.components.is_none());
    let divergence = certificate.divergence.as_ref().expect("a divergence part");
    assert_eq!(divergence.len(), certificate.nodes.len());
    for (node, witness) in divergence.iter().enumerate() {
        assert_eq!(witness.start, node);
        assert!(
            matches!(witness.target, DivergentTarget::Quiescent(_)),
            "{witness:?}"
        );
    }
    let repeated = proved(time_lock_item(&world));
    assert_eq!(format!("{certificate:#?}"), format!("{repeated:#?}"));
    assert!(matches!(
        verdict(&world, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
}

/// FR-282-AC-3: a zone certificate produced by ADR-026 zone search for the
/// dense-time `Rpc` is accepted; removing one zone makes that same proof
/// incomplete and the checker rejects it.
#[trace("TC-700", "FR-282-AC-3")]
#[test]
fn a_dense_zone_certificate_is_rejected_when_a_zone_is_removed() {
    let dense_rpc = crate::zone_search::rpc_claim(
        4,
        crate::zone_search::TIMED,
        "temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
         { always holds(not c.late) }\n",
    );
    let certificate = proved(crate::zone_search::claim(
        &dense_rpc,
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert!(matches!(
        verdict(&dense_rpc, &certificate),
        ZoneCertificateVerdict::Accepted
    ));

    let mut one_zone_removed = crate::timed_zone_checker::copy_certificate(&certificate);
    one_zone_removed
        .nodes
        .pop()
        .expect("the proof contains a zone");
    assert!(matches!(
        verdict(&dense_rpc, &one_zone_removed),
        ZoneCertificateVerdict::Rejected(_)
    ));
}

/// FR-245-AC-2 and AC-7 over a liveness certificate: an edge pointing to a
/// node of smaller component index is rejected `BackwardEdge` at that
/// `ZoneEdge`; a component reason naming a fairness constraint that an
/// edge inside the component takes, `WitnessFails` at that
/// `ZoneComponent`; and a certificate without `components`, `Malformed` at
/// `CertificateMember("components")` before any successor is recomputed.
#[trace("TC-700", "FR-245-AC-2")]
#[trace("TC-1197", "FR-245-AC-7")]
#[test]
fn a_tampered_component_part_is_rejected() {
    let rpc = response(4, "");
    let certificate = proved(decide(&rpc));
    // One edge between two components, its target renumbered below its
    // source: the first edge the check then finds backward.
    let mut backward = crate::timed_zone_checker::copy_certificate(&certificate);
    let numbering = &components(&certificate).numbering;
    let edge = certificate
        .edges
        .iter()
        .find(|edge| numbering[edge.from] < numbering[edge.to] && numbering[edge.from] > Some(0))
        .expect("an edge between two later components");
    backward.components.as_mut().expect("components").numbering[edge.to] = Some(0);
    let renumbered = &components(&backward).numbering;
    let first = backward
        .edges
        .iter()
        .position(|edge| renumbered[edge.to] < renumbered[edge.from])
        .expect("a backward edge");
    assert_rejection(
        verdict(&rpc, &backward),
        CertificateRule::BackwardEdge,
        CertificateLocus::ZoneEdge {
            edge: u64::try_from(first).expect("a small index"),
            verdict: None,
        },
    );

    // Under `fair weak serve; fair weak idle`, the `idle` loop's component
    // is unfair by `serve`; naming `idle`, which its own edges take, fails.
    let fair = serve(
        ">= 1 ms",
        "fair weak M::Call::serve; fair weak M::Call::idle;",
    );
    let certificate = proved(decide(&fair));
    assert!(matches!(
        verdict(&fair, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
    let weak_serve = ComponentReason::Weak(FairnessMember {
        constraint: 0,
        transition: None,
    });
    let index = holding(&certificate, "idle")
        .into_iter()
        .find(|&index| components(&certificate).reasons[index] == weak_serve)
        .expect("the idle loop's component");
    let mut wrong = crate::timed_zone_checker::copy_certificate(&certificate);
    wrong.components.as_mut().expect("components").reasons[index] =
        ComponentReason::Weak(FairnessMember {
            constraint: 1,
            transition: None,
        });
    assert_rejection(
        verdict(&fair, &wrong),
        CertificateRule::WitnessFails,
        CertificateLocus::ZoneComponent {
            component: u64::try_from(index).expect("a small index"),
        },
    );

    // Without its component part, before any successor is recomputed: the
    // same verdict with every edge's target removed too.
    let mut missing = crate::timed_zone_checker::copy_certificate(&certificate);
    missing.components = None;
    assert_rejection(
        verdict(&fair, &missing),
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Components),
    );
    missing.edges.clear();
    assert_rejection(
        verdict(&fair, &missing),
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Components),
    );
}

/// `Lock` with a `back` step from `B` to `A` guarded `x < 1 ms`: at `B`
/// every valuation but `x = 1` may step back and let time diverge at `A`,
/// while at `x = 1` only `ping`, which resets nothing, stays enabled.
pub(crate) fn lock_with_back() -> World {
    world(
        &document(
            &["x"],
            &[("go", &["phase"]), ("ping", &[]), ("back", &["phase"])],
        ),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n\
             pre Back using v on M::Call::back {{ self.phase = 1 and self.x < 1 ms }}\n\
             post Backed using v on M::Call::back {{ self.phase = 0 }}\n\
             time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             temporal Phases using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0 or c.phase = 1) }}\n"
        ),
    )
}

/// FR-245-AC-2 over a divergence part: each node's witness is checked from
/// the node, and the node's every valuation must diverge. Over
/// [`lock_with_back`], whose time-lock-freedom item is violated at `B`
/// with `x = 1`, its proof of `always holds(c.phase = 0 or c.phase = 1)`
/// read as that item with every node's path
/// to the quiescent `A` (through `back` from `B`) is rejected
/// `WitnessFails` at the `B` node: its path holds from `x < 1` only. A
/// witness that starts at another node fails at its node too, and a
/// time-lock certificate without its divergence part is `Malformed` at
/// `CertificateMember("divergence")`.
#[trace("TC-700", "FR-245-AC-2")]
#[trace("TC-1197", "FR-245-AC-7")]
#[test]
fn a_divergence_part_must_cover_every_valuation() {
    let world = lock_with_back();
    assert!(matches!(
        time_lock_item(&world),
        fsl_analyze::zone_check::ZoneCheckOutcome::Violated { .. }
    ));
    let mut forged = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    forged.obligation.kind = ObligationKind::TimeLockFreedom;
    let state_of = |node: usize| forged.nodes[node].state_key.clone();
    let a = forged.initials[0];
    let b = (0..forged.nodes.len())
        .find(|&node| state_of(node) != state_of(a))
        .expect("a `B` node");
    let back = forged
        .edges
        .iter()
        .position(|edge| edge.from == b && state_of(edge.to) == state_of(a))
        .expect("a `back` edge");
    let to_a = forged.edges[back].to;
    let witness = |node: usize| {
        if state_of(node) == state_of(a) {
            DivergenceWitness {
                start: node,
                path: Vec::new(),
                target: DivergentTarget::Quiescent(node),
            }
        } else {
            DivergenceWitness {
                start: node,
                path: vec![back],
                target: DivergentTarget::Quiescent(to_a),
            }
        }
    };
    forged.divergence = Some((0..forged.nodes.len()).map(witness).collect());
    let at = |node: usize| CertificateLocus::ZoneNode {
        node: u64::try_from(node).expect("a small index"),
    };
    assert_rejection(
        verdict(&world, &forged),
        CertificateRule::WitnessFails,
        at(b),
    );

    let honest = rpc(4);
    let certificate = proved(time_lock_item(&honest));
    let mut moved = crate::timed_zone_checker::copy_certificate(&certificate);
    let witnesses = moved.divergence.as_mut().expect("a divergence part");
    witnesses[1] = witnesses[0].clone();
    assert_rejection(
        verdict(&honest, &moved),
        CertificateRule::WitnessFails,
        at(1),
    );
    let mut missing = certificate;
    missing.divergence = None;
    assert_rejection(
        verdict(&honest, &missing),
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Divergence),
    );
}

/// FR-245 (SR-1647001 FND-001): a strong reason's nested numbering must
/// number a strict subset of its component, so the nesting is no deeper
/// than the node count. `Serve`'s proof under `fair strong serve`, with
/// its strong reason's nesting continued 200,000 levels deep by numberings
/// that repeat the one above, rejects `Malformed` at `components` before
/// any successor is recomputed, with no recursion over the depth.
#[trace("TC-700")]
#[test]
fn a_strong_nesting_deeper_than_its_nodes_is_malformed() {
    let fair = serve(">= 1 ms", "fair strong M::Call::serve;");
    let certificate = proved(decide(&fair));
    assert!(matches!(
        verdict(&fair, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
    let (index, constraints, nested) = components(&certificate)
        .reasons
        .iter()
        .enumerate()
        .find_map(|(index, reason)| match reason {
            ComponentReason::Strong {
                constraints,
                nested,
            } => Some((index, constraints.clone(), nested.numbering.clone())),
            _ => None,
        })
        .expect("a strong reason");
    // Below the first nested level, each level numbers every node the
    // level above numbers, into one strong component.
    let flat: Vec<Option<usize>> = nested.iter().map(|at| at.map(|_| 0)).collect();
    let mut chain = Components {
        numbering: flat.clone(),
        reasons: vec![ComponentReason::Acyclic],
    };
    for _ in 0..200_000 {
        chain = Components {
            numbering: flat.clone(),
            reasons: vec![ComponentReason::Strong {
                constraints: constraints.clone(),
                nested: Box::new(chain),
            }],
        };
    }
    let mut deep = crate::timed_zone_checker::copy_certificate(&certificate);
    deep.components.as_mut().expect("components").reasons[index] = ComponentReason::Strong {
        constraints,
        nested: Box::new(chain),
    };
    assert_rejection(
        verdict(&fair, &deep),
        CertificateRule::Malformed,
        CertificateLocus::CertificateMember(CertificateMember::Components),
    );
}

/// FR-245 (SR-1647001 FND-003): an edge that covers no recomputed
/// successor proves nothing and hides nothing, so it is read and then
/// ignored, but it is charged against `max_certificate_edges` like every
/// listed edge. `Rpc`'s liveness proof padded with copies of an edge
/// retargeted to a node it does not cover is still accepted, and stops at
/// a limit its own edges fit under once the padding passes it.
#[trace("TC-700")]
#[test]
fn padding_edges_are_charged_against_the_edge_limit() {
    let rpc = response(4, "");
    let certificate = proved(decide(&rpc));
    let own = u64::try_from(certificate.edges.len()).expect("a small count");
    let mut padded = crate::timed_zone_checker::copy_certificate(&certificate);
    let junk = &certificate.edges[0];
    for _ in 0..64 {
        padded.edges.push(fsl_replay::CertEdge {
            from: certificate.nodes.len() - 1,
            to: certificate.nodes.len() - 1,
            transition: junk.transition.clone(),
            task_transition: junk.task_transition.clone(),
            part: junk.part,
            horizon: junk.horizon.as_ref().map(|constraints| {
                constraints
                    .iter()
                    .map(|constraint| {
                        fsl_eval::simulation::model::PlaceConstraint::new(
                            constraint.place(),
                            constraint.op(),
                            constraint.bound().fixture_copy(),
                        )
                    })
                    .collect()
            }),
            silent: junk.silent.clone(),
        });
    }
    assert!(matches!(
        verdict(&rpc, &padded),
        ZoneCertificateVerdict::Accepted
    ));
    let limits = CertificateCheckLimits {
        max_certificate_edges: own,
        ..CertificateCheckLimits::default()
    };
    assert!(matches!(
        check(&rpc, &certificate, limits),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
    assert!(matches!(
        check(&rpc, &padded, limits),
        Ok(ZoneCertificateVerdict::Stopped(
            fsl_replay::IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::CertificateMaxEdges,
                value,
                required: None,
            }
        )) if value == own
    ));
}

/// The independent checker stops at its finite edge ceiling on a genuine
/// liveness product and preserves an expired caller deadline.
#[trace("FR-245-AC-8")]
#[test]
fn the_liveness_checker_enforces_its_own_edge_limit_and_deadline() {
    use filament_exact::CancelCause;
    use fsl_replay::{IncompleteCause, ModelCheckLimit};

    let world = response(4, "");
    let certificate = proved(decide(&world));
    assert!(certificate.components.is_some());
    let checked = fsl_replay::read_stored_certificate(&certificate, &TestRoot::new().exec())
        .expect("genuine zones");
    let enough = CertificateCheckLimits::default();
    let short = CertificateCheckLimits {
        max_certificate_edges: 1,
        ..enough
    };
    let check = |limits, cancel: &Cancel| {
        let provision =
            crate::timed_world::package_provision(&world.package, world.request().limits.emit);
        let (request, obligation, limits) =
            crate::zone_search::proof_inputs(&world, &provision, limits)
                .expect("the original proof subject");
        fsl_replay::check_zone_certificate(
            request,
            &obligation,
            &checked,
            limits,
            &mut TestRoot::with_cancel(&cancel).exec(),
        )
        .expect("the checker returns a verdict")
    };
    assert!(matches!(
        check(enough, &Cancel::new()),
        ZoneCertificateVerdict::Accepted
    ));
    let stopped = check(short, &Cancel::new());
    let ZoneCertificateVerdict::Stopped(IncompleteCause::LimitReached {
        limit,
        value,
        required: None,
    }) = stopped
    else {
        panic!("expected the independent edge stop, got {stopped:?}");
    };
    assert_eq!(limit, ModelCheckLimit::CertificateMaxEdges);
    assert_eq!(value, 1);

    let fixture = FixtureContext::new().with_deadline();
    let deadline = fixture.bounds().cancel();
    let expired = check(enough, deadline);
    assert!(
        matches!(
            &expired,
            ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ),
        "{expired:?}"
    );
    assert_eq!(deadline.cause(), Some(CancelCause::Deadline));
}

/// FR-245 (SR-1647001 FND-004): a component numbering nested 200,000
/// levels deep clones, compares and prints without recursion over the
/// depth, as a crafted certificate that reaches a caller may be.
#[trace("TC-700")]
#[test]
fn a_deep_strong_nesting_clones_compares_and_prints() {
    let member = FairnessMember {
        constraint: 0,
        transition: None,
    };
    let mut chain = Components {
        numbering: vec![Some(0)],
        reasons: vec![ComponentReason::Acyclic],
    };
    for _ in 0..200_000 {
        chain = Components {
            numbering: vec![Some(0)],
            reasons: vec![ComponentReason::Strong {
                constraints: vec![member.clone()],
                nested: Box::new(chain),
            }],
        };
    }
    let copy = chain.clone();
    assert_eq!(copy, chain);
    let mut other = chain.clone();
    other.numbering[0] = None;
    assert_ne!(other, chain);
    let printed = format!("{chain:?}");
    assert!(
        printed.starts_with("Components { levels: ["),
        "{}",
        &printed[..80]
    );
    assert_eq!(printed.matches("Strong(").count(), 200_000);
}

/// FR-245 and FR-235: the checker recomputes the non-Zeno premise from the
/// certificate's own nodes, reading each step's enabledness over the node's
/// zone as the search does (FR-232), so a fairness-constrained proof is
/// accepted and a certificate whose stated premise differs from the
/// recomputed one is rejected `NonZenoMismatch`, whichever way it is flipped.
#[trace("TC-700", "FR-245-AC-1")]
#[test]
fn the_non_zeno_premise_is_recomputed_over_the_zones_a_fair_proof_reads() {
    let fair = serve(
        ">= 1 ms",
        "fair weak M::Call::serve; fair weak M::Call::idle;",
    );
    let certificate = proved(decide(&fair));
    assert!(matches!(
        verdict(&fair, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
    let stated = certificate.non_zeno.expect("a stated premise");
    for flipped in [NonZeno::NotRequired, NonZeno::Assumed, NonZeno::Refuted] {
        if flipped == stated {
            continue;
        }
        let mut tampered = crate::timed_zone_checker::copy_certificate(&certificate);
        tampered.non_zeno = Some(flipped);
        assert_rejection(
            verdict(&fair, &tampered),
            CertificateRule::NonZenoMismatch,
            CertificateLocus::NonZenoMember,
        );
    }
}

/// FR-1051-AC-16, route R-29 (zone liveness): FR-430-AC-4's `Blink` has
/// `tick`, guarded `x >= 1 ms`, which resets `x` under `x <= 1 ms` so it
/// fires exactly at `x = 1`, and `fire`, guarded `0 < x < 1 ms`, which sets
/// `retried`. The claim is `eventually holds(b.retried)`.
///
/// Hand derivation: the loop of `tick` steps, each with delay 1, never takes
/// `fire`. Under `fair strong fire` it is unfair, since `fire` is enabled
/// inside every delay, so the claim holds, and the certificate's component
/// of that loop gives the reason `Strong` on constraint 0. Under `fair weak
/// fire` it is fair, since `fire` is not enabled at any position of the
/// loop (`x = 0` or `x = 1` there), so the loop is a fair accepting cycle
/// and the claim is false. The two claims differ only in the fairness
/// word, so the checker rebuilds the same liveness product, with the same
/// claim identity; the strong certificate is therefore self-consistent for
/// the weak claim up to its component reason. The check denies the reason:
/// `WitnessFails` at component 0, the one that holds the `tick` loop. The
/// analysis of the weak claim refutes it and never settles it proved.
#[trace("FR-1051-AC-16")]
#[test]
fn r29_a_strong_fairness_certificate_retargeted_to_the_weakly_fair_claim_is_rejected() {
    let strong = crate::zone_dense::blink("fair strong M::Call::fire;");
    let weak = crate::zone_dense::blink("fair weak M::Call::fire;");
    let certificate = proved(decide(&strong));
    assert!(matches!(
        verdict(&strong, &certificate),
        ZoneCertificateVerdict::Accepted
    ));
    assert!(
        matches!(
            components(&certificate).reasons.first(),
            Some(ComponentReason::Strong { .. })
        ),
        "{:?}",
        components(&certificate).reasons
    );
    violated(decide(&weak));
    assert_rejection(
        verdict(&weak, &certificate),
        CertificateRule::WitnessFails,
        CertificateLocus::ZoneComponent { component: 0 },
    );
}
